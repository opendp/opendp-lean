"""Compare private-data transport costs without changing the certified fold."""

import argparse
import ctypes
import json
import resource
import statistics
import struct
import sys
from time import perf_counter
import tracemalloc
from unittest.mock import patch

import opendp.prelude as dp
import opendp._backend as backend
from opendp._backend import (
    Space, Transformation, _Code, _Value, _call, _decode, _encode, _moment_batch_value,
    _pack_moment_words, _result, _space,
)
from opendp.fitting import _fit_space, _linear_terms_value, _mixed_fit_plan


def profile_stages(pack, into_lean, member, checked_reduce, fit, constructor, expected_draw, heap=None):
    if tracemalloc.is_tracing():
        raise RuntimeError('run --profile without PYTHONTRACEMALLOC or -X tracemalloc')
    # The runtime's current-thread allocation-work counter, not a byte counter.
    # This is an experiment against the pinned Lean build, not an OpenDP ABI.
    heartbeats = ctypes.CDLL(str(backend._library_path))._ZN4lean18get_num_heartbeatsEv
    heartbeats.argtypes = []
    heartbeats.restype = ctypes.c_ulonglong
    stages = {}
    overlap = {}
    heap_samples = []
    encode_markers = ('value_array', 'value_bytes') if constructor == 'value_moment_batch' else ()
    copying = False
    numeric_bytes = wire_bytes = 0

    def sample(point, host_live):
        if heap is not None:
            heap_samples.append(dict(point=point, python_traced=host_live, **heap.sample()))

    def measure(stage, *args):
        start, _ = tracemalloc.get_traced_memory()
        sample(f'{stage.__name__}:entry', start)
        tracemalloc.reset_peak()
        h0 = heartbeats()
        result = stage(*args)
        h1 = heartbeats()
        end, peak = tracemalloc.get_traced_memory()
        sample(f'{stage.__name__}:return', end)
        if h1 < h0:
            raise RuntimeError('Lean heartbeat counter reset during benchmark')
        stages[stage.__name__] = dict(python_start=start, python_end=end, lean_heartbeats=h1-h0)
        # Allocations in the heap visitor's Python callbacks are not workloads.
        if heap is None:
            stages[stage.__name__]['python_peak'] = peak
        return result

    def call(name, *args):
        nonlocal numeric_bytes, wire_bytes
        packed = constructor == 'value_moment_batch'
        if not copying or (name != constructor and name not in encode_markers):
            return original_call(name, *args)
        start, _ = tracemalloc.get_traced_memory()
        sample(f'{name}:entry', start)
        result = original_call(name, *args)
        end, _ = tracemalloc.get_traced_memory()
        sample(f'{name}:return', end)
        if name == constructor:
            overlap.update(python_at_constructor_entry=start, python_at_constructor_exit=end)
        if packed:
            # The call's input owners are still live, together with the result.
            # Count payload slots only (not headers, capacity, or boxed Nats).
            if name == 'value_array':
                numeric_bytes += 8*args[1]
            elif name == 'value_bytes':
                wire_bytes += args[1]
            decoded = (wire_bytes//8)*ctypes.sizeof(ctypes.c_void_p) if name == constructor else 0
            payload = numeric_bytes + wire_bytes + decoded
            bulk = dict(call=name, python_traced=end, packed_native_payload=payload, total=end+payload)
            peak = overlap.get('largest_bulk_return_sample')
            if peak is None or bulk['total'] > peak['total']:
                overlap['largest_bulk_return_sample'] = bulk
            if name == constructor:
                overlap['constructor_return_sample'] = bulk
        return result

    original_call = backend._call
    with patch.object(backend, '_call', call):
        tracemalloc.start()
        try:
            buffers = measure(pack)
            copying = True
            native = measure(into_lean, buffers)
            copying = False
            del buffers
            measure(member, native)
            draw = measure(checked_reduce, native)
            measure(fit, draw)
            del native
            if heap is not None:
                sample('carrier:released', tracemalloc.get_traced_memory()[0])
        finally:
            tracemalloc.stop()
    if not overlap:
        raise RuntimeError('profiling did not observe the final carrier constructor')
    if len(draw) != len(expected_draw) or struct.pack(f'>{len(draw)}d', *draw) != struct.pack(
        f'>{len(expected_draw)}d', *expected_draw
    ):
        raise RuntimeError('profiled and unprofiled physical draws differ')
    if heap is not None:
        return dict(samples=heap_samples, scope='Lean main mimalloc heap at synchronous boundaries')
    return dict(stages=stages, coexistence=overlap)


def run(mode, timed, ordinary, people, repetitions, profile=False, dense_timed=False, heap_profile=False):
    timed = timed or dense_timed
    rows = 4
    slots = 5 if dense_timed else 4096
    steps = (0,1,2,4) if dense_timed else (0,1,1200,3000)
    metric = dp.symmetric_distance()
    if ordinary:
        domain = dp.moments_domain({"x": 1., "y": 3.}, max_rows=people*rows, fixed=False)
        plan = dp.LinearModel("y ~ x", response_gram=True)._fit_plan(_fit_space(domain, metric))
        space = _space(domain, metric)
        transform = plan.transformation
        if mode == "packed":
            roles = _encode(_Code.NAT_LIST, ())
            batch_domain = _call("domain_moment_batch", _call("space_domain", space._h), roles._h)
            space = Space(_call("space_new", batch_domain, metric))
            schema = _Value(_call("value_first", _call("moment_views", plan._bound._h)))
            extra = _linear_terms_value(())
            transform = Transformation(_call("make_fit_layout", space._h, schema._h, extra._h))
    else:
        domain = dp.grouped_moments_domain(
            {"x": 1., "y": 3.}, max_units=people, max_rows_per_unit=rows, shared_inner=True,
            time_key=0 if timed else None, slots=slots if timed else None,
        )
        model = dp.LinearModel(
            "y ~ x + (1 | site)", person="id", panel=("pooled", "within", "between"),
            **(dict(time="slot", slots=slots, residual_covariance="lag_one") if timed else {}),
        )
        roles = (1, 0) if timed else (0,)
        if mode == "legacy":
            plan = model._fit_plan(_fit_space(domain, metric))
        else:
            plan = _mixed_fit_plan(model, domain, metric, model._random_blocks(), batch_roles=roles)
        transform = plan.transformation
        space = transform._input_space
    fixture = [(i // rows, (7919*i) % 3079, (13*(i//rows) + steps[i%rows]) % slots,
                ((97*i) % 101 - 50)/64, ((73*i) % 127 - 63)/32)
               for i in range(people*rows)]
    # Same encounter order, and exact relabeling to the packed equality IDs.
    def pack():
        if ordinary:
            if mode == "legacy":
                return [[[x], [y]] for *_, x, y in fixture]
            return [s for *_, x, y in fixture for s in (x,y)]
        if mode == "legacy":
            units = [[] for _ in range(people)]
            for id_, site, slot, x, y in fixture:
                units[id_].append(([slot, 2*site] if timed else [2*site], [[x], [y]]))
            return units
        scalar = [s for *_, x, y in fixture for s in (x, y)]
        keys = _pack_moment_words(site for _, site, *_ in fixture)
        if timed:
            keys = _pack_moment_words(slot for _, _, slot, *_ in fixture) + keys
        return scalar, keys, _pack_moment_words(range(0, len(fixture)+1, rows))

    def into_lean(buffers):
        if ordinary:
            if mode == "legacy":
                return _encode(_Code.MOMENT_ROWS, buffers)
            return _moment_batch_value(len(fixture), [1,1], (), buffers, b'')
        if mode == "legacy":
            return _encode(_Code.MOMENT_SHARED_GROUPS, buffers)
        data, keys, offsets = buffers
        return _moment_batch_value(len(fixture), [1, 1], roles, data, keys, offsets)

    def member(value):
        assert _result("space_member", space._h, value._h).value == 1

    def checked_reduce(value):
        value = _Value(_result("dyn_invoke", transform._h, value._h))
        return _decode(value)

    def fit(draw):
        return plan.fit_from_moments(plan.moments_from_release(draw, scale=0.))

    stages = [pack, into_lean, member, checked_reduce, fit]
    observations = [[] for _ in stages]
    for trial in range(repetitions + 1):
        args = ()
        for stage, samples in zip(stages, observations, strict=True):
            start = perf_counter()
            result = stage(*args)
            elapsed = perf_counter() - start
            if trial:
                samples.append(1_000*elapsed)
            if stage == into_lean:
                # Keep the native value for both checked evaluations, but no
                # longer keep the host-side transport buffers alive.
                native = result
            if stage != member:
                args = (result,)
            else:
                args = (native,)
            if stage == checked_reduce:
                draw = result
        del args, native, result
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (2**20 if sys.platform == 'darwin' else 1024)
    durations = dict(zip((stage.__name__ for stage in stages), map(statistics.median, observations), strict=True))
    summary = dict(mode=mode, timed=timed, ordinary=ordinary, people=people, rows=len(fixture), width=len(draw),
                   peak_MiB=round(peak, 2), ms=durations, draw=list(draw))
    if timed:
        summary['slots'] = slots
    constructor = ('value_moment_batch' if mode == 'packed' else
                   'value_moment_rows' if ordinary else 'value_moment_shared_groups')
    if profile:
        summary['profile'] = profile_stages(*stages, constructor, draw)
    if heap_profile:
        from mimalloc_live import LeanLiveHeap
        heap = LeanLiveHeap(backend._library_path)
        summary['heap_profile'] = profile_stages(*stages, constructor, draw, heap=heap)
    print(json.dumps(summary))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('legacy', 'packed'))
    workload = parser.add_mutually_exclusive_group()
    workload.add_argument('--timed', action='store_true')
    workload.add_argument('--dense-timed', action='store_true', help='short calendar using native lag blocks')
    workload.add_argument('--ordinary', action='store_true')
    parser.add_argument('--people', type=int, default=6144)
    parser.add_argument('--repetitions', type=int, default=7)
    parser.add_argument('--profile', action='store_true', help='profile allocations in an extra untimed trial')
    parser.add_argument('--heap-profile', action='store_true', help='sample Lean live heap in a separate untimed trial')
    args = parser.parse_args()
    run(**vars(args))
