"""Quiescent live-block snapshots of Lean 4.36's main mimalloc heap.

Experiment only: the caller must run the fixture in a dedicated process and
must not run concurrent Lean work. The allocator visitor is not synchronized
against other threads mutating its heap. This is not part of the OpenDP ABI.
"""

import ctypes as c
import threading


class _Area(c.Structure):
    # mi_heap_area_t in the pinned toolchain's include/lean/mimalloc.h.
    _fields_ = [('blocks', c.c_void_p), ('reserved', c.c_size_t),
                ('committed', c.c_size_t), ('used', c.c_size_t),
                ('block_size', c.c_size_t), ('full_block_size', c.c_size_t),
                ('reserved1', c.c_void_p)]


_Visitor = c.CFUNCTYPE(c.c_bool, c.c_void_p, c.POINTER(_Area), c.c_void_p,
                      c.c_size_t, c.c_void_p)


class LeanLiveHeap:
    def __init__(self, library):
        runtime = c.CDLL(str(library))

        def bind(name, args, result):
            try:
                fn = getattr(runtime, name)
            except AttributeError as e:
                raise RuntimeError(f'Pinned Lean allocator symbol not exported: {name}') from e
            fn.argtypes = args
            fn.restype = result
            return fn

        version = bind('mi_version', [], c.c_int)()
        if version != 30405:
            raise RuntimeError(f'Unverified mi_heap_area_t for mimalloc version {version}')
        self._heap = bind('mi_heap_main', [], c.c_void_p)()
        if not self._heap:
            raise RuntimeError('No main mimalloc heap')
        # The thread-heap visitor misses large allocations on this runtime.
        self._visit = bind('mi_heap_visit_blocks', [c.c_void_p, c.c_bool, _Visitor, c.c_void_p], c.c_bool)
        self._thread = threading.get_ident()
        self._blocks = self._bytes = 0

        @_Visitor
        def accumulate(_heap, area, _block, _size, _arg):
            a = area.contents
            self._blocks += a.used
            self._bytes += a.used * a.full_block_size
            return True

        self._visitor = accumulate
        # Confirm the visited heap sees the allocator's actual live blocks,
        # including a large buffer; disabled stats can otherwise report zeros.
        malloc = bind('mi_malloc', [c.c_size_t], c.c_void_p)
        free = bind('mi_free', [c.c_void_p], None)
        usable = bind('mi_usable_size', [c.c_void_p], c.c_size_t)
        base = self.sample()
        pointers = []
        try:
            for size in (64, 400_000, 4 << 20):
                addr = malloc(size)
                if not addr:
                    raise RuntimeError('mimalloc probe allocation failed')
                pointers.append(addr)
            live = self.sample()
            byte_delta = live['lean_heap_bytes'] - base['lean_heap_bytes']
            if live['lean_heap_blocks'] != base['lean_heap_blocks'] + len(pointers) or byte_delta < sum(
                usable(addr) for addr in pointers
            ):
                raise RuntimeError('mimalloc visitor did not count the probe blocks')
        finally:
            for addr in pointers:
                free(addr)
        if self.sample() != base:
            raise RuntimeError('mimalloc visitor did not return to the initial live size')

    def sample(self):
        if threading.get_ident() != self._thread:
            raise RuntimeError('mimalloc probe must stay on its original thread')
        self._blocks = self._bytes = 0
        if not self._visit(self._heap, False, self._visitor, None):
            raise RuntimeError('mimalloc area visit failed')
        return dict(lean_heap_blocks=self._blocks, lean_heap_bytes=self._bytes)
