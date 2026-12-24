# Packed `MomentBatch` transport spike

> Stage 7 retired the scripts this record runs: they compare against the deleted moment path. The results below are the record of those runs.

The generated ABI carries a row-major binary64 buffer, column-major signed Int64 keys, and optional Int64 unit offsets. Lean checks lengths with `Nat`, decodes keys into final columns once, and holds the float buffer as a shaped TorchLean tensor without reboxing it. Signed equality IDs are zigzag encoded; index columns and offsets retain their nonnegative values. The byte reader's round trip, signed-key injectivity, and membership equivalence are checked in Lean.

The ordinary and whole-person spike routes use the existing fit planners and verified transformations. The registered membership check walks bounded indices and checks field slices and slot keys in place, without constructing logical field arrays or key tuples. Ordinary packed folds and the mixed rational equality and adjacent-slot reducers read tensor coordinates directly. On short calendars, shared native lag blocks also read packed operands directly and preserve their binary64 evaluation order. Native centered blocks also use packed coordinates, sharing the occupied source-row list. Ordinary slot-major blocks reuse exact slot lookups and preserve the zero operands and person reduction order. The short-calendar timing below measures native lag, not centered or slot-major throughput. The checked stability maps are unchanged. The Python/R fixture compares physical releases and reuses the retained draw for different readers. Python checks timed bit parity for duplicate, unsorted and gapped slots. During the original spike, public model calls still used the legacy path.

Ordinary formula fits now use the packed carrier in Python and R. The fold reads factor indicators directly from their integer lanes. The batch descriptor records which field each factor lane supplies. For a clipped formula, Lean computes and caches the clipped design field once per row. The standalone design transformation still produces logical rows for explicit composition. Packed grouped OLS, person-intercept, panel, and mixed covariance fits now also read fixed factors directly in the equality, sparse lag, and native calendar reducers. Packed calendar binding now requires an indexed executor for every physical block; custom logical-only blocks still work through the explicit logical program. Direct array estimator clipping now emits a packed numeric buffer after applying the existing row guard. The timings below do not benchmark that clipping stage or the grouped fixed-factor changes. They also predate direct packed operand reads for complete-window temporal regression, which retains slot indices rather than aligned numeric rows.

## Whole-person transport cost on macOS (reference fold)

Run each command in a separate process after the native build, with `PYTHONPATH=python` and `OPENDP_LEAN_LIBRARY=$PWD/build/libopendp.dylib`:

```bash
for timed in '' --timed; do
  for mode in legacy packed; do
    python experiments/moment_batch_transport.py "$mode" $timed --people 3072 --repetitions 5
  done
done
```

The workloads use 12,288 rows and 3,079 possible site groups. The timed version uses 4,096 slots with both adjacent observations and large gaps. The actual finite physical vectors agreed exactly at widths 13 and 21. Legacy uses the same exact decoded keys as the packed path in this experiment, so differences in private-key ranking do not confound the cost comparison.

| Workload | Transport | Host pack (ms) | Copy + decode (ms) | Membership (ms) | Checked reduction (ms) | Fit retained draw (ms) | Peak process RSS (MiB) |
|---|---|---:|---:|---:|---:|---:|---:|
| Grouped | Legacy | 2.75 | 15.85 | 69.76 | 289.13 | 2.98 | 126.17 |
| Grouped | Packed | 3.92 | 2.74 | 71.20 | 290.90 | 2.92 | 117.05 |
| Sparse timed | Legacy | 2.74 | 18.33 | 70.72 | 379.09 | 3.57 | 127.67 |
| Sparse timed | Packed | 6.36 | 3.00 | 72.48 | 386.03 | 3.62 | 118.86 |

Times are per-stage medians after a warmup. Checked reduction includes its own membership check and copies the small output back to the host; the table does not time unchecked execution or sum the separately measured membership column into the end-to-end path. RSS is the process high-water mark, including interpreter/runtime, host staging buffers, and coexisting transport and native data. It is not an allocation count or a phase-specific peak. In the sparse timed case, the Lean-side discrete staging and offsets can coexist with decoded columns during conversion (216 KiB of temporary word payload at this size); the benchmark does not isolate that instant.

Transport is cheaper by this measure, but the legacy fold still dominates, and this does not establish an end-to-end speedup for a migrated workload. At the time of the spike, native calendar blocks and complete-window temporal regression were still reference-only. Categorical fallback and injective tuple projection were still open at that point. Do not retire the old transport on this evidence. Before migration, measure phase-specific allocations and peak coexistence on the final traversal.

## Untimed whole-person indexed reduction on macOS

The indexed untimed fold traverses offsets in person and row order and supplies exact key and numeric readers to the existing rational reducer. It does not materialize the original key tuples or field arrays in the fold. Lean proves equality to the reference fold, including the final binary64 rounding. A rerun of the grouped and timed benchmarks reproduced all physical draws from before the change.

On the 12,288-row untimed workload (seven trials), indexed packed vs. current legacy took **297 vs. 304 ms** for checked reduction, **2.8 vs. 16.2 ms** for copy/decode, and **116 vs. 120 MiB** peak process RSS. The pre-change packed reference was **293 ms** and **117 MiB** on the same workload (five trials). These separate runs do not establish a reduction-speed improvement or isolate peak fold allocations.

## Phase allocation profiles on macOS

Run the same commands with `--profile` and a release build. This records one
extra trial after the warm timing/RSS run. Compare `legacy` and `packed` in
separate processes. To isolate the membership change, repeat `packed` against
the dylib from `28f73b6` using `OPENDP_LEAN_LIBRARY` (with that build's bindings
and Lean runtime next to it). The commands here used `--ordinary --people 8192`,
`--people 3072`, and `--timed --people 3072`, each with `--repetitions 7`.
Physical draws matched bit for bit for all three builds in each workload.

| Workload | Python-traced peak: pack, legacy → packed (KiB) | Python-traced peak: copy/decode, legacy → packed (KiB) | Lean membership heartbeats, legacy / packed before / packed now | Lean checked-reduction heartbeats, legacy / packed before / packed now |
|---|---:|---:|---:|---:|
| Ordinary | 6,667 → 549 | 13,916 → 2,125 | 1,763,624 / 1,829,160 / 1,501,483 | 3,991,890 / 3,270,997 / 2,943,320 |
| Untimed person | 4,461 → 337 | 8,349 → 937 | 661,336 / 713,560 / 563,035 | 2,865,840 / 2,782,896 / 2,632,371 |
| Sparse timed | 4,557 → 599 | 8,542 → 1,033 | 673,624 / 738,136 / 563,035 | 4,028,457 / 3,831,890 / 3,656,789 |

Each phase reports Python-traced live bytes at entry, exit and high-water,
relative to the start of tracing after fixture setup. Lean heartbeats count
allocation work on the calling thread, not bytes, peak live storage, or all
allocations. Checked reduction includes another membership check. The two
packed builds differed at membership and by exactly the same number of
heartbeats at checked reduction, as expected for an unchanged reducer.

The profiler also samples packed bulk-call returns while the input owners
and result are both live. It adds measured Python-traced bytes to the known
live native payload: the binary64 buffer (counted once), wire keys and
offsets, and the decoded `Nat` array slots once the carrier is constructed.

| Workload | Largest sampled coexistence (KiB) | Call | At packed constructor return (Python + native payload, KiB) |
|---|---:|---|---:|
| Ordinary | 2,125 | Numeric copy | 554 + 512 |
| Untimed person | 937 | Numeric copy | 342 + 432 |
| Sparse timed | 1,061 | Carrier decode | 437 + 624 |

These are sampled subtotals, **not** a whole-process or allocator peak.
They exclude pre-existing host allocations, native object headers, spare
capacity, boxed `Nat` payloads, and transient allocations inside native
calls. No comparable native live-byte ledger is provided for legacy list
carriers. Timing evidence and process RSS are reported separately below.
A small `xctrace record --template Allocations` pilot on macOS could not
attach to the Python process and produced no usable allocation trace. Live
native peaks, including Lean allocator activity, remain unmeasured.

## Live native blocks at phase boundaries on macOS

Use `--heap-profile` in a dedicated benchmark process to take live-block
snapshots via the mimalloc 3.4.5 main-heap visitor in the pinned Lean 4.36
runtime. An untimed extra trial visits the heap before and after the workload
phases and selected calls during carrier construction. The probe checks that
small, medium and 4 MiB allocations appear and disappear. The default-thread
visitor misses some large blocks on this runtime and is not sufficient. The
sampler uses allocator block sizes, not requested sizes, and subtracts a warm
baseline. It excludes free blocks, allocator pages and metadata outside the
blocks, other heaps, and non-mimalloc native allocations. Python bytes are
traced live bytes from the same call boundary, not the Python phase peak.

```bash
for order in 'legacy packed' 'packed legacy'; do
  for mode in $order; do
    python experiments/moment_batch_transport.py "$mode" --ordinary --people 8192 --heap-profile
    python experiments/moment_batch_transport.py "$mode" --people 3072 --heap-profile
    python experiments/moment_batch_transport.py "$mode" --timed --people 3072 --heap-profile
  done
done
```

The two process orders gave the following results (KiB, rounded). Each
workload's physical coordinates matched bit for bit across carriers, and
releasing each carrier returned the main heap to its measured baseline.

| Workload | Rows | Added live Lean blocks at membership entry, KiB (legacy → packed) | Largest sampled increase in simultaneous Python + Lean bytes, KiB (legacy → packed) |
|---|---:|---:|---:|
| Ordinary numeric | 32,768 | 4,096 → 576 | 17,018 → 2,191 |
| Untimed person | 12,288 | 2,184 → 364 | 8,786 → 971 |
| Sparse timed person | 12,288 | 2,472 → 476 | 9,662 → 1,168 |

The simultaneous samples were largest during construction, not after the
constructor's temporaries had been released. For packed ordinary and untimed
rows that was the float copy's return; for packed timed rows it was the carrier
constructor's return, with temporary wire bytes and decoded columns both live.
Membership and reduction returned with the same live block size as at entry;
that does **not** mean they allocated nothing. These are actual live-block
snapshots, not transient phase peaks, cumulative allocation totals, or
process RSS. Continuous allocator instrumentation would still be needed to
measure how much memory was live inside those calls.

A Linux ARM64 cross-check of the same sparse timed fixture (three timing
repetitions and one extra snapshot trial per carrier) also matched all 21
coordinates. The added live Lean bytes at membership entry were 2,472 → 476
KiB, and the largest simultaneous sample was 9,459 → 1,177 KiB. The host
allocator and traced bytes are platform-dependent; compare carriers within
one platform.

## Python encoder: direct numeric wire buffer

The Python batch encoder now validates each numeric field into an `array('d')`.
The native copy reads that buffer directly, instead of building a Python list
and then constructing a separate ctypes array. Joining discrete column buffers
also avoids an intermediate immutable `bytes` allocation. The native carrier,
its membership checks, and its plans are unchanged.

An encoding-only comparison on macOS used prepared logical rows and called
`_encode_moment_batch` with the same checked space on both versions. It excluded
DataFrame preparation, membership, reduction, and fitting. Ten untraced runs
per version alternated call order, with an extra untimed `tracemalloc` run per
version. All physical coordinates after encoding matched bit for bit.

| Workload | Rows | Median encoding (ms, old → new) | Traced Python peak (KiB, old → new) |
|---|---:|---:|---:|
| Ordinary formula | 32,768 | 30.69 → 27.45 | 2,138 → 543 |
| Sparse timed mixed formula | 12,288 | 17.44 → 16.02 | 1,359 → 753 |

These measurements isolate Python encoding; they are not end-to-end fitting
speedups or native allocation peaks.

## In-place packed membership on macOS

Compared two packed builds with the same reducer: the reference executable membership check reconstructed fields and key tuples per row, while the indexed check reads field slices and slot keys in place. Each build ran in its own process, with seven trials per workload; the second comparison reversed the build order. Physical draws matched bit for bit (widths 6, 13 and 21).

| Workload | Rows | Membership before → after (ms) | Checked reduction before → after (ms) | Peak RSS before → after (MiB) |
|---|---:|---:|---:|---:|
| Ordinary | 32,768 | 200–289 → 197–224 | 219–297 → 238–252 | 118.4–120.3 → 116.0–116.4 |
| Untimed person | 12,288 | 79–105 → 78–82 | 313–430 → 323–346 | 116.9–117.1 → 117.0–117.3 |
| Sparse timed | 12,288 | 77–80 → 72–93 | 414–437 → 407–487 | 117.7–118.0 → 118.2–118.3 |

Ranges are the two process medians (or high-water marks for RSS), not confidence intervals. Timings also moved for unchanged stages such as host packing. The ordinary workload used less peak process memory in both comparisons, but the runs do not establish a consistent checked-reduction speedup or measure phase-specific allocation counts or peak coexistence.

## Sparse timed indexed reduction on macOS

The sparse timed fold supplies exact slot keys and indexed features to the same adjacency and rational reduction code. It preserves duplicate-slot suppression, gaps and original encounter order. This sparse fixture has no native calendar lag blocks; the separate short-calendar workload exercises those blocks.

On the 12,288-row, 4,096-slot workload (seven trials), all 21 coordinates matched the pre-change draws exactly. Indexed packed vs. current legacy took **393 vs. 390 ms** for checked reduction, **3.1 vs. 18.4 ms** for copy/decode, and **118 vs. 127 MiB** peak process RSS. The pre-change packed reference was **385 ms** and **119 MiB** (five trials). As with the untimed run, this does not establish faster reduction or isolate phase-specific allocations.

## Short-calendar native lag on macOS

Run `python experiments/moment_batch_transport.py {legacy,packed} --dense-timed --people 3072`
(one mode per process). Five possible slots and a four-row cap select the native lag blocks.
All 21 physical coordinates matched bit for bit across both carriers and both builds.
In one sequential comparison with seven warm trials per process, checked reduction was
**450 ms** for indexed packed, **468 ms** for the previous packed evaluator (`51a6681`),
and **462 ms** for current legacy. Packed process RSS was **124.9 vs. 124.8 MiB**;
current legacy was **134.8 MiB**. An earlier baseline-only run was substantially slower
for both carriers, so the timings do not establish a repeatable speedup. RSS and these
phase timings do not identify live native allocation peaks.

## Larger sparse timed workload on Linux ARM64

The sparse fixture uses 4,096 time slots and 3,079 distinct site keys. Run each
mode in a fresh process after the native build, using `PYTHONPATH=python` and
`OPENDP_LEAN_LIBRARY=$PWD/build/libopendp.so`. Each size ran in legacy, packed,
packed, legacy order to check for order effects.

```bash
for people in 12288 49152; do
  for mode in legacy packed packed legacy; do
    python3 experiments/moment_batch_transport.py "$mode" --timed --people "$people" --repetitions 2
  done
done
```

At `1dd14cc`, the 49,152-row runs used 292.54–292.66 MiB peak process RSS for
legacy and 260.59–260.66 MiB for packed. At 196,608 rows with the default
8 MiB Linux stack, legacy aborted in the row-width zip during decode, and packed
aborted in the rational grouped sum during checked reduction. With a 32 MiB
stack, both finished at 444.85–445.73 MiB for legacy and 368.22–382.41 MiB for
packed. All 21 physical coordinates matched bit for bit at each size.

The legacy decoder now uses a tail-recursive zip. After fixing the grouped
sum, the same fixture exposed another recursive sum in sparse lag reduction.
Both reductions now accumulate exact rationals with tail-recursive folds.
Lean proves equality with the original sums before binary64 rounding.

After the fixes, both transports completed with the default 8 MiB stack and
matched all 21 baseline coordinates bit for bit. Peak process RSS was lower
for packed at both sizes.

| Rows | Legacy peak RSS (MiB) | Packed peak RSS (MiB) |
|---:|---:|---:|
| 49,152 | 292.94 | 265.02 |
| 196,608 | 483.90–483.97 | 373.48 |

These ranges are the observed high-water marks across the two processes per
transport. They include the host and native runtime together. The benchmark
does not isolate transient native allocations within a phase.

## Ordinary indexed reduction on macOS

Run `python experiments/moment_batch_transport.py MODE --ordinary --people 8192 --repetitions 7`, with each mode in a separate process. The 32,768-row regression produced the same six physical coordinates on all paths. The pre-indexed packed run is from the transport spike (`a0d6f60`).

| Path | Host pack (ms) | Copy + decode (ms) | Membership (ms) | Checked reduction (ms) | Fit retained draw (ms) | Peak process RSS (MiB) |
|---|---:|---:|---:|---:|---:|---:|
| Legacy | 6.75 | 22.29 | 185.90 | 207.65 | 0.97 | 138.08 |
| Packed, reference | 2.95 | 6.16 | 189.44 | 212.28 | 0.95 | 122.59 |
| Packed, indexed | 2.84 | 5.95 | 192.68 | 209.49 | 0.92 | 118.81 |

The indexed fold passes the realized row count and an indexed coordinate reader to the same certified scalar/tensor program. It constructs neither a logical row dataset nor an array of row indices. This does not eliminate per-row membership checks or tensor operands for cross contractions. Most reduction time on this particular workload is membership checking; the indexed fold did not produce a clear checked-reduction speedup. Peak process RSS fell further, but does not isolate fold allocations. Lean proves equality of the binary64 computations, and native tests also compare bits for multi-lane input, including cancellation, a subnormal lane, and empty input.
