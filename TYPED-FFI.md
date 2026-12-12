# FFI architecture

The core's Space carries arbitrary carrier and distance types.
The boundary Spec independently selects a carrier-indexed DomainSpec and
MetricSpec, so invalid combinations cannot be represented. DecidableEq on
the dependent record checks the entire intermediate space. The equality
proof authorizes transport and is erased at runtime. The compiler emits
one shared generic chain and thenMeasurement implementation, not a product
of monomorphizations.

ffi/Describe.lean reads the actual types of Lean's odp_lean_ exports.
ffi/generate.py turns this manifest into a C header, wrappers, and typed
ctypes declarations. Unsupported ABI shapes fail the build. The shim
includes Lean's emitted C in the same translation unit to check the
low-level signatures as well. The mapping of Lean types to C handle
kinds is explicit in Describe.lean; no per-function table remains.
Bulk arrays and initialization remain handwritten.
The old homogeneous experimental ABI is removed on this branch.

Ownership: initialize once on one thread before concurrent use; attach
each foreign thread, detach when finished. Each returned handle is
owned, each input is borrowed. Retain before transferring an independent
ownership reference. Never release the last reference while a call is
in flight. Publish marks the reachable Lean object graph multi-threaded
before it can be shared; this assumes immutable objects or properly
synchronized mutable ones. The tests share immutable handles across four
foreign threads and exercise concurrent invocation and destruction.
No unloading or process reinitialization. The C memory boundary requires
valid pointers, lengths, and handle kinds; Python's generated ctypes
classes distinguish kinds. This is not a malicious-native-caller sandbox.
No claim about arbitrary foreign callbacks, Lean tasks or fork safety.

FloatArray uses one packed double copy per direction. No zero-copy
mutable foreign input is supported. The 100k-double identity benchmark
measures conversion, allocation and invocation rather than analytics.

Measurement still uses the verified four-seed finite-law experiment;
seeded invocation is TEST ONLY, not a private API. Integration with
a general normalized sampler and internal entropy remains outstanding.
No production wheel, Windows port, R bindings or complete error taxonomy.
