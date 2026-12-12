# External computation experiment

No universal computation DSL. An ideal deterministic function has a
stability theorem. A replacement native function can reuse the theorem
if exact correspondence is proved. For external numerical kernels,
the reusable distance triangle bound transfers ideal sensitivity s to
s + 2E when a uniform implementation error E is certified.

The example clips each record's gradient in a real normed vector space
and sums; one add/remove record changes the ideal aggregate by at most C.
The row function must be fixed across neighboring inputs. The concrete
PyTorch example is squared-loss linear regression at public fixed w,
using either an explicit gradient formula or vmap of per-row autodiff.
Both preserve the data-parallel computation model; neither is certified
for private input. The exact real semantics and floating-point kernel
error contract have NOT been connected to the PyTorch implementation.

Local CPU benchmark, Torch 2.10.0, one thread, 100000 x 32 float32:
formula 5.394 ms median, autodiff 7.002 ms median, observed L2 difference
from float64 reference 0.0018977, observed single-row deletion difference
1.00006199 despite C=1. The float64 reference is not an exact oracle.
These observations are not certified bounds. No tensor handle API or
GPU transfer is implemented; the prototype keeps computation in Torch.
A production backend must enforce its actual contract, input validity,
numerical behavior, and private-side-effect isolation. Never expose raw
private aggregates outside the trusted compute boundary.
