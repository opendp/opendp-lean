# OpenDP Lean

[![main CI](https://github.com/opendp/opendp-lean/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/opendp/opendp-lean/actions/workflows/ci.yml?query=branch%3Amain)

OpenDP Lean is an open research project exploring the implementation of the
[OpenDP framework](https://github.com/opendp/opendp) in [Lean](https://lean-lang.org/),
a programming language and interactive theorem prover. It investigates how
differentially private algorithms, their privacy accounting, and their
mathematical proofs can be developed together in a single language.

The prototype includes native bindings for Python, R and Rust, drawing on
the design of the [OpenDP Library](https://docs.opendp.org/).

## Status

> [!WARNING]
> **Research prototype only. Do not use this software to protect private data
> or rely on its outputs for privacy guarantees.**
>
> This repository is made available for research and experimentation with
> synthetic or public data. It is not a supported release of OpenDP, a
> drop-in replacement for OpenDP, or a commitment to a future OpenDP
> implementation.
>
> There are no commitments to API or ABI compatibility, feature parity,
> releases, support, maintenance, or security fixes. Any part of the
> implementation may change or be discontinued without notice.

For the supported OpenDP Library, see
[OpenDP](https://github.com/opendp/opendp) and its
[documented limitations](https://docs.opendp.org/en/stable/api/user-guide/limitations.html).

## Research directions

- Machine-checked stability and privacy contracts for executable computations.
- Verified sampling algorithms and certified numerical privacy accounting.
- Unified, directional privacy guarantees (MultiDP) and their composition.
- Native interoperability with external computation and host languages.

Formal proofs establish specific mathematical properties under stated
assumptions. They do not establish end-to-end security of the software or
eliminate the trusted execution boundary.

## Building from source

Linux is the primary experimental build and verification target. Install
[elan](https://github.com/leanprover/elan), Python 3 and Rust, then run
from the repository root:

```sh
lake build OpenDP
bash scripts/build-native.sh
```

To experiment with the Python bindings, run `PYTHONPATH=python python`
from the repository root in a separate environment from the regular
OpenDP package.

```python
import opendp.prelude as dp

space = (dp.int_domain(T=int), dp.absolute_distance())
measurement = space >> dp.m.then_laplace(scale=2.)

assert measurement.check(1, (0.5, 0.))
print(measurement(42))  # synthetic input
```

A context binds data to a native privacy accountant. Supply an explicit public
domain (or infer a supported domain when the data's type and structure are
public), and either split the budget into fixed allowances or omit the split to
use an adaptive privacy filter. A missing constructor parameter is calibrated
using public relation checks:

```python
context = dp.Context.compositor(
    42, dp.unit_of(absolute=1), dp.loss_of(epsilon=1.),
    domain=dp.int_domain(T=int), split_evenly_over=1,
)
query = context.query().laplace()
scale = query.param(bounds=(0., 4.))  # does not access the data
result = query.release(bounds=(0., 4.))  # spends the allocation
```

Fixed-allocation reports conservatively retain a reservation after an execution
error because private data may already have been accessed. Direct use of the
underlying `context.queryable` bypasses those reports. Filter contexts instead
report the native realized privacy loss. Use `dp.loss_of(epsilon=float("inf"))`
for an unbounded odometer, or release `context.query().compositor(...)` to
reserve a finite cap for a nested context. Public-parameter search is also
available as `dp.binary_search`, `dp.binary_search_param`, and
`dp.binary_search_chain`. Scikit-learn-style supported estimators are available
under `dp.sklearn` as well as the existing top-level shortcuts.

The R bindings can also be built with `bash scripts/build-r.sh` after
installing R and its development headers. See `?Context` in R for context and
query examples.

## Documentation

- [Bindings compatibility](BINDINGS_COMPATIBILITY.md): supported Context,
  search, multidp and estimator APIs and their current boundaries.
- [Mathematical privacy review](PRIVACY_DEFINITIONS.md) and
  [execution correspondence review](EXECUTION_DEFINITIONS.md): specifications
  requiring human review and the external trust boundary.
- [Technical notes](TECHNICAL.md): mathematical framework, native interfaces,
  verification and trusted execution assumptions.
- [Pure-core pilot](PURE_CORE.md): executable Lean sampler machines and the
  experimental Python `opendp.pure_core.open_filter` path.
- [Numerical experiments](NUMERICS.md): certified numerical arithmetic.
- [Lean source](OpenDP/): definitions, implementations and proofs.
- [Integration tests](tests/): examples of the experimental interfaces.
- [A Programming Framework for OpenDP](https://opendp.org/files/2025/11/opendp_programming_framework_11may2020_1_01.pdf):
  the conceptual framework underlying the research.

## Naming convention

Prefer the names used by the OpenDP library in public APIs, documentation,
examples, and new code. Use a different name when it makes a meaningful
semantic distinction clearer, and document how it relates to OpenDP.

For example, use `make_chain_mt` for chaining a transformation into a
measurement, and `make_composition` for composing measurements on the same
input. Use `pair` when referring to the tuple-returning binary helper.

## Feedback

Research discussion and feedback are welcome through
[GitHub issues](https://github.com/opendp/opendp-lean/issues).
There is no commitment to respond to issues or maintain the prototype.
