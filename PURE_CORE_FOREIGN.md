# Pure core: foreign components

Status: proposal, unvalidated. Extension of [PURE_CORE.md](PURE_CORE.md).
The core does not depend on this document. Everything here is expected to
change with the spike. Lean signatures are unchecked sketches.

## Problem

At the baseline `ForeignCallback` is declared as a pure
`Value → Option Value` (`OpenDP/Dynamic/Core.lean`) while calling into the
host. It sits inside user domains, user metrics and foreign maps, so
admission and descriptor comparison are not actually pure, and the compiler
may duplicate, drop or reorder the calls. A foreign callback also cannot be
embedded in `Compact.Sampler`, whose executable definition is a pure cursor
transition.

Yet one submitted measurement such as

```text
compose([builtin, foreign, pair(builtin, foreign), filter])
```

must be evaluated by one implementation, preserving execution order,
conditional sampling, failures and startup observations.

## Rules

- Every foreign operation is a call by `ComponentId`. No value contains a
  function that runs foreign code.
- Ledgers store data: tabulated costs, identifiers, or the pure Lean maps of
  built-ins.
- A foreign request carries an identifier. How the core's `Request` type is
  extended (a wrapping type in this layer, or a parameter) is open.

## Contracts

Verification of a user-defined component is conditional. That is not
vacuity, provided the condition is about the component only.

| Component | External contract |
|---|---|
| Transformation | A fixed, total, stable function with no observable private side effects |
| Ordinary measurement | A fixed conditional kernel satisfying its map, realized on every invocation given prior execution |
| Postprocessor | Depends only on permitted observations and public information |
| Interactive measurement | A stateful protocol satisfying the interactive contract at its declared map |
| Public accounting operation | A fixed function, independent of private execution history |

Contracts are stated against a **history-dependent environment**: a foreign
measurement is modelled as a function from prior execution and input to a
law, and its contract is

```
∀ h x, eval h x = K x
```

- The history is the full prior execution, including every callback's inputs
  and unreleased outputs, not the public transcript.
- Contracts constrain observable behaviour only. Caching and buffer reuse
  are permitted.
- The contract is about a **model** of the callback. That the registered
  callback behaves as its model is part of native realization.
- A runtime check is defence in depth. An output-domain check does not
  discharge totality: a failure that depends on private data is a release.

**Public accounting operations** are foreign privacy maps and stability
maps, descriptor and distance comparisons, and reporting callbacks. A map
that consults private execution history can leak through a report even when
the measurement's output satisfies the fixed-kernel condition.

**Proof shape.** A foreign object's theorem is `contract → private`, the
same shape as the baseline's `checked : Premise obligation → Sound`. What
differs: the premise is one of the fixed schemas above, it names a
registered component, and no built-in can acquire one.

**Negative examples.** Three constructions must provably violate their
contracts:

- **Shared randomness.** `M₁(x) = R`, `M₂(x) = R ⊕ x`. Each is marginally
  zero-DP; together they reveal `x`.
- **Leaking transformation.** A transformation retains a private intermediate
  that a later callback releases.
- **Data-dependent map.** A measurement always returns zero, retains its
  input, and uses it to choose between two valid bounds when its map is
  later queried.

## Host-owned values

Private data is often a host object, such as a data frame, and so is the
output of a user transformation. At runtime these are opaque tokens; their
meaning comes from the component's model.

Rule: **an opaque token is never an observation.** It may appear in call
arguments and in state. Anything a built-in consumes or the analyst sees is
decoded to `Data` at the boundary, and that decoding is part of the foreign
transformation's contract.

## Trial findings

A first host-called measurement is implemented (`PureCore/Foreign.lean`,
`PURE_CORE.md`). It answers the question this section was written for:

- `Random` is a finite tree of sample and call nodes, not the `Resumable`
  machine below. Its law and normalization follow by structural recursion,
  so no call bound is needed. The sequencing law `Random.bind_law` is about
  ten lines.
- A host component's law cannot live inside the program. A measurement has
  to be constructible without a proof about the host, and a compositor's
  proof has to cover every child that could be submitted. So laws come from
  an environment, and every theorem quantifies over environments.
- An environment must meet every component's claim. Each component
  therefore carries a proof that its claim can be met, otherwise no
  environment exists and every theorem would be vacuous. The builders
  supply that proof themselves: a measurement's map is clamped field by
  field, and a transformation's stability map by `DistanceClamp`, so a
  constant reply meets the claim. A host transformation's caller gives that
  constant as a sample, checked for membership in the output domain.
- A check the model does not need can still run: `Component.accepts`
  rejects host replies outside the declared range at runtime, poisoning
  the release.
- Execution walks the tree in program order: draws go to the entropy source
  and calls to a host function. There is no suspension protocol yet,
  because the host is called synchronously from the runtime.

**Open decision: host data and host queryables.** The fixed-law model fits
a host-implemented queryable only if its state travels through each call
as data: the call takes the state and the query and returns the next state
and the answer. Decide this together with the generic data type that
replaces `Int` for host arguments and replies.

**Tried: one output type indexed by depth.** `Output n = Int ⊕ Deep n`,
where `Deep 0` is empty and `Deep (n+1)` is a queryable, or a privacy
filter's odometer queryable, whose queries are measurements with output
`Output n`. The experiment (`tests/pure_depth.lean`)
found:

- The family is defined by recursion on `n` and stays in `Type 1`, with
  `Observable.{1, 1, 1}` at every level. Level 0 is `Int ⊕ PEmpty`, not a
  lifted `Int`, so data sits on the left at every level and `Measurement.inl`
  lifts it without new proofs.
- The builders are parametric in the level: `m.inl` at any level, a
  compositor at any level ≥ 1 by `makeAdaptiveComposition (TO := Output n)`
  then `.inr`. Privacy needs nothing new, since `private'` is a field.
- The runtime's `Live` instance is defined by the same recursion. A
  level-2 session (compositor, inner compositor, Laplace) runs.
- A measurement built at one level is not one at another: a queryable's
  query type is contravariant, so a level-1 compositor cannot be lifted
  to level 2. A binding can instead hold a builder with a minimum level,
  `(min, fun n (h : min ≤ n) => …)`, and instantiate it when it is
  submitted to a handle of level `n+1`. This also ran.

So the binding's single type can be "a measurement at any level from
`min`", with releases at `Output n` and handles tagged by level.

## Resumable machines (superseded by the trial)

A composite containing a foreign call is a pure machine that yields at the
call, as `Sampler`'s `Chunk` already yields for an entropy refill.

```lean
inductive Yield (A S : Type)
  | done (a : A)
  | call (c : ComponentId) (arg : Data) (resume : S)

structure Resumable (A : Type) where
  State : Type
  calls : Nat                                   -- bound on the number of calls
  start : Sampler (Yield A State)
  resume : State → Data → Sampler (Yield A State)
  bounded : …                                   -- no run yields more than `calls` times
```

- The shell performs the call and resumes. The executed object is the pure
  definition; the trusted part is one small loop.
- The law is defined by folding the machine against the environment. This is
  the core's `Machine` with the foreign component in the analyst's seat. It
  is not a syntax tree.
- The call bound is required: without it neither the law nor its
  normalization is defined. One bound is a restriction, since `bind` can
  select a continuation whose number of calls depends on the sampled result.
  Statically assembled pipelines satisfy it and are the supported case.
- An ill-typed reply is a declared failure value.

**Sequencing law.** The decisive result:

```lean
law env (p.bind f) = (law env p).bind (fun a => law env (f a))
```

under the fixed-kernel contracts and the uniform call bound. From it follow
the substitution lemma (the law equals the chain of `Law.bind` with each
model kernel substituted at its call sites) and the reduction to the
sampler's law when there are no calls. The lemma is stated on laws, not
samplers, because a foreign model has no sampler. If the law is short, the
kept composition theorems apply unchanged. If it is not, resumable machines
are a second semantics and the design fails.

**Built-ins do not go through resumable machines.** A foreign-free composite
stays a sampler.

Rejected: writing combinators once against draw and call and instantiating
them at laws and at the release monad. The proof would concern one
instantiation and execution another, with no parametricity theorem to link
them. It is the baseline's `MeasurementEffect F S` again.

## Suspension protocol

| Suspension | Budget status | Argument |
|---|---|---|
| Public preparation (map, comparison) | Uncharged | Public data only |
| Authorized private computation | Charged | May be private |

A cost cannot be charged before it is obtained. A submission with a foreign
map suspends for preparation, then is admitted against a snapshot, as
`reserveBudgetQueryWith` already does: the commit is rejected if the
generation has moved.

**Resumptions are single-use.** The reservation ticket enforces:

- exactly one successful consumption of each suspension;
- binding to the owner, the generation and the expected component;
- rejection of stale, duplicated and mismatched resumptions;
- no repeated private execution after a rejection.

This is accounting policy, stated as pure transitions and machine-checked.
Physical atomicity is trusted.

**Suspension traffic is private.** The trusted execution environment, the
registered component and the analyst are distinct parties. A charged
suspension can carry the private input or an unprivatized intermediate, and
the sequence and identity of calls can depend on private data. The driving
loop therefore belongs to the trusted environment: it is binding-internal,
it counts toward the trusted shell, and nothing it receives is exposed
through the public API.

**Failure and abandonment.** A suspended handle is busy, so further
submissions are rejected. A host exception, or freeing a suspension without
resuming it, poisons the handle with the charge kept.

## Costs and reports

A filter evaluates a submitted map at its one fixed distance, so a foreign
cost is tabulated once at admission, before that measurement's private
computation runs. This narrows the data-dependent-map attack (a map cannot
read what its own measurement retained) and does not remove it (it can read
what an earlier foreign measurement retained).

For a ledger containing a foreign submission, a report at any distance other
than the admission distance is rejected as a usage error.

## Dependencies

Each object carries a runtime-visible list of the foreign components it
depends on and their declared contracts, derived from the construction, with
a theorem that the listed contracts suffice. Built-ins have an empty list.

- The dependencies of a transcript are cumulative over submissions: a filter
  built from built-ins can later admit a foreign measurement.
- Verification dependencies are not accounting provenance. A foreign map
  evaluated for a submission that is then denied has influenced an
  observable response, so every evaluated foreign operation is recorded,
  admitted or not.

## Claim

| Claim | Remaining assumptions |
|---|---|
| Mixed machine privacy | Hypotheses naming each foreign component's model contract |
| Native execution realizes the machine | The core's assumptions, and each callback behaves as its model |

`#print axioms` shows only that no axiom was added. The hypotheses are read
from the theorem statement and must match the dependency list.

Reentrant callbacks that access live handles are outside the verified
observation model.

## Spike

Gates Phase B. It does not gate the core's Phase A.

1. **Compositional semantics.** `Resumable`, its law against an environment,
   and the sequencing law. `compose([builtin, foreign])` with a closed
   privacy theorem under the foreign contract is the smoke test.
2. **Suspension behaviour.** Pure transitions for both kinds of suspension
   with the single-use properties proved, and a host-driven loop that keeps
   suspension traffic out of the public API.

The sequencing law is the two-day item. The box for the whole spike is to be
set before starting.

**Kill criterion.** Reconsider the representation if:

- the sequencing law is not short;
- the single-use properties cannot be stated on the existing reservation
  transitions;
- the loop cannot be kept free of policy.

## Phase B

- Resumption at a foreign interface (to be designed).
- A user-defined measurement under its contract, submitted to a filter.
- A user transformation feeding a built-in measurement, with a host-owned
  intermediate that is never an observation.
- Mixed composition inside one submitted measurement: built-in and foreign
  operands, a nested pair of both, and a filter.
- A mixed composition returning both an ordinary value and a live handle.
- Rejection of a report at another distance once a foreign submission is in
  the ledger.
- Poisoning on a failed or abandoned suspension, with the charge kept.
- The three negative examples.

Acceptance, in addition to the core's: mixed computations need only named
component contracts, and the dependency list is preserved exactly by
composition and admission.

## Deferred

- A general shared-state oracle model.
- A foreign callback that itself submits queries.
- Yielding a call at report time, to allow reports at other distances.
