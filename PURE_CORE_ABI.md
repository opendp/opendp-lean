# Pure core: foreign function interface

Status: built-in pilot available in [`ffi/pure_core.h`](ffi/pure_core.h)
and `opendp.pure_core`; the generic ABI and Phase B below remain proposed.
The pilot opens an integer Laplace filter, or a parent that admits capped
filters, under pure DP (`dp:ε`) or approximate zCDP (`zcdp:ρ:δ`). Budgets
are exact rationals parsed into the verified accountants; invalid budgets
are refused before allocation. `submit` and `report` return opaque tagged
replies; Python decodes their payloads without computing charges or keeping
a ledger. Report distances outside the advertised map are refused by the
verified `reportAt`, not by the shell. Busy and infrastructure failures have
their own tags and are outside the mathematical observation model.

## Phase A: minimum surface

- **Entry points:** `submit`, `report`, `free`.
- **Outcome.** Every entry point returns a tagged outcome, not a status
  integer. Phase A distinguishes three cases, and the type is left open for
  extension:

  | Outcome | Charged | Handle after |
  |---|---|---|
  | Released | Yes | Live |
  | Denied | No | Live |
  | Charged failure | Yes | Live, or poisoned after an infrastructure failure |
  | Busy | No | Live; another submission holds the handle |

- **Accounting is native only.** Every report comes from the native ledger.
  The host-side allocation reports in Python and R are a second accounting
  implementation and are removed for migrated cases.
- **Entropy interface.** The shell takes entropy through one `fill` function
  (buffer in, bytes out, no handle). The interface is fixed in Phase A so
  the trusted shell is measured against its final form. Implementing `fill`
  with a platform primitive in place of opening `/dev/urandom` by path is a
  separate issue.
- **Trusted shell.** Entropy, cell ownership, atomic mutation and transport.
  It makes no policy decisions.

## Phase B: resumption

Requires [PURE_CORE_FOREIGN.md](PURE_CORE_FOREIGN.md).

- **Resumption is the primitive, not callbacks.** A submission can return
  "call component `c` with this argument" to the host, and the host calls
  `resume` with the reply. No Lean frame is on the stack during host code.
  This removes callback retain and release, interpreter-lock re-entry and
  thread attachment inside callbacks.
- **Driving loop.** Each binding has one small loop. It is part of the
  trusted execution environment and counts toward the trusted shell, since
  it sees private suspension traffic. A C convenience loop can sit on top.
- **Full outcome type.**

  | Outcome | Charged | Handle after |
  |---|---|---|
  | Released | Yes | Live |
  | Denied | No | Live |
  | Declared failure | Yes | Live |
  | Infrastructure failure | Yes | Poisoned |
  | Usage error | No | Live |
  | Suspended for preparation | No | Live; commit checks the generation |
  | Suspended for private computation | Yes | Busy until resumed |

- **Generic interactive surface:** `submit`, `resume`, `report`,
  `dependencies`, `free`, and a version handshake. The dependency list and
  the guarantee are readable through it.

## Later options

- **Reentrancy detection.** A host callback can submit to another live
  handle while it holds a suspension. That is outside the verified model and
  nothing prevents it. The shim could record which thread holds an
  outstanding suspension and reject a submission from that thread to any
  other handle. It catches the accidental case, not a determined one.

## Separate issues

Not part of this design:

- the cost of marking newly created object graphs on each crossing;
- releasing a handle from a thread that has not been attached.
