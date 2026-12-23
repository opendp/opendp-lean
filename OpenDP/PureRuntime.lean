module

public import OpenDP.PureCore
public import OpenDP.Samplers

public section

/-!
# Runtime boundary of the pure core

`Measurement.private'` is a statement about `world`, the protocol whose
transitions are `Observable.step`. That protocol models an analyst who can
only send queries to handles. A pure `Queryable` value is not such a handle:
its state can be reused, and a `Random` can be run on a tape of the caller's
choice. This module is the boundary that the theorem assumes, as private
fields are in OpenDP's Rust library. It hands out only handles, and it

* executes exactly `Observable.step` on the root state of each release.
  The root state, the queryable and the states of all its descendants, is
  held in one cell. A child handle is the parent's port with `.inr (k, ·)`
  applied, not a cell of its own;
* owns the randomness. Every step is sampled from the runtime's entropy
  source; a sampler that runs out of bytes is resumed on an extended tape
  (`Sampler.resume`), never restarted. Host calls go to the registered
  `Host`, in program order;
* poisons the cell when a step fails. The step's state is lost and every
  handle of the release refuses from then on. Nothing is restored.

Lean code that imports `OpenDP.PureCore` can still call `Measurement.invoke`,
`Random.run` or `Queryable.eval` directly. The boundary is what this module
hands out, not something enforced against such code.
-/

namespace OpenDP.PureCore.Runtime

open Compact (Sampler Cursor)

set_option warningAsError true

/-! ## Trusted size erasure

A root state that contains queryables lives in `Type 1`, and so does a port
whose queries are measurements. `IO.Ref` holds only `Type`, and `IO` returns
only `Type`. `Box` is the one trusted primitive that bridges the gap. It is
deliberately opaque: no equation such as `get (mk a) = a` is stated, since a
small type retracting onto a large one is the shape of a size paradox.
Logically `get` returns an arbitrary value; only the compiled code passes
values through. Nothing in this module is proved, and no proof may depend
on it. -/

opaque BoxCarrier : NonemptyType.{0}

/-- A value of any universe, stored as a closure so that it is always a heap
    object at runtime. A structure rather than a definition, so that `Box A`
    and `Box B` are distinct types. -/
structure Box (α : Type u) : Type where
  private ofRaw ::
  private raw : BoxCarrier.type

private instance : Nonempty (Box α) := ⟨⟨Classical.choice BoxCarrier.property⟩⟩

private unsafe def Box.mkImpl (a : α) : Box α := unsafeCast fun (_ : Unit) => a

private unsafe def Box.getImpl [Inhabited α] (b : Box α) : α := (unsafeCast b : Unit → α) ()

@[implemented_by Box.mkImpl] opaque Box.mk (a : α) : Box α

@[implemented_by Box.getImpl] opaque Box.get [Inhabited α] (b : Box α) : α

/-! ## Entropy -/

/-- How samplers are driven. `invoke` uses `ofHandle` on the system source;
    `ofFill` exists so that tests can control the bytes. Each draw starts from an
    empty tape and appends fresh bytes whenever the sampler suspends. -/
structure Entropy where
  draw : {A : Type} → Sampler A → IO A

/-- The certified buffered driver on an open source. -/
def Entropy.ofHandle (h : IO.FS.Handle) : Entropy where
  draw p := do return (← p.runBuffered h ⟨ByteArray.empty, 0, Nat.zero_le _⟩).1

private def fillLoop (fill : IO ByteArray) (p : Sampler A) (s : p.State) (c : Cursor) : IO A := do
  match p.step s c with
  | .inl (a, _) => return a
  | .inr (next, rest) =>
    let bytes ← fill
    if bytes.size == 0 then throw (IO.userError "entropy source exhausted")
    let buffer := rest.bytes.extract rest.pos rest.bytes.size ++ bytes
    fillLoop fill p next ⟨buffer, 0, Nat.zero_le _⟩
partial_fixpoint

/-- Draw from a caller-supplied byte source, extending the tape chunk by
    chunk exactly as `ofHandle` does. For tests. -/
def Entropy.ofFill (fill : IO ByteArray) : Entropy where
  draw p := fillLoop fill p p.initial ⟨ByteArray.empty, 0, Nat.zero_le _⟩

/-! ## Host components -/

/-- Implementations of host components, by name. The privacy theorems
    apply to execution only if every implementation follows this rule:

    * its reply depends only on its argument;
    * it keeps no state across calls, including a cached copy of the input;
    * it draws fresh randomness on each call, shared with no other
      component and not taken from the runtime's entropy source.

    Two honest components that share randomness or state can leak together;
    the model treats each call as an independent draw. -/
abbrev Host := String → Int → IO Int

/-- No host components: every call fails. -/
def Host.none : Host := fun name _ => throw (IO.userError s!"no host component {name}")

/-- Execute a program: samples from the entropy source, calls to the host,
    in program order. A host reply its component does not accept fails the
    execution. The result may be large, so it is passed to `finish` rather
    than returned. -/
def drive {A : Type u} {R : Type} (entropy : Entropy) (host : Host) (finish : A → IO R) :
    Random A → IO R
  | .pure a => finish a
  | .sample p k => do drive entropy host finish (k (← entropy.draw p))
  | .call c a k => do
    let r ← host c.name a
    unless c.accepts r do
      throw (IO.userError s!"host component {c.name} replied {r}, outside its declared range")
    drive entropy host finish (k r)

/-! ## Cells -/

/-- A cell is idle with its state, held by a step in progress, or poisoned
    after a failed step. -/
inductive Cell (S : Type u) where
  | ready (state : Box S)
  | running
  | poisoned

private inductive Taken (S : Type u) where
  | state (state : Box S)
  | busy
  | poisoned

/-- Send one query to the cell. `none` means the cell is poisoned. A step in
    progress on another thread makes this throw without touching the cell.
    If sampling or a host call fails, the cell is poisoned and the error
    rethrown. -/
private def send {S : Type u} [Inhabited S] {Q : Type v} {B : Type}
    (entropy : Entropy) (host : Host) (cell : IO.Ref (Cell S))
    (step : S → Q → Random (S × B)) (q : Q) : IO (Option B) := do
  let taken ← cell.modifyGet fun
    | .ready s => (Taken.state s, .running)
    | .running => (.busy, .running)
    | .poisoned => (.poisoned, .poisoned)
  match taken with
  | .busy => throw (IO.userError "release busy")
  | .poisoned => return none
  | .state s =>
    try
      drive entropy host (fun next => do
        cell.set (.ready (Box.mk next.1))
        return some next.2) (step s.get q)
    catch e =>
      cell.set .poisoned
      throw e

/-! ## Runtime forms of outputs -/

/-- A port sends one observation query; `none` means the release refuses
    everything because its cell is poisoned. -/
abbrev Port (T : Type u) [Observable.{u, v, w} T] :=
  Observable.Query T → IO (Option (Observable.Answer T))

/-- The runtime form of an output type. A plain value is read once; a
    queryable becomes a handle. -/
class Live (T : Type u) [Observable.{u, v, w} T] where
  Out : Type
  attach : Port T → IO Out

/-- A plain value is read in full, once. -/
instance (T : Type) [Inhabited T] : Live T where
  Out := T
  attach port := do
    match ← port () with
    | some t => return t
    | none => throw (IO.userError "release failed")

/-- Why a query got no answer. Rust reports each as an error. -/
inductive Refusal where
  /-- The queryable declined this query, such as a child its accountant
      cannot charge or a child off its input space. -/
  | refused
  /-- The odometer queryable refuses every query from now on, as a filter
      does once a query would have left its budget. -/
  | exhausted
  /-- A step of the release failed. Every handle of the release refuses. -/
  | poisoned
  deriving Repr, BEq, DecidableEq

/-- A live queryable: a port into the root cell of its release. -/
structure Handle (Q : Type u) (A : Type v) [Observable.{v, va, wa} A] where
  private ofBox ::
  private port : Box (Port (Queryable Q A))

/-- Wraps a port the caller already holds; it grants no other access. -/
def Handle.ofPort {Q : Type u} {A : Type v} [Observable.{v, va, wa} A]
    (port : Port (Queryable Q A)) : Handle Q A :=
  ⟨Box.mk port⟩

private instance {T : Type u} [Observable.{u, v, w} T] : Inhabited (Port T) :=
  ⟨fun _ => pure none⟩

/-- Attach the child `k` of a queryable or odometer release, given how to
    send it a query through the parent's port. -/
private def attachChild {A : Type v} [Observable.{v, va, wa} A] [Live A]
    (send : Observable.Query A → IO (Option (Option (Observable.Answer A)))) : IO (Live.Out A) :=
  Live.attach (T := A) fun q' => do
    match ← send q' with
    | some (some b) => return some b
    | _ => return none

/-- Ask one query. A released output is attached as a child of this
    handle, routed through the same root cell. -/
def Handle.eval {Q : Type u} {A : Type v} [Observable.{v, va, wa} A] [Live A]
    (h : Handle Q A) (q : Q) : IO (Except Refusal (Live.Out A)) := do
  let port := h.port.get
  match ← port (.inl q) with
  | some (some (.inl k)) =>
    .ok <$> attachChild (A := A) fun q' => do
      return (← port (.inr (k, q'))).map fun
        | some (.inr b) => some b
        | _ => none
  | some _ => return .error .refused
  | none => return .error .poisoned

instance {Q : Type u} {A : Type v} [Observable.{v, va, wa} A] [Live A] :
    Live (Queryable Q A) where
  Out := Handle Q A
  attach port := return Handle.ofPort port

/-- A release on one side of a sum. The analyst chose the measurement, so
    it knows the side and reads the release as that side. Reading the wrong
    side sees only the other side's default answers. -/
structure Either (A : Type ua) (B : Type ub) [Observable.{ua, va, wa} A]
    [Observable.{ub, vb, wb} B] [Inhabited (Observable.Answer A)]
    [Inhabited (Observable.Answer B)] where
  private ofBox ::
  private port : Box (Port (A ⊕ B))

section Either

variable {A : Type ua} {B : Type ub} [Observable.{ua, va, wa} A] [Observable.{ub, vb, wb} B]
  [Inhabited (Observable.Answer A)] [Inhabited (Observable.Answer B)]

/-- Wraps a port the caller already holds; it grants no other access. -/
def Either.ofPort (port : Port (A ⊕ B)) : Either A B := ⟨Box.mk port⟩

/-- Read the release as its left side. -/
def Either.left [Live A] (e : Either A B) : IO (Live.Out A) :=
  let port := e.port.get
  Live.attach (T := A) fun q => do
    match ← port (.inl q) with
    | some (.inl a) => return some a
    | _ => return none

/-- Read the release as its right side. -/
def Either.right [Live B] (e : Either A B) : IO (Live.Out B) :=
  let port := e.port.get
  Live.attach (T := B) fun q => do
    match ← port (.inr q) with
    | some (.inr b) => return some b
    | _ => return none

instance : Live (A ⊕ B) where
  Out := Either A B
  attach port := return Either.ofPort port

end Either

/-! ## Invocation -/

variable {D K : Type} [Domain D] [Metric K] [MetricSpace D K]

private instance [Observable.{u, v, w} T] : Inhabited (Observable.State T) :=
  ⟨Observable.default⟩

namespace Testing

/-- Invoke on a chosen entropy source. Whoever chooses the source chooses the
    tape and can replay a release, as with `Random.run`; the runtime owns the
    randomness only through `invoke`. For tests. -/
def invokeWith {TO : Type u} [Observable.{u, v, w} TO] [Live TO]
    (entropy : Entropy) (host : Host) (m : Measurement D K TO) (x : ValidInput m.inputDomain) :
    IO (Live.Out TO) :=
  drive entropy host (fun o => do
    let cell ← IO.mkRef (Cell.ready (Box.mk (Observable.start o)))
    Live.attach (T := TO) (send entropy host cell Observable.step)) (m.invoke x)

/-- `interact` on a chosen entropy source. For tests. -/
def interactWith {TO : Type u} [Observable.{u, v, w} TO] {R : Type}
    (entropy : Entropy) (host : Host) (m : Measurement D K TO) (x : ValidInput m.inputDomain)
    (analyst : Analyst (Observable.Query TO) (Observable.Answer TO)) (n : Nat)
    (result : History (Observable.Query TO) (Observable.Answer TO) → R) : IO R :=
  drive entropy host (fun h => return result h) (m.interact x analyst n)

end Testing

/-- Invoke a measurement. The runtime owns the entropy source, the root
    cell and every handle of the release. `host` implements the host
    components the release calls. -/
def invoke {TO : Type u} [Observable.{u, v, w} TO] [Live TO]
    (m : Measurement D K TO) (x : ValidInput m.inputDomain) (host : Host := Host.none) :
    IO (Live.Out TO) := do
  Testing.invokeWith (.ofHandle (← Entropy.openSource)) host m x

/-- Run an analyst against a release with the runtime's own entropy, in one
    draw of `Measurement.interact`, whose transcript law is private by
    `Measurement.interact_private`. No cell or handle is involved. A history
    whose queries are large cannot be returned from `IO`, so `result`
    reduces it to what the caller needs. -/
def interact {TO : Type u} [Observable.{u, v, w} TO] {R : Type}
    (m : Measurement D K TO) (x : ValidInput m.inputDomain)
    (analyst : Analyst (Observable.Query TO) (Observable.Answer TO)) (n : Nat)
    (result : History (Observable.Query TO) (Observable.Answer TO) → R)
    (host : Host := Host.none) : IO R := do
  Testing.interactWith (.ofHandle (← Entropy.openSource)) host m x analyst n result

/-! ## Odometers -/

/-- A live odometer queryable: a port into the root cell of its release.
    Invocations and loss queries are both `Observable.step` on that cell. -/
structure OdometerHandle (Q : Type u) (A : Type v) [Observable.{v, va, wa} A] (QU : Type) where
  private ofBox ::
  private port : Box (Port (OdometerQueryable Q A QU))

namespace OdometerHandle

variable {Q : Type u} {A : Type v} [Observable.{v, va, wa} A] {QU : Type}

/-- Wraps a port the caller already holds; it grants no other access. -/
def ofPort (port : Port (OdometerQueryable Q A QU)) : OdometerHandle Q A QU :=
  ⟨Box.mk port⟩

/-- Whether the queryable refuses every query from now on. -/
def exhausted (h : OdometerHandle Q A QU) : IO (Except Refusal Bool) := do
  match ← h.port.get (.inr (.inr ())) with
  | some (.inr (.inr b)) => return .ok b
  | some _ => return .error .refused
  | none => return .error .poisoned

/-- Ask one query. A released output is attached as a child of this
    handle, routed through the same root cell. A refusal is reported as
    `exhausted` if the queryable is exhausted right after it. That is a
    second step on the cell: a query from another thread in between can
    only exhaust the queryable, so the reason may be `exhausted` where the
    refusal itself was not. -/
def invoke [Live A] (h : OdometerHandle Q A QU) (q : Q) : IO (Except Refusal (Live.Out A)) := do
  let port := h.port.get
  match ← port (.inl (.inl q)) with
  | some (.inl (some (.inl k))) =>
    .ok <$> attachChild (A := A) fun q' => do
      return (← port (.inl (.inr (k, q')))).map fun
        | .inl (some (.inr b)) => some b
        | _ => none
  | some _ =>
    match ← h.exhausted with
    | .ok true => return .error .exhausted
    | .ok false => return .error .refused
    | .error e => return .error e
  | none => return .error .poisoned

/-- The privacy loss so far at input distance `d`, as OpenDP's
    `privacy_loss`. `none` means no loss is certified at `d`. -/
def privacyLoss (h : OdometerHandle Q A QU) (d : QU) : IO (Except Refusal (Option PrivacyGuarantee)) := do
  match ← h.port.get (.inr (.inl d)) with
  | some (.inr (.inl g)) => return .ok g
  | some _ => return .error .refused
  | none => return .error .poisoned

end OdometerHandle

instance {Q : Type u} {A : Type v} [Observable.{v, va, wa} A] {QU : Type} :
    Live (OdometerQueryable Q A QU) where
  Out := OdometerHandle Q A QU
  attach port := return OdometerHandle.ofPort port

/-- Release an odometer on a chosen entropy source. An odometer has no
    privacy contract of its own: its release is unbounded. For tests. -/
def Testing.invokeOdometerWith {Q : Type u} {A : Type v} [Observable.{v, va, wa} A]
    (entropy : Entropy) (host : Host) (o : Odometer D K Q A) (x : ValidInput o.inputDomain) :
    IO (OdometerHandle Q A (Metric.Distance K)) :=
  drive entropy host (fun q => do
    let cell ← IO.mkRef (Cell.ready (Box.mk (Observable.start q)))
    Live.attach (T := OdometerQueryable Q A (Metric.Distance K))
      (send entropy host cell Observable.step)) (o.invoke x)

/-- Release an odometer, as OpenDP's `invoke` on an odometer. The release
    reports its loss and admits queries without bound; to bound it, release
    `makePrivacyFilter o d_in budget` instead. -/
def invokeOdometer {Q : Type u} {A : Type v} [Observable.{v, va, wa} A]
    (o : Odometer D K Q A) (x : ValidInput o.inputDomain) (host : Host := Host.none) :
    IO (OdometerHandle Q A (Metric.Distance K)) := do
  Testing.invokeOdometerWith (.ofHandle (← Entropy.openSource)) host o x

end OpenDP.PureCore.Runtime
