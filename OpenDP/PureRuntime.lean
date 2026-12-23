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

/-- Implementations of host components, by name. An exception is a
    failure: the program receives `none`, as the model's reply law does,
    and the exception's text is dropped. The privacy theorems apply to
    execution only if every implementation follows this rule:

    * its reply, or its failure, depends only on its argument;
    * it keeps no state across calls, including a cached copy of the input;
    * it draws fresh randomness on each call, shared with no other
      component and not taken from the runtime's entropy source.

    Two honest components that share randomness or state can leak together;
    the model treats each call as an independent draw. -/
abbrev Host := String → Int → IO Int

/-- No host components: every call fails. -/
def Host.none : Host := fun name _ => throw (IO.userError s!"no host component {name}")

/-- Execute a program: samples from the entropy source, calls to the host,
    in program order. A host exception is the reply `none`. A reply its
    component does not accept fails the execution, and the message names
    only the component: the reply may depend on the private data. The
    result may be large, so it is passed to `finish` rather than returned. -/
def drive {A : Type u} {R : Type} (entropy : Entropy) (host : Host) (finish : A → IO R) :
    Random A → IO R
  | .pure a => finish a
  | .sample p k => do drive entropy host finish (k (← entropy.draw p))
  | .call c a k => do
    let r ← try some <$> host c.name a catch _ => pure none
    unless c.accepts r do
      throw (IO.userError s!"host component {c.name} gave a reply outside its declared range")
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

/-- Run one step on the cell, then `after` on the new state and the
    answer, while the cell is still held. `none` means the cell is
    poisoned. A step in progress on another thread makes this throw
    without touching the cell. If sampling, a host call or `after` fails,
    the cell is poisoned and the error rethrown. -/
private def withCell {S : Type u} [Inhabited S] {B X : Type}
    (entropy : Entropy) (host : Host) (cell : IO.Ref (Cell S))
    (step : S → Random (S × B)) (after : S → B → IO X) : IO (Option X) := do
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
        let x ← after next.1 next.2
        cell.set (.ready (Box.mk next.1))
        return some x) (step s.get)
    catch e =>
      cell.set .poisoned
      throw e

/-! ## Slots

Each release, and each handle a release hands out, has a cell of its own.
A query to a handle runs on that handle's cell only, so handles are
independent: no query routes through an ancestor, and a failure poisons one
cell. This executes the model's protocol because a queryable reads its
registry of handles only through its length
(`Queryable.observe_inl_registry`, `OdometerQueryable.observe_own_registry`)
and a query to handle `k` steps only that handle's state, by its own
`Observable.step` (`Queryable.observe_inr_registry`,
`OdometerQueryable.observe_inr_registry`). The parent's copy of a handle's
state is its start state, never read again. -/

/-- Exclusive access to the observation state of one release: run a step
    on it, and `after` on the new state while it is held. `none` means the
    release is poisoned. -/
structure Slot (T : Type u) [Observable.{u, v, w} T] where
  private ofBox ::
  private box : Box ({B X : Type} → (Observable.State T → Random (Observable.State T × B)) →
    (Observable.State T → B → IO X) → IO (Option X))

private instance [Observable.{u, v, w} T] : Inhabited (Observable.State T) :=
  ⟨Observable.default⟩

namespace Slot

variable {T : Type u} [Observable.{u, v, w} T]

private instance : Inhabited ({B X : Type} → (Observable.State T → Random (Observable.State T × B)) →
    (Observable.State T → B → IO X) → IO (Option X)) :=
  ⟨fun _ _ => pure none⟩

/-- A slot that refuses everything. -/
def dead : Slot T := ⟨Box.mk fun _ _ => pure none⟩

instance : Inhabited (Slot T) := ⟨dead⟩

/-- Run a step, and `after` on the new state while it is held. -/
def run {B X : Type} (slot : Slot T) (step : Observable.State T → Random (Observable.State T × B))
    (after : Observable.State T → B → IO X) : IO (Option X) :=
  slot.box.get step after

/-- A new cell holding `s`. -/
private def ofState (entropy : Entropy) (host : Host) (s : Observable.State T) : IO (Slot T) := do
  let cell ← IO.mkRef (Cell.ready (Box.mk s))
  return ⟨Box.mk fun step after => withCell entropy host cell step after⟩

/-- Send one observation query and return its answer. -/
def send (slot : Slot T) (q : Observable.Query T) : IO (Option (Observable.Answer T)) :=
  slot.run (fun s => Observable.step s q) fun _ b => pure b

end Slot

/-- Where a release draws its randomness and calls its host components. -/
structure Context where
  entropy : Entropy
  host : Host

instance : Inhabited Context :=
  ⟨⟨⟨fun _ => throw (IO.userError "no entropy")⟩, Host.none⟩⟩

/-! ## Runtime forms of outputs -/

/-- The runtime form of an output type. A plain value is read once; a
    queryable becomes a handle. -/
class Live (T : Type u) [Observable.{u, v, w} T] where
  Out : Type
  attach : Entropy → Host → Slot T → IO Out

/-- A plain value is read in full, once. -/
instance (T : Type) [Inhabited T] : Live T where
  Out := T
  attach _ _ slot := do
    match ← slot.send () with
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
  /-- A step of the release failed. Every later query to it is refused. -/
  | poisoned
  deriving Repr, BEq, DecidableEq

/-- The new handle `k` of a registry, moved into a cell of its own. -/
private def spawn {A : Type v} [Observable.{v, va, wa} A] (entropy : Entropy) (host : Host)
    (registry : List (Observable.State A)) (k : Nat) : IO (Slot A) :=
  Slot.ofState entropy host (registry[k]?.getD Observable.default)

/-- A live queryable: the slot of its release. -/
structure Handle (Q : Type u) (A : Type v) [Observable.{v, va, wa} A] where
  private ofBox ::
  private slot : Box (Slot (Queryable Q A))
  private ctx : Box Context

/-- Ask one query. A released output gets a cell of its own. -/
def Handle.eval {Q : Type u} {A : Type v} [Observable.{v, va, wa} A] [Live A]
    (h : Handle Q A) (q : Q) : IO (Except Refusal (Live.Out A)) := do
  let child ← h.slot.get.run (fun s => Observable.step s (.inl q)) fun s a =>
    match a with
    | some (.inl k) => some <$> spawn h.ctx.get.entropy h.ctx.get.host s.2 k
    | _ => pure none
  match child with
  | some (some c) => .ok <$> Live.attach h.ctx.get.entropy h.ctx.get.host c
  | some none => return .error .refused
  | none => return .error .poisoned

/-- Wraps a slot the caller already holds; it grants no other access. -/
def Handle.ofSlot {Q : Type u} {A : Type v} [Observable.{v, va, wa} A]
    (slot : Slot (Queryable Q A)) (ctx : Context) : Handle Q A :=
  ⟨Box.mk slot, Box.mk ctx⟩

instance {Q : Type u} {A : Type v} [Observable.{v, va, wa} A] [Live A] :
    Live (Queryable Q A) where
  Out := Handle Q A
  attach entropy host slot := return Handle.ofSlot slot ⟨entropy, host⟩

/-- A release on one side of a sum. The analyst chose the measurement, so
    it knows the side and reads the release as that side. Reading the wrong
    side sees only the other side's default answers. -/
structure Either (A : Type ua) (B : Type ub) [Observable.{ua, va, wa} A]
    [Observable.{ub, vb, wb} B] [Inhabited (Observable.Answer A)]
    [Inhabited (Observable.Answer B)] where
  private ofBox ::
  private slot : Box (Slot (A ⊕ B))
  private ctx : Box Context

section Either

variable {A : Type ua} {B : Type ub} [Observable.{ua, va, wa} A] [Observable.{ub, vb, wb} B]
  [Inhabited (Observable.Answer A)] [Inhabited (Observable.Answer B)]

/-- The left side of a sum release, on the same cell. A step on a release
    of the other side is refused. -/
private def Slot.left (slot : Slot (A ⊕ B)) : Slot A :=
  ⟨Box.mk fun step after => do
    let r ← slot.run (B := Option _) (X := Option _)
      (fun s => match s with
        | .inl a => (step a).map fun (a', b) => (.inl a', some b)
        | .inr _ => Random.pure (s, none))
      (fun s b => match s, b with
        | .inl a, some b => some <$> after a b
        | _, _ => pure none)
    return r.join⟩

/-- The right side of a sum release, on the same cell. -/
private def Slot.right (slot : Slot (A ⊕ B)) : Slot B :=
  ⟨Box.mk fun step after => do
    let r ← slot.run (B := Option _) (X := Option _)
      (fun s => match s with
        | .inr a => (step a).map fun (a', b) => (.inr a', some b)
        | .inl _ => Random.pure (s, none))
      (fun s b => match s, b with
        | .inr a, some b => some <$> after a b
        | _, _ => pure none)
    return r.join⟩

/-- Read the release as its left side. -/
def Either.left [Live A] (e : Either A B) : IO (Live.Out A) :=
  Live.attach (T := A) e.ctx.get.entropy e.ctx.get.host (Slot.left e.slot.get)

/-- Read the release as its right side. -/
def Either.right [Live B] (e : Either A B) : IO (Live.Out B) :=
  Live.attach (T := B) e.ctx.get.entropy e.ctx.get.host (Slot.right e.slot.get)

/-- Wraps a slot the caller already holds; it grants no other access. -/
def Either.ofSlot (slot : Slot (A ⊕ B)) (ctx : Context) : Either A B :=
  ⟨Box.mk slot, Box.mk ctx⟩

instance : Live (A ⊕ B) where
  Out := Either A B
  attach entropy host slot := return Either.ofSlot slot ⟨entropy, host⟩

end Either

/-! ## Invocation -/

variable {D K : Type} [Domain D] [Metric K] [MetricSpace D K]

namespace Testing

/-- Invoke on a chosen entropy source. Whoever chooses the source chooses the
    tape and can replay a release, as with `Random.run`; the runtime owns the
    randomness only through `invoke`. For tests. -/
def invokeWith {TO : Type u} [Observable.{u, v, w} TO] [Live TO]
    (entropy : Entropy) (host : Host) (m : Measurement D K TO) (x : ValidInput m.inputDomain) :
    IO (Live.Out TO) :=
  drive entropy host (fun o => do
    Live.attach (T := TO) entropy host (← Slot.ofState entropy host (Observable.start o))) (m.invoke x)

/-- `interact` on a chosen entropy source. For tests. -/
def interactWith {TO : Type u} [Observable.{u, v, w} TO] {R : Type}
    (entropy : Entropy) (host : Host) (m : Measurement D K TO) (x : ValidInput m.inputDomain)
    (analyst : Analyst (Observable.Query TO) (Observable.Answer TO)) (n : Nat)
    (result : History (Observable.Query TO) (Observable.Answer TO) → R) : IO R :=
  drive entropy host (fun h => return result h) (m.interact x analyst n)

end Testing

/-- Invoke a measurement. The runtime owns the entropy source, the cells
    and every handle of the release. `host` implements the host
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

/-- A live odometer queryable: the slot of its release. Invocations and
    loss queries are both `Observable.step` on its cell. -/
structure OdometerHandle (Q : Type u) (A : Type v) [Observable.{v, va, wa} A] (QU : Type) where
  private ofBox ::
  private slot : Box (Slot (OdometerQueryable Q A QU))
  private ctx : Box Context

namespace OdometerHandle

variable {Q : Type u} {A : Type v} [Observable.{v, va, wa} A] {QU : Type}

/-- Whether the queryable refuses every query from now on. -/
def exhausted (h : OdometerHandle Q A QU) : IO (Except Refusal Bool) := do
  match ← h.slot.get.send (.inr (.inr ())) with
  | some (.inr (.inr b)) => return .ok b
  | some _ => return .error .refused
  | none => return .error .poisoned

/-- Ask one query. A released output gets a cell of its own. A refusal is
    followed, in the same hold of the cell, by asking whether the queryable
    is exhausted, which says why it was refused. -/
def invoke [Live A] (h : OdometerHandle Q A QU) (q : Q) : IO (Except Refusal (Live.Out A)) := do
  let r ← h.slot.get.run
    (B := (ConcurrentAnswer (Observable.Answer A) ⊕ (Option PrivacyGuarantee ⊕ Bool)) × Bool)
    (fun s => (Observable.step s (.inl (.inl q))).bind fun (s, a) =>
      match a with
      | .inl (some _) => Random.pure (s, (a, false))
      | _ => (Observable.step s (.inr (.inr ()))).map fun (s, e) =>
        (s, (a, match e with | .inr (.inr b) => b | _ => false)))
    fun s (a, exhausted) =>
      match a with
      | .inl (some (.inl k)) => (Except.ok ∘ some) <$> spawn h.ctx.get.entropy h.ctx.get.host s.2 k
      | .inl (some (.inr _)) => pure (.ok none)
      | _ => pure (.error (if exhausted then Refusal.exhausted else .refused))
  match r with
  | some (.ok (some c)) => .ok <$> Live.attach h.ctx.get.entropy h.ctx.get.host c
  | some (.ok none) => return .error .refused
  | some (.error e) => return .error e
  | none => return .error .poisoned

/-- The privacy loss so far at input distance `d`, as OpenDP's
    `privacy_loss`. `none` means no loss is certified at `d`. The loss is
    what a filter reads; it is not itself a proved guarantee of what has
    been released. -/
def privacyLoss (h : OdometerHandle Q A QU) (d : QU) : IO (Except Refusal (Option PrivacyGuarantee)) := do
  match ← h.slot.get.send (.inr (.inl d)) with
  | some (.inr (.inl g)) => return .ok g
  | some _ => return .error .refused
  | none => return .error .poisoned

end OdometerHandle

/-- Wraps a slot the caller already holds; it grants no other access. -/
def OdometerHandle.ofSlot {Q : Type u} {A : Type v} [Observable.{v, va, wa} A] {QU : Type}
    (slot : Slot (OdometerQueryable Q A QU)) (ctx : Context) : OdometerHandle Q A QU :=
  ⟨Box.mk slot, Box.mk ctx⟩

instance {Q : Type u} {A : Type v} [Observable.{v, va, wa} A] {QU : Type} :
    Live (OdometerQueryable Q A QU) where
  Out := OdometerHandle Q A QU
  attach entropy host slot := return OdometerHandle.ofSlot slot ⟨entropy, host⟩

/-- Release an odometer on a chosen entropy source. An odometer has no
    privacy contract of its own: its release is unbounded. For tests. -/
def Testing.invokeOdometerWith {Q : Type u} {A : Type v} [Observable.{v, va, wa} A]
    (entropy : Entropy) (host : Host) (o : Odometer D K Q A) (x : ValidInput o.inputDomain) :
    IO (OdometerHandle Q A (Metric.Distance K)) :=
  drive entropy host (fun q => do
    Live.attach (T := OdometerQueryable Q A (Metric.Distance K)) entropy host
      (← Slot.ofState entropy host (Observable.start q))) (o.invoke x)

/-- Release an odometer, as OpenDP's `invoke` on an odometer. The release
    reports its loss and admits queries without bound; to bound it, release
    `makePrivacyFilter o d_in budget` instead. -/
def invokeOdometer {Q : Type u} {A : Type v} [Observable.{v, va, wa} A]
    (o : Odometer D K Q A) (x : ValidInput o.inputDomain) (host : Host := Host.none) :
    IO (OdometerHandle Q A (Metric.Distance K)) := do
  Testing.invokeOdometerWith (.ofHandle (← Entropy.openSource)) host o x

end OpenDP.PureCore.Runtime
