module

public import OpenDP.Dynamic.StateDefinitions
public import OpenDP.Samplers.Entropy
import all Std.Sync.Mutex
import all Init.Control.Except
import all Init.Control.StateRef
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

/-- A native mutex's underlying reference read, stated without exporting the reference. -/
@[no_expose] def nativeMutexRead (cell : Std.Mutex S) (s : S) (w u : Void IO.RealWorld) : Prop :=
  (ST.Ref.get (m := BaseIO) (Std.Mutex.ref cell)) w = .mk s u

/-- A native mutex's underlying reference write, stated without exporting the reference. -/
@[no_expose] def nativeMutexWrite (cell : Std.Mutex S) (s : S) (w u : Void IO.RealWorld) : Prop :=
  (ST.Ref.set (m := BaseIO) (Std.Mutex.ref cell) s) w = .mk () u

/-- Primitive heap semantics for the serialized use of a native mutex.
    The split between `idle` and `held` is the lock ownership boundary.
    No field mentions `mutexSnapshot`, `mutexTransition`, or a release. -/
structure NativeMutexPrimitives (cell : Std.Mutex S) where
  idle : S → Void IO.RealWorld → Prop
  held : S → Void IO.RealWorld → Prop
  lock : ∀ s w, idle s w → ∃ u, cell.mutex.lock w = .mk () u ∧ held s u
  read : ∀ s w, held s w → ∃ u, nativeMutexRead cell s w u ∧ held s u
  write : ∀ s t w, held s w → ∃ u, nativeMutexWrite cell t w u ∧ held t u
  unlock : ∀ s w, held s w → ∃ u, cell.mutex.unlock w = .mk () u ∧ idle s u

private theorem nativeSnapshot_eq (cell : Std.Mutex S) (f : S → A) {s : S} {w v u t : Void IO.RealWorld}
    (lock : cell.mutex.lock w = .mk () v) (read : nativeMutexRead cell s v u)
    (unlock : cell.mutex.unlock u = .mk () t) : mutexSnapshot cell f w = .mk (f s) t := by
  unfold nativeMutexRead at read
  change (let body : ST.Out IO.RealWorld A := match cell.mutex.lock w with
      | .mk _ v => match ST.Ref.get (m := BaseIO) (Std.Mutex.ref cell) v with
        | .mk s u => .mk (f s) u
    let finalized : ST.Out IO.RealWorld (A × Unit) := match body with
      | .mk a u => match cell.mutex.unlock u with
        | .mk b t => .mk (a,b) t
    match finalized with | .mk p t => ST.Out.mk p.1 t) = _
  simp only [lock,read,unlock]

private theorem nativeTransition_eq (cell : Std.Mutex S) (f : S → S × A) {s : S} {w v u t q : Void IO.RealWorld}
    (lock : cell.mutex.lock w = .mk () v) (read : nativeMutexRead cell s v u)
    (write : nativeMutexWrite cell (f s).1 u t) (unlock : cell.mutex.unlock t = .mk () q) :
    mutexTransition cell f w = .mk (f s).2 q := by
  unfold nativeMutexRead at read
  unfold nativeMutexWrite at write
  change (let body : ST.Out IO.RealWorld A := match cell.mutex.lock w with
      | .mk _ v => match ST.Ref.get (m := BaseIO) (Std.Mutex.ref cell) v with
        | .mk s u => match f s with
          | (slot,a) => match ST.Ref.set (m := BaseIO) (Std.Mutex.ref cell) slot u with
            | .mk _ t => .mk a t
    let finalized : ST.Out IO.RealWorld (A × Unit) := match body with
      | .mk a u => match cell.mutex.unlock u with
        | .mk b t => .mk (a,b) t
    match finalized with | .mk p t => ST.Out.mk p.1 t) = _
  simp only [lock,read]
  cases cost : f s with
  | mk slot a =>
    simp only [cost] at write
    simp only [write,unlock]

/-- The existing serial cell contract follows for the actual lock,
    reference access and unlock code used by native reservations. -/
def NativeMutexPrimitives.serial {cell : Std.Mutex S} (p : NativeMutexPrimitives cell) : SerialMutex cell where
  atState := p.idle
  snapshot f s w hw := by
    obtain ⟨v,lock,held⟩ := p.lock s w hw
    obtain ⟨u,read,held⟩ := p.read s v held
    obtain ⟨t,unlock,idle⟩ := p.unlock s u held
    exact ⟨t,nativeSnapshot_eq cell f lock read unlock,idle⟩
  transition f s w hw := by
    obtain ⟨v,lock,held⟩ := p.lock s w hw
    obtain ⟨u,read,held⟩ := p.read s v held
    obtain ⟨t,write,held⟩ := p.write s (f s).1 u held
    obtain ⟨q,unlock,idle⟩ := p.unlock (f s).1 t held
    exact ⟨q,nativeTransition_eq cell f lock read write unlock,idle⟩

/-- Local preservation laws for an ambient heap observation. For a different
    live mutex, these are disjointness obligations, not consequences of the
    public routing labels. -/
structure NativeMutexFrames (cell : Std.Mutex S) (ambient : Void IO.RealWorld → Prop) : Prop where
  lock : ∀ {w u}, cell.mutex.lock w = .mk () u → ambient w → ambient u
  read : ∀ {s w u}, nativeMutexRead cell s w u → ambient w → ambient u
  write : ∀ {s w u}, nativeMutexWrite cell s w u → ambient w → ambient u
  unlock : ∀ {w u}, cell.mutex.unlock w = .mk () u → ambient w → ambient u

/-- The actual read-only wrapper preserves any frame preserved by each of
    its native operations. -/
theorem NativeMutexFrames.snapshot {cell : Std.Mutex S} {ambient} (p : NativeMutexFrames cell ambient) :
    snapshotFrame cell ambient := by
  intro A f w t a prior call
  cases lock : cell.mutex.lock w with
  | mk token v =>
    cases token
    cases read : ST.Ref.get (m := BaseIO) (Std.Mutex.ref cell) v with
    | mk s u =>
      cases unlock : cell.mutex.unlock u with
      | mk token q =>
        cases token
        have eq := nativeSnapshot_eq cell f lock (show nativeMutexRead cell s v u from read) unlock
        have same : q = t := congrArg ST.Out.state (eq.symm.trans call)
        exact same ▸ p.unlock unlock (p.read (show nativeMutexRead cell s v u from read) (p.lock lock prior))

/-- The actual transition wrapper preserves other cells when its lock,
    reference read/write and unlock preserve their shared frame. -/
theorem NativeMutexFrames.transition {cell : Std.Mutex S} {ambient} (p : NativeMutexFrames cell ambient) :
    transitionFrame cell ambient := by
  intro A f w q a prior call
  cases lock : cell.mutex.lock w with
  | mk token v =>
    cases token
    cases nativeRead : ST.Ref.get (m := BaseIO) (Std.Mutex.ref cell) v with
    | mk s u =>
      have read : nativeMutexRead cell s v u := nativeRead
      cases nativeWrite : ST.Ref.set (m := BaseIO) (Std.Mutex.ref cell) (f s).1 u with
      | mk token t =>
        cases token
        have write : nativeMutexWrite cell (f s).1 u t := nativeWrite
        cases unlock : cell.mutex.unlock t with
        | mk token q' =>
          cases token
          have eq := nativeTransition_eq cell f lock read write unlock
          have same : q' = q := congrArg ST.Out.state (eq.symm.trans call)
          exact same ▸ p.unlock unlock (p.write write (p.read read (p.lock lock prior)))

/-- The two allocations performed by `Std.Mutex.new`, exposing only their
    results as propositions, not an unlocked accessor to the new reference. -/
@[no_expose] def NativeMutexAllocation (initial : S) (cell : Std.Mutex S)
    (w v u : Void IO.RealWorld) : Prop :=
  IO.mkRef initial w = .mk (Std.Mutex.ref cell) v ∧
  Std.BaseMutex.new v = .mk cell.mutex u

/-- The exact native mutex allocated by startup is built from the reference
    and lock returned by those two primitive calls, in that order. -/
theorem nativeMutexNew_path (initial : S) {cell : Std.Mutex S} {w u : Void IO.RealWorld}
    (call : Std.Mutex.new initial w = .mk cell u) : ∃ v, NativeMutexAllocation initial cell w v u := by
  change (match IO.mkRef initial w with
    | .mk ref v => match Std.BaseMutex.new v with
      | .mk lock t => ST.Out.mk (Std.Mutex.mk ref lock) t) = _ at call
  cases refCall : IO.mkRef initial w with
  | mk ref v =>
    cases lockCall : Std.BaseMutex.new v with
    | mk lock t =>
      simp only [refCall,lockCall] at call
      cases call
      exact ⟨v,refCall,lockCall⟩

/-- Lift individual reference and lock allocation frames to the exact
    `Std.Mutex.new` used to start a bounded child. This also applies to its
    entropy offset frame: neither primitive consumes from the source. -/
theorem nativeMutexNew_frame (initial : S) (P : Void IO.RealWorld → Prop)
    (refFrame : ∀ {r v t}, IO.mkRef initial v = .mk r t → P v → P t)
    (lockFrame : ∀ {l v t}, Std.BaseMutex.new v = .mk l t → P v → P t)
    {cell : Std.Mutex S} {w u : Void IO.RealWorld} (call : Std.Mutex.new initial w = .mk cell u)
    (prior : P w) : P u := by
  obtain ⟨_,refCall,lockCall⟩ := nativeMutexNew_path initial call
  exact lockFrame lockCall (refFrame refCall prior)

/-- Reduce a startup allocation certificate to the two native allocation
    results. Initialization and freshness are checked at a realized entry,
    and the serial mutex is derived from the primitive heap semantics. -/
def FramedChildAllocation.ofNative {H : Type} [DecidableEq H] (before : List (Option H)) (initial : S)
    (ambient : Void IO.RealWorld → Prop) (name : Std.Mutex S → H)
    (heap : (cell : Std.Mutex S) → NativeMutexPrimitives cell)
    (initialized : ∀ w v u cell, ambient w → NativeMutexAllocation initial cell w v u → (heap cell).idle initial u)
    (fresh : ∀ w v u cell, ambient w → NativeMutexAllocation initial cell w v u →
      ∀ k : Nat, before[k]? ≠ some (some (name cell))) : FramedChildAllocation S H before initial ambient where
  name := name
  mutex cell := (heap cell).serial
  initialized w u cell prior call := by
    obtain ⟨v,path⟩ := nativeMutexNew_path initial call
    exact initialized w v u cell prior path
  fresh w u cell prior call := by
    obtain ⟨v,path⟩ := nativeMutexNew_path initial call
    exact fresh w v u cell prior path

/-- Identify the reference used by a native mutex without exporting an accessor.
    The type travels with the reference, as it does in the live roster. -/
@[no_expose] def NativeMutexSameRef (a : Std.Mutex S) (b : Std.Mutex T) : Prop :=
  (⟨S,Std.Mutex.ref a⟩ : (U : Type) × IO.Ref U) = ⟨T,Std.Mutex.ref b⟩

/-- Apply a proof-side name function to the actual reference visited by the
    mutex wrapper, rather than to an arbitrary public label. -/
@[no_expose] def nativeMutexRefName (name : (U : Type) → IO.Ref U → H) (cell : Std.Mutex S) : H :=
  name S (Std.Mutex.ref cell)

theorem NativeMutexSameRef.name_eq {a : Std.Mutex S} {b : Std.Mutex T}
    (same : NativeMutexSameRef a b) (name : (U : Type) → IO.Ref U → H) :
    nativeMutexRefName name a = nativeMutexRefName name b :=
  congrArg (fun p : (U : Type) × IO.Ref U => name p.1 p.2) same

theorem NativeMutexSameRef.refl (cell : Std.Mutex S) : NativeMutexSameRef cell cell := by
  unfold NativeMutexSameRef
  rfl

/-- Use the identity of the allocated reference for proof-side names.
    Name freshness only needs evidence from `IO.mkRef`; allocation of the
    subsequent lock cannot change which reference the wrapper stores. -/
def FramedChildAllocation.ofReference {H : Type} [DecidableEq H]
    (before : List (Option H)) (initial : S) (ambient : Void IO.RealWorld → Prop)
    (name : (U : Type) → IO.Ref U → H)
    (heap : (cell : Std.Mutex S) → NativeMutexPrimitives cell)
    (initialized : ∀ w v u cell, ambient w → NativeMutexAllocation initial cell w v u → (heap cell).idle initial u)
    (fresh : ∀ {w v ref}, ambient w → IO.mkRef initial w = .mk ref v →
      ∀ k : Nat, before[k]? ≠ some (some (name S ref))) : FramedChildAllocation S H before initial ambient :=
  .ofNative before initial ambient (nativeMutexRefName name) heap initialized
    (by
      intro w v u cell prior path
      unfold NativeMutexAllocation at path
      exact fresh prior path.1)

@[simp] theorem FramedChildAllocation.ofReference_name {H : Type} [DecidableEq H]
    {before : List (Option H)} {initial : S} {ambient : Void IO.RealWorld → Prop}
    (name : (U : Type) → IO.Ref U → H) (heap initialized fresh) (cell : Std.Mutex S) :
    (FramedChildAllocation.ofReference before initial ambient name heap initialized fresh).name cell =
      nativeMutexRefName name cell := rfl

/-- The observable part of the primitive heap. `none` denotes a reference
    or lock not present in the world. A lock value of `true` means held. -/
structure HeapView (World : Type) (Ref : Type → Type) (Lock : Type) where
  value : (S : Type) → Ref S → World → Option S
  locked : Lock → World → Option Bool

abbrev NativeHeapView := HeapView (Void IO.RealWorld) IO.Ref Std.BaseMutex

/-- Observe the budget value together with the lock state of that exact
    native wrapper. This predicate does not export its private reference. -/
@[no_expose] def NativeHeapView.atMutex (view : NativeHeapView) (cell : Std.Mutex S)
    (held : Bool) (s : S) (w : Void IO.RealWorld) : Prop :=
  view.value S (Std.Mutex.ref cell) w = some s ∧ view.locked cell.mutex w = some held

@[no_expose] abbrev HeapView.atMutex (view : NativeHeapView) (cell : Std.Mutex S)
    (held : Bool) (s : S) (w : Void IO.RealWorld) : Prop :=
  NativeHeapView.atMutex view cell held s w

/-- Successful source operations preserve observed idle cells on the same
    world in which the source is opened and read. -/
structure EntropyHeap (steps : Entropy.SourceSteps World Handle) {Slot Cell : I → Type}
    (idle : ∀ i, Cell i → Slot i → World → Prop) : Prop where
  openMutex : ∀ i cell s w h u, steps.openSource w h u → idle i cell s w → idle i cell s u
  readMutex : ∀ i cell s h req w bytes u, steps.read h req w bytes u → idle i cell s w → idle i cell s u

abbrev NativeEntropyHeap (Slot : I → Type) (view : NativeHeapView) :=
  EntropyHeap Entropy.nativeSourceSteps (fun (i : I) (c : Std.Mutex (Slot i)) => view.atMutex c false)

/-- Frames at the boundaries of complete serialized mutex calls. Unlike
    primitive-step frames, they do not observe a lock during the call. -/
structure NativeMutexCallFrames (cell : Std.Mutex S) (ambient : Void IO.RealWorld → Prop) : Prop where
  snapshot : snapshotFrame cell ambient
  transition : transitionFrame cell ambient

theorem NativeMutexFrames.calls {cell : Std.Mutex S} {ambient} (f : NativeMutexFrames cell ambient) :
    NativeMutexCallFrames cell ambient := ⟨f.snapshot,f.transition⟩

/-- The physical reference types and mutations used by one execution.
    An ordinary released value needs no entry in this scope. -/
structure NativeHeapScope where
  tracks : Type → Prop
  initial : {S : Type} → S → Prop
  writes : {S : Type} → S → S → Prop

/-- Successful primitive steps, retaining the input and output worlds. -/
structure HeapSteps (World : Type) (Ref : Type → Type) (Lock : Type) where
  lock : Lock → World → World → Prop
  unlock : Lock → World → World → Prop
  get : {S : Type} → Ref S → World → S → World → Prop
  set : {S : Type} → Ref S → S → World → World → Prop
  mkRef : {S : Type} → S → World → Ref S → World → Prop
  mkLock : World → Lock → World → Prop

def nativeHeapSteps : HeapSteps (Void IO.RealWorld) IO.Ref Std.BaseMutex where
  lock l w u := l.lock w = .mk () u
  unlock l w u := l.unlock w = .mk () u
  get r w s u := (ST.Ref.get (m := BaseIO) r) w = .mk s u
  set r t w u := (ST.Ref.set (m := BaseIO) r t) w = .mk () u
  mkRef s w r u := IO.mkRef s w = .mk r u
  mkLock w l u := Std.BaseMutex.new w = .mk l u

/-- Primitive observations limited to the selected heap. A write needs an
    observed old value and an allowed successor. -/
structure HeapStepsWithin (step : HeapSteps World Ref Lock) (view : HeapView World Ref Lock)
    (scope : NativeHeapScope) : Prop where
  lock : ∀ l w u, view.locked l w = some false → step.lock l w u →
    view.locked l u = some true ∧
    (∀ k, k ≠ l → view.locked k u = view.locked k w) ∧
    (∀ S, scope.tracks S → ∀ r, view.value S r u = view.value S r w)
  unlock : ∀ l w u, view.locked l w = some true → step.unlock l w u →
    view.locked l u = some false ∧
    (∀ k, k ≠ l → view.locked k u = view.locked k w) ∧
    (∀ S, scope.tracks S → ∀ r, view.value S r u = view.value S r w)
  get : ∀ S, scope.tracks S → ∀ (r : Ref S) w s u, step.get r w s u →
    (∀ t, view.value S r w = some t → s = t) ∧
    (∀ T, scope.tracks T → ∀ q, view.value T q u = view.value T q w) ∧
    (∀ k, view.locked k u = view.locked k w)
  set : ∀ S, scope.tracks S → ∀ (r : Ref S) s t w u,
    view.value S r w = some s → scope.writes s t → step.set r t w u →
    view.value S r u = some t ∧
    (∀ T, scope.tracks T → ∀ (q : Ref T), (⟨T,q⟩ : (A : Type) × Ref A) ≠ ⟨S,r⟩ →
      view.value T q u = view.value T q w) ∧
    (∀ k, view.locked k u = view.locked k w)
  mkRef : ∀ S, scope.tracks S → ∀ (s : S), scope.initial s → ∀ r w u, step.mkRef s w r u →
    view.value S r w = none ∧ view.value S r u = some s ∧
    (∀ T, scope.tracks T → ∀ (q : Ref T), (⟨T,q⟩ : (A : Type) × Ref A) ≠ ⟨S,r⟩ →
      view.value T q u = view.value T q w) ∧
    (∀ k, view.locked k u = view.locked k w)
  mkLock : ∀ l w u, step.mkLock w l u →
    view.locked l w = none ∧ view.locked l u = some false ∧
    (∀ k, k ≠ l → view.locked k u = view.locked k w) ∧
    (∀ S, scope.tracks S → ∀ r, view.value S r u = view.value S r w)

abbrev NativeHeapStepsWithin := HeapStepsWithin nativeHeapSteps

/-- Allocation initializes its cell and preserves earlier tracked cells.
    Both native identities are fresh relative to those live cells. -/
theorem NativeHeapStepsWithin.allocation {view : NativeHeapView} {scope : NativeHeapScope}
    (heap : NativeHeapStepsWithin view scope) (tracked : scope.tracks S)
    {initial : S} (permitted : scope.initial initial)
    {cell : Std.Mutex S} {w u : Void IO.RealWorld}
    (call : Std.Mutex.new initial w = .mk cell u) :
    view.atMutex cell false initial u ∧
      ∀ {T}, scope.tracks T → ∀ {other : Std.Mutex T} {held : Bool} {s : T},
        view.atMutex other held s w →
        ¬ NativeMutexSameRef cell other ∧ cell.mutex ≠ other.mutex ∧ view.atMutex other held s u := by
  obtain ⟨v,path⟩ := nativeMutexNew_path initial call
  have r := heap.mkRef _ tracked _ permitted _ _ _ path.1
  have l := heap.mkLock _ _ _ path.2
  refine ⟨⟨(l.2.2.2 _ tracked _).trans r.2.1,l.2.1⟩,?_⟩
  intro T observed other held s live
  have distinctRef : ¬ NativeMutexSameRef cell other := by
    intro shared
    have eq := congrArg (fun p : (A : Type) × IO.Ref A => (view.value p.1 p.2 w).isSome) shared
    change (view.value S (Std.Mutex.ref cell) w).isSome = (view.value T (Std.Mutex.ref other) w).isSome at eq
    rw [r.1,live.1] at eq
    exact Bool.noConfusion eq
  have lockBefore := (r.2.2.2 other.mutex).trans live.2
  have distinctLock : cell.mutex ≠ other.mutex := by
    intro shared
    rw [shared,lockBefore] at l
    cases l.1
  exact ⟨distinctRef,distinctLock, (l.2.2.2 _ observed _).trans
    ((r.2.2.1 _ observed _ (Ne.symm distinctRef)).trans live.1),
    (l.2.2.1 _ (Ne.symm distinctLock)).trans lockBefore⟩

/-- Interpret approved writes on the actual mutex and carry the observations
    of the other live cells through its primitive calls. -/
def NativeHeapStepsWithin.mutex {view : NativeHeapView} {scope : NativeHeapScope}
    (heap : NativeHeapStepsWithin view scope) {cell : Std.Mutex S}
    (tracked : scope.tracks S) {writes : S → S → Prop}
    (permitted : ∀ s t, writes s t → scope.writes s t)
    {I : Type} (T : I → Type) (other : (i : I) → Std.Mutex (T i)) (value : (i : I) → T i)
    (live : I → Prop) (trackedOther : ∀ i, live i → scope.tracks (T i))
    (refApart : ∀ i, live i → ¬ NativeMutexSameRef cell (other i))
    (lockApart : ∀ i, live i → cell.mutex ≠ (other i).mutex) :
    SerialMutexWithWrites cell writes where
  atState s w := view.atMutex cell false s w ∧ ∀ i, live i → view.atMutex (other i) false (value i) w
  snapshot f s w prior := by
    let r := Std.Mutex.ref cell
    let l := cell.mutex
    obtain ⟨⟨stored,idle⟩,frame⟩ := prior
    cases lock : l.lock w with
    | mk token v =>
      cases token
      have locked := heap.lock _ _ _ idle lock
      cases read : (ST.Ref.get (m := BaseIO) r) v with
      | mk old u =>
        have readStep := heap.get _ tracked _ _ _ _ read
        have same := readStep.1 s ((locked.2.2 _ tracked _).trans stored)
        subst old
        cases unlock : l.unlock u with
        | mk token q =>
          cases token
          have unlocked := heap.unlock _ _ _ ((readStep.2.2 _).trans locked.1) unlock
          have run := nativeSnapshot_eq cell f lock (show nativeMutexRead cell s v u from read) unlock
          refine ⟨q,run,⟨(unlocked.2.2 _ tracked _).trans
            ((readStep.2.1 _ tracked _).trans ((locked.2.2 _ tracked _).trans stored)),unlocked.1⟩,?_⟩
          intro i hi
          have h := frame i hi
          have ht := trackedOther i hi
          have apart := Ne.symm (lockApart i hi)
          exact ⟨(unlocked.2.2 _ ht _).trans ((readStep.2.1 _ ht _).trans
            ((locked.2.2 _ ht _).trans h.1)), (unlocked.2.1 _ apart).trans
              ((readStep.2.2 _).trans ((locked.2.1 _ apart).trans h.2))⟩
  transition f s w prior allowed := by
    let r := Std.Mutex.ref cell
    let l := cell.mutex
    obtain ⟨⟨stored,idle⟩,frame⟩ := prior
    cases lock : l.lock w with
    | mk token v =>
      cases token
      have locked := heap.lock _ _ _ idle lock
      cases read : (ST.Ref.get (m := BaseIO) r) v with
      | mk old u =>
        have readStep := heap.get _ tracked _ _ _ _ read
        have atLock := (locked.2.2 _ tracked _).trans stored
        have same := readStep.1 s atLock
        subst old
        have atRead := (readStep.2.1 _ tracked _).trans atLock
        cases write : (ST.Ref.set (m := BaseIO) r (f s).1) u with
        | mk token v' =>
          cases token
          have writeStep := heap.set _ tracked _ _ _ _ _ atRead (permitted _ _ allowed) write
          cases unlock : l.unlock v' with
          | mk token q =>
            cases token
            have unlocked := heap.unlock _ _ _ ((writeStep.2.2 _).trans
              ((readStep.2.2 _).trans locked.1)) unlock
            have run := nativeTransition_eq cell f lock (show nativeMutexRead cell s v u from read)
              (show nativeMutexWrite cell (f s).1 u v' from write) unlock
            refine ⟨q,run,⟨(unlocked.2.2 _ tracked _).trans writeStep.1,unlocked.1⟩,?_⟩
            intro i hi
            have h := frame i hi
            have ht := trackedOther i hi
            have apart := Ne.symm (lockApart i hi)
            exact ⟨(unlocked.2.2 _ ht _).trans ((writeStep.2.1 _ ht _ (Ne.symm (refApart i hi))).trans
              ((readStep.2.1 _ ht _).trans ((locked.2.2 _ ht _).trans h.1))),
              (unlocked.2.1 _ apart).trans ((writeStep.2.2 _).trans
                ((readStep.2.2 _).trans ((locked.2.1 _ apart).trans h.2)))⟩

/-- A proof-side name for any reference in a given family of roster slot
    types. It is a small quotient even though equality is checked against
    the type-tagged reference. Two positions with the same slot type do
    not acquire different names for the same reference. -/
def NativeRefName (Slot : I → Type) : Type := Quotient (Setoid.ker
  (fun p : (i : I) × IO.Ref (Slot i) => (⟨Slot p.1,p.2⟩ : (S : Type) × IO.Ref S)))

noncomputable instance {Slot : I → Type} : DecidableEq (NativeRefName Slot) := Classical.decEq _

/-- Totalize the name function outside the slot types. It is used in
    proofs only, never to issue a native query or name a public handle. -/
noncomputable def NativeRefName.name (Slot : I → Type) (S : Type) (ref : IO.Ref S) : Option (NativeRefName Slot) := by
  classical
  exact if h : ∃ i, Slot i = S then
    some (Quotient.mk _ ⟨h.choose,h.choose_spec.symm ▸ ref⟩) else none

private theorem refKey_cast {S T : Type} (eq : S = T) (r : IO.Ref T) :
    (⟨S,eq.symm ▸ r⟩ : (U : Type) × IO.Ref U) = ⟨T,r⟩ := by
  cases eq
  rfl

@[simp] theorem NativeRefName.name_slot (Slot : I → Type) (i : I) (r : IO.Ref (Slot i)) :
    name Slot (Slot i) r = some (Quotient.mk _ ⟨i,r⟩) := by
  classical
  unfold name
  have h : ∃ j, Slot j = Slot i := ⟨i,rfl⟩
  rw [dite_eq_left h]
  apply congrArg some
  apply Quotient.sound
  exact refKey_cast h.choose_spec r

theorem NativeRefName.name_inj (Slot : I → Type) {i j : I} {r : IO.Ref (Slot i)} {q : IO.Ref (Slot j)}
    (same : name Slot (Slot i) r = name Slot (Slot j) q) :
    (⟨Slot i,r⟩ : (S : Type) × IO.Ref S) = ⟨Slot j,q⟩ := by
  rw [name_slot,name_slot] at same
  exact Quotient.exact (Option.some.inj same)

end OpenDP.Dynamic
