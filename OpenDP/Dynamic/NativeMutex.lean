module

public import OpenDP.Dynamic.StateDefinitions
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
structure NativeHeapView where
  value : (S : Type) → IO.Ref S → Void IO.RealWorld → Option S
  locked : Std.BaseMutex → Void IO.RealWorld → Option Bool

/-- Effect specification of the individual runtime primitives. Each
    contract talks about the primitive's own location and the locations
    it does not modify, not serialized mutexes or whole registries. -/
structure NativeHeapSteps (view : NativeHeapView) : Prop where
  lock : ∀ l w u, l.lock w = .mk () u →
    view.locked l u = some true ∧
    (∀ k, k ≠ l → view.locked k u = view.locked k w) ∧
    (∀ S (r : IO.Ref S), view.value S r u = view.value S r w)
  unlock : ∀ l w u, l.unlock w = .mk () u →
    view.locked l u = some false ∧
    (∀ k, k ≠ l → view.locked k u = view.locked k w) ∧
    (∀ S (r : IO.Ref S), view.value S r u = view.value S r w)
  get : ∀ S (r : IO.Ref S) w s u, (ST.Ref.get (m := BaseIO) r) w = .mk s u →
    (∀ t, view.value S r w = some t → s = t) ∧
    (∀ T (q : IO.Ref T), view.value T q u = view.value T q w) ∧
    (∀ k, view.locked k u = view.locked k w)
  set : ∀ S (r : IO.Ref S) t w u, (ST.Ref.set (m := BaseIO) r t) w = .mk () u →
    view.value S r u = some t ∧
    (∀ T (q : IO.Ref T), (⟨T,q⟩ : (A : Type) × IO.Ref A) ≠ ⟨S,r⟩ → view.value T q u = view.value T q w) ∧
    (∀ k, view.locked k u = view.locked k w)
  mkRef : ∀ S (s : S) r w u, IO.mkRef s w = .mk r u →
    view.value S r w = none ∧ view.value S r u = some s ∧
    (∀ T (q : IO.Ref T), (⟨T,q⟩ : (A : Type) × IO.Ref A) ≠ ⟨S,r⟩ → view.value T q u = view.value T q w) ∧
    (∀ k, view.locked k u = view.locked k w)
  mkLock : ∀ l w u, Std.BaseMutex.new w = .mk l u →
    view.locked l w = none ∧ view.locked l u = some false ∧
    (∀ k, k ≠ l → view.locked k u = view.locked k w) ∧
    (∀ S (r : IO.Ref S), view.value S r u = view.value S r w)

/-- Observe the budget value together with the lock state of that exact
    native wrapper. This predicate does not export its private reference. -/
@[no_expose] def NativeHeapView.atMutex (view : NativeHeapView) (cell : Std.Mutex S)
    (held : Bool) (s : S) (w : Void IO.RealWorld) : Prop :=
  view.value S (Std.Mutex.ref cell) w = some s ∧ view.locked cell.mutex w = some held

/-- The wrapper's idle/held semantics follow from the individual heap
    effects; they are not a second, independent runtime contract. -/
def NativeHeapSteps.mutex {view : NativeHeapView} (steps : NativeHeapSteps view)
    (cell : Std.Mutex S) : NativeMutexPrimitives cell where
  idle := view.atMutex cell false
  held := view.atMutex cell true
  lock s w prior := by
    cases h : cell.mutex.lock w with
    | mk token u =>
      cases token
      have f := steps.lock _ _ _ h
      exact ⟨u,rfl,(f.2.2 _ _).trans prior.1,f.1⟩
  read s w prior := by
    cases h : (ST.Ref.get (m := BaseIO) (Std.Mutex.ref cell)) w with
    | mk t u =>
      have f := steps.get _ _ _ _ _ h
      have same := f.1 s prior.1
      subst t
      exact ⟨u,h,(f.2.1 _ _).trans prior.1,(f.2.2 _).trans prior.2⟩
  write s t w prior := by
    cases h : (ST.Ref.set (m := BaseIO) (Std.Mutex.ref cell) t) w with
    | mk token u =>
      cases token
      have f := steps.set _ _ _ _ _ h
      exact ⟨u,h,f.1,(f.2.2 _).trans prior.2⟩
  unlock s w prior := by
    cases h : cell.mutex.unlock w with
    | mk token u =>
      cases token
      have f := steps.unlock _ _ _ h
      exact ⟨u,rfl,(f.2.2 _ _).trans prior.1,f.1⟩

/-- Initialization of an actual child allocation needs no extra
    hypothesis beyond the two heap steps. -/
theorem NativeHeapSteps.initialized {view : NativeHeapView} (steps : NativeHeapSteps view)
    {initial : S} {cell : Std.Mutex S} {w v u : Void IO.RealWorld}
    (path : NativeMutexAllocation initial cell w v u) : view.atMutex cell false initial u := by
  unfold NativeMutexAllocation at path
  have r := steps.mkRef _ _ _ _ _ path.1
  have l := steps.mkLock _ _ _ path.2
  exact ⟨(l.2.2.2 _ _).trans r.2.1,l.2.1⟩

/-- Allocation starts from an absent reference and lock. If an older
    wrapper has live observations, neither of its locations can be the
    one returned by that allocation. This includes locks, which are not
    identified merely by distinct budget references. -/
theorem NativeHeapSteps.allocation_disjoint {view : NativeHeapView} (steps : NativeHeapSteps view)
    {initial : S} {created : Std.Mutex S} {older : Std.Mutex T} {held : Bool} {s : T}
    {w v u : Void IO.RealWorld} (path : NativeMutexAllocation initial created w v u)
    (live : view.atMutex older held s w) : ¬ NativeMutexSameRef created older ∧ created.mutex ≠ older.mutex := by
  unfold NativeMutexAllocation at path
  have r := steps.mkRef _ _ _ _ _ path.1
  have l := steps.mkLock _ _ _ path.2
  constructor
  · intro shared
    have eq := congrArg (fun p : (A : Type) × IO.Ref A => (view.value p.1 p.2 w).isSome) shared
    change (view.value S (Std.Mutex.ref created) w).isSome = (view.value T (Std.Mutex.ref older) w).isSome at eq
    rw [r.1,live.1] at eq
    exact Bool.noConfusion eq
  · intro shared
    have liveAtLock := (r.2.2.2 older.mutex).trans live.2
    rw [shared,liveAtLock] at l
    cases l.1

/-- Derive the frame for one other budget cell directly from the
    primitive heap effects. Distinct locks are needed for this *stepwise*
    frame: it observes the other lock even while the active lock is held. -/
theorem NativeHeapSteps.frame {view : NativeHeapView} (steps : NativeHeapSteps view)
    {active : Std.Mutex S} {other : Std.Mutex T} (s : T) (held : Bool)
    (refs : ¬ NativeMutexSameRef active other) (locks : active.mutex ≠ other.mutex) :
    NativeMutexFrames active (view.atMutex other held s) := by
  constructor
  · intro w u call prior
    have f := steps.lock _ _ _ call
    exact ⟨(f.2.2 _ _).trans prior.1,(f.2.1 _ (Ne.symm locks)).trans prior.2⟩
  · intro t w u call prior
    unfold nativeMutexRead at call
    have f := steps.get _ _ _ _ _ call
    exact ⟨(f.2.1 _ _).trans prior.1,(f.2.2 _).trans prior.2⟩
  · intro t w u call prior
    unfold nativeMutexWrite at call
    have f := steps.set _ _ _ _ _ call
    exact ⟨(f.2.1 _ _ (Ne.symm refs)).trans prior.1,(f.2.2 _).trans prior.2⟩
  · intro w u call prior
    have f := steps.unlock _ _ _ call
    exact ⟨(f.2.2 _ _).trans prior.1,(f.2.1 _ (Ne.symm locks)).trans prior.2⟩

/-- The exact child allocation preserves each earlier wrapper. The
    non-aliasing obligations for both its locations are derived from the
    earlier wrapper's observation and the primitive allocation rules. -/
theorem NativeHeapSteps.allocation_frame {view : NativeHeapView} (steps : NativeHeapSteps view)
    {initial : S} {created : Std.Mutex S} {older : Std.Mutex T} {held : Bool} {s : T}
    {w u : Void IO.RealWorld} (call : Std.Mutex.new initial w = .mk created u)
    (live : view.atMutex older held s w) : view.atMutex older held s u := by
  obtain ⟨v,path⟩ := nativeMutexNew_path initial call
  have distinct := steps.allocation_disjoint path live
  unfold NativeMutexAllocation at path
  have r := steps.mkRef _ _ _ _ _ path.1
  have l := steps.mkLock _ _ _ path.2
  exact ⟨(l.2.2.2 _ _).trans ((r.2.2.1 _ _ (Ne.symm distinct.1)).trans live.1),
    (l.2.2.1 _ (Ne.symm distinct.2)).trans ((r.2.2.2 _).trans live.2)⟩

/-- Frames at the boundaries of complete serialized mutex calls. Unlike
    primitive-step frames, they do not observe a lock during the call. -/
structure NativeMutexCallFrames (cell : Std.Mutex S) (ambient : Void IO.RealWorld → Prop) : Prop where
  snapshot : snapshotFrame cell ambient
  transition : transitionFrame cell ambient

theorem NativeMutexFrames.calls {cell : Std.Mutex S} {ambient} (f : NativeMutexFrames cell ambient) :
    NativeMutexCallFrames cell ambient := ⟨f.snapshot,f.transition⟩

/-- A complete call preserves any other idle budget cell with a distinct
    reference. Even if the lock is shared, its idle state is restored by
    the final unlock. This is a serial-call result, not a claim about
    what an overlapping caller could observe. -/
theorem NativeHeapSteps.callFrames {view : NativeHeapView} (steps : NativeHeapSteps view)
    {active : Std.Mutex S} {other : Std.Mutex T} (s : T) (refs : ¬ NativeMutexSameRef active other) :
    NativeMutexCallFrames active (view.atMutex other false s) := by
  classical
  by_cases locks : active.mutex = other.mutex
  swap
  · exact (steps.frame s false refs locks).calls
  constructor
  · intro A f w final a prior call
    cases hl : active.mutex.lock w with
    | mk token v =>
      cases token
      cases hr : (ST.Ref.get (m := BaseIO) (Std.Mutex.ref active)) v with
      | mk t u =>
        cases hu : active.mutex.unlock u with
        | mk token z =>
          cases token
          have eq := nativeSnapshot_eq active f hl (show nativeMutexRead active t v u from hr) hu
          have same : z = final := congrArg ST.Out.state (eq.symm.trans call)
          have read := (steps.get _ _ _ _ _ hr).2.1 T (Std.Mutex.ref other)
          have lock := (steps.lock _ _ _ hl).2.2 T (Std.Mutex.ref other)
          have unlock := steps.unlock _ _ _ hu
          exact same ▸ ⟨(unlock.2.2 _ _).trans (read.trans (lock.trans prior.1)),locks ▸ unlock.1⟩
  · intro A f w final a prior call
    cases hl : active.mutex.lock w with
    | mk token v =>
      cases token
      cases hr : (ST.Ref.get (m := BaseIO) (Std.Mutex.ref active)) v with
      | mk t u =>
        cases hw : (ST.Ref.set (m := BaseIO) (Std.Mutex.ref active) (f t).1) u with
        | mk token y =>
          cases token
          cases hu : active.mutex.unlock y with
          | mk token z =>
            cases token
            have eq := nativeTransition_eq active f hl (show nativeMutexRead active t v u from hr)
              (show nativeMutexWrite active (f t).1 u y from hw) hu
            have same : z = final := congrArg ST.Out.state (eq.symm.trans call)
            have read := (steps.get _ _ _ _ _ hr).2.1 T (Std.Mutex.ref other)
            have lock := (steps.lock _ _ _ hl).2.2 T (Std.Mutex.ref other)
            have write := (steps.set _ _ _ _ _ hw).2.1 T (Std.Mutex.ref other) (Ne.symm refs)
            have unlock := steps.unlock _ _ _ hu
            exact same ▸ ⟨(unlock.2.2 _ _).trans (write.trans (read.trans (lock.trans prior.1))),locks ▸ unlock.1⟩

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

/-- The ghost name of a successfully allocated reference is distinct
    from the name of any observed live reference. This is derived from
    the primitive allocator's absence observation, not a name-freshness
    contract about a roster. -/
theorem NativeHeapSteps.refName_fresh {view : NativeHeapView} (steps : NativeHeapSteps view)
    {Slot : I → Type} {i j : I} {initial : Slot i} {r : IO.Ref (Slot i)} {older : Std.Mutex (Slot j)}
    {held : Bool} {s : Slot j} {w u : Void IO.RealWorld} (call : IO.mkRef initial w = .mk r u)
    (live : view.atMutex older held s w) :
    NativeRefName.name Slot (Slot i) r ≠ nativeMutexRefName (NativeRefName.name Slot) older := by
  intro shared
  unfold nativeMutexRefName at shared
  have same := NativeRefName.name_inj Slot shared
  have eq := congrArg (fun p : (A : Type) × IO.Ref A => (view.value p.1 p.2 w).isSome) same
  change (view.value (Slot i) r w).isSome = (view.value (Slot j) (Std.Mutex.ref older) w).isSome at eq
  rw [(steps.mkRef _ _ _ _ _ call).1,live.1] at eq
  exact Bool.noConfusion eq

end OpenDP.Dynamic
