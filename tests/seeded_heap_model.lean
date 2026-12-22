module

import OpenDP.Dynamic.Core
import OpenDP.Dynamic.NativeMutex
import OpenDP.Dynamic.ReferenceStartup
import OpenDP.Dynamic.ReferenceReopen
import OpenDP.Dynamic.ReferenceRouter
import OpenDP.Dynamic.OwnershipDefinitions
import OpenDP.Measurements.Laplace
import OpenDP.QueryableRefinement
import OpenDP.Samplers
meta import OpenDP.Dynamic.Core
meta import OpenDP.Measurements.Laplace
meta import OpenDP.Queryable
meta import OpenDP.QueryableRefinement
meta import OpenDP.Dynamic.OwnershipDefinitions
meta import OpenDP.Samplers

open OpenDP OpenDP.Dynamic

set_option warningAsError true

-- Exercise the reusable heap with two different slot types, aliases of
-- the first cell, and reads from both original sources before a later write.
private def referenceSlots : Bool → Type
  | false => Nat
  | true => Bool

private theorem heterogeneousReference (z : Entropy.Stream × Entropy.Stream) :
    let w₀ := ReferenceModel.seed (Slot := referenceSlots) z
    let (a,w₁) := ReferenceModel.newCell w₀ false (3 : Nat)
    let (b,w₂) := ReferenceModel.newCell w₁ true true
    let w₃ := ReferenceModel.setAliases w₂ a.2 2
    let w₄ := ReferenceModel.advance w₃ false 4096
    let w₅ := ReferenceModel.advance w₄ true 1
    let w₆ := ReferenceModel.setAliases w₅ a.2 1
    let w₇ := ReferenceModel.setLock
      (ReferenceModel.setRef (ReferenceModel.setLock w₆ a.2 true)
        (⟨(false,a.1),rfl⟩ : ReferenceModel.Ref referenceSlots Nat) 5) a.2 false
    Relation.ReflTransGen ReferenceModel.Boundary w₀ w₇ ∧
      ReferenceModel.WellNamed w₇ ∧ ReferenceModel.route w₇ a.2 = some (false,a.1) ∧
      ReferenceModel.atCell false a (5 : Nat) w₇ ∧ ReferenceModel.atCell true b true w₇ ∧
      ReferenceModel.route (ReferenceModel.setAliases w₇ a.2 0) a.2 = none ∧
      w₇.head false = 4096 ∧ w₇.head true = 1 := by
  dsimp only
  let w₀ := ReferenceModel.seed (Slot := referenceSlots) z
  let a := (ReferenceModel.newCell w₀ false (3 : Nat)).1
  let w₁ := (ReferenceModel.newCell w₀ false (3 : Nat)).2
  let w₂ := (ReferenceModel.newCell w₁ true true).2
  let w₃ := ReferenceModel.setAliases w₂ a.2 2
  let w₄ := ReferenceModel.advance w₃ false 4096
  let w₅ := ReferenceModel.advance w₄ true 1
  let w₆ := ReferenceModel.setAliases w₅ a.2 1
  have live : ReferenceModel.atCell false a (3 : Nat) w₆ := by
    exact ((ReferenceModel.newCellLaw w₁ true true).2.2.2.2 false a (3 : Nat)
      (ReferenceModel.newCellLaw w₀ false (3 : Nat)).1).2.1
  have retain : ReferenceModel.references.retain a.2 w₂ w₃ := ⟨0,rfl,rfl⟩
  have n₁ : (USize.ofNat 4096).toNat = 4096 := USize.toNat_ofNat_of_lt
    (lt_of_lt_of_le (by decide : 4096 < 2^32) USize.le_size)
  have n₂ : (USize.ofNat 1).toNat = 1 := USize.toNat_ofNat_of_lt
    (lt_of_lt_of_le (by decide : 1 < 2^32) USize.le_size)
  have native := (ReferenceModel.readBlock w₃ false 0 (Nat.zero_le _) (USize.ofNat 4096) (by rw [n₁]; decide)).1
  have host := (ReferenceModel.readBlock w₄ true 0 (Nat.zero_le _) (USize.ofNat 1) (by rw [n₂]; decide)).1
  rw [show ReferenceModel.advance w₃ false (USize.ofNat 4096).toNat = w₄ by rw [n₁]] at native
  rw [show ReferenceModel.advance w₄ true (USize.ofNat 1).toNat = w₅ by rw [n₂]] at host
  have release : ReferenceModel.references.release a.2 w₅ w₆ := ⟨1,rfl,rfl⟩
  have run := (Relation.ReflTransGen.refl (r := ReferenceModel.Boundary) (a := w₀)).tail
    (ReferenceModel.Boundary.allocate w₀ false (3 : Nat))
  have run := run.tail (ReferenceModel.Boundary.allocate w₁ true true)
  have run := (((run.tail (.retain retain)).tail (.read native)).tail (.read host)).tail (.release release)
  have run := run.tail (.write live (5 : Nat))
  exact ⟨run,ReferenceModel.reachableWellNamed run,rfl,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

#print axioms heterogeneousReference

-- The short first read is a legitimate 4096-byte request, not a separate
-- one-byte sampler. Its aggregate and successor agree with a full refill.
private theorem shortReferenceRefill (z : Entropy.Stream × Entropy.Stream) :
    let w := ReferenceModel.seed (Slot := referenceSlots) z
    let u := ReferenceModel.advance w false 1
    ∃ bytes v, (ReferenceModel.source false).RefillPath 0 4096 w bytes v ∧
      bytes = Entropy.slice z.1 0 4096 ∧ v = ReferenceModel.advance w false 4096 ∧
      (ReferenceModel.source false).read 0 (USize.ofNat 4096) w (ReferenceModel.readBytes w false 1) u := by
  let w := ReferenceModel.seed (Slot := referenceSlots) z
  let u := ReferenceModel.advance w false 1
  let first := ReferenceModel.readBytes w false 1
  have size : first.size = 1 := by simp [first,ReferenceModel.readBytes,Compact.cursor,ByteArray.size]
  have requestSize : (USize.ofNat 4096).toNat = 4096 := USize.toNat_ofNat_of_lt
    (lt_of_lt_of_le (by decide : 4096 < 2^32) USize.le_size)
  have read := ReferenceModel.readPrefix w false 0 (Nat.zero_le _) (USize.ofNat 4096) 1 (by rw [requestSize]; decide)
  have step : (ReferenceModel.source false).read 0 (USize.ofNat (min 4096 1048576)) w first u := read
  have rest : (ReferenceModel.source false).RefillPath 0 (4096-first.size) u
      (Entropy.slice (u.stream false) (u.head false) 4095) (ReferenceModel.advance u false 4095) := by
    rw [size]
    exact ReferenceModel.refill u false 0 4095 (Nat.zero_le _)
  have path := Entropy.SourceSteps.RefillPath.read step (by rw [size]; decide) (by rw [size]; decide) rest
  obtain ⟨bytes,world⟩ := ReferenceModel.refillExact path
  exact ⟨_,_,path,bytes,world,read⟩

#print axioms shortReferenceRefill

-- The geometric sampler is not bounded by a fixed number of bytes. It
-- starts after a previous draw with a nonempty prefetched cursor, and its
-- law is on the original two-source history, not a reseeded experiment.
open MeasureTheory in
private theorem referenceGeomResume (xs ys : List Sampling.Byte) (used : xs.length ≤ 4096) (a : Nat) :
    let p := Compact.Sampler.geom
    let w := fun z => ReferenceModel.advance (ReferenceModel.seed (Slot := referenceSlots) z) false 4096
    let c := fun (z : Entropy.Stream × Entropy.Stream) => Compact.cursor (Entropy.slice z.1 xs.length (4096-xs.length))
    ReferenceModel.coins (ReferenceModel.history xs ys ∩
      {z | ∃ chunks d u, ReferenceModel.SamplerPath p false 0 p.initial (c z) (w z) chunks a d u}) =
      ReferenceModel.coins (ReferenceModel.history xs ys) * p.law a := by
  dsimp only
  apply ReferenceModel.samplerPath_history _ Compact.Sampler.geom_normalized
  filter_upwards [] with z _
  refine ⟨rfl,Nat.zero_le _,?_⟩
  exact ⟨used,Compact.view_cursor _⟩

#print axioms referenceGeomResume

private def mixedInit : (i : Bool) → Compact.Sampler (Nat × Option (referenceSlots i))
  | false => Compact.Sampler.byte.bind fun b => Compact.Sampler.pure
      (b.val, if b.val = 0 then none else some b.val)
  | true => Compact.Sampler.byte.bind fun b => Compact.Sampler.pure (b.val,some (decide (b.val = 1)))

private def mixedValues : ReferenceModel.StartupValues referenceSlots Nat [false,true,false] :=
  ((2,some (2 : Nat)), (1,some true), (0,none), ())

private theorem mixedByte (xs : List Sampling.Byte) : Compact.Sampler.byte.logical xs = Sampling.readByte xs := by
  unfold Compact.Sampler.logical
  rw [Compact.Sampler.run_byte,Compact.read_refines,Compact.view_cursor]

private def mixedTrace : Sampling.Trace (ReferenceModel.startupSampler mixedInit [false,true,false]).logical mixedValues :=
  ⟨[2,1,0],by
    simp only [ReferenceModel.startupSampler,mixedInit,ReferenceModel.logicalBind_apply,
      ReferenceModel.logicalPure_apply,mixedByte,Sampling.readByte]
    rfl⟩

private theorem mixedReferenceStartup (z : Entropy.Stream × Entropy.Stream)
    (seen : Entropy.slice z.1 0 3 = [2,1,0]) :
    ∃ first second d u, ReferenceModel.StartupPath mixedInit 0 [false,true,false]
      (Compact.cursor []) (ReferenceModel.seed z) mixedValues [some first,some second,none] d u ∧
      first.2 ≠ second.2 ∧ ReferenceModel.WellNamed u ∧
      ReferenceModel.route u first.2 = some (false,first.1) ∧
      ReferenceModel.route u second.2 = some (true,second.1) ∧
      ReferenceModel.atCell false first (2 : Nat) u ∧ ReferenceModel.atCell true second true u ∧
      Entropy.CursorAt z.1 3 (u.head false) d := by
  let w := ReferenceModel.seed (Slot := referenceSlots) z
  have ready : Entropy.CursorAt (w.stream false) 0 (w.head false) (Compact.cursor []) :=
    ⟨Nat.zero_le _,Compact.view_cursor _⟩
  obtain ⟨cs,d,u,run,returned⟩ := ReferenceModel.startupPath_of_trace mixedInit [false,true,false] 0 0 w
    (Compact.cursor []) (Nat.zero_le _) ready mixedValues mixedTrace seen
  have good := run.wellNamed (ReferenceModel.emptyWellNamed _)
  have live := run.live
  rcases cs with _ | ⟨_ | first,cs⟩ <;> try solve | simp [ReferenceModel.StartupLive,mixedValues] at live
  rcases cs with _ | ⟨_ | second,cs⟩ <;> try solve | simp [ReferenceModel.StartupLive,mixedValues] at live
  rcases cs with _ | ⟨_ | third,cs⟩ <;> try solve | simp [ReferenceModel.StartupLive,mixedValues] at live
  simp only [ReferenceModel.StartupLive,mixedValues] at live
  obtain ⟨⟨n,hn,firstLive,firstHeld⟩,⟨b,hb,secondLive,secondHeld⟩,_,rfl⟩ := live
  cases Option.some.inj hn
  cases Option.some.inj hb
  have firstRoute := ReferenceModel.route_of_live firstLive (by rw [firstHeld]; decide)
  have secondRoute := ReferenceModel.route_of_live secondLive (by rw [secondHeld]; decide)
  have distinct : [first,second].Pairwise (fun a b => a.2 ≠ b.2) := run.distinctNames
  have apart := (List.pairwise_cons.mp distinct).1 second (by simp)
  exact ⟨first,second,d,u,run,apart,good,firstRoute,secondRoute,firstLive,secondLive,returned⟩

#print axioms mixedReferenceStartup

private theorem mixedNativeStartup (z : Entropy.Stream × Entropy.Stream)
    (seen : Entropy.slice z.1 0 3 = [2,1,0])
    (related : Void IO.RealWorld → ReferenceModel.World referenceSlots → Prop)
    (named : ∀ i, Std.Mutex (referenceSlots i) → ReferenceModel.CellName → Prop)
    (render : ∀ i, Nat → Option (Std.Mutex (referenceSlots i)) → Value)
    (opens : ReferenceModel.NativeOpen related) (alloc : ReferenceModel.NativeAllocation related named)
    {nw} (start : related nw (ReferenceModel.seed z)) :
    let eval := fun i => samplerRelease (mixedInit i) >>= ReferenceModel.publishRelease (render i)
    ∃ (raws : List Value) (nu : Void IO.RealWorld) (w : ReferenceModel.World referenceSlots) (first second : ReferenceModel.CellName),
      runRelease ([false,true,false].mapM eval) nw = .ok raws nu ∧ related nu w ∧
      first.2 ≠ second.2 ∧
      ReferenceModel.NativeStartupRoster named render [false,true,false] mixedValues [some first,some second,none] raws ∧
      ReferenceModel.route w first.2 = some (false,first.1) ∧ ReferenceModel.route w second.2 = some (true,second.1) := by
  obtain ⟨first,second,d,w,path,apart,_,firstRoute,secondRoute,_,_,_⟩ := mixedReferenceStartup z seen
  let eval : Bool → Release Value := fun i => samplerRelease (mixedInit i) >>= ReferenceModel.publishRelease (render i)
  have leaf (i : Bool) : ReferenceModel.NativeStartupLeaf related named mixedInit render eval i :=
    ReferenceModel.nativeStartupLeaf_sampler alloc i rfl
  obtain ⟨raws,nu,exec,last,roster⟩ := path.native_open opens (fun i _ => leaf i) start
  exact ⟨raws,nu,w,first,second,exec,last,apart,roster,firstRoute,secondRoute⟩

#print axioms mixedNativeStartup

open ReferenceModel in
-- Resolve two different payload types in one reached heap. Neither
-- operation reindexes the heap or assumes the old startup payloads.
private theorem mixedReachedResolve
    {related : Void IO.RealWorld → World referenceSlots → Prop}
    {named : ∀ i, Std.Mutex (referenceSlots i) → CellName → Prop}
    {render : ∀ i, Nat → Option (Std.Mutex (referenceSlots i)) → Value}
    {nw : Void IO.RealWorld} {w : World referenceSlots} {first second : CellName} {a b c : Value}
    (session : ReachedRoster named render [false,true,false] mixedValues [some first,some second,none] [a,b,c] related nw w)
    (heldA : w.aliases first.2 ≠ 0) (heldB : w.aliases second.2 ≠ 0)
    (transport : ∀ i name cell, named i cell name → NativeCell i name cell related) :
    ∃ (n : Nat) (flag : Bool) (nc : Std.Mutex Nat) (bc : Std.Mutex Bool),
      NativeCell false first nc related ∧ NativeCell true second bc related ∧
      atCell false first n w ∧ atCell true second flag w := by
  obtain ⟨_,n,nc,simN,_,liveN⟩ := session.resolveAt (k := 0) (i := false) rfl rfl rfl heldA
    (rfl : Nat = referenceSlots false) (transport false first)
  obtain ⟨_,flag,bc,simB,_,liveB⟩ := session.resolveAt (k := 1) (i := true) rfl rfl rfl heldB
    (rfl : Bool = referenceSlots true) (transport true second)
  exact ⟨n,flag,nc,bc,simN,simB,liveN,liveB⟩

#print axioms mixedReachedResolve

-- The analyst stops after a zero, otherwise it requests another geometric
-- draw. Starting at a physical history exercises reopening with no shared
-- cursor and with arbitrary bytes already fetched on both original sources.
private def reopenGeom : ReferenceModel.FreshProgram referenceSlots Nat 2 :=
  .draw Compact.Sampler.geom Compact.Sampler.geom_normalized (fun _ w => w)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun a =>
      if a = 0 then .stop else
        .draw Compact.Sampler.geom Compact.Sampler.geom_normalized (fun _ w => w)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => .stop))

open MeasureTheory in
private theorem referenceGeomReopen (xs ys : List Sampling.Byte) (b : Nat) :
    let w := fun z => ReferenceModel.advance (ReferenceModel.seed (Slot := referenceSlots) z) false xs.length
    let mass := fun log => ReferenceModel.coins (ReferenceModel.history xs ys ∩ {z | reopenGeom.exec (w z) log})
    mass [0] = ReferenceModel.coins (ReferenceModel.history xs ys) * Compact.Sampler.geom.law 0 ∧
    mass [1,b] = ReferenceModel.coins (ReferenceModel.history xs ys) *
      (Compact.Sampler.geom.law 1 * Compact.Sampler.geom.law b) := by
  let w := fun z => ReferenceModel.advance (ReferenceModel.seed (Slot := referenceSlots) z) false xs.length
  have ready : ∀ z ∈ ReferenceModel.history xs ys, (w z).stream false = z.1 ∧ (w z).head false = xs.length := by
    intro z _
    exact ⟨rfl,by simp [w,ReferenceModel.seed,ReferenceModel.advance,ReferenceModel.empty]⟩
  exact ⟨by simpa [reopenGeom,ReferenceModel.FreshProgram.law] using (reopenGeom.exec_law [0] xs ys w ready).2,
    by simpa [reopenGeom,ReferenceModel.FreshProgram.law] using (reopenGeom.exec_law [1,b] xs ys w ready).2⟩

#print axioms referenceGeomReopen

private abbrev FixedBudget := List (Rat × Rat)
private abbrev Slot := BudgetSlot FixedBudget
private abbrev FilterBudget := (Rat × Rat) × List PrivacyGuarantee
private abbrev FilterSlot := BudgetSlot FilterBudget
private abbrev Ref (S : Type) := {_i : Nat // S = Slot}

private structure World where
  refs : Array Slot
  locks : Array Bool
  stream : Entropy.Stream
  offset : Nat
  sourceOpen : Bool
  tokens : Nat → Nat
  filter : Option FilterSlot

private def root : World := ⟨#[],#[],fun _ => 0,0,false,fun _ => 0,none⟩
private def initial : Slot := BudgetSlot.initial [(1,0)]
private def fixedCost : PrivacyGuarantee := PrivacyGuarantee.pureDP (Numerics.ofFloat 1)

private def seed (w : World) (ω : Entropy.Stream) : World :=
  { w with stream := ω, sourceOpen := false }

private def allocateRef (w : World) (s : Slot) : World := { w with refs := w.refs.push s }
private def allocateLock (w : World) : World := { w with locks := w.locks.push false }
private def allocate (w : World) : World := allocateLock (allocateRef w initial)
private def setLock (w : World) (l : Nat) (held : Bool) : World :=
  { w with locks := w.locks.setIfInBounds l held }
private def setRef (w : World) (r : Nat) (s : Slot) : World :=
  { w with refs := w.refs.setIfInBounds r s }

private def heapSteps : HeapSteps World Ref Nat where
  lock l w u := u = setLock w l true
  unlock l w u := u = setLock w l false
  get r w s u := w.refs[r.val]? = some (cast r.property s) ∧ u = w
  set r t w u := u = setRef w r.val (cast r.property t)
  mkRef s w r u := r.val = w.refs.size ∧ u = allocateRef w (cast r.property s)
  mkLock w l u := l = w.locks.size ∧ u = allocateLock w

private def view : HeapView World Ref Nat where
  value _ r w := w.refs[r.val]?.map (cast r.property.symm)
  locked l w := w.locks[l]?

@[simp] private theorem view_slot (r : Ref Slot) (w : World) : view.value Slot r w = w.refs[r.val]? := by
  change (w.refs[r.val]?).map id = w.refs[r.val]?
  simp

private def scope : NativeHeapScope where
  tracks S := S = Slot
  initial s := HEq s initial
  writes s t := ∃ a b : Slot, HEq s a ∧ HEq t b ∧
    ((∃ cost, (reserveBudgetSlot fixedDPCharge a cost).1 = b) ∨
      finishBudgetSlot a a.generation = b)

private theorem frameLock (w : World) (l : Nat) (held next : Bool) (old : w.locks[l]? = some held) :
    view.locked l (setLock w l next) = some next ∧
    (∀ k, k ≠ l → view.locked k (setLock w l next) = view.locked k w) ∧
    (∀ S, scope.tracks S → ∀ r, view.value S r (setLock w l next) = view.value S r w) := by
  refine ⟨?_, ?_, fun _ _ _ => rfl⟩
  · exact Array.getElem?_setIfInBounds_self_of_lt (Array.getElem?_eq_some_iff.mp old).choose
  · intro k ne
    exact Array.getElem?_setIfInBounds_ne ne.symm

private theorem heapLaw : HeapStepsWithin heapSteps view scope where
  lock l w u old step := step.symm ▸ frameLock w l false true old
  unlock l w u old step := step.symm ▸ frameLock w l true false old
  get S tracked r w s u step := by
    change S = Slot at tracked
    subst S
    obtain ⟨read,rfl⟩ := step
    refine ⟨?_, fun _ _ _ => rfl, fun _ => rfl⟩
    intro t old
    rw [view_slot] at old
    exact Option.some.inj (read.symm.trans old)
  set S tracked r s t w u old _ step := by
    change S = Slot at tracked
    subst S
    rw [view_slot] at old
    change u = setRef w r.val t at step
    subst u
    refine ⟨?_, ?_, fun _ => rfl⟩
    · rw [view_slot]
      exact Array.getElem?_setIfInBounds_self_of_lt (Array.getElem?_eq_some_iff.mp old).choose
    · intro T tracked q apart
      change T = Slot at tracked
      subst T
      simp only [view_slot]
      exact Array.getElem?_setIfInBounds_ne (fun eq => apart (by rw [Subtype.ext eq]))
  mkRef S tracked s _ r w u step := by
    change S = Slot at tracked
    subst S
    obtain ⟨index,after⟩ := step
    change u = allocateRef w s at after
    subst u
    refine ⟨by simp [view,index], by simp [view,allocateRef,index], ?_, fun _ => rfl⟩
    intro T tracked q apart
    change T = Slot at tracked
    subst T
    have ne : q.val ≠ w.refs.size := fun eq => apart (by rw [Subtype.ext (eq.trans index.symm)])
    simp [view,allocateRef,Array.getElem?_push,ne]
  mkLock l w u step := by
    obtain ⟨index,after⟩ := step
    change u = allocateLock w at after
    subst u l
    refine ⟨by simp [view], by simp [view,allocateLock], ?_, fun _ _ _ => rfl⟩
    intro k ne
    simp [view,allocateLock,Array.getElem?_push,ne]

private def readBytes (w : World) (n : Nat) : ByteArray :=
  (Compact.cursor (Entropy.slice w.stream w.offset n)).bytes

private def opened (w : World) : World := { w with offset := 0, sourceOpen := true }
private def advance (w : World) (n : Nat) : World := { w with offset := w.offset + n }

private def source : Entropy.SourceSteps World Unit where
  openSource w _ u := u = opened w
  read _ req w bytes u := w.sourceOpen = true ∧ bytes = readBytes w req.toNat ∧ u = advance w bytes.size

private def idle (_ : Unit) (cell : Nat) (s : Slot) (w : World) : Prop :=
  view.value Slot ⟨cell,rfl⟩ w = some s ∧ view.locked cell w = some false

private theorem entropyLaw : EntropyHeap source idle where
  openMutex _ _ _ _ _ _ call live := call.symm ▸ live
  readMutex _ _ _ _ _ _ _ _ call live := call.2.2.symm ▸ live

private theorem readBytes_size (w : World) (n : Nat) : (readBytes w n).size = n := by
  simp [readBytes,Compact.cursor,ByteArray.size]

private def byteView (bytes : ByteArray) : List Sampling.Byte :=
  (⟨bytes, 0, Nat.zero_le _⟩ : Compact.Cursor).view

private theorem read4096 (w : World) (isOpen : w.sourceOpen = true) :
    source.read () (USize.ofNat (min 4096 1048576)) w (readBytes w 4096) (advance w 4096) :=
  ⟨isOpen,by rw [Entropy.refillRequest_toNat, min_eq_left (by decide : (4096 : Nat) ≤ 1048576)],
    by rw [readBytes_size]⟩

private theorem refill (w : World) (isOpen : w.sourceOpen = true) :
    source.RefillPath () 4096 w (Entropy.slice w.stream w.offset 4096) (advance w 4096) := by
  have content : (⟨readBytes w 4096, 0, Nat.zero_le _⟩ : Compact.Cursor).view =
      Entropy.slice w.stream w.offset 4096 := Compact.view_cursor _
  have tail : source.RefillPath () (4096 - (readBytes w 4096).size) (advance w 4096) [] (advance w 4096) := by
    rw [readBytes_size, Nat.sub_self]
    exact .done _
  simpa only [content,List.append_nil] using
    Entropy.SourceSteps.RefillPath.read (n := 4096) (read4096 w isOpen)
      (by rw [readBytes_size]; decide) (by rw [readBytes_size]; decide) tail

private theorem refills (w : World) (n : Nat) (isOpen : w.sourceOpen = true) :
    source.RefillChain4096 () w.stream n w.offset w := by
  induction n generalizing w with
  | zero => exact .done _ _
  | succ n ih => exact .next (refill w isOpen) (ih (advance w 4096) isOpen)

private theorem seededSource (w : World) (ω : Entropy.Stream) (used : Nat) (prepare : World → World)
    (stream : (prepare (opened (seed w ω))).stream = ω)
    (offset : (prepare (opened (seed w ω))).offset = 0)
    (isOpen : (prepare (opened (seed w ω))).sourceOpen = true) :
    source.OpenReadChain (seed w ω) ω used prepare := by
  refine ⟨(),opened (seed w ω),rfl,?_⟩
  simpa only [stream,offset] using refills (prepare (opened (seed w ω))) ((used + 4095) / 4096) isOpen

private def transition (w : World) (cell : Nat) (f : Slot → Slot) : World :=
  match w.locks[cell]?, w.refs[cell]? with
  | some false, some s => setLock (setRef (setLock w cell true) cell (f s)) cell false
  | _, _ => w

private def reserve (w : World) (cell : Nat) (cost : PrivacyGuarantee := fixedCost) : World :=
  transition w cell fun s => (reserveBudgetSlot fixedDPCharge s cost).1

private def finish (w : World) (cell : Nat) (ticket : Nat) : World :=
  transition w cell fun s => finishBudgetSlot s ticket

private structure SeededModel : Prop where
  heap : HeapStepsWithin heapSteps view scope
  entropy : EntropyHeap source idle
  startup : ∀ ω used, source.OpenReadChain (seed root ω) ω used allocate
  preserves : ∀ w ω cell s, idle () cell s w → idle () cell s (seed w ω)
  resume : ∀ w ω cell used, source.OpenReadChain (reserve (seed w ω) cell) ω used id

private theorem seededModel : SeededModel where
  heap := heapLaw
  entropy := entropyLaw
  startup ω used := seededSource root ω used allocate rfl rfl rfl
  preserves _ _ _ _ live := live
  resume w ω cell used := by
    have stream : (reserve (seed w ω) cell).stream = ω := by
      unfold reserve transition
      split <;> rfl
    refine ⟨(),opened (reserve (seed w ω) cell),rfl,?_⟩
    simpa only [opened, id_eq, stream] using
      refills (opened (reserve (seed w ω) cell)) ((used + 4095) / 4096) rfl

/-- info: '_private.tests.seeded_heap_model.0.seededModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seededModel

private def referenceTurn (action : ReferenceAction) (cell : Nat) (w : World) : Option World :=
  match w.tokens cell with
  | 0 => none
  | n+1 => some {w with tokens := Function.update w.tokens cell (action.remaining n)}

private def refs : ReferenceSteps World Nat where
  references cell n w := w.tokens cell = n
  retain cell w u := referenceTurn .retain cell w = some u
  release cell w u := referenceTurn .release cell w = some u
  retained cell n w u count step := by
    simp only [referenceTurn,count,Option.some.injEq] at step
    subst u
    simp [ReferenceAction.remaining]
  released cell n w u count step := by
    simp only [referenceTurn,count,Option.some.injEq] at step
    subst u
    simp [ReferenceAction.remaining]

private theorem referenceFrame (action : ReferenceAction) (cell : Nat) (w u : World)
    (step : referenceTurn action cell w = some u) :
    (∀ j s, idle () j s w → idle () j s u) ∧
      ∀ j, j ≠ cell → u.tokens j = w.tokens j := by
  unfold referenceTurn at step
  split at step
  · cases step
  · cases step
    exact ⟨fun _ _ live => live,fun j apart => Function.update_of_ne apart _ _⟩

private theorem transitionFrame (w : World) (cell : Nat) (f : Slot → Slot) (j : Nat) (apart : j ≠ cell) :
    (transition w cell f).refs[j]? = w.refs[j]? ∧ (transition w cell f).locks[j]? = w.locks[j]? := by
  unfold transition
  split
  · simp only [setLock,setRef,Array.getElem?_setIfInBounds_ne apart.symm,and_self]
  · exact ⟨rfl,rfl⟩

private theorem transitionTarget (w : World) (cell : Nat) (f : Slot → Slot) (s : Slot)
    (present : w.refs[cell]? = some s) (unlocked : w.locks[cell]? = some false) :
    (transition w cell f).refs[cell]? = some (f s) ∧
      (transition w cell f).locks[cell]? = some false := by
  simp only [transition,present,unlocked,setRef,setLock]
  obtain ⟨refBound,_⟩ := Array.getElem?_eq_some_iff.mp present
  obtain ⟨lockBound,_⟩ := Array.getElem?_eq_some_iff.mp unlocked
  exact ⟨Array.getElem?_setIfInBounds_self_of_lt refBound,
    Array.getElem?_setIfInBounds_self_of_lt (by simpa using lockBound)⟩

private def admittedTurn (w : World) (cell : Nat) (ω : Entropy.Stream)
    (cost : PrivacyGuarantee := fixedCost) : Option (ByteArray × World) := do
  if w.tokens cell = 0 then none else do
    let s ← w.refs[cell]?
    if w.locks[cell]? ≠ some false then none else do
      let ticket ← (reserveBudgetSlot fixedDPCharge s cost).2
      let start := opened (reserve (seed w ω) cell cost)
      let bytes := readBytes start 4096
      return (bytes,finish (advance start 4096) cell ticket)

/-- Read the bytes and return world from the very same admitted call. The
    open/read path starts after reservation, and finalization preserves the
    other idle slots as well as every ownership token. -/
private theorem admittedSource (w u : World) (cell : Nat) (ω : Entropy.Stream) (bytes : ByteArray)
    {cost : PrivacyGuarantee} (step : admittedTurn w cell ω cost = some (bytes,u)) :
    (let reserved := reserve (seed w ω) cell cost
     let start := opened reserved
     ∃ ticket, source.openSource reserved () start ∧
       source.read () (USize.ofNat (min 4096 1048576)) start bytes (advance start bytes.size) ∧
       byteView bytes = Entropy.slice ω 0 4096 ∧ u = finish (advance start bytes.size) cell ticket) ∧
    u.tokens = w.tokens ∧ (∀ j s, j ≠ cell → idle () j s w → idle () j s u) ∧
      (∃ s, idle () cell s u ∧ s.busy = false) ∧
      ∃ before current ticket, w.refs[cell]? = some before ∧
        reserveBudgetSlot fixedDPCharge before cost = (current,some ticket) ∧
        idle () cell (finishBudgetSlot current ticket) u := by
  have tokens (w : World) (cell : Nat) (f : Slot → Slot) : (transition w cell f).tokens = w.tokens := by
    unfold transition
    split <;> rfl
  simp only [admittedTurn,Option.bind_eq_bind,Option.pure_def] at step
  split at step
  · cases step
  · cases h : w.refs[cell]? with
    | none => simp [h,Option.bind] at step
    | some s =>
      simp only [h,Option.bind] at step
      split at step
      · cases step
      · cases grant : (reserveBudgetSlot fixedDPCharge s cost).2 with
        | none => simp [grant] at step
        | some ticket =>
          simp only [grant,Option.some.injEq,Prod.mk.injEq] at step
          obtain ⟨rfl,rfl⟩ := step
          have stream : (reserve (seed w ω) cell cost).stream = ω := by
            unfold reserve transition
            split <;> rfl
          rename_i unlocked
          have unlocked' : w.locks[cell]? = some false := Decidable.not_not.mp unlocked
          have reserved := transitionTarget (seed w ω) cell
            (fun s => (reserveBudgetSlot fixedDPCharge s cost).1) s h unlocked'
          have final := transitionTarget (advance (opened (reserve (seed w ω) cell cost)) 4096) cell
            (fun s => finishBudgetSlot s ticket) _ reserved.1 reserved.2
          refine ⟨⟨ticket,rfl,?_,?_,?_⟩,(tokens _ _ _).trans (tokens _ _ _),?_,?_,?_⟩
          · rw [readBytes_size]
            exact read4096 _ rfl
          · change (Compact.cursor _).view = _
            rw [Compact.view_cursor]
            exact congrArg (fun τ => Entropy.slice τ 0 4096) stream
          · rw [readBytes_size]
          · intro j slot apart ⟨oldRef,oldLock⟩
            have finalFrame := transitionFrame (advance (opened (reserve (seed w ω) cell cost)) 4096)
              cell (fun s => finishBudgetSlot s ticket) j apart
            have reservedFrame := transitionFrame (seed w ω) cell
              (fun s => (reserveBudgetSlot fixedDPCharge s cost).1) j apart
            change view.value Slot ⟨j,rfl⟩ w = some slot at oldRef
            rw [view_slot] at oldRef
            constructor
            · rw [view_slot]
              exact finalFrame.1.trans (reservedFrame.1.trans oldRef)
            · exact finalFrame.2.trans (reservedFrame.2.trans oldLock)
          · refine ⟨_,⟨by rw [view_slot]; exact final.1,final.2⟩,?_⟩
            simp only [reserveBudgetSlot] at grant ⊢
            split at grant
            · cases grant
            · unfold commitBudgetSlot at grant ⊢
              split at grant <;> rename_i enabled
              · have eq := Option.some.inj grant
                subst ticket
                simp [enabled,finishBudgetSlot]
              · cases grant
          · refine ⟨s,(reserveBudgetSlot fixedDPCharge s cost).1,ticket,rfl,?_,?_⟩
            · exact Prod.ext rfl grant
            · exact ⟨by rw [view_slot]; exact final.1,final.2⟩

-- The buffer that the source returned, not a rebuilt tape or a second
-- draw, supplies the shared reservation driver.
private def inputCursor (bytes : ByteArray) : Compact.Cursor := ⟨bytes,0,Nat.zero_le _⟩

private theorem driverFromRead {w u : World} {cell : Nat} {ω : Entropy.Stream} {bytes : ByteArray}
    {cost : PrivacyGuarantee} (admitted : admittedTurn w cell ω cost = some (bytes,u))
    (release : Compact.Sampler (Except E A)) :
    ∃ before after, w.refs[cell]? = some before ∧ idle () cell after u ∧
      runBudgetCursor fixedDPCharge cost release before (inputCursor bytes) =
        (release.run (inputCursor bytes)).map (fun (result,residual) => ((result.map some,after),residual)) := by
  obtain ⟨_,_,_,_,before,current,ticket,entry,reserved,finalized⟩ := admittedSource w u cell ω bytes admitted
  refine ⟨before,finishBudgetSlot current ticket,entry,finalized,?_⟩
  rw [runBudgetCursor_eq,reserved]

/-- info: '_private.tests.seeded_heap_model.0.driverFromRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms driverFromRead

-- The first cell exists before the ordinary release; the second is
-- allocated after it. Both tokens are issued in the returned world.
private def startupTurn (ω : Entropy.Stream) : ByteArray × World :=
  let start := allocate (opened (seed root ω))
  let bytes := readBytes start 4096
  (bytes,{ allocate (advance start 4096) with tokens := fun j => if j < 2 then 1 else 0 })

private def startOwned (ω : Entropy.Stream) : World := (startupTurn ω).2

private theorem startupReturn (ω : Entropy.Stream) :
    let start := allocate (opened (seed root ω))
    let bytes := (startupTurn ω).1
    source.openSource (seed root ω) () (opened (seed root ω)) ∧
      source.read () (USize.ofNat (min 4096 1048576)) start bytes (advance start bytes.size) ∧
      byteView bytes = Entropy.slice ω 0 4096 ∧
      idle () 0 initial (startOwned ω) ∧ idle () 1 initial (startOwned ω) ∧
      refs.references 0 1 (startOwned ω) ∧ refs.references 1 1 (startOwned ω) := by
  dsimp only
  refine ⟨rfl,?_,Compact.view_cursor _,?_,?_,rfl,rfl⟩
  · rw [show (startupTurn ω).1 = readBytes (allocate (opened (seed root ω))) 4096 from rfl,
      readBytes_size]
    exact read4096 _ rfl
  · exact ⟨by simp only [view_slot]; rfl,rfl⟩
  · exact ⟨by simp only [view_slot]; rfl,rfl⟩

-- Reached calls can start only in this allocation and ownership state,
-- or at the output of an admitted call or a live ownership operation.
private inductive Reached : World → Prop where
  | startup (ω) : Reached (startOwned ω)
  | reference {w u cell action} : Reached w → referenceTurn action cell w = some u → Reached u
  | submit {w u cell ω bytes} : Reached w → admittedTurn w cell ω = some (bytes,u) → Reached u

private theorem reachedPort {w : World} (reached : Reached w) :
    (∀ action cell n, refs.references cell (n+1) w → ∃ u,
      referenceTurn action cell w = some u ∧ Reached u ∧ refs.references cell (action.remaining n) u ∧
      (∀ j s, idle () j s w → idle () j s u) ∧ ∀ j, j ≠ cell → u.tokens j = w.tokens j) ∧
    (∀ cell, refs.references cell 0 w → ∀ ω, admittedTurn w cell ω = none) ∧
    (∀ cell ω bytes u, admittedTurn w cell ω = some (bytes,u) →
      Reached u ∧ byteView bytes = Entropy.slice ω 0 4096 ∧ u.tokens = w.tokens ∧
        (∀ j s, j ≠ cell → idle () j s w → idle () j s u)) := by
  refine ⟨?_,?_,?_⟩
  · intro action cell n count
    let u := {w with tokens := Function.update w.tokens cell (action.remaining n)}
    have step : referenceTurn action cell w = some u := by
      change w.tokens cell = n+1 at count
      simp [referenceTurn,count,u]
    exact ⟨u,step,reached.reference step,by simp [refs,u],referenceFrame action cell w u step⟩
  · intro cell empty ω
    change w.tokens cell = 0 at empty
    simp [admittedTurn,empty]
  · intro cell ω bytes u h
    obtain ⟨⟨_,_,_,observed,_⟩,counts,frame,_,_⟩ := admittedSource w u cell ω bytes h
    exact ⟨reached.submit h,observed,counts,frame⟩

private theorem ownedIdle {w : World} (reached : Reached w) (j : Nat) (owned : 0 < w.tokens j) :
    ∃ s, idle () j s w ∧ s.busy = false := by
  induction reached with
  | startup ω =>
    change 0 < (if j < 2 then 1 else 0) at owned
    obtain ⟨_,_,_,first,second,_,_⟩ := startupReturn ω
    split at owned <;> rename_i bound
    · have index : j = 0 ∨ j = 1 := by omega
      obtain rfl | rfl := index
      · exact ⟨initial,first,rfl⟩
      · exact ⟨initial,second,rfl⟩
    · omega
  | @reference w u cell action reached step ih =>
    have frame := referenceFrame action cell w u step
    have before : 0 < w.tokens j := by
      by_cases same : j = cell
      · subst cell
        by_cases empty : w.tokens j = 0
        · simp [referenceTurn,empty] at step
        · omega
      · rwa [frame.2 j same] at owned
    obtain ⟨s,live,free⟩ := ih before
    exact ⟨s,frame.1 j s live,free⟩
  | @submit w u cell ω bytes reached step ih =>
    obtain ⟨_,counts,frame,target,_⟩ := admittedSource w u cell ω bytes step
    by_cases same : j = cell
    · exact same.symm ▸ target
    · rw [counts] at owned
      obtain ⟨s,live,free⟩ := ih owned
      exact ⟨s,frame j s same live,free⟩

-- A public read returns with the original world. Vacancy is checked before
-- the heap can be read, even though the model never reclaims the cell.
private def reportTurn (w : World) (cell : Nat) : Option FixedBudget × World :=
  (if w.tokens cell = 0 then none else w.refs[cell]?.bind BudgetSlot.ready,w)

private theorem reportOwned {w : World} (reached : Reached w) (j : Nat) (owned : 0 < w.tokens j) :
    ∃ s, idle () j s w ∧ reportTurn w j = (some s.budget,w) := by
  obtain ⟨s,live,free⟩ := ownedIdle reached j owned
  have present := live.1
  change view.value Slot ⟨j,rfl⟩ w = some s at present
  rw [view_slot] at present
  exact ⟨s,live,by simp [reportTurn,show w.tokens j ≠ 0 by omega,present,BudgetSlot.ready,free]⟩

/-- `none` is a refusal to execute a draw: it keeps the original world,
    including its unopened source or unused suffix. -/
private def submitTurn (w : World) (cell : Nat) (ω : Entropy.Stream)
    (cost : PrivacyGuarantee := fixedCost) : Option ByteArray × World :=
  match admittedTurn w cell ω cost with
  | none => (none,w)
  | some (bytes,u) => (some bytes,u)

private theorem fixedCostDenied {w : World} {j : Nat} {entry : Slot}
    (present : w.refs[j]? = some entry) (cost : PrivacyGuarantee)
    (denied : fixedDPCharge entry.budget cost = none) (ω : Entropy.Stream) :
    submitTurn w j ω cost = (none,w) := by
  cases busy : entry.busy <;>
    simp [submitTurn,admittedTurn,present,reserveBudgetSlot,BudgetSlot.ready,busy,denied]

/-- info: '_private.tests.seeded_heap_model.0.fixedCostDenied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedCostDenied

private theorem deniedOrVacant {w : World} (j : Nat)
    (denied : w.tokens j = 0 ∨ (w.refs[j]?.map BudgetSlot.budget) = some []) :
    ∀ ω, submitTurn w j ω = (none,w) := by
  intro ω
  have refuse : admittedTurn w j ω = none := by
    rcases denied with vacant | spent
    · simp [admittedTurn,vacant]
    · cases found : w.refs[j]? with
      | none => simp [found] at spent
      | some s =>
        have budget : s.budget = [] := by simpa [found] using spent
        cases busy : s.busy <;>
          simp [admittedTurn,found,reserveBudgetSlot,BudgetSlot.ready,busy,budget,fixedDPCharge,fixedSlotCharge]
  simp [submitTurn,refuse]

/-- info: '_private.tests.seeded_heap_model.0.reachedPort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reachedPort

/-- info: '_private.tests.seeded_heap_model.0.reportOwned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reportOwned

/-- info: '_private.tests.seeded_heap_model.0.deniedOrVacant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deniedOrVacant

-- Drop the original token, submit through the survivor, then drop the
-- last token. Also drop the other cell's token while its budget is
-- unspent, so the stale-handle rejection cannot be explained by accounting.
#guard
  let ω : Entropy.Stream := fun _ => 7
  let τ : Entropy.Stream := fun _ => 11
  (do
      let kept ← referenceTurn .retain 0 (startOwned ω)
      let survivor ← referenceTurn .release 0 kept
      let (_,used) ← admittedTurn survivor 0 τ
      let dropped ← referenceTurn .release 0 used
      let stale ← referenceTurn .release 1 dropped
      pure (survivor.tokens 0, used.refs[0]?.map BudgetSlot.budget,
        dropped.tokens 1, stale.refs[1]?.map BudgetSlot.budget,
        (admittedTurn dropped 0 τ).isNone, (admittedTurn stale 1 τ).isNone,
        (reportTurn stale 1).1.isNone)) ==
    some (1,some [],1,some [(1,0)],true,true,true)

-- Two different slots admit in sequence. The second call takes the first
-- call's exact returned world, not a freshly allocated heap.
private theorem adjacentReturns {w u v : World} {a b : ByteArray} {i j : Nat}
    {first second : Entropy.Stream} (reached : Reached w)
    (one : admittedTurn w i first = some (a,u))
    (two : admittedTurn u j second = some (b,v)) :
    Reached v ∧ byteView a = Entropy.slice first 0 4096 ∧ byteView b = Entropy.slice second 0 4096 ∧
      v.tokens = w.tokens := by
  obtain ⟨atU,seenA,ownsU,_⟩ := (reachedPort reached).2.2 i first a u one
  obtain ⟨atV,seenB,ownsV,_⟩ := (reachedPort atU).2.2 j second b v two
  exact ⟨atV,seenA,seenB,ownsV.trans ownsU⟩

/-- info: '_private.tests.seeded_heap_model.0.adjacentReturns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adjacentReturns

/-- info: '_private.tests.seeded_heap_model.0.startupReturn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms startupReturn

-- Token identifiers are local to a slot, and `next` is a high-water mark.
-- Removing an identifier does not reclaim the slot or allow reuse of that id.
private structure TokenBook where
  live : Nat → List Nat
  next : Nat → Nat

private def TokenBook.Matches (b : TokenBook) (w : World) : Prop :=
  ∀ j, (b.live j).length = w.tokens j ∧ (b.live j).Nodup ∧ ∀ k ∈ b.live j, k < b.next j

private def initialBook : TokenBook :=
  ⟨fun j => if j < 2 then [0] else [],fun j => if j < 2 then 1 else 0⟩

private theorem initialMatches (ω : Entropy.Stream) : initialBook.Matches (startOwned ω) := by
  intro j
  change (if j < 2 then [0] else []).length = (if j < 2 then 1 else 0) ∧ _
  by_cases cells : j ≤ 1 <;> simp [initialBook,cells]

private def TokenBook.change (b : TokenBook) (action : ReferenceAction) (j k : Nat) : TokenBook :=
  match action with
  | .retain => ⟨Function.update b.live j (b.next j :: b.live j),Function.update b.next j (b.next j + 1)⟩
  | .release => { b with live := Function.update b.live j ((b.live j).erase k) }

private def addressReference (action : ReferenceAction) (b : TokenBook) (w : World) (j k : Nat) :
    Option (TokenBook × World) :=
  if k ∈ b.live j then (referenceTurn action j w).map fun u => (b.change action j k,u) else none

private theorem addressReference_matches {b : TokenBook} {w : World} (matchBook : b.Matches w)
    {j k : Nat} (live : k ∈ b.live j) (action : ReferenceAction) :
    ∃ u, referenceTurn action j w = some u ∧
      addressReference action b w j k = some (b.change action j k,u) ∧
      (b.change action j k).Matches u := by
  obtain ⟨size,unique,bound⟩ := matchBook j
  have positive : 0 < w.tokens j := size ▸ List.length_pos_of_mem live
  let n := w.tokens j - 1
  have count : refs.references j (n+1) w := by
    change w.tokens j = w.tokens j - 1 + 1
    omega
  let u := { w with tokens := Function.update w.tokens j (action.remaining n) }
  have step : referenceTurn action j w = some u := by
    change w.tokens j = n+1 at count
    simp [referenceTurn,count,u]
  refine ⟨u,step,by simp [addressReference,live,step],?_⟩
  have after : u.tokens j = action.remaining n := Function.update_self ..
  intro i
  by_cases same : i = j
  · subst i
    cases action with
    | retain =>
      have fresh : b.next j ∉ b.live j := fun old => (Nat.lt_irrefl _) (bound _ old)
      simp only [TokenBook.change,Function.update_self,List.length_cons,List.nodup_cons,
        List.mem_cons,after,ReferenceAction.remaining]
      refine ⟨by omega,⟨fresh,unique⟩,?_⟩
      intro a h
      rcases h with rfl | h
      · omega
      · have := bound a h
        omega
    | release =>
      simp only [TokenBook.change,Function.update_self,List.length_erase_of_mem live,after,
        ReferenceAction.remaining]
      exact ⟨by omega,unique.erase _,fun a h => bound a (List.mem_of_mem_erase h)⟩
  · cases action <;> simpa [TokenBook.change,u,Function.update_of_ne same] using matchBook i

private theorem addressReference_ok {b : TokenBook} {w : World} (matchBook : b.Matches w)
    (reached : Reached w) {j k : Nat} (live : k ∈ b.live j) (action : ReferenceAction) :
    ∃ u, addressReference action b w j k = some (b.change action j k,u) ∧
      Reached u ∧ (b.change action j k).Matches u := by
  obtain ⟨u,step,addressed,matching⟩ := addressReference_matches matchBook live action
  exact ⟨u,addressed,reached.reference step,matching⟩

private def addressSubmit (b : TokenBook) (w : World) (j k : Nat) (ω : Entropy.Stream)
    (cost : PrivacyGuarantee := fixedCost) : Option ByteArray × World :=
  if k ∈ b.live j then submitTurn w j ω cost else (none,w)

private def addressReport (b : TokenBook) (w : World) (j k : Nat) : Option FixedBudget × World :=
  if k ∈ b.live j then reportTurn w j else (none,w)

private theorem addressSubmit_preserves {b : TokenBook} {w : World} (matching : b.Matches w)
    (reached : Reached w) (j k : Nat) (ω : Entropy.Stream) :
    Reached (addressSubmit b w j k ω).2 ∧
      b.Matches (addressSubmit b w j k ω).2 := by
  by_cases live : k ∈ b.live j
  · rw [show addressSubmit b w j k ω = submitTurn w j ω by simp [addressSubmit,live]]
    unfold submitTurn
    split
    · exact ⟨reached,matching⟩
    · rename_i bytes u step
      obtain ⟨atU,_,counts,_⟩ := (reachedPort reached).2.2 j ω bytes u step
      exact ⟨atU,fun i => by simpa only [counts] using matching i⟩
  · simpa [addressSubmit,live] using And.intro reached matching

private theorem addressReport_ok {b : TokenBook} {w : World} (matching : b.Matches w)
    (reached : Reached w) {j k : Nat} (live : k ∈ b.live j) :
    ∃ s, idle () j s w ∧ addressReport b w j k = (some s.budget,w) := by
  have positive : 0 < w.tokens j := (matching j).1 ▸ List.length_pos_of_mem live
  obtain ⟨s,idleAt,reported⟩ := reportOwned reached j positive
  exact ⟨s,idleAt,by simp [addressReport,live,reported]⟩

private theorem TokenBook.release_resolves {b : TokenBook} {w : World} (matching : b.Matches w)
    (j k a : Nat) : a ∈ (b.change .release j k).live j ↔ a ≠ k ∧ a ∈ b.live j := by
  simp only [TokenBook.change,Function.update_self,List.Nodup.mem_erase_iff (matching j).2.1]

private theorem TokenBook.stale_stays_stale {b : TokenBook} {j k : Nat}
    (stale : k ∉ b.live j) (issued : k < b.next j) (action : ReferenceAction) (i a : Nat) :
    k ∉ (b.change action i a).live j ∧ k < (b.change action i a).next j := by
  by_cases eq : j = i
  · subst i
    cases action with
    | retain =>
      simpa [TokenBook.change,show k ≠ b.next j by omega,stale] using (show k < b.next j + 1 by omega)
    | release =>
      exact ⟨by simpa only [TokenBook.change,Function.update_self] using
        (fun h => stale (List.mem_of_mem_erase h) : k ∉ (b.live j).erase a),issued⟩
  · cases action <;> simpa [TokenBook.change,Function.update_of_ne eq] using And.intro stale issued

/-- info: '_private.tests.seeded_heap_model.0.addressReference_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms addressReference_ok

/-- info: '_private.tests.seeded_heap_model.0.addressSubmit_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms addressSubmit_preserves

/-- info: '_private.tests.seeded_heap_model.0.addressReport_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms addressReport_ok

/-- info: '_private.tests.seeded_heap_model.0.TokenBook.release_resolves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenBook.release_resolves

/-- info: '_private.tests.seeded_heap_model.0.TokenBook.stale_stays_stale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TokenBook.stale_stays_stale

#eval show IO Unit from do
  let w := startOwned (fun _ => 7)
  let some (book,w) := addressReference .retain initialBook w 0 0
    | throw (IO.userError "retain through the original token failed")
  let some (book,w) := addressReference .release book w 0 0
    | throw (IO.userError "release through the original token failed")
  unless (addressSubmit book w 0 0 (fun _ => 99)).1.isNone &&
      (addressReport book w 0 0).1.isNone && (addressReport book w 0 1).1 == some [(1,0)] do
    throw (IO.userError "released token must not resolve through its surviving alias")
  let some (book,w) := addressReference .retain book w 0 1
    | throw (IO.userError "retain through the surviving alias failed")
  let some entry := w.refs[0]? | throw (IO.userError "live alias has no entry slot")
  let (some bytes,w) := addressSubmit book w 0 2 (fun _ => 11)
    | throw (IO.userError "submission through the newest alias failed")
  let draw : Compact.Sampler (Except Unit Sampling.Byte) := do
    let b ← Compact.Sampler.byte
    pure (.ok b)
  let some ((.ok (some drawn),finalized),residual) :=
      runBudgetCursor fixedDPCharge fixedCost draw entry (inputCursor bytes)
    | throw (IO.userError "the shared driver did not complete the draw")
  let some returned := w.refs[0]? | throw (IO.userError "admitted call lost its slot")
  unless drawn == 11 && residual.view == List.replicate 4095 11 &&
      finalized.generation == returned.generation && finalized.busy == returned.busy &&
      finalized.budget == returned.budget && (addressReport book w 0 1).1 == some [] &&
      (addressReport book w 0 0).1.isNone && (addressReport book w 1 0).1 == some [(1,0)] do
    throw (IO.userError "alias submission changed the wrong slot or cursor")
  let failing : Compact.Sampler (Except Unit Sampling.Byte) := do
    let _ ← Compact.Sampler.byte
    pure (.error ())
  let some ((.error (),finalized),residual) := runBudgetCursor fixedDPCharge fixedCost failing entry (inputCursor bytes)
    | throw (IO.userError "driver did not distinguish the completed failure from exhaustion")
  unless !finalized.busy && finalized.budget == returned.budget && residual.view == List.replicate 4095 11 do
    throw (IO.userError "completed failure lost its charge or residual cursor")

-- The third cell has an approximate-DP filter budget and ledger instead
-- of a list of fixed slots. It shares their entropy, locks and ownership.
private def filterInitial : FilterSlot := BudgetSlot.initial ((3,1),[])

private def afterMixedRead (w : World) : World :=
  let fixed := allocate w
  { (allocateLock fixed) with
    tokens := fun j => if j < 3 then 1 else 0
    filter := some filterInitial }

private def mixedStartup (ω : Entropy.Stream) : ByteArray × World :=
  let start := allocate (opened (seed root ω))
  (readBytes start 4096,afterMixedRead (advance start 4096))

private abbrev mixedKey : SpaceKey := ⟨.int,.absolute .nat⟩
private def mixedLaplace : mixedKey.SamplerMeas Int :=
  makeDiscreteLaplace ({} : IntDomain Int) (.unit : AbsoluteDistance Nat) 1 1 (by decide) (by decide)

private inductive StartupValue where
  | handle (token : Nat)
  | ordinary (answer : Int)
  deriving BEq

private def startupValues (a : Int) : List StartupValue :=
  [.handle 0,.ordinary a,.handle 1,.handle 2]

-- Only a completed draw continues into the final two allocations. The
-- caller gets its residual cursor, not the cursor at the end of the refill.
private def runMixedStartup (x : Int) (ω : Entropy.Stream) :
    Option (List StartupValue × World × Compact.Cursor) := do
  let start := allocate (opened (seed root ω))
  let bytes := readBytes start 4096
  let (a,residual) ← (mixedLaplace.eval x).run (inputCursor bytes)
  return (startupValues a,afterMixedRead (advance start 4096),residual)

private theorem mixedStartupResult (x : Int) (ω : Entropy.Stream) :
    runMixedStartup x ω = ((mixedLaplace.eval x).run (inputCursor (mixedStartup ω).1)).map
      (fun (a,residual) => (startupValues a,(mixedStartup ω).2,residual)) := by
  unfold runMixedStartup mixedStartup
  dsimp only
  cases (mixedLaplace.eval x).run _ with
  | none => rfl
  | some pair => cases pair; rfl

private theorem mixedStartupLayout (ω : Entropy.Stream) :
    let w := (mixedStartup ω).2
    idle () 0 initial w ∧ idle () 1 initial w ∧ w.refs[2]? = none ∧
      w.filter = some filterInitial ∧ w.locks[2]? = some false := by
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl,rfl⟩

private def mixedStartupSampler (x : Int) : Compact.Sampler (List StartupValue) :=
  (mixedLaplace.eval x).map startupValues

private theorem mixedStartupSampler_normalized (x : Int) (valid : Domain.member mixedLaplace.inputDomain x) :
    (mixedStartupSampler x).Normalized :=
  Compact.Sampler.map_normalized _ _ (mixedLaplace.normalized x valid)

private theorem mixedStartupObservation (x : Int) (ω : Entropy.Stream) :
    (runMixedStartup x ω).map (fun (values,_,residual) => (values,residual)) =
      (mixedStartupSampler x).run (inputCursor (mixedStartup ω).1) := by
  rw [mixedStartupResult]
  simp only [mixedStartupSampler,Compact.Sampler.map,Compact.Sampler.run_bind,Compact.Sampler.run_pure]
  cases (mixedLaplace.eval x).run _ with
  | none => rfl
  | some pair => cases pair; rfl

private theorem mixedStartupSource (ω : Entropy.Stream) :
    let first := allocate (opened (seed root ω))
    let bytes := (mixedStartup ω).1
    idle () 0 initial first ∧ first.refs[1]? = none ∧ first.filter = none ∧
      source.read () (USize.ofNat (min 4096 1048576)) first bytes (advance first bytes.size) ∧
      byteView bytes = Entropy.slice ω 0 4096 := by
  dsimp only
  refine ⟨⟨rfl,rfl⟩,rfl,rfl,?_,Compact.view_cursor _⟩
  change source.read () _ _ (readBytes _ 4096) (advance _ (readBytes _ 4096).size)
  rw [readBytes_size]
  exact read4096 _ rfl

/-- info: '_private.tests.seeded_heap_model.0.mixedStartupObservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixedStartupObservation

/-- info: '_private.tests.seeded_heap_model.0.mixedStartupSampler_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixedStartupSampler_normalized

/-- info: '_private.tests.seeded_heap_model.0.mixedStartupSource' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixedStartupSource

/-- info: '_private.tests.seeded_heap_model.0.mixedStartupResult' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixedStartupResult

/-- info: '_private.tests.seeded_heap_model.0.mixedStartupLayout' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixedStartupLayout

private def mixedBook : TokenBook :=
  ⟨Function.update initialBook.live 2 [0],Function.update initialBook.next 2 1⟩

private theorem mixedStartupMatches (ω : Entropy.Stream) : mixedBook.Matches (mixedStartup ω).2 := by
  intro j
  rcases Nat.lt_trichotomy j 2 with prior | rfl | after
  · have ne : j ≠ 2 := Nat.ne_of_lt prior
    have bound : j < 3 := by omega
    have first : j ≤ 1 := by omega
    simp [mixedBook,initialBook,mixedStartup,afterMixedRead,Function.update_of_ne ne,first,bound]
  · simp [mixedBook,mixedStartup,afterMixedRead]
  · have ne : j ≠ 2 := Nat.ne_of_gt after
    have first : ¬ j ≤ 1 := by omega
    have bound : ¬ j < 3 := by omega
    simp [mixedBook,initialBook,mixedStartup,afterMixedRead,Function.update_of_ne ne,first,bound]

private def filterCharge : FilterBudget → (PrivacyGuarantee × PrivacyGuarantee) → Option FilterBudget :=
  recordBudgetCharge (scalarDPFilterCharge (1/4))

private def filterReport (w : World) : Option (Except Error RealizedPrivacyLoss) :=
  if w.tokens 2 = 0 || w.locks[2]? != some false then none else
    (w.filter.bind BudgetSlot.ready).map fun budget => reportBudgetLedger budget.2 .ok

-- An unowned or denied filter request keeps the entry world. Exhaustion
-- in an admitted request is not a completed return from the driver.
private def filterSubmit (w : World) (ω : Entropy.Stream) (q : PrivacyGuarantee × PrivacyGuarantee)
    (release : Compact.Sampler (Except E A)) : Option (Except E (Option A) × World × Compact.Cursor) := do
  let empty := inputCursor ByteArray.empty
  if w.tokens 2 = 0 || w.locks[2]? != some false then return (.ok none,w,empty)
  let entry ← w.filter
  let (current,ticket) := reserveBudgetSlot filterCharge entry q
  if ticket.isNone then return (.ok none,w,empty)
  let reserved := { seed w ω with filter := some current }
  let start := opened reserved
  let bytes := readBytes start 4096
  let ((result,after),residual) ← runBudgetCursor filterCharge q release entry (inputCursor bytes)
  return (result,{ advance start 4096 with filter := some after },residual)

private theorem filterSubmitFrame {w u : World} {ω : Entropy.Stream}
    {q : PrivacyGuarantee × PrivacyGuarantee} {release : Compact.Sampler (Except E A)}
    {result : Except E (Option A)} {residual : Compact.Cursor}
    (returned : filterSubmit w ω q release = some (result,u,residual)) :
    u.refs = w.refs ∧ u.locks = w.locks ∧ u.tokens = w.tokens := by
  unfold filterSubmit at returned
  simp only [Option.bind_eq_bind,Option.pure_def] at returned
  split at returned
  · cases returned
    exact ⟨rfl,rfl,rfl⟩
  · cases entry : w.filter with
    | none => simp [entry,Option.bind] at returned
    | some s =>
      simp only [entry,Option.bind] at returned
      split at returned
      · cases returned
        exact ⟨rfl,rfl,rfl⟩
      · split at returned
        · contradiction
        · rename_i run wrapped eq
          obtain ⟨⟨out,next⟩,cursor⟩ := wrapped
          simp only [Option.some.injEq,Prod.mk.injEq] at returned
          obtain ⟨_,rfl,_⟩ := returned
          exact ⟨rfl,rfl,rfl⟩

-- Invalid tokens are distinct from budget denial and buffer exhaustion.
-- In particular the filter ledger is never read through a dead alias.
private def addressFilterSubmit (b : TokenBook) (w : World) (k : Nat) (ω : Entropy.Stream)
    (q : PrivacyGuarantee × PrivacyGuarantee) (release : Compact.Sampler (Except E A)) :
    Except Unit (Option (Except E (Option A) × World × Compact.Cursor)) :=
  if k ∈ b.live 2 then .ok (filterSubmit w ω q release) else .error ()

private def addressFilterReport (b : TokenBook) (w : World) (k : Nat) :
    Except Unit (Option (Except Error RealizedPrivacyLoss) × World) :=
  if k ∈ b.live 2 then .ok (filterReport w,w) else .error ()

private theorem addressFilterSubmit_preserves {b : TokenBook} {w u : World} (matching : b.Matches w)
    {k : Nat} {ω : Entropy.Stream} {q : PrivacyGuarantee × PrivacyGuarantee}
    {release : Compact.Sampler (Except E A)} {result : Except E (Option A)} {residual : Compact.Cursor}
    (returned : addressFilterSubmit b w k ω q release = .ok (some (result,u,residual))) :
    k ∈ b.live 2 ∧ b.Matches u ∧ u.refs = w.refs ∧ u.locks = w.locks := by
  unfold addressFilterSubmit at returned
  split at returned
  · rename_i live
    obtain ⟨fixed,locks,counts⟩ := filterSubmitFrame (Except.ok.inj returned)
    exact ⟨live,fun i => by simpa only [counts] using matching i,fixed,locks⟩
  · contradiction

private theorem addressFilterReport_live {b : TokenBook} {w : World} (matching : b.Matches w)
    {k : Nat} (live : k ∈ b.live 2) {entry : FilterSlot} (present : w.filter = some entry)
    (free : entry.busy = false) (unlocked : w.locks[2]? = some false) :
    addressFilterReport b w k = .ok (some (reportBudgetLedger entry.budget.2 .ok),w) := by
  have count : w.tokens 2 ≠ 0 := Nat.ne_of_gt ((matching 2).1 ▸ List.length_pos_of_mem live)
  simp [addressFilterReport,live,filterReport,count,unlocked,present,BudgetSlot.ready,free]

private theorem addressFilter_stale {b : TokenBook} {w : World} {k : Nat} (stale : k ∉ b.live 2)
    (ω : Entropy.Stream) (q : PrivacyGuarantee × PrivacyGuarantee)
    (release : Compact.Sampler (Except E A)) :
    addressFilterSubmit b w k ω q release = .error () ∧ addressFilterReport b w k = .error () := by
  simp [addressFilterSubmit,addressFilterReport,stale]

private theorem filterCommitted {w : World} {entry : FilterSlot} {ω : Entropy.Stream}
    (owned : w.tokens 2 ≠ 0) (unlocked : w.locks[2]? = some false) (present : w.filter = some entry)
    (q : PrivacyGuarantee × PrivacyGuarantee) (free : entry.busy = false) (next : Rat × Rat)
    (allowed : scalarDPFilterCharge (1/4) entry.budget.1 q.1 = some next)
    (release : Compact.Sampler (Except E A)) :
    let budget := (next,q.2 :: entry.budget.2)
    let current : FilterSlot := ⟨entry.generation+1,true,budget⟩
    let start := opened { seed w ω with filter := some current }
    filterSubmit w ω q release =
      (release.run (inputCursor (readBytes start 4096))).map fun (result,residual) =>
        (result.map some,{ advance start 4096 with
          filter := some ⟨entry.generation+1,false,budget⟩ },residual) := by
  have charged : filterCharge entry.budget q = some (next,q.2 :: entry.budget.2) := by
    simp only [filterCharge,recordBudgetCharge,allowed,Option.map_some]
  have reserved : reserveBudgetSlot filterCharge entry q =
      (⟨entry.generation+1,true,(next,q.2 :: entry.budget.2)⟩,some (entry.generation+1)) := by
    obtain ⟨gen,busy,budget⟩ := entry
    cases busy <;> first | exact reserveBudgetSlot_accept _ _ _ _ _ charged | contradiction
  dsimp only
  simp only [filterSubmit,owned,unlocked,beq_self_eq_true,bne,decide_false,
    Bool.false_or,Bool.false_eq_true,ite_false,Option.bind_eq_bind,present,Option.bind,reserved,
    Option.isNone_some,runBudgetCursor_eq,Option.pure_def,finishBudgetSlot,ite_true]
  cases release.run _ with
  | none => rfl
  | some pair => cases pair; rfl

private theorem filterReservedSource (w : World) (ω : Entropy.Stream) (current : FilterSlot) (used : Nat) :
    source.OpenReadChain { seed w ω with filter := some current } ω used id := by
  exact seededSource { w with filter := some current } ω used id rfl rfl rfl

private theorem filterDenied {w : World} {entry : FilterSlot} (existsEntry : w.filter = some entry)
    (q : PrivacyGuarantee × PrivacyGuarantee)
    (denied : (reserveBudgetSlot filterCharge entry q).2 = none)
    (ω : Entropy.Stream) (release : Compact.Sampler (Except E A)) :
    filterSubmit w ω q release = some (.ok none,w,inputCursor ByteArray.empty) := by
  simp [filterSubmit,existsEntry,denied]

private theorem fixedSubmitFramesFilter {w u : World} {cell : Nat} {ω : Entropy.Stream}
    {bytes : ByteArray} {cost : PrivacyGuarantee}
    (returned : admittedTurn w cell ω cost = some (bytes,u)) : u.filter = w.filter := by
  obtain ⟨⟨ticket,_,_,_,rfl⟩,_,_,_,_⟩ := admittedSource w u cell ω bytes returned
  have same (w : World) (f : Slot → Slot) : (transition w cell f).filter = w.filter := by
    unfold transition
    split <;> rfl
  exact (same _ _).trans (same _ _)

/-- info: '_private.tests.seeded_heap_model.0.filterSubmitFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms filterSubmitFrame

/-- info: '_private.tests.seeded_heap_model.0.fixedSubmitFramesFilter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedSubmitFramesFilter

/-- info: '_private.tests.seeded_heap_model.0.filterReservedSource' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms filterReservedSource

/-- info: '_private.tests.seeded_heap_model.0.filterDenied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms filterDenied

/-- info: '_private.tests.seeded_heap_model.0.filterCommitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms filterCommitted

private inductive TypedRequest where
  | answer
  | declaredError

private def typedRender (q : TypedRequest) (a : Int) : Value :=
  match q with
  | .answer => .mk .int a
  | .declaredError => .mk .bool false

private def typedMeasurement (q : TypedRequest) : mixedKey.SamplerMeas Value :=
  mixedLaplace.postprocess (typedRender q)

private def typedCost (q : TypedRequest) : PrivacyGuarantee := (typedMeasurement q).map (1 : Nat)

private def typedRelease (x : Int) (q : TypedRequest) : Compact.Sampler (Except Value Value) :=
  ((typedMeasurement q).eval x).map fun a => match q with
    | .answer => .ok a
    | .declaredError => .error a

private theorem typedRelease_normalized (x : Int) (q : TypedRequest)
    (valid : Domain.member (typedMeasurement q).inputDomain x) : (typedRelease x q).Normalized :=
  Compact.Sampler.map_normalized _ _ ((typedMeasurement q).normalized x valid)

-- The public observer encodes a completed declared failure as its value,
-- as in the mixed roster transcript. This erasure does not swallow denial
-- or exhaustion, which live outside the completed sampler result.
private theorem typedRelease_observation (x : Int) (q : TypedRequest) (cursor : Compact.Cursor) :
    ((typedRelease x q).run cursor).map (fun (result,next) => ((match result with | .ok a | .error a => a),next)) =
      ((typedMeasurement q).eval x).run cursor := by
  simp only [typedRelease,Compact.Sampler.map,Compact.Sampler.run_bind,Compact.Sampler.run_pure]
  cases ((typedMeasurement q).eval x).run cursor with
  | none => rfl
  | some pair => cases pair; cases q <;> rfl

private abbrev TypedReturn := Except Value (Option Value) × World × Compact.Cursor

private def typedFixedSubmit (b : TokenBook) (w : World) (j k : Nat) (ω : Entropy.Stream)
    (x : Int) (q : TypedRequest) : Except Unit (Option TypedReturn) :=
  if k ∈ b.live j then .ok <| do
    match admittedTurn w j ω (typedCost q) with
    | none => some (.ok none,w,inputCursor ByteArray.empty)
    | some (bytes,u) =>
      let entry ← w.refs[j]?
      let ((result,_),residual) ← runBudgetCursor fixedDPCharge (typedCost q)
        (typedRelease x q) entry (inputCursor bytes)
      return (result,u,residual)
  else .error ()

private def typedSubmit (b : TokenBook) (w : World) (j k : Nat) (ω : Entropy.Stream)
    (x : Int) (q : TypedRequest) : Except Unit (Option TypedReturn) :=
  if j = 2 then addressFilterSubmit b w k ω (typedCost q,typedCost q) (typedRelease x q)
  else typedFixedSubmit b w j k ω x q

private theorem typedFixedFromRead {b : TokenBook} {w u : World} {j k : Nat} {ω : Entropy.Stream}
    {bytes : ByteArray} (x : Int) (q : TypedRequest) (live : k ∈ b.live j)
    (admitted : admittedTurn w j ω (typedCost q) = some (bytes,u)) :
    typedFixedSubmit b w j k ω x q = .ok (((typedRelease x q).run (inputCursor bytes)).map
      (fun (result,residual) => (result.map some,u,residual))) := by
  obtain ⟨entry,after,entryAt,_,driver⟩ := driverFromRead admitted (typedRelease x q)
  simp only [typedFixedSubmit,ite_eq_left live,admitted,entryAt,Option.bind_eq_bind,Option.bind,
    driver,Option.pure_def]
  cases (typedRelease x q).run _ with
  | none => rfl
  | some pair => cases pair; rfl

private theorem typedSubmit_preserves {b : TokenBook} {w u : World} (matching : b.Matches w)
    {j k : Nat} {ω : Entropy.Stream} {x : Int} {q : TypedRequest} {reply : Except Value (Option Value)}
    {cursor : Compact.Cursor} (ret : typedSubmit b w j k ω x q = .ok (some (reply,u,cursor))) :
    k ∈ b.live j ∧ b.Matches u := by
  unfold typedSubmit at ret
  split at ret
  · rename_i filter
    subst j
    exact (addressFilterSubmit_preserves matching ret).imp_right fun h => h.1
  · by_cases live : k ∈ b.live j
    · cases step : admittedTurn w j ω (typedCost q) with
      | none =>
        simp only [typedFixedSubmit,ite_eq_left live,step,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at ret
        obtain ⟨_,rfl,_⟩ := ret
        exact ⟨live,matching⟩
      | some pair =>
        obtain ⟨bytes,v⟩ := pair
        rw [typedFixedFromRead x q live step] at ret
        have counts := (admittedSource _ _ _ _ _ step).2.1
        cases ran : (typedRelease x q).run (inputCursor bytes) with
        | none => simp [ran] at ret
        | some p =>
          obtain ⟨result,residual⟩ := p
          simp only [ran,Option.map_some,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at ret
          obtain ⟨_,rfl,_⟩ := ret
          exact ⟨live,fun i => by simpa only [counts] using matching i⟩
    · simp [typedFixedSubmit,live] at ret

/-- info: '_private.tests.seeded_heap_model.0.typedRelease_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typedRelease_normalized

/-- info: '_private.tests.seeded_heap_model.0.typedFixedFromRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typedFixedFromRead

/-- info: '_private.tests.seeded_heap_model.0.typedSubmit_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typedSubmit_preserves

/-- info: '_private.tests.seeded_heap_model.0.typedRelease_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typedRelease_observation

-- Reachability in the mixed world uses the same token book for both slot
-- kinds. Reports do not need a transition because they return no new world.
private inductive MixedReached : TokenBook → World → Prop where
  | startup {x ω values w residual} : runMixedStartup x ω = some (values,w,residual) → MixedReached mixedBook w
  | reference {b c w u action j k} : MixedReached b w →
      addressReference action b w j k = some (c,u) → MixedReached c u
  | submit {b w u j k ω x q result residual} : MixedReached b w →
      typedSubmit b w j k ω x q = .ok (some (result,u,residual)) → MixedReached b u

private theorem mixedReachedMatches {b : TokenBook} {w : World} (seen : MixedReached b w) : b.Matches w := by
  induction seen with
  | @startup x ω values w residual completed =>
    rw [mixedStartupResult] at completed
    cases draw : (mixedLaplace.eval x).run (inputCursor (mixedStartup ω).1) with
    | none => simp [draw] at completed
    | some pair =>
      obtain ⟨a,cursor⟩ := pair
      simp only [draw,Option.map_some,Option.some.injEq,Prod.mk.injEq] at completed
      obtain ⟨_,rfl,_⟩ := completed
      exact mixedStartupMatches ω
  | @reference b c w u action j k seen step ih =>
    by_cases live : k ∈ b.live j
    · obtain ⟨v,_,eq,matching⟩ := addressReference_matches ih live action
      rw [step] at eq
      cases eq
      exact matching
    · simp [addressReference,live] at step
  | submit _ step ih => exact (typedSubmit_preserves ih step).2

/-- info: '_private.tests.seeded_heap_model.0.mixedReachedMatches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixedReachedMatches

/-- info: '_private.tests.seeded_heap_model.0.addressFilterReport_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms addressFilterReport_live

/-- info: '_private.tests.seeded_heap_model.0.addressFilter_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms addressFilter_stale

#eval show IO Unit from do
  unless (runMixedStartup 17 (fun _ => 0)).isNone do
    throw (IO.userError "an exhausted startup refill published a roster")
  let ω : Entropy.Stream := fun i => if i % 2 = 0 then 255 else 128
  let some (values,initialWorld,tail) := runMixedStartup 17 ω
    | throw (IO.userError "ordinary Laplace draw did not complete")
  unless values == startupValues 17 && tail.view.length == 4092 do
    throw (IO.userError "mixed startup did not publish the one completed draw and three handles")
  let excessive := PrivacyGuarantee.pureDP (Numerics.ofFloat 4)
  let (rejected,initialWorld) := addressSubmit mixedBook initialWorld 0 0 (fun _ => 99) excessive
  unless rejected.isNone && initialWorld.stream 0 == 255 &&
      (initialWorld.refs[0]?.map BudgetSlot.budget) == some [(1,0)] do
    throw (IO.userError "overpriced fixed request opened a source or changed an unused slot")
  let some (a,w) := admittedTurn initialWorld 0 (fun _ => 11)
    | throw (IO.userError "first seeded admission failed")
  let (denied,afterDenial) := submitTurn w 0 (fun _ => 99)
  unless denied.isNone && (reportTurn afterDenial 0).1 == some [] &&
      (reportTurn afterDenial 1).1 == some [(1,0)] do
    throw (IO.userError "denial or between-call budget reports changed")
  let some (b,u) := admittedTurn afterDenial 1 (fun _ => 42)
    | throw (IO.userError "second seeded admission failed")
  let draw : Compact.Sampler (Except Unit Sampling.Byte) := do
    let b ← Compact.Sampler.byte
    pure (.ok b)
  let loss := fixedCost
  let some (book,u) := addressReference .retain mixedBook u 2 0
    | throw (IO.userError "filter retain failed")
  let some (book,u) := addressReference .release book u 2 0
    | throw (IO.userError "filter release failed")
  unless !(addressFilterSubmit book u 0 (fun _ => 99) (loss,loss) draw).isOk &&
      !(addressFilterReport book u 0).isOk do
    throw (IO.userError "dropped filter token remained addressable")
  let .ok (some (.ok (some sampled),v,residual)) := addressFilterSubmit book u 1 (fun _ => 88) (loss,loss) draw
    | throw (IO.userError "filter failed to admit through the surviving alias")
  let .ok (some (.ok none,after,_)) := addressFilterSubmit book v 1 (fun _ => 99) (excessive,excessive) draw
    | throw (IO.userError "filter failed to deny an unaffordable request")
  let .ok (some (.ok report),_) := addressFilterReport book after 1
    | throw (IO.userError "filter did not report through the surviving alias")
  unless sampled == 88 && residual.view == List.replicate 4095 88 &&
      report.approxDP == some (1,0) && after.stream 0 == 88 && after.offset == 4096 &&
      (after.filter.map fun slot => slot.budget.2.length) == some 1 && after.tokens 2 == 1 &&
      (after.refs[0]?.map BudgetSlot.budget) == some [] && (after.refs[1]?.map BudgetSlot.budget) == some [] do
    throw (IO.userError "filter ledger, source, or fixed-cell frame changed")
  unless byteView (mixedStartup ω).1 == Entropy.slice ω 0 4096 &&
      byteView a == List.replicate 4096 11 && byteView b == List.replicate 4096 42 &&
      (u.refs[0]?.map BudgetSlot.budget) == some [] && (u.refs[1]?.map BudgetSlot.budget) == some [] &&
      u.tokens 0 == 1 && u.tokens 1 == 1 do
    throw (IO.userError "resumption changed the bytes, slots or ownership")

#eval show IO Unit from do
  let ω : Entropy.Stream := fun i => if i % 2 = 0 then 255 else 128
  let some (_,w,_) := runMixedStartup 17 ω
    | throw (IO.userError "typed transcript did not start")
  let .ok none := typedSubmit mixedBook w 0 0 (fun _ => 0) 17 .answer
    | throw (IO.userError "fixed exhaustion was reported as a completed call")
  let .ok (some (.ok (some (.mk .int answer)),w,c)) := typedSubmit mixedBook w 0 0 ω 17 .answer
    | throw (IO.userError "typed fixed answer did not complete")
  unless answer == 17 && c.view.length == 4092 do
    throw (IO.userError "typed fixed answer or its residual cursor changed")
  let .ok (some (.error (.mk .bool false),w,c)) := typedSubmit mixedBook w 1 0 ω 17 .declaredError
    | throw (IO.userError "typed fixed declared error did not complete")
  unless (w.refs[1]?.map BudgetSlot.budget) == some [] && c.view.length == 4092 do
    throw (IO.userError "typed fixed declared error did not finalize its charge and cursor")
  let .ok (some (.ok (some (.mk .int answer)),w,c)) := typedSubmit mixedBook w 2 0 ω 17 .answer
    | throw (IO.userError "typed filter answer did not complete")
  let .ok (some (.error (.mk .bool false),w,d)) := typedSubmit mixedBook w 2 0 ω 17 .declaredError
    | throw (IO.userError "typed filter declared error did not complete")
  let .ok (some (.ok report),_) := addressFilterReport mixedBook w 0
    | throw (IO.userError "typed filter report failed")
  unless answer == 17 && c.view.length == 4092 && d.view.length == 4092 && report.approxDP == some (2,0) do
    throw (IO.userError "typed filter did not record charges for both completions")
