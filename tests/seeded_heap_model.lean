module

import OpenDP.Dynamic.NativeMutex
import OpenDP.Samplers

open OpenDP OpenDP.Dynamic

set_option warningAsError true

private abbrev Slot := BudgetSlot Nat
private abbrev Ref (S : Type) := {_i : Nat // S = Slot}

private structure World where
  refs : Array Slot
  locks : Array Bool
  stream : Entropy.Stream
  offset : Nat
  sourceOpen : Bool

private def root : World := ⟨#[],#[],fun _ => 0,0,false⟩
private def initial : Slot := BudgetSlot.initial 1
private def charge (remaining : Nat) : Option Nat :=
  if remaining = 0 then none else some (remaining - 1)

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
    ((reserveBudgetSlot (fun n (_ : Unit) => charge n) a ()).1 = b ∨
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

private theorem refill (w : World) (isOpen : w.sourceOpen = true) :
    source.RefillPath () 4096 w (Entropy.slice w.stream w.offset 4096) (advance w 4096) := by
  let bytes := readBytes w 4096
  have size : bytes.size = 4096 := by simp [bytes,readBytes,Compact.cursor,ByteArray.size]
  have content : (⟨bytes, 0, Nat.zero_le _⟩ : Compact.Cursor).view = Entropy.slice w.stream w.offset 4096 :=
    Compact.view_cursor _
  have call : source.read () (USize.ofNat (min 4096 1048576)) w bytes (advance w 4096) :=
    ⟨isOpen,by rw [Entropy.refillRequest_toNat, min_eq_left (by decide : (4096 : Nat) ≤ 1048576)],
      by rw [size]⟩
  have tail : source.RefillPath () (4096 - bytes.size) (advance w 4096) [] (advance w 4096) := by
    rw [size, Nat.sub_self]
    exact .done _
  simpa only [content,List.append_nil] using
    Entropy.SourceSteps.RefillPath.read (n := 4096) call (by omega) (by rw [size]; decide) tail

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

private def reserve (w : World) (cell : Nat) : World :=
  transition w cell fun s => (reserveBudgetSlot (fun n (_ : Unit) => charge n) s ()).1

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

-- Two live cells coexist across a charged turn. The new entry stream supplies
-- the returned bytes, and the matching finalizer leaves the other cell intact.
example (ω τ : Entropy.Stream) :
    let entry := seed (allocate (allocate (seed root ω))) τ
    let reserved := reserve entry 0
    let start := opened reserved
    let bytes := readBytes start 4096
    let returned := finish (advance start bytes.size) 0 1
    idle () 0 ⟨1,true,0⟩ reserved ∧ source.read () 4096 start bytes (advance start bytes.size) ∧
      (⟨bytes, 0, Nat.zero_le _⟩ : Compact.Cursor).view = Entropy.slice τ 0 4096 ∧
      idle () 0 ⟨1,false,0⟩ returned ∧ idle () 1 initial returned := by
  dsimp only
  refine ⟨?_, ⟨rfl,?_,rfl⟩, Compact.view_cursor _, ?_, ?_⟩
  · exact ⟨by simp only [view_slot]; rfl,rfl⟩
  · rw [show (4096 : USize).toNat = 4096 from Entropy.refillRequest_toNat 4096]
  · exact ⟨by simp only [view_slot]; rfl,rfl⟩
  · exact ⟨by simp only [view_slot]; rfl,rfl⟩
