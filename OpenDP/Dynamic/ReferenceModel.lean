module

public import OpenDP.Dynamic.NativeMutex
public import OpenDP.Samplers.EntropyLaw

@[expose] public section

namespace OpenDP.Dynamic.ReferenceModel

set_option warningAsError true

open MeasureTheory
open scoped ENNReal

/-- One typed heap for all the slots in a session. Source heads and client
    ownership counts live alongside the heap, not in separate experiments.
    The two source banks model the native and external streams. -/
structure World {I : Type} (Slot : I → Type) where
  cells : (i : I) → Array (Slot i)
  locks : Array Bool
  aliases : Nat → Nat
  owner : Nat → Option (I × Nat)
  stream : Bool → Entropy.Stream
  head : Bool → Nat

variable {I : Type} {Slot : I → Type}

abbrev Ref (Slot : I → Type) (S : Type) := {key : I × Nat // S = Slot key.1}

def empty (stream : Bool → Entropy.Stream) : World Slot :=
  ⟨fun _ => #[], #[], fun _ => 0, fun _ => none, stream, fun _ => 0⟩

def heapView : HeapView (World Slot) (Ref Slot) Nat where
  value _ r w := (w.cells r.val.1)[r.val.2]?.map (cast r.property.symm)
  locked l w := w.locks[l]?

variable [DecidableEq I]

def setRef (w : World Slot) (r : Ref Slot S) (s : S) : World Slot :=
  {w with cells := Function.update w.cells r.val.1 ((w.cells r.val.1).setIfInBounds r.val.2 (cast r.property s))}

def allocRef (w : World Slot) (i : I) (s : Slot i) : World Slot :=
  {w with cells := Function.update w.cells i ((w.cells i).push s)}

def setLock (w : World Slot) (l : Nat) (b : Bool) : World Slot :=
  {w with locks := w.locks.setIfInBounds l b}

def allocLock (w : World Slot) : World Slot :=
  {w with locks := w.locks.push false, aliases := Function.update w.aliases w.locks.size 0}

/-- The choice of type tag is made by the typed caller at allocation.
    Different tags can have equal payload types without sharing cells. -/
def heapSteps : HeapSteps (World Slot) (Ref Slot) Nat where
  lock l w u := u = setLock w l true
  unlock l w u := u = setLock w l false
  get r w s u := heapView.value _ r w = some s ∧ u = w
  set r t w u := u = setRef w r t
  mkRef s w r u := r.val.2 = (w.cells r.val.1).size ∧ u = allocRef w r.val.1 (cast r.property s)
  mkLock w l u := l = w.locks.size ∧ u = allocLock w

omit [DecidableEq I] in
private theorem lockFrame (w : World Slot) (l : Nat) (held next : Bool)
    (old : heapView.locked l w = some held) :
    heapView.locked l (setLock w l next) = some next ∧
    (∀ k, k ≠ l → heapView.locked k (setLock w l next) = heapView.locked k w) ∧
    (∀ S (r : Ref Slot S), heapView.value S r (setLock w l next) = heapView.value S r w) := by
  refine ⟨?_, ?_, fun _ _ => rfl⟩
  · exact Array.getElem?_setIfInBounds_self_of_lt (Array.getElem?_eq_some_iff.mp old).choose
  · intro k ne
    exact Array.getElem?_setIfInBounds_ne ne.symm

omit [DecidableEq I] in
/-- Equality of physical typed reference keys is sufficient for equality
    of the packs, even if the caller describes them at different types. -/
private theorem ref_pack_eq {S T : Type} {r : Ref Slot S} {q : Ref Slot T}
    (h : q.val = r.val) : (⟨T,q⟩ : (A : Type) × Ref Slot A) = ⟨S,r⟩ := by
  rcases r with ⟨r,hr⟩
  rcases q with ⟨q,hq⟩
  change q = r at h
  subst q
  subst S
  subst T
  rfl

/-- The single heap supports every allowed allocation and write scope;
    restriction to a measurement's approved transitions is proof-side. -/
theorem heapLaw (scope : NativeHeapScope) :
    HeapStepsWithin (heapSteps (Slot := Slot)) heapView scope where
  lock l w u old step := step.symm ▸ (let h := lockFrame w l false true old; ⟨h.1,h.2.1,fun S _ r => h.2.2 S r⟩)
  unlock l w u old step := step.symm ▸ (let h := lockFrame w l true false old; ⟨h.1,h.2.1,fun S _ r => h.2.2 S r⟩)
  get _ _ _ _ _ _ step := by
    obtain ⟨read,rfl⟩ := step
    exact ⟨fun _ h => Option.some.inj (read.symm.trans h),fun _ _ _ => rfl,fun _ => rfl⟩
  set S _ r s t w u old _ step := by
    change u = setRef w r t at step
    subst u
    obtain ⟨key,hk⟩ := r
    subst S
    have read : (w.cells key.1)[key.2]? = some s := by simpa [heapView] using old
    refine ⟨?_, ?_, fun _ => rfl⟩
    · simpa [heapView,setRef] using
        (Array.getElem?_setIfInBounds_self_of_lt (a := t) (Array.getElem?_eq_some_iff.mp read).choose)
    · intro T _ q apart
      have ne : q.val ≠ key := fun h => apart (ref_pack_eq h)
      by_cases same : q.val.1 = key.1
      · have idx : key.2 ≠ q.val.2 := fun eq => ne (Prod.ext same eq.symm)
        rcases q with ⟨⟨i,n⟩,hi⟩
        change i = key.1 at same
        subst i
        simp [heapView,setRef,Array.getElem?_setIfInBounds_ne idx]
      · simp [heapView,setRef,same]
  mkRef S _ s _ r w u step := by
    obtain ⟨index,after⟩ := step
    obtain ⟨key,hk⟩ := r
    subst S
    change key.2 = (w.cells key.1).size at index
    change u = allocRef w key.1 s at after
    subst u
    refine ⟨by simp [heapView,index],by simp [heapView,allocRef,index],?_,fun _ => rfl⟩
    intro T _ q apart
    have ne : q.val ≠ key := fun h => apart (ref_pack_eq h)
    by_cases same : q.val.1 = key.1
    · have idx : q.val.2 ≠ (w.cells key.1).size := fun eq => ne (Prod.ext same (eq.trans index.symm))
      rcases q with ⟨⟨i,n⟩,hi⟩
      change i = key.1 at same
      subst i
      simp [heapView,allocRef,Array.getElem?_push,idx]
    · simp [heapView,allocRef,same]
  mkLock l w u step := by
    obtain ⟨index,after⟩ := step
    change l = w.locks.size at index
    change u = allocLock w at after
    subst u l
    refine ⟨by simp [heapView],by simp [heapView,allocLock],?_,fun _ _ _ => rfl⟩
    intro k ne
    simp [heapView,allocLock,Array.getElem?_push,ne]

#print axioms lockFrame
#print axioms ref_pack_eq
#print axioms heapLaw

omit [DecidableEq I] in
def atCell (i : I) (c : Nat × Nat) (v : Slot i) (w : World Slot) : Prop :=
  heapView.value _ ⟨(i,c.1),rfl⟩ w = some v ∧ heapView.locked c.2 w = some false ∧
    w.owner c.2 = some (i,c.1)

omit [DecidableEq I] in
def setAliases (w : World Slot) (name count : Nat) : World Slot :=
  {w with aliases := Function.update w.aliases name count}

omit [DecidableEq I] in
/-- Aliases change the count stored under the original lock name. This
    does not reallocate or modify the cell, even on a last release. -/
def references : ReferenceSteps (World Slot) Nat where
  references name count w := w.aliases name = count
  retain name w u := ∃ n, w.aliases name = n+1 ∧ u = setAliases w name (n+2)
  release name w u := ∃ n, w.aliases name = n+1 ∧ u = setAliases w name n
  retained name n w u old call := by
    obtain ⟨k, hk, rfl⟩ := call
    change w.aliases name = n+1 at old
    have eq := Nat.succ.inj (hk.symm.trans old)
    subst k
    simp [setAliases]
  released name n w u old call := by
    obtain ⟨k, hk, rfl⟩ := call
    change w.aliases name = n+1 at old
    have eq := Nat.succ.inj (hk.symm.trans old)
    subst k
    simp [setAliases]

omit [DecidableEq I] in
/-- Neither alias operation affects any heap entry, either source head,
    or another name's count. -/
theorem referenceFrame {name : Nat} {w u : World Slot}
    (step : references.retain name w u ∨ references.release name w u) :
    u.cells = w.cells ∧ u.locks = w.locks ∧ u.owner = w.owner ∧ u.stream = w.stream ∧ u.head = w.head ∧
    ∀ other, other ≠ name → u.aliases other = w.aliases other := by
  have frame (n : Nat) : (setAliases w name n).cells = w.cells ∧
      (setAliases w name n).locks = w.locks ∧ (setAliases w name n).owner = w.owner ∧
      (setAliases w name n).stream = w.stream ∧
      (setAliases w name n).head = w.head ∧
      ∀ other, other ≠ name → (setAliases w name n).aliases other = w.aliases other := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ ne => Function.update_of_ne ne _ _⟩
  rcases step with ⟨n,_,rfl⟩ | ⟨n,_,rfl⟩
  · exact frame (n+2)
  · exact frame n

omit [DecidableEq I] in
def advance (w : World Slot) (bank : Bool) (n : Nat) : World Slot :=
  {w with head := Function.update w.head bank (w.head bank + n)}

omit [DecidableEq I] in
def readBytes (w : World Slot) (bank : Bool) (n : Nat) : ByteArray :=
  (Compact.cursor (Entropy.slice (w.stream bank) (w.head bank) n)).bytes

omit [DecidableEq I] in
/-- Opening names the current position, not a new copy of the stream.
    Several live handles can draw from the same monotonically advancing
    source. The other source bank advances independently. -/
def source (bank : Bool) : Entropy.SourceSteps (World Slot) Nat where
  openSource w h u := h = w.head bank ∧ u = w
  read h req w bytes u := h ≤ w.head bank ∧
    (bytes.size ≤ req.toNat ∧ (⟨bytes,0,Nat.zero_le _⟩ : Compact.Cursor).view =
      Entropy.slice (w.stream bank) (w.head bank) bytes.size) ∧
    u = advance w bank bytes.size

omit [DecidableEq I] in
/-- Simultaneous source and heap interpretation for every typed cell. -/
theorem entropyHeap (bank : Bool) : EntropyHeap (source (Slot := Slot) bank) atCell where
  openMutex _ _ _ _ _ _ call live := call.2.symm ▸ live
  readMutex _ _ _ _ _ _ _ _ call live := call.2.2.symm ▸ live

omit [DecidableEq I] in
private theorem readBytes_size (w : World Slot) (bank : Bool) (n : Nat) : (readBytes w bank n).size = n := by
  simp [readBytes,Compact.cursor,ByteArray.size]

omit [DecidableEq I] in
/-- A source may fill a request or return a short block. The returned
    bytes and consumed physical interval agree in either case. -/
theorem readPrefix (w : World Slot) (bank : Bool) (h : Nat) (live : h ≤ w.head bank)
    (req : USize) (n : Nat) (fits : n ≤ req.toNat) :
    (source bank).read h req w (readBytes w bank n) (advance w bank n) := by
  refine ⟨live,⟨?_,?_⟩,?_⟩
  · rwa [readBytes_size]
  · rw [readBytes_size]
    exact Compact.view_cursor _
  · rw [readBytes_size]

omit [DecidableEq I] in
/-- A full positive read is always available, preserving ownership, both
    streams and the other read head. -/
theorem readBlock (w : World Slot) (bank : Bool) (h : Nat) (live : h ≤ w.head bank) (req : USize)
    (positive : 0 < req.toNat) :
    let bytes := readBytes w bank req.toNat
    let u := advance w bank req.toNat
    (source bank).read h req w bytes u ∧
      0 < bytes.size ∧ bytes.size = req.toNat ∧
      (⟨bytes,0,Nat.zero_le _⟩ : Compact.Cursor).view = Entropy.slice (w.stream bank) (w.head bank) bytes.size ∧
      u.head bank = w.head bank + bytes.size ∧ u.aliases = w.aliases ∧ u.stream = w.stream ∧
      ∀ other, other ≠ bank → u.head other = w.head other := by
  have size := readBytes_size w bank req.toNat
  refine ⟨readPrefix w bank h live req _ le_rfl,size.symm ▸ positive,size,?_,by simp [advance,size],rfl,rfl,?_⟩
  · exact (Compact.view_cursor _).trans (congrArg (Entropy.slice (w.stream bank) (w.head bank)) size.symm)
  · exact fun _ ne => Function.update_of_ne ne _ _

omit [DecidableEq I] in
theorem advance_add (w : World Slot) (bank : Bool) (a b : Nat) :
    advance (advance w bank a) bank b = advance w bank (a+b) := by
  have heads : (advance (advance w bank a) bank b).head = (advance w bank (a+b)).head := by
    funext j
    by_cases eq : j = bank
    · subst j; simp [advance,Nat.add_assoc]
    · simp [advance,eq]
  simp [advance] at heads ⊢
  rw [heads]

omit [DecidableEq I] in
/-- Any refill size is available on the current world. Large refills use
    the same capped primitive requests as `Entropy.RefillPath`. -/
theorem refill (w : World Slot) (bank : Bool) (h n : Nat) (live : h ≤ w.head bank) :
    (source bank).RefillPath h n w (Entropy.slice (w.stream bank) (w.head bank) n)
      (advance w bank n) := by
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      have eq : advance w bank 0 = w := by cases w; simp [advance]
      rw [Entropy.slice_zero,eq]
      exact .done _
    let m := min n 1048576
    let bytes := readBytes w bank m
    let v := advance w bank m
    have hm : 0 < m := Nat.lt_min.mpr ⟨Nat.pos_of_ne_zero hn,by decide⟩
    have sz : bytes.size = m := readBytes_size _ _ _
    have call : (source bank).read h (USize.ofNat (min n 1048576)) w bytes v :=
      readPrefix w bank h live _ m (by rw [Entropy.refillRequest_toNat])
    have head : v.head bank = w.head bank + m := by simp [v,advance]
    have next := ih (n-m) (by omega) v (by rw [head]; omega)
    have consumed : m + (n-m) = n := Nat.add_sub_of_le (min_le_left _ _)
    have rest : (source bank).RefillPath h (n-bytes.size) v
        (Entropy.slice (w.stream bank) (w.head bank+m) (n-m)) (advance w bank n) := by
      rw [sz]
      rw [show advance w bank n = advance v bank (n-m) by exact (congrArg (advance w bank) consumed).symm.trans (advance_add w bank m (n-m)).symm]
      rwa [head] at next
    have content : (⟨bytes,0,Nat.zero_le _⟩ : Compact.Cursor).view = Entropy.slice (w.stream bank) (w.head bank) m :=
      Compact.view_cursor _
    have path := Entropy.SourceSteps.RefillPath.read call (by omega) (by rw [sz]) rest
    rwa [content,Entropy.slice_append,consumed] at path

omit [DecidableEq I] in
/-- Any finite number of successive refills can use the same world and
    handle. The bound is on a single primitive call, not on a release. -/
theorem refillChain (w : World Slot) (bank : Bool) (h n : Nat) (live : h ≤ w.head bank) :
    (source bank).RefillChain4096 h (w.stream bank) n (w.head bank) w := by
  induction n generalizing w with
  | zero => exact .done _ _
  | succ n ih =>
    have head : (advance w bank 4096).head bank = w.head bank + 4096 := by simp [advance]
    have rest := ih (advance w bank 4096) (by rw [head]; omega)
    rw [head] at rest
    exact .next (refill w bank h 4096 live) rest

omit [DecidableEq I] in
/-- Every refill path has exactly its requested aggregate, even when it
    took multiple primitive reads. This also gives uniqueness of the
    physical successor, rather than only uniqueness of the output bytes. -/
theorem refillExact {bank h n} {w u : World Slot} {bytes}
    (path : (source bank).RefillPath h n w bytes u) :
    bytes = Entropy.slice (w.stream bank) (w.head bank) n ∧ u = advance w bank n := by
  induction path with
  | done w =>
    refine ⟨(Entropy.slice_zero ..).symm,?_⟩
    cases w
    simp [advance]
  | @read n w v u more tail call _ fits _ ih =>
    obtain ⟨_,⟨_,data⟩,world⟩ := call
    subst v
    obtain ⟨tailEq,endEq⟩ := ih
    have len : more.size + (n-more.size) = n := Nat.add_sub_of_le (fits.trans (min_le_left _ _))
    have head : (advance w bank more.size).head bank = w.head bank + more.size := by simp [advance]
    refine ⟨?_,?_⟩
    · rw [data,tailEq,head]
      change _ ++ Entropy.slice (w.stream bank) (w.head bank+more.size) (n-more.size) = _
      rw [Entropy.slice_append,len]
    · rw [endEq,advance_add,len]

omit [DecidableEq I] in
/-- Lift the named one-read deployment correspondence through the actual
    native refill path. Short reads need not match the canonical full-read
    schedule in `refill`; they still have the same aggregate and successor. -/
theorem nativeRefill_matches {bank : Bool} {h : Nat} {handle : IO.FS.Handle}
    (related : Void IO.RealWorld → World Slot → Prop)
    (read : ∀ {w u v req bytes}, related w v →
      Entropy.nativeSourceSteps.read handle req w bytes u →
      (source bank).read h req v bytes (advance v bank bytes.size) ∧
      related u (advance v bank bytes.size))
    {n w u bytes} (path : Entropy.RefillPath handle n w bytes u)
    {v : World Slot} (start : related w v) :
    (source bank).RefillPath h n v bytes (advance v bank n) ∧ related u (advance v bank n) := by
  suffices ∃ t, (source bank).RefillPath h n v bytes t ∧ related u t by
    obtain ⟨t,run,last⟩ := this
    rw [← (refillExact run).2]
    exact ⟨run,last⟩
  induction path generalizing v with
  | done => exact ⟨v,.done _,start⟩
  | read call positive fits _ ih =>
    obtain ⟨step,next⟩ := read start call
    obtain ⟨t,rest,last⟩ := ih next
    exact ⟨t,.read step positive fits rest,last⟩

#print axioms nativeRefill_matches
#print axioms refillExact

omit [DecidableEq I] in
/-- Interpret the existing `Compact.BufferedRun` transitions in this
    world. A suspension has exactly the refill size of the native loop;
    the only extra state is the exact world before and after each refill. -/
inductive SamplerPath (p : Compact.Sampler A) (bank : Bool) (h : Nat) :
    p.State → Compact.Cursor → World Slot → List ByteArray → A → Compact.Cursor → World Slot → Prop where
  | done {s c w a d} (step : p.step s c = .inl (a,d)) : SamplerPath p bank h s c w [] a d w
  | resume {s c w t d v more chunks a e u} (step : p.step s c = .inr (t,d))
      (read : (source bank).RefillPath h (max 4096 (d.bytes.extract d.pos d.bytes.size).size) w
        (⟨more,0,Nat.zero_le _⟩ : Compact.Cursor).view v)
      (next : SamplerPath p bank h t ⟨d.bytes.extract d.pos d.bytes.size ++ more,0,Nat.zero_le _⟩ v chunks a e u) :
      SamplerPath p bank h s c w (more::chunks) a e u

omit [DecidableEq I] in
theorem SamplerPath.buffered {p : Compact.Sampler A} {bank h s c w chunks a d u}
    (path : SamplerPath (Slot := Slot) p bank h s c w chunks a d u) :
    Compact.Sampler.BufferedRun p s c chunks a d := by
  induction path with
  | done step => exact .done step
  | resume step _ _ ih => exact .resume step ih

omit [DecidableEq I] in
/-- A physical sampler invocation is deterministic, including its ending
    heap and both read heads. Native correspondence is not asserted here. -/
theorem SamplerPath.unique {p : Compact.Sampler A} {bank h s c w chunks a d u}
    (path : SamplerPath (Slot := Slot) p bank h s c w chunks a d u)
    {chunks' b e v} (other : SamplerPath p bank h s c w chunks' b e v) :
    chunks = chunks' ∧ a = b ∧ d = e ∧ u = v := by
  induction path generalizing chunks' b e v with
  | done step =>
    cases other with
    | done other => cases step.symm.trans other; exact ⟨rfl,rfl,rfl,rfl⟩
    | resume other _ _ => rw [step] at other; contradiction
  | @resume s c w t d v₁ more chunks a d₁ u step read next ih =>
    cases other with
    | done other => rw [step] at other; contradiction
    | resume other read' next' =>
      have eq := step.symm.trans other
      cases eq
      obtain ⟨bytes₁,world₁⟩ := refillExact read
      obtain ⟨bytes₂,world₂⟩ := refillExact read'
      rename_i more₂ chunks₂
      have mv : more = more₂ := by
        apply ByteArray.ext
        have views := bytes₁.trans bytes₂.symm
        have map := congrArg (List.map fun b : Sampling.Byte => UInt8.ofNat b.val) views
        apply Array.toList_inj.mp
        have round : ((fun b : Fin 256 => UInt8.ofFin b) ∘ fun b : UInt8 => b.toFin) = id := by
          funext b
          apply UInt8.toNat_inj.mp
          rfl
        simpa [Compact.Cursor.view,round] using map
      cases mv
      cases world₂.trans world₁.symm
      obtain ⟨cs,ab,de,vu⟩ := ih next'
      exact ⟨congrArg (more :: ·) cs,ab,de,vu⟩

omit [DecidableEq I] in
/-- Replacing the stream beyond the physical bytes fetched cannot affect
    a buffered invocation. It is enough that the new world agrees on the
    fetched interval; unread bytes already in the cursor are unchanged. -/
theorem SamplerPath.replay {p : Compact.Sampler A} {bank h s c w chunks a d u}
    (path : SamplerPath (Slot := Slot) p bank h s c w chunks a d u)
    {J : Type} {Other : J → Type} :
    w.head bank ≤ u.head bank ∧
    ∀ (w' : World Other), h ≤ w'.head bank →
      let n := u.head bank - w.head bank
      Entropy.slice (w'.stream bank) (w'.head bank) n = Entropy.slice (w.stream bank) (w.head bank) n →
      SamplerPath p bank h s c w' chunks a d (advance w' bank n) := by
  induction path with
  | done step =>
    refine ⟨le_rfl,?_⟩
    intro w' _ n _
    dsimp only [n]
    rw [Nat.sub_self,show advance w' bank 0 = w' by cases w'; simp [advance]]
    exact .done step
  | @resume s c w t k v more chunks a d u step read next ih =>
    let m := max 4096 (k.bytes.extract k.pos k.bytes.size).size
    obtain ⟨data,world⟩ := refillExact read
    have head : v.head bank = w.head bank + m := by rw [world]; simp [advance,m]
    have le := ih.1
    have sum : m + (u.head bank-v.head bank) = u.head bank-w.head bank := by omega
    refine ⟨by omega,?_⟩
    intro w' live n eq
    let v' := advance w' bank m
    have head' : v'.head bank = w'.head bank + m := by simp [v',advance]
    change Entropy.slice (w'.stream bank) (w'.head bank) (u.head bank-w.head bank) =
      Entropy.slice (w.stream bank) (w.head bank) (u.head bank-w.head bank) at eq
    rw [← sum,← Entropy.slice_append,← Entropy.slice_append] at eq
    obtain ⟨first,rest⟩ := List.append_inj eq (by simp only [Entropy.slice_length])
    have read' := refill w' bank h m live
    rw [first,← data] at read'
    have stream : v.stream = w.stream := by rw [world]; rfl
    have tail := ih.2 v' (by rw [head']; omega) (by rw [head',stream]; rw [← head] at rest; exact rest)
    change SamplerPath p bank h s c w' (more :: chunks) a d (advance w' bank (u.head bank-w.head bank))
    rw [← sum,← advance_add]
    exact .resume step read' tail

#print axioms SamplerPath.replay
#print axioms SamplerPath.unique

omit [DecidableEq I] in
private theorem view_refilled (c : Compact.Cursor) (more : ByteArray) :
    (⟨c.bytes.extract c.pos c.bytes.size ++ more,0,Nat.zero_le _⟩ : Compact.Cursor).view =
      c.view ++ (⟨more,0,Nat.zero_le _⟩ : Compact.Cursor).view := by
  simp [Compact.Cursor.view]

omit [DecidableEq I] in
/-- Every finite successful tape computation is realized by the exact
    buffered transitions without a bound on total bytes. The induction is
    on bytes still needed, so a waiting sampler must make progress. -/
private theorem samplerPath_of_fit (p : Compact.Sampler A) (bank : Bool) (h : Nat)
    (n : Nat) (w : World Slot) (live : h ≤ w.head bank) (s : p.State) (c : Compact.Cursor)
    (a : A) (rest : List Sampling.Byte)
    (fit : (p.spec s).logical (c.view ++ Entropy.slice (w.stream bank) (w.head bank) n) = some (a,rest)) :
    ∃ chunks d k, SamplerPath p bank h s c w chunks a d (advance w bank k) ∧
      (p.spec s).logical (c.view ++ Entropy.slice (w.stream bank) (w.head bank) k) = some (a,d.view) := by
  induction n using Nat.strong_induction_on generalizing w s c rest with
  | ind n ih =>
    have step := p.correct s c (Entropy.slice (w.stream bank) (w.head bank) n)
    rw [fit] at step
    cases act : p.step s c with
    | inl result =>
      obtain ⟨b,d⟩ := result
      rw [act] at step
      have eq : a = b := congrArg Prod.fst (Option.some.inj step)
      subst b
      have zero : advance w bank 0 = w := by cases w; simp [advance]
      refine ⟨[],d,0,zero.symm ▸ SamplerPath.done act,?_⟩
      simpa only [Entropy.slice_zero,List.append_nil,act] using p.correct s c []
    | inr waiting =>
      obtain ⟨t,d⟩ := waiting
      rw [act] at step
      change some (a,rest) = (p.spec t).logical (d.view ++ Entropy.slice (w.stream bank) (w.head bank) n) at step
      have pos : 0 < n := by
        by_contra! zero
        rw [Nat.eq_zero_of_le_zero zero,Entropy.slice_zero,List.append_nil,p.waiting _ _ _ _ act] at step
        contradiction
      let len := max 4096 (d.bytes.extract d.pos d.bytes.size).size
      let more := readBytes w bank len
      let v := advance w bank len
      let next : Compact.Cursor := ⟨d.bytes.extract d.pos d.bytes.size ++ more,0,Nat.zero_le _⟩
      have content : (⟨more,0,Nat.zero_le _⟩ : Compact.Cursor).view = Entropy.slice (w.stream bank) (w.head bank) len :=
        Compact.view_cursor _
      have path : (source bank).RefillPath h len w (⟨more,0,Nat.zero_le _⟩ : Compact.Cursor).view v := by
        rw [content]; exact refill w bank h len live
      have start : v.head bank = w.head bank + len := by simp [v,advance]
      have hv : h ≤ v.head bank := by rw [start]; omega
      have tail (m : Nat) : next.view ++ Entropy.slice (v.stream bank) (v.head bank) m =
          d.view ++ Entropy.slice (w.stream bank) (w.head bank) (len+m) := by
        change (⟨d.bytes.extract d.pos d.bytes.size ++ more,0,Nat.zero_le _⟩ : Compact.Cursor).view ++ _ = _
        rw [view_refilled,content,List.append_assoc,start]
        exact congrArg (d.view ++ ·) (Entropy.slice_append _ _ _ _)
      have fitNext : (p.spec t).logical (next.view ++ Entropy.slice (v.stream bank) (v.head bank) (n-len)) =
          some (a,rest ++ Entropy.slice (w.stream bank) (w.head bank+n) (len-n)) := by
        rw [tail,show len+(n-len) = n+(len-n) by omega,← Entropy.slice_append,← List.append_assoc]
        exact (p.spec t).extend step.symm _
      have lenpos : 0 < len := lt_of_lt_of_le (by decide) (le_max_left 4096 _)
      obtain ⟨chunks,e,k,run,eq⟩ := ih (n-len) (by omega) v hv t next _ fitNext
      refine ⟨more::chunks,e,len+k,?_ ,?_⟩
      · rw [← advance_add]
        exact .resume act path run
      · rw [p.correct,act]
        change (p.spec t).logical (d.view ++ Entropy.slice (w.stream bank) (w.head bank) (len+k)) = _
        rwa [← tail]

omit [DecidableEq I] in
/-- On a successful trace, the reference execution returns its exact
    logical outcome and a cursor for the unread interval of the same
    stream. The resulting world can immediately serve another sampler. -/
theorem samplerPath_of_trace (p : Compact.Sampler A) (bank : Bool) (h : Nat)
    (w : World Slot) (live : h ≤ w.head bank) (i : Nat) (c : Compact.Cursor)
    (ready : Entropy.CursorAt (w.stream bank) i (w.head bank) c)
    (a : A) (trace : Sampling.Trace p.logical a)
    (observe : Entropy.slice (w.stream bank) i trace.val.length = trace.val) :
    ∃ chunks d k, SamplerPath p bank h p.initial c w chunks a d (advance w bank k) ∧
      Entropy.CursorAt (w.stream bank) (i+trace.val.length) ((advance w bank k).head bank) d := by
  obtain ⟨le,atCursor⟩ := ready
  let j := w.head bank
  let ω := w.stream bank
  let m := j-i
  have mid : i+m = j := Nat.add_sub_of_le le
  have join (n : Nat) : c.view ++ Entropy.slice ω j n = Entropy.slice ω i (m+n) := by
    simpa only [atCursor,mid] using Entropy.slice_append ω i m n
  have fit : (p.spec p.initial).logical (c.view ++ Entropy.slice ω j (trace.val.length-m)) =
      some (a,Entropy.slice ω (i+trace.val.length) (m-trace.val.length)) := by
    rw [join,show m+(trace.val.length-m) = trace.val.length+(m-trace.val.length) by omega,
      ← Entropy.slice_append,observe]
    exact Sampling.trace_extend p.logical_causal trace _
  obtain ⟨chunks,d,k,path,result⟩ := samplerPath_of_fit p bank h _ w live _ c _ _ fit
  change p.logical (c.view ++ Entropy.slice ω j k) = _ at result
  rw [join] at result
  have consumed : trace.val.length ≤ m+k := by
    by_contra! short
    have split : Entropy.slice ω i (m+k) ++ Entropy.slice ω (i+(m+k)) (trace.val.length-(m+k)) = trace.val := by
      rw [Entropy.slice_append,Nat.add_sub_of_le (Nat.le_of_lt short),observe]
    have ex := p.extend result (Entropy.slice ω (i+(m+k)) (trace.val.length-(m+k)))
    rw [split,trace.property] at ex
    have len := congrArg List.length (congrArg Prod.snd (Option.some.inj ex))
    simp only [List.length_nil,List.length_append,Entropy.slice_length] at len
    omega
  have splitTrace : trace.val ++ Entropy.slice ω (i+trace.val.length) (m+k-trace.val.length) = Entropy.slice ω i (m+k) := by
    have joined := Entropy.slice_append ω i trace.val.length (m+k-trace.val.length)
    rw [Nat.add_sub_of_le consumed] at joined
    exact (congrArg (fun xs => xs ++ Entropy.slice ω (i+trace.val.length) (m+k-trace.val.length)) observe).symm.trans joined
  have residual := Sampling.trace_extend p.logical_causal trace (Entropy.slice ω (i+trace.val.length) (m+k-trace.val.length))
  rw [splitTrace,result] at residual
  refine ⟨chunks,d,k,path,?_⟩
  have head : (advance w bank k).head bank = j+k := by simp [advance,j]
  rw [head]
  refine ⟨by omega,?_⟩
  have sub : j+k-(i+trace.val.length) = m+k-trace.val.length := by omega
  rw [sub]
  exact congrArg Prod.snd (Option.some.inj residual)

#print axioms samplerPath_of_trace
#print axioms SamplerPath.buffered
#print axioms view_refilled
#print axioms samplerPath_of_fit

/-- Allocate a typed cell, then its lock, then publish its first token.
    Lock names are globally fresh across all of the type banks. -/
def newCell (w : World Slot) (i : I) (s : Slot i) : (Nat × Nat) × World Slot :=
  let name := w.locks.size
  let key := (i,(w.cells i).size)
  let u := setAliases (allocLock (allocRef w i s)) name 1
  ((key.2,name), {u with owner := Function.update w.owner name (some key)})

/-- Publication uses the actual allocated lock name and leaves all earlier
    cells, their alias counts, and both entropy sources in place. -/
theorem newCellLaw (w : World Slot) (i : I) (s : Slot i) :
    let (c,u) := newCell w i s
    atCell i c s u ∧ references.references c.2 1 u ∧ u.stream = w.stream ∧ u.head = w.head ∧
      ∀ j d t, atCell j d t w → d.2 ≠ c.2 ∧ atCell j d t u ∧ u.aliases d.2 = w.aliases d.2 := by
  let scope : NativeHeapScope := ⟨fun _ => True,fun _ => True,fun _ _ => True⟩
  let r : Ref Slot (Slot i) := ⟨(i,(w.cells i).size),rfl⟩
  have ref := (heapLaw (Slot := Slot) scope).mkRef _ trivial s trivial r w _ ⟨rfl,rfl⟩
  have lock := (heapLaw (Slot := Slot) scope).mkLock w.locks.size (allocRef w i s) _ ⟨rfl,rfl⟩
  refine ⟨⟨(lock.2.2.2 _ trivial r).trans ref.2.1,lock.2.1,by simp⟩,?_,rfl,rfl,?_⟩
  · change (setAliases (allocLock (allocRef w i s)) w.locks.size 1).aliases w.locks.size = 1
    simp [setAliases]
  · intro j d t old
    let q : Ref Slot (Slot j) := ⟨(j,d.1),rfl⟩
    have apart : (⟨Slot j,q⟩ : (A : Type) × Ref Slot A) ≠ ⟨Slot i,r⟩ := by
      intro eq
      have hit := congrArg (fun p : (A : Type) × Ref Slot A => (heapView.value p.1 p.2 w).isSome) eq
      change (heapView.value _ q w).isSome = (heapView.value _ r w).isSome at hit
      rw [show heapView.value _ q w = some t from old.1,ref.1] at hit
      cases hit
    have notLock : d.2 ≠ w.locks.size := by
      intro eq
      have h := old.2.1
      rw [eq] at h
      have fresh := lock.1
      change heapView.locked w.locks.size w = none at fresh
      rw [fresh] at h
      cases h
    refine ⟨notLock,⟨(lock.2.2.2 _ trivial q).trans ((ref.2.2.1 _ trivial q apart).trans old.1),
      (lock.2.2.1 _ notLock).trans old.2.1,?_⟩,?_⟩
    · simpa [newCell,notLock] using old.2.2
    · simp [setAliases,allocLock,allocRef,notLock]

/-- The atomic transition is built from the same four primitive heap
    operations whose disjoint frame rules `heapLaw` verifies. -/
theorem transitionPath (w : World Slot) (i : I) (c : Nat × Nat) (s t : Slot i)
    (live : atCell i c s w) (disjoint : ∀ j d value, d.2 ≠ c.2 → atCell j d value w → (j,d.1) ≠ (i,c.1)) :
    let r : Ref Slot (Slot i) := ⟨(i,c.1),rfl⟩
    let v := setLock w c.2 true
    let x := setRef v r t
    let u := setLock x c.2 false
    heapSteps.lock c.2 w v ∧ heapSteps.get r v s v ∧ heapSteps.set r t v x ∧ heapSteps.unlock c.2 x u ∧
      atCell i c t u ∧ u.aliases = w.aliases ∧ u.stream = w.stream ∧ u.head = w.head ∧
      ∀ j d value, d.2 ≠ c.2 → atCell j d value w → atCell j d value u := by
  let scope : NativeHeapScope := ⟨fun _ => True,fun _ => True,fun _ _ => True⟩
  let r : Ref Slot (Slot i) := ⟨(i,c.1),rfl⟩
  let v := setLock w c.2 true
  let x := setRef v r t
  let u := setLock x c.2 false
  have hold := (heapLaw (Slot := Slot) scope).lock c.2 w v live.2.1 rfl
  have write := (heapLaw (Slot := Slot) scope).set _ trivial r s t v x live.1 trivial rfl
  have idle := (heapLaw (Slot := Slot) scope).unlock c.2 x u ((write.2.2 c.2).trans hold.1) rfl
  refine ⟨rfl,⟨live.1,rfl⟩,rfl,rfl,⟨(idle.2.2 _ trivial r).trans write.1,idle.1,live.2.2⟩,rfl,rfl,rfl,?_⟩
  intro j d value different other
  let q : Ref Slot (Slot j) := ⟨(j,d.1),rfl⟩
  have separate : (⟨Slot j,q⟩ : (A : Type) × Ref Slot A) ≠ ⟨Slot i,r⟩ := by
    intro eq
    exact disjoint j d value different other (congrArg (fun p : (A : Type) × Ref Slot A => p.2.val) eq)
  exact ⟨(idle.2.2 _ trivial q).trans ((write.2.1 _ trivial q separate).trans
    ((hold.2.2 _ trivial q).trans other.1)),
    (idle.2.1 _ different).trans ((write.2.2 _).trans ((hold.2.1 _ different).trans other.2.1)),other.2.2⟩

omit [DecidableEq I] in
/-- A name with no client tokens is unavailable, even if the immutable
    allocation identity remains as a tombstone. -/
def route (w : World Slot) (name : Nat) : Option (I × Nat) :=
  if w.aliases name = 0 then none else w.owner name

omit [DecidableEq I] in
theorem retainRoute {w u : World Slot} {name : Nat} (call : references.retain name w u) :
    route u name = route w name := by
  obtain ⟨n,h,rfl⟩ := call
  simp [route,setAliases,h]

omit [DecidableEq I] in
theorem releaseRoute {w u : World Slot} {name n : Nat}
    (owned : references.references name (n+1) w) (call : references.release name w u) :
    route u name = if n = 0 then none else route w name := by
  have count := references.released name n w u owned call
  have keeps := referenceFrame (Or.inr call)
  change w.aliases name = n+1 at owned
  change u.aliases name = n at count
  by_cases hn : n = 0 <;> simp [route,count,owned,keeps.2.2.1,hn]

omit [DecidableEq I] in
/-- Named bindings are allocated and injective, and ownership cannot
    refer to a missing name. Unpublished cells and tombstones are legal. -/
def WellNamed (w : World Slot) : Prop :=
  (∀ l, 0 < w.aliases l → ∃ k, w.owner l = some k) ∧
  (∀ l k, w.owner l = some k → l < w.locks.size ∧ k.2 < (w.cells k.1).size) ∧
  ∀ l m k, w.owner l = some k → w.owner m = some k → l = m

omit [DecidableEq I] in
theorem WellNamed.disjoint {w : World Slot} (good : WellNamed w) {i : I} {c s} (live : atCell i c s w)
    (j : I) (d : Nat × Nat) (value : Slot j) (apart : d.2 ≠ c.2) (other : atCell j d value w) :
    (j,d.1) ≠ (i,c.1) := by
  intro same
  exact apart (good.2.2 _ _ _ other.2.2 (same.symm ▸ live.2.2))

#print axioms WellNamed.disjoint

omit [DecidableEq I] in
theorem emptyWellNamed (ω : Bool → Entropy.Stream) : WellNamed (empty (Slot := Slot) ω) := by
  simp [WellNamed,empty]

/-- Fresh allocations and publication preserve the single ownership
    invariant for all prior bindings, including released names. -/
theorem newCellWellNamed (w : World Slot) (good : WellNamed w) (i : I) (s : Slot i) :
    WellNamed (newCell w i s).2 := by
  let fresh := w.locks.size
  let key := (i,(w.cells i).size)
  let u := (newCell w i s).2
  have own : u.owner = Function.update w.owner fresh (some key) := rfl
  have apart (l : Nat) (k : I × Nat) (hl : l ≠ fresh) (hit : u.owner l = some k) : w.owner l = some k := by
    simpa [own,hl] using hit
  have here (k : I × Nat) (hit : u.owner fresh = some k) : key = k := by
    simpa [own] using hit
  have notOld (l : Nat) (hit : w.owner l = some key) : False := (Nat.lt_irrefl _) (good.2.1 l key hit).2
  change WellNamed u
  refine ⟨?_,?_,?_⟩
  · intro l positive
    by_cases same : l = fresh
    · exact ⟨key,by rw [own,same,Function.update_self]⟩
    · have changed : u.aliases l = w.aliases l := by
        change Function.update (Function.update w.aliases fresh 0) fresh 1 l = w.aliases l
        rw [Function.update_of_ne same,Function.update_of_ne same]
      obtain ⟨k,hk⟩ := good.1 l (changed ▸ positive)
      exact ⟨k,by rw [own,Function.update_of_ne same,hk]⟩
  · intro l k hit
    by_cases same : l = fresh
    · subst l
      obtain rfl := here k hit
      simp [u,newCell,allocLock,allocRef,setAliases,fresh,key]
    · obtain ⟨hl,hk⟩ := good.2.1 l k (apart l k same hit)
      constructor
      · simpa [u,newCell,allocLock,setAliases,allocRef] using Nat.lt_succ_of_lt hl
      · by_cases tag : k.1 = i
        · rcases k with ⟨j,n⟩
          change j = i at tag
          subst j
          simpa [u,newCell,allocRef,allocLock,setAliases] using Nat.lt_succ_of_lt hk
        · simpa [u,newCell,allocRef,allocLock,setAliases,tag] using hk
  · intro l m k left right
    by_cases hl : l = fresh <;> by_cases hm : m = fresh
    · exact hl.trans hm.symm
    · exact (notOld m ((here k (hl ▸ left)).symm ▸ apart m k hm right)).elim
    · exact (notOld l ((here k (hm ▸ right)).symm ▸ apart l k hl left)).elim
    · exact good.2.2 l m k (apart l k hl left) (apart m k hm right)

omit [DecidableEq I] in
theorem refWellNamed {w u : World Slot} (good : WellNamed w) {name}
    (step : references.retain name w u ∨ references.release name w u) : WellNamed u := by
  obtain ⟨cells,locks,owner,_,_,other⟩ := referenceFrame step
  refine ⟨?_,by rw [owner,locks,cells]; exact good.2.1,by rw [owner]; exact good.2.2⟩
  intro l pos
  rw [owner]
  by_cases same : l = name
  · subst l
    obtain ⟨n,hn,_⟩ | ⟨n,hn,_⟩ := step <;> exact good.1 _ (by rw [hn]; omega)
  · exact good.1 l ((other l same) ▸ pos)

omit [DecidableEq I] in
theorem sourceWellNamed {w u : World Slot} (good : WellNamed w) {bank h req bytes}
    (step : (source bank).read h req w bytes u) : WellNamed u := by
  rw [step.2.2]
  exact good

/-- A checked read-only snapshot executes lock, read and unlock in order
    and observes the same typed value at the return boundary. -/
theorem snapshotPath (w : World Slot) (i : I) (c : Nat × Nat) (s : Slot i) (live : atCell i c s w) :
    let v := setLock w c.2 true
    let u := setLock v c.2 false
    heapSteps.lock c.2 w v ∧ heapSteps.get (⟨(i,c.1),rfl⟩ : Ref Slot (Slot i)) v s v ∧
      heapSteps.unlock c.2 v u ∧ atCell i c s u ∧ u.cells = w.cells ∧ u.aliases = w.aliases ∧
      u.stream = w.stream ∧ u.head = w.head := by
  have held := lockFrame w c.2 false true live.2.1
  have idle := lockFrame (setLock w c.2 true) c.2 true false held.1
  exact ⟨rfl,⟨live.1,rfl⟩,rfl,⟨live.1,idle.1,live.2.2⟩,rfl,rfl,rfl,rfl⟩

/-- Atomic typed writes do not change any allocation's shape or identity. -/
theorem transitionWellNamed (w : World Slot) (good : WellNamed w) (i : I) (c : Nat × Nat) (s : Slot i) :
    WellNamed (setLock (setRef (setLock w c.2 true) (⟨(i,c.1),rfl⟩ : Ref Slot (Slot i)) s) c.2 false) := by
  refine ⟨good.1,?_,good.2.2⟩
  intro l k hit
  obtain ⟨hl,hk⟩ := good.2.1 l k hit
  refine ⟨by simpa [setLock,setRef] using hl,?_⟩
  by_cases tag : k.1 = i
  · rcases k with ⟨j,m⟩
    change j = i at tag
    subst j
    simpa [setLock,setRef] using hk
  · simpa [setLock,setRef,tag] using hk

/-- The operation boundary, not a second query evaluator. A script or
    adaptive analyst can select any next operation from the same world;
    read and write paths above identify its underlying primitive steps. -/
inductive Boundary : World Slot → World Slot → Prop where
  | allocate (w : World Slot) (i : I) (s : Slot i) : Boundary w (newCell w i s).2
  | snapshot {w : World Slot} {i : I} {c s} (live : atCell i c s w) :
      Boundary w (setLock (setLock w c.2 true) c.2 false)
  | write {w : World Slot} {i : I} {c s} (live : atCell i c s w) (t : Slot i) :
      Boundary w (setLock (setRef (setLock w c.2 true) (⟨(i,c.1),rfl⟩ : Ref Slot (Slot i)) t) c.2 false)
  | retain {w u} {name} (step : references.retain name w u) : Boundary w u
  | release {w u} {name} (step : references.release name w u) : Boundary w u
  | openSource {w u} {bank h} (step : (source bank).openSource w h u) : Boundary w u
  | read {w u} {bank h req bytes} (step : (source bank).read h req w bytes u) : Boundary w u

theorem Boundary.preserves {w u : World Slot} (step : Boundary w u) (good : WellNamed w) : WellNamed u := by
  cases step with
  | allocate i s => exact newCellWellNamed _ good i s
  | snapshot _ =>
    refine ⟨good.1,fun l k hk => ?_,good.2.2⟩
    simpa [setLock] using good.2.1 l k hk
  | write _ t => exact transitionWellNamed _ good _ _ t
  | retain step => exact refWellNamed good (Or.inl step)
  | release step => exact refWellNamed good (Or.inr step)
  | openSource step => exact step.2.symm ▸ good
  | read step => exact sourceWellNamed good step

/-- The owner key never changes once published, even when its last alias
    is dropped. A new allocation cannot claim an already named lock. -/
theorem Boundary.preservesOwner {w u : World Slot} (step : Boundary w u) (good : WellNamed w)
    {l key} (owner : w.owner l = some key) : u.owner l = some key := by
  cases step with
  | allocate i s =>
    have fresh : l ≠ w.locks.size := Nat.ne_of_lt (good.2.1 l key owner).1
    simpa [newCell,allocLock,setAliases,fresh] using owner
  | snapshot _ | write _ _ => exact owner
  | retain step => rw [(referenceFrame (Or.inl step)).2.2.1]; exact owner
  | release step => rw [(referenceFrame (Or.inr step)).2.2.1]; exact owner
  | openSource step => exact step.2.symm ▸ owner
  | read step => exact step.2.2.symm ▸ owner

theorem reachableOwner {w u : World Slot} (run : Relation.ReflTransGen Boundary w u)
    (good : WellNamed w) {l key} (owner : w.owner l = some key) : WellNamed u ∧ u.owner l = some key := by
  induction run with
  | refl => exact ⟨good,owner⟩
  | tail _ step ih => exact ⟨step.preserves ih.1,step.preservesOwner ih.1 ih.2⟩

omit [DecidableEq I] in
/-- A live route at a serialized idle boundary selects the current typed
    contents, not the contents stored when the handle was first published. -/
theorem WellNamed.resolve_idle {w : World Slot} (good : WellNamed w) {i c}
    (routed : route w c.2 = some (i,c.1)) (idle : heapView.locked c.2 w = some false) :
    ∃ s : Slot i, atCell i c s w := by
  by_cases dead : w.aliases c.2 = 0
  · simp [route,dead] at routed
  · have owner : w.owner c.2 = some (i,c.1) := by simpa [route,dead] using routed
    have bound := (good.2.1 c.2 (i,c.1) owner).2
    refine ⟨(w.cells i)[c.1]'bound,?_,idle,owner⟩
    change (w.cells i)[c.1]?.map (cast (rfl : Slot i = Slot i)) = _
    rw [Array.getElem?_eq_getElem bound]; rfl

/-- The invariant is closed through any finite interleaving selected by
    an analyst, not just one predetermined order or number of calls. -/
theorem reachableWellNamed {w : World Slot} {ω : Bool → Entropy.Stream}
    (run : Relation.ReflTransGen Boundary (empty ω) w) : WellNamed w := by
  induction run with
  | refl => exact emptyWellNamed ω
  | tail _ step ih => exact step.preserves ih

omit [DecidableEq I] in
/-- The sampler's concrete return preserves every heap entry and all
    ownership and source identities. Only the selected bank's head moves. -/
theorem SamplerPath.frame {p : Compact.Sampler A} {bank h s c w chunks a d u}
    (path : SamplerPath (Slot := Slot) p bank h s c w chunks a d u) :
    ∃ n, u = advance w bank n := by
  induction path with
  | done _ =>
    refine ⟨0,?_⟩
    cases w
    simp [advance]
  | resume _ read _ ih =>
    obtain ⟨_,eq⟩ := refillExact read
    obtain ⟨n,last⟩ := ih
    rw [eq,advance_add] at last
    exact ⟨_,last⟩

private theorem refillBoundaries {bank h n} {w u : World Slot} {bytes}
    (path : (source bank).RefillPath h n w bytes u) : Relation.ReflTransGen Boundary w u := by
  induction path with
  | done => exact .refl
  | read call _ _ _ ih => exact (Relation.ReflTransGen.single (.read call)).trans ih

/-- Reference sampling participates in the same reachable-session invariant
    as allocation, alias operations and accounting writes. -/
theorem SamplerPath.boundaries {p : Compact.Sampler A} {bank h s c w chunks a d u}
    (path : SamplerPath (Slot := Slot) p bank h s c w chunks a d u) : Relation.ReflTransGen Boundary w u := by
  induction path with
  | done => exact .refl
  | resume _ read _ ih => exact (refillBoundaries read).trans ih

#print axioms SamplerPath.frame
#print axioms refillBoundaries
#print axioms SamplerPath.boundaries
#print axioms snapshotPath
#print axioms transitionWellNamed
#print axioms Boundary.preserves
#print axioms reachableWellNamed
#print axioms retainRoute
#print axioms releaseRoute
#print axioms emptyWellNamed
#print axioms newCellWellNamed
#print axioms refWellNamed
#print axioms sourceWellNamed
#print axioms newCellLaw
#print axioms transitionPath
#print axioms references
#print axioms referenceFrame
#print axioms entropyHeap
#print axioms readBytes_size
#print axioms readPrefix
#print axioms readBlock
#print axioms advance_add
#print axioms refill
#print axioms refillChain

/-- The law of the model's two initial streams. Use the same draw for the
    entire run; opening a source does not replace either stream. -/
noncomputable def coins : Measure (Entropy.Stream × Entropy.Stream) := Entropy.iid.prod Entropy.iid

omit [DecidableEq I] in
def seed (z : Entropy.Stream × Entropy.Stream) : World Slot :=
  empty (fun bank => if bank then z.2 else z.1)

/-- A concrete trace history records logically consumed prefixes, not
    physical read-ahead. Read-ahead may be larger than either prefix. -/
def history (xs ys : List Sampling.Byte) : Set (Entropy.Stream × Entropy.Stream) :=
  Entropy.cylinder xs ×ˢ Entropy.cylinder ys

theorem cylinder_extend (xs tail : List Sampling.Byte) :
    Entropy.cylinder (xs ++ tail) = {ω | ω ∈ Entropy.cylinder xs ∧ Entropy.slice ω xs.length tail.length = tail} := by
  ext ω
  change Entropy.slice ω 0 (xs ++ tail).length = xs ++ tail ↔
    Entropy.slice ω 0 xs.length = xs ∧ Entropy.slice ω xs.length tail.length = tail
  rw [List.length_append,← Entropy.slice_append,Nat.zero_add]
  exact ⟨fun h => List.append_inj h (Entropy.slice_length _ _ _),fun ⟨h₁,h₂⟩ => by rw [h₁,h₂]⟩

/-- Every concrete pair of logically consumed traces carries the product
    residual-source law. Refining a history by another pair of prefixes
    reuses the original two streams, with the consumed offsets advanced. -/
theorem historyResidual (xs ys tail ext : List Sampling.Byte) :
    let next := history xs ys ∩ {z | Entropy.slice z.1 xs.length tail.length = tail ∧
      Entropy.slice z.2 ys.length ext.length = ext}
    next = history (xs ++ tail) (ys ++ ext) ∧ MeasurableSet next ∧
      coins next = coins (history xs ys) * Sampling.weight tail * Sampling.weight ext := by
  dsimp only
  have eq : history xs ys ∩ {z | Entropy.slice z.1 xs.length tail.length = tail ∧
      Entropy.slice z.2 ys.length ext.length = ext} = history (xs ++ tail) (ys ++ ext) := by
    ext z
    simp only [history,cylinder_extend,Set.mem_inter_iff,Set.mem_prod,Set.mem_ofPred_eq]
    tauto
  refine ⟨eq,eq.symm ▸ (Entropy.measurableSet_prefix _).prod (Entropy.measurableSet_prefix _),?_⟩
  rw [eq]
  simp only [coins,history,Measure.prod_prod,Entropy.iid_prefix,Sampling.weight_append]
  ac_rfl

#print axioms cylinder_extend
#print axioms historyResidual

omit [DecidableEq I] in
/-- A native-bank observation has the sampler's law on an existing history
    if each matching trace executes and observations are single-valued. -/
theorem history_of_traces (p : Compact.Sampler A) (normal : p.Normalized)
    (xs ys : List Sampling.Byte) (returns : Entropy.Stream × Entropy.Stream → A → Prop)
    (executes : ∀ᵐ z ∂coins, z ∈ history xs ys → ∀ b (tr : Sampling.Trace p.logical b),
      Entropy.slice z.1 xs.length tr.val.length = tr.val → returns z b)
    (unique : ∀ z b b', returns z b → returns z b' → b = b') (a : A) :
    coins (history xs ys ∩ {z | returns z a}) =
      coins (history xs ys) * p.law a := by
  let I := Σ b, Sampling.Trace p.logical b
  let part (i : I) := history (xs ++ i.2.val) ys
  let _ : Countable I := (Sampling.successfulEquiv p.logical).injective.countable
  have inPart (z : Entropy.Stream × Entropy.Stream) (i : I) :
      z ∈ part i ↔ z ∈ history xs ys ∧ Entropy.slice z.1 xs.length i.2.val.length = i.2.val := by
    simp only [part,history,cylinder_extend,Set.mem_prod,Set.mem_ofPred_eq]
    tauto
  have shifted (z : Entropy.Stream × Entropy.Stream) (i : I) (atPart : z ∈ part i) :
      (fun k => z.1 (xs.length+k)) ∈ Entropy.cylinder i.2.val := by
    have hit := (inPart z i).mp atPart
    simpa only [Entropy.cylinder,Set.mem_ofPred_eq,Entropy.slice,List.range'_eq_map_range,
      List.map_map,Function.comp_def,Nat.zero_add] using hit.2
  have distinct : Pairwise (fun i j : I => Disjoint (part i) (part j)) := by
    intro i j different
    apply Set.disjoint_left.mpr
    intro z hi hj
    exact different (Entropy.trace_unique p.logical_causal (shifted z i hi) (shifted z j hj))
  have meas (i : I) : MeasurableSet (part i) := (Entropy.measurableSet_prefix _).prod (Entropy.measurableSet_prefix _)
  have sub (i : I) : part i ⊆ history xs ys := fun z hz => ((inPart z i).mp hz).1
  have mass (i : I) : coins (part i) = coins (history xs ys) * Sampling.weight i.2.val := by
    simp only [part,history,coins,Measure.prod_prod,Entropy.iid_prefix,Sampling.weight_append]
    ac_rfl
  have total : coins (⋃ i, part i) = coins (history xs ys) := by
    rw [measure_iUnion distinct meas]
    simp_rw [mass,ENNReal.tsum_mul_left]
    rw [tsum_sigma']
    change coins (history xs ys) * (∑' b, p.law b) = _
    rw [show (∑' b, p.law b) = 1 from normal,mul_one]
  have covers : ∀ᵐ z ∂coins, z ∈ history xs ys → ∃ i, z ∈ part i := by
    have zero : coins (history xs ys \ ⋃ i, part i) = 0 := by
      rw [measure_sdiff (Set.iUnion_subset sub) (MeasurableSet.iUnion meas).nullMeasurableSet ?_,total,tsub_self]
      unfold coins
      exact measure_ne_top _ _
    rw [ae_iff]
    exact measure_mono_null (fun z hz => by simpa [Set.mem_iUnion] using hz) zero
  let hits (t : Sampling.Trace p.logical a) := part ⟨a,t⟩
  have matching : history xs ys ∩ {z | returns z a} =ᵐ[coins] ⋃ t, hits t := by
    filter_upwards [executes,covers] with z zr cover
    have run (i : I) (hi : z ∈ part i) : returns z i.1 := by
      obtain ⟨hd,ht⟩ := (inPart z i).mp hi
      exact zr hd i.1 i.2 ht
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨hd,call⟩
      obtain ⟨i,hi⟩ := cover hd
      have eq := unique z _ _ call (run i hi)
      obtain ⟨b,t⟩ := i
      change a = b at eq
      subst b
      exact ⟨t,hi⟩
    · rintro ⟨t,ht⟩
      exact ⟨sub ⟨a,t⟩ ht,run ⟨a,t⟩ ht⟩
  let _ : Countable (Sampling.Trace p.logical a) := Subtype.val_injective.countable
  rw [measure_congr matching,measure_iUnion (fun t v diff => distinct (show (⟨a,t⟩ : I) ≠ ⟨a,v⟩ from by
    intro eq; cases eq; exact diff rfl)) (fun t => meas ⟨a,t⟩)]
  change (∑' t : Sampling.Trace p.logical a, coins (part ⟨a,t⟩)) = _
  simp_rw [mass,ENNReal.tsum_mul_left]
  rfl

omit [DecidableEq I] in
/-- The law of the actual reference sampler path on the original history. -/
theorem samplerPath_history (p : Compact.Sampler A) (normal : p.Normalized)
    (xs ys : List Sampling.Byte) (w : (Entropy.Stream × Entropy.Stream) → World Slot)
    (c : (Entropy.Stream × Entropy.Stream) → Compact.Cursor) (h : Nat)
    (ready : ∀ᵐ z ∂coins, z ∈ history xs ys →
      (w z).stream false = z.1 ∧ h ≤ (w z).head false ∧
      Entropy.CursorAt z.1 xs.length ((w z).head false) (c z)) (a : A) :
    coins (history xs ys ∩ {z | ∃ chunks d u, SamplerPath p false h p.initial (c z) (w z) chunks a d u}) =
      coins (history xs ys) * p.law a := by
  refine history_of_traces p normal xs ys
    (fun z b => ∃ chunks d u, SamplerPath p false h p.initial (c z) (w z) chunks b d u) ?_ ?_ a
  · filter_upwards [ready] with z zr hz b tr hit
    obtain ⟨stream,live,cur⟩ := zr hz
    rw [← stream] at cur hit
    obtain ⟨chunks,d,k,path,_⟩ := samplerPath_of_trace p false h (w z) live xs.length (c z) cur b tr hit
    exact ⟨chunks,d,_,path⟩
  · rintro z b b' ⟨_,_,_,first⟩ ⟨_,_,_,second⟩
    exact (first.unique second).2.1

#print axioms history_of_traces
#print axioms samplerPath_history

/-- Atomically write a typed cell using the `transitionPath` primitive
    sequence. The result is a complete call boundary, not a held lock. -/
def writeCell (w : World Slot) (i : I) (c : Nat × Nat) (v : Slot i) : World Slot :=
  setLock (setRef (setLock w c.2 true) (⟨(i,c.1),rfl⟩ : Ref Slot (Slot i)) v) c.2 false

/-- An admitted declaration (success or error) follows the same trace
    through reserve, buffered execution and the captured generation's
    finalizer. The frame at the final boundary retains both sources,
    sibling owners and the exact charged slot. -/
theorem admittedTrace {R C E A : Type} (w : World Slot) (well : WellNamed w)
    (i : I) (typed : Slot i = BudgetSlot R) (c : Nat × Nat)
    (slot : BudgetSlot R) (live : atCell i c (cast typed.symm slot) w)
    (charge : R → C → Option R) (cost : C) (next : R)
    (idle : slot.busy = false) (admit : charge slot.budget cost = some next)
    (p : Compact.Sampler (Except E A)) (h start : Nat) (cur : Compact.Cursor)
    (opened : h ≤ w.head false) (cursor : Entropy.CursorAt (w.stream false) start (w.head false) cur)
    (a : Except E A) (trace : Sampling.Trace p.logical a)
    (seen : Entropy.slice (w.stream false) start trace.val.length = trace.val) :
    let charged := reserveBudgetSlot charge slot cost
    let v := writeCell w i c (cast typed.symm charged.1)
    ∃ (drawn final : World Slot) (remaining : Compact.Cursor) (chunks : List ByteArray),
      SamplerPath p false h p.initial cur v chunks a remaining drawn ∧
      charged.2 = some (slot.generation+1) ∧
      final = writeCell drawn i c (cast typed.symm (finishBudgetSlot charged.1 (slot.generation+1))) ∧
      atCell i c (cast typed.symm ⟨slot.generation+1,false,next⟩) final ∧
      Entropy.CursorAt (w.stream false) (start+trace.val.length) (final.head false) remaining ∧
      final.aliases = w.aliases ∧ final.owner = w.owner ∧ final.stream = w.stream ∧
      WellNamed final ∧ Relation.ReflTransGen Boundary w final ∧
      ∀ j d value, d.2 ≠ c.2 → atCell j d value w → atCell j d value final := by
  let charged := reserveBudgetSlot charge slot cost
  let v := writeCell w i c (cast typed.symm charged.1)
  have costEq : charged = (⟨slot.generation+1,true,next⟩,some (slot.generation+1)) := by
    simp [charged,reserveBudgetSlot,BudgetSlot.ready,idle,admit,commitBudgetSlot]
  have doneEq : finishBudgetSlot charged.1 (slot.generation+1) = ⟨slot.generation+1,false,next⟩ := by
    rw [costEq]; simp [finishBudgetSlot]
  have reserved := transitionPath w i c _ (cast typed.symm charged.1) live (well.disjoint live)
  have wellV := (Boundary.write live (cast typed.symm charged.1)).preserves well
  obtain ⟨chunks,remaining,k,draw,rest⟩ := samplerPath_of_trace p false h v opened start cur cursor a trace seen
  let drawn := advance v false k
  have liveD : atCell i c (cast typed.symm charged.1) drawn := reserved.2.2.2.2.1
  have wellD := draw.boundaries
  have goodD : WellNamed drawn := wellV
  let final := writeCell drawn i c (cast typed.symm (finishBudgetSlot charged.1 (slot.generation+1)))
  have closed := transitionPath drawn i c _ (cast typed.symm (finishBudgetSlot charged.1 (slot.generation+1))) liveD
    (goodD.disjoint liveD)
  have finish := Boundary.write liveD (cast typed.symm (finishBudgetSlot charged.1 (slot.generation+1)))
  refine ⟨drawn,final,remaining,chunks,draw,congrArg Prod.snd costEq,rfl,?_,rest,rfl,rfl,rfl,
    finish.preserves goodD,((Relation.ReflTransGen.single (.write live _)).trans wellD).tail finish,?_⟩
  · rw [← doneEq]
    exact closed.2.2.2.2.1
  · intro j d value apart prior
    exact closed.2.2.2.2.2.2.2.2 j d value apart (reserved.2.2.2.2.2.2.2.2 j d value apart prior)

#print axioms admittedTrace

end OpenDP.Dynamic.ReferenceModel
