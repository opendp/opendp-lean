module

public import OpenDP.Dynamic.ReferenceModel

@[expose] public section

namespace OpenDP.Dynamic.ReferenceModel

set_option warningAsError true

open MeasureTheory
open scoped ENNReal

variable {I A B : Type} {Slot : I → Type}

/-- A physical stopping prefix includes every fetched byte, even those
    left in the buffer when `runRelease` discards the cursor. The witness
    world is immaterial: `SamplerPath.replay` transports the same run to
    any world with those bytes at the current head. -/
def Fetches (p : Compact.Sampler A) (bytes : List Sampling.Byte) (a : A) : Prop :=
  ∃ (w u : World fun _ : Unit => Unit) (chunks : List ByteArray) (d : Compact.Cursor),
    SamplerPath p false 0 p.initial (Compact.cursor []) w chunks a d u ∧
    u.head false = w.head false + bytes.length ∧
    Entropy.slice (w.stream false) (w.head false) bytes.length = bytes

theorem Fetches.replay {p : Compact.Sampler A} {bytes a} (fetch : Fetches p bytes a)
    (w : World Slot) (seen : Entropy.slice (w.stream false) (w.head false) bytes.length = bytes) :
    ∃ chunks d, SamplerPath p false 0 p.initial (Compact.cursor []) w chunks a d (advance w false bytes.length) := by
  obtain ⟨v,u,chunks,d,path,head,content⟩ := fetch
  have n : u.head false-v.head false = bytes.length := by omega
  have get := (path.replay (Other := Slot)).2 w (Nat.zero_le _) (by rw [n,seen,content])
  rw [n] at get
  exact ⟨chunks,d,get⟩

theorem SamplerPath.fetches {p : Compact.Sampler A} {w u : World Slot} {chunks a d}
    (path : SamplerPath p false 0 p.initial (Compact.cursor []) w chunks a d u) :
    Fetches p (Entropy.slice (w.stream false) (w.head false) (u.head false-w.head false)) a := by
  let v := empty (Slot := fun _ : Unit => Unit) w.stream
  let v' := advance v false (w.head false)
  let n := u.head false-w.head false
  have head : v'.head false = w.head false := by simp [v',v,advance,empty]
  refine ⟨v',advance v' false n,chunks,d,?_,?_,?_⟩
  · exact (path.replay (Other := fun _ : Unit => Unit)).2 v' (Nat.zero_le _) (by rw [head]; rfl)
  · simp [advance,n]
  · rw [Entropy.slice_length,head]; rfl

/-- The history now ends at the physical head. Its continuation is
    independent of the entire stopped prefix, not merely of the part the
    sampler logically consumed. -/
def FetchPart (xs ys bytes : List Sampling.Byte) : Set (Entropy.Stream × Entropy.Stream) :=
  history (xs ++ bytes) ys

theorem mem_fetchPart {xs ys bytes : List Sampling.Byte} {z : Entropy.Stream × Entropy.Stream} :
    z ∈ FetchPart xs ys bytes ↔ z ∈ history xs ys ∧ Entropy.slice z.1 xs.length bytes.length = bytes := by
  simp only [FetchPart,history,cylinder_extend,Set.mem_prod,Set.mem_ofPred_eq]
  tauto

/-- The physical prefixes of an executable sampler form a disjoint family
    on a fixed history. A longer matching prefix cannot be another return
    of the same invocation. -/
theorem Fetches.disjoint {p : Compact.Sampler A} {bytes more a b} (xs ys : List Sampling.Byte)
    (first : Fetches p bytes a) (second : Fetches p more b) (ne : bytes ≠ more) :
    Disjoint (FetchPart xs ys bytes) (FetchPart xs ys more) := by
  apply Set.disjoint_left.mpr
  intro z h₁ h₂
  let w := advance (seed (Slot := fun _ : Unit => Unit) z) false xs.length
  have head : w.head false = xs.length := by simp [w,seed,empty,advance]
  have seen₁ : Entropy.slice (w.stream false) (w.head false) bytes.length = bytes := by
    rw [head]; exact (mem_fetchPart.mp h₁).2
  have seen₂ : Entropy.slice (w.stream false) (w.head false) more.length = more := by
    rw [head]; exact (mem_fetchPart.mp h₂).2
  obtain ⟨_,_,left⟩ := first.replay w seen₁
  obtain ⟨_,_,right⟩ := second.replay w seen₂
  have eq := congrArg (fun u : World fun _ : Unit => Unit => u.head false) (left.unique right).2.2.2
  have len : bytes.length = more.length := by simpa [advance] using eq
  exact ne (seen₁.symm.trans (by rw [len]; exact seen₂))

abbrev FetchPrefix (p : Compact.Sampler A) (a : A) := { bytes : List Sampling.Byte // Fetches p bytes a }

/-- The actual fresh-cursor return event is exactly a union of cylinders
    at physical stopping prefixes, for any entry heap at that head. -/
theorem fresh_event {p : Compact.Sampler A} (xs ys : List Sampling.Byte)
    (w : (Entropy.Stream × Entropy.Stream) → World Slot)
    (ready : ∀ z ∈ history xs ys, (w z).stream false = z.1 ∧ (w z).head false = xs.length) (a : A) :
    history xs ys ∩ {z | ∃ chunks d u, SamplerPath p false 0 p.initial (Compact.cursor []) (w z) chunks a d u} =
      ⋃ pre : FetchPrefix p a, FetchPart xs ys pre.val := by
  ext z
  constructor
  · rintro ⟨hz,chunks,d,u,run⟩
    obtain ⟨stream,head⟩ := ready z hz
    let n := u.head false - (w z).head false
    let bytes := Entropy.slice ((w z).stream false) ((w z).head false) n
    exact Set.mem_iUnion.mpr ⟨⟨bytes,run.fetches⟩,mem_fetchPart.mpr ⟨hz,by
      dsimp only [bytes]; rw [Entropy.slice_length,stream,head]⟩⟩
  · intro hz
    obtain ⟨pre,here⟩ := Set.mem_iUnion.mp hz
    obtain ⟨prior,content⟩ := mem_fetchPart.mp here
    obtain ⟨stream,head⟩ := ready z prior
    obtain ⟨chunks,d,run⟩ := pre.property.replay (w z) (by rwa [stream,head])
    exact ⟨prior,chunks,d,_,run⟩

theorem SamplerPath.end_eq {p : Compact.Sampler A} {bank h s c w chunks a d u}
    (path : SamplerPath (Slot := Slot) p bank h s c w chunks a d u) :
    u = advance w bank (u.head bank-w.head bank) := by
  obtain ⟨n,eq⟩ := path.frame
  nth_rw 1 [eq]
  rw [eq,show (advance w bank n).head bank = w.head bank+n by simp [advance],Nat.add_sub_cancel_left]

/-- A path can use the freshly opened handle's actual lower bound instead
    of zero, without changing its byte aggregates or return world. -/
theorem SamplerPath.reanchor {p : Compact.Sampler A} {bank h s c w chunks a d u}
    (path : SamplerPath (Slot := Slot) p bank h s c w chunks a d u)
    (h' : Nat) (live : h' ≤ w.head bank) : SamplerPath p bank h' s c w chunks a d u := by
  induction path with
  | done step => exact .done step
  | @resume s c w t k mid bytes chunks a d u step read next ih =>
    obtain ⟨content,world⟩ := refillExact read
    have nextLive : h' ≤ mid.head bank := by rw [world]; simp only [advance,Function.update_self]; omega
    refine .resume step ?_ (ih nextLive)
    rw [world,content]
    exact refill w bank h' _ live

private theorem fresh_mass {p : Compact.Sampler A} (normal : p.Normalized) (xs ys : List Sampling.Byte)
    (w : (Entropy.Stream × Entropy.Stream) → World Slot)
    (ready : ∀ z ∈ history xs ys, (w z).stream false = z.1 ∧ (w z).head false = xs.length) (a : A) :
    coins (history xs ys ∩ {z | ∃ chunks d u, SamplerPath p false 0 p.initial (Compact.cursor []) (w z) chunks a d u}) =
      coins (history xs ys) * p.law a := by
  apply samplerPath_history p normal xs ys w (fun _ => Compact.cursor []) 0 _ a
  filter_upwards [] with z hz
  obtain ⟨stream,head⟩ := ready z hz
  refine ⟨stream,Nat.zero_le _,?_⟩
  rw [head]
  refine ⟨le_rfl,?_⟩
  rw [Nat.sub_self,Entropy.slice_zero,Compact.view_cursor]

/-- Compose a fresh draw with a continuation on the actual returned world.
    An arbitrary continuation need only have its advertised mass on each
    physically stopped history. -/
theorem fresh_continue (p : Compact.Sampler A) (pn : p.Normalized) (xs ys : List Sampling.Byte)
    (w : (Entropy.Stream × Entropy.Stream) → World Slot)
    (ready : ∀ z ∈ history xs ys, (w z).stream false = z.1 ∧ (w z).head false = xs.length)
    (carry : A → World Slot → World Slot)
    (head : ∀ a w, (carry a w).head false = w.head false)
    (stream : ∀ a w, (carry a w).stream false = w.stream false)
    (a : A) (cont : (Entropy.Stream × Entropy.Stream) → World Slot → Prop) (massAfter : ℝ≥0∞)
    (after : ∀ bs, Fetches p bs a →
      let w₂ := fun z => carry a (advance (w z) false bs.length)
      (∀ z ∈ FetchPart xs ys bs, (w₂ z).stream false = z.1 ∧ (w₂ z).head false = (xs ++ bs).length) →
      MeasurableSet (FetchPart xs ys bs ∩ {z | cont z (w₂ z)}) ∧
      coins (FetchPart xs ys bs ∩ {z | cont z (w₂ z)}) = coins (FetchPart xs ys bs) * massAfter) :
    let event := history xs ys ∩ {z | ∃ chunks d u,
      SamplerPath p false 0 p.initial (Compact.cursor []) (w z) chunks a d u ∧ cont z (carry a u)}
    MeasurableSet event ∧ coins event = (coins (history xs ys) * p.law a) * massAfter := by
  let w₂ (pre : FetchPrefix p a) z := carry a (advance (w z) false pre.val.length)
  let part (pre : FetchPrefix p a) := FetchPart xs ys pre.val ∩ {z | cont z (w₂ pre z)}
  have ready₂ (pre : FetchPrefix p a) : ∀ z ∈ FetchPart xs ys pre.val,
      (w₂ pre z).stream false = z.1 ∧ (w₂ pre z).head false = (xs ++ pre.val).length := by
    intro z hz
    obtain ⟨str,hd⟩ := ready z (mem_fetchPart.mp hz).1
    exact ⟨by dsimp only [w₂]; rw [stream]; exact str,by simp [w₂,head,advance,hd]⟩
  have mass (pre : FetchPrefix p a) : coins (part pre) = coins (FetchPart xs ys pre.val) * massAfter :=
    (after pre.val pre.property (ready₂ pre)).2
  have meas (pre : FetchPrefix p a) : MeasurableSet (FetchPart xs ys pre.val) :=
    (Entropy.measurableSet_prefix _).prod (Entropy.measurableSet_prefix _)
  have disjoint : Pairwise (fun i j : FetchPrefix p a => Disjoint (FetchPart xs ys i.val) (FetchPart xs ys j.val)) :=
    fun i j ne => i.property.disjoint xs ys j.property (fun eq => ne (Subtype.ext eq))
  have partMeas (pre : FetchPrefix p a) : MeasurableSet (part pre) :=
    (after pre.val pre.property (ready₂ pre)).1
  have same : history xs ys ∩ {z | ∃ chunks d u,
      SamplerPath p false 0 p.initial (Compact.cursor []) (w z) chunks a d u ∧ cont z (carry a u)} = ⋃ pre, part pre := by
    ext z
    constructor
    · rintro ⟨hz,chunks,d,u,first,second⟩
      let bytes := Entropy.slice ((w z).stream false) ((w z).head false) (u.head false-(w z).head false)
      let pre : FetchPrefix p a := ⟨bytes,first.fetches⟩
      obtain ⟨str,hd⟩ := ready z hz
      have content : Entropy.slice z.1 xs.length pre.val.length = pre.val := by
        dsimp only [pre,bytes]; rw [Entropy.slice_length,str,hd]
      have world : carry a u = w₂ pre z := by
        dsimp only [w₂,pre,bytes]
        rw [Entropy.slice_length,← first.end_eq]
      rw [world] at second
      exact Set.mem_iUnion.mpr ⟨pre,mem_fetchPart.mpr ⟨hz,content⟩,second⟩
    · intro hz
      obtain ⟨pre,here,second⟩ := Set.mem_iUnion.mp hz
      obtain ⟨prior,seen⟩ := mem_fetchPart.mp here
      obtain ⟨str,hd⟩ := ready z prior
      obtain ⟨chunks,d,first⟩ := pre.property.replay (w z) (by rwa [str,hd])
      exact ⟨prior,chunks,d,_,first,second⟩
  dsimp only
  rw [same]
  refine ⟨MeasurableSet.iUnion partMeas,?_⟩
  rw [measure_iUnion (fun i j ne => (disjoint ne).mono Set.inter_subset_left Set.inter_subset_left) partMeas]
  change (∑' pre : FetchPrefix p a, coins (part pre)) = _
  simp_rw [mass]
  rw [ENNReal.tsum_mul_right]
  rw [← measure_iUnion disjoint meas,← fresh_event xs ys w ready a,fresh_mass pn xs ys w ready a]

/-- A finite experiment chooses the next normalized draw from earlier
    observations. Each node can apply a deterministic heap transition.
    Early stop and horizon zero perform no reads. -/
inductive FreshProgram (Slot : I → Type) (A : Type) : Nat → Type 1 where
  | stop {n} : FreshProgram Slot A n
  | draw {n} (p : Compact.Sampler A) (normal : p.Normalized)
      (carry : A → World Slot → World Slot)
      (head : ∀ a w, (carry a w).head false = w.head false)
      (stream : ∀ a w, (carry a w).stream false = w.stream false)
      (next : A → FreshProgram Slot A n) : FreshProgram Slot A (n+1)

/-- Every next draw sees the world actually returned by the prior draw,
    but an empty cursor, as at a fresh ABI release boundary. -/
def FreshProgram.exec : FreshProgram Slot A n → World Slot → List A → Prop
  | .stop, _, as => as = []
  | .draw .., _, [] => False
  | .draw p _ carry _ _ next, w, a::as => ∃ chunks d u,
      SamplerPath p false 0 p.initial (Compact.cursor []) w chunks a d u ∧
      (next a).exec (carry a u) as

noncomputable def FreshProgram.law : FreshProgram Slot A n → List A → ℝ≥0∞
  | .stop, [] => 1
  | .stop, _::_ => 0
  | .draw .., [] => 0
  | .draw p _ _ _ _ next, a::as => p.law a * (next a).law as

/-- Exact finite adaptive transcript masses through repeated fresh opens.
    Each induction step sums over the physical stopping prefixes, rather
    than feeding the discarded buffered bytes to the continuation. -/
theorem FreshProgram.exec_law (run : FreshProgram Slot A n) (as : List A) (xs ys : List Sampling.Byte)
    (w : (Entropy.Stream × Entropy.Stream) → World Slot)
    (ready : ∀ z ∈ history xs ys, (w z).stream false = z.1 ∧ (w z).head false = xs.length) :
    let event := history xs ys ∩ {z | run.exec (w z) as}
    MeasurableSet event ∧ coins event = coins (history xs ys) * run.law as := by
  induction run generalizing as xs w with
  | stop =>
    cases as with
    | nil =>
      have meas : MeasurableSet (history xs ys) := (Entropy.measurableSet_prefix _).prod (Entropy.measurableSet_prefix _)
      simpa [FreshProgram.exec,FreshProgram.law] using meas
    | cons => simp [FreshProgram.exec,FreshProgram.law]
  | draw p normal carry head stream next ih =>
    cases as with
    | nil => simp [FreshProgram.exec,FreshProgram.law]
    | cons a rest =>
      have composed := fresh_continue p normal xs ys w ready carry head stream a
        (fun _ u => (next a).exec u rest) ((next a).law rest) (fun bs _ ready₂ => ih a rest (xs ++ bs) _ ready₂)
      simpa only [FreshProgram.exec,FreshProgram.law,mul_assoc] using composed

#print axioms FreshProgram.exec_law
#print axioms fresh_continue
#print axioms Fetches.disjoint
#print axioms fresh_event

end OpenDP.Dynamic.ReferenceModel
