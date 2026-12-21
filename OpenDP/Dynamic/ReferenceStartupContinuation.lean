module

public import OpenDP.Dynamic.ReferenceStartup
public import OpenDP.Dynamic.ReferenceReopen

@[expose] public section

namespace OpenDP.Dynamic.ReferenceModel

set_option warningAsError true

variable {I A : Type} {Slot : I → Type} [DecidableEq I]

/-- Given the joint startup sample, install exactly its retained states in
    occurrence order. Installation is independent of entropy prefetch. -/
def installStartup (w : World Slot) : (ids : List I) → StartupValues Slot A ids → List (Option CellName) × World Slot
  | [], _ => ([],w)
  | i::ids, (v,vs) =>
    let one := publish w i v.2
    let later := installStartup one.2 ids vs
    (one.1::later.1,later.2)

theorem publish_advance (w : World Slot) (i : I) (s : Option (Slot i)) (bank : Bool) (n : Nat) :
    publish (advance w bank n) i s = ((publish w i s).1, advance (publish w i s).2 bank n) := by
  cases s <;> rfl

theorem installStartup_advance (w : World Slot) (ids : List I) (vs : StartupValues Slot A ids) (bank : Bool) (n : Nat) :
    installStartup (advance w bank n) ids vs = ((installStartup w ids vs).1,advance (installStartup w ids vs).2 bank n) := by
  induction ids generalizing w with
  | nil => rfl
  | cons i ids ih =>
    obtain ⟨v,vs⟩ := vs
    simp only [installStartup,publish_advance,ih]

/-- Physical read-ahead through a whole mixed startup is determined by the
    actual return world. Once that offset is fixed, installation depends
    only on the correlated typed sample. -/
theorem StartupPath.finish_eq {init : ∀ i, Compact.Sampler (A × Option (Slot i))} {h ids c w vs cs d u}
    (run : StartupPath init h ids c w vs cs d u) :
    (cs,u) = installStartup (advance w false (u.head false-w.head false)) ids vs := by
  induction run with
  | nil c w =>
    rw [Nat.sub_self,show advance w false 0 = w by cases w; simp [advance]]
    rfl
  | @cons i ids c w v vs d mid receipts e u chunks draw next ih =>
    let m := mid.head false - w.head false
    have midEq : mid = advance w false m := draw.end_eq
    have midHead : mid.head false = w.head false + m := by nth_rw 1 [midEq]; simp [advance]
    have pubHead : (publish mid i v.2).2.head false = mid.head false := by cases v.2 <;> rfl
    have le := next.frame.2.2.1 false
    have sum : u.head false-w.head false = m + (u.head false-(publish mid i v.2).2.head false) := by omega
    rw [sum,← advance_add,installStartup,← midEq,publish_advance]
    exact congrArg (fun p : List (Option CellName) × World Slot => ((publish mid i v.2).1::p.1,p.2)) ih

/-- Replay the exact same heterogeneous sample using only the fetched
    prefix. Initial heap contents can change; allocations are replayed in
    the new heap, with fresh occurrence receipts for that heap. -/
theorem StartupPath.replay {init : ∀ i, Compact.Sampler (A × Option (Slot i))} {h ids c w vs cs d u}
    (run : StartupPath init h ids c w vs cs d u) :
    ∀ (w' : World Slot), h ≤ w'.head false →
      let n := u.head false-w.head false
      Entropy.slice (w'.stream false) (w'.head false) n = Entropy.slice (w.stream false) (w.head false) n →
      let out := installStartup (advance w' false n) ids vs
      StartupPath init h ids c w' vs out.1 d out.2 := by
  induction run with
  | nil c w =>
    intro w' _ n _
    dsimp only [n]
    rw [Nat.sub_self, show advance w' false 0 = w' by cases w'; simp [advance]]
    exact .nil _ _
  | @cons i ids c w v vs d mid receipts e u chunks draw next ih =>
    intro w' live n seen
    let m := mid.head false - w.head false
    have midEq : mid = advance w false m := draw.end_eq
    have midHead : mid.head false = w.head false+m := by nth_rw 1 [midEq]; simp [advance]
    let after := (publish mid i v.2).2
    have afterHead : after.head false = mid.head false := congrFun (publish_sources mid i v.2).2 false
    have afterStream : after.stream = w.stream := (publish_sources mid i v.2).1.trans (by rw [midEq]; rfl)
    have le : after.head false ≤ u.head false := next.frame.2.2.1 false
    have sum : m + (u.head false - after.head false) = u.head false-w.head false := by omega
    change Entropy.slice (w'.stream false) (w'.head false) (u.head false-w.head false) =
      Entropy.slice (w.stream false) (w.head false) (u.head false-w.head false) at seen
    rw [← sum,← Entropy.slice_append,← Entropy.slice_append] at seen
    obtain ⟨first,rest⟩ := List.append_inj seen (by simp only [Entropy.slice_length])
    let mid' := advance w' false m
    have draw' : SamplerPath (init i) false h (init i).initial c w' chunks v d mid' := (draw.replay (Other := Slot)).2 w' live first
    let after' := (publish mid' i v.2).2
    have afterHead' : after'.head false = w'.head false+m := by
      have pub : after'.head false = mid'.head false := congrFun (publish_sources mid' i v.2).2 false
      simp [pub,mid',advance]
    have afterStream' : after'.stream = w'.stream := (publish_sources mid' i v.2).1
    have tail := ih after' (by rw [afterHead']; omega) (by
      change Entropy.slice (after'.stream false) (after'.head false) (u.head false-after.head false) =
        Entropy.slice (after.stream false) (after.head false) (u.head false-after.head false)
      rw [afterHead',afterStream',afterStream,afterHead,midHead]
      rwa [afterHead,midHead] at rest)
    change StartupPath init h (i::ids) c w' (v,vs)
      (installStartup (advance w' false (u.head false-w.head false)) (i::ids) (v,vs)).1 e
      (installStartup (advance w' false (u.head false-w.head false)) (i::ids) (v,vs)).2
    rw [← sum,← advance_add,installStartup,publish_advance]
    exact .cons draw' tail

theorem StartupPath.reanchor {init : ∀ i, Compact.Sampler (A × Option (Slot i))} {h ids c w vs cs d u}
    (run : StartupPath init h ids c w vs cs d u) (h' : Nat) (live : h' ≤ w.head false) :
    StartupPath init h' ids c w vs cs d u := by
  induction run with
  | nil => exact .nil _ _
  | @cons i ids c w v vs d mid receipts e u chunks draw next ih =>
    exact .cons (draw.reanchor h' live) (ih (by
      rw [(publish_sources mid i v.2).2]
      exact live.trans (draw.replay (Other := Slot)).1))

theorem installStartup_sources (w : World Slot) (ids : List I) (vs : StartupValues Slot A ids) :
    (installStartup w ids vs).2.stream = w.stream ∧ (installStartup w ids vs).2.head = w.head := by
  induction ids generalizing w with
  | nil => exact ⟨rfl,rfl⟩
  | cons i ids ih =>
    obtain ⟨v,vs⟩ := vs
    obtain ⟨st,hd⟩ := ih (publish w i v.2).2 vs
    exact ⟨st.trans (publish_sources w i v.2).1,hd.trans (publish_sources w i v.2).2⟩

/-- Prefixes for a complete startup include prefetch from all occurrences.
    An arbitrary entry heap can witness the prefix; replay installs into
    the actual entry heap instead. -/
def StartupFetches (init : ∀ i, Compact.Sampler (A × Option (Slot i))) (ids : List I)
    (vs : StartupValues Slot A ids) (bytes : List Sampling.Byte) : Prop :=
  ∃ w cs d u, StartupPath init 0 ids (Compact.cursor []) w vs cs d u ∧
    u.head false = w.head false + bytes.length ∧
    Entropy.slice (w.stream false) (w.head false) bytes.length = bytes

theorem StartupFetches.atWorld {init : ∀ i, Compact.Sampler (A × Option (Slot i))} {ids vs bytes}
    (fetch : StartupFetches init ids vs bytes) (w : World Slot)
    (seen : Entropy.slice (w.stream false) (w.head false) bytes.length = bytes) :
    let out := installStartup (advance w false bytes.length) ids vs
    ∃ d, StartupPath init 0 ids (Compact.cursor []) w vs out.1 d out.2 := by
  obtain ⟨entry,cs,d,u,path,head,content⟩ := fetch
  have len : u.head false - entry.head false = bytes.length := by omega
  have run := path.replay w (Nat.zero_le _) (by rw [len,seen,content])
  rw [len] at run
  exact ⟨d,run⟩

theorem StartupPath.fetches {init : ∀ i, Compact.Sampler (A × Option (Slot i))} {ids w vs cs d u}
    (path : StartupPath init 0 ids (Compact.cursor []) w vs cs d u) :
    StartupFetches init ids vs (Entropy.slice (w.stream false) (w.head false) (u.head false-w.head false)) := by
  rw [StartupFetches]
  refine ⟨w,cs,d,u,path,?_,?_⟩
  · rw [Entropy.slice_length]; have := path.frame.2.2.1 false; omega
  · rw [Entropy.slice_length]

open MeasureTheory
open scoped ENNReal

private abbrev StartPrefix (init : ∀ i, Compact.Sampler (A × Option (Slot i))) (ids : List I)
    (vs : StartupValues Slot A ids) := {bs : List Sampling.Byte // StartupFetches init ids vs bs}

private theorem startup_fresh_mass (init : ∀ i, Compact.Sampler (A × Option (Slot i))) (ids : List I)
    (normal : ∀ i, (init i).Normalized) (xs ys : List Sampling.Byte)
    (w : (Entropy.Stream × Entropy.Stream) → World Slot)
    (ready : ∀ z ∈ history xs ys, (w z).stream false = z.1 ∧ (w z).head false = xs.length)
    (vs : StartupValues Slot A ids) :
    coins (history xs ys ∩ {z | ∃ cs d u, StartupPath init 0 ids (Compact.cursor []) (w z) vs cs d u}) =
      coins (history xs ys) * (startupSampler init ids).law vs := by
  refine startupPath_history init ids normal xs ys w (fun _ => Compact.cursor []) 0 ?_ vs
  exact Filter.Eventually.of_forall fun z here => by
    obtain ⟨stream,head⟩ := ready z here
    refine ⟨stream,Nat.zero_le _,?_⟩
    rw [head]
    exact ⟨le_rfl, by rw [Nat.sub_self,Entropy.slice_zero,Compact.view_cursor]⟩

/-- Glue the correlated startup sample and the actual installed heap to a
    continuation at the physical head. The continuation may depend on the
    receipts and world, not just the public startup observation. The law
    is unnormalized on the original history, so it also covers zero mass. -/
theorem startup_continue (init : ∀ i, Compact.Sampler (A × Option (Slot i))) (ids : List I)
    (normal : ∀ i, (init i).Normalized) (xs ys : List Sampling.Byte)
    (w : (Entropy.Stream × Entropy.Stream) → World Slot)
    (ready : ∀ z ∈ history xs ys, (w z).stream false = z.1 ∧ (w z).head false = xs.length)
    (vs : StartupValues Slot A ids)
    (cont : (Entropy.Stream × Entropy.Stream) → List (Option CellName) → World Slot → Prop) (massAfter : ℝ≥0∞)
    (after : ∀ bs, StartupFetches init ids vs bs →
      let out := fun z => installStartup (advance (w z) false bs.length) ids vs
      (∀ z ∈ history (xs ++ bs) ys, (out z).2.stream false = z.1 ∧ (out z).2.head false = (xs ++ bs).length) →
      let event := history (xs ++ bs) ys ∩ {z | cont z (out z).1 (out z).2}
      MeasurableSet event ∧ coins event = coins (history (xs ++ bs) ys) * massAfter) :
    let event := history xs ys ∩ {z | ∃ cs d u,
      StartupPath init 0 ids (Compact.cursor []) (w z) vs cs d u ∧ cont z cs u}
    MeasurableSet event ∧ coins event = (coins (history xs ys) * (startupSampler init ids).law vs) * massAfter := by
  let out (pre : StartPrefix init ids vs) z := installStartup (advance (w z) false pre.val.length) ids vs
  have ready₂ (pre : StartPrefix init ids vs) : ∀ z ∈ FetchPart xs ys pre.val,
      (out pre z).2.stream false = z.1 ∧ (out pre z).2.head false = (xs ++ pre.val).length := by
    intro z here
    obtain ⟨st,hd⟩ := ready z (mem_fetchPart.mp here).1
    obtain ⟨instSt,instHd⟩ := installStartup_sources (advance (w z) false pre.val.length) ids vs
    dsimp only [out]
    exact ⟨by rw [instSt]; exact st, by rw [instHd]; simp [advance,hd]⟩
  have runAt (pre : StartPrefix init ids vs) z (here : z ∈ FetchPart xs ys pre.val) :
      ∃ d, StartupPath init 0 ids (Compact.cursor []) (w z) vs (out pre z).1 d (out pre z).2 := by
    obtain ⟨prior,seen⟩ := mem_fetchPart.mp here
    obtain ⟨st,hd⟩ := ready z prior
    exact pre.property.atWorld (w z) (by rwa [st,hd])
  have disjoint : Pairwise (fun p q : StartPrefix init ids vs => Disjoint (FetchPart xs ys p.val) (FetchPart xs ys q.val)) := by
    intro p q ne
    apply Set.disjoint_left.mpr
    intro z hp hq
    obtain ⟨_,first⟩ := runAt p z hp
    obtain ⟨_,second⟩ := runAt q z hq
    have eq := congrArg (fun w : World Slot => w.head false) (first.unique second).2.2.2
    rw [(ready₂ p z hp).2,(ready₂ q z hq).2,List.length_append,List.length_append] at eq
    have len : p.val.length = q.val.length := by omega
    exact ne (Subtype.ext ((mem_fetchPart.mp hp).2.symm.trans (by rw [len]; exact (mem_fetchPart.mp hq).2)))
  let part (pre : StartPrefix init ids vs) := FetchPart xs ys pre.val ∩ {z | cont z (out pre z).1 (out pre z).2}
  have afterPart (pre : StartPrefix init ids vs) : MeasurableSet (part pre) ∧
      coins (part pre) = coins (FetchPart xs ys pre.val) * massAfter := after _ pre.property (ready₂ pre)
  have event (test : (Entropy.Stream × Entropy.Stream) → List (Option CellName) → World Slot → Prop) :
      history xs ys ∩ {z | ∃ cs d u, StartupPath init 0 ids (Compact.cursor []) (w z) vs cs d u ∧ test z cs u} =
        ⋃ pre : StartPrefix init ids vs, FetchPart xs ys pre.val ∩ {z | test z (out pre z).1 (out pre z).2} := by
    ext z
    constructor
    · rintro ⟨here,cs,d,u,path,selected⟩
      let n := u.head false - (w z).head false
      let bs := Entropy.slice ((w z).stream false) ((w z).head false) n
      let pre : StartPrefix init ids vs := ⟨bs,path.fetches⟩
      obtain ⟨st,hd⟩ := ready z here
      have bytes : Entropy.slice z.1 xs.length pre.val.length = pre.val := by
        dsimp only [pre,bs]; rw [Entropy.slice_length,st,hd]
      have world : (cs,u) = out pre z := by
        dsimp only [out,pre,bs]; rw [Entropy.slice_length]; exact path.finish_eq
      exact Set.mem_iUnion.mpr ⟨pre,mem_fetchPart.mpr ⟨here,bytes⟩,by
        change test z (out pre z).1 (out pre z).2
        exact congrArg (fun s : List (Option CellName) × World Slot => test z s.1 s.2) world ▸ selected⟩
    · intro hit
      obtain ⟨pre,here,selected⟩ := Set.mem_iUnion.mp hit
      obtain ⟨d,path⟩ := runAt pre z here
      exact ⟨(mem_fetchPart.mp here).1,_,d,_,path,selected⟩
  have whole : history xs ys ∩ {z | ∃ cs d u, StartupPath init 0 ids (Compact.cursor []) (w z) vs cs d u} =
      ⋃ pre : StartPrefix init ids vs, FetchPart xs ys pre.val := by
    simpa only [and_true,Set.ofPred_true,Set.inter_univ] using event (fun _ _ _ => True)
  dsimp only
  rw [event cont]
  refine ⟨MeasurableSet.iUnion (fun pre => (afterPart pre).1),?_⟩
  rw [measure_iUnion (fun i j ne => (disjoint ne).mono Set.inter_subset_left Set.inter_subset_left) (fun pre => (afterPart pre).1)]
  change (∑' pre : StartPrefix init ids vs, coins (part pre)) = _
  simp_rw [(afterPart _).2]
  rw [ENNReal.tsum_mul_right,← measure_iUnion disjoint (fun _ => (Entropy.measurableSet_prefix _).prod (Entropy.measurableSet_prefix _)),
    ← whole,startup_fresh_mass init ids normal xs ys w ready vs]

/-- Specialize the stopped-history law to a finite adaptive sampler
    experiment chosen from the public startup values. Hidden slots are
    installed before the continuation and the old cursor is not reused. -/
theorem startup_then_fresh {B : Type} {n : Nat} (init : ∀ i, Compact.Sampler (A × Option (Slot i)))
    (ids : List I) (normal : ∀ i, (init i).Normalized) (xs ys : List Sampling.Byte)
    (w : (Entropy.Stream × Entropy.Stream) → World Slot)
    (ready : ∀ z ∈ history xs ys, (w z).stream false = z.1 ∧ (w z).head false = xs.length)
    (next : List A → FreshProgram Slot B n) (vs : StartupValues Slot A ids) (log : List B) :
    let later := next (startupPublic ids vs)
    let event := history xs ys ∩ {z | ∃ cs d u,
      StartupPath init 0 ids (Compact.cursor []) (w z) vs cs d u ∧ later.exec u log}
    MeasurableSet event ∧
      coins event = coins (history xs ys) * ((startupSampler init ids).law vs * later.law log) := by
  let later := next (startupPublic ids vs)
  have glue := startup_continue init ids normal xs ys w ready vs (fun _ _ u => later.exec u log)
    (later.law log) (fun bs _ ready₂ => later.exec_law log (xs ++ bs) ys _ ready₂)
  simpa only [later,mul_assoc] using glue

#print axioms startup_then_fresh
#print axioms startup_continue
#print axioms StartupPath.finish_eq
#print axioms StartupPath.replay

end OpenDP.Dynamic.ReferenceModel
