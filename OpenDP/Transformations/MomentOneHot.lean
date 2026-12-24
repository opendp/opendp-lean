module

public import OpenDP.Transformations.MomentRowBound
public import OpenDP.Measurements.MultipleFactorRows
public import OpenDP.Measurements.FactorRows
public import OpenDP.Transformations.MomentBatchReference
public import OpenDP.Transformations.MomentDatasetProgram
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-!
# One-hot rewrite

MOMENT_MODEL_DESIGN.md, stage 3 step 3, certificate P3 (the rewrite part).

A row map can carry indicator fields (`MomentIndicators`): on every member
row, such a field's coordinates decode to 0 or 1 with exactly one 1. A factor
expansion appends one (`FitFactor.appendIndicators?`).

On data where these coordinates are one-hot, a product that reads two
different coordinates of one indicator field at one offset is 0, and a
repeated coordinate can be dropped (e² = e). `MomentTermAtom.hot` applies both
before elimination; `MomentStatRequest.hot_value` proves the rewritten request
equals the original on such data. Elimination then merges e_j² with e_j and
drops e_j·e_k, so fewer coordinates are released and the row bound sees
lower-degree monomials.
-/

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-! ## Atoms as terms -/

/-- Alternate the factors of a sorted list between the two sides. A list in
    which every factor occurs an even number of times splits into equal sides. -/
def momentSides {α : Type} : List α → List α × List α
  | [] => ([],[])
  | [a] => ([a],[])
  | a::b::xs => let p := momentSides xs; (a::p.1,b::p.2)

theorem momentSides_perm {α : Type} : ∀ xs : List α, ((momentSides xs).1 ++ (momentSides xs).2).Perm xs
  | [] => by simp [momentSides]
  | [a] => by simp [momentSides]
  | a::b::xs => by
    have ih := momentSides_perm xs
    simp only [momentSides,List.cons_append]
    exact (List.perm_middle.trans (ih.cons b)).cons a

theorem MomentTermSample.product_perm (s : MomentTermSample) (d : MomentTermData n) (i : Fin n)
    {l l' : List MomentFactor} (h : l.Perm l') : s.product d i l = s.product d i l' := by
  unfold MomentTermSample.product
  exact (h.map _).prod_eq

theorem momentTermRow_perm (d : MomentTermData n) (s : MomentTermSample) {l l' : List MomentFactor}
    (h : l.Perm l') : momentTermRow d s l = momentTermRow d s l' := by
  simp only [momentTermRow,s.product_perm d _ h]

theorem momentTermDiagonal_perm (d : MomentTermData n) (s : MomentTermSample) (g : MomentTermGroup)
    (m : MomentTermMass) {l l' : List MomentFactor} (h : l.Perm l') :
    momentTermDiagonal d s g m l = momentTermDiagonal d s g m l' := by
  simp only [momentTermDiagonal,s.product_perm d _ h]

/-- The term a coordinate is bounded on: a row moment with an outer singleton,
    a diagonal with an inner singleton, a pair as it is. -/
def MomentTermAtom.toTerm : MomentTermAtom → MomentStatTerm
  | .row s f => ⟨s,.singleton,.all,(momentSides f).1,(momentSides f).2,⟨.rows,none⟩,1⟩
  | .diagonal s g m f => ⟨s,g,.singleton,(momentSides f).1,(momentSides f).2,m,1⟩
  | .pair s g h m l r => ⟨s,g,h,l,r,m,1⟩

theorem MomentTermAtom.toTerm_value (a : MomentTermAtom) (d : MomentTermData n) :
    a.toTerm.value d = a.value d := by
  cases a with
  | row s f =>
    simp only [MomentTermAtom.toTerm,MomentStatTerm.value,MomentTermAtom.value]
    rw [momentTermValue_outerSingleton _ _ _ _ _ _ rfl (Or.inl rfl),momentTermRow_perm _ _ (momentSides_perm f)]
  | diagonal s g m f =>
    simp only [MomentTermAtom.toTerm,MomentStatTerm.value,MomentTermAtom.value]
    rw [momentTermValue_innerSingleton,momentTermDiagonal_perm _ _ _ _ (momentSides_perm f)]
  | pair s g h m l r => rfl

/-- The representative of a term: its normalized atom as a term, with the
    term's coefficient. -/
def MomentStatTerm.representative (t : MomentStatTerm) : MomentStatTerm :=
  {t.normalize.toTerm with coefficient := t.coefficient}

theorem MomentStatTerm.representative_value (t : MomentStatTerm) (d : MomentTermData n) :
    t.representative.value d = t.value d := by
  change t.normalize.toTerm.value d = t.value d
  rw [MomentTermAtom.toTerm_value,MomentStatTerm.normalize_sound]

/-! ## Row maps on keyed rows -/

/-- A keyed row as row maps read it: factor lanes keep their key, other lanes read 0
    (as `MomentBatch.designAt`). -/
def momentDesignOf (s : MomentInputSchema) (r : MomentKeyedRow) : List Nat × Array FloatArray :=
  (s.discrete.zipIdx.map (fun (kind,j) => if kind == .factor then r.1[j]?.getD 0 else 0),r.2)

/-- A keyed row through a row map; the keys are unchanged. -/
def MomentBatchRowMap.keyed {s : MomentInputSchema} {src f : MomentFieldDomain}
    (m : MomentBatchRowMap s src f) (r : MomentKeyedRow) : MomentKeyedRow :=
  (r.1,m.row (momentDesignOf s r))

/-- The target coordinates of a keyed row. -/
def MomentBatchRowMap.decode {s : MomentInputSchema} {src f : MomentFieldDomain}
    (m : MomentBatchRowMap s src f) (r : MomentKeyedRow) : Nat → Rat :=
  momentDecodeRow f (m.keyed r)

theorem MomentBatchRowMap.keyed_member {s : MomentInputSchema} {src f : MomentFieldDomain}
    (m : MomentBatchRowMap s src f) {r : MomentKeyedRow} (h : Domain.member src r.2) :
    Domain.member f (m.keyed r).2 :=
  m.valid (momentDesignOf s r) h

/-! ## Indicator fields -/

/-- Field `i` of a row, of width `w`, decodes to an indicator vector. -/
def momentIndicatorField (w : Nat) (xs : Array FloatArray) (i : Nat) : Prop :=
  ∃ level < w, ∀ col < w,
    (decodeFloat (momentRowCoordinate (momentField xs i) col)).getD 0 = if col = level then 1 else 0

/-- Indicator fields of a row map's target, proved on every member row. -/
structure MomentIndicators {s : MomentInputSchema} {src f : MomentFieldDomain}
    (m : MomentBatchRowMap s src f) where
  fields : List (Fin f.fields.size)
  sound : ∀ x, Domain.member src x.2 → ∀ i ∈ fields,
    momentIndicatorField (f.fields[i.val]'i.isLt).width (m.row x) i.val

def MomentIndicators.empty {s : MomentInputSchema} {src f : MomentFieldDomain}
    (m : MomentBatchRowMap s src f) : MomentIndicators m :=
  ⟨[],by simp⟩

/-- Append a factor's indicator field (as `FitFactor.appendBatch?`), keeping
    the existing indicator fields. -/
def FitFactor.appendIndicators? (f : FitFactor) {s : MomentInputSchema} {raw target : MomentFieldDomain}
    (m : MomentBatchRowMap s raw target) (ind : MomentIndicators m) :
    Option ((m' : MomentBatchRowMap s raw (f.fields target)) × MomentIndicators m') :=
  if h : f.other < f.width then
    if hc : f.column < target.fields.size then
      if hw : 0 < target.fields[f.column].width then
        let idx : MomentFieldIndex target := ⟨⟨f.column,hc⟩,⟨0,hw⟩⟩
        let levels (b : MomentBatch) :=
          let read := (m.coordinates b).read
          let level j := f.level (read j idx)
          let cache := Array.ofFn (n := b.n) fun j : Fin b.n => level j.val
          fun j => if hj : j < b.n then cache[j]'(by simpa [cache] using hj) else level j
        let m' := m.appendWith f.field f.row (fun x => f.row_member x h)
          (fun b => let level := levels b; fun j i => if i.val = level j then 1 else 0)
          (fun b hb j i => by
            have eq : levels b j = f.level ((m.coordinates b).read j idx) := by
              simp [levels]
            dsimp only
            rw [eq,m.sound b hb]
            exact (f.indicators_coordinate _ _ i.isLt).symm)
        have hsize : (f.fields target).fields.size = target.fields.size + 1 := by
          simp [FitFactor.fields]
        let old (i : Fin target.fields.size) : Fin (f.fields target).fields.size := ⟨i.val,by omega⟩
        let new : Fin (f.fields target).fields.size := ⟨target.fields.size,by omega⟩
        some ⟨m',ind.fields.map old ++ [new],fun x hx i hi => by
          have hrow : m'.row x = (m.row x).push (f.row (m.row x)) :=
            MomentBatchRowMap.appendWith_row _ _ _ _ _ _ x hx
          have hs : (m.row x).size = target.fields.size := (m.valid x hx).1
          rw [hrow]
          rcases List.mem_append.mp hi with hi | hi
          · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
            have hw : (f.fields target).fields[(old j).val]'(old j).isLt = target.fields[j.val]'j.isLt := by
              simp [old,FitFactor.fields,Array.getElem_push_lt]
            have hf : momentField ((m.row x).push (f.row (m.row x))) (old j).val =
                momentField (m.row x) j.val := by
              unfold momentField
              rw [Array.getElem?_push_lt (by simp only [old]; omega)]
              simp [old,Array.getElem?_eq_getElem (show j.val < (m.row x).size by omega)]
            unfold momentIndicatorField
            rw [hw,hf]
            exact ind.sound x hx j hj
          · simp only [List.mem_singleton] at hi
            subst hi
            have hw : (f.fields target).fields[new.val]'new.isLt = f.field := by
              simp [new,FitFactor.fields]
            have hf : momentField ((m.row x).push (f.row (m.row x))) new.val = f.row (m.row x) := by
              unfold momentField
              simp only [new,← hs,Array.getElem?_push_size,Option.getD_some]
            unfold momentIndicatorField
            rw [hw,hf]
            refine ⟨f.level (momentRowCoordinate (momentField (m.row x) f.column) 0),
              by simpa [FitFactor.field] using f.level_lt _ h,fun col hcol => ?_⟩
            simp only [FitFactor.field] at hcol
            simp only [FitFactor.row]
            rw [f.indicators_decode _ hcol,Option.getD_some]⟩
      else none
    else none
  else none

/-! ## One-hot data -/

/-- The coordinates in `C` read 0 or 1, and at most one of them reads 1. -/
def MomentOneHotRow (v : Nat → Rat) (C : List Nat) : Prop :=
  (∀ j ∈ C, v j = 0 ∨ v j = 1) ∧ ∀ j ∈ C, ∀ k ∈ C, j ≠ k → v j * v k = 0

theorem momentOneHotRow_zero (C : List Nat) : MomentOneHotRow (fun _ => 0) C :=
  ⟨fun _ _ => Or.inl rfl,fun _ _ _ _ _ => by simp⟩

/-- The positions in `momentCoordinates f` of field `i`'s coordinates. -/
def momentFieldPositions (f : MomentFieldDomain) (i : Nat) : List Nat :=
  (List.range (momentCoordinates f).size).filter fun j =>
    ((momentCoordinates f)[j]?.map fun c => c.1.val) == some i

/-- The columns of those positions, to check that they are distinct. -/
def momentFieldColumns (f : MomentFieldDomain) (i : Nat) : List (Option Nat) :=
  (momentFieldPositions f i).map fun j => (momentCoordinates f)[j]?.map fun c => c.2.val

theorem momentDecodeRow_position (f : MomentFieldDomain) (r : MomentKeyedRow) {i j : Nat}
    (hj : j ∈ momentFieldPositions f i) :
    ∃ hlt : j < (momentCoordinates f).size, ((momentCoordinates f)[j]'hlt).1.val = i ∧
      momentDecodeRow f r j =
        (decodeFloat (momentRowCoordinate (momentField r.2 i) ((momentCoordinates f)[j]'hlt).2.val)).getD 0 := by
  simp only [momentFieldPositions,List.mem_filter,List.mem_range] at hj
  obtain ⟨hlt,he⟩ := hj
  have hi : ((momentCoordinates f)[j]'hlt).1.val = i := by
    simpa [Array.getElem?_eq_getElem hlt] using he
  refine ⟨hlt,hi,?_⟩
  simp [momentDecodeRow,momentPairLift,hlt,momentFieldCoordinate,hi]

/-- On a member row, the positions of an indicator field are one-hot. -/
theorem MomentIndicators.oneHot {s : MomentInputSchema} {src f : MomentFieldDomain}
    {m : MomentBatchRowMap s src f} (ind : MomentIndicators m) {r : MomentKeyedRow}
    (hr : Domain.member src r.2) {i : Fin f.fields.size} (hi : i ∈ ind.fields)
    (hn : (momentFieldColumns f i.val).Nodup) :
    MomentOneHotRow (m.decode r) (momentFieldPositions f i.val) := by
  obtain ⟨level,_,hlevel⟩ := ind.sound (momentDesignOf s r) hr i hi
  have hval (j : Nat) (hj : j ∈ momentFieldPositions f i.val) :
      ∃ hlt : j < (momentCoordinates f).size,
        m.decode r j = if ((momentCoordinates f)[j]'hlt).2.val = level then 1 else 0 := by
    obtain ⟨hlt,hfield,hd⟩ := momentDecodeRow_position f (m.keyed r) hj
    refine ⟨hlt,?_⟩
    have hw : ((momentCoordinates f)[j]'hlt).2.val < (f.fields[i.val]'i.isLt).width := by
      have key : ∀ c : MomentFieldIndex f, c.1 = i → c.2.val < (f.fields[i.val]'i.isLt).width := by
        rintro ⟨a,b⟩ rfl
        exact b.isLt
      exact key _ (Fin.ext hfield)
    rw [MomentBatchRowMap.decode,hd]
    exact hlevel _ hw
  refine ⟨fun j hj => ?_,fun j hj k hk hne => ?_⟩
  · obtain ⟨hlt,h⟩ := hval j hj
    rw [h]
    split <;> simp
  · obtain ⟨hlt,h⟩ := hval j hj
    obtain ⟨hlt',h'⟩ := hval k hk
    rw [h,h']
    have hcol : ((momentCoordinates f)[j]'hlt).2.val ≠ ((momentCoordinates f)[k]'hlt').2.val := by
      intro heq
      apply hne
      have hinj := List.inj_on_of_nodup_map hn
      apply hinj hj hk
      simp [Array.getElem?_eq_getElem hlt,Array.getElem?_eq_getElem hlt',heq]
    by_cases ha : ((momentCoordinates f)[j]'hlt).2.val = level
    · have hb : ¬ ((momentCoordinates f)[k]'hlt').2.val = level := fun hb => hcol (ha.trans hb.symm)
      simp [hb]
    · simp [ha]

theorem momentList_sum_ite_count {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (L : List α) (a : α) :
    (L.map fun c => if c = a then (1 : Rat) else 0).sum = L.count a := by
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.count_cons]
    by_cases h : c = a
    · simp [h]; ring
    · simp [h]

/-- On a member row, the positions of an indicator field sum to 1: exactly one
    level is hot. -/
theorem MomentIndicators.partition {s : MomentInputSchema} {src f : MomentFieldDomain}
    {m : MomentBatchRowMap s src f} (ind : MomentIndicators m) {r : MomentKeyedRow}
    (hr : Domain.member src r.2) {i : Fin f.fields.size} (hi : i ∈ ind.fields)
    (hn : (momentFieldColumns f i.val).Nodup) :
    ((momentFieldPositions f i.val).map (m.decode r)).sum = 1 := by
  obtain ⟨level,hlt,hlevel⟩ := ind.sound (momentDesignOf s r) hr i hi
  let col (j : Nat) : Option Nat := (momentCoordinates f)[j]?.map fun c => c.2.val
  have hval (j : Nat) (hj : j ∈ momentFieldPositions f i.val) :
      m.decode r j = if col j = some level then 1 else 0 := by
    obtain ⟨hlt',hfield,hd⟩ := momentDecodeRow_position f (m.keyed r) hj
    have hw : ((momentCoordinates f)[j]'hlt').2.val < (f.fields[i.val]'i.isLt).width := by
      have key : ∀ c : MomentFieldIndex f, c.1 = i → c.2.val < (f.fields[i.val]'i.isLt).width := by
        rintro ⟨a,b⟩ rfl
        exact b.isLt
      exact key _ (Fin.ext hfield)
    rw [MomentBatchRowMap.decode,hd]
    refine (hlevel _ hw).trans ?_
    simp [col,Array.getElem?_eq_getElem hlt']
  rw [List.map_congr_left hval]
  have hcols : momentFieldColumns f i.val = (momentFieldPositions f i.val).map col := rfl
  have he : ((momentFieldPositions f i.val).map fun j => if col j = some level then (1 : Rat) else 0) =
      ((momentFieldPositions f i.val).map col).map fun c => if c = some level then (1 : Rat) else 0 := by
    rw [List.map_map]; rfl
  rw [he,momentList_sum_ite_count,← hcols]
  -- the hot level's coordinate is listed
  have hmem : (⟨i,⟨level,hlt⟩⟩ : MomentFieldIndex f) ∈ momentCoordinates f := by
    unfold momentCoordinates
    exact List.mem_toArray.mpr
      (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨⟨level,hlt⟩,rfl⟩⟩)
  obtain ⟨j,hj',hjv'⟩ := Array.mem_iff_getElem.mp hmem
  have hpos : j ∈ momentFieldPositions f i.val := by
    simp [momentFieldPositions,hj',hjv']
  have hc : some level ∈ momentFieldColumns f i.val :=
    List.mem_map.mpr ⟨j,hpos,by simp [Array.getElem?_eq_getElem hj',hjv']⟩
  have h1 := List.count_eq_one_of_mem hn hc
  exact_mod_cast h1

/-! ## Products of one-hot coordinates -/

/-- Two different coordinates of `C` at one offset. -/
def momentHotClash (C : List Nat) (m : List MomentFactor) : Bool :=
  m.any fun a => decide (a.field ∈ C) &&
    m.any fun b => decide (b.field ∈ C) && b.offset == a.offset && b.field != a.field

/-- The side with one-hot identities applied, or `none` when its product is 0. -/
def momentHotSide (C : List Nat) (m : List MomentFactor) : Option (List MomentFactor) :=
  if momentHotClash C m then none
  else some (m.filter (fun a => decide (a.field ∉ C)) ++ (m.filter fun a => decide (a.field ∈ C)).dedup)

def momentHotSides : List (List Nat) → List MomentFactor → Option (List MomentFactor)
  | [],m => some m
  | C::Cs,m => (momentHotSide C m).bind (momentHotSides Cs)

/-- A product read through `R offset field`. -/
def momentReadProduct (R : Nat → Nat → Rat) (m : List MomentFactor) : Rat :=
  (m.map fun a => R a.offset a.field).prod

theorem momentReadProduct_perm (R : Nat → Nat → Rat) {m m' : List MomentFactor} (h : m.Perm m') :
    momentReadProduct R m = momentReadProduct R m' :=
  (h.map _).prod_eq

theorem momentReadProduct_dedup (R : Nat → Nat → Rat) (m : List MomentFactor)
    (h : ∀ a ∈ m, R a.offset a.field = 0 ∨ R a.offset a.field = 1) :
    momentReadProduct R m.dedup = momentReadProduct R m := by
  induction m with
  | nil => simp
  | cons a m ih =>
    have ih' := ih (fun b hb => h b (by simp [hb]))
    have ha := h a (by simp)
    by_cases hm : a ∈ m
    · rw [List.dedup_cons_of_mem hm,ih']
      have hp := List.perm_cons_erase hm
      simp only [momentReadProduct,List.map_cons,List.prod_cons]
      rw [(hp.map _).prod_eq,List.map_cons,List.prod_cons,← mul_assoc]
      rcases ha with ha | ha <;> rw [ha] <;> ring
    · rw [List.dedup_cons_of_notMem hm]
      simp only [momentReadProduct,List.map_cons,List.prod_cons] at ih' ⊢
      rw [ih']

theorem momentReadProduct_hotSide (C : List Nat) (R : Nat → Nat → Rat) (hR : ∀ o, MomentOneHotRow (R o) C)
    (m : List MomentFactor) :
    (momentHotSide C m = none → momentReadProduct R m = 0) ∧
      ∀ m', momentHotSide C m = some m' → momentReadProduct R m' = momentReadProduct R m := by
  unfold momentHotSide
  split
  · rename_i hc
    refine ⟨fun _ => ?_,fun m' h => by simp at h⟩
    simp only [momentHotClash,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
      bne_iff_ne,ne_eq] at hc
    obtain ⟨a,ha,haC,b,hb,⟨⟨hbC,ho⟩,hne⟩⟩ := hc
    have hab : b ≠ a := fun h => hne (h ▸ rfl)
    have hb' : b ∈ m.erase a := (List.mem_erase_of_ne hab).mpr hb
    have hp := (List.perm_cons_erase ha).trans ((List.perm_cons_erase hb').cons a)
    rw [momentReadProduct_perm R hp]
    simp only [momentReadProduct,List.map_cons,List.prod_cons]
    rw [ho,← mul_assoc,mul_comm (R a.offset a.field),(hR a.offset).2 b.field hbC a.field haC hne,zero_mul]
  · refine ⟨fun h => by simp at h,fun m' h => ?_⟩
    simp only [Option.some.injEq] at h
    subst h
    have hp := (List.filter_append_perm (fun a => decide (a.field ∉ C)) m)
    rw [← momentReadProduct_perm R hp]
    simp only [momentReadProduct,List.map_append,List.prod_append]
    congr 1
    have hf : (m.filter fun a => decide (a.field ∈ C)) = m.filter fun a => !decide (a.field ∉ C) := by
      apply List.filter_congr
      intro a _
      simp
    rw [← hf]
    exact momentReadProduct_dedup R _
      (fun a ha => (hR a.offset).1 a.field (by simpa using (List.mem_filter.mp ha).2))

theorem momentReadProduct_hotSides (Cs : List (List Nat)) (R : Nat → Nat → Rat)
    (hR : ∀ o, ∀ C ∈ Cs, MomentOneHotRow (R o) C) (m : List MomentFactor) :
    (momentHotSides Cs m = none → momentReadProduct R m = 0) ∧
      ∀ m', momentHotSides Cs m = some m' → momentReadProduct R m' = momentReadProduct R m := by
  induction Cs generalizing m with
  | nil => exact ⟨fun h => by simp [momentHotSides] at h,fun m' h => by
      simp only [momentHotSides,Option.some.injEq] at h; subst h; rfl⟩
  | cons C Cs ih =>
    have h1 := momentReadProduct_hotSide C R (fun o => hR o C (by simp)) m
    have ih' := ih (fun o C' hC => hR o C' (by simp [hC]))
    simp only [momentHotSides]
    cases h : momentHotSide C m with
    | none => exact ⟨fun _ => h1.1 h,fun m' h' => by simp at h'⟩
    | some m₁ =>
      have e1 := h1.2 m₁ h
      simp only [Option.bind_some]
      exact ⟨fun h' => by rw [← e1]; exact (ih' m₁).1 h',fun m' h' => by rw [(ih' m₁).2 m' h',e1]⟩

/-! ## Terms -/

/-- Data whose rows are one-hot on each coordinate set. -/
def MomentTermData.OneHot (d : MomentTermData n) (Cs : List (List Nat)) : Prop :=
  ∀ i, ∀ C ∈ Cs, MomentOneHotRow (d.values i) C

theorem MomentTermSample.product_read (s : MomentTermSample) (d : MomentTermData n) (i : Fin n)
    (m : List MomentFactor) :
    s.product d i m = momentReadProduct (fun o j => ((s.lag? d i o).map (d.values · j)).getD 0) m :=
  rfl

theorem MomentTermSample.read_oneHot (s : MomentTermSample) {d : MomentTermData n} {Cs : List (List Nat)}
    (hd : d.OneHot Cs) (i : Fin n) :
    ∀ o, ∀ C ∈ Cs, MomentOneHotRow (fun j => ((s.lag? d i o).map (d.values · j)).getD 0) C := by
  intro o C hC
  cases h : s.lag? d i o with
  | none => simpa using momentOneHotRow_zero C
  | some i' => simpa using hd i' C hC

theorem MomentTermSample.product_hot (s : MomentTermSample) {d : MomentTermData n} {Cs : List (List Nat)}
    (hd : d.OneHot Cs) (i : Fin n) (m : List MomentFactor) :
    (momentHotSides Cs m = none → s.product d i m = 0) ∧
      ∀ m', momentHotSides Cs m = some m' → s.product d i m' = s.product d i m := by
  simp only [MomentTermSample.product_read]
  exact momentReadProduct_hotSides Cs _ (s.read_oneHot hd i) m

/-- The atom with one-hot identities applied, or `none` when it is 0. -/
def MomentTermAtom.hot (Cs : List (List Nat)) : MomentTermAtom → Option MomentTermAtom
  | .row s f => (momentHotSides Cs f).map (.row s ·)
  | .diagonal s g m f => (momentHotSides Cs f).map (.diagonal s g m ·)
  | .pair s g h m l r => (momentHotSides Cs l).bind fun l' =>
      (momentHotSides Cs r).map fun r' => .pair s g h m l' r'

theorem MomentTermAtom.hot_value (a : MomentTermAtom) {d : MomentTermData n} {Cs : List (List Nat)}
    (hd : d.OneHot Cs) :
    (a.hot Cs).elim 0 (fun a' => a'.value d) = a.value d := by
  cases a with
  | row s f =>
    have h := fun i => s.product_hot hd i f
    simp only [MomentTermAtom.hot]
    cases hf : momentHotSides Cs f with
    | none =>
      show (0 : Rat) = momentTermRow d s f
      symm
      apply Finset.sum_eq_zero
      intro i _
      simp [(h i).1 hf]
    | some f' =>
      show momentTermRow d s f' = momentTermRow d s f
      apply Finset.sum_congr rfl
      intro i _
      rw [(h i).2 f' hf]
  | diagonal s g m f =>
    have h := fun i => s.product_hot hd i f
    simp only [MomentTermAtom.hot]
    cases hf : momentHotSides Cs f with
    | none =>
      show (0 : Rat) = momentTermDiagonal d s g m f
      symm
      apply Finset.sum_eq_zero
      intro i _
      simp [(h i).1 hf]
    | some f' =>
      show momentTermDiagonal d s g m f' = momentTermDiagonal d s g m f
      apply Finset.sum_congr rfl
      intro i _
      rw [(h i).2 f' hf]
  | pair s g h m l r =>
    have hl := fun i => s.product_hot hd i l
    have hr := fun i => s.product_hot hd i r
    simp only [MomentTermAtom.hot]
    cases hlf : momentHotSides Cs l with
    | none =>
      show (0 : Rat) = momentTermValue d s g h m l r
      symm
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      simp [(hl i).1 hlf]
    | some l' =>
      cases hrf : momentHotSides Cs r with
      | none =>
        show (0 : Rat) = momentTermValue d s g h m l r
        symm
        apply Finset.sum_eq_zero
        intro i _
        apply Finset.sum_eq_zero
        intro j _
        simp [(hr j).1 hrf]
      | some r' =>
        show momentTermValue d s g h m l' r' = momentTermValue d s g h m l r
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [(hl i).2 l' hlf,(hr j).2 r' hrf]

/-! ## Requests -/

/-- Each term normalized and rewritten; terms that are 0 are dropped. -/
def MomentStatRequest.hot (Cs : List (List Nat)) (r : MomentStatRequest) : MomentStatRequest :=
  r.filterMap fun t => (t.normalize.hot Cs).map fun a => {a.toTerm with coefficient := t.coefficient}

theorem MomentStatRequest.hot_value (Cs : List (List Nat)) (r : MomentStatRequest)
    {d : MomentTermData n} (hd : d.OneHot Cs) :
    (r.hot Cs).value d = r.value d := by
  induction r with
  | nil => simp [MomentStatRequest.hot,MomentStatRequest.value]
  | cons t ts ih =>
    have h := t.normalize.hot_value hd
    rw [MomentStatTerm.normalize_sound] at h
    simp only [MomentStatRequest.hot,MomentStatRequest.value,List.filterMap_cons,List.map_cons,
      List.sum_cons] at ih ⊢
    cases ha : t.normalize.hot Cs with
    | none =>
      simp only [ha,Option.elim_none] at h
      simp only [Option.map_none,ih,← h,mul_zero,zero_add]
    | some a =>
      simp only [ha,Option.elim_some] at h
      simp only [Option.map_some,List.map_cons,List.sum_cons,ih]
      congr 1
      rw [← h]
      congr 1
      exact a.toTerm_value d

/-! ## Slicing by a partition

When the coordinates `C` of a row sum to 1, a row term equals the sum over
`c ∈ C` of the term times `c`. Releasing those products and decoding the
original as their sum is the old factor-set basis: a statistic paired with a
factor pays the factor's radius once instead of once with and once without. -/

/-- Row terms over raw rows with unweighted raw-row mass. -/
def MomentStatTerm.sliceable (t : MomentStatTerm) : Bool :=
  t.sample == .rows && t.outer == .singleton && t.mass == ⟨.rows,none⟩

def MomentStatTerm.sliceBy (C : List Nat) (t : MomentStatTerm) : List MomentStatTerm :=
  C.map fun c => {t with right := t.right ++ [⟨c,0⟩]}

/-- Slice the selected row terms by `C`. -/
def MomentStatRequest.slice (C : List Nat) (sel : MomentStatTerm → Bool) (r : MomentStatRequest) :
    MomentStatRequest :=
  r.flatMap fun t => if t.sliceable && sel t then t.sliceBy C else [t]

theorem momentList_sum_swap_mul {α β : Type} (C : List α) (rs : List β) (g : β → Rat) (h : β → α → Rat) :
    (C.map fun c => (rs.map fun row => g row * h row c).sum).sum =
      (rs.map fun row => g row * (C.map (h row)).sum).sum := by
  induction C with
  | nil => simp
  | cons c C ih =>
    simp only [List.map_cons,List.sum_cons,ih,mul_add]
    rw [List.sum_map_add]

theorem momentSlice_term_value (C : List Nat) (g : MomentTermGroup) (l r' : List MomentFactor)
    (coef : Rat) (rs : MomentTermRows) (hp : ∀ row ∈ rs, (C.map row.2).sum = 1) :
    ((C.map fun c => (⟨.rows,.singleton,g,l,r' ++ [⟨c,0⟩],⟨.rows,none⟩,coef⟩ : MomentStatTerm)).map
      (fun t => t.coefficient * t.value (MomentTermData.ofRows rs))).sum =
      coef * momentTermValue (MomentTermData.ofRows rs) .rows .singleton g ⟨.rows,none⟩ l r' := by
  let P (row : List Nat × (Nat → Rat)) := momentRowProduct row.2 (l ++ r')
  have hv (c : Nat) : momentTermValue (MomentTermData.ofRows rs) .rows .singleton g ⟨.rows,none⟩ l
      (r' ++ [⟨c,0⟩]) = (rs.map fun row => P row * row.2 c).sum := by
    rw [momentTermValue_rows_row]
    congr 1
    apply List.map_congr_left
    intro row _
    rw [← List.append_assoc,momentRowProduct_append]
    simp [momentRowProduct,P]
  rw [List.map_map]
  calc ((C.map ((fun t : MomentStatTerm => t.coefficient * t.value (MomentTermData.ofRows rs)) ∘
        (fun c => (⟨.rows,.singleton,g,l,r' ++ [⟨c,0⟩],⟨.rows,none⟩,coef⟩ : MomentStatTerm))))).sum
      = coef * (C.map fun c => (rs.map fun row => P row * row.2 c).sum).sum := by
        rw [← List.sum_map_mul_left]
        congr 1
        apply List.map_congr_left
        intro c _
        simp only [Function.comp_apply,MomentStatTerm.value]
        rw [hv c]
    _ = coef * (rs.map fun row => P row * (C.map row.2).sum).sum := by rw [momentList_sum_swap_mul]
    _ = coef * (rs.map P).sum := by
        congr 1
        congr 1
        apply List.map_congr_left
        intro row hrow
        rw [hp row hrow,mul_one]
    _ = _ := by rw [momentTermValue_rows_row]

theorem MomentStatRequest.slice_value (C : List Nat) (sel : MomentStatTerm → Bool) (r : MomentStatRequest)
    (rs : MomentTermRows) (hp : ∀ row ∈ rs, (C.map row.2).sum = 1) :
    (r.slice C sel).value (MomentTermData.ofRows rs) = r.value (MomentTermData.ofRows rs) := by
  induction r with
  | nil => simp [MomentStatRequest.slice,MomentStatRequest.value]
  | cons t ts ih =>
    simp only [MomentStatRequest.slice,List.flatMap_cons,MomentStatRequest.value,List.map_append,
      List.sum_append,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    congr 1
    split
    · next h =>
      simp only [Bool.and_eq_true,MomentStatTerm.sliceable,beq_iff_eq] at h
      obtain ⟨⟨⟨h1,h2⟩,h3⟩,_⟩ := h
      rcases t with ⟨s,g,inner,l,r',mass,coef⟩
      simp only at h1 h2 h3
      subst h1 h2 h3
      exact momentSlice_term_value C inner l r' coef rs hp
    · simp

end OpenDP
