module

public import OpenDP.Transformations.MomentTerm
public import OpenDP.Transformations.MomentKeyBuckets
public import OpenDP.Transformations.MomentBatch
public import OpenDP.Transformations.MomentTable
public import Mathlib.Logic.Equiv.List

@[expose] public section

/-!
# Stability of statistic terms

Monomials on raw rows, decoded rows close under the bounds distance, and the
insertion factor and reach of a term. A row moment (outer singleton) is a sum
over rows and moves by at most `T·A·B`; keyed terms are bounded on the
weighted Gram (`MomentWeightedMass`).
-/

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-! ## Rows -/

/-- A monomial on one raw row. A factor at a nonzero offset reads 0, as on
    the raw-row sample. -/
def momentRowProduct (v : Nat → Rat) (m : List MomentFactor) : Rat :=
  (m.map fun f => if f.offset = 0 then v f.field else 0).prod

theorem momentRowProduct_append (v : Nat → Rat) (l r : List MomentFactor) :
    momentRowProduct v (l++r) = momentRowProduct v l * momentRowProduct v r := by
  simp [momentRowProduct]

theorem MomentTermSample.rows_product (d : MomentTermData n) (i : Fin n) (m : List MomentFactor) :
    MomentTermSample.rows.product d i m = momentRowProduct (d.values i) m := by
  unfold MomentTermSample.product momentRowProduct
  congr 1
  apply List.map_congr_left
  intro f _
  by_cases h : f.offset = 0 <;> simp [MomentTermSample.lag?,h]

/-! ## Values on keyed rows -/

/-- Keyed rows: key lanes and decoded coordinate values. -/
abbrev MomentTermRows := List (List Nat × (Nat → Rat))

theorem momentTermValue_rows_row (h : MomentTermGroup) (l r : List MomentFactor) (rs : MomentTermRows) :
    momentTermValue (MomentTermData.ofRows rs) .rows .singleton h ⟨.rows,none⟩ l r =
      (rs.map fun row => momentRowProduct row.2 (l++r)).sum := by
  rw [momentTermValue_outerSingleton _ _ _ _ _ _ rfl (Or.inl rfl)]
  unfold momentTermRow
  simp only [MomentTermSample.unit,ite_true,MomentTermSample.rows_product]
  rw [← List.sum_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map rs fun row => momentRowProduct row.2 (l++r)

/-! ## Closeness of decoded rows

The bounds read only key columns, so closeness carries over from keyed rows
to any rows with the same keys, such as decoded or derived rows. -/

/-- The key columns of decoded rows, as keyed rows without values. -/
def MomentTermRows.keyed (X : MomentTermRows) : List MomentKeyedRow := X.map fun r => (r.1,#[])

theorem momentGroupCount_keys (lanes : List Nat) (D : List MomentKeyedRow) (r : MomentKeyedRow) :
    momentGroupCount lanes D r = (D.map Prod.fst).countP fun k => decide (momentGroupKey lanes k = momentGroupKey lanes r.1) := by
  unfold momentGroupCount
  rw [List.countP_map]
  rfl

theorem momentBoundsHold_congr {bs : List MomentBound} {D D' : List MomentKeyedRow}
    (h : D.map Prod.fst = D'.map Prod.fst) (hd : momentBoundsHold bs D) : momentBoundsHold bs D' := by
  intro q hq
  refine ⟨fun k hk r hr => ?_,fun k hk => ?_⟩
  · have hm : r.1 ∈ D.map Prod.fst := h ▸ List.mem_map_of_mem hr
    obtain ⟨s,hs,he⟩ := List.mem_map.mp hm
    have := (hd q hq).1 k hk s hs
    rw [momentGroupCount_keys,he] at this
    rwa [momentGroupCount_keys,← h]
  · have := (hd q hq).2 k hk
    have he : (D.map fun s => momentGroupKey q.lanes s.1) = (D'.map fun s => momentGroupKey q.lanes s.1) := by
      have h1 : (D.map fun s => momentGroupKey q.lanes s.1) = (D.map Prod.fst).map (momentGroupKey q.lanes) := by
        simp [Function.comp_def]
      have h2 : (D'.map fun s => momentGroupKey q.lanes s.1) = (D'.map Prod.fst).map (momentGroupKey q.lanes) := by
        simp [Function.comp_def]
      rw [h1,h2,h]
    unfold momentGroupsTouched at this ⊢
    rwa [← he]

theorem momentBoundsExclusive_congr {bs : List MomentBound} {c c' D D' : List MomentKeyedRow}
    (hc : c.map Prod.fst = c'.map Prod.fst) (hD : D.map Prod.fst = D'.map Prod.fst)
    (he : momentBoundsExclusive bs c D) : momentBoundsExclusive bs c' D' := by
  intro q hq hqe r hr s hs
  obtain ⟨r',hr',her⟩ := List.mem_map.mp (hD ▸ List.mem_map_of_mem hr : r.1 ∈ D.map Prod.fst)
  obtain ⟨s',hs',hes⟩ := List.mem_map.mp (hc ▸ List.mem_map_of_mem hs : s.1 ∈ c.map Prod.fst)
  rw [← her,← hes]
  exact he q hq hqe r' hr' s' hs'

/-- Decoded rows close under the bounds: a split of rows whose keys satisfy
    the bounds and keep exclusive groups apart. -/
def MomentRowsClose (X Y : MomentTermRows) (bs : List MomentBound) : Prop :=
  ∃ c a b : MomentTermRows, X.Perm (c ++ a) ∧ Y.Perm (c ++ b) ∧
    momentBoundsHold bs (MomentTermRows.keyed (a ++ b)) ∧
    momentBoundsExclusive bs (MomentTermRows.keyed c) (MomentTermRows.keyed (a ++ b))

theorem MomentBoundsClose.rows {x y : List MomentKeyedRow} {bs : List MomentBound}
    (h : MomentBoundsClose x y bs) (φ : MomentKeyedRow → Nat → Rat) :
    MomentRowsClose (x.map fun row => (row.1,φ row)) (y.map fun row => (row.1,φ row)) bs := by
  obtain ⟨c,a,b,hx,hy,hd,he⟩ := h
  let dec : MomentKeyedRow → List Nat × (Nat → Rat) := fun row => (row.1,φ row)
  have hk (D : List MomentKeyedRow) : D.map Prod.fst = (MomentTermRows.keyed (D.map dec)).map Prod.fst := by
    simp [MomentTermRows.keyed,dec,Function.comp_def]
  refine ⟨c.map dec,a.map dec,b.map dec,?_,?_,?_,?_⟩
  · rw [← List.map_append]; exact hx.map dec
  · rw [← List.map_append]; exact hy.map dec
  · rw [← List.map_append]; exact momentBoundsHold_congr (hk _) hd
  · rw [← List.map_append]; exact momentBoundsExclusive_congr (hk _) (hk _) he

theorem MomentRowsClose.total_le {bs : List MomentBound} {a b : MomentTermRows}
    (hd : momentBoundsHold bs (MomentTermRows.keyed (a ++ b))) {T : Nat} (hT : momentTotal? bs = some T) :
    (a.length : Rat) + b.length ≤ T := by
  have := momentTotal_le hd hT
  simp only [MomentTermRows.keyed,List.length_map,List.length_append] at this
  exact_mod_cast this

theorem momentRowsExclusive_holds {bs : List MomentBound} {c D : MomentTermRows}
    (h : momentBoundsExclusive bs (MomentTermRows.keyed c) (MomentTermRows.keyed D)) {lanes : List Nat}
    (he : momentExclusive bs lanes = true) :
    ∀ r ∈ D, ∀ s ∈ c, momentGroupKey lanes r.1 ≠ momentGroupKey lanes s.1 := by
  intro r hr s hs
  exact momentExclusive_holds h he (r.1,#[]) (List.mem_map_of_mem hr) (s.1,#[]) (List.mem_map_of_mem hs)

/-! ## One term -/

/-- The insertion factor: 1 when the outer or the inner group is a singleton,
    or when the outer and inner key columns together contain an exclusive
    grouping (every inserted row then lands in an empty bucket); 3 otherwise. -/
def MomentStatTerm.factor (t : MomentStatTerm) (bs : List MomentBound) : Rat :=
  match t.outer, t.inner with
  | .keys g, .keys h => if momentExclusive bs (g++h) then 1 else 3
  | _, _ => 1

theorem MomentStatTerm.factor_nonneg (t : MomentStatTerm) (bs : List MomentBound) : 0 ≤ t.factor bs := by
  unfold MomentStatTerm.factor
  split
  · split <;> norm_num
  · norm_num

/-- What the bound is charged for: the total `T` of changed rows, or for a
    diagonal on exclusive outer groups `c·G` when smaller, with `G` the groups
    touched and `c = 1` when left = right (products are then nonnegative),
    else 2. -/
def MomentStatTerm.reach (t : MomentStatTerm) (bs : List MomentBound) (T : Nat) : Rat :=
  match t.outer, t.inner with
  | .keys g, .singleton =>
    match momentExclusive bs g, momentGroups? bs g with
    | true, some G => min (T : Rat) ((if t.left = t.right then 1 else 2)*(G : Rat))
    | _, _ => T
  | _, _ => T

theorem MomentStatTerm.reach_nonneg (t : MomentStatTerm) (bs : List MomentBound) (T : Nat) :
    0 ≤ t.reach bs T := by
  unfold MomentStatTerm.reach
  split
  · split
    · exact le_min (Nat.cast_nonneg _) (mul_nonneg (by split <;> norm_num) (Nat.cast_nonneg _))
    · exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _

def MomentStatTerm.rowsValue (t : MomentStatTerm) (rs : MomentTermRows) : Rat :=
  t.value (MomentTermData.ofRows rs)

theorem momentGroupKey_append (g h keys : List Nat) :
    momentGroupKey (g++h) keys = momentGroupKey g keys ++ momentGroupKey h keys := by
  simp [momentGroupKey]

/-- A row moment (outer singleton) is a sum over rows: it moves by at most
    `T·A·B`. -/
theorem MomentStatTerm.close_le_rowSum (t : MomentStatTerm) (bs : List MomentBound)
    {X Y : MomentTermRows} (hxy : MomentRowsClose X Y bs)
    (A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ row ∈ X++Y, |momentRowProduct row.2 t.left| ≤ A ∧ |momentRowProduct row.2 t.right| ≤ B)
    (hs : t.sample = .rows) (hm : t.mass = ⟨.rows,none⟩) (ho : t.outer = .singleton)
    {T : Nat} (hT : momentTotal? bs = some T) :
    |t.rowsValue X - t.rowsValue Y| ≤ T*A*B := by
  rcases t with ⟨s,g,h,l,r,m,c'⟩
  simp only at hs hm ho hb
  subst hs hm ho
  obtain ⟨c,a,b,hx,hy,hd,_⟩ := hxy
  have hlen := MomentRowsClose.total_le hd hT
  let p (row : List Nat × (Nat → Rat)) := momentRowProduct row.2 (l++r)
  have hval (u : MomentTermRows) :
      MomentStatTerm.rowsValue ⟨.rows,.singleton,h,l,r,⟨.rows,none⟩,c'⟩ u = (u.map p).sum :=
    momentTermValue_rows_row h l r u
  have hsum (u : MomentTermRows) (hu : ∀ row ∈ u, row ∈ X++Y) : |(u.map p).sum| ≤ u.length*(A*B) := by
    refine (listSum_abs_le u p (fun _ => A*B) (fun row hrow => ?_)).trans (le_of_eq ?_)
    · simp only [p,momentRowProduct_append,abs_mul]
      exact mul_le_mul (hb row (hu row hrow)).1 (hb row (hu row hrow)).2 (abs_nonneg _) hA
    · simp [List.sum_replicate,nsmul_eq_mul]
  rw [hval,hval,(hx.map p).sum_eq,(hy.map p).sum_eq]
  simp only [List.map_append,List.sum_append,add_sub_add_left_eq_sub]
  have ha := hsum a (fun row h => List.mem_append_left _ (hx.mem_iff.mpr (List.mem_append_right _ h)))
  have hb' := hsum b (fun row h => List.mem_append_right _ (hy.mem_iff.mpr (List.mem_append_right _ h)))
  calc _ ≤ |(a.map p).sum| + |(b.map p).sum| := abs_sub _ _
    _ ≤ a.length*(A*B) + b.length*(A*B) := add_le_add ha hb'
    _ = (a.length + b.length)*(A*B) := by ring
    _ ≤ T*(A*B) := mul_le_mul_of_nonneg_right hlen (mul_nonneg hA hB)
    _ = _ := by ring

end OpenDP
