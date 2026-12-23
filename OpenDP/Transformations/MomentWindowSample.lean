module

public import OpenDP.Transformations.MomentWeightedMass

@[expose] public section

/-!
# Window samples as derived rows

A term on complete windows reads, at each current row, coordinates of other
rows of its series. It equals a term on raw rows of a derived table with one
row per input row, the same keys, and as values:

* coordinate 0: 1 when the row anchors a complete window, else 0;
* coordinate `1 + pair c h`: coordinate `c` of the row `h` steps back, or 0.

The flag joins each monomial (it is 0 or 1), mass counted over windows becomes
mass weighted by the flag, and mass counted over raw rows stays a row count
(`MomentStatTerm.derived?`, `MomentStatTerm.derived_value`).

A derived row reads only its own series. When some exclusive grouping lies in
the series columns, no unchanged row's window reads a changed row, so derived
tables of close tables are close under the same bounds
(`momentDerived_close`). Without one, the derived tables are close under the
row cap alone (`momentDerived_close_capped`). A term that sees only window
rows is bounded on them under per-group bounds lowered by the number of
distinct nonzero lags (`momentWindows_close`).
-/

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-- A row's time: the value in the time column. -/
def momentRowTime (time : Nat) (r : List Nat × (Nat → Rat)) : Nat := r.1[time]?.getD 0

/-- Rows of `r`'s series at time `t`. -/
def momentAtTime (series : List Nat) (time : Nat) (X : MomentTermRows) (r : List Nat × (Nat → Rat))
    (t : Nat) : MomentTermRows :=
  X.filter fun s => momentGroupKey series s.1 == momentGroupKey series r.1 && momentRowTime time s == t

/-- The only row of `r`'s series at time `t`, if there is exactly one. -/
def momentOnlyRow? (series : List Nat) (time : Nat) (X : MomentTermRows) (r : List Nat × (Nat → Rat))
    (t : Nat) : Option (List Nat × (Nat → Rat)) :=
  match momentAtTime series time X r t with
  | [s] => some s
  | _ => none

/-- The row `h` steps back from `r`: `r` itself at offset 0. -/
def momentLagRow? (series : List Nat) (time : Nat) (X : MomentTermRows) (r : List Nat × (Nat → Rat))
    (h : Nat) : Option (List Nat × (Nat → Rat)) :=
  if h = 0 then some r else
  if h ≤ momentRowTime time r then momentOnlyRow? series time X r (momentRowTime time r - h) else none

/-- Whether `r` anchors a complete window: it is the only row of its series at
    its time, and each lag finds exactly one row. -/
def momentWindowUnit (series : List Nat) (time : Nat) (lags : List Nat) (X : MomentTermRows)
    (r : List Nat × (Nat → Rat)) : Bool :=
  (momentAtTime series time X r (momentRowTime time r)).length == 1 &&
    lags.all fun h => (momentLagRow? series time X r h).isSome

/-- The derived coordinate of coordinate `c` read `h` steps back. -/
def momentLagCoordinate (c h : Nat) : Nat := 1 + Nat.pair c h

/-- The derived row of `r` within `X`. -/
def momentDerivedRow (series : List Nat) (time : Nat) (lags : List Nat) (X : MomentTermRows)
    (r : List Nat × (Nat → Rat)) : List Nat × (Nat → Rat) :=
  (r.1,fun k => if k = 0 then (if momentWindowUnit series time lags X r then 1 else 0) else
    let p := Nat.unpair (k-1)
    ((momentLagRow? series time X r p.2).map fun s => s.2 p.1).getD 0)

/-- The derived table. -/
def momentDerived (series : List Nat) (time : Nat) (lags : List Nat) (X : MomentTermRows) : MomentTermRows :=
  X.map (momentDerivedRow series time lags X)

theorem momentDerivedRow_keys (series : List Nat) (time : Nat) (lags : List Nat) (X : MomentTermRows)
    (r : List Nat × (Nat → Rat)) : (momentDerivedRow series time lags X r).1 = r.1 := rfl

/-! ## A derived row reads only its series -/

/-- Rows that share `r`'s series. -/
def momentSameSeries (series : List Nat) (X : MomentTermRows) (r : List Nat × (Nat → Rat)) : MomentTermRows :=
  X.filter fun s => momentGroupKey series s.1 == momentGroupKey series r.1

theorem momentAtTime_series (series : List Nat) (time : Nat) (X : MomentTermRows)
    (r : List Nat × (Nat → Rat)) (t : Nat) :
    momentAtTime series time X r t = momentAtTime series time (momentSameSeries series X r) r t := by
  unfold momentAtTime momentSameSeries
  rw [List.filter_filter]
  apply List.filter_congr
  intro s _
  cases momentGroupKey series s.1 == momentGroupKey series r.1 <;> simp

/-- The derived row depends on `X` only through `r`'s series, up to order. -/
theorem momentDerivedRow_congr (series : List Nat) (time : Nat) (lags : List Nat) {X X' : MomentTermRows}
    (r : List Nat × (Nat → Rat)) (h : (momentSameSeries series X r).Perm (momentSameSeries series X' r)) :
    momentDerivedRow series time lags X r = momentDerivedRow series time lags X' r := by
  have hat (t : Nat) : (momentAtTime series time X r t).Perm (momentAtTime series time X' r t) := by
    rw [momentAtTime_series,momentAtTime_series series time X']
    exact h.filter _
  have honly (t : Nat) : momentOnlyRow? series time X r t = momentOnlyRow? series time X' r t := by
    unfold momentOnlyRow?
    have hp := hat t
    rcases hq : momentAtTime series time X r t with _ | ⟨s,_ | ⟨s',rest⟩⟩
    · rw [hq] at hp
      rw [List.Perm.nil_eq hp]
    · rw [hq] at hp
      rw [List.perm_singleton.mp hp.symm]
    · rw [hq] at hp
      rcases hq' : momentAtTime series time X' r t with _ | ⟨u,_ | ⟨u',rest'⟩⟩
      · rfl
      · rw [hq'] at hp; exact absurd hp.length_eq (by simp)
      · rfl
  have hlag (k : Nat) : momentLagRow? series time X r k = momentLagRow? series time X' r k := by
    unfold momentLagRow?
    split
    · rfl
    · split
      · exact honly _
      · rfl
  have hunit : momentWindowUnit series time lags X r = momentWindowUnit series time lags X' r := by
    unfold momentWindowUnit
    rw [(hat _).length_eq]
    simp only [hlag]
  unfold momentDerivedRow
  simp only [hunit,hlag]

theorem momentSameSeries_perm (series : List Nat) {X X' : MomentTermRows} (h : X.Perm X')
    (r : List Nat × (Nat → Rat)) : (momentSameSeries series X r).Perm (momentSameSeries series X' r) :=
  h.filter _

/-- Reordering the input reorders the derived table. -/
theorem momentDerived_perm (series : List Nat) (time : Nat) (lags : List Nat) {X X' : MomentTermRows}
    (h : X.Perm X') : (momentDerived series time lags X).Perm (momentDerived series time lags X') := by
  unfold momentDerived
  have he : X.map (momentDerivedRow series time lags X) = X.map (momentDerivedRow series time lags X') :=
    List.map_congr_left fun r _ => momentDerivedRow_congr series time lags r (momentSameSeries_perm series h r)
  rw [he]
  exact h.map _

/-! ## Stability -/

/-- With an exclusive grouping in the series columns, derived tables of close
    tables are close under the same bounds. -/
theorem momentDerived_close (series : List Nat) (time : Nat) (lags : List Nat) {X Y : MomentTermRows}
    {bs : List MomentBound} (hxy : MomentRowsClose X Y bs) (he : momentExclusive bs series = true) :
    MomentRowsClose (momentDerived series time lags X) (momentDerived series time lags Y) bs := by
  obtain ⟨c,a,b,hx,hy,hd,hex⟩ := hxy
  -- a changed row never shares a series with an unchanged row
  have hsep (u : MomentTermRows) (hu : ∀ s ∈ u, s ∈ a++b) (r : List Nat × (Nat → Rat)) (hr : r ∈ c) :
      momentSameSeries series (c ++ u) r = momentSameSeries series c r := by
    unfold momentSameSeries
    rw [List.filter_append,List.append_right_eq_self,List.filter_eq_nil_iff]
    intro s hs
    have := momentRowsExclusive_holds hex he s (hu s hs) r hr
    simpa using this
  let fa := momentDerivedRow series time lags (c ++ a)
  let fb := momentDerivedRow series time lags (c ++ b)
  have hc : c.map fa = c.map fb := List.map_congr_left fun r hr =>
    momentDerivedRow_congr series time lags r (by
      rw [hsep a (fun s h => List.mem_append_left _ h) r hr,hsep b (fun s h => List.mem_append_right _ h) r hr])
  have hkeys (u : MomentTermRows) (f : List Nat × (Nat → Rat) → List Nat × (Nat → Rat)) (hf : ∀ r, (f r).1 = r.1) :
      (MomentTermRows.keyed (u.map f)).map Prod.fst = (MomentTermRows.keyed u).map Prod.fst := by
    simp [MomentTermRows.keyed,Function.comp_def,hf]
  refine ⟨c.map fa,a.map fa,b.map fb,?_,?_,?_,?_⟩
  · refine (momentDerived_perm series time lags hx).trans ?_
    unfold momentDerived
    rw [List.map_append]
  · refine (momentDerived_perm series time lags hy).trans ?_
    unfold momentDerived
    rw [List.map_append,← hc]
  · refine momentBoundsHold_congr ?_ hd
    simp [MomentTermRows.keyed,Function.comp_def,fa,fb,momentDerivedRow_keys]
  · refine momentBoundsExclusive_congr ?_ ?_ hex
    · exact (hkeys c fa (fun r => rfl)).symm
    · simp [MomentTermRows.keyed,Function.comp_def,fa,fb,momentDerivedRow_keys]

/-- Without one, derived tables of tables of at most `cap` rows together are
    close under the row cap. -/
theorem momentDerived_close_capped (series : List Nat) (time : Nat) (lags : List Nat) (X Y : MomentTermRows)
    {cap : Nat} (hcap : X.length + Y.length ≤ cap) :
    MomentRowsClose (momentDerived series time lags X) (momentDerived series time lags Y)
      [{lanes := [], perGroup := some cap}] := by
  refine ⟨[],momentDerived series time lags X,momentDerived series time lags Y,by simp,by simp,?_,?_⟩
  · intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    refine ⟨fun k hk r _ => ?_,fun k hk => by simp at hk⟩
    simp only [Option.mem_def,Option.some.injEq] at hk
    subst hk
    have : momentGroupCount [] (MomentTermRows.keyed (momentDerived series time lags X ++
        momentDerived series time lags Y)) r ≤ (MomentTermRows.keyed (momentDerived series time lags X ++
        momentDerived series time lags Y)).length := List.countP_le_length
    change momentGroupCount [] _ r ≤ cap
    simp only [MomentTermRows.keyed,momentDerived,List.length_map,List.length_append] at this ⊢
    omega
  · intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    simp

/-! ## The derived term -/

theorem momentFilter_fin {α : Type} (X : List α) (p : α → Bool) :
    ((List.finRange X.length).filter (fun j => p X[j])).map (fun j => X[j]) = X.filter p := by
  have h := momentFinRange_map X id
  simp only [id,List.map_id] at h
  conv_rhs => rw [← h]
  rw [List.filter_map]
  rfl

section correspondence

variable (S : List Nat) (τ : Nat) (Λ : List Nat) (X : MomentTermRows)

theorem momentOnly_map (i : Fin X.length) (t : Nat) :
    ((MomentTermData.ofRows X).only? S τ i t).map (fun j => X[j]) = momentOnlyRow? S τ X X[i] t := by
  have hL : momentAtTime S τ X X[i] t = ((List.finRange X.length).filter fun j =>
      (MomentTermData.ofRows X).series S j == (MomentTermData.ofRows X).series S i &&
        (MomentTermData.ofRows X).keys τ j == t).map (fun j => X[j]) := by
    unfold momentAtTime
    rw [← momentFilter_fin X]
    rfl
  unfold MomentTermData.only? momentOnlyRow?
  rw [hL]
  rcases (List.finRange X.length).filter (fun j => (MomentTermData.ofRows X).series S j ==
      (MomentTermData.ofRows X).series S i && (MomentTermData.ofRows X).keys τ j == t) with _ | ⟨j,_ | ⟨k,rest⟩⟩
  · rfl
  · rfl
  · rfl

theorem momentLag_map (i : Fin X.length) (h : Nat) :
    ((MomentTermSample.windows S τ Λ).lag? (MomentTermData.ofRows X) i h).map (fun j => X[j]) =
      momentLagRow? S τ X X[i] h := by
  unfold MomentTermSample.lag? momentLagRow?
  split
  · rfl
  · change (if h ≤ momentRowTime τ X[i] then _ else none).map _ = _
    split
    · exact momentOnly_map S τ X i _
    · rfl

theorem momentUnit_eq (i : Fin X.length) :
    (MomentTermSample.windows S τ Λ).unit (MomentTermData.ofRows X) i = momentWindowUnit S τ Λ X X[i] := by
  set d := MomentTermData.ofRows X
  have hL : momentAtTime S τ X X[i] (momentRowTime τ X[i]) = ((List.finRange X.length).filter fun j =>
      d.series S j == d.series S i && d.keys τ j == d.keys τ i).map (fun j => X[j]) := by
    unfold momentAtTime
    rw [← momentFilter_fin X]
    rfl
  have hmem : i ∈ (List.finRange X.length).filter fun j => d.series S j == d.series S i && d.keys τ j == d.keys τ i := by
    simp
  have honly : (d.only? S τ i (d.keys τ i) == some i) =
      ((momentAtTime S τ X X[i] (momentRowTime τ X[i])).length == 1) := by
    rw [hL,List.length_map]
    unfold MomentTermData.only?
    generalize (List.finRange X.length).filter (fun j => d.series S j == d.series S i && d.keys τ j == d.keys τ i) = L
      at hmem ⊢
    rcases L with _ | ⟨j,_ | ⟨k,rest⟩⟩
    · simp at hmem
    · simp only [List.mem_singleton] at hmem
      subst hmem
      simp
    · simp
  have hlags : (Λ.all fun h => ((MomentTermSample.windows S τ Λ).lag? d i h).isSome) =
      (Λ.all fun h => (momentLagRow? S τ X X[i] h).isSome) := by
    apply List.all_congr rfl
    intro h
    rw [← momentLag_map S τ Λ X i h]
    cases (MomentTermSample.windows S τ Λ).lag? d i h <;> rfl
  show (d.only? S τ i (d.keys τ i) == some i && Λ.all fun h => ((MomentTermSample.windows S τ Λ).lag? d i h).isSome) = _
  unfold momentWindowUnit
  rw [honly,hlags]

end correspondence

/-- Move a factor onto its derived coordinate. -/
def momentShiftFactor (f : MomentFactor) : MomentFactor := ⟨momentLagCoordinate f.field f.offset,0⟩

/-- The window flag on the derived table. -/
def momentFlagFactor : MomentFactor := ⟨0,0⟩

def momentShiftMonomial (m : List MomentFactor) : List MomentFactor :=
  momentFlagFactor :: m.map momentShiftFactor

theorem momentDerived_product (S : List Nat) (τ : Nat) (Λ : List Nat) (X : MomentTermRows)
    (i : Fin X.length) (m : List MomentFactor) :
    momentRowProduct (momentDerivedRow S τ Λ X X[i]).2 (momentShiftMonomial m) =
      (if (MomentTermSample.windows S τ Λ).unit (MomentTermData.ofRows X) i then 1 else 0) *
        (MomentTermSample.windows S τ Λ).product (MomentTermData.ofRows X) i m := by
  unfold momentRowProduct momentShiftMonomial MomentTermSample.product
  simp only [List.map_cons,List.prod_cons,List.map_map]
  congr 1
  · simp [momentFlagFactor,momentDerivedRow,momentUnit_eq]
  · congr 1
    apply List.map_congr_left
    intro f _
    simp only [Function.comp,momentShiftFactor,momentLagCoordinate,ite_true,momentDerivedRow]
    rw [ite_eq_right (by omega)]
    simp only [Nat.add_sub_cancel_left,Nat.unpair_pair]
    rw [← momentLag_map S τ Λ X i f.offset]
    cases (MomentTermSample.windows S τ Λ).lag? (MomentTermData.ofRows X) i f.offset <;> rfl

/-- The raw-row term on the derived table, when the mass is counted over raw
    rows or over the term's windows, unweighted. -/
def MomentStatTerm.derived? (t : MomentStatTerm) : Option MomentStatTerm :=
  match t.sample with
  | .rows => none
  | .windows _ _ _ =>
    let mass? : Option MomentTermMass :=
      match t.outer with
      | .singleton =>
        if t.mass.weight = none ∧ (t.mass.sample = .rows ∨ t.mass.sample = t.sample) then some ⟨.rows,none⟩ else none
      | .keys _ =>
        if t.mass = ⟨.rows,none⟩ then some ⟨.rows,none⟩
        else if t.mass = ⟨t.sample,none⟩ then some ⟨.rows,some 0⟩ else none
    mass?.map fun m => ⟨.rows,t.outer,t.inner,momentShiftMonomial t.left,momentShiftMonomial t.right,m,t.coefficient⟩

/-- Rows of the input and of the derived table, by position. -/
def momentDerivedIndex (S : List Nat) (τ : Nat) (Λ : List Nat) (X : MomentTermRows) :
    Fin X.length ≃ Fin (momentDerived S τ Λ X).length :=
  finCongr (by simp [momentDerived])

section value

variable (S : List Nat) (τ : Nat) (Λ : List Nat) (X : MomentTermRows)

theorem momentDerivedIndex_get (i : Fin X.length) :
    (momentDerived S τ Λ X)[momentDerivedIndex S τ Λ X i] = momentDerivedRow S τ Λ X X[i] := by
  simp [momentDerived,momentDerivedIndex]
  rfl

theorem momentRows_unit {n : Nat} (d : MomentTermData n) (i : Fin n) : MomentTermSample.rows.unit d i = true := rfl

theorem momentDerived_group (g : MomentTermGroup) (i : Fin X.length) :
    g.at (MomentTermData.ofRows (momentDerived S τ Λ X)) (momentDerivedIndex S τ Λ X i) =
      g.at (MomentTermData.ofRows X) i := by
  cases g with
  | keys ls =>
    simp only [MomentTermGroup.at,MomentTermData.ofRows]
    apply List.map_congr_left
    intro l _
    change (momentDerived S τ Λ X)[momentDerivedIndex S τ Λ X i].1[l]?.getD 0 = _
    rw [momentDerivedIndex_get]
    rfl
  | singleton => simp [MomentTermGroup.at,momentDerivedIndex]

theorem momentDerived_rowProduct (i : Fin X.length) (m : List MomentFactor) :
    MomentTermSample.rows.product (MomentTermData.ofRows (momentDerived S τ Λ X)) (momentDerivedIndex S τ Λ X i)
      (momentShiftMonomial m) =
      (if (MomentTermSample.windows S τ Λ).unit (MomentTermData.ofRows X) i then 1 else 0) *
        (MomentTermSample.windows S τ Λ).product (MomentTermData.ofRows X) i m := by
  rw [MomentTermSample.rows_product,← momentDerived_product S τ Λ X i m]
  change momentRowProduct ((momentDerived S τ Λ X)[momentDerivedIndex S τ Λ X i]).2 _ = _
  rw [momentDerivedIndex_get]

theorem momentDerived_flag (i : Fin X.length) :
    (MomentTermData.ofRows (momentDerived S τ Λ X)).values (momentDerivedIndex S τ Λ X i) 0 =
      if (MomentTermSample.windows S τ Λ).unit (MomentTermData.ofRows X) i then 1 else 0 := by
  change ((momentDerived S τ Λ X)[momentDerivedIndex S τ Λ X i]).2 0 = _
  rw [momentDerivedIndex_get,momentUnit_eq]
  rfl

/-- The window term equals the derived term when the masses agree on window rows. -/
theorem momentDerived_value_core (g h : MomentTermGroup) (m m' : MomentTermMass) (l r : List MomentFactor)
    (hM : ∀ i : Fin X.length, (MomentTermSample.windows S τ Λ).unit (MomentTermData.ofRows X) i = true →
      m'.at (MomentTermData.ofRows (momentDerived S τ Λ X)) g (momentDerivedIndex S τ Λ X i) =
        m.at (MomentTermData.ofRows X) g i) :
    momentTermValue (MomentTermData.ofRows X) (.windows S τ Λ) g h m l r =
      momentTermValue (MomentTermData.ofRows (momentDerived S τ Λ X)) .rows g h m'
        (momentShiftMonomial l) (momentShiftMonomial r) := by
  unfold momentTermValue
  refine Fintype.sum_equiv (momentDerivedIndex S τ Λ X) _ _ (fun i => ?_)
  refine Fintype.sum_equiv (momentDerivedIndex S τ Λ X) _ _ (fun j => ?_)
  simp only [momentRows_unit,true_and,momentDerived_group,momentDerived_rowProduct]
  by_cases hi : (MomentTermSample.windows S τ Λ).unit (MomentTermData.ofRows X) i = true
  · by_cases hj : (MomentTermSample.windows S τ Λ).unit (MomentTermData.ofRows X) j = true
    · simp only [hi,hj,true_and,ite_true,one_mul,hM i hi]
    · simp [hi,hj]
  · simp [hi]

end value

/-- **A window term is its derived term on the derived table.** -/
theorem MomentStatTerm.derived_value (t t' : MomentStatTerm) {S : List Nat} {τ : Nat} {Λ : List Nat}
    (hs : t.sample = .windows S τ Λ) (h : t.derived? = some t') (X : MomentTermRows) :
    t.value (MomentTermData.ofRows X) = t'.value (MomentTermData.ofRows (momentDerived S τ Λ X)) := by
  rcases t with ⟨s,g,hh,l,r,m,c⟩
  simp only at hs
  subst hs
  unfold MomentStatTerm.derived? at h
  obtain ⟨m',hm',rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [MomentStatTerm.value]
  apply momentDerived_value_core
  intro i hi
  cases g with
  | singleton =>
    dsimp only at hm'
    split at hm'
    · next hc =>
      cases hm'
      obtain ⟨hw,hsm⟩ := hc
      have hu : m.sample.unit (MomentTermData.ofRows X) i = true := by
        rcases hsm with hsm | hsm <;> rw [hsm]
        · rfl
        · exact hi
      rw [MomentTermMass.at_singleton,MomentTermMass.at_singleton]
      simp [hu,momentRows_unit,MomentTermMass.weightAt,hw]
    · simp at hm'
  | keys ls =>
    dsimp only at hm'
    split at hm'
    · next hr =>
      cases hm'
      subst hr
      unfold MomentTermMass.at
      symm
      refine Fintype.sum_equiv (momentDerivedIndex S τ Λ X) _ _ (fun j => ?_)
      simp [momentRows_unit,momentDerived_group,MomentTermMass.weightAt]
    · split at hm'
      · next hw =>
        cases hm'
        subst hw
        unfold MomentTermMass.at
        symm
        refine Fintype.sum_equiv (momentDerivedIndex S τ Λ X) _ _ (fun j => ?_)
        simp only [momentRows_unit,true_and,momentDerived_group,MomentTermMass.weightAt,Option.elim,
          momentDerived_flag]
        by_cases hj : (MomentTermSample.windows S τ Λ).unit (MomentTermData.ofRows X) j = true <;> simp [hj]
      · simp at hm'

/-! ## Bounds on derived rows -/

/-- Coordinate bounds on the derived table: 1 for the flag, the source bound
    for a lagged coordinate. -/
def momentDerivedBound (B : Nat → Rat) (k : Nat) : Rat :=
  if k = 0 then 1 else B (Nat.unpair (k-1)).1

theorem momentDerivedBound_nonneg (B : Nat → Rat) (hB : ∀ j, 0 ≤ B j) (k : Nat) : 0 ≤ momentDerivedBound B k := by
  unfold momentDerivedBound; split
  · norm_num
  · exact hB _

theorem momentLagRow_mem (S : List Nat) (τ : Nat) {X : MomentTermRows} {r s : List Nat × (Nat → Rat)} {h : Nat}
    (hs : momentLagRow? S τ X r h = some s) : s = r ∨ s ∈ X := by
  unfold momentLagRow? at hs
  split at hs
  · exact Or.inl (Option.some.inj hs).symm
  · split at hs
    · unfold momentOnlyRow? at hs
      split at hs
      · next hq =>
        right
        have hm : s ∈ momentAtTime S τ X r (momentRowTime τ r - h) := by
          rw [hq]; simp [Option.some.inj hs]
        exact (List.mem_filter.mp hm).1
      · simp at hs
    · simp at hs

theorem momentDerived_bound (S : List Nat) (τ : Nat) (Λ : List Nat) (X : MomentTermRows) (B : Nat → Rat)
    (hB : ∀ j, 0 ≤ B j) (hv : ∀ row ∈ X, ∀ j, |row.2 j| ≤ B j) :
    ∀ row ∈ momentDerived S τ Λ X, ∀ k, |row.2 k| ≤ momentDerivedBound B k := by
  intro row hrow k
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hrow
  show |(if k = 0 then (if momentWindowUnit S τ Λ X r then (1:Rat) else 0) else
    ((momentLagRow? S τ X r (Nat.unpair (k-1)).2).map fun s => s.2 (Nat.unpair (k-1)).1).getD 0)| ≤
      momentDerivedBound B k
  unfold momentDerivedBound
  by_cases hk : k = 0
  · simp only [hk, ite_true]; split <;> simp
  · simp only [hk, ite_false]
    generalize hl : momentLagRow? S τ X r (Nat.unpair (k-1)).2 = o
    cases o with
    | none => simpa using hB _
    | some s =>
      simp only [Option.map_some, Option.getD_some]
      rcases momentLagRow_mem S τ hl with rfl | hs
      · exact hv _ hr _
      · exact hv s hs _

theorem momentDerived_flag_nonneg (S : List Nat) (τ : Nat) (Λ : List Nat) (X : MomentTermRows) :
    ∀ row ∈ momentDerived S τ Λ X, 0 ≤ row.2 0 := by
  intro row hrow
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hrow
  show 0 ≤ (if momentWindowUnit S τ Λ X r then (1:Rat) else 0)
  split <;> norm_num

/-! ## Windows only

A term whose every monomial carries the flag, and whose mass is the flag or
which has an outer singleton, sees only rows that anchor a window. A series of
`n` rows anchors at most `n - ℓ` windows, `ℓ` the number of distinct nonzero
lags: the earliest window's lagged rows are earlier, so they anchor none. With
an exclusive grouping in the series, every changed group of a grouping inside
the series is whole series, so its bound drops by `ℓ` on the window rows. -/

/-- Rows of the derived table that anchor a window. -/
def momentWindows (S : List Nat) (τ : Nat) (Λ : List Nat) (X : MomentTermRows) : MomentTermRows :=
  (momentDerived S τ Λ X).filter fun r => r.2 0 ≠ 0

/-- The number of distinct nonzero lags. -/
def momentLagCount (Λ : List Nat) : Nat := (Λ.filter (· ≠ 0)).dedup.length

/-- Lower by `ℓ` the per-group bound of each grouping inside the series. -/
def momentLowered (bs : List MomentBound) (S : List Nat) (ℓ : Nat) : List MomentBound :=
  bs.map fun q => if q.lanes ⊆ S then {q with perGroup := q.perGroup.map (· - ℓ)} else q

theorem momentLagRow_spec {S : List Nat} {τ : Nat} {X : MomentTermRows} {r s : List Nat × (Nat → Rat)} {h : Nat}
    (hs : momentLagRow? S τ X r h = some s) (h0 : h ≠ 0) :
    s ∈ X ∧ momentGroupKey S s.1 = momentGroupKey S r.1 ∧ momentRowTime τ s + h = momentRowTime τ r := by
  unfold momentLagRow? at hs
  simp only [h0,↓reduceIte] at hs
  split at hs
  · next hle =>
    unfold momentOnlyRow? at hs
    split at hs
    · next hq =>
      have hm : s ∈ momentAtTime S τ X r (momentRowTime τ r - h) := by
        rw [hq]; simp [Option.some.inj hs]
      unfold momentAtTime at hm
      simp only [List.mem_filter,Bool.and_eq_true,beq_iff_eq] at hm
      exact ⟨hm.1,hm.2.1,by omega⟩
    · simp at hs
  · simp at hs

theorem momentLagRow_time {S : List Nat} {τ : Nat} {X : MomentTermRows} {r s : List Nat × (Nat → Rat)} {h : Nat}
    (hs : momentLagRow? S τ X r h = some s) : momentRowTime τ s + h = momentRowTime τ r := by
  by_cases h0 : h = 0
  · subst h0
    unfold momentLagRow? at hs
    simp at hs
    subst hs; rfl
  · exact (momentLagRow_spec hs h0).2.2

/-- In a set of rows closed under series, units leave room for `ℓ` others. -/
theorem momentUnits_le (S : List Nat) (τ : Nat) (Λ : List Nat) (X A : MomentTermRows)
    (hcl : ∀ r ∈ A, ∀ s ∈ X, momentGroupKey S s.1 = momentGroupKey S r.1 → s ∈ A)
    (hpos : 0 < A.countP (momentWindowUnit S τ Λ X)) :
    A.countP (momentWindowUnit S τ Λ X) + momentLagCount Λ ≤ A.length := by
  classical
  let P := momentWindowUnit S τ Λ X
  have hex : ∃ n, ∃ r ∈ A, P r = true ∧ momentRowTime τ r = n := by
    obtain ⟨r,hr,hp⟩ := List.countP_pos_iff.mp hpos
    exact ⟨_,r,hr,hp,rfl⟩
  obtain ⟨r,hr,hp,ht⟩ := Nat.find_spec hex
  have hmin : ∀ s ∈ A, P s = true → Nat.find hex ≤ momentRowTime τ s :=
    fun s hs hps => Nat.find_min' hex ⟨s,hs,hps,rfl⟩
  let L := (Λ.filter (· ≠ 0)).dedup
  let Ls := L.filterMap (momentLagRow? S τ X r)
  have hunit := hp
  simp only [P,momentWindowUnit,Bool.and_eq_true,List.all_eq_true] at hunit
  have hsome : ∀ h ∈ L, (momentLagRow? S τ X r h).isSome := by
    intro h hh
    have := (List.mem_filter.mp (List.mem_dedup.mp hh)).1
    exact hunit.2 h this
  have hlen : Ls.length = momentLagCount Λ := by
    unfold momentLagCount
    rw [List.length_filterMap_eq_countP]
    exact List.countP_eq_length.mpr hsome
  have hnd : Ls.Nodup := by
    refine List.Nodup.filterMap (fun h h' s hs hs' => ?_) (List.nodup_dedup _)
    have e1 := momentLagRow_time hs
    have e2 := momentLagRow_time hs'
    omega
  have hsub : Ls ⊆ A.filter fun s => !P s := by
    intro s hs
    obtain ⟨h,hh,hs⟩ := List.mem_filterMap.mp hs
    have h0 : h ≠ 0 := by
      have := (List.mem_filter.mp (List.mem_dedup.mp hh)).2
      simpa using this
    obtain ⟨hX,hk,htime⟩ := momentLagRow_spec hs h0
    have hA := hcl r hr s hX hk
    refine List.mem_filter.mpr ⟨hA,?_⟩
    cases hps : P s
    · rfl
    · have := hmin s hA hps
      omega
  have hle := ((List.Nodup.subperm hnd hsub).length_le)
  rw [hlen,← List.countP_eq_length_filter] at hle
  have hsplit : A.length = A.countP P + A.countP (fun a => decide ¬P a = true) :=
    List.length_eq_countP_add_countP P
  have hneg : A.countP (fun s => !P s) = A.countP (fun s => ¬ (P s = true)) := by
    congr 1
  rw [hneg] at hle
  change A.countP P + momentLagCount Λ ≤ A.length
  omega

theorem momentWindows_flag (S : List Nat) (τ : Nat) (Λ : List Nat) (X : MomentTermRows) :
    momentWindows S τ Λ X = (X.filter (momentWindowUnit S τ Λ X)).map (momentDerivedRow S τ Λ X) := by
  unfold momentWindows momentDerived
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro r _
  simp only [Function.comp_apply]
  show decide ((if momentWindowUnit S τ Λ X r then (1:Rat) else 0) ≠ 0) = _
  split <;> simp_all

theorem momentGroupsTouched_mono (lanes : List Nat) {D D' : List MomentKeyedRow} (h : ∀ r ∈ D, r ∈ D') :
    momentGroupsTouched lanes D ≤ momentGroupsTouched lanes D' := by
  classical
  unfold momentGroupsTouched
  rw [← List.card_toFinset,← List.card_toFinset]
  apply Finset.card_le_card
  intro k hk
  simp only [List.mem_toFinset,List.mem_map] at hk ⊢
  obtain ⟨r,hr,rfl⟩ := hk
  exact ⟨r,h r hr,rfl⟩

/-- With an exclusive grouping in the series, the window rows of close tables
    are close under the lowered bounds. -/
theorem momentWindows_close (S : List Nat) (τ : Nat) (Λ : List Nat) {X Y : MomentTermRows}
    {bs : List MomentBound} (hxy : MomentRowsClose X Y bs) (he : momentExclusive bs S = true) :
    MomentRowsClose (momentWindows S τ Λ X) (momentWindows S τ Λ Y) (momentLowered bs S (momentLagCount Λ)) := by
  classical
  obtain ⟨c,a,b,hx,hy,hd,hex⟩ := hxy
  have hsep : ∀ r ∈ a++b, ∀ s ∈ c, momentGroupKey S r.1 ≠ momentGroupKey S s.1 :=
    momentRowsExclusive_holds hex he
  have hsame (u : MomentTermRows) (hu : ∀ s ∈ u, s ∈ a++b) (r : List Nat × (Nat → Rat)) (hr : r ∈ c) :
      momentSameSeries S (c ++ u) r = momentSameSeries S c r := by
    unfold momentSameSeries
    rw [List.filter_append,List.append_right_eq_self,List.filter_eq_nil_iff]
    intro s hs
    simpa using hsep s (hu s hs) r hr
  let ua := momentWindowUnit S τ Λ (c ++ a)
  let ub := momentWindowUnit S τ Λ (c ++ b)
  let fa := momentDerivedRow S τ Λ (c ++ a)
  let fb := momentDerivedRow S τ Λ (c ++ b)
  have hcongr (r : List Nat × (Nat → Rat)) (hr : r ∈ c) : fa r = fb r ∧ ua r = ub r := by
    have hp : (momentSameSeries S (c ++ a) r).Perm (momentSameSeries S (c ++ b) r) := by
      rw [hsame a (fun s h => List.mem_append_left _ h) r hr,hsame b (fun s h => List.mem_append_right _ h) r hr]
    refine ⟨momentDerivedRow_congr S τ Λ r hp,?_⟩
    have := congrArg (fun z => z.2 0) (momentDerivedRow_congr S τ Λ r hp)
    simp only [momentDerivedRow,ite_true] at this
    simp only [ua,ub]
    cases h1 : momentWindowUnit S τ Λ (c ++ a) r <;> cases h2 : momentWindowUnit S τ Λ (c ++ b) r <;>
      simp_all
  have hwin (Z : MomentTermRows) (u : MomentTermRows) (hZ : Z.Perm (c ++ u)) :
      (momentWindows S τ Λ Z).Perm
        ((c.filter (momentWindowUnit S τ Λ (c ++ u))).map (momentDerivedRow S τ Λ (c ++ u)) ++
          (u.filter (momentWindowUnit S τ Λ (c ++ u))).map (momentDerivedRow S τ Λ (c ++ u))) := by
    have h1 := (momentDerived_perm S τ Λ hZ).filter (fun r => decide (r.2 0 ≠ 0))
    have h2 : momentWindows S τ Λ (c ++ u) = _ := momentWindows_flag S τ Λ (c ++ u)
    unfold momentWindows at h2
    refine h1.trans ?_
    rw [h2,List.filter_append,List.map_append]
  have hcab : (c.filter ua).map fa = (c.filter ub).map fb := by
    rw [List.filter_congr (fun r hr => (hcongr r hr).2)]
    exact List.map_congr_left fun r hr => (hcongr r (List.mem_filter.mp hr).1).1
  refine ⟨(c.filter ua).map fa,(a.filter ua).map fa,(b.filter ub).map fb,hwin X a hx,?_,?_,?_⟩
  · rw [hcab]; exact hwin Y b hy
  · -- keys of the window rows: a sub-multiset of the changed keys
    have hkey (u : MomentTermRows) (f : List Nat × (Nat → Rat) → List Nat × (Nat → Rat))
        (hf : ∀ r, (f r).1 = r.1) (P : List Nat × (Nat → Rat) → Bool) :
        MomentTermRows.keyed ((u.filter P).map f) = MomentTermRows.keyed (u.filter P) := by
      simp [MomentTermRows.keyed,Function.comp_def,hf]
    rw [MomentTermRows.keyed,List.map_append,← MomentTermRows.keyed,← MomentTermRows.keyed,
      hkey a fa (fun _ => rfl) ua,hkey b fb (fun _ => rfl) ub]
    have hsubl : ∀ z ∈ MomentTermRows.keyed (a.filter ua) ++ MomentTermRows.keyed (b.filter ub),
        z ∈ MomentTermRows.keyed (a ++ b) := by
      intro z hz
      simp only [MomentTermRows.keyed,List.mem_append,List.mem_map,List.mem_filter] at hz ⊢
      rcases hz with ⟨r,⟨hr,_⟩,rfl⟩ | ⟨r,⟨hr,_⟩,rfl⟩
      · exact ⟨r,Or.inl hr,rfl⟩
      · exact ⟨r,Or.inr hr,rfl⟩
    intro q' hq'
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hq'
    have hh := hd q hq
    -- counts in a group: window rows of `a` and of `b`
    have hcount (κ : List Nat) :
        (MomentTermRows.keyed (a.filter ua) ++ MomentTermRows.keyed (b.filter ub)).countP
            (fun s => decide (momentGroupKey q.lanes s.1 = κ)) =
          (a.filter fun r => decide (momentGroupKey q.lanes r.1 = κ)).countP ua +
          (b.filter fun r => decide (momentGroupKey q.lanes r.1 = κ)).countP ub := by
      simp only [MomentTermRows.keyed,List.countP_append,List.countP_map,List.countP_filter]
      congr 1 <;> (apply List.countP_congr; intro r _; simp [and_comm])
    have hfull (κ : List Nat) :
        (MomentTermRows.keyed (a ++ b)).countP (fun s => decide (momentGroupKey q.lanes s.1 = κ)) =
          (a.filter fun r => decide (momentGroupKey q.lanes r.1 = κ)).length +
          (b.filter fun r => decide (momentGroupKey q.lanes r.1 = κ)).length := by
      simp only [MomentTermRows.keyed,List.countP_append,List.countP_map,← List.countP_eq_length_filter,
        List.map_append]
      rfl
    have hle (u : MomentTermRows) (P : List Nat × (Nat → Rat) → Bool) (κ : List Nat) :
        (u.filter fun r => decide (momentGroupKey q.lanes r.1 = κ)).countP P ≤
          (u.filter fun r => decide (momentGroupKey q.lanes r.1 = κ)).length := List.countP_le_length
    have hl0 : (if q.lanes ⊆ S then {q with perGroup := q.perGroup.map (· - momentLagCount Λ)} else q).lanes =
        q.lanes := by split <;> rfl
    refine ⟨fun k hk r hr => ?_,fun k hk => ?_⟩
    · have hr' := hsubl r hr
      unfold momentGroupCount
      rw [hl0,hcount]
      split at hk
      · next hin =>
        simp only [Option.mem_def,Option.map_eq_some_iff] at hk
        obtain ⟨k0,hk0,rfl⟩ := hk
        have hb := hh.1 k0 hk0 r hr'
        unfold momentGroupCount at hb
        rw [hfull] at hb
        -- each side is whole series inside `c ++ side`
        have hclosed (u : MomentTermRows) (hu : ∀ s ∈ u, s ∈ a++b) (κ : List Nat) :
            ∀ r' ∈ u.filter (fun z => decide (momentGroupKey q.lanes z.1 = κ)),
              ∀ s ∈ c ++ u, momentGroupKey S s.1 = momentGroupKey S r'.1 →
                s ∈ u.filter (fun z => decide (momentGroupKey q.lanes z.1 = κ)) := by
          intro r' hr' s hs hk'
          obtain ⟨hru,hrk⟩ := List.mem_filter.mp hr'
          rcases List.mem_append.mp hs with hs | hs
          · exact absurd hk'.symm (hsep r' (hu r' hru) s hs)
          · refine List.mem_filter.mpr ⟨hs,?_⟩
            have := momentGroupKey_sub hin hk'
            simp only [decide_eq_true_eq] at hrk ⊢
            rw [this,hrk]
        have hA := hclosed a (fun s h => List.mem_append_left _ h) (momentGroupKey q.lanes r.1)
        have hB := hclosed b (fun s h => List.mem_append_right _ h) (momentGroupKey q.lanes r.1)
        have la := hle a ua (momentGroupKey q.lanes r.1)
        have lb := hle b ub (momentGroupKey q.lanes r.1)
        let Aκ := a.filter fun r' => decide (momentGroupKey q.lanes r'.1 = momentGroupKey q.lanes r.1)
        let Bκ := b.filter fun r' => decide (momentGroupKey q.lanes r'.1 = momentGroupKey q.lanes r.1)
        have ka (h0 : 0 < Aκ.countP ua) : Aκ.countP ua + momentLagCount Λ ≤ Aκ.length :=
          momentUnits_le S τ Λ (c ++ a) Aκ hA h0
        have kb (h0 : 0 < Bκ.countP ub) : Bκ.countP ub + momentLagCount Λ ≤ Bκ.length :=
          momentUnits_le S τ Λ (c ++ b) Bκ hB h0
        change Aκ.countP ua + Bκ.countP ub ≤ k0 - momentLagCount Λ
        change Aκ.length + Bκ.length ≤ k0 at hb
        change Aκ.countP ua ≤ Aκ.length at la
        change Bκ.countP ub ≤ Bκ.length at lb
        rcases Nat.eq_zero_or_pos (Aκ.countP ua) with h0 | h0 <;>
          rcases Nat.eq_zero_or_pos (Bκ.countP ub) with h0' | h0'
        · omega
        · have := kb h0'; omega
        · have := ka h0; omega
        · have := ka h0; omega
      · have hb := hh.1 k hk r hr'
        unfold momentGroupCount at hb
        rw [hfull] at hb
        have la := hle a ua (momentGroupKey q.lanes r.1)
        have lb := hle b ub (momentGroupKey q.lanes r.1)
        omega
    · have hg : (if q.lanes ⊆ S then {q with perGroup := q.perGroup.map (· - momentLagCount Λ)} else q).groups =
          q.groups := by split <;> rfl
      have hl : (if q.lanes ⊆ S then {q with perGroup := q.perGroup.map (· - momentLagCount Λ)} else q).lanes =
          q.lanes := by split <;> rfl
      rw [hg] at hk
      rw [hl]
      exact (momentGroupsTouched_mono q.lanes hsubl).trans (hh.2 k hk)
  · intro q' hq' hqe r hr s hs
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hq'
    have hl : (if q.lanes ⊆ S then {q with perGroup := q.perGroup.map (· - momentLagCount Λ)} else q).lanes =
        q.lanes := by split <;> rfl
    have he' : q.exclusive = true := by
      revert hqe; split <;> exact id
    rw [hl]
    have hmemk (u : MomentTermRows) (P : List Nat × (Nat → Rat) → Bool)
        (f : List Nat × (Nat → Rat) → List Nat × (Nat → Rat)) (hf : ∀ r, (f r).1 = r.1) (z : MomentKeyedRow)
        (hz : z ∈ MomentTermRows.keyed ((u.filter P).map f)) : z ∈ MomentTermRows.keyed u := by
      unfold MomentTermRows.keyed at hz ⊢
      rw [List.map_map] at hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      exact List.mem_map.mpr ⟨w,(List.mem_filter.mp hw).1,by simp [hf]⟩
    refine hex q hq he' r ?_ s (hmemk c ua fa (fun _ => rfl) s hs)
    unfold MomentTermRows.keyed at hr
    rw [List.map_append] at hr
    rcases List.mem_append.mp hr with hr | hr
    · have := hmemk a ua fa (fun _ => rfl) r hr
      unfold MomentTermRows.keyed at this ⊢
      rw [List.map_append]; exact List.mem_append_left _ this
    · have := hmemk b ub fb (fun _ => rfl) r hr
      unfold MomentTermRows.keyed at this ⊢
      rw [List.map_append]; exact List.mem_append_right _ this

theorem momentFilter_sum_zero {α : Type} (q p : α → Bool) (f : α → Rat) (hf : ∀ x, q x = false → f x = 0)
    (L : List α) : (((L.filter q).filter p).map f).sum = ((L.filter p).map f).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases hq : q x <;> cases hp : p x <;>
      simp only [List.filter_cons,hq,hp,Bool.false_eq_true,↓reduceIte,List.map_cons,List.sum_cons,ih]
    rw [hf x hq,zero_add]

/-- Rows of zero weight do not move the weighted statistic. -/
theorem momentWStat_filter (rows : List MomentWRow) :
    momentWStat (rows.filter fun r => r.w ≠ 0) = momentWStat rows := by
  rw [momentWStat_eq_gram _ (rows.map (·.g)).toFinset (rows.filterMap (·.h)).toFinset
    (fun r hr => by simp; exact ⟨r,(List.mem_filter.mp hr).1,rfl⟩)
    (fun r hr h he => by simp; exact ⟨r,(List.mem_filter.mp hr).1,he⟩)]
  unfold momentWStat momentWGram momentWNum momentWBucket momentWMass momentWSelf
  have z (f : MomentWRow → Rat) (hf : ∀ r : MomentWRow, r.w = 0 → f r = 0) (p : MomentWRow → Bool) :
      (((rows.filter fun r => r.w ≠ 0).filter p).map f).sum = ((rows.filter p).map f).sum :=
    momentFilter_sum_zero _ p f (fun x hx => hf x (by simpa using hx)) rows
  apply Finset.sum_congr rfl
  intro g _
  rw [z (·.w) (fun r h => h),z (fun r => r.w^2*(r.a*r.b)) (fun r h => by simp [h])]
  congr 2
  apply Finset.sum_congr rfl
  intro h _
  rw [z (fun r => r.w*r.a) (fun r h => by simp [h]),z (fun r => r.w*r.b) (fun r h => by simp [h])]

end OpenDP
