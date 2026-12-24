module

public import OpenDP.Transformations.MomentWeightedMass

@[expose] public section

/-!
# Window samples as derived rows

A term on complete windows reads, at each current row, coordinates of other
rows of its series. It equals a term on raw rows of a derived table with one
row per input row, the same keys, and as values:

* coordinate 0: 1 when the row anchors a complete window, else 0;
* coordinate `1 + pair c h`: on a window row, with `h` zero or a lag, coordinate
  `c` of the row `h` steps back (0 if none); otherwise 0.

The flag joins each monomial (it is 0 or 1), mass counted over windows becomes
mass weighted by the flag, and mass counted over raw rows stays a row count
(`MomentStatTerm.derived?`, `MomentStatTerm.derived_value`).

A derived row reads only its own series. When some exclusive grouping lies in
the series columns, no unchanged row's window reads a changed row, so derived
tables of close tables are close under the same bounds
(`momentDerived_close`). Without one, the derived tables are close under the
row cap alone (`momentDerived_close_capped`) and under the total
`(1 + 2k)·T`, `k` the number of read offsets (`momentDerived_close_spread`). A term that sees only window
rows is bounded on them under per-group bounds lowered by the number of
distinct nonzero lags (`momentWindows_close`). When the time column has a
range `R`, a series holds at most `R` minus the largest lag windows, one per
time (`momentUnits_le_range`), and a grouping that is the series takes the
smaller of the two caps.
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
    its time, and each lag finds exactly one row, which agrees with `r` on the
    `agree` columns. -/
def momentWindowUnit (series : List Nat) (time : Nat) (lags : List Nat) (agree : List Nat) (X : MomentTermRows)
    (r : List Nat × (Nat → Rat)) : Bool :=
  (momentAtTime series time X r (momentRowTime time r)).length == 1 &&
    lags.all fun h => ((momentLagRow? series time X r h).map fun s =>
      momentGroupKey agree s.1 == momentGroupKey agree r.1).getD false

theorem momentAgree_isSome {α : Type} {o : Option α} {f : α → Bool} (h : (o.map f).getD false = true) :
    o.isSome = true := by
  cases o <;> simp_all

/-- The derived coordinate of coordinate `c` read `h` steps back. -/
def momentLagCoordinate (c h : Nat) : Nat := 1 + Nat.pair c h

/-- The derived row of `r` within `X`. -/
def momentDerivedRow (series : List Nat) (time : Nat) (lags : List Nat) (agree : List Nat) (X : MomentTermRows)
    (r : List Nat × (Nat → Rat)) : List Nat × (Nat → Rat) :=
  (r.1,fun k => if momentWindowUnit series time lags agree X r then
    (if k = 0 then 1 else
      let p := Nat.unpair (k-1)
      if p.2 = 0 ∨ p.2 ∈ lags then ((momentLagRow? series time X r p.2).map fun s => s.2 p.1).getD 0 else 0)
    else 0)

/-- The derived table. -/
def momentDerived (series : List Nat) (time : Nat) (lags : List Nat) (agree : List Nat) (X : MomentTermRows) : MomentTermRows :=
  X.map (momentDerivedRow series time lags agree X)

theorem momentDerivedRow_keys (series : List Nat) (time : Nat) (lags : List Nat) (agree : List Nat) (X : MomentTermRows)
    (r : List Nat × (Nat → Rat)) : (momentDerivedRow series time lags agree X r).1 = r.1 := rfl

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
theorem momentDerivedRow_congr (series : List Nat) (time : Nat) (lags : List Nat) (agree : List Nat) {X X' : MomentTermRows}
    (r : List Nat × (Nat → Rat)) (h : (momentSameSeries series X r).Perm (momentSameSeries series X' r)) :
    momentDerivedRow series time lags agree X r = momentDerivedRow series time lags agree X' r := by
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
  have hunit : momentWindowUnit series time lags agree X r = momentWindowUnit series time lags agree X' r := by
    unfold momentWindowUnit
    rw [(hat _).length_eq]
    simp only [hlag]
  unfold momentDerivedRow
  simp only [hunit,hlag]

theorem momentSameSeries_perm (series : List Nat) {X X' : MomentTermRows} (h : X.Perm X')
    (r : List Nat × (Nat → Rat)) : (momentSameSeries series X r).Perm (momentSameSeries series X' r) :=
  h.filter _

/-- Reordering the input reorders the derived table. -/
theorem momentDerived_perm (series : List Nat) (time : Nat) (lags : List Nat) (agree : List Nat) {X X' : MomentTermRows}
    (h : X.Perm X') : (momentDerived series time lags agree X).Perm (momentDerived series time lags agree X') := by
  unfold momentDerived
  have he : X.map (momentDerivedRow series time lags agree X) = X.map (momentDerivedRow series time lags agree X') :=
    List.map_congr_left fun r _ => momentDerivedRow_congr series time lags agree r (momentSameSeries_perm series h r)
  rw [he]
  exact h.map _

/-! ## Stability -/

/-- With an exclusive grouping in the series columns, derived tables of close
    tables are close under the same bounds. -/
theorem momentDerived_close (series : List Nat) (time : Nat) (lags : List Nat) (agree : List Nat) {X Y : MomentTermRows}
    {bs : List MomentBound} (hxy : MomentRowsClose X Y bs) (he : momentExclusive bs series = true) :
    MomentRowsClose (momentDerived series time lags agree X) (momentDerived series time lags agree Y) bs := by
  obtain ⟨c,a,b,hx,hy,hd,hex⟩ := hxy
  -- a changed row never shares a series with an unchanged row
  have hsep (u : MomentTermRows) (hu : ∀ s ∈ u, s ∈ a++b) (r : List Nat × (Nat → Rat)) (hr : r ∈ c) :
      momentSameSeries series (c ++ u) r = momentSameSeries series c r := by
    unfold momentSameSeries
    rw [List.filter_append,List.append_right_eq_self,List.filter_eq_nil_iff]
    intro s hs
    have := momentRowsExclusive_holds hex he s (hu s hs) r hr
    simpa using this
  let fa := momentDerivedRow series time lags agree (c ++ a)
  let fb := momentDerivedRow series time lags agree (c ++ b)
  have hc : c.map fa = c.map fb := List.map_congr_left fun r hr =>
    momentDerivedRow_congr series time lags agree r (by
      rw [hsep a (fun s h => List.mem_append_left _ h) r hr,hsep b (fun s h => List.mem_append_right _ h) r hr])
  have hkeys (u : MomentTermRows) (f : List Nat × (Nat → Rat) → List Nat × (Nat → Rat)) (hf : ∀ r, (f r).1 = r.1) :
      (MomentTermRows.keyed (u.map f)).map Prod.fst = (MomentTermRows.keyed u).map Prod.fst := by
    simp [MomentTermRows.keyed,Function.comp_def,hf]
  refine ⟨c.map fa,a.map fa,b.map fb,?_,?_,?_,?_⟩
  · refine (momentDerived_perm series time lags agree hx).trans ?_
    unfold momentDerived
    rw [List.map_append]
  · refine (momentDerived_perm series time lags agree hy).trans ?_
    unfold momentDerived
    rw [List.map_append,← hc]
  · refine momentBoundsHold_congr ?_ hd
    simp [MomentTermRows.keyed,Function.comp_def,fa,fb,momentDerivedRow_keys]
  · refine momentBoundsExclusive_congr ?_ ?_ hex
    · exact (hkeys c fa (fun r => rfl)).symm
    · simp [MomentTermRows.keyed,Function.comp_def,fa,fb,momentDerivedRow_keys]

/-- Without one, derived tables of tables of at most `cap` rows together are
    close under the row cap. -/
theorem momentDerived_close_capped (series : List Nat) (time : Nat) (lags : List Nat) (agree : List Nat) (X Y : MomentTermRows)
    {cap : Nat} (hcap : X.length + Y.length ≤ cap) :
    MomentRowsClose (momentDerived series time lags agree X) (momentDerived series time lags agree Y)
      [{lanes := [], perGroup := some cap}] := by
  refine ⟨[],momentDerived series time lags agree X,momentDerived series time lags agree Y,by simp,by simp,?_,?_⟩
  · intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    refine ⟨fun k hk r _ => ?_,fun k hk => by simp at hk⟩
    simp only [Option.mem_def,Option.some.injEq] at hk
    subst hk
    have : momentGroupCount [] (MomentTermRows.keyed (momentDerived series time lags agree X ++
        momentDerived series time lags agree Y)) r ≤ (MomentTermRows.keyed (momentDerived series time lags agree X ++
        momentDerived series time lags agree Y)).length := List.countP_le_length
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

variable (S : List Nat) (τ : Nat) (Λ : List Nat) (Ag : List Nat) (X : MomentTermRows)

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
    ((MomentTermSample.windows S τ Λ Ag).lag? (MomentTermData.ofRows X) i h).map (fun j => X[j]) =
      momentLagRow? S τ X X[i] h := by
  unfold MomentTermSample.lag? momentLagRow?
  split
  · rfl
  · change (if h ≤ momentRowTime τ X[i] then _ else none).map _ = _
    split
    · exact momentOnly_map S τ X i _
    · rfl

theorem momentUnit_eq (i : Fin X.length) :
    (MomentTermSample.windows S τ Λ Ag).unit (MomentTermData.ofRows X) i = momentWindowUnit S τ Λ Ag X X[i] := by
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
  have hlags : (Λ.all fun h => (((MomentTermSample.windows S τ Λ Ag).lag? d i h).map fun j =>
        d.series Ag j == d.series Ag i).getD false) =
      (Λ.all fun h => ((momentLagRow? S τ X X[i] h).map fun s =>
        momentGroupKey Ag s.1 == momentGroupKey Ag X[i].1).getD false) := by
    apply List.all_congr rfl
    intro h
    rw [← momentLag_map S τ Λ Ag X i h]
    cases (MomentTermSample.windows S τ Λ Ag).lag? d i h <;> rfl
  show (d.only? S τ i (d.keys τ i) == some i && Λ.all fun h => (((MomentTermSample.windows S τ Λ Ag).lag? d i h).map fun j =>
        d.series Ag j == d.series Ag i).getD false) = _
  unfold momentWindowUnit
  rw [honly,hlags]

end correspondence

/-- Move a factor onto its derived coordinate. -/
def momentShiftFactor (f : MomentFactor) : MomentFactor := ⟨momentLagCoordinate f.field f.offset,0⟩

/-- The window flag on the derived table. -/
def momentFlagFactor : MomentFactor := ⟨0,0⟩

def momentShiftMonomial (m : List MomentFactor) : List MomentFactor :=
  momentFlagFactor :: m.map momentShiftFactor

theorem momentDerived_product (S : List Nat) (τ : Nat) (Λ : List Nat) (Ag : List Nat) (X : MomentTermRows)
    (i : Fin X.length) (m : List MomentFactor) (hm : ∀ f ∈ m, f.offset = 0 ∨ f.offset ∈ Λ) :
    momentRowProduct (momentDerivedRow S τ Λ Ag X X[i]).2 (momentShiftMonomial m) =
      (if (MomentTermSample.windows S τ Λ Ag).unit (MomentTermData.ofRows X) i then 1 else 0) *
        (MomentTermSample.windows S τ Λ Ag).product (MomentTermData.ofRows X) i m := by
  unfold momentRowProduct momentShiftMonomial MomentTermSample.product
  simp only [List.map_cons,List.prod_cons,List.map_map]
  rw [momentUnit_eq]
  simp only [Fin.getElem_fin]
  by_cases hu : momentWindowUnit S τ Λ Ag X X[i.val] = true
  · simp only [momentFlagFactor,momentDerivedRow,hu,↓reduceIte,one_mul]
    apply congrArg List.prod
    apply List.map_congr_left
    intro f hf
    simp only [Function.comp,momentShiftFactor,momentLagCoordinate,↓reduceIte]
    have hne : 1 + Nat.pair f.field f.offset ≠ 0 := by omega
    simp only [hne,↓reduceIte,Nat.add_sub_cancel_left,Nat.unpair_pair,hm f hf]
    have := momentLag_map S τ Λ Ag X i f.offset
    simp only [Fin.getElem_fin] at this
    rw [← this]
    cases (MomentTermSample.windows S τ Λ Ag).lag? (MomentTermData.ofRows X) i f.offset <;> rfl
  · simp [momentFlagFactor,momentDerivedRow,hu]

/-- The raw-row term on the derived table, when every offset is zero or a lag
    and the mass is counted over raw rows (unweighted) or over the term's
    windows. A window mass is the flag; a weighted window mass is the derived
    weight column, which is zero off the windows. -/
def MomentStatTerm.derived? (t : MomentStatTerm) : Option MomentStatTerm :=
  match t.sample with
  | .rows => none
  | .windows _ _ Λ _ =>
    if ¬ (∀ f ∈ t.left ++ t.right, f.offset = 0 ∨ f.offset ∈ Λ) then none else
    let mass? : Option MomentTermMass :=
      match t.outer with
      | .singleton =>
        if t.mass.weight = none ∧ (t.mass.sample = .rows ∨ t.mass.sample = t.sample) then some ⟨.rows,none⟩ else none
      | .keys _ =>
        if t.mass = ⟨.rows,none⟩ then some ⟨.rows,none⟩
        else if t.mass = ⟨t.sample,none⟩ then some ⟨.rows,some 0⟩
        else match t.mass.weight with
          | some wf => if t.mass.sample = t.sample then some ⟨.rows,some (momentLagCoordinate wf 0)⟩ else none
          | none => none
    mass?.map fun m => ⟨.rows,t.outer,t.inner,momentShiftMonomial t.left,momentShiftMonomial t.right,m,t.coefficient⟩

/-- Rows of the input and of the derived table, by position. -/
def momentDerivedIndex (S : List Nat) (τ : Nat) (Λ : List Nat) (Ag : List Nat) (X : MomentTermRows) :
    Fin X.length ≃ Fin (momentDerived S τ Λ Ag X).length :=
  finCongr (by simp [momentDerived])

section value

variable (S : List Nat) (τ : Nat) (Λ : List Nat) (Ag : List Nat) (X : MomentTermRows)

theorem momentDerivedIndex_get (i : Fin X.length) :
    (momentDerived S τ Λ Ag X)[momentDerivedIndex S τ Λ Ag X i] = momentDerivedRow S τ Λ Ag X X[i] := by
  simp [momentDerived,momentDerivedIndex]
  rfl

theorem momentRows_unit {n : Nat} (d : MomentTermData n) (i : Fin n) : MomentTermSample.rows.unit d i = true := rfl

theorem momentDerived_group (g : MomentTermGroup) (i : Fin X.length) :
    g.at (MomentTermData.ofRows (momentDerived S τ Λ Ag X)) (momentDerivedIndex S τ Λ Ag X i) =
      g.at (MomentTermData.ofRows X) i := by
  cases g with
  | keys ls =>
    simp only [MomentTermGroup.at,MomentTermData.ofRows]
    apply List.map_congr_left
    intro l _
    change (momentDerived S τ Λ Ag X)[momentDerivedIndex S τ Λ Ag X i].1[l]?.getD 0 = _
    rw [momentDerivedIndex_get]
    rfl
  | singleton => simp [MomentTermGroup.at,momentDerivedIndex]

theorem momentDerived_rowProduct (i : Fin X.length) (m : List MomentFactor)
    (hm : ∀ f ∈ m, f.offset = 0 ∨ f.offset ∈ Λ) :
    MomentTermSample.rows.product (MomentTermData.ofRows (momentDerived S τ Λ Ag X)) (momentDerivedIndex S τ Λ Ag X i)
      (momentShiftMonomial m) =
      (if (MomentTermSample.windows S τ Λ Ag).unit (MomentTermData.ofRows X) i then 1 else 0) *
        (MomentTermSample.windows S τ Λ Ag).product (MomentTermData.ofRows X) i m := by
  rw [MomentTermSample.rows_product,← momentDerived_product S τ Λ Ag X i m hm]
  change momentRowProduct ((momentDerived S τ Λ Ag X)[momentDerivedIndex S τ Λ Ag X i]).2 _ = _
  rw [momentDerivedIndex_get]

theorem momentDerived_flag (i : Fin X.length) :
    (MomentTermData.ofRows (momentDerived S τ Λ Ag X)).values (momentDerivedIndex S τ Λ Ag X i) 0 =
      if (MomentTermSample.windows S τ Λ Ag).unit (MomentTermData.ofRows X) i then 1 else 0 := by
  change ((momentDerived S τ Λ Ag X)[momentDerivedIndex S τ Λ Ag X i]).2 0 = _
  rw [momentDerivedIndex_get,momentUnit_eq]
  simp [momentDerivedRow]

theorem momentDerived_weight (i : Fin X.length) (c : Nat) :
    (MomentTermData.ofRows (momentDerived S τ Λ Ag X)).values (momentDerivedIndex S τ Λ Ag X i) (momentLagCoordinate c 0) =
      if (MomentTermSample.windows S τ Λ Ag).unit (MomentTermData.ofRows X) i then
        (MomentTermData.ofRows X).values i c else 0 := by
  change ((momentDerived S τ Λ Ag X)[momentDerivedIndex S τ Λ Ag X i]).2 _ = _
  rw [momentDerivedIndex_get,momentUnit_eq]
  have hne : 1 + Nat.pair c 0 ≠ 0 := by omega
  simp [momentDerivedRow,momentLagCoordinate,momentLagRow?,MomentTermData.ofRows]

/-- The window term equals the derived term when the masses agree on window rows. -/
theorem momentDerived_value_core (g h : MomentTermGroup) (m m' : MomentTermMass) (l r : List MomentFactor)
    (hl : ∀ f ∈ l, f.offset = 0 ∨ f.offset ∈ Λ) (hr : ∀ f ∈ r, f.offset = 0 ∨ f.offset ∈ Λ)
    (hM : ∀ i : Fin X.length, (MomentTermSample.windows S τ Λ Ag).unit (MomentTermData.ofRows X) i = true →
      m'.at (MomentTermData.ofRows (momentDerived S τ Λ Ag X)) g (momentDerivedIndex S τ Λ Ag X i) =
        m.at (MomentTermData.ofRows X) g i) :
    momentTermValue (MomentTermData.ofRows X) (.windows S τ Λ Ag) g h m l r =
      momentTermValue (MomentTermData.ofRows (momentDerived S τ Λ Ag X)) .rows g h m'
        (momentShiftMonomial l) (momentShiftMonomial r) := by
  unfold momentTermValue
  refine Fintype.sum_equiv (momentDerivedIndex S τ Λ Ag X) _ _ (fun i => ?_)
  refine Fintype.sum_equiv (momentDerivedIndex S τ Λ Ag X) _ _ (fun j => ?_)
  simp only [momentRows_unit,true_and,momentDerived_group,momentDerived_rowProduct S τ Λ Ag X _ _ hl,
    momentDerived_rowProduct S τ Λ Ag X _ _ hr]
  by_cases hi : (MomentTermSample.windows S τ Λ Ag).unit (MomentTermData.ofRows X) i = true
  · by_cases hj : (MomentTermSample.windows S τ Λ Ag).unit (MomentTermData.ofRows X) j = true
    · simp only [hi,hj,true_and,ite_true,one_mul,hM i hi]
    · simp [hi,hj]
  · simp [hi]

end value

/-- **A window term is its derived term on the derived table.** -/
theorem MomentStatTerm.derived_value (t t' : MomentStatTerm) {S : List Nat} {τ : Nat} {Λ : List Nat} {Ag : List Nat}
    (hs : t.sample = .windows S τ Λ Ag) (h : t.derived? = some t') (X : MomentTermRows) :
    t.value (MomentTermData.ofRows X) = t'.value (MomentTermData.ofRows (momentDerived S τ Λ Ag X)) := by
  rcases t with ⟨s,g,hh,l,r,m,c⟩
  simp only at hs
  subst hs
  unfold MomentStatTerm.derived? at h
  dsimp only at h
  split at h
  · simp at h
  next hok =>
  simp only [not_not] at hok
  obtain ⟨m',hm',rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [MomentStatTerm.value]
  apply momentDerived_value_core S τ Λ Ag X _ _ _ _ _ _ (fun f hf => hok f (List.mem_append_left _ hf))
    (fun f hf => hok f (List.mem_append_right _ hf))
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
      refine Fintype.sum_equiv (momentDerivedIndex S τ Λ Ag X) _ _ (fun j => ?_)
      simp [momentRows_unit,momentDerived_group,MomentTermMass.weightAt]
    · split at hm'
      · next hw =>
        cases hm'
        subst hw
        unfold MomentTermMass.at
        symm
        refine Fintype.sum_equiv (momentDerivedIndex S τ Λ Ag X) _ _ (fun j => ?_)
        simp only [momentRows_unit,true_and,momentDerived_group,MomentTermMass.weightAt,Option.elim,
          momentDerived_flag]
        by_cases hj : (MomentTermSample.windows S τ Λ Ag).unit (MomentTermData.ofRows X) j = true <;> simp [hj]
      · split at hm'
        · next wf hw =>
          split at hm'
          · next hsm =>
            cases hm'
            unfold MomentTermMass.at
            symm
            refine Fintype.sum_equiv (momentDerivedIndex S τ Λ Ag X) _ _ (fun j => ?_)
            simp only [momentRows_unit,true_and,momentDerived_group,MomentTermMass.weightAt,Option.elim,
              momentDerived_weight,hsm,hw]
            by_cases hj : (MomentTermSample.windows S τ Λ Ag).unit (MomentTermData.ofRows X) j = true <;> simp [hj]
          · simp at hm'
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

theorem momentDerived_bound (S : List Nat) (τ : Nat) (Λ : List Nat) (Ag : List Nat) (X : MomentTermRows) (B : Nat → Rat)
    (hB : ∀ j, 0 ≤ B j) (hv : ∀ row ∈ X, ∀ j, |row.2 j| ≤ B j) :
    ∀ row ∈ momentDerived S τ Λ Ag X, ∀ k, |row.2 k| ≤ momentDerivedBound B k := by
  intro row hrow k
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hrow
  have h0 := momentDerivedBound_nonneg B hB k
  unfold momentDerivedBound at h0 ⊢
  simp only [momentDerivedRow]
  by_cases hu : momentWindowUnit S τ Λ Ag X r = true
  · simp only [hu,ite_true]
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk,ite_false]
      split
      · generalize hl : momentLagRow? S τ X r (Nat.unpair (k-1)).2 = o
        cases o with
        | none => simpa using hB _
        | some s =>
          simp only [Option.map_some,Option.getD_some]
          rcases momentLagRow_mem S τ hl with rfl | hs
          · exact hv _ hr _
          · exact hv s hs _
      · simpa using hB _
  · simp only [hu]
    simpa using h0

theorem momentDerived_flag_nonneg (S : List Nat) (τ : Nat) (Λ : List Nat) (Ag : List Nat) (X : MomentTermRows) :
    ∀ row ∈ momentDerived S τ Λ Ag X, 0 ≤ row.2 0 := by
  intro row hrow
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hrow
  simp only [momentDerivedRow]
  split <;> simp

theorem momentDerived_weight_nonneg (S : List Nat) (τ : Nat) (Λ : List Nat) (Ag : List Nat) (X : MomentTermRows)
    (c : Nat) (h : ∀ r ∈ X, 0 ≤ r.2 c) : ∀ row ∈ momentDerived S τ Λ Ag X, 0 ≤ row.2 (momentLagCoordinate c 0) := by
  intro row hrow
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hrow
  simp only [momentDerivedRow,momentLagCoordinate]
  split
  · simp [momentLagRow?,h r hr]
  · simp

/-! ## Windows only

A term whose every monomial carries the flag, and whose mass is the flag or
which has an outer singleton, sees only rows that anchor a window. A series of
`n` rows anchors at most `n - ℓ` windows, `ℓ` the number of distinct nonzero
lags: the earliest window's lagged rows are earlier, so they anchor none. With
an exclusive grouping in the series, every changed group of a grouping inside
the series is whole series, so its bound drops by `ℓ` on the window rows. -/

/-- Rows of the derived table that anchor a window. -/
def momentWindows (S : List Nat) (τ : Nat) (Λ : List Nat) (Ag : List Nat) (X : MomentTermRows) : MomentTermRows :=
  (momentDerived S τ Λ Ag X).filter fun r => r.2 0 ≠ 0

/-- The number of distinct nonzero lags. -/
def momentLagCount (Λ : List Nat) : Nat := (Λ.filter (· ≠ 0)).dedup.length

/-- The largest lag. -/
def momentMaxLag (Λ : List Nat) : Nat := Λ.foldr max 0

theorem momentMaxLag_le {Λ : List Nat} {n : Nat} (h : ∀ x ∈ Λ, x ≤ n) : momentMaxLag Λ ≤ n := by
  induction Λ with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [momentMaxLag,List.foldr_cons] at ih ⊢
    exact max_le (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The window bound of a changed group whose rows number `k`: each side's
    units leave room for `ℓ` earlier rows, and with `C` some, a group that is
    one series has at most `C` units on each side. -/
def momentLowerCount (ℓ : Nat) (C : Option Nat) (k : Nat) : Nat :=
  match C with
  | none => k - ℓ
  | some C => max (min (k - ℓ) C) (min (k - 2*ℓ) (2*C))

/-- Lower the per-group bound of each grouping inside the series: by `ℓ`,
    and to the per-series window cap `C` when the grouping is the series. -/
def momentLowered (bs : List MomentBound) (S : List Nat) (ℓ : Nat) (C : Option Nat := none) : List MomentBound :=
  bs.map fun q => if q.lanes ⊆ S then
    {q with perGroup := q.perGroup.map (momentLowerCount ℓ (if S ⊆ q.lanes then C else none))} else q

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
theorem momentUnits_le (S : List Nat) (τ : Nat) (Λ : List Nat) (Ag : List Nat) (X A : MomentTermRows)
    (hcl : ∀ r ∈ A, ∀ s ∈ X, momentGroupKey S s.1 = momentGroupKey S r.1 → s ∈ A)
    (hpos : 0 < A.countP (momentWindowUnit S τ Λ Ag X)) :
    A.countP (momentWindowUnit S τ Λ Ag X) + momentLagCount Λ ≤ A.length := by
  classical
  let P := momentWindowUnit S τ Λ Ag X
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
    exact momentAgree_isSome (hunit.2 h this)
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

/-- Units of one series, with every time below `R`, number at most `R`
    minus the largest lag: one per time, from the largest lag on. -/
theorem momentUnits_le_range (S : List Nat) (τ : Nat) (Λ : List Nat) (Ag : List Nat) (X A : MomentTermRows)
    (hsub : A.Sublist X) (hser : ∀ r ∈ A, ∀ s ∈ A, momentGroupKey S s.1 = momentGroupKey S r.1)
    (R : Nat) (htime : ∀ r ∈ X, momentRowTime τ r < R) :
    A.countP (momentWindowUnit S τ Λ Ag X) ≤ R - momentMaxLag Λ := by
  classical
  let P := momentWindowUnit S τ Λ Ag X
  let U := A.filter P
  let T := U.map (momentRowTime τ)
  have hcount (t : Nat) : T.count t ≤ 1 := by
    rw [List.count_eq_countP,List.countP_map]
    by_cases hex : ∃ r ∈ U, momentRowTime τ r = t
    · obtain ⟨r,hrU,hrt⟩ := hex
      obtain ⟨hrA,hrP⟩ := List.mem_filter.mp hrU
      have hone := hrP
      simp only [P,momentWindowUnit,Bool.and_eq_true,beq_iff_eq] at hone
      have hle1 : U.countP (fun s => momentRowTime τ s == t) ≤ A.countP (fun s => momentRowTime τ s == t) := by
        simp only [U,List.countP_filter]
        exact List.countP_mono_left fun x _ h => by simp_all
      have hAeq : A.filter (fun s => momentRowTime τ s == t) =
          A.filter (fun s => momentGroupKey S s.1 == momentGroupKey S r.1 && momentRowTime τ s == t) := by
        apply List.filter_congr
        intro s hs
        simp [hser r hrA s hs]
      have hsl := (hsub.filter (fun s => momentGroupKey S s.1 == momentGroupKey S r.1 && momentRowTime τ s == t))
      have hlen : (momentAtTime S τ X r t).length = 1 := by rw [← hrt]; exact hone.1
      unfold momentAtTime at hlen
      have := hsl.length_le
      rw [← hAeq,hlen,← List.countP_eq_length_filter] at this
      simp only [Function.comp_def]
      omega
    · have : U.countP (fun s => momentRowTime τ s == t) = 0 := by
        rw [List.countP_eq_zero]
        intro s hs h
        exact hex ⟨s,hs,by simpa using h⟩
      simp only [Function.comp_def]
      omega
  have hnd : T.Nodup := List.nodup_iff_count_le_one.mpr hcount
  have hT : T ⊆ List.range' (momentMaxLag Λ) (R - momentMaxLag Λ) := by
    intro t ht
    obtain ⟨r,hrU,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hrA,hrP⟩ := List.mem_filter.mp hrU
    have hlt := htime r (hsub.subset hrA)
    have hge : momentMaxLag Λ ≤ momentRowTime τ r := by
      apply momentMaxLag_le
      intro h hh
      have hunit := hrP
      simp only [P,momentWindowUnit,Bool.and_eq_true,List.all_eq_true] at hunit
      have hs := hunit.2 h hh
      by_cases h0 : h = 0
      · omega
      · unfold momentLagRow? at hs
        simp only [h0,↓reduceIte] at hs
        split at hs
        · assumption
        · simp at hs
    rw [List.mem_range'_1]
    omega
  have hle := (List.Nodup.subperm hnd hT).length_le
  rw [List.length_range',List.length_map] at hle
  rw [List.countP_eq_length_filter]
  exact hle

theorem momentWindows_flag (S : List Nat) (τ : Nat) (Λ : List Nat) (Ag : List Nat) (X : MomentTermRows) :
    momentWindows S τ Λ Ag X = (X.filter (momentWindowUnit S τ Λ Ag X)).map (momentDerivedRow S τ Λ Ag X) := by
  unfold momentWindows momentDerived
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro r _
  simp only [Function.comp_apply,momentDerivedRow]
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
theorem momentWindows_close (S : List Nat) (τ : Nat) (Λ : List Nat) (Ag : List Nat) {X Y : MomentTermRows}
    {bs : List MomentBound} (hxy : MomentRowsClose X Y bs) (he : momentExclusive bs S = true)
    (R : Option Nat) (hR : ∀ R0 ∈ R, ∀ r ∈ X ++ Y, momentRowTime τ r < R0) :
    MomentRowsClose (momentWindows S τ Λ Ag X) (momentWindows S τ Λ Ag Y)
      (momentLowered bs S (momentLagCount Λ) (R.map (· - momentMaxLag Λ))) := by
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
  let ua := momentWindowUnit S τ Λ Ag (c ++ a)
  let ub := momentWindowUnit S τ Λ Ag (c ++ b)
  let fa := momentDerivedRow S τ Λ Ag (c ++ a)
  let fb := momentDerivedRow S τ Λ Ag (c ++ b)
  have hcongr (r : List Nat × (Nat → Rat)) (hr : r ∈ c) : fa r = fb r ∧ ua r = ub r := by
    have hp : (momentSameSeries S (c ++ a) r).Perm (momentSameSeries S (c ++ b) r) := by
      rw [hsame a (fun s h => List.mem_append_left _ h) r hr,hsame b (fun s h => List.mem_append_right _ h) r hr]
    refine ⟨momentDerivedRow_congr S τ Λ Ag r hp,?_⟩
    have := congrArg (fun z => z.2 0) (momentDerivedRow_congr S τ Λ Ag r hp)
    simp only [momentDerivedRow,↓reduceIte] at this
    simp only [ua,ub]
    cases h1 : momentWindowUnit S τ Λ Ag (c ++ a) r <;> cases h2 : momentWindowUnit S τ Λ Ag (c ++ b) r <;>
      simp_all
  have hwin (Z : MomentTermRows) (u : MomentTermRows) (hZ : Z.Perm (c ++ u)) :
      (momentWindows S τ Λ Ag Z).Perm
        ((c.filter (momentWindowUnit S τ Λ Ag (c ++ u))).map (momentDerivedRow S τ Λ Ag (c ++ u)) ++
          (u.filter (momentWindowUnit S τ Λ Ag (c ++ u))).map (momentDerivedRow S τ Λ Ag (c ++ u))) := by
    have h1 := (momentDerived_perm S τ Λ Ag hZ).filter (fun r => decide (r.2 0 ≠ 0))
    have h2 : momentWindows S τ Λ Ag (c ++ u) = _ := momentWindows_flag S τ Λ Ag (c ++ u)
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
    have hl0 : (if q.lanes ⊆ S then {q with perGroup := q.perGroup.map (momentLowerCount (momentLagCount Λ) (if S ⊆ q.lanes then R.map (· - momentMaxLag Λ) else none))} else q).lanes =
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
          momentUnits_le S τ Λ Ag (c ++ a) Aκ hA h0
        have kb (h0 : 0 < Bκ.countP ub) : Bκ.countP ub + momentLagCount Λ ≤ Bκ.length :=
          momentUnits_le S τ Λ Ag (c ++ b) Bκ hB h0
        change Aκ.length + Bκ.length ≤ k0 at hb
        change Aκ.countP ua ≤ Aκ.length at la
        change Bκ.countP ub ≤ Bκ.length at lb
        change Aκ.countP ua + Bκ.countP ub ≤ momentLowerCount (momentLagCount Λ)
          (if S ⊆ q.lanes then R.map (· - momentMaxLag Λ) else none) k0
        have hplain : Aκ.countP ua + Bκ.countP ub ≤ k0 - momentLagCount Λ := by
          rcases Nat.eq_zero_or_pos (Aκ.countP ua) with h0 | h0 <;>
            rcases Nat.eq_zero_or_pos (Bκ.countP ub) with h0' | h0'
          · omega
          · have := kb h0'; omega
          · have := ka h0; omega
          · have := ka h0; omega
        split
        · next hS =>
          cases hRo : R with
          | none => simpa [momentLowerCount] using hplain
          | some R0 =>
            simp only [Option.map_some,momentLowerCount]
            have hX := hR R0 (by simp [hRo])
            have hser (u : MomentTermRows) : ∀ r1 ∈ u.filter (fun r' => decide (momentGroupKey q.lanes r'.1 = momentGroupKey q.lanes r.1)),
                ∀ s1 ∈ u.filter (fun r' => decide (momentGroupKey q.lanes r'.1 = momentGroupKey q.lanes r.1)),
                momentGroupKey S s1.1 = momentGroupKey S r1.1 := by
              intro r1 h1 s1 h2
              have e1 := of_decide_eq_true (List.mem_filter.mp h1).2
              have e2 := of_decide_eq_true (List.mem_filter.mp h2).2
              exact momentGroupKey_sub hS (e2.trans e1.symm)
            have ca := momentUnits_le_range S τ Λ Ag (c ++ a) Aκ
              ((List.filter_sublist).trans (List.sublist_append_right c a)) (hser a) R0
              (fun r1 h1 => hX r1 (List.mem_append_left _ (hx.symm.subset h1)))
            have cb := momentUnits_le_range S τ Λ Ag (c ++ b) Bκ
              ((List.filter_sublist).trans (List.sublist_append_right c b)) (hser b) R0
              (fun r1 h1 => hX r1 (List.mem_append_right _ (hy.symm.subset h1)))
            change Aκ.countP ua ≤ R0 - momentMaxLag Λ at ca
            change Bκ.countP ub ≤ R0 - momentMaxLag Λ at cb
            rcases Nat.eq_zero_or_pos (Aκ.countP ua) with h0 | h0 <;>
              rcases Nat.eq_zero_or_pos (Bκ.countP ub) with h0' | h0'
            · omega
            · have := kb h0'
              exact le_trans (le_min (by omega) (by omega)) (le_max_left _ _)
            · have := ka h0
              exact le_trans (le_min (by omega) (by omega)) (le_max_left _ _)
            · have := ka h0
              have := kb h0'
              exact le_trans (le_min (by omega) (by omega)) (le_max_right _ _)
        · simpa [momentLowerCount] using hplain
      · have hb := hh.1 k hk r hr'
        unfold momentGroupCount at hb
        rw [hfull] at hb
        have la := hle a ua (momentGroupKey q.lanes r.1)
        have lb := hle b ub (momentGroupKey q.lanes r.1)
        omega
    · have hg : (if q.lanes ⊆ S then {q with perGroup := q.perGroup.map (momentLowerCount (momentLagCount Λ) (if S ⊆ q.lanes then R.map (· - momentMaxLag Λ) else none))} else q).groups =
          q.groups := by split <;> rfl
      have hl : (if q.lanes ⊆ S then {q with perGroup := q.perGroup.map (momentLowerCount (momentLagCount Λ) (if S ⊆ q.lanes then R.map (· - momentMaxLag Λ) else none))} else q).lanes =
          q.lanes := by split <;> rfl
      rw [hg] at hk
      rw [hl]
      exact (momentGroupsTouched_mono q.lanes hsubl).trans (hh.2 k hk)
  · intro q' hq' hqe r hr s hs
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hq'
    have hl : (if q.lanes ⊆ S then {q with perGroup := q.perGroup.map (momentLowerCount (momentLagCount Λ) (if S ⊆ q.lanes then R.map (· - momentMaxLag Λ) else none))} else q).lanes =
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

/-! ## Without an exclusive grouping in the series

A changed row moves at most the derived rows that read its series at its time
or one lag later: per offset in `0 :: Λ`, the one row there when it is alone
(a row with a neighbour at its time anchors no window and derives zeros). So
`n` changed rows move at most `n·(1 + 2·k)` derived rows, `k` the number of
read offsets. -/

/-- The offsets a window row reads: its own and each lag. -/
def momentReadCount (Λ : List Nat) : Nat := (0 :: Λ).dedup.length

/-- A derived row is fixed by the rows of its series at the times it reads. -/
theorem momentDerivedRow_local (S : List Nat) (τ : Nat) (Λ : List Nat) (Ag : List Nat) {X X' : MomentTermRows}
    (r : List Nat × (Nat → Rat))
    (hat : ∀ h, (h = 0 ∨ h ∈ Λ) → h ≤ momentRowTime τ r →
      momentAtTime S τ X r (momentRowTime τ r - h) = momentAtTime S τ X' r (momentRowTime τ r - h)) :
    momentDerivedRow S τ Λ Ag X r = momentDerivedRow S τ Λ Ag X' r := by
  have hlag (h : Nat) (hh : h = 0 ∨ h ∈ Λ) : momentLagRow? S τ X r h = momentLagRow? S τ X' r h := by
    unfold momentLagRow?
    split
    · rfl
    · split
      · next hle => unfold momentOnlyRow?; rw [hat h hh hle]
      · rfl
  have hunit : momentWindowUnit S τ Λ Ag X r = momentWindowUnit S τ Λ Ag X' r := by
    unfold momentWindowUnit
    have h0 := hat 0 (Or.inl rfl) (Nat.zero_le _)
    simp only [Nat.sub_zero] at h0
    rw [h0]
    congr 1
    rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    exact ⟨fun H h hm => by rw [← hlag h (Or.inr hm)]; exact H h hm,
      fun H h hm => by rw [hlag h (Or.inr hm)]; exact H h hm⟩
  unfold momentDerivedRow
  rw [hunit]
  congr 1
  funext k
  split
  · split
    · rfl
    · dsimp only
      split
      · next hh => rw [hlag _ hh]
      · rfl
  · rfl

/-- `Σ_i` over a list of counts at most 1 is at most its length. -/
theorem momentSum_le_length {β : Type} (I : List β) (f : β → Nat) (hf : ∀ i ∈ I, f i ≤ 1) :
    (I.map f).sum ≤ I.length := by
  induction I with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have := hf i (by simp)
    have := ih (fun j hj => hf j (by simp [hj]))
    omega

theorem momentCountP_cover {α β : Type} (p : α → Bool) (q : β → α → Bool) (I : List β) (l : List α)
    (h : ∀ x ∈ l, p x = true → ∃ i ∈ I, q i x = true) :
    l.countP p ≤ (I.map fun i => l.countP (q i)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => h y (by simp [hy]))
    simp only [List.countP_cons]
    have hsplit : (I.map fun i => xs.countP (q i) + (if q i x = true then 1 else 0)).sum =
        (I.map fun i => xs.countP (q i)).sum + (I.map fun i => if q i x = true then 1 else 0).sum := by
      rw [← List.sum_map_add]
    rw [hsplit]
    have hx : (if p x = true then 1 else 0) ≤ (I.map fun i => if q i x = true then 1 else 0).sum := by
      split
      · next hp =>
        obtain ⟨i,hi,hq⟩ := h x (by simp) hp
        have := List.single_le_sum (l := I.map fun i => if q i x = true then 1 else 0)
          (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
        simp only [hq,↓reduceIte] at this
        exact this
      · exact Nat.zero_le _
    omega

/-- Without an exclusive grouping in the series, derived tables of close
    tables are close under the total `(1 + 2·k)·T`. -/
theorem momentDerived_close_spread (S : List Nat) (τ : Nat) (Λ : List Nat) (Ag : List Nat) {X Y : MomentTermRows}
    {bs : List MomentBound} (hxy : MomentRowsClose X Y bs) {T : Nat} (hT : momentTotal? bs = some T) :
    MomentRowsClose (momentDerived S τ Λ Ag X) (momentDerived S τ Λ Ag Y)
      [{lanes := [], perGroup := some ((1 + 2*momentReadCount Λ)*T)}] := by
  obtain ⟨c,a,b,hx,hy,hd,_⟩ := hxy
  have hAT : a.length + b.length ≤ T := by exact_mod_cast MomentRowsClose.total_le hd hT
  let A := a ++ b
  let H := (0 :: Λ).dedup
  let key (r : List Nat × (Nat → Rat)) := momentGroupKey S r.1
  let tm (r : List Nat × (Nat → Rat)) := momentRowTime τ r
  let P (u : List Nat × (Nat → Rat)) (h : Nat) (r : List Nat × (Nat → Rat)) : Bool :=
    key u == key r && tm r == tm u + h
  let near (r : List Nat × (Nat → Rat)) : Bool := A.any fun u => H.any fun h => P u h r
  let same (r s : List Nat × (Nat → Rat)) : Bool := key s == key r && tm s == tm r
  let uniq (r : List Nat × (Nat → Rat)) : Bool := c.countP (same r) == 1
  let chg (r : List Nat × (Nat → Rat)) : Bool := near r && uniq r
  let fa := momentDerivedRow S τ Λ Ag (c ++ a)
  let fb := momentDerivedRow S τ Λ Ag (c ++ b)
  -- rows of the changed part at a time in a series
  have hatc (u : MomentTermRows) (hu : ∀ s ∈ u, s ∈ A) (r : List Nat × (Nat → Rat)) (h : Nat)
      (hn : near r = false) (hh : h = 0 ∨ h ∈ Λ) (hle : h ≤ tm r) :
      momentAtTime S τ (c ++ u) r (tm r - h) = momentAtTime S τ c r (tm r - h) := by
    unfold momentAtTime
    rw [List.filter_append,List.append_right_eq_self,List.filter_eq_nil_iff]
    intro s hs hp
    simp only [Bool.and_eq_true,beq_iff_eq] at hp
    have hH : h ∈ H := List.mem_dedup.mpr (by rcases hh with rfl | hh <;> simp_all)
    have : near r = true := List.any_eq_true.mpr ⟨s,hu s hs,List.any_eq_true.mpr ⟨h,hH,by
      simp only [P,key,tm,Bool.and_eq_true,beq_iff_eq]
      exact ⟨hp.1,by have := hp.2; simp only [tm] at this hle ⊢; omega⟩⟩⟩
    rw [hn] at this
    cases this
  -- a row with a neighbour at its time derives zeros
  have hdup (u : MomentTermRows) (r : List Nat × (Nat → Rat)) (hu : uniq r = false) (hr : r ∈ c) :
      momentDerivedRow S τ Λ Ag (c ++ u) r = (r.1,fun _ => 0) := by
    have hpos : 0 < c.countP (same r) := List.countP_pos_iff.mpr ⟨r,hr,by simp [same]⟩
    have h2 : 2 ≤ c.countP (same r) := by
      simp only [uniq,beq_eq_false_iff_ne] at hu
      omega
    have hlen : 2 ≤ (momentAtTime S τ (c ++ u) r (momentRowTime τ r)).length := by
      unfold momentAtTime
      rw [← List.countP_eq_length_filter,List.countP_append]
      have : c.countP (same r) = c.countP (fun s => momentGroupKey S s.1 == momentGroupKey S r.1 &&
          momentRowTime τ s == momentRowTime τ r) := rfl
      omega
    have hnu : momentWindowUnit S τ Λ Ag (c ++ u) r = false := by
      unfold momentWindowUnit
      simp only [Bool.and_eq_false_iff]
      left
      simp only [beq_eq_false_iff_ne]
      omega
    unfold momentDerivedRow
    simp [hnu]
  have hfix (r : List Nat × (Nat → Rat)) (hr : r ∈ c) (hc : chg r = false) : fa r = fb r := by
    simp only [chg,Bool.and_eq_false_iff] at hc
    rcases hc with hn | hu
    · exact momentDerivedRow_local S τ Λ Ag r fun h hh hle => by
        rw [hatc a (fun s h => List.mem_append_left _ h) r h hn hh hle,
          hatc b (fun s h => List.mem_append_right _ h) r h hn hh hle]
    · simp only [fa,fb]
      rw [hdup a r hu hr,hdup b r hu hr]
  -- at most one changed unchanged-row per changed row and offset
  have hone (u : List Nat × (Nat → Rat)) (h : Nat) : c.countP (fun r => P u h r && uniq r) ≤ 1 := by
    by_contra hc
    have hpos : 0 < c.countP (fun r => P u h r && uniq r) := by omega
    obtain ⟨r1,hr1,hq1⟩ := List.countP_pos_iff.mp hpos
    simp only [Bool.and_eq_true] at hq1
    have hmono : c.countP (fun r => P u h r && uniq r) ≤ c.countP (same r1) := by
      apply List.countP_mono_left
      intro r _ hq
      simp only [P,same,key,tm,Bool.and_eq_true,beq_iff_eq] at hq hq1 ⊢
      exact ⟨hq.1.1.symm.trans hq1.1.1,hq.1.2.trans hq1.1.2.symm⟩
    have := hq1.2
    simp only [uniq,beq_iff_eq] at this
    omega
  let I := A.flatMap fun u => H.map fun h => (u,h)
  have hI : I.length = A.length * H.length := by
    simp only [I,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate,smul_eq_mul]
  have hchg : c.countP chg ≤ A.length * H.length := by
    have hcov := momentCountP_cover chg (fun (i : (List Nat × (Nat → Rat)) × Nat) r => P i.1 i.2 r && uniq r) I c
      (fun r _ hr => by
        simp only [chg,near,Bool.and_eq_true,List.any_eq_true] at hr
        obtain ⟨⟨u,hu,h,hh,hp⟩,hq⟩ := hr
        exact ⟨(u,h),List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨h,hh,rfl⟩⟩,by simp [hp,hq]⟩)
    have := momentSum_le_length I _ (fun i _ => hone i.1 i.2)
    omega
  have hpc : c.Perm (c.filter (fun r => !chg r) ++ c.filter chg) :=
    (List.filter_append_perm chg c).symm.trans List.perm_append_comm
  have hside (u : MomentTermRows) (f : List Nat × (Nat → Rat) → List Nat × (Nat → Rat))
      (hf : momentDerived S τ Λ Ag (c ++ u) = (c ++ u).map f) (Z : MomentTermRows) (hZ : Z.Perm (c ++ u)) :
      (momentDerived S τ Λ Ag Z).Perm ((c.filter fun r => !chg r).map f ++ (u.map f ++ (c.filter chg).map f)) := by
    refine (momentDerived_perm S τ Λ Ag hZ).trans ?_
    rw [hf,List.map_append]
    have h1 := hpc.map f
    rw [List.map_append] at h1
    refine (h1.append_right _).trans ?_
    rw [List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  have hnc : (c.filter fun r => !chg r).map fa = (c.filter fun r => !chg r).map fb :=
    List.map_congr_left fun r hr => by
      obtain ⟨hrc,hrn⟩ := List.mem_filter.mp hr
      exact hfix r hrc (by simpa using hrn)
  refine ⟨(c.filter fun r => !chg r).map fa,a.map fa ++ (c.filter chg).map fa,
    b.map fb ++ (c.filter chg).map fb,hside a fa rfl X hx,?_,?_,?_⟩
  · rw [hnc]; exact hside b fb rfl Y hy
  · intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    refine ⟨fun k hk r _ => ?_,fun k hk => by simp at hk⟩
    simp only [Option.mem_def,Option.some.injEq] at hk
    subst hk
    have hcnt := List.countP_le_length (p := fun s => decide (momentGroupKey [] s.1 = momentGroupKey [] r.1))
      (l := MomentTermRows.keyed ((a.map fa ++ (c.filter chg).map fa) ++ (b.map fb ++ (c.filter chg).map fb)))
    change momentGroupCount [] _ r ≤ _
    unfold momentGroupCount
    refine hcnt.trans ?_
    simp only [MomentTermRows.keyed,List.length_map,List.length_append,← List.countP_eq_length_filter]
    have hA : A.length = a.length + b.length := List.length_append
    have hHc : H.length = momentReadCount Λ := rfl
    rw [hA,hHc] at hchg
    have hm : (a.length + b.length) * (1 + 2*momentReadCount Λ) ≤ (1 + 2*momentReadCount Λ)*T := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hAT
    have he : (a.length + b.length) * (1 + 2*momentReadCount Λ) =
        (a.length + b.length) + 2*((a.length + b.length)*momentReadCount Λ) := by ring
    omega
  · intro q hq hqe
    rw [List.mem_singleton] at hq
    subst hq
    simp at hqe

end OpenDP
