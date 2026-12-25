module

public import OpenDP.Transformations.MomentOneHot
import FloatLib.Floats.Formats.IEEE754.Native.Model
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.LeanModel.Compare
import all Init.Data.FloatArray.Basic

@[expose] public section

/-!
# One compiler for statistic terms on the moment table

MOMENT_MODEL_DESIGN.md, "One compiler with bound certificates", stage 3 step 2.

* **Normalize.** Each requested term is replaced by the representative term
  of its normalized atom (`MomentStatTerm.representative`): a row moment has an
  outer singleton, a diagonal an inner singleton.
* **Eliminate.** The generic exact elimination proposes a physical basis and
  `certifyMomentSymbolicView?` checks every requested statistic against it,
  for every interpretation of the atoms.
* **Allocate.** Optional public gains scale the physical coordinates and
  inverse-scale the decoder (`MomentTermAllocation`).
* **Bound.** The squared radius of the physical vector between tables close
  under a bounds set is the sum of squared request radii, each the
  coefficient-weighted sum of the per-term radii of `MomentStatTerm.close_le`.
  The map is a function of the bounds set. Every set is completed by the row
  cap (`momentCapped`), so a total always exists.

Terms read the coordinates of one row map (`MomentBatchRowMap`: clipping,
factor expansion, derived fields) applied to each row; keys pass through
unchanged, so closeness of tables is closeness of mapped rows.

The executor reads the occupied-key Grams the bounds are proved on. Only raw
rows with unweighted raw-row mass are compiled; other terms are refused.
-/

namespace OpenDP

open scoped BigOperators

set_option warningAsError true


/-! ## The checked layout -/

/-- A requested statistic as a combination of physical coordinates, checked
    for every row count, key assignment and value. -/
structure CertifiedMomentStatView (physical : Array MomentStatRequest) (logical : MomentStatRequest) where
  weights : List (Fin physical.size × Rat)
  sound {n : Nat} (d : MomentTermData n) :
    logical.value d = (weights.map (fun w => w.2*physical[w.1.val].value d)).sum

def certifyMomentStatView? (physical : Array MomentStatRequest) (logical : MomentStatRequest)
    (weights : List (Nat × Rat)) : Option (CertifiedMomentStatView physical logical) := do
  let ws ← certifyMomentSymbolicView? physical logical MomentStatRequest.terms weights
  return ⟨ws.val,fun d => by
    simpa only [MomentStatRequest.terms_sound,one_mul] using ws.property (fun a => a.value d)⟩

attribute [local instance] lexOrd

/-- Prefer shorter requests; break ties by the printed request. -/
def momentStatOrderKey (r : MomentStatRequest) : Nat × String := (r.length,toString (repr r))

/-- Search only: the layout below checks every view it returns. -/
def proposeMomentStatViews (logical : Array MomentStatRequest) (seed : Array MomentStatRequest := #[]) :
    Array MomentStatRequest × Array (List (Nat × Rat)) :=
  proposeMomentLinearViews (logical.map (List.map MomentStatTerm.representative))
    momentStatOrderKey (fun r => r.terms 1) (seed.map (List.map MomentStatTerm.representative))

structure CertifiedMomentStatLayout (logical : Array MomentStatRequest) where
  physical : Array MomentStatRequest
  views (i : Fin logical.size) : CertifiedMomentStatView physical logical[i.val]

/-- Every requested statistic is checked against the chosen (and optionally
    scaled) physical coordinates. -/
def compileMomentStatViews? (logical : Array MomentStatRequest)
    (allocation : Option MomentTermAllocation := none) (seed : Array MomentStatRequest := #[]) :
    Option (CertifiedMomentStatLayout logical) := do
  let (physical,rows) := proposeMomentStatViews logical seed
  let (physical,rows) ← allocation.elim (some (physical,rows)) fun a => do
    let gs ← a.gains? physical.size rows
    pure (physical.mapIdx (fun i p => p.map fun t => {t with coefficient := gs[i]!*t.coefficient}),
      rows.map (fun r => r.map fun (i,q) => (i,q/gs[i]!)))
  let check (i : Fin logical.size) := certifyMomentStatView? physical logical[i.val] (rows[i.val]?.getD [])
  if h : ∀ i, (check i).isSome then
    return ⟨physical,fun i => (check i).get (h i)⟩
  else none

/-! ## Radii -/

/-- A bound on a monomial from bounds on the coordinates it reads. -/
def momentFactorMagnitude (B : Nat → Rat) (m : List MomentFactor) : Rat :=
  (m.map fun f => B f.field).prod

theorem momentFactorMagnitude_nonneg (B : Nat → Rat) (hB : ∀ j, 0 ≤ B j) (m : List MomentFactor) :
    0 ≤ momentFactorMagnitude B m := by
  induction m with
  | nil => simp [momentFactorMagnitude]
  | cons f fs ih =>
    simp only [momentFactorMagnitude,List.map_cons,List.prod_cons] at ih ⊢
    exact mul_nonneg (hB _) ih

theorem momentRowProduct_le (B : Nat → Rat) (hB : ∀ j, 0 ≤ B j) (v : Nat → Rat)
    (hv : ∀ j, |v j| ≤ B j) (m : List MomentFactor) :
    |momentRowProduct v m| ≤ momentFactorMagnitude B m := by
  induction m with
  | nil => simp [momentRowProduct,momentFactorMagnitude]
  | cons f fs ih =>
    simp only [momentRowProduct,momentFactorMagnitude,List.map_cons,List.prod_cons,abs_mul] at ih ⊢
    refine mul_le_mul ?_ ih (abs_nonneg _) (hB _)
    split
    · exact hv _
    · simpa using hB f.field


/-- The radius of a raw-row term with total `T` and coordinate bounds `B`. A
    weighted term pays the weight's bound once, and its monomials without the
    weight. -/
def MomentStatTerm.rowsRadius (t : MomentStatTerm) (bs : List MomentBound) (T : Nat) (B : Nat → Rat) : Rat :=
  match t.mass.weight with
  | some wf => t.weightFactor bs*T*B wf*momentFactorMagnitude B (t.left.erase ⟨wf,0⟩)*
      momentFactorMagnitude B (t.right.erase ⟨wf,0⟩)
  | none => t.factor bs*t.reach bs T*momentFactorMagnitude B t.left*momentFactorMagnitude B t.right

theorem MomentStatTerm.weightFactor_nonneg (t : MomentStatTerm) (bs : List MomentBound) :
    0 ≤ t.weightFactor bs := by
  unfold MomentStatTerm.weightFactor
  split
  · split <;> norm_num
  · norm_num

theorem MomentStatTerm.rowsRadius_nonneg (t : MomentStatTerm) (bs : List MomentBound) (T : Nat)
    (B : Nat → Rat) (hB : ∀ j, 0 ≤ B j) : 0 ≤ t.rowsRadius bs T B := by
  unfold MomentStatTerm.rowsRadius
  split
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (t.weightFactor_nonneg bs) (Nat.cast_nonneg _))
      (hB _)) (momentFactorMagnitude_nonneg B hB _)) (momentFactorMagnitude_nonneg B hB _)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (t.factor_nonneg bs) (t.reach_nonneg bs T))
      (momentFactorMagnitude_nonneg B hB _)) (momentFactorMagnitude_nonneg B hB _)

/-- A bound on the total alone. -/
def momentTotalBound (n : Nat) : List MomentBound := [{lanes := [], perGroup := some n}]

theorem momentTotalBound_total (n : Nat) : momentTotal? (momentTotalBound n) = some n := rfl

/-- The total of the lowered bounds set, `T` when it derives none. -/
def momentLoweredTotal (bs : List MomentBound) (S : List Nat) (ℓ T : Nat) (C : Option Nat) : Nat :=
  (momentTotal? (momentLowered bs S ℓ C)).getD T

theorem momentLowered_total {bs : List MomentBound} {T : Nat} (hT : momentTotal? bs = some T) (S : List Nat)
    (ℓ : Nat) (C : Option Nat) : momentTotal? (momentLowered bs S ℓ C) = some (momentLoweredTotal bs S ℓ T C) := by
  have hmem := List.min?_mem hT
  obtain ⟨q,hq,hk⟩ := List.mem_filterMap.mp hmem
  let q' : MomentBound := if q.lanes ⊆ S then
    {q with perGroup := q.perGroup.map (momentLowerCount ℓ (if S ⊆ q.lanes then C else none))} else q
  have hq' : q' ∈ momentLowered bs S ℓ C := List.mem_map.mpr ⟨q,hq,rfl⟩
  have hsome : q'.total?.isSome := by
    rcases q with ⟨lanes,groups,perGroup,ex⟩
    simp only [q']
    split
    · cases groups <;> cases perGroup <;> simp_all [MomentBound.total?]
      split <;> rfl
    · simp [hk]
  obtain ⟨k',hk'⟩ := Option.isSome_iff_exists.mp hsome
  have hne : ((momentLowered bs S ℓ C).filterMap (·.total?)) ≠ [] :=
    List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨q',hq',hk'⟩)
  unfold momentLoweredTotal momentTotal?
  cases e : ((momentLowered bs S ℓ C).filterMap (·.total?)).min? with
  | none => exact absurd (List.min?_eq_none_iff.mp e) hne
  | some k => rfl

theorem MomentStatTerm.derived_left {t t' : MomentStatTerm} (h : t.derived? = some t') :
    t'.left = momentShiftMonomial t.left := by
  unfold MomentStatTerm.derived? at h
  split at h
  · simp at h
  · dsimp only at h
    split at h
    · simp at h
    · obtain ⟨m,_,rfl⟩ := Option.map_eq_some_iff.mp h
      rfl

/-- A term whose left monomial carries the flag, with an outer singleton or
    mass weighted by the flag, sees only rows whose flag is nonzero. -/
theorem MomentStatTerm.value_flagged (t : MomentStatTerm) (hl : (⟨0,0⟩ : MomentFactor) ∈ t.left)
    (hc : (t.outer = .singleton ∧ t.supported = true) ∨ t.weightedBy 0 = true) (R : MomentTermRows) :
    t.value (MomentTermData.ofRows R) = t.value (MomentTermData.ofRows (R.filter fun r => r.2 0 ≠ 0)) := by
  rcases hc with ⟨ho,hs⟩ | hw
  · obtain ⟨h1,h2⟩ := t.supported_iff.mp hs
    rcases t with ⟨s,g,h,l,r,m,c⟩
    simp only at h1 h2 ho hl
    subst h1 h2 ho
    simp only [MomentStatTerm.value]
    rw [momentTermValue_rows_row,momentTermValue_rows_row]
    have hz := momentFilter_sum_zero (fun r : List Nat × (Nat → Rat) => decide (r.2 0 ≠ 0)) (fun _ => true)
      (fun row => momentRowProduct row.2 (l++r)) (fun x hx => by
        rw [momentRowProduct_weight x.2 (List.mem_append_left _ hl)]
        simp only [decide_eq_false_iff_not,not_not] at hx
        rw [hx,zero_mul]) R
    simp only [List.filter_true] at hz
    exact hz.symm
  · have hwf := MomentStatTerm.weightedBy_mass hw
    rcases t with ⟨s,g,h,l,r,m,c⟩
    simp only [MomentStatTerm.weightedBy,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at hw
    obtain ⟨⟨⟨⟨hs',hm⟩,hl'⟩,hr'⟩,ho⟩ := hw
    subst hs' hm
    cases g with
    | singleton => simp at ho
    | keys g =>
      simp only [MomentStatTerm.value]
      rw [momentTermValue_weighted g h 0 l r hl' hr',momentTermValue_weighted g h 0 l r hl' hr',
        ← momentWStat_filter (R.map _),List.filter_map]
      rfl

/-- The term's radius with total `T`, row cap `cap`, time-lane ranges `R`
    and coordinate bounds `B`. A window term is bounded as its term on the
    derived table. -/
def MomentStatTerm.radiusOn (t : MomentStatTerm) (bs : List MomentBound) (T cap : Nat)
    (R : Nat → Option Nat) (B : Nat → Rat) : Rat :=
  match t.sample, t.derived? with
  | .windows S τ Λ _, some t' =>
    if momentExclusive bs S && (t'.outer == .singleton || t'.weightedBy 0) then
      t'.rowsRadius (momentLowered bs S (momentLagCount Λ) ((R τ).map (· - momentMaxLag Λ)))
        (momentLoweredTotal bs S (momentLagCount Λ) T ((R τ).map (· - momentMaxLag Λ)))
        (momentDerivedBound B)
    else if momentExclusive bs S then t'.rowsRadius bs T (momentDerivedBound B)
    else min (t'.rowsRadius (momentTotalBound ((1 + 2*momentReadCount Λ)*T)) ((1 + 2*momentReadCount Λ)*T)
        (momentDerivedBound B))
      (t'.rowsRadius (momentTotalBound cap) cap (momentDerivedBound B))
  | _, _ => t.rowsRadius bs T B

theorem MomentStatTerm.radiusOn_nonneg (t : MomentStatTerm) (bs : List MomentBound) (T cap : Nat)
    (R : Nat → Option Nat) (B : Nat → Rat) (hB : ∀ j, 0 ≤ B j) : 0 ≤ t.radiusOn bs T cap R B := by
  unfold MomentStatTerm.radiusOn
  have hB' := momentDerivedBound_nonneg B hB
  split
  · split
    · exact MomentStatTerm.rowsRadius_nonneg _ _ _ _ hB'
    · split
      · exact MomentStatTerm.rowsRadius_nonneg _ _ _ _ hB'
      · exact le_min (MomentStatTerm.rowsRadius_nonneg _ _ _ _ hB') (MomentStatTerm.rowsRadius_nonneg _ _ _ _ hB')
  · exact t.rowsRadius_nonneg bs T B hB

/-- A request's radius: its terms' radii weighted by their coefficients. -/
def MomentStatRequest.radiusOn (r : MomentStatRequest) (bs : List MomentBound) (T cap : Nat)
    (R : Nat → Option Nat) (B : Nat → Rat) : Rat :=
  (r.map fun t => abs t.coefficient*t.radiusOn bs T cap R B).sum

theorem MomentStatRequest.radiusOn_nonneg (r : MomentStatRequest) (bs : List MomentBound) (T cap : Nat)
    (R : Nat → Option Nat) (B : Nat → Rat) (hB : ∀ j, 0 ≤ B j) : 0 ≤ r.radiusOn bs T cap R B := by
  apply List.sum_nonneg
  intro q hq
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hq
  exact mul_nonneg (abs_nonneg _) (t.radiusOn_nonneg bs T cap R B hB)

/-- A raw-row term moves by at most its radius between close decoded tables. -/
theorem MomentStatTerm.close_le_base (t : MomentStatTerm) (bs : List MomentBound)
    {X Y : MomentTermRows} (hxy : MomentRowsClose X Y bs)
    (B : Nat → Rat) (hB : ∀ j, 0 ≤ B j) (hv : ∀ row ∈ X++Y, ∀ j, |row.2 j| ≤ B j)
    (hc : t.supported = true ∨ ∃ wf, t.weightedBy wf = true ∧ ∀ row ∈ X++Y, 0 ≤ row.2 wf)
    {T : Nat} (hT : momentTotal? bs = some T) :
    |t.rowsValue X - t.rowsValue Y| ≤ t.rowsRadius bs T B := by
  rcases hc with hc | ⟨wf,hby,hnn⟩
  · have ht := (t.supported_iff).mp hc
    have hr : t.radius? bs (momentFactorMagnitude B t.left) (momentFactorMagnitude B t.right) =
        some (t.rowsRadius bs T B) := by
      simp [MomentStatTerm.radius?,ht,hT,MomentStatTerm.rowsRadius]
    exact t.close_le_rows bs hxy _ _ (momentFactorMagnitude_nonneg B hB _)
      (momentFactorMagnitude_nonneg B hB _)
      (fun row h => ⟨momentRowProduct_le B hB _ (hv row h) _,momentRowProduct_le B hB _ (hv row h) _⟩) hr
  · have hwf := MomentStatTerm.weightedBy_mass hby
    have hr : t.weightedRadius? bs (B wf) (momentFactorMagnitude B (t.left.erase ⟨wf,0⟩))
        (momentFactorMagnitude B (t.right.erase ⟨wf,0⟩)) = some (t.rowsRadius bs T B) := by
      simp [MomentStatTerm.weightedRadius?,hwf,hby,hT,MomentStatTerm.rowsRadius]
    exact t.close_le_weighted_rows bs hxy (B wf) _ _ (hB wf) (momentFactorMagnitude_nonneg B hB _)
      (momentFactorMagnitude_nonneg B hB _) hwf
      (fun row h => ⟨hnn row h,(le_abs_self _).trans (hv row h wf)⟩)
      (fun row h => ⟨momentRowProduct_le B hB _ (hv row h) _,momentRowProduct_le B hB _ (hv row h) _⟩) hr

/-- A covered term moves by at most its radius between close decoded tables. -/
theorem MomentStatTerm.close_le_on (t : MomentStatTerm) (bs : List MomentBound)
    {X Y : MomentTermRows} (hxy : MomentRowsClose X Y bs)
    (B : Nat → Rat) (hB : ∀ j, 0 ≤ B j) (hv : ∀ row ∈ X++Y, ∀ j, |row.2 j| ≤ B j)
    {f : MomentFieldDomain} (hs : t.coveredOn f = true)
    (hw : ∀ row ∈ X++Y, ∀ j, momentCoordinateNonneg f j = true → 0 ≤ row.2 j)
    {T cap : Nat} (hT : momentTotal? bs = some T) (hcap : X.length + Y.length ≤ cap)
    (R : Nat → Option Nat) (hR : ∀ τ R0, R τ = some R0 → ∀ row ∈ X ++ Y, momentRowTime τ row < R0) :
    |t.rowsValue X - t.rowsValue Y| ≤ t.radiusOn bs T cap R B := by
  rcases MomentStatTerm.coveredOn_cases hs with hc | ⟨wf,_,hby,hnn⟩ | ⟨t',S,τ,Λ,Ag,hsw,hd,hc⟩
  · have hr : t.radiusOn bs T cap R B = t.rowsRadius bs T B := by
      unfold MomentStatTerm.radiusOn; rw [(t.supported_iff.mp hc).1]
    rw [hr]
    exact t.close_le_base bs hxy B hB hv (Or.inl hc) hT
  · have hr : t.radiusOn bs T cap R B = t.rowsRadius bs T B := by
      unfold MomentStatTerm.radiusOn; rw [MomentStatTerm.weightedBy_sample hby]
    rw [hr]
    exact t.close_le_base bs hxy B hB hv (Or.inr ⟨wf,hby,fun row h => hw row h wf hnn⟩) hT
  · have hvX : ∀ row ∈ X, ∀ j, |row.2 j| ≤ B j := fun row h => hv row (List.mem_append_left _ h)
    have hvY : ∀ row ∈ Y, ∀ j, |row.2 j| ≤ B j := fun row h => hv row (List.mem_append_right _ h)
    have hvD : ∀ row ∈ momentDerived S τ Λ Ag X ++ momentDerived S τ Λ Ag Y, ∀ k, |row.2 k| ≤ momentDerivedBound B k := by
      intro row h
      rcases List.mem_append.mp h with h | h
      · exact momentDerived_bound S τ Λ Ag X B hB hvX row h
      · exact momentDerived_bound S τ Λ Ag Y B hB hvY row h
    have hfD : ∀ row ∈ momentDerived S τ Λ Ag X ++ momentDerived S τ Λ Ag Y, 0 ≤ row.2 0 := by
      intro row h
      rcases List.mem_append.mp h with h | h
      · exact momentDerived_flag_nonneg S τ Λ Ag X row h
      · exact momentDerived_flag_nonneg S τ Λ Ag Y row h
    unfold MomentStatTerm.rowsValue
    rw [t.derived_value t' hsw hd X,t.derived_value t' hsw hd Y]
    unfold MomentStatTerm.radiusOn
    rw [hsw,hd]
    dsimp only
    split
    · next hf =>
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hf
      obtain ⟨he,hk⟩ := hf
      have hl : (⟨0,0⟩ : MomentFactor) ∈ t'.left := by
        rw [MomentStatTerm.derived_left hd]; exact List.mem_cons_self
      have hc2 : (t'.outer = .singleton ∧ t'.supported = true) ∨ t'.weightedBy 0 = true := by
        rcases hk with hk | hk
        · rcases hc with hc | hc | ⟨_,hc,_⟩
          · exact Or.inl ⟨hk,hc⟩
          · exact absurd hk (MomentStatTerm.weightedBy_keys hc)
          · exact absurd hk (MomentStatTerm.weightedBy_keys hc)
        · exact Or.inr hk
      rw [t'.value_flagged hl hc2,t'.value_flagged hl hc2 (momentDerived S τ Λ Ag Y)]
      have hxy' := momentWindows_close S τ Λ Ag hxy he (R τ) (fun R0 h => hR τ R0 h)
      have hsubW : ∀ row ∈ momentWindows S τ Λ Ag X ++ momentWindows S τ Λ Ag Y,
          row ∈ momentDerived S τ Λ Ag X ++ momentDerived S τ Λ Ag Y := by
        intro row h
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ (List.mem_filter.mp h).1
        · exact List.mem_append_right _ (List.mem_filter.mp h).1
      have hc' : t'.supported = true ∨ ∃ wf, t'.weightedBy wf = true ∧
          ∀ row ∈ momentWindows S τ Λ Ag X ++ momentWindows S τ Λ Ag Y, 0 ≤ row.2 wf := by
        rcases hc2 with ⟨_,hc⟩ | hc
        · exact Or.inl hc
        · exact Or.inr ⟨0,hc,fun row h => hfD row (hsubW row h)⟩
      exact t'.close_le_base _ hxy' _ (momentDerivedBound_nonneg B hB) (fun row h => hvD row (hsubW row h)) hc'
        (momentLowered_total hT S _ _)
    · have hc' (bs' : List MomentBound) : t'.supported = true ∨ ∃ wf, t'.weightedBy wf = true ∧
          ∀ row ∈ momentDerived S τ Λ Ag X ++ momentDerived S τ Λ Ag Y, 0 ≤ row.2 wf := by
        rcases hc with hc | hc | ⟨wf,hc,hnn⟩
        · exact Or.inl hc
        · exact Or.inr ⟨0,hc,hfD⟩
        · refine Or.inr ⟨momentLagCoordinate wf 0,hc,fun row h => ?_⟩
          rcases List.mem_append.mp h with h | h
          · exact momentDerived_weight_nonneg S τ Λ Ag X wf
              (fun r hr => hw r (List.mem_append_left _ hr) wf hnn) row h
          · exact momentDerived_weight_nonneg S τ Λ Ag Y wf
              (fun r hr => hw r (List.mem_append_right _ hr) wf hnn) row h
      have hB' := momentDerivedBound_nonneg B hB
      split
      · next he => exact t'.close_le_base _ (momentDerived_close S τ Λ Ag hxy he) _ hB' hvD (hc' bs) hT
      · exact le_min
          (t'.close_le_base _ (momentDerived_close_spread S τ Λ Ag hxy hT) _ hB' hvD (hc' []) (momentTotalBound_total _))
          (t'.close_le_base _ (momentDerived_close_capped S τ Λ Ag X Y hcap) _ hB' hvD (hc' [])
            (momentTotalBound_total _))

theorem MomentStatRequest.close_le (r : MomentStatRequest) (bs : List MomentBound)
    {X Y : MomentTermRows} (hxy : MomentRowsClose X Y bs)
    (B : Nat → Rat) (hB : ∀ j, 0 ≤ B j) (hv : ∀ row ∈ X++Y, ∀ j, |row.2 j| ≤ B j)
    {f : MomentFieldDomain} (hs : ∀ t ∈ r, t.coveredOn f = true)
    (hw : ∀ row ∈ X++Y, ∀ j, momentCoordinateNonneg f j = true → 0 ≤ row.2 j)
    {T cap : Nat} (hT : momentTotal? bs = some T) (hcap : X.length + Y.length ≤ cap)
    (R : Nat → Option Nat) (hR : ∀ τ R0, R τ = some R0 → ∀ row ∈ X ++ Y, momentRowTime τ row < R0) :
    |r.value (MomentTermData.ofRows X) - r.value (MomentTermData.ofRows Y)| ≤ r.radiusOn bs T cap R B := by
  induction r with
  | nil => simp [MomentStatRequest.value,MomentStatRequest.radiusOn]
  | cons t ts ih =>
    have h1 := t.close_le_on bs hxy B hB hv (hs t (by simp)) hw hT hcap R hR
    have h2 := ih (fun t' h => hs t' (by simp [h]))
    simp only [MomentStatRequest.value,MomentStatRequest.radiusOn,List.map_cons,List.sum_cons] at h2 ⊢
    unfold MomentStatTerm.rowsValue at h1
    calc
      _ = |t.coefficient*(t.value (MomentTermData.ofRows X) - t.value (MomentTermData.ofRows Y)) +
          ((ts.map fun t => t.coefficient*t.value (MomentTermData.ofRows X)).sum -
            (ts.map fun t => t.coefficient*t.value (MomentTermData.ofRows Y)).sum)| := by
          congr 1; ring
      _ ≤ _ := by
          refine (abs_add_le _ _).trans (add_le_add ?_ h2)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-! ## Completing a bounds set by the row cap -/

/-- Add the row cap as a bound on the empty grouping, so a total always exists. -/
def momentCapped (cap : Nat) (bs : List MomentBound) : List MomentBound :=
  bs ++ [{lanes := [], perGroup := some cap}]

theorem momentTotal_capped_isSome (cap : Nat) (bs : List MomentBound) :
    (momentTotal? (momentCapped cap bs)).isSome := by
  unfold momentTotal?
  apply Option.isSome_iff_exists.mpr
  have hm : cap ∈ (momentCapped cap bs).filterMap (·.total?) :=
    List.mem_filterMap.mpr ⟨_,List.mem_append_right _ (List.mem_singleton.mpr rfl),rfl⟩
  cases h : ((momentCapped cap bs).filterMap (·.total?)).min? with
  | none => exact absurd (List.min?_eq_none_iff.mp h) (List.ne_nil_of_mem hm)
  | some k => exact ⟨k,rfl⟩

/-- The total a capped bounds set derives. -/
def momentCappedTotal (cap : Nat) (bs : List MomentBound) : Nat :=
  (momentTotal? (momentCapped cap bs)).getD cap

theorem momentTotal_capped (cap : Nat) (bs : List MomentBound) :
    momentTotal? (momentCapped cap bs) = some (momentCappedTotal cap bs) := by
  have h := momentTotal_capped_isSome cap bs
  unfold momentCappedTotal
  cases e : momentTotal? (momentCapped cap bs) with
  | none => simp [e] at h
  | some k => rfl

theorem MomentBoundsClose.capped {x y : List MomentKeyedRow} {bs : List MomentBound}
    (h : MomentBoundsClose x y bs) {cap : Nat} (hcap : x.length + y.length ≤ cap) :
    MomentBoundsClose x y (momentCapped cap bs) := by
  obtain ⟨c,a,b,hx,hy,hd,he⟩ := h
  refine ⟨c,a,b,hx,hy,?_,?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hd q hq
    · rw [List.mem_singleton] at hq
      subst hq
      refine ⟨fun k hk r _ => ?_,fun k hk => by simp at hk⟩
      simp only [Option.mem_def,Option.some.injEq] at hk
      subst hk
      have hl := hx.length_eq
      have hl' := hy.length_eq
      simp only [List.length_append] at hl hl'
      have : momentGroupCount [] (a++b) r ≤ (a++b).length := List.countP_le_length
      simp only [List.length_append] at this
      change momentGroupCount [] (a++b) r ≤ cap
      omega
  · intro q hq hqe
    rcases List.mem_append.mp hq with hq | hq
    · exact he q hq hqe
    · rw [List.mem_singleton] at hq
      subst hq
      simp at hqe

/-! ## Executing a term

The executor reads the occupied-key Grams the bounds are proved on, not the
reference double sum. -/

def MomentStatTerm.runRows (t : MomentStatTerm) (rs : MomentTermRows) : Rat :=
  match t.mass.weight, t.outer with
  | some wf, .keys g => momentWStat (rs.map (momentWRowOf g t.inner wf t.left t.right))
  | _, _ =>
  match t.outer, t.inner with
  | .singleton, _ => (rs.map fun row => momentRowProduct row.2 (t.left++t.right)).sum
  | .keys g, .singleton =>
    momentSharedGram (momentTag 0 (momentDiagonalRows g t.left t.right rs)) (finProdFinEquiv (0,1))
  | .keys g, .keys h => momentSharedGram (momentCrossRows g h t.left t.right rs) (finProdFinEquiv (0,1))

theorem MomentStatTerm.runRows_eq (t : MomentStatTerm) (hs : t.supported = true ∨ ∃ wf, t.weightedBy wf = true)
    (rs : MomentTermRows) : t.runRows rs = t.value (MomentTermData.ofRows rs) := by
  rcases hs with hs | ⟨wf,hby⟩
  case inr =>
    rcases t with ⟨s,g,h,l,r,m,c⟩
    simp only [MomentStatTerm.weightedBy,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at hby
    obtain ⟨⟨⟨⟨hs',hm⟩,hl⟩,hr⟩,ho⟩ := hby
    subst hs' hm
    cases g with
    | singleton => simp at ho
    | keys g =>
      simp only [MomentStatTerm.runRows,MomentStatTerm.value]
      exact (momentTermValue_weighted g h wf l r hl hr rs).symm
  obtain ⟨h1,h2⟩ := t.supported_iff.mp hs
  rcases t with ⟨s,g,h,l,r,m,c⟩
  simp only at h1 h2
  subst h1 h2
  simp only [MomentStatTerm.value]
  cases g with
  | singleton => rw [momentTermValue_rows_row]; rfl
  | keys g =>
    cases h with
    | singleton =>
      rw [momentTermValue_rows_diagonal,← momentTag_singles 0,← momentSharedGram_unique _ (momentTag_nodup 0 _)]
      rfl
    | keys h => rw [momentTermValue_rows_cross]; rfl

/-- Execute a term: a window term runs its derived term on the derived table. -/
def MomentStatTerm.run (t : MomentStatTerm) (rs : MomentTermRows) : Rat :=
  match t.sample, t.derived? with
  | .windows S τ Λ Ag, some t' => t'.runRows (momentDerived S τ Λ Ag rs)
  | _, _ => t.runRows rs

theorem MomentStatTerm.run_eq (t : MomentStatTerm) {d : MomentFieldDomain} (hs : t.coveredOn d = true)
    (rs : MomentTermRows) : t.run rs = t.value (MomentTermData.ofRows rs) := by
  rcases MomentStatTerm.coveredOn_cases hs with hc | ⟨wf,_,hby,_⟩ | ⟨t',S,τ,Λ,Ag,hsw,hd,hc⟩
  · unfold MomentStatTerm.run; rw [(t.supported_iff.mp hc).1]
    exact t.runRows_eq (Or.inl hc) rs
  · unfold MomentStatTerm.run; rw [MomentStatTerm.weightedBy_sample hby]
    exact t.runRows_eq (Or.inr ⟨wf,hby⟩) rs
  · unfold MomentStatTerm.run; rw [hsw,hd]
    simp only
    rw [t.derived_value t' hsw hd rs]
    rcases hc with hc | hc | ⟨wf,hc,_⟩
    · exact t'.runRows_eq (Or.inl hc) _
    · exact t'.runRows_eq (Or.inr ⟨0,hc⟩) _
    · exact t'.runRows_eq (Or.inr ⟨_,hc⟩) _

def MomentStatRequest.run (r : MomentStatRequest) (rs : MomentTermRows) : Rat :=
  (r.map fun t => t.coefficient*t.run rs).sum

theorem MomentStatRequest.run_eq (r : MomentStatRequest) {d : MomentFieldDomain} (hs : ∀ t ∈ r, t.coveredOn d = true)
    (rs : MomentTermRows) : r.run rs = r.value (MomentTermData.ofRows rs) := by
  unfold MomentStatRequest.run MomentStatRequest.value
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [t.run_eq (hs t ht)]

theorem MomentStatRequest.value_empty (r : MomentStatRequest) :
    r.value (MomentTermData.ofRows []) = 0 := by
  simp [MomentStatRequest.value,MomentStatTerm.value,momentTermValue]

/-! ## Reading the table -/

/-- A coordinate's bound: its field's radius. -/
def momentCoordinateBound (d : MomentFieldDomain) : Nat → Rat :=
  momentFeatureMagnitude (momentCoordinates d)

def MomentTableDomain.rows (d : MomentTableDomain) {f : MomentFieldDomain}
    (m : MomentBatchRowMap d.schema d.row f) (b : MomentBatch) : MomentTermRows :=
  -- each row is mapped once: its keyed row is computed before the decoder
  -- closes over it (a partial `m.decode r` would map it at every read)
  b.keyedRows.map fun r => let k := m.keyed r; (r.1,momentDecodeRow f k)

theorem momentSqrtUpper_bound {q : Rat} (hq : 0 ≤ q) :
    0 ≤ momentSqrtUpper q ∧ q ≤ momentSqrtUpper q ^ 2 := by
  rcases hq.lt_or_eq with hq | hq
  · let n := q.num.natAbs * q.den * 2^106
    let d := q.den * 2^53
    let s := Nat.sqrt n
    have hd : (0 : Rat) < (d : Rat) := by dsimp [d]; positivity
    have hn : (n : Rat) = q * (d : Rat)^2 := by
      have hnum : (q.num.natAbs : Rat) = (q.num : Rat) := by
        have h : 0 ≤ q.num := Rat.num_nonneg.mpr hq.le
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg h]
      have hqden : q * (q.den : Rat) = (q.num : Rat) := by
        nth_rw 1 [← q.num_div_den]
        field_simp
      simp only [n,d,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hnum]
      rw [← hqden]
      ring
    have hs : (n : Rat) < ((s+1 : Nat) : Rat)^2 := by exact_mod_cast Nat.lt_succ_sqrt' n
    have hlarge : q ≤ (((s+1 : Nat) : Rat)/(d : Rat))^2 := by
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hd)]
      exact hn ▸ hs.le
    let r := (s : Rat)/d
    have hroot : momentSqrtUpper q = if r*r = q then r else ((s+1 : Nat) : Rat)/d := by
      simp only [momentSqrtUpper, ne_of_gt hq, ite_false]
      rfl
    rw [hroot]
    by_cases he : r*r = q
    · simp only [he, ite_true]
      exact ⟨by dsimp [r]; positivity,by rw [pow_two,he]⟩
    · simp only [he, ite_false]
      exact ⟨by positivity,hlarge⟩
  · subst hq
    simp [momentSqrtUpper]

/-! ## The transformation -/

open FloatLib.Floats.Formats.BinaryInterchange in
private theorem momentDecoded_not_nan (x : Float) (q : Rat)
    (h : decodeFloat x = some q) : x.isNaN = false := by
  have hf := (nativeFloat_decode_real x q h).1
  have hn := Model.isNaN_eq_false_of_isFinite_eq_true _ hf
  have hmodel : Numerics.ofFloat x = Model.ofFloatModel x.toModel := by
    change Model.ofNatBits (Model.toNatBits (Model.ofFloatModel x.toModel)) = _
    exact Model.ofNatBits_toNatBits _
  rw [hmodel, ← Model.isNaN_toModel (by decide), Model.toModel_ofFloatModel] at hn
  exact hn

/-- A table transformation from an exact statistic with a stability bound for
    every bounds set and one uniform rounding allowance. -/
def makeMomentTable (d : MomentTableDomain) {k : Nat} (compute : MomentBatch → MomentOutput k)
    (radius : List MomentBound → Rat) (hradius : ∀ bs, 0 ≤ radius bs) (E : Rat) (hE : 0 ≤ E)
    (cert : ∃ ideal : MomentBatch → EuclideanSpace ℝ (Fin k),
      (∀ x y bs, Domain.member d x → Domain.member d y →
        MomentBoundsClose x.keyedRows y.keyedRows bs → ‖ideal x - ideal y‖ ≤ (radius bs : ℝ)) ∧
      ∀ x, Domain.member d x →
        ∃ q : Fin k → Rat,
          (∀ i, decodeFloat (momentOutputAt (compute x) i) = some (q i)) ∧
          ‖(WithLp.toLp 2 (fun i => (q i : ℝ)) : EuclideanSpace ℝ (Fin k)) - ideal x‖ ≤ (E : ℝ)) :
    Transformation MomentTableDomain MomentBoundsDistance FloatArrayDomain (L2Distance Rat) :=
  .ofPure d .unit (⟨({} : FloatDomain Float),some k⟩ : FloatArrayDomain) .unit (fun x => ⟨(compute x).val⟩) (fun bs => radius bs + 2*E)
    trivial rfl
    (fun x hx => by
      obtain ⟨_,_,herr⟩ := cert
      obtain ⟨q,hq,_⟩ := herr x hx
      have hsize : (compute x).val.size = k := (compute x).property
      change (compute x).val.size = k ∧
        ∀ i : Fin (compute x).val.size,
          Domain.member ({} : FloatDomain Float) ((compute x).val[i.val]'i.isLt)
      refine ⟨hsize,?_⟩
      intro i
      let j : Fin k := ⟨i.val, by simpa only [hsize] using i.isLt⟩
      change (if (momentOutputAt (compute x) j).isNaN then false = true else True ∧ True)
      simp [momentDecoded_not_nan _ _ (hq j)])
    (fun x y bs hx hy hxy => by
      obtain ⟨ideal,hstable,herr⟩ := cert
      obtain ⟨a,ha,hax⟩ := herr x hx
      obtain ⟨b,hb,hby⟩ := herr y hy
      change floatVectorClose (Q := Rat) 2 (compute x).val.toList
        (compute y).val.toList (radius bs + 2*E)
      rw [momentOutput_toList,momentOutput_toList]
      apply finiteMomentVector_close _ _ a b
      · exact add_nonneg (hradius bs) (mul_nonneg (by decide) hE)
      · exact ha
      · exact hb
      · have h := approxVectorDistance (ideal x) (ideal y) _ _ (radius bs : ℝ) (E : ℝ)
          (hstable x y bs hx hy hxy) hax hby
        simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat] using h)

/-! ## Slicing by factor partitions -/

/-- Row terms with exactly one coordinate of `C`, with that coordinate removed:
    the monomials that are released per level of the factor. -/
def momentSliceTargets (C : List Nat) (rs : List MomentStatRequest) : List (List Nat) :=
  rs.flatMap fun r => r.filterMap fun t =>
    if t.sliceable then
      let fs := (t.left ++ t.right).map (·.field)
      match fs.filter (· ∈ C) with
      | [c] => some ((fs.erase c).mergeSort (· ≤ ·))
      | _ => none
    else none

/-- Slice a term without coordinates of `C` whose monomial also occurs per level. -/
def momentSliceSelect (C : List Nat) (T : List (List Nat)) (t : MomentStatTerm) : Bool :=
  let fs := (t.left ++ t.right).map (·.field)
  fs.all (· ∉ C) && T.contains (fs.mergeSort (· ≤ ·))

/-- The targets of each factor in turn, each read after the previous slices. -/
def momentSlicePlan (Cs : List (List Nat)) (rs : List MomentStatRequest) : List (List (List Nat)) :=
  (Cs.foldl (fun (acc : List (List (List Nat)) × List MomentStatRequest) C =>
    let T := momentSliceTargets C acc.2
    (acc.1 ++ [T],acc.2.map (MomentStatRequest.slice C (momentSliceSelect C T)))) ([],rs)).1

def momentApplySlices (sl : List (List Nat × List (List Nat))) (r : MomentStatRequest) : MomentStatRequest :=
  sl.foldl (fun r p => r.slice p.1 (momentSliceSelect p.1 p.2)) r

theorem momentApplySlices_value (sl : List (List Nat × List (List Nat))) (r : MomentStatRequest)
    (rs : MomentTermRows) (hp : ∀ p ∈ sl, ∀ row ∈ rs, (p.1.map row.2).sum = 1) :
    (momentApplySlices sl r).value (MomentTermData.ofRows rs) = r.value (MomentTermData.ofRows rs) := by
  induction sl generalizing r with
  | nil => rfl
  | cons p sl ih =>
    simp only [momentApplySlices,List.foldl_cons] at ih ⊢
    rw [ih _ (fun q hq => hp q (by simp [hq])),MomentStatRequest.slice_value _ _ _ rs (hp p (by simp))]

/-- A compiled table program: the row map, the checked layout, the ideal
    squared radius under any bounds set, and the transformation. -/
structure MomentTableProgram (d : MomentTableDomain) (logical : Array MomentStatRequest) where
  target : MomentFieldDomain
  map : MomentBatchRowMap d.schema d.row target
  /-- Domain rewrites applied before elimination; exact on member tables. -/
  rewrite : MomentStatRequest → MomentStatRequest
  rewrite_sound : ∀ b, Domain.member d b → ∀ r : MomentStatRequest,
    (rewrite r).value (MomentTermData.ofRows (d.rows map b)) = r.value (MomentTermData.ofRows (d.rows map b))
  /-- The rewrite as data, for readers: one-hot fields, then factor slices. -/
  cols : List (List Nat)
  slices : List (List Nat × List (List Nat))
  rewrite_eq : ∀ r, rewrite r = momentApplySlices slices (r.hot cols)
  layout : CertifiedMomentStatLayout (logical.map rewrite)
  energy : List MomentBound → Rat
  allowance : Rat
  transformation : Transformation MomentTableDomain MomentBoundsDistance FloatArrayDomain (L2Distance Rat)

/-- The ideal squared radius of the physical coordinates under `bs`, completed
    by the row cap `cap`. Row-only coordinates take the smallest of their
    per-term radii, the row certificate times the squared total T, and, when
    the row count is `fixed`, the replacement spread times ⌊T/2⌋². -/
def momentStatEnergy {f : MomentFieldDomain} (physical : Array MomentStatRequest) (cap : Nat)
    (R : Nat → Option Nat) (B : Nat → Rat) (cert : Option (MomentRowCertificate f physical)) (fixed : Bool)
    (bs : List MomentBound) : Rat :=
  let T := momentCappedTotal cap bs
  let rad (i : Fin physical.size) := (physical[i].radiusOn (momentCapped cap bs) T cap R B)^2
  (∑ i, if physical[i].rowOnly then 0 else rad i) +
    cert.elim (∑ i, if physical[i].rowOnly then rad i else 0) fun c =>
      min (∑ i, if physical[i].rowOnly then rad i else 0)
        (min ((T : Rat)^2*c.bound) (if fixed then ((T/2 : Nat) : Rat)^2*c.spread else (T : Rat)^2*c.bound))

theorem momentStatEnergy_nonneg {f : MomentFieldDomain} (physical : Array MomentStatRequest) (cap : Nat)
    (R : Nat → Option Nat) (B : Nat → Rat) (cert : Option (MomentRowCertificate f physical)) (fixed : Bool) (bs : List MomentBound) :
    0 ≤ momentStatEnergy physical cap R B cert fixed bs := by
  dsimp only [momentStatEnergy]
  have h1 : 0 ≤ ∑ i : Fin physical.size, (if physical[i].rowOnly then 0 else
      (physical[i].radiusOn (momentCapped cap bs) (momentCappedTotal cap bs) cap R B)^2) :=
    Finset.sum_nonneg fun i _ => by split <;> positivity
  have h2 : 0 ≤ ∑ i : Fin physical.size, (if physical[i].rowOnly then
      (physical[i].radiusOn (momentCapped cap bs) (momentCappedTotal cap bs) cap R B)^2 else 0) :=
    Finset.sum_nonneg fun i _ => by split <;> positivity
  cases cert with
  | none => exact add_nonneg h1 h2
  | some c =>
    have h3 := mul_nonneg (sq_nonneg (momentCappedTotal cap bs : Rat)) c.nonneg
    refine add_nonneg h1 (le_min h2 (le_min h3 ?_))
    split
    · exact mul_nonneg (sq_nonneg _) c.spread_nonneg
    · exact h3

/-- The exact physical coordinates on a list of keyed rows. -/
def momentStatRowsExact (d : MomentTableDomain) {f : MomentFieldDomain} (m : MomentBatchRowMap d.schema d.row f)
    (physical : Array MomentStatRequest)
    (x : List MomentKeyedRow) (i : Fin physical.size) : Rat :=
  physical[i].value (MomentTermData.ofRows (x.map fun r => (r.1,m.decode r)))

def momentStatExact (d : MomentTableDomain) {f : MomentFieldDomain} (m : MomentBatchRowMap d.schema d.row f)
    (physical : Array MomentStatRequest) (b : MomentBatch)
    (i : Fin physical.size) : Rat :=
  momentStatRowsExact d m physical b.keyedRows i

theorem MomentTableDomain.row_member (d : MomentTableDomain) {b : MomentBatch} (hb : Domain.member d b)
    {r : MomentKeyedRow} (hr : r ∈ b.keyedRows) : Domain.member d.row r.2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  exact hb.2.2.1 i hi

/-- The row certificate: Σ over row-only coordinates of the squared change is
    at most the squared total times the certificate's bound. -/
theorem momentStatRows_cert (d : MomentTableDomain) {f : MomentFieldDomain} (m : MomentBatchRowMap d.schema d.row f)
    (physical : Array MomentStatRequest)
    (hs : ∀ r ∈ physical.toList, ∀ t ∈ r, t.coveredOn f = true)
    (c : MomentRowCertificate f physical)
    {x y : List MomentKeyedRow} (hm : ∀ r ∈ x++y, Domain.member d.row r.2)
    {bs : List MomentBound} {T : Nat} (hT : momentTotal? bs = some T)
    (hc : MomentBoundsClose x y bs) :
    (∑ i : Fin physical.size, if physical[i].rowOnly then
      (momentStatRowsExact d m physical x i - momentStatRowsExact d m physical y i)^2 else 0) ≤
      (T : Rat)^2 * c.bound := by
  let Δ (i : Fin physical.size) :=
    momentStatRowsExact d m physical x i - momentStatRowsExact d m physical y i
  change (∑ i : Fin physical.size, if physical[i].rowOnly then Δ i ^ 2 else 0) ≤ _
  obtain ⟨c0,a,b,hpx,hpy,hd,_⟩ := hc
  have hlen : a.length + b.length ≤ T := by
    have := momentTotal_le hd hT
    rwa [List.length_append] at this
  let φ (i : Fin physical.size) (r : MomentKeyedRow) := physical[i].rowValue (m.decode r)
  let L : List (MomentKeyedRow × Rat) := a.map (fun r => (r,1)) ++ b.map (fun r => (r,-1))
  have hΔ (i : Fin physical.size) (ho : physical[i].rowOnly = true) :
      Δ i = (L.map fun p => p.2 * φ i p.1).sum := by
    have hval (z : List MomentKeyedRow) : momentStatRowsExact d m physical z i = (z.map (φ i)).sum := by
      unfold momentStatRowsExact
      rw [MomentStatRequest.value_rows _ (MomentStatRequest.supported_of_rowOnly (hs _ (by simp)) ho) ho,
        List.map_map]
      rfl
    simp only [Δ,hval,(hpx.map (φ i)).sum_eq,(hpy.map (φ i)).sum_eq,List.map_append,List.sum_append,L,
      List.map_map,Function.comp_def,one_mul,neg_one_mul,momentList_sum_neg]
    ring
  have hL : (L.length : Rat) ≤ T := by
    have : L.length = a.length + b.length := by simp [L]
    rw [this]
    exact_mod_cast hlen
  have hmL : ∀ p ∈ L, Domain.member d.row p.1.2 := by
    intro p hp
    simp only [L,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩
    · exact hm r (List.mem_append_left _ (hpx.symm.subset (List.mem_append_right _ hr)))
    · exact hm r (List.mem_append_right _ (hpy.symm.subset (List.mem_append_right _ hr)))
  have hsq (i : Fin physical.size) (ho : physical[i].rowOnly = true) :
      Δ i ^ 2 ≤ L.length * (L.map fun p => (φ i p.1)^2).sum := by
    rw [hΔ i ho]
    refine (momentList_sq_le L (fun p => p.2 * φ i p.1)).trans (le_of_eq ?_)
    congr 2
    apply List.map_congr_left
    intro p hp
    have h1 : p.2^2 = 1 := by
      simp only [L,List.mem_append,List.mem_map] at hp
      rcases hp with ⟨r,_,rfl⟩ | ⟨r,_,rfl⟩ <;> norm_num
    rw [mul_pow,h1,one_mul]
  calc (∑ i : Fin physical.size, if physical[i].rowOnly then Δ i ^ 2 else 0)
      ≤ ∑ i : Fin physical.size, (L.length : Rat) *
          (L.map fun p => if physical[i].rowOnly then (φ i p.1)^2 else 0).sum := by
        apply Finset.sum_le_sum
        intro i _
        by_cases ho : physical[i].rowOnly = true
        · simp only [ho,ite_true]
          exact hsq i ho
        · have ho' : physical[i.val].rowOnly = false := by simpa using ho
          simp [ho']
    _ = (L.length : Rat) * (L.map fun p => momentRowEnergy physical (m.decode p.1)).sum := by
        rw [← Finset.mul_sum,momentFinset_list_comm]
        rfl
    _ ≤ (L.length : Rat) * (L.length * c.bound) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have := List.sum_le_length_nsmul
          (L.map fun p => momentRowEnergy physical (m.decode p.1)) c.bound (by
            intro q hq
            obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
            exact c.sound (m.keyed p.1) (m.keyed_member (hmL p hp)))
        simpa [nsmul_eq_mul] using this
    _ ≤ (T : Rat)^2 * c.bound := by
        have h0 : (0 : Rat) ≤ L.length := Nat.cast_nonneg _
        have hb := c.nonneg
        have : (L.length : Rat) * L.length ≤ T * T := mul_le_mul hL hL h0 (h0.trans hL)
        nlinarith

theorem momentList_sum_sub_zip {α : Type} (f : α → Rat) :
    ∀ (a b : List α), a.length = b.length →
      (a.map f).sum - (b.map f).sum = ((a.zip b).map fun p => f p.1 - f p.2).sum
  | [], [], _ => by simp
  | x :: a, y :: b, h => by
    simp only [List.length_cons,Nat.add_right_cancel_iff] at h
    simp only [List.map_cons,List.sum_cons,List.zip_cons_cons]
    rw [← momentList_sum_sub_zip f a b h]
    ring

/-- The replacement bound: with equal row counts, the changed rows pair up,
    each pair moves the row-only coordinates by at most the spread, and at
    most ⌊T/2⌋ pairs change. -/
theorem momentStatRows_spread (d : MomentTableDomain) {f : MomentFieldDomain} (m : MomentBatchRowMap d.schema d.row f)
    (physical : Array MomentStatRequest)
    (hs : ∀ r ∈ physical.toList, ∀ t ∈ r, t.coveredOn f = true)
    (c : MomentRowCertificate f physical)
    {x y : List MomentKeyedRow} (hm : ∀ r ∈ x++y, Domain.member d.row r.2) (hxy : x.length = y.length)
    {bs : List MomentBound} {T : Nat} (hT : momentTotal? bs = some T)
    (hc : MomentBoundsClose x y bs) :
    (∑ i : Fin physical.size, if physical[i].rowOnly then
      (momentStatRowsExact d m physical x i - momentStatRowsExact d m physical y i)^2 else 0) ≤
      ((T/2 : Nat) : Rat)^2 * c.spread := by
  let Δ (i : Fin physical.size) :=
    momentStatRowsExact d m physical x i - momentStatRowsExact d m physical y i
  change (∑ i : Fin physical.size, if physical[i].rowOnly then Δ i ^ 2 else 0) ≤ _
  obtain ⟨c0,a,b,hpx,hpy,hd,_⟩ := hc
  have hab : a.length = b.length := by
    have h1 := hpx.length_eq
    have h2 := hpy.length_eq
    simp only [List.length_append] at h1 h2
    omega
  have hk : a.length ≤ T/2 := by
    have := momentTotal_le hd hT
    rw [List.length_append] at this
    omega
  let φ (i : Fin physical.size) (r : MomentKeyedRow) := physical[i].rowValue (m.decode r)
  let Z := a.zip b
  have hZ : Z.length = a.length := by simp [Z,hab]
  have hΔ (i : Fin physical.size) (ho : physical[i].rowOnly = true) :
      Δ i = (Z.map fun p => φ i p.1 - φ i p.2).sum := by
    have hval (z : List MomentKeyedRow) : momentStatRowsExact d m physical z i = (z.map (φ i)).sum := by
      unfold momentStatRowsExact
      rw [MomentStatRequest.value_rows _ (MomentStatRequest.supported_of_rowOnly (hs _ (by simp)) ho) ho,
        List.map_map]
      rfl
    simp only [Δ,hval,(hpx.map (φ i)).sum_eq,(hpy.map (φ i)).sum_eq,List.map_append,List.sum_append]
    rw [← momentList_sum_sub_zip (φ i) a b hab]
    ring
  have hmZ : ∀ p ∈ Z, Domain.member d.row p.1.2 ∧ Domain.member d.row p.2.2 := by
    intro p hp
    have h := List.of_mem_zip hp
    exact ⟨hm _ (List.mem_append_left _ (hpx.symm.subset (List.mem_append_right _ h.1))),
      hm _ (List.mem_append_right _ (hpy.symm.subset (List.mem_append_right _ h.2)))⟩
  have hZT : (Z.length : Rat) ≤ ((T/2 : Nat) : Rat) := by
    rw [hZ]
    exact_mod_cast hk
  calc (∑ i : Fin physical.size, if physical[i].rowOnly then Δ i ^ 2 else 0)
      ≤ ∑ i : Fin physical.size, (Z.length : Rat) *
          (Z.map fun p => if physical[i].rowOnly then (φ i p.1 - φ i p.2)^2 else 0).sum := by
        apply Finset.sum_le_sum
        intro i _
        by_cases ho : physical[i].rowOnly = true
        · simp only [ho,ite_true]
          rw [hΔ i ho]
          exact momentList_sq_le Z (fun p => φ i p.1 - φ i p.2)
        · have ho' : physical[i.val].rowOnly = false := by simpa using ho
          simp [ho']
    _ = (Z.length : Rat) * (Z.map fun p => momentRowSpread physical (m.decode p.1) (m.decode p.2)).sum := by
        rw [← Finset.mul_sum,momentFinset_list_comm]
        rfl
    _ ≤ (Z.length : Rat) * (Z.length * c.spread) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have := List.sum_le_length_nsmul
          (Z.map fun p => momentRowSpread physical (m.decode p.1) (m.decode p.2)) c.spread (by
            intro q hq
            obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
            exact c.spread_sound (m.keyed p.1) (m.keyed p.2)
              (m.keyed_member (hmZ p hp).1) (m.keyed_member (hmZ p hp).2))
        simpa [nsmul_eq_mul] using this
    _ ≤ ((T/2 : Nat) : Rat)^2 * c.spread := by
        have h0 : (0 : Rat) ≤ Z.length := Nat.cast_nonneg _
        have hb := c.spread_nonneg
        have : (Z.length : Rat) * Z.length ≤ ((T/2 : Nat) : Rat) * ((T/2 : Nat) : Rat) :=
          mul_le_mul hZT hZT h0 (h0.trans hZT)
        nlinarith

/-- Physical coordinates of two close row lists differ by at most the energy. -/
theorem momentStatRows_close (d : MomentTableDomain) {f : MomentFieldDomain} (m : MomentBatchRowMap d.schema d.row f)
    (physical : Array MomentStatRequest)
    (hs : ∀ r ∈ physical.toList, ∀ t ∈ r, t.coveredOn f = true)
    (hB : ∀ j, 0 ≤ momentCoordinateBound f j)
    (cert : Option (MomentRowCertificate f physical))
    {x y : List MomentKeyedRow} (hm : ∀ r ∈ x++y, Domain.member d.row r.2)
    (n : Nat) (hcap : x.length + y.length ≤ n)
    (R : Nat → Option Nat) (hR : ∀ τ R0, R τ = some R0 → ∀ r ∈ x++y, r.1[τ]?.getD 0 < R0) (fixed : Bool) (hfix : fixed = true → x.length = y.length)
    {bs : List MomentBound} (hxy : MomentBoundsClose x y bs) :
    (∑ i, (momentStatRowsExact d m physical x i - momentStatRowsExact d m physical y i)^2) ≤
      momentStatEnergy physical (n) R (momentCoordinateBound f) cert fixed bs := by
  have hc := hxy.capped hcap
  have hT := momentTotal_capped (n) bs
  set T := momentCappedTotal (n) bs with hTdef
  have hv : ∀ row ∈ x ++ y, ∀ j, |m.decode row j| ≤ momentCoordinateBound f j :=
    fun row hr j => momentCrossLift_bound _ _ ((),(m.keyed row).2) (m.keyed_member (hm row hr)) j
  let Δ (i : Fin physical.size) :=
    momentStatRowsExact d m physical x i - momentStatRowsExact d m physical y i
  let rad (i : Fin physical.size) :=
    (physical[i].radiusOn (momentCapped (n) bs) T (n) R (momentCoordinateBound f))^2
  have hterm (i : Fin physical.size) : Δ i ^ 2 ≤ rad i := by
    have hdec (P : List Nat × (Nat → Rat) → Prop) (hP : ∀ row ∈ x++y, P (row.1,m.decode row)) :
        ∀ row ∈ (x.map fun row => (row.1,m.decode row)) ++ (y.map fun row => (row.1,m.decode row)), P row := by
      intro row h
      simp only [List.mem_append,List.mem_map] at h
      rcases h with ⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩
      · exact hP r (List.mem_append_left _ hr)
      · exact hP r (List.mem_append_right _ hr)
    have h := physical[i].close_le _ (hc.rows m.decode) _ hB
      (hdec (fun row => ∀ j, |row.2 j| ≤ momentCoordinateBound f j) hv) (hs _ (by simp))
      (hdec (fun row => ∀ j, momentCoordinateNonneg f j = true → 0 ≤ row.2 j)
        (fun row hr j hj => momentDecodeRow_nonneg f _ (m.keyed_member (hm row hr)) hj)) hT
      (by simpa using hcap) R
      (fun τ R0 h => hdec (fun row => momentRowTime τ row < R0) (fun row hr => hR τ R0 h row hr))
    apply (sq_le_sq₀ (abs_nonneg _) (physical[i].radiusOn_nonneg _ _ _ _ _ hB)).mpr at h
    rwa [sq_abs] at h
  have hsplit : (∑ i, Δ i ^ 2) = (∑ i, if physical[i].rowOnly then 0 else Δ i ^ 2) +
      (∑ i, if physical[i].rowOnly then Δ i ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  have hrest : (∑ i, if physical[i].rowOnly then 0 else Δ i ^ 2) ≤
      ∑ i, if physical[i].rowOnly then 0 else rad i :=
    Finset.sum_le_sum fun i _ => by split; exacts [le_refl _,hterm i]
  have hrows : (∑ i, if physical[i].rowOnly then Δ i ^ 2 else 0) ≤
      ∑ i, if physical[i].rowOnly then rad i else 0 :=
    Finset.sum_le_sum fun i _ => by split; exacts [hterm i,le_refl _]
  change (∑ i, Δ i ^ 2) ≤ _
  rw [hsplit]
  dsimp only [momentStatEnergy]
  cases cert with
  | none => exact add_le_add hrest hrows
  | some c =>
    have hcert : (∑ i, if physical[i].rowOnly then Δ i ^ 2 else 0) ≤ (T : Rat)^2 * c.bound := by
      exact momentStatRows_cert d m physical hs c hm hT hc
    have hfx : (∑ i, if physical[i].rowOnly then Δ i ^ 2 else 0) ≤
        (if fixed then ((T/2 : Nat) : Rat)^2*c.spread else (T : Rat)^2*c.bound) := by
      split
      · next h => exact momentStatRows_spread d m physical hs c hm (hfix h) hT hc
      · exact hcert
    exact add_le_add hrest (le_min hrows (le_min hcert hfx))

/-- The range of time lane `τ`: a key range declared on `[τ]` alone. -/
def MomentTableDomain.timeRange (d : MomentTableDomain) (τ : Nat) : Option Nat :=
  d.invariants.findSome? fun v => match v.lanes, v.keyRange with
    | [l], some [R] => if l = τ then some R else none
    | _, _ => none

theorem MomentTableDomain.timeRange_lt (d : MomentTableDomain) {b : MomentBatch}
    (hv : ∀ v ∈ d.invariants, v.Holds b) {τ R : Nat} (h : d.timeRange τ = some R) :
    ∀ r ∈ b.keyedRows, r.1[τ]?.getD 0 < R := by
  obtain ⟨v,hv',hc⟩ := List.exists_of_findSome?_eq_some h
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  split at hc
  · next l R' hl hk =>
    split at hc
    · next hlτ =>
      cases hc
      subst hlτ
      obtain ⟨_,hlt⟩ := (hv v hv').1 [R] hk i hi
      have := hlt ⟨0,by simp [momentGroupKey,hl]⟩
      simpa [momentGroupKey,hl] using this
    · cases hc
  · cases hc

/-- Per-group bounds that membership guarantees: each declared maximum group
    length, times `scale` (2 for a pair of tables, 1 for one table). -/
def MomentTableDomain.lengthBounds (d : MomentTableDomain) (scale : Nat) : List MomentBound :=
  d.invariants.filterMap fun v => v.maxLength.map fun L => {lanes := v.lanes, perGroup := some (scale*L)}

theorem MomentTableDomain.maxLength_count (d : MomentTableDomain) {b : MomentBatch}
    (hv : ∀ v ∈ d.invariants, v.Holds b) {v : MomentInvariant} (hv' : v ∈ d.invariants) {L : Nat}
    (hL : v.maxLength = some L) (κ : List Nat) :
    b.keyedRows.countP (fun s => decide (momentGroupKey v.lanes s.1 = κ)) ≤ L := by
  by_cases hex : ∃ s ∈ b.keyedRows, momentGroupKey v.lanes s.1 = κ
  · obtain ⟨s,hs,rfl⟩ := hex
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    have := (hv v hv').2.2 L hL i hi
    rw [MomentBatch.keyedRows,List.countP_map]
    refine le_of_eq_of_le (List.countP_congr fun j _ => ?_) this
    simp
  · rw [List.countP_eq_zero.mpr (fun s hs h => hex ⟨s,hs,by simpa using h⟩)]
    exact Nat.zero_le _

theorem MomentTableDomain.lengthBounds_mem {d : MomentTableDomain} {scale : Nat} {q : MomentBound}
    (hq : q ∈ d.lengthBounds scale) :
    ∃ v ∈ d.invariants, ∃ L, v.maxLength = some L ∧ q = {lanes := v.lanes, perGroup := some (scale*L)} := by
  obtain ⟨v,hv,hq⟩ := List.mem_filterMap.mp hq
  obtain ⟨L,hL,rfl⟩ := Option.map_eq_some_iff.mp hq
  exact ⟨v,hv,L,hL,rfl⟩

/-- Close member tables are also close under twice each maximum group length. -/
theorem MomentTableDomain.lengthBounds_close (d : MomentTableDomain) {x y : MomentBatch}
    (hx : Domain.member d x) (hy : Domain.member d y) {bs : List MomentBound}
    (hxy : MomentBoundsClose x.keyedRows y.keyedRows bs) :
    MomentBoundsClose x.keyedRows y.keyedRows (bs ++ d.lengthBounds 2) := by
  obtain ⟨c,a,b,hX,hY,hd,he⟩ := hxy
  refine ⟨c,a,b,hX,hY,fun q hq => ?_,fun q hq hqe => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact hd q hq
    · obtain ⟨v,hv,L,hL,rfl⟩ := lengthBounds_mem hq
      refine ⟨fun k hk r _ => ?_,fun k hk => by simp at hk⟩
      cases hk
      unfold momentGroupCount
      rw [List.countP_append]
      have ha : a.countP (fun s => decide (momentGroupKey v.lanes s.1 = momentGroupKey v.lanes r.1)) ≤ L := by
        refine le_trans ?_ (d.maxLength_count hx.2.2.2 hv hL (momentGroupKey v.lanes r.1))
        rw [hX.countP_eq,List.countP_append]
        omega
      have hb : b.countP (fun s => decide (momentGroupKey v.lanes s.1 = momentGroupKey v.lanes r.1)) ≤ L := by
        refine le_trans ?_ (d.maxLength_count hy.2.2.2 hv hL (momentGroupKey v.lanes r.1))
        rw [hY.countP_eq,List.countP_append]
        omega
      exact (add_le_add ha hb).trans (by omega)
  · rcases List.mem_append.mp hq with hq | hq
    · exact he q hq hqe
    · obtain ⟨v,_,L,_,rfl⟩ := lengthBounds_mem hq
      simp at hqe

/-- A member table is close to the empty table under each maximum group length. -/
theorem MomentTableDomain.lengthBounds_empty (d : MomentTableDomain) {x : MomentBatch}
    (hx : Domain.member d x) : MomentBoundsClose x.keyedRows [] (d.lengthBounds 1) := by
  refine ⟨[],x.keyedRows,[],by simp,by simp,fun q hq => ?_,fun q hq hqe => ?_⟩
  · obtain ⟨v,hv,L,hL,rfl⟩ := lengthBounds_mem hq
    refine ⟨fun k hk r _ => ?_,fun k hk => by simp at hk⟩
    cases hk
    unfold momentGroupCount
    simpa using d.maxLength_count hx.2.2.2 hv hL _
  · obtain ⟨v,_,L,_,rfl⟩ := lengthBounds_mem hq
    simp at hqe

/-- Each coordinate is at most the square root of the energy of the empty bounds set. -/
theorem momentStatRows_le (d : MomentTableDomain) {f : MomentFieldDomain} (m : MomentBatchRowMap d.schema d.row f)
    (physical : Array MomentStatRequest)
    (hs : ∀ r ∈ physical.toList, ∀ t ∈ r, t.coveredOn f = true)
    (hB : ∀ j, 0 ≤ momentCoordinateBound f j)
    (cert : Option (MomentRowCertificate f physical))
    {x : List MomentKeyedRow} (hm : ∀ r ∈ x, Domain.member d.row r.2)
    (hcap : x.length ≤ d.maxRows) {bs : List MomentBound} (hc : MomentBoundsClose x [] bs)
    (R : Nat → Option Nat) (hR : ∀ τ R0, R τ = some R0 → ∀ r ∈ x, r.1[τ]?.getD 0 < R0) (i : Fin physical.size) :
    |momentStatRowsExact d m physical x i| ≤
      momentSqrtUpper (momentStatEnergy physical (d.maxRows) R (momentCoordinateBound f) cert false bs) := by
  have hM := momentSqrtUpper_bound
    (momentStatEnergy_nonneg physical (d.maxRows) R (momentCoordinateBound f) cert false bs)
  have h := momentStatRows_close d m physical hs hB cert (y := []) (by simpa using hm) d.maxRows (by simpa using hcap)
    R (fun τ R0 h r hr => hR τ R0 h r (by simpa using hr)) false (fun h => by simp at h) hc
  have h0 (j : Fin physical.size) : momentStatRowsExact d m physical [] j = 0 := by
    unfold momentStatRowsExact
    exact MomentStatRequest.value_empty _
  simp only [h0,sub_zero] at h
  have hi : (momentStatRowsExact d m physical x i)^2 ≤ ∑ j, (momentStatRowsExact d m physical x j)^2 :=
    Finset.single_le_sum (f := fun j => (momentStatRowsExact d m physical x j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 := (hi.trans h).trans hM.2
  rw [← sq_abs] at h2
  exact (sq_le_sq₀ (abs_nonneg _) hM.1).mp h2

theorem momentStatExact_close (d : MomentTableDomain) {f : MomentFieldDomain} (m : MomentBatchRowMap d.schema d.row f)
    (physical : Array MomentStatRequest)
    (hs : ∀ r ∈ physical.toList, ∀ t ∈ r, t.coveredOn f = true)
    (hB : ∀ j, 0 ≤ momentCoordinateBound f j)
    (cert : Option (MomentRowCertificate f physical)) {x y : MomentBatch}
    (hx : Domain.member d x) (hy : Domain.member d y) {bs : List MomentBound}
    (hxy : MomentBoundsClose x.keyedRows y.keyedRows bs) :
    (∑ i, (momentStatExact d m physical x i - momentStatExact d m physical y i)^2) ≤
      momentStatEnergy physical (2*d.maxRows) d.timeRange (momentCoordinateBound f) cert d.rowCount.isSome (bs ++ d.lengthBounds 2) := by
  have hcap : x.keyedRows.length + y.keyedRows.length ≤ 2*d.maxRows := by
    rw [x.keyedRows_length,y.keyedRows_length]
    have := hx.2.1
    have := hy.2.1
    omega
  have hfix : d.rowCount.isSome = true → x.keyedRows.length = y.keyedRows.length := by
    intro h
    obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp h
    rw [x.keyedRows_length,y.keyedRows_length,d.rowCount_eq hx.2.2.2 hn,d.rowCount_eq hy.2.2.2 hn]
  exact momentStatRows_close d m physical hs hB cert (fun r hr => (List.mem_append.mp hr).elim
    (d.row_member hx) (d.row_member hy)) _ hcap d.timeRange
    (fun τ R0 h r hr => (List.mem_append.mp hr).elim (d.timeRange_lt hx.2.2.2 h r) (d.timeRange_lt hy.2.2.2 h r))
    _ hfix (d.lengthBounds_close hx hy hxy)

theorem momentStatExact_le (d : MomentTableDomain) {f : MomentFieldDomain} (m : MomentBatchRowMap d.schema d.row f)
    (physical : Array MomentStatRequest)
    (hs : ∀ r ∈ physical.toList, ∀ t ∈ r, t.coveredOn f = true)
    (hB : ∀ j, 0 ≤ momentCoordinateBound f j)
    (cert : Option (MomentRowCertificate f physical)) {x : MomentBatch} (hx : Domain.member d x)
    (i : Fin physical.size) :
    |momentStatExact d m physical x i| ≤
      momentSqrtUpper (momentStatEnergy physical (d.maxRows) d.timeRange (momentCoordinateBound f) cert false (d.lengthBounds 1)) := by
  have hcap : x.keyedRows.length ≤ d.maxRows := by
    rw [x.keyedRows_length]
    have := hx.2.1
    omega
  exact momentStatRows_le d m physical hs hB cert (fun r hr => d.row_member hx hr) hcap (d.lengthBounds_empty hx) d.timeRange
    (fun τ R0 h r hr => d.timeRange_lt hx.2.2.2 h r hr) i

/-- The square gain the joint replacement bound allows, with the bound's value
    for unit weights: the row-only monomials have degree ≤ 2 over q ≥ 3
    coordinates of magnitude ≤ 1, the gain v satisfies v² ≤ `jointSquareLimit q`
    (rationally, from below), and the value is (q+1)² − parity(q). -/
def momentJointGain (f : MomentFieldDomain) (physical : Array MomentStatRequest) : Option (Rat × Rat) :=
  let ms := ((momentRowEntries f physical.toList).map Prod.fst).dedup
  let is := (ms.flatMap id).dedup
  if ms.all (·.length ≤ 2) && is.all (fun i => decide (momentFieldMagnitude f i ≤ 1)) && 3 ≤ is.length then
    let L := jointSquareLimit is.length
    some (L / momentSqrtUpper L,((is.length : Rat)+1)^2 - jointParity is.length)
  else none

/-- Compact gains: a coordinate that is one row monomial with coefficient ±1
    gets gain ⌊√k⌋ (rationally, from below), where k is its number of
    orderings in the complete product. The row bound is unchanged and the
    decoded variance of x_i·x_j (k = 2) halves, as in the compact Gram.
    With a fixed row count and the joint shape, squares x_i² instead get
    the joint square gain, when the joint bound attains the current energy of
    one replacement. Pass the result back to `compileMomentTable?`;
    elimination is deterministic, so the layout is the same. -/
def MomentTableProgram.compactGains {d : MomentTableDomain} {logical : Array MomentStatRequest}
    (p : MomentTableProgram d logical) : MomentTermAllocation :=
  let joint := if d.rowCount.isSome then
      (momentJointGain p.target p.layout.physical).bind fun (v,value) =>
        if value ≤ p.energy [{lanes := [], perGroup := some 2}] then some v else none
    else none
  .physical <| p.layout.physical.map fun r => match r with
    | [t] =>
      if t.outer = .singleton ∧ |t.coefficient| = 1 then
        let m := momentTypedMonomial p.target (momentSortFactors (t.left++t.right))
        match joint with
        | some v => if momentJointSquare m then v else
            let k := momentOrderCount m
            k / momentSqrtUpper k
        | none =>
          let k := momentOrderCount m
          k / momentSqrtUpper k
      else 1
    | _ => 1

/-- **Compile requested statistics on the moment table.** -/
def compileMomentTable? (d : MomentTableDomain) {f : MomentFieldDomain}
    (m : MomentBatchRowMap d.schema d.row f) (ind : MomentIndicators m) (logical : Array MomentStatRequest)
    (allocation : Option MomentTermAllocation := none) : Option (MomentTableProgram d logical) := do
  let Cs := ind.fields.map fun i => momentFieldPositions f i.val
  if hcols : ∀ i ∈ ind.fields, (momentFieldColumns f i.val).Nodup then
  have hP : ∀ b, Domain.member d b → (MomentTermData.ofRows (d.rows m b)).OneHot Cs := by
    intro b hb i C hC
    obtain ⟨i0,hi0,rfl⟩ := List.mem_map.mp hC
    have hlt : i.val < b.keyedRows.length := by simpa [MomentTableDomain.rows] using i.isLt
    have hr := d.row_member hb (List.getElem_mem hlt)
    have h := ind.oneHot hr hi0 (hcols i0 hi0)
    simpa [MomentTermData.ofRows,MomentTableDomain.rows,MomentBatchRowMap.decode] using h
  have hpart : ∀ b, Domain.member d b → ∀ C ∈ Cs, ∀ row ∈ d.rows m b, (C.map row.2).sum = 1 := by
    intro b hb C hC row hrow
    obtain ⟨i0,hi0,rfl⟩ := List.mem_map.mp hC
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hrow
    exact ind.partition (d.row_member hb hr) hi0 (hcols i0 hi0)
  let hot := logical.toList.map (MomentStatRequest.hot Cs)
  let sl := Cs.zip (momentSlicePlan Cs hot)
  let rewrite (r : MomentStatRequest) := momentApplySlices sl (r.hot Cs)
  let sliced := sl.filter (fun p => !p.2.isEmpty) |>.map Prod.fst
  let seed := ((logical.map rewrite).toList.flatMap fun r => r.filterMap fun t =>
    if t.sliceable && sliced.any (fun C => (t.left ++ t.right).any (·.field ∈ C)) then
      some [{t with coefficient := 1}.representative] else none).eraseDups.toArray
  -- A window whose largest lag reaches its time lane's range has no unit.
  let fits (t : MomentStatTerm) := match t.sample with
    | .windows _ τ Λ _ => (d.timeRange τ).all (momentMaxLag Λ < ·)
    | .rows => true
  guard (logical.toList.all (·.all fits))
  let layout ← compileMomentStatViews? (logical.map rewrite) allocation seed
  let physical := layout.physical
  let k := physical.size
  let B := momentCoordinateBound f
  let cap := 2*d.maxRows
  let cert := momentRowCertificate? f physical
  let energy (bs : List MomentBound) :=
    momentStatEnergy physical cap d.timeRange B cert d.rowCount.isSome (bs ++ d.lengthBounds 2)
  let M := momentSqrtUpper (momentStatEnergy physical d.maxRows d.timeRange B cert false (d.lengthBounds 1))
  let Q := momentSqrtUpper (k : Rat)
  let E := Q*(momentRoundoff*M+momentUnderflow)
  if hs : ∀ r ∈ physical.toList, ∀ t ∈ r, t.coveredOn f = true then
  if hf : ∀ j : Fin (momentCoordinates f).size,
      0 ≤ momentFieldMagnitude f (momentCoordinates f)[j.val] then
  if hlim : M ≤ momentMaxFinite then
    have hB : ∀ j, 0 ≤ B j := momentFeatureMagnitude_nonneg _ hf
    have hM := momentSqrtUpper_bound (momentStatEnergy_nonneg physical d.maxRows d.timeRange B cert false (d.lengthBounds 1))
    have hQ := momentSqrtUpper_bound (Nat.cast_nonneg (α := Rat) k)
    have hE : 0 ≤ E := mul_nonneg hQ.1 (add_nonneg (mul_nonneg (by norm_num [momentRoundoff]) hM.1)
      (by unfold momentUnderflow; positivity))
    -- the row map runs once per batch, not once per statistic
    let compute (b : MomentBatch) : MomentOutput k :=
      let rows := d.rows m b
      ⟨Array.ofFn fun i : Fin k => momentDecodeRat (physical[i.val].run rows),by simp⟩
    return ⟨f,m,rewrite,fun b hb r => by
        simp only [rewrite]
        rw [momentApplySlices_value sl _ _ (fun p hp => hpart b hb p.1 (List.of_mem_zip hp).1)]
        exact MomentStatRequest.hot_value Cs r (hP b hb),Cs,sl,fun _ => rfl,layout,energy,E,makeMomentTable d compute (fun bs => momentSqrtUpper (energy bs))
      (fun bs => (momentSqrtUpper_bound (momentStatEnergy_nonneg physical cap d.timeRange B cert d.rowCount.isSome (bs ++ d.lengthBounds 2))).1) E hE (by
        let ideal (b : MomentBatch) : EuclideanSpace ℝ (Fin k) :=
          WithLp.toLp 2 (fun i => (momentStatExact d m physical b i : ℝ))
        refine ⟨ideal,?_,?_⟩
        · intro x y bs hx hy hxy
          have hC := momentSqrtUpper_bound (momentStatEnergy_nonneg physical cap d.timeRange B cert d.rowCount.isSome (bs ++ d.lengthBounds 2))
          apply (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast hC.1)).mp
          rw [EuclideanSpace.real_norm_sq_eq]
          have h := momentStatExact_close d m physical hs hB cert hx hy hxy
          have h' : (∑ i, (momentStatExact d m physical x i - momentStatExact d m physical y i)^2) ≤
              (momentSqrtUpper (energy bs))^2 := h.trans hC.2
          simp only [ideal,PiLp.sub_apply]
          exact_mod_cast h'
        · intro x hx
          obtain ⟨q,hq,herr⟩ := momentRoundedVector_error (momentStatExact d m physical x) M Q
            (momentStatExact_le d m physical hs hB cert hx) hlim hM.1 hQ.1 hQ.2
          refine ⟨q,fun i => ?_,herr⟩
          have hrun : physical[i.val].run (d.rows m x) = momentStatExact d m physical x i :=
            MomentStatRequest.run_eq _ (hs _ (by simp)) _
          simpa only [compute,momentOutputAt,Array.getElem_ofFn,hrun] using hq i)⟩
  else none else none else none
  else none

end OpenDP
