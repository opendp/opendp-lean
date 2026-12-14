module

public import OpenDP.Samplers.StaircaseContinuousL1
public import OpenDP.Samplers.JointDensity
public import Mathlib.Data.List.Forall2
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open scoped ENNReal BigOperators
open MeasureTheory

namespace OpenDP.Compact.Sampler

set_option warningAsError true

instance : Countable LazyDeviate := by
  apply Function.Injective.countable (f := fun z : LazyDeviate => (z.negative,z.magnitude))
  rintro ⟨b,m⟩ ⟨b',m'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

noncomputable def realCell (u : ℝ) : Bool × Nat :=
  (decide (u < 0),⌊|u|⌋₊)

noncomputable def realFraction (u : ℝ) : ℝ := |u|-(⌊|u|⌋₊ : ℝ)

theorem realFraction_bounds (u : ℝ) : 0 ≤ realFraction u ∧ realFraction u < 1 := by
  unfold realFraction
  constructor
  · exact sub_nonneg.mpr (Nat.floor_le (abs_nonneg _))
  · linarith [Nat.lt_floor_add_one |u|]

theorem LazyDeviate.density_cell (z : LazyDeviate) (u : ℝ) (hu : u ≠ 0) :
    z.density u =
      if (z.negative,z.magnitude.1) = realCell u then
        z.magnitude.2.density (realFraction u) else 0 := by
  classical
  let w := (if z.negative then -u else u)-(z.magnitude.1 : ℝ)
  change z.magnitude.2.density w = _
  have hmatch (h : (z.negative,z.magnitude.1) = realCell u) : w = realFraction u := by
    simp only [realCell,Prod.mk.injEq] at h
    dsimp [w,realFraction]
    rw [h.1,h.2]
    by_cases hneg : u < 0
    · simp [hneg,abs_of_neg hneg]
    · simp [hneg,abs_of_nonneg (le_of_not_gt hneg)]
  by_cases h : (z.negative,z.magnitude.1) = realCell u
  · rw [ite_eq_left h,hmatch h]
  · rw [ite_eq_right h]
    have hn : ¬ z.magnitude.2.contains w := by
      intro hc
      have hb := (z.magnitude.2.contains_bounds w).1 hc
      have hw0 := z.magnitude.2.lower_nonneg.trans hb.1
      have hw1 := hb.2.trans_le z.magnitude.2.upper_le_one
      have hsign : z.negative = decide (u < 0) := by
        cases hz : z.negative
        · simp only [w,hz,Bool.false_eq_true,ite_false] at hw0
          have hp : 0 ≤ u := by
            have hk : 0 ≤ (z.magnitude.1 : ℝ) := by positivity
            linarith
          simp [hp.not_gt]
        · simp only [w,hz,ite_true] at hw0
          have hp : u < 0 := by
            have hk : 0 ≤ (z.magnitude.1 : ℝ) := by positivity
            have hh : u ≤ 0 := by linarith
            exact lt_of_le_of_ne hh hu
          simp [hp]
      have hw : w = |u|-(z.magnitude.1 : ℝ) := by
        dsimp [w]
        rw [hsign]
        by_cases hneg : u < 0
        · simp [hneg,abs_of_neg hneg]
        · simp [hneg,abs_of_nonneg (le_of_not_gt hneg)]
      rw [hw] at hw0 hw1
      have hk : ⌊|u|⌋₊ = z.magnitude.1 := (Nat.floor_eq_iff (abs_nonneg _)).2
        ⟨by linarith,by linarith⟩
      exact h (Prod.ext hsign hk.symm)
    simp [UniformPrefix.density,hn]

/-- Product of signed conditional coordinate densities; unequal
    dimensions have no common support. -/
noncomputable def signedListDensity : List LazyDeviate → List ℝ → ℝ≥0∞
  | [],[] => 1
  | z::zs,u::us => z.density u * signedListDensity zs us
  | _,_ => 0

theorem signedListDensity_wrong_length (zs : List LazyDeviate) (us : List ℝ)
    (h : zs.length ≠ us.length) : signedListDensity zs us = 0 := by
  induction zs generalizing us with
  | nil => cases us <;> simp_all [signedListDensity]
  | cons z zs ih =>
    cases us with
    | nil => rfl
    | cons u us =>
      rw [signedListDensity,ih us (by simpa using h),mul_zero]

theorem signedListDensity_ofFn_ofFn {n : Nat} (q : Fin n → LazyDeviate) (u : Fin n → ℝ) :
    signedListDensity (List.ofFn q) (List.ofFn u) = ∏ i, (q i).density (u i) := by
  induction n with
  | zero => simp [signedListDensity]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,signedListDensity,Fin.prod_univ_succ,ih]

theorem signedListDensity_ofFn (zs : List LazyDeviate) (u : Fin zs.length → ℝ) :
    signedListDensity zs (List.ofFn u) = ∏ i, (zs.get i).density (u i) := by
  simpa only [List.ofFn_get] using (signedListDensity_ofFn_ofFn (fun i => zs.get i) u)

theorem shellDensity_cons (z : LazyDeviate) (zs : List LazyDeviate) (w : ℝ) (ws : List ℝ) :
    shellDensity (z::zs) (w::ws) = z.magnitude.2.density w * shellDensity zs ws := by
  classical
  have hc : shellContains (z::zs) (w::ws) ↔ z.magnitude.2.contains w ∧ shellContains zs ws := by
    constructor
    · intro h
      cases h with
      | cons h₁ h₂ => exact ⟨h₁,h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact .cons h₁ h₂
  by_cases h₁ : z.magnitude.2.contains w <;> by_cases h₂ : shellContains zs ws <;>
    simp [shellDensity,UniformPrefix.density,hc,h₁,h₂,shellDepth,blockSize_eq_pow,pow_add]

theorem signedListDensity_shell (zs : List LazyDeviate) (us : List ℝ)
    (hu : ∀ u ∈ us, u ≠ 0) :
    signedListDensity zs us =
      if shellCells zs = us.map realCell then shellDensity zs (us.map realFraction) else 0 := by
  classical
  induction zs generalizing us with
  | nil =>
    cases us <;> simp [signedListDensity,shellCells,shellDensity,shellContains,shellDepth,blockSize]
  | cons z zs ih =>
    cases us with
    | nil => simp [signedListDensity,shellCells]
    | cons u us =>
      rw [signedListDensity,LazyDeviate.density_cell _ _ (hu u (by simp)),
        ih us (fun u hu' => hu u (List.mem_cons_of_mem _ hu'))]
      have he : shellCells (z::zs) = (u::us).map realCell ↔
          (z.negative,z.magnitude.1) = realCell u ∧ shellCells zs = us.map realCell := by
        change (z.negative,z.magnitude.1)::shellCells zs = realCell u::us.map realCell ↔ _
        constructor
        · exact List.cons.inj
        · rintro ⟨h₁,h₂⟩
          rw [h₁,h₂]
      simp only [List.map_cons,shellDensity_cons]
      by_cases hc : shellCells (z::zs) = realCell u::us.map realCell
      · have hh := he.mp hc
        simp only [ite_eq_left hc,ite_eq_left hh.1,ite_eq_left hh.2]
      · rw [ite_eq_right hc]
        by_cases ha : (z.negative,z.magnitude.1) = realCell u
        · have hb : shellCells zs ≠ us.map realCell := fun hb => hc (he.mpr ⟨ha,hb⟩)
          rw [ite_eq_left ha,ite_eq_right hb,mul_zero]
        · rw [ite_eq_right ha,zero_mul]

theorem shellContains_lower (zs : List LazyDeviate) :
    shellContains zs (zs.map fun z => (z.magnitude.2.lower : ℝ)) := by
  induction zs with
  | nil => exact .nil
  | cons z zs ih =>
    apply List.Forall₂.cons _ ih
    rw [UniformPrefix.contains_bounds]
    refine ⟨le_rfl,?_⟩
    have hw := z.magnitude.2.width
    have hp : (0 : ℝ) < 1/(blockSize z.magnitude.2.length : ℝ) := by
      have hz := z.magnitude.2.den_pos
      positivity
    linarith

theorem continuousShell_cells_zero (n delta r : Nat) (zs qs : List LazyDeviate)
    (k : Nat) (hz : 0 < zs.length) (hc : shellCells qs ≠ shellCells zs) :
    (continuousShell n delta r zs).law (k,qs) = 0 := by
  unfold law Sampling.denote
  apply tsum_eq_zero_iff.mpr
  intro t
  exact (hc (continuousShell_trace n delta r zs qs t.val
    (qs.map fun z => (z.magnitude.2.lower : ℝ)) k hz t.property (shellContains_lower qs)).1).elim

theorem realCell_sum (us : List ℝ) :
    (((us.map realCell).map Prod.snd).sum : ℝ) + (us.map realFraction).sum =
      (us.map abs).sum := by
  induction us with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    unfold realCell realFraction at *
    linarith

/-- Signed real density of a stopped shell. A successful trace
    cannot change the integer cells; the previous joint fractional law
    therefore applies to every nonzero signed coordinate. -/
theorem continuousShell_signed_density (n delta r : Nat) (hn : 0 < n)
    (zs : List LazyDeviate) (us : List ℝ) (hlen : zs.length = n) (k : Nat)
    (hu : ∀ u ∈ us, u ≠ 0)
    (hne : ((us.map abs).sum)/n+((delta-r : Nat) : ℝ)/delta ∉ Set.range (Int.cast : Int → ℝ)) :
    (∑' qs : List LazyDeviate, (continuousShell n delta r zs).law (k,qs)*signedListDensity qs us) =
      if (⌊((us.map abs).sum)/n+((delta-r : Nat) : ℝ)/delta⌋ : Int).toNat = k
      then signedListDensity zs us else 0 := by
  classical
  let p := continuousShell n delta r zs
  by_cases hc : shellCells zs = us.map realCell
  · have he : (staircaseMagnitudeSum zs : ℝ)+(us.map realFraction).sum = (us.map abs).sum := by
      rw [shellCells_magnitude,hc]
      exact realCell_sum us
    have hpoint (qs : List LazyDeviate) :
        p.law (k,qs)*signedListDensity qs us = p.law (k,qs)*shellDensity qs (us.map realFraction) := by
      by_cases hq : shellCells qs = shellCells zs
      · rw [signedListDensity_shell _ _ hu,ite_eq_left (hq.trans hc)]
      · rw [show p.law (k,qs) = 0 from continuousShell_cells_zero n delta r zs qs k (by omega) hq,
          zero_mul,zero_mul]
    change (∑' qs : List LazyDeviate, p.law (k,qs)*signedListDensity qs us) = _
    simp_rw [hpoint]
    rw [continuousShell_density n delta r hn zs (us.map realFraction) hlen k (by rwa [he]),
      he,signedListDensity_shell _ _ hu,ite_eq_left hc]
  · have hpoint (qs : List LazyDeviate) : p.law (k,qs)*signedListDensity qs us = 0 := by
      by_cases hq : shellCells qs = shellCells zs
      · rw [signedListDensity_shell _ _ hu,ite_eq_right (by rwa [hq]),mul_zero]
      · rw [show p.law (k,qs) = 0 from continuousShell_cells_zero n delta r zs qs k (by omega) hq,
          zero_mul]
    change (∑' qs : List LazyDeviate, p.law (k,qs)*signedListDensity qs us) = _
    simp_rw [hpoint]
    rw [tsum_zero,signedListDensity_shell _ _ hu,ite_eq_right hc]
    simp

noncomputable def jointDeviateDensity (n : Nat) (zs : List LazyDeviate) (u : Fin n → ℝ) : ℝ≥0∞ :=
  signedListDensity zs (List.ofFn u)

theorem jointDeviateDensity_measurable (n : Nat) (zs : List LazyDeviate) :
    Measurable (jointDeviateDensity n zs) := by
  by_cases h : zs.length = n
  · subst n
    have he : jointDeviateDensity zs.length zs = fun u =>
        ∏ i, (zs.get i).density (u i) := by
      funext u
      exact signedListDensity_ofFn zs u
    rw [he]
    exact measurable_fin_product _ (fun i => (zs.get i).measurable_density)
  · have he : jointDeviateDensity n zs = fun _ => 0 := by
      funext u
      exact signedListDensity_wrong_length _ _ (by simpa using h)
    rw [he]
    exact measurable_const

theorem jointDeviateDensity_integral (n : Nat) (zs : List LazyDeviate) (h : zs.length = n) :
    (∫⁻ u, jointDeviateDensity n zs u) = 1 := by
  subst n
  simp_rw [jointDeviateDensity,signedListDensity_ofFn,lintegral_fin_product _ (fun i =>
    (zs.get i).measurable_density),LazyDeviate.density_integral,Finset.prod_const_one]

theorem continuousShell_length_zero (n delta r : Nat) (zs qs : List LazyDeviate)
    (k : Nat) (hz : 0 < zs.length) (h : qs.length ≠ zs.length) :
    (continuousShell n delta r zs).law (k,qs) = 0 :=
  continuousShell_cells_zero n delta r zs qs k hz (fun he => h (by
    simpa only [shellCells_length] using congrArg List.length he))

theorem continuousShell_normalized (n delta r : Nat) (hn : 0 < n)
    (zs : List LazyDeviate) (hlen : zs.length = n) :
    (continuousShell n delta r zs).Normalized := by
  classical
  let p := continuousShell n delta r zs
  have hzero : ∀ᵐ u : Fin n → ℝ ∂volume, ∀ i, u i ≠ 0 := by
    apply ae_all_iff.mpr
    intro i
    exact MeasureTheory.Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i 0
  have hmass (a : Nat × List LazyDeviate) :
      p.law a * (∫⁻ u, jointDeviateDensity n a.2 u) = p.law a := by
    by_cases h : a.2.length = n
    · rw [jointDeviateDensity_integral _ _ h,mul_one]
    · rw [show p.law a = 0 from continuousShell_length_zero n delta r zs a.2 a.1 (by omega) (by simpa [hlen] using h),
        zero_mul]
  change (∑' a, p.law a) = 1
  calc
    _ = ∑' a : Nat × List LazyDeviate, ∫⁻ u, p.law a * jointDeviateDensity n a.2 u := by
      apply tsum_congr
      intro a
      rw [lintegral_const_mul _ (jointDeviateDensity_measurable n a.2),hmass]
    _ = ∫⁻ u, ∑' a : Nat × List LazyDeviate, p.law a * jointDeviateDensity n a.2 u := by
      symm
      exact lintegral_tsum (fun a => (measurable_const.mul (jointDeviateDensity_measurable n a.2)).aemeasurable)
    _ = ∫⁻ u, jointDeviateDensity n zs u := by
      apply lintegral_congr_ae
      filter_upwards [hzero,absSum_ae_noninteger n delta r hn] with u hu hne
      have hu' : ∀ v ∈ List.ofFn u, v ≠ 0 := by
        intro v hv
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
        exact hu i
      have he : ((List.ofFn u).map abs).sum = ∑ i, |u i| := by
        rw [List.map_ofFn,List.sum_ofFn]
        rfl
      have h (k : Nat) := continuousShell_signed_density n delta r hn zs (List.ofFn u)
        hlen k hu' (by rwa [he])
      change (∑' a : Nat × List LazyDeviate, p.law a * signedListDensity a.2 (List.ofFn u)) = signedListDensity zs (List.ofFn u)
      rw [tsum_prod']
      change (∑' k : Nat, ∑' qs : List LazyDeviate, (continuousShell n delta r zs).law (k,qs)*signedListDensity qs (List.ofFn u)) = _
      let k₀ := (⌊((List.ofFn u).map abs).sum/n+((delta-r : Nat) : ℝ)/delta⌋ : Int).toNat
      calc
        _ = ∑' k : Nat, if k₀ = k then signedListDensity zs (List.ofFn u) else 0 := tsum_congr h
        _ = _ := by
          rw [tsum_eq_single k₀]
          · simp
          · intro k hk
            exact ite_eq_right (Ne.symm hk)
    _ = 1 := jointDeviateDensity_integral n zs hlen

#print axioms continuousShell_normalized

end OpenDP.Compact.Sampler
