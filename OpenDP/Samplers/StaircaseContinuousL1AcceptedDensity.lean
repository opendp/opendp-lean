module

public import OpenDP.Samplers.StaircaseContinuousL1Acceptance

@[expose] public section

open scoped ENNReal BigOperators
open MeasureTheory

namespace OpenDP.Compact.Sampler

set_option warningAsError true

/-- The accepted law expressed directly in nonnegative extended reals,
    for integration against conditional densities. -/
theorem expTilt_law_ennreal (p : Sampler A) (num : A → Nat) (den : Nat)
    (hd : 0 < den) (hp : p.Normalized) (a : A) :
    (expTilt p num den hd).law a =
      p.law a * ENNReal.ofReal (Real.exp (-(num a : ℝ)/den)) /
        ENNReal.ofReal (1 - ((expTiltProposal p num den hd).law (.inr ())).toReal) := by
  have hlt := expTiltProposal_reject_lt p num den hd hp
  have hf : (expTiltProposal p num den hd).law (.inr ()) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  have ha : 0 < 1 - ((expTiltProposal p num den hd).law (.inr ())).toReal := by
    have h := (ENNReal.toReal_lt_toReal hf (by simp : (1 : ℝ≥0∞) ≠ ∞)).2 hlt
    rw [ENNReal.toReal_one] at h
    linarith
  have he : (expTilt p num den hd).law a ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  have hpa : p.law a ≠ ∞ := ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  rw [← ENNReal.ofReal_toReal he,expTilt_law _ _ _ _ hp,
    ENNReal.ofReal_div_of_pos ha,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hpa]

private theorem map_expectation {A B : Type} (p : Sampler A) (f : A → B)
    (g : B → ℝ≥0∞) :
    (∑' b, (map f p).law b * g b) = ∑' a, p.law a * g (f a) := by
  classical
  unfold map
  simp_rw [law_bind,← ENNReal.tsum_mul_right,mul_assoc]
  rw [tsum_comm]
  apply tsum_congr
  intro a
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [tsum_eq_single (f a)]
  · simp [law_pure]
  · intro b hb
    simp [law_pure,hb]

theorem realFloorSum_le (n delta r : Nat) (hn : 0 < n) (us : List ℝ) :
    realFloorSum us ≤ n*(realShell n delta r us+1) := by
  have hsum := realCell_sum us
  change (realFloorSum us : ℝ)+(us.map realFraction).sum = _ at hsum
  have hfr : 0 ≤ (us.map realFraction).sum := by
    apply List.sum_nonneg
    intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    exact (realFraction_bounds u).1
  let x : ℝ := ((us.map abs).sum)/n+((delta-r : Nat) : ℝ)/delta
  have hx : 0 ≤ x := by
    have hs : 0 ≤ (us.map abs).sum := by linarith
    dsimp [x]
    positivity
  have hf : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
  have he : (realShell n delta r us : ℝ) = (⌊x⌋ : ℝ) := by
    change ((⌊x⌋.toNat : Nat) : ℝ) = _
    exact_mod_cast Int.toNat_of_nonneg hf
  have hlt := Int.lt_floor_add_one x
  have hn' : 0 < (n : ℝ) := by positivity
  have hc : 0 ≤ ((delta-r : Nat) : ℝ)/delta := by positivity
  have hh : (realFloorSum us : ℝ)/n < (realShell n delta r us : ℝ)+1 := by
    rw [he]
    have hm := div_le_div_of_nonneg_right (show (realFloorSum us : ℝ) ≤ (us.map abs).sum by linarith) hn'.le
    dsimp [x] at hlt
    linarith
  have hh' := (div_lt_iff₀ hn').mp hh
  exact_mod_cast (show (realFloorSum us : ℝ) ≤ (n : ℝ)*((realShell n delta r us : ℝ)+1) by
    rw [mul_comm]
    exact hh'.le)

theorem continuousL1Deviates_density (n delta r en ed : Nat)
    (hn : 0 < n) (he : 0 < en) (hed : 0 < ed) :
    ∃ c : ℝ≥0∞, ∀ us : List ℝ, us.length = n → (∀ u ∈ us, u ≠ 0) →
      ((us.map abs).sum)/n+((delta-r : Nat) : ℝ)/delta ∉ Set.range (Int.cast : Int → ℝ) →
      (∑' qs : List LazyDeviate,
        (continuousL1Deviates n delta r en ed hn he hed).law qs * signedListDensity qs us) =
      c * ENNReal.ofReal (Real.exp (-(en : ℝ)*(realShell n delta r us : ℝ)/ed)) := by
  classical
  let p := continuousL1Proposal n delta r en ed hn he hed
  let num := continuousL1Correction n en
  let hd := Nat.mul_pos hed hn
  let a := ENNReal.ofReal (1 - ((expTiltProposal p num (ed*n) hd).law (.inr ())).toReal)
  let C := staircaseCellConstant n en ed hn he hed ^ n
  refine ⟨C * ENNReal.ofReal (Real.exp (-(en : ℝ)/ed))/a,?_⟩
  intro us hl hu hne
  let k := realShell n delta r us
  let v := realFloorSum us
  let E (j : Nat) := ENNReal.ofReal (Real.exp (-((en*(n*(j+1)-v) : Nat) : ℝ)/(ed*n)))
  have hp := continuousL1Proposal_normalized n delta r en ed hn he hed
  unfold continuousL1Deviates
  rw [map_expectation,tsum_prod']
  have hpoint (j : Nat) (qs : List LazyDeviate) :
      (expTilt p num (ed*n) hd).law (j,qs) * signedListDensity qs us =
        (p.law (j,qs)*signedListDensity qs us) * (E j/a) := by
    rw [expTilt_law_ennreal _ _ _ _ hp]
    by_cases hz : signedListDensity qs us = 0
    · simp [hz]
    · have hc : shellCells qs = us.map realCell := by
        by_contra hc
        exact hz (by rw [signedListDensity_shell _ _ hu,ite_eq_right hc])
      have hv : staircaseMagnitudeSum qs = v := by
        rw [shellCells_magnitude,hc]
        rfl
      change (p.law (j,qs)*ENNReal.ofReal (Real.exp (-((en*(n*(j+1)-staircaseMagnitudeSum qs) : Nat) : ℝ)/((ed*n : Nat) : ℝ)))/a)*_ = _
      rw [Nat.cast_mul,hv]
      unfold E
      push_cast
      simp only [div_eq_mul_inv]
      ac_rfl
  change (∑' j : Nat, ∑' qs : List LazyDeviate, (expTilt p num (ed*n) hd).law (j,qs)*signedListDensity qs us) = _
  simp_rw [hpoint,ENNReal.tsum_mul_right]
  have hden (j : Nat) :
      (∑' qs : List LazyDeviate, p.law (j,qs)*signedListDensity qs us) =
        if k = j then C*ENNReal.ofReal (Real.exp (-(en : ℝ)*(v : ℝ)/(ed*n))) else 0 :=
    continuousL1Proposal_density n delta r en ed hn he hed us hl hu j hne
  simp_rw [hden]
  rw [tsum_eq_single k]
  · rw [ite_eq_left rfl]
    have hv : v ≤ n*(k+1) := realFloorSum_le n delta r hn us
    have hcalc :
      -(en : ℝ)*(v : ℝ)/(ed*n) +
        -((en*(n*(k+1)-v) : Nat) : ℝ)/(ed*n) =
      -(en : ℝ)/ed + -(en : ℝ)*(k : ℝ)/ed := by
      push_cast [Nat.cast_sub hv]
      have hn' : (n : ℝ) ≠ 0 := by positivity
      have hed' : (ed : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    unfold E
    calc
      _ = C * (ENNReal.ofReal (Real.exp (-(en : ℝ)*(v : ℝ)/(ed*n))) *
          ENNReal.ofReal (Real.exp (-((en*(n*(k+1)-v) : Nat) : ℝ)/(ed*n)))) / a := by
        simp only [div_eq_mul_inv]
        ac_rfl
      _ = C * ENNReal.ofReal (Real.exp (-(en : ℝ)/ed + -(en : ℝ)*(k : ℝ)/ed))/a := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,hcalc]
      _ = _ := by
        rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
        simp only [div_eq_mul_inv]
        ac_rfl
  · intro j hj
    simp [Ne.symm hj]

theorem continuousL1Deviates_joint_density (n delta r en ed : Nat)
    (hn : 0 < n) (he : 0 < en) (hed : 0 < ed) :
    ∃ c : ℝ≥0∞, ∀ᵐ u : Fin n → ℝ ∂volume,
      (∑' qs : List LazyDeviate,
        (continuousL1Deviates n delta r en ed hn he hed).law qs * jointDeviateDensity n qs u) =
      c * ENNReal.ofReal (Real.exp (-(en : ℝ)*(realShell n delta r (List.ofFn u) : ℝ)/ed)) := by
  obtain ⟨c,hc⟩ := continuousL1Deviates_density n delta r en ed hn he hed
  refine ⟨c,?_⟩
  have hzero : ∀ᵐ u : Fin n → ℝ ∂volume, ∀ i, u i ≠ 0 := by
    apply ae_all_iff.mpr
    intro i
    exact MeasureTheory.Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i 0
  filter_upwards [hzero,absSum_ae_noninteger n delta r hn] with u hu hne
  have hu' : ∀ v ∈ List.ofFn u, v ≠ 0 := by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact hu i
  have he' : ((List.ofFn u).map abs).sum = ∑ i, |u i| := by
    rw [List.map_ofFn,List.sum_ofFn]
    rfl
  exact hc (List.ofFn u) (by simp) hu' (by rwa [he'])

#print axioms continuousL1Deviates_joint_density

end OpenDP.Compact.Sampler
