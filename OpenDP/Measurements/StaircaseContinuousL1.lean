module

public import OpenDP.Measurements.StaircaseContinuousLInf
public import OpenDP.Samplers.StaircaseContinuousL1AcceptedDensity

@[expose] public section

open scoped ENNReal BigOperators
open MeasureTheory
open FloatLib.Floats.Formats.BinaryInterchange

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

private theorem vectorNoise_length_zero (p : A → Sampler B) (xs : List A) (zs : List B)
    (h : xs.length ≠ zs.length) : (vectorNoise p xs).law zs = 0 := by
  classical
  induction xs generalizing zs with
  | nil =>
    cases zs with
    | nil => simp at h
    | cons z zs => simp [vectorNoise,Sampler.traverse_nil,Sampler.law_pure]
  | cons x xs ih =>
    cases zs with
    | nil =>
      simp [vectorNoise,Sampler.traverse_cons,Sampler.map,Sampler.law_bind,Sampler.law_pure]
    | cons z zs =>
      rw [vectorNoise_cons_output,ih zs (by simpa using h),mul_zero]

private theorem vectorNoise_fin (p : A → Sampler B) {n : Nat}
    (x : Fin n → A) (z : Fin n → B) :
    (vectorNoise p (List.ofFn x)).law (List.ofFn z) = ∏ i, (p (x i)).law (z i) := by
  classical
  induction n with
  | zero => simp [vectorNoise,Sampler.traverse_nil,Sampler.law_pure]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,vectorNoise_cons_output,Fin.prod_univ_succ]
    rw [ih]

theorem zip_ofFn {n : Nat} (a : Fin n → A) (b : Fin n → B) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn (fun i => (a i,b i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.zip_cons_cons,List.ofFn_succ,ih]

def floatL1RoundCoordinate [FloatCarrier A] (scale : Rat) (p : A × Sampler.LazyDeviate) :
    Sampler (Model (FloatCarrier.format (A := A)).val) :=
  match decodeLocation p.1 with
  | some loc => Sampler.roundDeviate (FloatCarrier.format (A := A)) loc scale p.2
  | none => Sampler.pure (FloatCarrier.encode p.1)

theorem floatL1RoundCoordinate_normalized [FloatCarrier A] (scale : Rat) (hs : scale ≠ 0)
    (p : A × Sampler.LazyDeviate) :
    (floatL1RoundCoordinate scale p).Normalized := by
  unfold floatL1RoundCoordinate
  split
  · exact Sampler.roundDeviate_normalized _ _ _ hs _
  · exact Sampler.pure_normalized _

noncomputable def floatL1Observation [FloatCarrier A] (scale : Rat) (a : A)
    (z : Model (FloatCarrier.format (A := A)).val) (u : ℝ) : ℝ≥0∞ :=
  match decodeLocation a with
  | some loc => Sampler.releaseWordIndicator (FloatCarrier.format (A := A)) z
      ((loc : ℝ)+(scale : ℝ)*u)
  | none => (Sampler.pure (FloatCarrier.encode a)).law z

theorem floatL1Observation_measurable [FloatCarrier A] (scale : Rat) (a : A)
    (z : Model (FloatCarrier.format (A := A)).val) :
    Measurable (floatL1Observation scale a z) := by
  unfold floatL1Observation
  split
  · apply (Sampler.releaseWordIndicator_measurable _ _).comp
    fun_prop
  · exact measurable_const

theorem floatL1RoundCoordinate_law [FloatCarrier A] (scale : Rat) (hs : scale ≠ 0)
    (a : A) (q : Sampler.LazyDeviate) (z : Model (FloatCarrier.format (A := A)).val) :
    (floatL1RoundCoordinate scale (a,q)).law z =
      ∫⁻ u, q.density u * floatL1Observation scale a z u := by
  unfold floatL1RoundCoordinate floatL1Observation
  cases h : decodeLocation a with
  | none =>
    rw [lintegral_mul_const _ q.measurable_density,q.density_integral,one_mul]
  | some loc =>
    exact Sampler.roundDeviate_word_law _ _ _ hs _ _

def continuousL1Scale (delta rd n : Nat) : Rat := (delta : Rat)/(rd*n)

theorem continuousL1Scale_pos (delta rd n : Nat) (hd : 0 < delta)
    (hrd : 0 < rd) (hn : 0 < n) : 0 < continuousL1Scale delta rd n := by
  unfold continuousL1Scale
  positivity

/-- Sample the joint staircase noise first. Only then refine the retained
    prefixes to round each coordinate at its actual input location. -/
def continuousL1Staircase [FloatCarrier A] (delta r rd en ed : Nat)
    (he : 0 < en) (hed : 0 < ed) (xs : List A) :
    Sampler (List (Model (FloatCarrier.format (A := A)).val)) :=
  if hn : 0 < xs.length then
    (Sampler.continuousL1Deviates xs.length delta r en ed hn he hed).bind fun qs =>
      vectorNoise (floatL1RoundCoordinate (continuousL1Scale delta rd xs.length)) (xs.zip qs)
  else Sampler.pure []

theorem continuousL1Staircase_normalized [FloatCarrier A] (delta r rd en ed : Nat)
    (hd : 0 < delta) (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed) (xs : List A) :
    (continuousL1Staircase delta r rd en ed he hed xs).Normalized := by
  unfold continuousL1Staircase
  split
  · rename_i hn
    apply Sampler.normalized_bind
    · exact Sampler.continuousL1Deviates_normalized _ _ _ _ _ _ _ _
    · intro qs
      exact vectorNoise_normalized _
        (floatL1RoundCoordinate_normalized _ (continuousL1Scale_pos delta rd _ hd hrd hn).ne') _
  · exact Sampler.pure_normalized _

private theorem continuousL1Proposal_length_zero (n delta r en ed : Nat)
    (hn : 0 < n) (he : 0 < en) (hed : 0 < ed) (k : Nat)
    (qs : List Sampler.LazyDeviate) (h : qs.length ≠ n) :
    (Sampler.continuousL1Proposal n delta r en ed hn he hed).law (k,qs) = 0 := by
  classical
  let p := Sampler.staircaseCells n en ed n hn he hed
  let f := Sampler.continuousShell n delta r
  change (p.bind f).law (k,qs) = 0
  rw [Sampler.law_bind]
  apply tsum_eq_zero_iff.mpr
  intro zs
  by_cases hz : zs.length = n
  · rw [show (f zs).law (k,qs) = 0 from Sampler.continuousShell_length_zero n delta r zs qs k (by omega)
      (by simpa [hz] using h),mul_zero]
  · rw [show p.law zs = 0 by simp [p,Sampler.staircaseCells_law,hz],zero_mul]

theorem continuousL1Deviates_length_zero (n delta r en ed : Nat)
    (hn : 0 < n) (he : 0 < en) (hed : 0 < ed)
    (qs : List Sampler.LazyDeviate) (h : qs.length ≠ n) :
    (Sampler.continuousL1Deviates n delta r en ed hn he hed).law qs = 0 := by
  classical
  unfold Sampler.continuousL1Deviates Sampler.map
  rw [Sampler.law_bind]
  apply tsum_eq_zero_iff.mpr
  rintro ⟨k,zs⟩
  by_cases hz : qs = zs
  · subst zs
    rw [Sampler.expTilt_law_ennreal _ _ _ _ (Sampler.continuousL1Proposal_normalized _ _ _ _ _ _ _ _),
      continuousL1Proposal_length_zero n delta r en ed hn he hed k qs h,zero_mul,ENNReal.zero_div,zero_mul]
  · simp [Sampler.law_pure,hz]

theorem continuousL1Staircase_length_zero [FloatCarrier A] (delta r rd en ed : Nat)
    (he : 0 < en) (hed : 0 < ed) (xs : List A)
    (zs : List (Model (FloatCarrier.format (A := A)).val)) (h : xs.length ≠ zs.length) :
    (continuousL1Staircase delta r rd en ed he hed xs).law zs = 0 := by
  classical
  unfold continuousL1Staircase
  split
  · rename_i hn
    rw [Sampler.law_bind]
    apply tsum_eq_zero_iff.mpr
    intro qs
    by_cases hq : qs.length = xs.length
    · have hh : (xs.zip qs).length ≠ zs.length := by simpa [List.length_zip,hq] using h
      rw [vectorNoise_length_zero _ _ _ hh,mul_zero]
    · rw [continuousL1Deviates_length_zero _ _ _ _ _ _ _ _ qs hq,zero_mul]
  · rename_i hn
    have hx : xs.length = 0 := by omega
    have hz : zs ≠ [] := by
      intro h'
      simp [h',hx] at h
    simp [Sampler.law_pure,hz]

noncomputable def floatL1ObservationFin [FloatCarrier A] (scale : Rat) {n : Nat}
    (x : Fin n → A) (z : Fin n → Model (FloatCarrier.format (A := A)).val)
    (u : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ i, floatL1Observation scale (x i) (z i) (u i)

theorem floatL1ObservationFin_measurable [FloatCarrier A] (scale : Rat) {n : Nat}
    (x : Fin n → A) (z : Fin n → Model (FloatCarrier.format (A := A)).val) :
    Measurable (floatL1ObservationFin scale x z) :=
  Sampler.measurable_fin_product _ (fun i => floatL1Observation_measurable scale (x i) (z i))

private theorem floatL1Conditional_fin [FloatCarrier A] (scale : Rat) (hs : scale ≠ 0)
    {n : Nat} (x : Fin n → A) (z : Fin n → Model (FloatCarrier.format (A := A)).val)
    (q : Fin n → Sampler.LazyDeviate) :
    (vectorNoise (floatL1RoundCoordinate scale) ((List.ofFn x).zip (List.ofFn q))).law (List.ofFn z) =
      ∫⁻ u, Sampler.jointDeviateDensity n (List.ofFn q) u * floatL1ObservationFin scale x z u := by
  rw [zip_ofFn,vectorNoise_fin]
  simp_rw [floatL1RoundCoordinate_law scale hs]
  rw [← Sampler.lintegral_fin_product (fun i u => (q i).density u * floatL1Observation scale (x i) (z i) u)
    (fun i => (q i).measurable_density.mul (floatL1Observation_measurable scale (x i) (z i)))]
  apply lintegral_congr
  intro u
  rw [Finset.prod_mul_distrib]
  congr 1
  have h : (List.ofFn q).length = n := by simp
  unfold Sampler.jointDeviateDensity floatL1ObservationFin
  have hd :
      Sampler.signedListDensity (List.ofFn q) (List.ofFn u) =
      ∏ i, (q i).density (u i) := by
    induction n with
    | zero => simp [Sampler.signedListDensity]
    | succ n ih =>
      rw [List.ofFn_succ,List.ofFn_succ,Sampler.signedListDensity,Fin.prod_univ_succ,ih]
  exact hd.symm

/-- The real density of the accepted latent sample determines the
    distribution of the actual rounded words, including saturation and
    deterministic preservation of exceptional input encodings. -/
theorem continuousL1Staircase_integral [FloatCarrier A] (delta r rd en ed n : Nat)
    (hn : 0 < n) (hd : 0 < delta) (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed) :
    ∃ c : ℝ≥0∞, ∀ (x : Fin n → A)
      (z : Fin n → Model (FloatCarrier.format (A := A)).val),
      (continuousL1Staircase delta r rd en ed he hed (List.ofFn x)).law (List.ofFn z) =
        ∫⁻ u, (c*ENNReal.ofReal (Real.exp (-(en : ℝ)*(Sampler.realShell n delta r (List.ofFn u) : ℝ)/ed))) *
          floatL1ObservationFin (continuousL1Scale delta rd n) x z u := by
  classical
  obtain ⟨c,hc⟩ := Sampler.continuousL1Deviates_joint_density n delta r en ed hn he hed
  refine ⟨c,?_⟩
  intro x z
  let p := Sampler.continuousL1Deviates n delta r en ed hn he hed
  let scale := continuousL1Scale delta rd n
  let G := floatL1ObservationFin scale x z
  have hs := (continuousL1Scale_pos delta rd n hd hrd hn).ne'
  have hg := floatL1ObservationFin_measurable scale x z
  have hpoint (qs : List Sampler.LazyDeviate) :
      p.law qs * (vectorNoise (floatL1RoundCoordinate scale) ((List.ofFn x).zip qs)).law (List.ofFn z) =
        p.law qs * ∫⁻ u, Sampler.jointDeviateDensity n qs u * G u := by
    by_cases hq : qs.length = n
    · let q : Fin n → Sampler.LazyDeviate := fun i => qs.get (Fin.cast hq.symm i)
      have heq : qs = List.ofFn q := by
        apply List.ext_get
        · simp [hq]
        · intro i hi hi'
          simp [q]
      rw [heq]
      rw [floatL1Conditional_fin scale hs x z q]
    · rw [show p.law qs = 0 from continuousL1Deviates_length_zero n delta r en ed hn he hed qs hq,zero_mul,zero_mul]
  unfold continuousL1Staircase
  simp only [List.length_ofFn,dite_eq_left hn]
  rw [Sampler.law_bind]
  change (∑' qs, p.law qs * (vectorNoise (floatL1RoundCoordinate scale) ((List.ofFn x).zip qs)).law (List.ofFn z)) = _
  simp_rw [hpoint]
  calc
    _ = ∑' qs : List Sampler.LazyDeviate, ∫⁻ u, p.law qs * (Sampler.jointDeviateDensity n qs u * G u) := by
      apply tsum_congr
      intro qs
      exact (lintegral_const_mul (p.law qs) (show Measurable (fun u => Sampler.jointDeviateDensity n qs u * G u) from
        (Sampler.jointDeviateDensity_measurable n qs).mul hg)).symm
    _ = ∫⁻ u, (∑' qs : List Sampler.LazyDeviate, p.law qs * Sampler.jointDeviateDensity n qs u) * G u := by
      simp_rw [← ENNReal.tsum_mul_right,mul_assoc]
      symm
      exact lintegral_tsum (fun qs =>
        (measurable_const.mul ((Sampler.jointDeviateDensity_measurable n qs).mul hg)).aemeasurable)
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hc] with u hu
      change (∑' qs, p.law qs * Sampler.jointDeviateDensity n qs u) * G u = _
      rw [show (∑' qs, p.law qs * Sampler.jointDeviateDensity n qs u) = _ from hu]

#print axioms continuousL1Staircase_normalized
#print axioms continuousL1Staircase_integral

end OpenDP
