module

public import OpenDP.Measurements.FloatMapAlignment

@[expose] public section

open scoped ENNReal
open FloatLib.Floats.Formats.BinaryInterchange

namespace OpenDP

open Compact (Sampler)
open Numerics

set_option warningAsError true

/-- Compare the canonical release to the threshold in the release format.
    The comparison is executable rational arithmetic. -/
def continuousThresholdKeep (fmt : ReleaseFormat) (threshold : Rat)
    (z : Model fmt.val) : Bool :=
  let t := (Model.toRat? (roundRelease fmt threshold)).getD 0
  let v := (Model.toRat? z).getD 0
  if threshold < 0 then decide (v < t) else decide (t < v)

def continuousThresholdAt (fmt : ReleaseFormat) (gaussian : Bool)
    (scale threshold x : Rat) : Sampler (Option (Model fmt.val)) :=
  if x = 0 then Sampler.pure none
  else Sampler.map (thresholdOutput (continuousThresholdKeep fmt threshold))
    (Sampler.continuousRelease fmt gaussian x scale)

theorem continuousThresholdAt_normalized (fmt : ReleaseFormat) (gaussian : Bool)
    (scale threshold x : Rat) (hs : 0 < scale) :
    (continuousThresholdAt fmt gaussian scale threshold x).Normalized := by
  unfold continuousThresholdAt
  split
  · exact Sampler.pure_normalized _
  · exact Sampler.map_normalized _ _
      (Sampler.continuousRelease_normalized fmt gaussian x scale (ne_of_gt hs))

/-- The strict comparison is equivalent to a measurable comparison of
    the real interpretations of the rounded words. -/
theorem continuousThresholdKeep_real (fmt : ReleaseFormat) (threshold : Rat)
    (z : Model fmt.val) :
    continuousThresholdKeep fmt threshold z =
      (if threshold < 0 then decide (Model.toReal z < releaseReal fmt (threshold : ℝ))
       else decide (releaseReal fmt (threshold : ℝ) < Model.toReal z)) := by
  unfold continuousThresholdKeep
  have ht := Model.cast_toRat_eq_toReal (roundRelease fmt threshold)
  have hz := Model.cast_toRat_eq_toReal z
  rw [roundRelease_real] at ht
  split
  · change decide (z.toRat?.getD 0 < (roundRelease fmt threshold).toRat?.getD 0) = _
    rw [← hz,← ht]
    by_cases h : z.toRat?.getD 0 < (roundRelease fmt threshold).toRat?.getD 0
    · have hr : ((z.toRat?.getD 0 : Rat) : ℝ) <
          (((roundRelease fmt threshold).toRat?.getD 0 : Rat) : ℝ) := by exact_mod_cast h
      simp only [h,hr,decide_true]
    · have hr : ¬ ((z.toRat?.getD 0 : Rat) : ℝ) <
          (((roundRelease fmt threshold).toRat?.getD 0 : Rat) : ℝ) := by exact_mod_cast h
      simp only [h,hr,decide_false]
  · change decide ((roundRelease fmt threshold).toRat?.getD 0 < z.toRat?.getD 0) = _
    rw [← ht,← hz]
    by_cases h : (roundRelease fmt threshold).toRat?.getD 0 < z.toRat?.getD 0
    · have hr : (((roundRelease fmt threshold).toRat?.getD 0 : Rat) : ℝ) <
          ((z.toRat?.getD 0 : Rat) : ℝ) := by exact_mod_cast h
      simp only [h,hr,decide_true]
    · have hr : ¬ (((roundRelease fmt threshold).toRat?.getD 0 : Rat) : ℝ) <
          ((z.toRat?.getD 0 : Rat) : ℝ) := by exact_mod_cast h
      simp only [h,hr,decide_false]

def continuousThresholdTailUpper (gaussian : Bool) (scale gap : Rat) : Rat :=
  min 1 (max 0 (shiftedExpUpper (if gaussian then -(gap/scale)^2/2 else -(gap/scale))))

theorem continuousThresholdAt_suppression (fmt : ReleaseFormat) (gaussian : Bool)
    (scale threshold x a : Rat) (hs : 0 < scale) (hx : |x| ≤ a)
    (ht : a ≤ |threshold|) :
    1-slack (continuousThresholdTailUpper gaussian scale (|threshold|-a)) ≤
      (continuousThresholdAt fmt gaussian scale threshold x).law none := by
  classical
  let p := Sampler.continuousRelease fmt gaussian x scale
  let t := releaseReal fmt (threshold : ℝ)
  let upper := decide (0 ≤ threshold)
  let g : ℝ → ℝ≥0∞ := fun r => if (if upper then t < r else r < t) then 1 else 0
  have hg : Measurable g := by
    cases hu : upper
    · simp only [g,hu,Bool.false_eq_true,ite_false]
      exact measurable_const.indicator (measurableSet_Iio (a := t))
    · simp only [g,hu,ite_true]
      exact measurable_const.indicator (measurableSet_Ioi (a := t))
  have hg1 (r : ℝ) : g r ≤ 1 := by
    change (if (if upper then t < r else r < t) then (1 : ℝ≥0∞) else 0) ≤ 1
    by_cases h : (if upper then t < r else r < t)
    · simp only [h,ite_true,le_refl]
    · simp only [h,ite_false]
      exact zero_le
  have hkeep (r : ℝ) (h : g r ≠ 0) :
      if upper then t < r else r < t := by
    change (if (if upper then t < r else r < t) then (1 : ℝ≥0∞) else 0) ≠ 0 at h
    by_contra hn
    apply h
    simp only [hn,ite_false]
  have hloc : if upper then x ≤ threshold else threshold ≤ x := by
    by_cases h : 0 ≤ threshold
    · simpa [upper,h] using (le_abs_self x).trans (hx.trans (by simpa [abs_of_nonneg h] using ht))
    · have hneg : threshold < 0 := lt_of_not_ge h
      have hx' := (abs_le.mp (hx.trans ht)).1
      simpa [upper,h,abs_of_neg hneg] using hx'
  have hsum : Law.mass p.law (continuousThresholdKeep fmt threshold) =
      ∑' r : Model fmt.val, p.law r*g (Model.toReal r) := by
    unfold Law.mass
    apply tsum_congr
    intro r
    rw [continuousThresholdKeep_real]
    by_cases h : threshold < 0
    · have hn : ¬ 0 ≤ threshold := not_le_of_gt h
      simp only [h,ite_true,upper,hn,decide_false,Bool.false_eq_true,ite_false,g,t]
      split <;> simp_all
    · have hn : 0 ≤ threshold := le_of_not_gt h
      simp only [h,ite_false,upper,hn,decide_true,ite_true,g,t]
      split <;> simp_all
  have hmass := Sampler.continuousRelease_threshold_bound fmt gaussian upper x threshold scale hs
    hloc g hg hg1 hkeep
  have ha : 0 ≤ a := (abs_nonneg x).trans hx
  have hgap : 0 ≤ |threshold|-a := sub_nonneg.mpr ht
  have hd : |threshold|-a ≤ |x-threshold| := by
    have h := abs_add_le (threshold-x) x
    rw [sub_add_cancel,abs_sub_comm threshold x] at h
    linarith
  have hreal : ((|threshold|-a : Rat) : ℝ) / (scale : ℝ) ≤
      |((x : ℝ)-(threshold : ℝ))/(scale : ℝ)| := by
    rw [abs_div,abs_of_pos (by exact_mod_cast hs : 0 < (scale : ℝ))]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hd) (by positivity)
  have hbound : Law.mass p.law (continuousThresholdKeep fmt threshold) ≤
      slack (continuousThresholdTailUpper gaussian scale (|threshold|-a)) := by
    rw [hsum]
    unfold continuousThresholdTailUpper slack
    rw [Rat.cast_min,Rat.cast_max,Rat.cast_one,Rat.cast_zero,ENNReal.ofReal_min]
    apply le_min
    · rw [← hsum]
      simpa using Law.mass_le_one_of_probability p.law
        (Sampler.continuousRelease_normalized fmt gaussian x scale (ne_of_gt hs)) _
    · apply hmass.trans
      apply ENNReal.ofReal_le_ofReal
      apply le_trans _ (le_max_right _ _)
      apply le_trans _ (shiftedExpUpper_sound _)
      apply Real.exp_le_exp.mpr
      push_cast at hreal
      cases gaussian
      · simp only [Bool.false_eq_true,ite_false]
        push_cast
        linarith
      · simp only [ite_true]
        push_cast
        have hh : 0 ≤ ((|threshold|-a : Rat) : ℝ)/(scale : ℝ) :=
          div_nonneg (by exact_mod_cast hgap) (by positivity)
        push_cast at hh
        have hsq := pow_le_pow_left₀ hh hreal 2
        rw [sq_abs] at hsq
        linarith
  unfold continuousThresholdAt
  split
  · simp only [Sampler.law_pure,ite_true]
    exact tsub_le_self
  · exact (tsub_le_tsub_left hbound 1).trans
      (thresholdOutput_suppression p
        (Sampler.continuousRelease_normalized fmt gaussian x scale (ne_of_gt hs)) _)

/-- Coordinate zCDP is preserved by thresholding whenever both inputs
    belong to the shared support. -/
theorem continuousThresholdAt_zCDP (fmt : ReleaseFormat) (scale threshold x y : Rat)
    (hs : 0 < scale) (hx : x ≠ 0) (hy : y ≠ 0) :
    ZCDP.Holds ((x-y)^2/(2*scale^2))
      (continuousThresholdAt fmt true scale threshold x).law
      (continuousThresholdAt fmt true scale threshold y).law := by
  let p := Sampler.continuousRelease fmt true x scale
  let q := Sampler.continuousRelease fmt true y scale
  let f := thresholdOutput (continuousThresholdKeep fmt threshold)
  have hp := Sampler.continuousRelease_normalized fmt true x scale (ne_of_gt hs)
  have hq := Sampler.continuousRelease_normalized fmt true y scale (ne_of_gt hs)
  have hz := Sampler.continuousGaussian_zCDP fmt x y scale (ne_of_gt hs)
  simp only [continuousThresholdAt,hx,hy,ite_false,Sampler.map_law_push]
  refine ⟨hz.1,fun z => ⟨ne_top_of_le_ne_top (by simp) (Law.push_mass_le_one p.law hp f z),
    ne_top_of_le_ne_top (by simp) (Law.push_mass_le_one q.law hq f z)⟩,?_⟩
  intro alpha ha
  exact (renyiMoment_push p.law q.law hp hq f alpha ha).trans (hz.2.2 alpha ha)

theorem continuousThresholdAt_point (fmt : ReleaseFormat) (scale threshold x y : Rat)
    (hs : 0 < scale) (hx : x ≠ 0) (hy : y ≠ 0) (z : Option (Model fmt.val)) :
    (continuousThresholdAt fmt false scale threshold x).law z ≤
      ENNReal.ofReal (Real.exp ((|x-y|/scale : Rat) : ℝ)) *
        (continuousThresholdAt fmt false scale threshold y).law z := by
  classical
  simp only [continuousThresholdAt,hx,hy,ite_false,Sampler.map_law_push]
  unfold Law.push
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro a
  by_cases he : thresholdOutput (continuousThresholdKeep fmt threshold) a = z
  · simp only [he,ite_true]
    have h := Sampler.continuousLaplace_point fmt x y scale (ne_of_gt hs) a
    rw [abs_div,abs_of_pos (by exact_mod_cast hs : 0 < (scale : ℝ))] at h
    push_cast
    exact h
  · simp [he]

/-- Nonfinite words remain fixed under noise. A shared infinity has zero
    cost; an exclusive infinity has no finite partition radius. -/
def floatThresholdAt (fmt : ReleaseFormat) (gaussian : Bool)
    (scale threshold : Rat) (x : FloatMapLocation fmt) : Sampler (Option (Model fmt.val)) :=
  match x with
  | .inl q => if q = 0 then Sampler.pure none
      else if scale = 0 then Sampler.pure (thresholdOutput
        (continuousThresholdKeep fmt threshold) (roundRelease fmt q))
      else continuousThresholdAt fmt gaussian scale threshold q
  | .inr z => Sampler.pure
      (if (if threshold < 0 then z = Model.negInf fmt.val else z = Model.posInf fmt.val)
       then some z else none)

theorem floatThresholdAt_normalized (fmt : ReleaseFormat) (gaussian : Bool)
    (scale threshold : Rat) (hs : 0 ≤ scale) (x : FloatMapLocation fmt) :
    (floatThresholdAt fmt gaussian scale threshold x).Normalized := by
  cases x with
  | inl q =>
    by_cases hq : q = 0
    · simp only [floatThresholdAt,hq,ite_true]
      exact Sampler.pure_normalized _
    · by_cases hs0 : scale = 0
      · simp only [floatThresholdAt,hq,hs0,ite_false,ite_true]
        exact Sampler.pure_normalized _
      · simp only [floatThresholdAt,hq,hs0,ite_false]
        exact continuousThresholdAt_normalized fmt gaussian scale threshold q
          (lt_of_le_of_ne hs (Ne.symm hs0))
  | inr z => exact Sampler.pure_normalized _

theorem floatThresholdAt_suppression (fmt : ReleaseFormat) (gaussian : Bool)
    (scale threshold a : Rat) (hs : 0 < scale) (ht : a ≤ |threshold|)
    (x : FloatMapLocation fmt) (h : ∃ c, floatMapLocationDistance x 0 = some c ∧ c ≤ a) :
    1-slack (continuousThresholdTailUpper gaussian scale (|threshold|-a)) ≤
      (floatThresholdAt fmt gaussian scale threshold x).law none := by
  obtain ⟨c,hc,ha⟩ := h
  cases x with
  | inl q =>
    have he : |q| = c := by simpa [floatMapLocationDistance] using hc
    by_cases hz : q = 0
    · simp only [floatThresholdAt,hz,ite_true,Sampler.law_pure]
      exact tsub_le_self
    · simpa only [floatThresholdAt,hz,ne_of_gt hs,ite_false] using
        continuousThresholdAt_suppression fmt gaussian scale threshold q a hs
          (by rw [he]; exact ha) ht
  | inr z => simp [floatMapLocationDistance] at hc

theorem floatThresholdAt_zCDP (fmt : ReleaseFormat) (scale threshold : Rat)
    (hs : 0 < scale) (x y : FloatMapLocation fmt) (hx : x ≠ 0) (hy : y ≠ 0)
    (c : Rat) (hc : floatMapLocationDistance x y = some c) :
    ZCDP.Holds (c^2/(2*scale^2))
      (floatThresholdAt fmt true scale threshold x).law
      (floatThresholdAt fmt true scale threshold y).law := by
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      have ha : a ≠ 0 := fun he => hx (congrArg Sum.inl he)
      have hb : b ≠ 0 := fun he => hy (congrArg Sum.inl he)
      have he : |a-b| = c := Option.some.inj hc
      subst c
      simpa only [floatThresholdAt,ha,hb,ne_of_gt hs,ite_false,sq_abs] using
        continuousThresholdAt_zCDP fmt scale threshold a b hs ha hb
    | inr b => simp [floatMapLocationDistance] at hc
  | inr a =>
    cases y with
    | inl b => simp [floatMapLocationDistance] at hc
    | inr b =>
      change (if a = b then some 0 else none) = some c at hc
      by_cases he : a = b
      · subst b
        simp only [ite_true] at hc
        have hz : c = 0 := (Option.some.inj hc).symm
        subst c
        exact same_pure_zCDP _ _ (by positivity)
      · simp [he] at hc

theorem floatThresholdAt_point (fmt : ReleaseFormat) (scale threshold : Rat)
    (hs : 0 < scale) (x y : FloatMapLocation fmt) (hx : x ≠ 0) (hy : y ≠ 0)
    (c : Rat) (hc : floatMapLocationDistance x y = some c) (z : Option (Model fmt.val)) :
    (floatThresholdAt fmt false scale threshold x).law z ≤
      ENNReal.ofReal (Real.exp ((c/scale : Rat) : ℝ)) *
        (floatThresholdAt fmt false scale threshold y).law z := by
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      have ha : a ≠ 0 := fun he => hx (congrArg Sum.inl he)
      have hb : b ≠ 0 := fun he => hy (congrArg Sum.inl he)
      have he : |a-b| = c := Option.some.inj hc
      subst c
      simpa only [floatThresholdAt,ha,hb,ne_of_gt hs,ite_false] using
        continuousThresholdAt_point fmt scale threshold a b hs ha hb z
    | inr b => simp [floatMapLocationDistance] at hc
  | inr a =>
    cases y with
    | inl b => simp [floatMapLocationDistance] at hc
    | inr b =>
      change (if a = b then some 0 else none) = some c at hc
      by_cases he : a = b
      · subst b
        simp only [ite_true] at hc
        have hz : c = 0 := (Option.some.inj hc).symm
        subst c
        simp
      · simp [he] at hc

/-- A common uniform bound on exclusive keys, independent of distribution.
    Each shared coordinate contributes its exact metric cost. -/
theorem floatThresholdAligned_mixture (fmt : ReleaseFormat) (gaussian : Bool)
    (scale threshold : Rat) (hs : 0 < scale) (xs : List A)
    (left right : A → FloatMapLocation fmt) (l0 : Nat) (lp linf : Rat)
    (ht : linf ≤ |threshold|)
    (hcost : (xs.map (fun a => (floatMapLocationDistance (left a) (right a)).getD 0 ^
      (if gaussian then 2 else 1 : Nat))).sum ≤ lp^(if gaussian then 2 else 1 : Nat))
    (hcount : (xs.filter (fun a => decide (left a ≠ right a))).length ≤ l0)
    (hcap : ∀ a ∈ xs, ∃ c, floatMapLocationDistance (left a) (right a) = some c ∧ c ≤ linf) :
    let noise := floatThresholdAt fmt gaussian scale threshold
    let d := repeatedSlackUpper (continuousThresholdTailUpper gaussian scale (|threshold|-linf)) l0
    WithMixture d (vectorNoise (noise ∘ left) xs).law (vectorNoise (noise ∘ right) xs).law
      (if gaussian then ZCDP.Holds (lp^2/(2*scale^2))
       else fun p q => ∀ event, Law.mass p event ≤
         ENNReal.ofReal (Real.exp ((lp/scale : Rat) : ℝ))*Law.mass q event) := by
  classical
  let noise := floatThresholdAt fmt gaussian scale threshold
  let tail := continuousThresholdTailUpper gaussian scale (|threshold|-linf)
  let cost (a : A) := (floatMapLocationDistance (left a) (right a)).getD 0
  let shared (a : A) := decide (left a ≠ 0 ∧ right a ≠ 0)
  have hnrm := floatThresholdAt_normalized fmt gaussian scale threshold hs.le
  have hz : (noise 0).law none = 1 := by simp [noise,floatThresholdAt,Sampler.law_pure]
  refine thresholdUniform_mixture noise left right xs tail l0
    (le_min (by norm_num) (le_max_left _ _)) (min_le_left _ _) hnrm hz hcount ?_ ?_ _ ?_
  · intro a ha _ h
    exact floatThresholdAt_suppression fmt gaussian scale threshold linf hs ht (left a)
      (by simpa only [h] using hcap a ha)
  · intro a ha _ h
    exact floatThresholdAt_suppression fmt gaussian scale threshold linf hs ht (right a)
      (by simpa only [h,floatMapLocationDistance_comm 0 (right a)] using hcap a ha)
  · cases gaussian
    · simp only [Bool.false_eq_true,ite_false,pow_one] at hcost ⊢
      let k (a : A) (_ : A) := ((cost a/scale : Rat) : ℝ)
      have hsum (ys : List A) : (List.zipWith k ys ys).sum =
          (((ys.map cost).sum / scale : Rat) : ℝ) := by
        induction ys with
        | nil => simp [k]
        | cons a ys ih =>
          simp only [List.zipWith,List.sum_cons,List.map_cons,ih,k]
          push_cast
          ring
      have hzip (ys : List A) (a b : A) (h : (a,b) ∈ ys.zip ys) : a = b ∧ a ∈ ys := by
        induction ys with
        | nil => simp at h
        | cons c ys ih =>
          simp only [List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at h
          rcases h with ⟨ha,hb⟩ | h
          · exact ⟨ha.trans hb.symm,by simp [ha]⟩
          · obtain ⟨he,hm⟩ := ih h
            exact ⟨he,List.mem_cons_of_mem _ hm⟩
      intro event
      apply Law.mass_le_mul
      intro z
      have h := vectorPointBoundWith
        (fun a => if shared a then noise (left a) else Sampler.pure none)
        (fun a => if shared a then noise (right a) else Sampler.pure none)
        k xs xs rfl (by
          intro a b hab v
          obtain ⟨he,ha⟩ := hzip xs a b hab
          subst b
          cases hsh : shared a with
          | true =>
            obtain ⟨hl,hr⟩ : left a ≠ 0 ∧ right a ≠ 0 := of_decide_eq_true hsh
            obtain ⟨c,hc,_⟩ := hcap a ha
            simpa only [shared,hsh,ite_true,k,cost,hc,Option.getD_some] using
              floatThresholdAt_point fmt scale threshold hs (left a) (right a) hl hr c hc v
          | false =>
            simp only [Bool.false_eq_true,ite_false]
            have hnonneg : 0 ≤ k a a := by
              dsimp [k]
              exact_mod_cast div_nonneg (floatMapLocationDistance_nonneg _ _) hs.le
            have hfac : 1 ≤ ENNReal.ofReal (Real.exp (k a a)) := by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hnonneg)
            simpa only [one_mul] using mul_le_mul' hfac
              (le_refl ((Sampler.pure (none : Option (Model fmt.val))).law v))) z
      rw [hsum] at h
      apply h.trans
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact_mod_cast div_le_div_of_nonneg_right hcost hs.le
    · simp only [ite_true] at hcost ⊢
      let k (a : A) : Rat := cost a ^ 2 / (2*scale^2)
      have hsum (ys : List A) : (ys.map k).sum =
          (ys.map (fun a => cost a^2)).sum/(2*scale^2) := by
        induction ys with
        | nil => simp [k]
        | cons a ys ih =>
          simp only [List.map_cons,List.sum_cons]
          rw [ih]
          unfold k
          ring
      refine thresholdSharedZCDP_bound (noise ∘ left) (noise ∘ right) shared xs k
        (lp^2/(2*scale^2)) (fun _ _ => by unfold k; positivity)
        (by rw [hsum]; exact div_le_div_of_nonneg_right hcost (by positivity)) ?_
      intro a ha hsh
      obtain ⟨hl,hr⟩ : left a ≠ 0 ∧ right a ≠ 0 := of_decide_eq_true hsh
      obtain ⟨c,hc,_⟩ := hcap a ha
      simpa only [Function.comp_apply,k,cost,hc,Option.getD_some] using
        floatThresholdAt_zCDP fmt scale threshold hs (left a) (right a) hl hr c hc

end OpenDP
