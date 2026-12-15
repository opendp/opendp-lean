module

public import OpenDP.Measurements.CanonicalMeasure

@[expose] public section

namespace OpenDP.Canonical

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

set_option warningAsError true

theorem convex_increment (f : ℝ → ℝ) (S : Set ℝ) (hf : ConvexOn ℝ S f)
    (x y d : ℝ) (hxy : x ≤ y) (hd : 0 ≤ d) (hx : x ∈ S) (hy : y+d ∈ S) :
    f y-f x ≤ f (y+d)-f (x+d) := by
  by_cases h : x = y+d
  · have he : x = y := by linarith
    rw [he,sub_self,sub_self]
  · have hL : 0 < y+d-x := by
      have hle : x ≤ y+d := by linarith
      exact sub_pos.mpr (lt_of_le_of_ne hle h)
    let a := (y-x)/(y+d-x)
    let b := d/(y+d-x)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hxy) hL.le
    have hb : 0 ≤ b := div_nonneg hd hL.le
    have hab : a+b = 1 := by
      dsimp [a,b]
      field_simp; ring
    have h1 := hf.2 hx hy hb ha (by linarith : b+a = 1)
    have h2 := hf.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h1 h2
    have e1 : b*x+a*(y+d) = y := by
      dsimp [a,b]
      field_simp; ring
    have e2 : a*x+b*(y+d) = x+d := by
      dsimp [a,b]
      field_simp; ring
    rw [e1] at h1
    rw [e2] at h2
    have hsum := congrArg (fun t : ℝ => t*(f x+f (y+d))) hab
    linarith

theorem concave_increment (f : ℝ → ℝ) (S : Set ℝ) (hf : ConcaveOn ℝ S f)
    (x y d : ℝ) (hxy : x ≤ y) (hd : 0 ≤ d) (hx : x ∈ S) (hy : y+d ∈ S) :
    f (y+d)-f (x+d) ≤ f y-f x := by
  have h := convex_increment (-f) S hf.neg x y d hxy hd hx hy
  simp only [Pi.neg_apply] at h
  linarith

noncomputable def shiftStieltjes (s : Constraints ℝ) (hs : s.Valid)
    (hc : s.fixed < 1/2) (d : ℝ) : StieltjesFunction ℝ :=
  ⟨fun x => cdf s (x+d),fun _ _ h => cdf_mono s (add_le_add_left h _),
    fun _ => ((cdf_continuous s hs hc).comp
      (continuous_id.add continuous_const)).continuousAt.continuousWithinAt⟩

theorem shiftStieltjes_continuous (s : Constraints ℝ) (hs : s.Valid)
    (hc : s.fixed < 1/2) (d : ℝ) : Continuous (shiftStieltjes s hs hc d) := by
  change Continuous (fun x => cdf s (x+d))
  exact (cdf_continuous s hs hc).comp (continuous_id.add continuous_const)

noncomputable def clipLeft (f : StieltjesFunction ℝ) (hf : Continuous f) (b : ℝ) :
    StieltjesFunction ℝ :=
  ⟨fun x => f (min x b),fun _ _ h => f.mono (min_le_min h le_rfl),
    fun _ => (hf.comp (continuous_id.min continuous_const)).continuousAt.continuousWithinAt⟩

noncomputable def clipRight (f : StieltjesFunction ℝ) (hf : Continuous f) (b : ℝ) :
    StieltjesFunction ℝ :=
  ⟨fun x => f (max x b),fun _ _ h => f.mono (max_le_max h le_rfl),
    fun _ => (hf.comp (continuous_id.max continuous_const)).continuousAt.continuousWithinAt⟩

theorem clipLeft_continuous (f : StieltjesFunction ℝ) (hf : Continuous f) (b : ℝ) :
    Continuous (clipLeft f hf b) :=
  hf.comp (continuous_id.min continuous_const)

theorem clipRight_continuous (f : StieltjesFunction ℝ) (hf : Continuous f) (b : ℝ) :
    Continuous (clipRight f hf b) :=
  hf.comp (continuous_id.max continuous_const)

theorem clipLeft_measure (f : StieltjesFunction ℝ) (hf : Continuous f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (hlim : Tendsto f atBot (𝓝 0))
    (b : ℝ) : (clipLeft f hf b).measure = f.measure.restrict (Iic b) := by
  let g := clipLeft f hf b
  have hg : Tendsto g atBot (𝓝 0) := by
    apply hlim.congr'
    apply eventually_atBot.mpr
    refine ⟨b,fun x hx => ?_⟩
    change f x = f (min x b)
    rw [min_eq_left hx]
  let : IsFiniteMeasure g.measure := g.isFiniteMeasure_of_forall_abs_le
    (fun x => by change |f (min x b)| ≤ 1; rw [abs_of_nonneg (h0 _)]; exact h1 _)
  change g.measure = f.measure.restrict (Iic b)
  apply Measure.ext_of_Iic
  intro x
  rw [StieltjesFunction.measure_Iic g hg,Measure.restrict_apply measurableSet_Iic]
  have he : Iic x ∩ Iic b = Iic (min x b) := by ext z; simp
  rw [he,StieltjesFunction.measure_Iic f hlim]
  rfl

theorem clipRight_measure (f : StieltjesFunction ℝ) (hf : Continuous f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (b : ℝ) :
    (clipRight f hf b).measure = f.measure.restrict (Ioi b) := by
  let g := clipRight f hf b
  have hg : Tendsto g atBot (𝓝 (f b)) := by
    apply tendsto_const_nhds.congr'
    apply eventually_atBot.mpr
    refine ⟨b,fun x hx => ?_⟩
    change f b = f (max x b)
    rw [max_eq_right hx]
  let : IsFiniteMeasure g.measure := g.isFiniteMeasure_of_forall_abs_le
    (fun x => by change |f (max x b)| ≤ 1; rw [abs_of_nonneg (h0 _)]; exact h1 _)
  change g.measure = f.measure.restrict (Ioi b)
  apply Measure.ext_of_Iic
  intro x
  rw [StieltjesFunction.measure_Iic g hg,Measure.restrict_apply measurableSet_Iic]
  have he : Iic x ∩ Ioi b = Ioc b x := by ext z; simp [and_comm]
  rw [he,StieltjesFunction.measure_Ioc]
  change ENNReal.ofReal (f (max x b)-f b) = ENNReal.ofReal (f x-f b)
  rcases le_total x b with h | h
  · rw [max_eq_right h,sub_self,ENNReal.ofReal_zero,
      ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (f.mono h))]
  · rw [max_eq_left h]

theorem stieltjes_le_of_sub_mono (f g : StieltjesFunction ℝ)
    (hf : Continuous f) (hg : Continuous g) (h : Monotone (fun x => g x-f x)) :
    f.measure ≤ g.measure := by
  let k : StieltjesFunction ℝ :=
    ⟨fun x => g x-f x,h,fun _ => (hg.sub hf).continuousAt.continuousWithinAt⟩
  have he : f+k = g := by
    ext x
    change f x+(g x-f x) = g x
    ring
  have hm : f.measure+k.measure = g.measure := by
    calc
      _ = (f+k).measure := (StieltjesFunction.measure_add f k).symm
      _ = _ := congrArg (fun q : StieltjesFunction ℝ => q.measure) he
  rw [← hm]
  intro E
  rw [add_apply]
  exact le_add_right le_rfl

theorem cdf_shift_clipLeft_le (s : Constraints ℝ) (hs : s.Valid)
    (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2) (d : ℝ) (_hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (clipLeft (shiftStieltjes s hs hc d) (shiftStieltjes_continuous s hs hc d) (-(1/2))).measure ≤
      (clipLeft (shiftStieltjes s hs hc 1) (shiftStieltjes_continuous s hs hc 1) (-(1/2))).measure := by
  apply stieltjes_le_of_sub_mono _ _ (clipLeft_continuous _ _ _) (clipLeft_continuous _ _ _)
  intro x y hxy
  let u := min x (-(1/2) : ℝ)
  let v := min y (-(1/2) : ℝ)
  have huv : u ≤ v := min_le_min hxy le_rfl
  have hv : v ≤ -(1/2) := min_le_right _ _
  have hu : u ≤ -(1/2) := huv.trans hv
  have h := convex_increment (cdf s) (Iic (1/2)) (cdf_convex_left s hs hc0 hc)
    (u+d) (v+d) (1-d) (by linarith) (by linarith)
    (by change u+d ≤ 1/2; linarith) (by change v+d+(1-d) ≤ 1/2; linarith)
  rw [show v+d+(1-d) = v+1 by ring,show u+d+(1-d) = u+1 by ring] at h
  dsimp [clipLeft, shiftStieltjes]
  change cdf s (u+1)-cdf s (u+d) ≤ cdf s (v+1)-cdf s (v+d)
  linarith

theorem cdf_shift_clipRight_le (s : Constraints ℝ) (hs : s.Valid)
    (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2) (d : ℝ) (hd : 0 ≤ d) :
    (clipRight (shiftStieltjes s hs hc d) (shiftStieltjes_continuous s hs hc d) (-(1/2))).measure ≤
      (clipRight (shiftStieltjes s hs hc 0) (shiftStieltjes_continuous s hs hc 0) (-(1/2))).measure := by
  apply stieltjes_le_of_sub_mono _ _ (clipRight_continuous _ _ _) (clipRight_continuous _ _ _)
  intro x y hxy
  let u := max x (-(1/2) : ℝ)
  let v := max y (-(1/2) : ℝ)
  have huv : u ≤ v := max_le_max hxy le_rfl
  have hu : -(1/2) ≤ u := le_max_right _ _
  have hv : -(1/2) ≤ v := hu.trans huv
  have h := concave_increment (cdf s) (Ici (-(1/2))) (cdf_concave_right s hs hc0 hc)
    u v d huv hd hu (by change -(1/2) ≤ v+d; linarith)
  dsimp [clipRight, shiftStieltjes]
  change cdf s (u+0)-cdf s (u+d) ≤ cdf s (v+0)-cdf s (v+d)
  rw [add_zero,add_zero]
  linarith

theorem shiftStieltjes_atBot (s : Constraints ℝ) (hs : s.Valid)
    (hc : s.fixed < 1/2) (d : ℝ) : Tendsto (shiftStieltjes s hs hc d) atBot (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x+d) atBot atBot :=
    tendsto_atBot.2 (fun b => eventually_atBot.2 ⟨b-d,fun x hx => by linarith⟩)
  exact (cdf_atBot s hs hc).comp ht

theorem shiftStieltjes_atTop (s : Constraints ℝ) (hs : s.Valid)
    (hc : s.fixed < 1/2) (d : ℝ) : Tendsto (shiftStieltjes s hs hc d) atTop (𝓝 1) := by
  have ht : Tendsto (fun x : ℝ => x+d) atTop atTop :=
    tendsto_atTop.2 (fun b => eventually_atTop.2 ⟨b-d,fun x hx => by linarith⟩)
  exact (cdf_atTop s hs hc).comp ht

theorem shiftStieltjes_zero (s : Constraints ℝ) (hs : s.Valid) (hc : s.fixed < 1/2) :
    shiftStieltjes s hs hc 0 = noiseStieltjes s hs hc := by
  ext x
  change cdf s (x+0) = cdf s x
  rw [add_zero]

theorem shiftStieltjes_eq_map (s : Constraints ℝ) (hs : s.Valid)
    (hc : s.fixed < 1/2) (d : ℝ) :
    (shiftStieltjes s hs hc d).measure = (noiseMeasure s).map (fun z => z-d) := by
  let f := shiftStieltjes s hs hc d
  have hl : Tendsto f atBot (𝓝 0) := shiftStieltjes_atBot s hs hc d
  let : IsFiniteMeasure f.measure := f.isFiniteMeasure_of_forall_abs_le
    (fun x => by change |cdf s (x+d)| ≤ 1
                 rw [abs_of_nonneg (cdf_nonneg s _)]
                 exact cdf_le_one s _)
  change f.measure = _
  apply Measure.ext_of_Iic
  intro x
  rw [StieltjesFunction.measure_Iic f hl,Measure.map_apply (by fun_prop) measurableSet_Iic]
  have he : (fun z : ℝ => z-d) ⁻¹' Iic x = Iic (x+d) := by
    ext z
    change z-d ≤ x ↔ z ≤ x+d
    constructor <;> intro h <;> linarith
  rw [he,noiseMeasure_Iic s hs hc]
  change ENNReal.ofReal (cdf s (x+d)-0) = ENNReal.ofReal (cdf s (x+d))
  rw [sub_zero]

theorem noiseMeasure_reflection (s : Constraints ℝ) (hs : s.Valid)
    (hc : s.fixed < 1/2) :
    (noiseMeasure s).map (fun z : ℝ => -z) = noiseMeasure s := by
  let m := noiseMeasure s
  let : IsFiniteMeasure (m.map (fun z : ℝ => -z)) := ⟨by
    rw [Measure.map_apply measurable_neg MeasurableSet.univ,preimage_univ]
    change noiseMeasure s univ < ∞
    rw [noiseMeasure_univ s hs hc]
    exact ENNReal.one_lt_top⟩
  change m.map (fun z : ℝ => -z) = m
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply measurable_neg measurableSet_Iic]
  have he : (fun z : ℝ => -z) ⁻¹' Iic x = Ici (-x) := by
    ext z
    change -z ≤ x ↔ -x ≤ z
    constructor <;> intro h <;> linarith
  rw [he]
  change noiseMeasure s (Ici (-x)) = noiseMeasure s (Iic x)
  rw [noiseMeasure_Iic s hs hc,noiseMeasure_eq_stieltjes s hs hc,
    StieltjesFunction.measure_Ici _ (cdf_atTop s hs hc)]
  have hcont : Continuous (noiseStieltjes s hs hc : ℝ → ℝ) := cdf_continuous s hs hc
  rw [hcont.continuousAt.continuousWithinAt.leftLim_eq]
  change ENNReal.ofReal (1-cdf s (-x)) = ENNReal.ofReal (cdf s x)
  rw [cdf_reflect s hs hc]
  congr 1
  ring

theorem noiseMeasure_reflect_event (s : Constraints ℝ) (hs : s.Valid)
    (hc : s.fixed < 1/2) (E : Set ℝ) (hE : MeasurableSet E) :
    noiseMeasure s ((fun z : ℝ => -z) ⁻¹' E) = noiseMeasure s E := by
  rw [← Measure.map_apply measurable_neg hE,noiseMeasure_reflection s hs hc]

end OpenDP.Canonical
