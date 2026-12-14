module

public import OpenDP.Measurements.CanonicalMeasure
public import OpenDP.Measurements.CanonicalVariation
public import OpenDP.Measurements.CanonicalCDFTransport
public import OpenDP.Measurements.CanonicalCDFShift
public import OpenDP.Measurements.CanonicalProfileReal

@[expose] public section

namespace OpenDP.Canonical

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

set_option warningAsError true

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

/-- Arbitrary measurable events, not only thresholds, satisfy the
    compiled profile at unit shift. -/
theorem unitShift_event_bound (s : Constraints Rat) (hs : s.Valid)
    (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2) (a : Rat) (ha : 0 ≤ a)
    (E : Set ℝ) (hE : MeasurableSet E) :
    let hv := s.valid_toReal hs
    let hw : s.toReal.fixed < 1/2 := by rw [Constraints.fixed_toReal]; have hh := Rat.cast_lt (K := ℝ).mpr hc; norm_num at hh; exact hh
    let r : ℝ≥0 := ⟨1+(a : ℝ),by exact add_nonneg zero_le_one (Rat.cast_nonneg.mpr ha)⟩
    (shiftStieltjes s.toReal hv hw 1).measure E ≤
      (r : ℝ≥0∞)*(shiftStieltjes s.toReal hv hw 0).measure E+
        ENNReal.ofReal (profile s a : ℝ) := by
  dsimp only
  let t := s.toReal
  have hv := s.valid_toReal hs
  have hw : t.fixed < 1/2 := by
    change s.toReal.fixed < 1/2
    rw [Constraints.fixed_toReal]
    have hh := Rat.cast_lt (K := ℝ).mpr hc
    norm_num at hh
    exact hh
  have ht0 : 0 < t.fixed := by change 0 < s.toReal.fixed; rw [Constraints.fixed_toReal]; exact_mod_cast hc0
  have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast ha
  let r : ℝ≥0 := ⟨1+(a : ℝ),by exact add_nonneg zero_le_one (Rat.cast_nonneg.mpr ha)⟩
  let f := shiftStieltjes t hv hw 1
  let g := shiftStieltjes t hv hw 0
  change f.measure E ≤ (r : ℝ≥0∞)*g.measure E+ENNReal.ofReal (profile s a : ℝ)
  apply stieltjes_unimodal_bound f g r (profile s a : ℝ)
    (shiftStieltjes_continuous t hv hw 1) (shiftStieltjes_continuous t hv hw 0)
    _ _ _ t.width (t.width_pos hw).le _ E hE
  · have h := (shiftStieltjes_atBot t hv hw 1).sub
      ((tendsto_const_nhds (x := (r : ℝ))).mul (shiftStieltjes_atBot t hv hw 0))
    simpa using h
  · intro x
    change cdf t (x+1)-(1+(a : ℝ))*cdf t (x+0) ≤ _
    rw [add_zero]
    linarith [cdf_add_one_le t hv ht0 hw x,
      profile_tradeoff_real s hs hc0 a ha (cdf t x) (cdf_nonneg t x)]
  · intro x y z hxy hyz
    change min (cdf t (x+1)-(1+(a : ℝ))*cdf t (x+0))
      (cdf t (z+1)-(1+(a : ℝ))*cdf t (z+0)) ≤
      cdf t (y+1)-(1+(a : ℝ))*cdf t (y+0)
    simp only [add_zero]
    exact cdf_difference_unimodal t hv ht0 hw _ x y z hxy hyz
  · intro x y hxy
    change (cdf t (y+1)-(1+(a : ℝ))*cdf t (y+0))-
      (cdf t (x+1)-(1+(a : ℝ))*cdf t (x+0)) ≤ t.width*(y-x)
    simp only [add_zero]
    have h1 := cdf_increment t hv hw (x+1) (y+1) (by linarith)
    have h2 := cdf_mono t hxy
    have h3 := mul_nonneg (show 0 ≤ 1+(a : ℝ) by linarith) (sub_nonneg.mpr h2)
    linarith

theorem subunitShift_event_bound (s : Constraints Rat) (hs : s.Valid)
    (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2) (a : Rat) (ha : 0 ≤ a)
    (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (E : Set ℝ) (hE : MeasurableSet E) :
    let hv := s.valid_toReal hs
    let hw : s.toReal.fixed < 1/2 := by rw [Constraints.fixed_toReal]; have hh := Rat.cast_lt (K := ℝ).mpr hc; norm_num at hh; exact hh
    let r : ℝ≥0 := ⟨1+(a : ℝ),by exact add_nonneg zero_le_one (Rat.cast_nonneg.mpr ha)⟩
    (shiftStieltjes s.toReal hv hw d).measure E ≤
      (r : ℝ≥0∞)*(shiftStieltjes s.toReal hv hw 0).measure E+
        ENNReal.ofReal (profile s a : ℝ) := by
  dsimp only
  let t := s.toReal
  have hv := s.valid_toReal hs
  have hw : t.fixed < 1/2 := by
    change s.toReal.fixed < 1/2
    rw [Constraints.fixed_toReal]
    have hh := Rat.cast_lt (K := ℝ).mpr hc
    norm_num at hh
    exact hh
  have ht0 : 0 < t.fixed := by change 0 < s.toReal.fixed; rw [Constraints.fixed_toReal]; exact_mod_cast hc0
  let f := shiftStieltjes t hv hw d
  let g := shiftStieltjes t hv hw 1
  let k := shiftStieltjes t hv hw 0
  let r : ℝ≥0 := ⟨1+(a : ℝ),by exact add_nonneg zero_le_one (Rat.cast_nonneg.mpr ha)⟩
  let b : ℝ := -(1/2)
  let L := E ∩ Iic b
  let R := E ∩ Ioi b
  have hL : MeasurableSet L := hE.inter measurableSet_Iic
  have hR : MeasurableSet R := hE.inter measurableSet_Ioi
  have hdisj : Disjoint L R := by
    apply Set.disjoint_left.2
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy.2
  have he : L ∪ R = E := by
    dsimp [L,R]
    rw [← inter_union_distrib_left,Iic_union_Ioi,inter_univ]
  have split (m : Measure ℝ) : m E = m L+m R := by rw [← he,measure_union hdisj hR]
  have hleft := cdf_shift_clipLeft_le t hv ht0 hw d hd0 hd1
  have hright := cdf_shift_clipRight_le t hv ht0 hw d hd0
  have clipL (q : ℝ) :
      (clipLeft (shiftStieltjes t hv hw q) (shiftStieltjes_continuous t hv hw q) b).measure =
        (shiftStieltjes t hv hw q).measure.restrict (Iic b) :=
    clipLeft_measure _ _ (fun x => cdf_nonneg t (x+q)) (fun x => cdf_le_one t (x+q))
      (shiftStieltjes_atBot t hv hw q) b
  have clipR (q : ℝ) :
      (clipRight (shiftStieltjes t hv hw q) (shiftStieltjes_continuous t hv hw q) b).measure =
        (shiftStieltjes t hv hw q).measure.restrict (Ioi b) :=
    clipRight_measure _ _ (fun x => cdf_nonneg t (x+q)) (fun x => cdf_le_one t (x+q)) b
  change (clipLeft f _ b).measure ≤ (clipLeft g _ b).measure at hleft
  rw [clipL d,clipL 1] at hleft
  change (clipRight f _ b).measure ≤ (clipRight k _ b).measure at hright
  rw [clipR d,clipR 0] at hright
  have hleft' := hleft E
  have hright' := hright E
  rw [Measure.restrict_apply hE,Measure.restrict_apply hE] at hleft'
  rw [Measure.restrict_apply hE,Measure.restrict_apply hE] at hright'
  have hunit := unitShift_event_bound s hs hc0 hc a ha L hL
  have hr : (1 : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by
    exact_mod_cast (show (1 : ℝ) ≤ (r : ℝ) by change 1 ≤ 1+(a : ℝ); exact_mod_cast (show (1 : Rat) ≤ 1+a by linarith))
  change f.measure E ≤ (r : ℝ≥0∞)*k.measure E+ENNReal.ofReal (profile s a : ℝ)
  calc
    _ = f.measure L+f.measure R := split f.measure
    _ ≤ g.measure L+k.measure R := add_le_add hleft' hright'
    _ ≤ ((r : ℝ≥0∞)*k.measure L+ENNReal.ofReal (profile s a : ℝ))+
        (r : ℝ≥0∞)*k.measure R := add_le_add hunit (by
          calc
            _ = 1*k.measure R := (one_mul _).symm
            _ ≤ _ := mul_le_mul' hr le_rfl)
    _ = _ := by rw [split k.measure,mul_add]; ac_rfl

end OpenDP.Canonical
