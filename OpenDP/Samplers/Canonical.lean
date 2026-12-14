module

public import OpenDP.Samplers.Affine
public import OpenDP.Measurements.CanonicalReal

@[expose] public section

open scoped ENNReal
open MeasureTheory

namespace OpenDP.Compact.Sampler

open OpenDP.Numerics
open OpenDP.Canonical
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- An exact reference decision, deferring cells that touch either
    endpoint. The quantile evaluator can be accelerated independently
    without changing the entropy-refinement proof. -/
def canonicalDecision (fmt : ReleaseFormat) (s : Constraints Rat)
    (location scale : Rat) (p : UniformPrefix) : Option (Model fmt.val) :=
  if 0 < p.lower ∧ p.upper < 1 then
    roundReleaseInterval fmt (location+scale*quantile s p.lower)
      (location+scale*quantile s p.upper)
  else none

noncomputable def canonicalTarget (fmt : ReleaseFormat) (s : Constraints Rat)
    (location scale : Rat) (w : ℝ) : ℝ :=
  releaseReal fmt ((location : ℝ)+(scale : ℝ)*quantile s.toReal w)

theorem canonicalDecision_sound (fmt : ReleaseFormat) (s : Constraints Rat)
    (hs : s.Valid) (hc : s.fixed < 1/2) (location scale : Rat) (hscale : 0 < scale)
    (p : UniformPrefix) (w : ℝ) (r : Model fmt.val) (hw : p.contains w)
    (hr : canonicalDecision fmt s location scale p = some r) :
    Model.toReal r = canonicalTarget fmt s location scale w := by
  unfold canonicalDecision at hr
  split at hr
  next h =>
    have hl : (0 : ℝ) < p.lower := by exact_mod_cast h.1
    have hu : (p.upper : ℝ) < 1 := by exact_mod_cast h.2
    have hp := (p.contains_bounds w).mp hw
    have hv := s.valid_toReal hs
    have hc' : s.toReal.fixed < 1/2 := by rw [Constraints.fixed_toReal]; have h := Rat.cast_lt (K := ℝ).mpr hc; norm_num at h; exact h
    have hq1 : quantile s.toReal (p.lower : ℝ) ≤ quantile s.toReal w := by
      rcases lt_or_eq_of_le hp.1 with he | he
      · exact (quantile_strict s.toReal hv hc' _ _ hl he (hp.2.trans hu)).le
      · rw [he]
    have hq2 := (quantile_strict s.toReal hv hc' w (p.upper : ℝ)
      (hl.trans_le hp.1) hp.2 hu).le
    have hsc : 0 ≤ (scale : ℝ) := by exact_mod_cast hscale.le
    have hl1 : p.lower < 1 := by exact_mod_cast (hp.1.trans_lt (hp.2.trans hu))
    have hu0 : 0 < p.upper := by exact_mod_cast (hl.trans_le (hp.1.trans hp.2.le))
    unfold canonicalTarget
    refine roundReleaseInterval_sound fmt _ _ _ r ?_ ?_ hr
    · push_cast
      rw [← quantile_toReal s hs hc p.lower h.1 hl1]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hq1 hsc) _
    · push_cast
      rw [← quantile_toReal s hs hc p.upper hu0 h.2]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hq2 hsc) _
  next => contradiction

/-- The rounded monotone reference has at most countably many exceptional
    inputs, including discontinuities and ties. This avoids requiring a
    global derivative or a continuity theorem merely to sample it. -/
noncomputable def canonicalBoundary (fmt : ReleaseFormat) (s : Constraints Rat)
    (location scale : Rat) : Set ℝ :=
  Set.range fun v : (ℤ × ℤ) × Bool =>
    let t := {w : ℝ | w ∈ Set.Ioo (0 : ℝ) 1 ∧
      canonicalTarget fmt s location scale w = (v.1.1 : ℝ)*(2 : ℝ)^v.1.2}
    if v.2 then sSup t else sInf t

theorem canonicalBoundary_countable (fmt : ReleaseFormat) (s : Constraints Rat)
    (location scale : Rat) : (canonicalBoundary fmt s location scale).Countable :=
  Set.countable_range _

theorem canonicalTarget_mono (fmt : ReleaseFormat) (s : Constraints Rat)
    (hs : s.Valid) (hc : s.fixed < 1/2) (location scale : Rat) (hscale : 0 < scale) :
    MonotoneOn (canonicalTarget fmt s location scale) (Set.Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  rcases lt_or_eq_of_le huv with h | h
  · have hc' : s.toReal.fixed < 1/2 := by rw [Constraints.fixed_toReal]; have h := Rat.cast_lt (K := ℝ).mpr hc; norm_num at h; exact h
    have hq := (quantile_strict s.toReal (s.valid_toReal hs) hc' u v hu.1 h hv.2).le
    have hsc : 0 ≤ (scale : ℝ) := by exact_mod_cast hscale.le
    exact releaseReal_mono fmt (add_le_add_right (mul_le_mul_of_nonneg_left hq hsc) _)
  · rw [h]

theorem canonicalTarget_local (fmt : ReleaseFormat) (s : Constraints Rat)
    (location scale : Rat) (w : ℝ) (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (hb : w ∉ canonicalBoundary fmt s location scale) :
    ∃ l u : ℝ, l ∈ Set.Ioo (0 : ℝ) 1 ∧ u ∈ Set.Ioo (0 : ℝ) 1 ∧
      l < w ∧ w < u ∧ canonicalTarget fmt s location scale l =
        canonicalTarget fmt s location scale u := by
  let f := canonicalTarget fmt s location scale
  obtain ⟨m,e,he⟩ := releaseReal_grid fmt ((location : ℝ)+(scale : ℝ)*quantile s.toReal w)
  let t := {y : ℝ | y ∈ Set.Ioo (0 : ℝ) 1 ∧ f y = (m : ℝ)*(2 : ℝ)^e}
  have ht : w ∈ t := ⟨hw,he⟩
  have hl : ∃ l : ℝ, l < w ∧ l ∈ t := by
    by_contra h
    have hmin : IsLeast t w := ⟨ht,fun l hl =>
      le_of_not_gt (fun hlt => h ⟨l,hlt,hl⟩)⟩
    exact hb ⟨((m,e),false),hmin.csInf_eq⟩
  have hu : ∃ u : ℝ, w < u ∧ u ∈ t := by
    by_contra h
    have hmax : IsGreatest t w := ⟨ht,fun u hu =>
      le_of_not_gt (fun hlt => h ⟨u,hlt,hu⟩)⟩
    exact hb ⟨((m,e),true),hmax.csSup_eq⟩
  obtain ⟨l,hl,hl'⟩ := hl
  obtain ⟨u,hu,hu'⟩ := hu
  exact ⟨l,u,hl'.1,hu'.1,hl,hu,hl'.2.trans hu'.2.symm⟩

theorem canonicalDecision_eventual (fmt : ReleaseFormat) (s : Constraints Rat)
    (hs : s.Valid) (hc : s.fixed < 1/2) (location scale : Rat) (hscale : 0 < scale)
    (w : ℝ) (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (hb : w ∉ canonicalBoundary fmt s location scale) :
    ∃ n : Nat, ∀ p : UniformPrefix, p.contains w → n ≤ p.length →
      canonicalDecision fmt s location scale p ≠ none := by
  obtain ⟨l,u,hl,hu,hlw,hwu,he⟩ := canonicalTarget_local fmt s location scale w hw hb
  let e := min (w-l) (u-w)
  have he0 : 0 < e := lt_min (sub_pos.mpr hlw) (sub_pos.mpr hwu)
  obtain ⟨n,hn⟩ := prefix_width_eventually e he0
  refine ⟨n,fun p hp hlen hnone => ?_⟩
  have h := (p.contains_bounds w).mp hp
  have hwidth := hn p hlen
  have hleft : l ≤ (p.lower : ℝ) := by
    have hh := min_le_left (w-l) (u-w)
    linarith
  have hright : (p.upper : ℝ) ≤ u := by
    have hh := min_le_right (w-l) (u-w)
    linarith
  have hlo : (0 : ℝ) < p.lower := hl.1.trans_le hleft
  have hhi : (p.upper : ℝ) < 1 := hright.trans_lt hu.2
  have hlp : 0 < p.lower := by exact_mod_cast hlo
  have hup : p.upper < 1 := by exact_mod_cast hhi
  have hl1 : p.lower < 1 := by exact_mod_cast (h.1.trans_lt (h.2.trans hhi))
  have hu0 : 0 < p.upper := by exact_mod_cast (hlo.trans_le (h.1.trans h.2.le))
  have hm := canonicalTarget_mono fmt s hs hc location scale hscale
  have heq : canonicalTarget fmt s location scale (p.lower : ℝ) =
      canonicalTarget fmt s location scale (p.upper : ℝ) :=
    le_antisymm (hm ⟨hlo,by exact_mod_cast hl1⟩ ⟨by exact_mod_cast hu0,hhi⟩ (h.1.trans h.2.le))
      ((hm ⟨by exact_mod_cast hu0,hhi⟩ hu hright).trans
        (he.symm.le.trans (hm hl ⟨hlo,by exact_mod_cast hl1⟩ hleft)))
  have heq' : releaseReal fmt ((location+scale*quantile s p.lower : Rat) : ℝ) =
      releaseReal fmt ((location+scale*quantile s p.upper : Rat) : ℝ) := by
    unfold canonicalTarget at heq
    push_cast
    rw [← quantile_toReal s hs hc _ hlp hl1,← quantile_toReal s hs hc _ hu0 hup]
    exact heq
  have hword := roundRelease_eq_of_real_eq fmt _ _ heq'
  unfold canonicalDecision roundReleaseInterval at hnone
  rw [ite_eq_left (show 0 < p.lower ∧ p.upper < 1 from ⟨hlp,hup⟩),ite_eq_left hword] at hnone
  contradiction

theorem canonicalDecision_ae (fmt : ReleaseFormat) (s : Constraints Rat)
    (hs : s.Valid) (hc : s.fixed < 1/2) (location scale : Rat) (hscale : 0 < scale) :
    ∀ᵐ w : ℝ ∂(volume : Measure ℝ), ∃ n : Nat, ∀ p : UniformPrefix,
      p.contains w → n ≤ p.length → canonicalDecision fmt s location scale p ≠ none := by
  have hzero : ∀ᵐ w : ℝ ∂(volume : Measure ℝ), w ∉ ({0} : Set ℝ) :=
    (Set.countable_singleton (0 : ℝ)).ae_notMem _
  have hb : ∀ᵐ w : ℝ ∂(volume : Measure ℝ), w ∉ canonicalBoundary fmt s location scale :=
    (canonicalBoundary_countable fmt s location scale).ae_notMem _
  filter_upwards [hzero,hb] with w hw hb'
  by_cases h : w ∈ Set.Ioo (0 : ℝ) 1
  · exact canonicalDecision_eventual fmt s hs hc location scale hscale w h hb'
  · refine ⟨0,fun p hp _ => ?_⟩
    have hh := (p.contains_bounds w).mp hp
    have hw0 : 0 ≤ w := p.lower_nonneg.trans hh.1
    have hw1 : w < 1 := hh.2.trans_le p.upper_le_one
    have hn : w ≠ 0 := by simpa using hw
    exact (h ⟨lt_of_le_of_ne hw0 hn.symm,hw1⟩).elim

def canonicalPrefix (fmt : ReleaseFormat) (s : Constraints Rat)
    (location scale : Rat) : Sampler (Model fmt.val × UniformPrefix) :=
  refinePrefix fmt (canonicalDecision fmt s location scale) UniformPrefix.empty

theorem canonicalPrefix_integral (fmt : ReleaseFormat) (s : Constraints Rat)
    (hs : s.Valid) (hc : s.fixed < 1/2) (location scale : Rat) (hscale : 0 < scale)
    (g : ℝ → ℝ≥0∞) :
    (∑' z : Model fmt.val × UniformPrefix, (canonicalPrefix fmt s location scale).law z *
      g (Model.toReal z.1)) =
      lintegral volume (fun w => UniformPrefix.empty.density w *
        g (canonicalTarget fmt s location scale w)) :=
  refinePrefix_integral fmt (canonicalDecision fmt s location scale)
    (canonicalTarget fmt s location scale)
    (canonicalDecision_sound fmt s hs hc location scale hscale)
    (canonicalDecision_ae fmt s hs hc location scale hscale) UniformPrefix.empty g

theorem canonicalPrefix_normalized (fmt : ReleaseFormat) (s : Constraints Rat)
    (hs : s.Valid) (hc : s.fixed < 1/2) (location scale : Rat) (hscale : 0 < scale) :
    (canonicalPrefix fmt s location scale).Normalized := by
  have h := canonicalPrefix_integral fmt s hs hc location scale hscale (fun _ => 1)
  simpa [Normalized,UniformPrefix.density_integral] using h

def canonicalRelease (fmt : ReleaseFormat) (s : Constraints Rat)
    (location scale : Rat) : Sampler (Model fmt.val) :=
  map Prod.fst (canonicalPrefix fmt s location scale)

theorem canonicalRelease_normalized (fmt : ReleaseFormat) (s : Constraints Rat)
    (hs : s.Valid) (hc : s.fixed < 1/2) (location scale : Rat) (hscale : 0 < scale) :
    (canonicalRelease fmt s location scale).Normalized :=
  map_normalized _ _ (canonicalPrefix_normalized fmt s hs hc location scale hscale)

end OpenDP.Compact.Sampler
