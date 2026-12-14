module

public import OpenDP.Measurements.CanonicalDirected
public import OpenDP.Samplers.CanonicalLaw

@[expose] public section

open scoped ENNReal
open MeasureTheory Set

namespace OpenDP.Compact.Sampler

open OpenDP.Canonical OpenDP.Numerics
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

theorem roundRelease_eq_between (fmt : ReleaseFormat) (l x r : Rat)
    (hl : l ≤ x) (hr : x ≤ r) (he : roundRelease fmt l = roundRelease fmt r) :
    roundRelease fmt x = roundRelease fmt l := by
  apply roundRelease_eq_of_real_eq
  have h := congrArg Model.toReal he
  rw [roundRelease_real,roundRelease_real] at h
  exact le_antisymm ((releaseReal_mono fmt (Rat.cast_le.mpr hr)).trans h.symm.le)
    (releaseReal_mono fmt (Rat.cast_le.mpr hl))

def quantileFuel (s : Constraints Rat) (u : Rat) : Nat :=
  requiredFuel s (min u (1-u))

/-- Start with seven bytes (56 bits), avoiding inverse evaluations on
    coarse prefixes. The exact evaluator is permitted only within the
    prefix-local work budget; otherwise use directed rounding. -/
def fastCanonicalDecision (fmt : ReleaseFormat) (s : Constraints Rat)
    (location scale : Rat) (p : UniformPrefix) : Option (Model fmt.val) :=
  if p.length < 7 then none
  else if 0 < p.lower ∧ p.upper < 1 then
    if quantileFuel s p.lower ≤ p.length+64 ∧ quantileFuel s p.upper ≤ p.length+64 then
      canonicalDecision fmt s location scale p
    else
      roundReleaseInterval fmt
        (location+scale*directedQuantile s p.lower false p.length)
        (location+scale*directedQuantile s p.upper true p.length)
  else none

theorem fastCanonicalDecision_refines (fmt : ReleaseFormat) (s : Constraints Rat)
    (hs : s.Valid) (hc : s.fixed < 1/2) (location scale : Rat) (hscale : 0 ≤ scale)
    (p : UniformPrefix) (w : Model fmt.val)
    (hw : fastCanonicalDecision fmt s location scale p = some w) :
    canonicalDecision fmt s location scale p = some w := by
  unfold fastCanonicalDecision at hw
  split at hw
  · contradiction
  split at hw
  next hp =>
    split at hw
    · exact hw
    ·
      let lo := location+scale*directedQuantile s p.lower false p.length
      let hi := location+scale*directedQuantile s p.upper true p.length
      let l := location+scale*quantile s p.lower
      let r := location+scale*quantile s p.upper
      change (if roundRelease fmt lo = roundRelease fmt hi then
        some (roundRelease fmt lo) else none) = some w at hw
      split at hw
      next he =>
        have hle : p.lower ≤ p.upper := by
          unfold UniformPrefix.lower UniformPrefix.upper
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hp1 := hle.trans_lt hp.2
        have hp0 := hp.1.trans_le hle
        have hlo : lo ≤ l := by
          have h := directedQuantile_sound s hs hc p.lower hp.1 hp1 false p.length
          exact add_le_add_right (mul_le_mul_of_nonneg_left h hscale) _
        have hhi : r ≤ hi := by
          have h := directedQuantile_sound s hs hc p.upper hp0 hp.2 true p.length
          exact add_le_add_right (mul_le_mul_of_nonneg_left h hscale) _
        have hlr : l ≤ r := by
          rcases lt_or_eq_of_le hle with h | h
          · exact add_le_add_right (mul_le_mul_of_nonneg_left
              (quantile_strict s hs hc p.lower p.upper hp.1 h hp.2).le hscale) _
          · dsimp [l,r]
            rw [h]
        have h1 := roundRelease_eq_between fmt lo l hi hlo (hlr.trans hhi) he
        have h2 := roundRelease_eq_between fmt lo r hi (hlo.trans hlr) hhi he
        unfold canonicalDecision
        rw [ite_eq_left hp]
        change (if roundRelease fmt l = roundRelease fmt r then
          some (roundRelease fmt l) else none) = some w
        rw [h1,h2,ite_eq_left rfl]
        exact hw
      next => contradiction
  next => contradiction

theorem quantileFuel_uniform (s : Constraints Rat) (hc : s.fixed < 1/2)
    (b u : Rat) (hb : 0 < b) (hbu : b ≤ u) (hub : u ≤ 1-b) :
    quantileFuel s u ≤ Nat.ceil (1/(2*b*s.width)) := by
  let v := min u (1-u)
  have hv : b ≤ v := le_min hbu (by linarith)
  have hw := s.width_pos hc
  have hd : 0 < 2*b*s.width := by positivity
  have hv0 : 0 < v := hb.trans_le hv
  have hd' : 0 < 2*v*s.width := by positivity
  have hden : 2*b*s.width ≤ 2*v*s.width := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) hw.le
  change Nat.ceil ((s.fixed-v)/(2*v*s.width)) ≤ _
  apply Nat.ceil_mono
  calc
    _ ≤ 1/(2*v*s.width) := div_le_div_of_nonneg_right (by linarith) hd'.le
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hd hden

/-- Almost-sure termination requires only a uniform bound on reference
    fuel in a neighborhood of the latent probability. No assumption
    about the convergence of a particular acceleration heuristic enters
    the probability proof. -/
theorem fastCanonicalDecision_eventual (fmt : ReleaseFormat) (s : Constraints Rat)
    (hs : s.Valid) (hc : s.fixed < 1/2) (location scale : Rat) (hscale : 0 < scale)
    (w : ℝ) (hw : w ∈ Ioo (0 : ℝ) 1)
    (hb : w ∉ canonicalBoundary fmt s location scale) :
    ∃ n : Nat, ∀ p : UniformPrefix, p.contains w → n ≤ p.length →
      fastCanonicalDecision fmt s location scale p ≠ none := by
  obtain ⟨n,hn⟩ := canonicalDecision_eventual fmt s hs hc location scale hscale w hw hb
  obtain ⟨b,hb0,hb1⟩ := exists_rat_btwn
    (show (0 : ℝ) < min w (1-w) from lt_min hw.1 (by linarith [hw.2]))
  have hbr : 0 < b := by exact_mod_cast hb0
  let e := min (w-(b : ℝ)) (1-(b : ℝ)-w)
  have he : 0 < e := lt_min (sub_pos.mpr (hb1.trans_le (min_le_left _ _)))
    (by linarith [hb1.trans_le (min_le_right w (1-w))])
  obtain ⟨m,hm⟩ := prefix_width_eventually e he
  let N := Nat.ceil (1/(2*b*s.width))
  refine ⟨n+m+N+7,fun p hp hlen hnone => ?_⟩
  have h := (p.contains_bounds w).mp hp
  have hwidth := hm p (by omega)
  have hl : (b : ℝ) ≤ p.lower := by
    have hh := min_le_left (w-(b : ℝ)) (1-(b : ℝ)-w)
    linarith
  have hr : (p.upper : ℝ) ≤ 1-(b : ℝ) := by
    have hh := min_le_right (w-(b : ℝ)) (1-(b : ℝ)-w)
    linarith
  have hleft : b ≤ p.lower := by exact_mod_cast hl
  have hright : p.upper ≤ 1-b := by exact_mod_cast hr
  have hle : p.lower ≤ p.upper := by exact_mod_cast h.1.trans h.2.le
  have hf1 := quantileFuel_uniform s hc b p.lower hbr hleft (hle.trans hright)
  have hf2 := quantileFuel_uniform s hc b p.upper hbr (hleft.trans hle) hright
  have hp' : 0 < p.lower ∧ p.upper < 1 := ⟨hbr.trans_le hleft,by linarith⟩
  have hbudget : quantileFuel s p.lower ≤ p.length+64 ∧ quantileFuel s p.upper ≤ p.length+64 := by
    change quantileFuel s p.lower ≤ N at hf1
    change quantileFuel s p.upper ≤ N at hf2
    exact ⟨by omega,by omega⟩
  unfold fastCanonicalDecision at hnone
  rw [ite_eq_right (show ¬ p.length < 7 by omega),ite_eq_left hp',ite_eq_left hbudget] at hnone
  exact hn p hp (by omega) hnone

theorem fastCanonicalDecision_ae (fmt : ReleaseFormat) (s : Constraints Rat)
    (hs : s.Valid) (hc : s.fixed < 1/2) (location scale : Rat) (hscale : 0 < scale) :
    ∀ᵐ w : ℝ ∂(volume : Measure ℝ), ∃ n : Nat, ∀ p : UniformPrefix,
      p.contains w → n ≤ p.length → fastCanonicalDecision fmt s location scale p ≠ none := by
  have hzero : ∀ᵐ w : ℝ ∂(volume : Measure ℝ), w ∉ ({0} : Set ℝ) :=
    (Set.countable_singleton (0 : ℝ)).ae_notMem _
  have hb : ∀ᵐ w : ℝ ∂(volume : Measure ℝ), w ∉ canonicalBoundary fmt s location scale :=
    (canonicalBoundary_countable fmt s location scale).ae_notMem _
  filter_upwards [hzero,hb] with w hw hb'
  by_cases h : w ∈ Ioo (0 : ℝ) 1
  · exact fastCanonicalDecision_eventual fmt s hs hc location scale hscale w h hb'
  · refine ⟨0,fun p hp _ => ?_⟩
    have hh := (p.contains_bounds w).mp hp
    have hw0 : 0 ≤ w := p.lower_nonneg.trans hh.1
    have hw1 : w < 1 := hh.2.trans_le p.upper_le_one
    have hn : w ≠ 0 := by simpa using hw
    exact (h ⟨lt_of_le_of_ne hw0 hn.symm,hw1⟩).elim

def fastCanonicalRelease (fmt : ReleaseFormat) (s : Constraints Rat)
    (location scale : Rat) : Sampler (Model fmt.val) :=
  map Prod.fst (refinePrefix fmt (fastCanonicalDecision fmt s location scale) UniformPrefix.empty)

theorem fastCanonicalRelease_normalized (fmt : ReleaseFormat) (s : Constraints Rat)
    (hs : s.Valid) (hc : s.fixed < 1/2) (location scale : Rat) (hscale : 0 < scale) :
    (fastCanonicalRelease fmt s location scale).Normalized := by
  apply map_normalized
  exact refinePrefix_normalized fmt (fastCanonicalDecision fmt s location scale)
    (canonicalTarget fmt s location scale)
    (fun p w r hw hr => canonicalDecision_sound fmt s hs hc location scale hscale p w r hw
      (fastCanonicalDecision_refines fmt s hs hc location scale hscale.le p r hr))
    (fastCanonicalDecision_ae fmt s hs hc location scale hscale) UniformPrefix.empty

theorem fastCanonicalRelease_mass (fmt : ReleaseFormat) (s : Constraints Rat)
    (hs : s.Valid) (hc : s.fixed < 1/2) (location scale : Rat) (hscale : 0 < scale)
    (event : Model fmt.val → Bool) :
    Law.mass (fastCanonicalRelease fmt s location scale).law event =
      Law.mass (canonicalRelease fmt s location scale).law event := by
  rw [canonicalRelease_mass fmt s hs hc location scale hscale]
  exact canonicalRefinement_mass fmt s hs hc location scale (fastCanonicalDecision fmt s location scale)
    (fun p w r hw hr => canonicalDecision_sound fmt s hs hc location scale hscale p w r hw
      (fastCanonicalDecision_refines fmt s hs hc location scale hscale.le p r hr))
    (fastCanonicalDecision_ae fmt s hs hc location scale hscale)
    (fun p r hr => canonicalDecision_range fmt s location scale p r
      (fastCanonicalDecision_refines fmt s hs hc location scale hscale.le p r hr)) event

theorem fastCanonicalRelease_law (fmt : ReleaseFormat) (s : Constraints Rat)
    (hs : s.Valid) (hc : s.fixed < 1/2) (location scale : Rat) (hscale : 0 < scale) :
    (fastCanonicalRelease fmt s location scale).law =
      (canonicalRelease fmt s location scale).law := by
  classical
  funext a
  have singleton (r : Law (Model fmt.val)) : r.mass (fun b => decide (b = a)) = r a := by
    unfold Law.mass
    rw [tsum_eq_single a]
    · simp
    · intro b hb
      simp [hb]
  simpa only [singleton] using
    fastCanonicalRelease_mass fmt s hs hc location scale hscale (fun b => decide (b = a))

/-- Pruning changes neither endpoint quantile of the reference decision,
    hence not even its reference entropy trace. -/
theorem canonicalRelease_prune (fmt : ReleaseFormat) (s : Constraints Rat)
    (hs : s.Valid) (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2) (location scale : Rat) :
    canonicalRelease fmt (prune s) location scale = canonicalRelease fmt s location scale := by
  have he : canonicalDecision fmt (prune s) location scale =
      canonicalDecision fmt s location scale := by
    funext p
    unfold canonicalDecision
    by_cases h : 0 < p.lower ∧ p.upper < 1
    · have hle : p.lower ≤ p.upper := by
        unfold UniformPrefix.lower UniformPrefix.upper
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      rw [ite_eq_left h,ite_eq_left h,prune_quantile s hs hc0 hc _ h.1 (hle.trans_lt h.2),
        prune_quantile s hs hc0 hc _ (h.1.trans_le hle) h.2]
    · simp [h]
  simp only [canonicalRelease,canonicalPrefix,he]

end OpenDP.Compact.Sampler
