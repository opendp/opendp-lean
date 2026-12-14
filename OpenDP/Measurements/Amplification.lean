module

public import OpenDP.Measures
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.Ring

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- The common component is present in both releases. The additional
    component obeys the sample-level event bounds in both directions. -/
private theorem poissonEvent (q c d u v : ℝ)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hc : 1 ≤ c) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hvu : v ≤ c*u+d) (huv : u ≤ c*v+d) :
    let w := (1-q)*u+q*v
    let b := 1+q*(c-1)
    w ≤ b*u+q*d ∧ u ≤ b*w+q*d := by
  dsimp only
  let w := (1-q)*u+q*v
  let b := 1+q*(c-1)
  change w ≤ b*u+q*d ∧ u ≤ b*w+q*d
  have hw : 0 ≤ w := add_nonneg (mul_nonneg (sub_nonneg.mpr hq1) hu) (mul_nonneg hq hv)
  have hb : 1 ≤ b := by dsimp [b]; linarith [mul_nonneg hq (sub_nonneg.mpr hc)]
  constructor
  · calc
      w ≤ (1-q)*u+q*(c*u+d) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hvu hq)
      _ = b*u+q*d := by dsimp [b]; ring
  · by_cases h : v ≤ u
    · have hvw : v ≤ w := by
        dsimp [w]
        nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr h)]
      have ht : u-v ≤ (c-1)*w+d := by
        have hmul := mul_le_mul_of_nonneg_left hvw (sub_nonneg.mpr hc)
        linarith
      calc
        u = w+q*(u-v) := by dsimp [w]; ring
        _ ≤ w+q*((c-1)*w+d) := add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hq)
        _ = b*w+q*d := by dsimp [b]; ring
    · have huw : u ≤ w := by
        dsimp [w]
        nlinarith [mul_nonneg hq (sub_nonneg.mpr (le_of_not_ge h))]
      calc
        u ≤ w := huw
        _ = 1*w := (one_mul _).symm
        _ ≤ b*w := mul_le_mul_of_nonneg_right hb hw
        _ ≤ b*w+q*d := le_add_of_nonneg_right (mul_nonneg hq hd)

/-- Exact bidirectional hockey-stick amplification for a shared mixture
    component. This is a law-level theorem, independent of the sampler
    or the numerical representation of the privacy certificate. -/
theorem Law.poissonAmplify (q : Rat) (c d : ℝ) (p r : Law A)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hc : 1 ≤ c) (hd : 0 ≤ d)
    (hp : p.IsProbability) (hr : r.IsProbability)
    (event : A → Bool)
    (hrp : r.mass event ≤ ENNReal.ofReal c*p.mass event+ENNReal.ofReal d)
    (hpr : p.mass event ≤ ENNReal.ofReal c*r.mass event+ENNReal.ofReal d) :
    let b := 1+(q : ℝ)*(c-1)
    let s := ENNReal.ofReal ((q : ℝ)*d)
    (Law.mixture q p r).mass event ≤ ENNReal.ofReal b*p.mass event+s ∧
      p.mass event ≤ ENNReal.ofReal b*(Law.mixture q p r).mass event+s := by
  dsimp only
  let u := (p.mass event).toReal
  let v := (r.mass event).toReal
  have hpf : p.mass event ≠ ∞ := ne_top_of_le_ne_top (by simp) (p.mass_le_one_of_probability hp event)
  have hrf : r.mass event ≠ ∞ := ne_top_of_le_ne_top (by simp) (r.mass_le_one_of_probability hr event)
  have hcf : ENNReal.ofReal c ≠ ∞ := by simp
  have hc0 : 0 ≤ c := by linarith
  have hrp' : v ≤ c*u+d := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hcf hpf,by simp⟩) hrp
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top hcf hpf) (by simp),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hc0,ENNReal.toReal_ofReal hd] at h
  have hpr' : u ≤ c*v+d := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hcf hrf,by simp⟩) hpr
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top hcf hrf) (by simp),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hc0,ENNReal.toReal_ofReal hd] at h
  have hq0 : 0 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1' : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  have hu : 0 ≤ u := ENNReal.toReal_nonneg
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  let w := (1-(q : ℝ))*u+(q : ℝ)*v
  let b := 1+(q : ℝ)*(c-1)
  have hb : 0 ≤ b := by dsimp [b]; linarith [mul_nonneg hq0 (sub_nonneg.mpr hc)]
  have hsub : 1-slack q = ENNReal.ofReal (1-(q : ℝ)) := by
    unfold slack
    rw [ENNReal.ofReal_sub _ hq0,ENNReal.ofReal_one]
  have hm : (Law.mixture q p r).mass event = ENNReal.ofReal w := by
    rw [Law.mixture_mass,hsub]
    unfold slack w
    rw [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hq1') hu) (mul_nonneg hq0 hv),
      ENNReal.ofReal_mul (sub_nonneg.mpr hq1'),ENNReal.ofReal_mul hq0]
    dsimp [u,v]
    rw [ENNReal.ofReal_toReal hpf,ENNReal.ofReal_toReal hrf]
  have h := poissonEvent (q : ℝ) c d u v hq0 hq1' hc hd hu hv hrp' hpr'
  change w ≤ b*u+(q : ℝ)*d ∧ u ≤ b*w+(q : ℝ)*d at h
  change (Law.mixture q p r).mass event ≤ ENNReal.ofReal b*p.mass event+_ ∧
    p.mass event ≤ ENNReal.ofReal b*(Law.mixture q p r).mass event+_
  rw [hm]
  constructor
  · have hh := ENNReal.ofReal_le_ofReal h.1
    rw [ENNReal.ofReal_add (mul_nonneg hb hu) (mul_nonneg hq0 hd),
      ENNReal.ofReal_mul hb] at hh
    simpa only [u,ENNReal.ofReal_toReal hpf] using hh
  · have hh := ENNReal.ofReal_le_ofReal h.2
    have hw : 0 ≤ w := add_nonneg (mul_nonneg (sub_nonneg.mpr hq1') hu) (mul_nonneg hq0 hv)
    rw [ENNReal.ofReal_add (mul_nonneg hb hw) (mul_nonneg hq0 hd),
      ENNReal.ofReal_mul hb] at hh
    simpa only [u,ENNReal.ofReal_toReal hpf] using hh

end OpenDP
