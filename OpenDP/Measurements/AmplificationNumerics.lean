module

public import OpenDP.Measurements.Amplification
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.Ring

@[expose] public section

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- For bounded epsilon use a direct ratio enclosure, preserving the
    factor q even at small sampling rates. For large epsilon use the
    existing log-space mixture kernel. Never increase the input bound. -/
def poissonEpsilonUpper (q e : Rat) : Rat :=
  if q = 0 then 0
  else if q = 1 ∨ e = 0 then e
  else if e ≤ 80 then
    let t := q*(Numerics.shiftedExpUpper e-1)
    min e (min t (Numerics.logUpper (1+t)))
  else min e ((Numerics.mixtureLogUpper (1-q) e).getD e)

theorem poissonEpsilonUpper_sound (q e : Rat) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (he : 0 ≤ e) :
    0 ≤ poissonEpsilonUpper q e ∧
      1+(q : ℝ)*(Real.exp (e : ℝ)-1) ≤
        Real.exp (poissonEpsilonUpper q e : ℝ) := by
  have hq0 : 0 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1' : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  have he0 : 0 ≤ (e : ℝ) := by exact_mod_cast he
  have hex : 1 ≤ Real.exp (e : ℝ) := by
    simpa using Real.exp_le_exp.mpr he0
  have hone : 1 ≤ 1+(q : ℝ)*(Real.exp (e : ℝ)-1) := by
    linarith [mul_nonneg hq0 (sub_nonneg.mpr hex)]
  have hbase : 1+(q : ℝ)*(Real.exp (e : ℝ)-1) ≤ Real.exp (e : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1') (sub_nonneg.mpr hex)]
  suffices h : 1+(q : ℝ)*(Real.exp (e : ℝ)-1) ≤
      Real.exp (poissonEpsilonUpper q e : ℝ) by
    refine ⟨?_,h⟩
    have hh : Real.exp 0 ≤ Real.exp (poissonEpsilonUpper q e : ℝ) := by
      simpa using hone.trans h
    exact_mod_cast Real.exp_le_exp.mp hh
  unfold poissonEpsilonUpper
  split
  next hz => simp [hz]
  split
  next h =>
    rcases h with h | h
    · simp [h]
    · simp [h]
  split
  next _ =>
    let t := q*(Numerics.shiftedExpUpper e-1)
    have ht : (q : ℝ)*(Real.exp (e : ℝ)-1) ≤ (t : ℝ) := by
      dsimp [t]
      push_cast
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_right (Numerics.shiftedExpUpper_sound e) 1) hq0
    have ht0 : 0 ≤ t := by
      have hh := (mul_nonneg hq0 (sub_nonneg.mpr hex)).trans ht
      exact_mod_cast hh
    have hlog := Numerics.logUpper_sound (1+t) (by linarith : 0 < 1+t)
    have hlog' : 1+(t : ℝ) ≤ Real.exp (Numerics.logUpper (1+t) : ℝ) := by
      simpa using hlog
    have hlin : 1+(t : ℝ) ≤ Real.exp (t : ℝ) := by
      simpa [add_comm] using Real.add_one_le_exp (t : ℝ)
    rw [Rat.cast_min,Rat.cast_min]
    rcases le_total (e : ℝ) (min (t : ℝ) (Numerics.logUpper (1+t) : ℝ)) with h | h
    · rw [min_eq_left h]
      exact hbase
    · rw [min_eq_right h]
      rcases le_total (t : ℝ) (Numerics.logUpper (1+t) : ℝ) with h' | h'
      · rw [min_eq_left h']
        exact (add_le_add le_rfl ht).trans hlin
      · rw [min_eq_right h']
        exact (add_le_add le_rfl ht).trans hlog'
  next _ =>
    rw [Rat.cast_min]
    rcases le_total (e : ℝ)
      (((Numerics.mixtureLogUpper (1-q) e).getD e : Rat) : ℝ) with h | h
    · rw [min_eq_left h]
      exact hbase
    rw [min_eq_right h]
    cases h : Numerics.mixtureLogUpper (1-q) e with
    | none => simpa [h] using hbase
    | some v =>
      have hh := Numerics.mixtureLogUpper_sound (1-q) e v h
      push_cast at hh
      simp only [Option.getD_some]
      linarith

/-- Public epsilon bound. The real-valued certificate is rounded only at
    the public numeric boundary. -/
def poissonEpsilon (q e : Rat) : Numerics.Binary64 :=
  Numerics.roundUp (poissonEpsilonUpper q e)

theorem poissonEpsilon_sound (q e : Rat) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (he : 0 ≤ e) (v : ℝ) (hv : Model.toEReal (poissonEpsilon q e) ≤ (v : EReal)) :
    1+(q : ℝ)*(Real.exp (e : ℝ)-1) ≤ Real.exp v := by
  have h := (Numerics.roundUp_sound (poissonEpsilonUpper q e)).trans hv
  have h' : (poissonEpsilonUpper q e : ℝ) ≤ v := by exact_mod_cast h
  exact (poissonEpsilonUpper_sound q e hq hq1 he).2.trans (Real.exp_le_exp.mpr h')

def poissonInverseCandidate (q e : Rat) : Rat :=
  if e ≤ 80 then
    Numerics.logLower (1+max e (1/Numerics.shiftedExpUpper (-e)-1)/q)
  else e+Numerics.logLower (1/q)-1

/-- Invert the amplification map conservatively. The candidate is an
    approximation only: a certified forward check establishes the bound.
    The identity is always a valid fallback for a sampling rate in [0,1]. -/
def poissonEpsilonInverseLower (q e : Rat) : Rat :=
  if q ≤ 0 ∨ 1 ≤ q ∨ e ≤ 0 then e
  else
    let x := poissonInverseCandidate q e
    -- Leave room for the conservative forward enclosure, even when
    -- the input epsilon or rate is far below its absolute precision.
    let candidate := x-min 1 x/2^40
    if e < candidate ∧ poissonEpsilonUpper q candidate ≤ e then candidate else e

theorem poissonEpsilonInverseLower_sound (q e : Rat) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (he : 0 ≤ e) :
    0 ≤ poissonEpsilonInverseLower q e ∧
      1+(q : ℝ)*(Real.exp (poissonEpsilonInverseLower q e : ℝ)-1) ≤
        Real.exp (e : ℝ) := by
  have hq1' : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  have he' : 0 ≤ (e : ℝ) := by exact_mod_cast he
  have hex : 1 ≤ Real.exp (e : ℝ) := by
    simpa using Real.exp_le_exp.mpr he'
  have hbase : 1+(q : ℝ)*(Real.exp (e : ℝ)-1) ≤ Real.exp (e : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1') (sub_nonneg.mpr hex)]
  unfold poissonEpsilonInverseLower
  split
  · exact ⟨he,hbase⟩
  dsimp only
  split
  next h =>
    have hc := he.trans h.1.le
    refine ⟨hc,?_⟩
    exact (poissonEpsilonUpper_sound q _ hq hq1 hc).2.trans
      (Real.exp_le_exp.mpr (by exact_mod_cast h.2))
  next _ => exact ⟨he,hbase⟩

end OpenDP
