module

public import OpenDP.Measures
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public meta import Mathlib.Tactic

@[expose] public section

open scoped ENNReal
open MeasureTheory

namespace OpenDP.Canonical

set_option warningAsError true

/-- A density that increases up to the right edge of the central interval
    and decreases after its left edge. In particular it is constant
    throughout that interval. -/
theorem shiftExcess_point (p : ℝ → ℝ≥0∞)
    (hl : MonotoneOn p (Set.Iic (1/2 : ℝ)))
    (hr : AntitoneOn p (Set.Ici (-(1/2 : ℝ))))
    (r : ℝ≥0∞) (hr1 : 1 ≤ r) (d x : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    p (x-d) - r*p x ≤ p (x-1) - r*p x := by
  by_cases hx : x ≤ 1/2
  · have hp : p (x-d) ≤ p x := hl
      (show x-d ≤ 1/2 by linarith) hx (by linarith)
    have hm : p x ≤ r*p x := by
      simpa using (mul_le_mul' hr1 (le_refl (p x)))
    rw [tsub_eq_zero_of_le (hp.trans hm)]
    exact bot_le
  · have hp : p (x-d) ≤ p (x-1) := hr
      (show -(1/2 : ℝ) ≤ x-1 by linarith)
      (show -(1/2 : ℝ) ≤ x-d by linarith) (by linarith)
    exact tsub_le_tsub_right hp _

/-- A unit-shift hockey-stick bound also controls every smaller positive
    shift. This is the density comparison used in Awan–Vadhan, Thm. 3.9. -/
theorem shiftExcess_le_unit (p : ℝ → ℝ≥0∞)
    (hl : MonotoneOn p (Set.Iic (1/2 : ℝ)))
    (hr : AntitoneOn p (Set.Ici (-(1/2 : ℝ))))
    (r : ℝ≥0∞) (hr1 : 1 ≤ r) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    lintegral volume (fun x => p (x-d)-r*p x) ≤
      lintegral volume (fun x => p (x-1)-r*p x) :=
  lintegral_mono (fun x => shiftExcess_point p hl hr r hr1 d x hd0 hd1)

theorem shiftExcess_neg (p : ℝ → ℝ≥0∞) (hp : Measurable p)
    (hs : ∀ x, p (-x) = p x) (r : ℝ≥0∞) (d : ℝ) :
    lintegral volume (fun x => p (x-(-d))-r*p x) =
      lintegral volume (fun x => p (x-d)-r*p x) := by
  let f (x : ℝ) := p (x-d)-r*p x
  have hf : Measurable f := (hp.comp (by fun_prop)).sub (measurable_const.mul hp)
  have hn : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    Measure.measurePreserving_neg volume
  calc
    _ = lintegral volume (fun x => f (-x)) := by
      apply lintegral_congr
      intro x
      dsimp [f]
      rw [show -x-d = -(x+d) by ring,hs,hs,sub_neg_eq_add]
    _ = _ := hn.lintegral_comp hf

theorem shiftExcess_le_unit_abs (p : ℝ → ℝ≥0∞) (hp : Measurable p)
    (hs : ∀ x, p (-x) = p x)
    (hl : MonotoneOn p (Set.Iic (1/2 : ℝ)))
    (hr : AntitoneOn p (Set.Ici (-(1/2 : ℝ))))
    (r : ℝ≥0∞) (hr1 : 1 ≤ r) (d : ℝ) (hd : |d| ≤ 1) :
    lintegral volume (fun x => p (x-d)-r*p x) ≤
      lintegral volume (fun x => p (x-1)-r*p x) := by
  by_cases h : 0 ≤ d
  · exact shiftExcess_le_unit p hl hr r hr1 d h (by rwa [abs_of_nonneg h] at hd)
  · have hd' : -d ≤ 1 := by rwa [abs_of_neg (lt_of_not_ge h)] at hd
    have he := shiftExcess_neg p hp hs r (-d)
    rw [neg_neg] at he
    rw [he]
    exact shiftExcess_le_unit p hl hr r hr1 (-d) (by linarith) hd'

/-- Bound arbitrary observations, not just thresholds, from a
    hockey-stick integral. This includes every rounded release event. -/
theorem expectation_le_of_excess (p q obs : ℝ → ℝ≥0∞) (r delta : ℝ≥0∞)
    (hp : Measurable p) (ho : Measurable obs) (ho1 : ∀ x, obs x ≤ 1)
    (h : lintegral volume (fun x => q x-r*p x) ≤ delta) :
    lintegral volume (fun x => q x*obs x) ≤
      r*lintegral volume (fun x => p x*obs x)+delta := by
  have hm : Measurable (fun x => r*(p x*obs x)) := measurable_const.mul (hp.mul ho)
  calc
    _ ≤ lintegral volume (fun x => r*(p x*obs x)+(q x-r*p x)) := by
      apply lintegral_mono
      intro x
      calc
        _ ≤ (r*p x+(q x-r*p x))*obs x :=
          mul_le_mul' le_add_tsub le_rfl
        _ = r*(p x*obs x)+(q x-r*p x)*obs x := by rw [add_mul,mul_assoc]
        _ ≤ _ := add_le_add le_rfl (by
          simpa using (mul_le_mul' (le_refl (q x-r*p x)) (ho1 x)))
    _ = r*lintegral volume (fun x => p x*obs x)+
        lintegral volume (fun x => q x-r*p x) := by
      rw [lintegral_add_left hm]
      congr 1
      exact lintegral_const_mul r (hp.mul ho)
    _ ≤ _ := add_le_add le_rfl h

end OpenDP.Canonical
