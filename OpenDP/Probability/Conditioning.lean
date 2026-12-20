module

public import OpenDP.Probability.Law

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP

/-- Total accepted mass of a normalized proposal with a single rejection symbol. -/
theorem acceptedMass (p : Law (Sum A Unit)) (hp : p.IsProbability)
    (hr : p (.inr ()) < 1) : (∑' a : A, p (.inl a)) = 1-p (.inr ()) := by
  change (∑' z, p z) = 1 at hp
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable] at hp
  have hs : (∑' a : A, p (.inl a)) + p (.inr ()) = 1 := by simpa using hp
  exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top (by simp) hr.le) hs

noncomputable def conditionAccepted (p : Law (Sum A Unit)) : Law A :=
  fun a => p (.inl a)*(1-p (.inr ()))⁻¹

theorem conditionAccepted_probability (p : Law (Sum A Unit)) (hp : p.IsProbability)
    (hr : p (.inr ()) < 1) : (conditionAccepted p).IsProbability := by
  change (∑' a, p (.inl a)*(1-p (.inr ()))⁻¹) = 1
  rw [ENNReal.tsum_mul_right,acceptedMass p hp hr]
  exact ENNReal.mul_inv_cancel (ne_of_gt (tsub_pos_of_lt hr)) (ENNReal.sub_ne_top (by simp))

end OpenDP
