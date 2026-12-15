module

public import OpenDP.Measures.Definitions
public import OpenDP.Numerics
public meta import Mathlib.Tactic.Linarith

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

/-- Convert an exact rational Rényi moment bound into a directed binary64
    certificate. The inequality on mathematical laws is the only
    mechanism-specific hypothesis. -/
theorem renyiPointRoundUp_sound (p q : Law A) (a e : Rat)
    (ha : 1 < a) (he : 0 ≤ e)
    (h : (∑' x, p x^(a : ℝ)*q x^(1-(a : ℝ))) ≤
      ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(e : ℝ)))) :
    Model.isNaN (Numerics.roundUp e) = false ∧
      0 ≤ Model.toEReal (Numerics.roundUp e) ∧
      ∀ g : ℝ, Model.toEReal (Numerics.roundUp e) ≤ (g : EReal) →
        (∑' x, p x^(a : ℝ)*q x^(1-(a : ℝ))) ≤
          ENNReal.ofReal (Real.exp (((a : ℝ)-1)*g)) := by
  refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),?_,?_⟩
  · exact (show (0 : EReal) ≤ ((e : ℝ) : EReal) by exact_mod_cast he).trans
      (Numerics.roundUp_sound e)
  intro g hg
  have hle : (e : ℝ) ≤ g := by
    exact_mod_cast (Numerics.roundUp_sound e).trans hg
  have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  exact h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ha'.le))))

/-- An infinite bound never asserts a finite moment inequality. -/
theorem renyiPointInf_sound (p q : Law A) (a : Rat) :
    Model.isNaN (Model.posInf FloatFormat.binary64) = false ∧
      0 ≤ Model.toEReal (Model.posInf FloatFormat.binary64) ∧
      ∀ g : ℝ, Model.toEReal (Model.posInf FloatFormat.binary64) ≤ (g : EReal) →
        (∑' x, p x^(a : ℝ)*q x^(1-(a : ℝ))) ≤
          ENNReal.ofReal (Real.exp (((a : ℝ)-1)*g)) := by
  refine ⟨Model.isNaN_posInf _,?_,?_⟩
  · rw [Model.toEReal_posInf _ (by decide)]
    exact le_top
  · intro g hg
    rw [Model.toEReal_posInf _ (by decide)] at hg
    simp at hg

end OpenDP
