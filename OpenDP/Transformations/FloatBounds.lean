module

public import OpenDP.Metrics
import FloatLib.Floats.Formats.IEEE754.Native.Model
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.LeanModel.Compare
import FloatLib.Floats.Formats.BinaryInterchange.IntervalSemantics.Order

@[expose] public section

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange
private theorem importedFloat (x : Float) :
    Numerics.ofFloat x = Model.ofFloatModel x.toModel := by
  change Model.ofNatBits (Model.toNatBits (Model.ofFloatModel x.toModel)) = _
  exact Model.ofNatBits_toNatBits _

/-- A non-NaN value between two finite endpoints has a finite exact
    rational coordinate between their exact coordinates. -/
private theorem boundedModel {fmt : FloatFormat} {lo hi x : Model fmt}
    {a b : Rat} (ha : lo.toRat? = some a) (hb : hi.toRat? = some b)
    (hn : x.isNaN = false) (hl : Model.Le lo x) (hu : Model.Le x hi) :
    ∃ q : Rat, x.toRat? = some q ∧ a ≤ q ∧ q ≤ b := by
  have hflo := Model.Algebraic.isFinite_of_toRat?_eq_some ha
  have hfhi := Model.Algebraic.isFinite_of_toRat?_eq_some hb
  have l := (Model.Interval.le_iff_toEReal_le_of_isNaN_eq_false lo x
    (Model.isNaN_eq_false_of_isFinite_eq_true lo hflo) hn).mp hl
  have u := (Model.Interval.le_iff_toEReal_le_of_isNaN_eq_false x hi
    hn (Model.isNaN_eq_false_of_isFinite_eq_true hi hfhi)).mp hu
  rw [Model.toEReal_eq_coe_toReal_of_isFinite lo hflo,
    Model.Algebraic.toReal_of_toRat?_eq_some ha] at l
  rw [Model.toEReal_eq_coe_toReal_of_isFinite hi hfhi,
    Model.Algebraic.toReal_of_toRat?_eq_some hb] at u
  obtain ⟨v,hv⟩ := Model.exists_toEReal?_of_isNaN_eq_false x hn
  have hf : x.isFinite = true := by
    rcases Model.toEReal?_cases x hv with ⟨_,he⟩ | ⟨h,_⟩
    · rw [Model.toEReal_of_toEReal? hv, he] at l u
      cases hs : x.signBit <;> simp [hs] at l u
    · exact h
  obtain ⟨q,hq,hr⟩ := Model.Algebraic.exists_toRat?_of_isFinite hf
  rw [Model.toEReal_eq_coe_toReal_of_isFinite x hf,hr] at l u
  exact ⟨q,hq,by exact_mod_cast (EReal.coe_le_coe_iff.mp l),
    by exact_mod_cast (EReal.coe_le_coe_iff.mp u)⟩

/-- Finite public float bounds certify an exact rational coordinate for
    every member of the existing non-NaN bounded domain. -/
theorem boundedFloat_decode (lo hi x : Float) (a b : Rat)
    (ha : decodeFloat lo = some a) (hb : decodeFloat hi = some b)
    (hx : Domain.member ({bounds := ⟨some lo,some hi⟩} : FloatDomain Float) x) :
    ∃ q : Rat, decodeFloat x = some q ∧ a ≤ q ∧ q ≤ b := by
  change (if x.isNaN then false = true else lo ≤ x ∧ x ≤ hi) at hx
  have hn : x.isNaN = false := by
    cases h : x.isNaN <;> simp [h] at hx ⊢
  have hbounds : lo ≤ x ∧ x ≤ hi := by simpa [hn] using hx
  have leModel (y z : Float) (h : y ≤ z) :
      Model.Le (Numerics.ofFloat y) (Numerics.ofFloat z) := by
    rw [Model.le_iff_compare_any_isLE, importedFloat y, importedFloat z,
      ← Model.compare_toModel (by decide), Model.toModel_ofFloatModel, Model.toModel_ofFloatModel]
    exact h
  have hm : Model.isNaN (Numerics.ofFloat x) = false := by
    rw [importedFloat x, ← Model.isNaN_toModel (by decide), Model.toModel_ofFloatModel]
    exact hn
  exact boundedModel ha hb hm (leModel lo x hbounds.1) (leModel x hi hbounds.2)

end OpenDP
