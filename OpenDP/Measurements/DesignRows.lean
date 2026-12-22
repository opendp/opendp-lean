module

public import OpenDP.Measurements.LinearFit
public import OpenDP.Transformations.MomentCalendar
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Conversion
import all Init.Data.FloatArray.Basic

@[expose] public section

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- The executable uses the signed binary64 model, rounding the magnitude
    down and attaching the original sign. -/
def designRound (q : Rat) : Float :=
  Numerics.toFloat (Model.ofRat FloatFormat.binary64 q .towardZero)

private theorem designMagnitude_sign (f : FloatFormat) (n d : Nat) (hd : d ≠ 0) :
    (Model.roundRatMagnitudeDirectedScaled f false false n d 0).signBit = false := by
  simp only [Model.roundRatMagnitudeDirectedScaled, beq_iff_eq, hd, ite_false,
    Bool.false_eq_true, Model.packRoundedSubnormal, Model.packRoundedNormal, Model.directedOverflow]
  split_ifs <;> simp_all only [Model.signBit_zero, Model.signBit_maxFinite,
    Model.signBit_ofFields, Bool.false_and]

/-- Finite binary64 output and the contraction needed for L2 membership. -/
theorem designRound_contract (q : Rat) :
    ∃ r, decodeFloat (designRound q) = some r ∧ |r| ≤ |q| := by
  let f := FloatFormat.binary64
  let p := Model.roundRatMagnitudeDirectedScaled f false false q.num.natAbs q.den 0
  have hp := Model.roundRatMagnitudeDirectedScaled_pos_down_finite_le
    f q.num.natAbs q.den 0 (by decide) q.den_nz
  have hpos : 0 ≤ p.toReal :=
    Model.toReal_nonneg_of_signBit_eq_false (designMagnitude_sign _ _ _ q.den_nz)
  have hmag : Model.scaledRatToReal q.num.natAbs q.den 0 = |(q : ℝ)| := by
    simp [Model.scaledRatToReal, Rat.cast_def, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ q.den by positivity)]
  let m := Model.ofRat f q .towardZero
  have hmodel : m = if q.num < 0 then p.neg else p := by
    change Model.roundRatMagnitudeDirectedScaled f false (decide (q.num < 0)) q.num.natAbs q.den 0 = _
    split_ifs with hn
    · simpa [hn,p] using Model.roundRatMagnitudeDirectedScaled_neg f false q.num.natAbs q.den 0
        (by decide) q.den_nz
    · simp [hn,p]
  have hm : m.isFinite = true := by
    rw [hmodel]
    split <;> simpa only [Model.isFinite_neg] using hp.1
  have he : Numerics.ofFloat (designRound q) = m :=
    Numerics.ofFloat_toFloat m (Model.isNaN_eq_false_of_isFinite_eq_true m hm)
  obtain ⟨r,hr,hreal⟩ := nativeFloat_decode_of_finite (designRound q) (he ▸ hm)
  rw [he,hmodel] at hreal
  have ha : |(r : ℝ)| = p.toReal := by
    split at hreal
    · rw [← hreal, Model.toReal_neg _ hp.1, abs_neg, abs_of_nonneg hpos]
    · rw [← hreal, abs_of_nonneg hpos]
  refine ⟨r,hr,?_⟩
  have h : |(r : ℝ)| ≤ |(q : ℝ)| := ha.trans_le (hp.2.trans_eq hmag)
  exact_mod_cast h

theorem momentSqrtUpper_positive_bound {q : Rat} (hq : 0 < q) :
    0 < momentSqrtUpper q ∧ q ≤ momentSqrtUpper q ^ 2 := by
  let n := q.num.natAbs * q.den * 2^106
  let d := q.den * 2^53
  let s := Nat.sqrt n
  have hd : (0 : Rat) < (d : Rat) := by dsimp [d]; positivity
  have hn : (n : Rat) = q * (d : Rat)^2 := by
    have hnum : (q.num.natAbs : Rat) = (q.num : Rat) := by
      have h : 0 ≤ q.num := Rat.num_nonneg.mpr hq.le
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg h]
    have hqden : q * (q.den : Rat) = (q.num : Rat) := by
      nth_rw 1 [← q.num_div_den]
      field_simp
    simp only [n,d,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hnum]
    rw [← hqden]
    ring
  have hs : (n : Rat) < ((s+1 : Nat) : Rat)^2 := by exact_mod_cast Nat.lt_succ_sqrt' n
  have hlarge : q ≤ (((s+1 : Nat) : Rat)/(d : Rat))^2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hd)]
    exact hn ▸ hs.le
  let r := (s : Rat)/d
  let upper := if r*r = q then r else ((s+1 : Nat) : Rat)/d
  have hroot : momentSqrtUpper q = upper := by
    simp only [momentSqrtUpper, ne_of_gt hq, ite_false]
    rfl
  rw [hroot]
  unfold upper
  by_cases he : r*r = q
  · simp only [he, ite_true]
    have hnonneg : 0 ≤ r := by dsimp [r]; positivity
    exact ⟨lt_of_le_of_ne hnonneg (by intro hz; rw [← hz,zero_mul] at he; exact hq.ne' he.symm),
      by rw [pow_two,he]⟩
  · simp only [he, ite_false]
    exact ⟨div_pos (by positivity) hd,hlarge⟩

def designNormSq {p : Nat} (u : Fin p → Rat) : Rat :=
  (List.ofFn (fun i => (u i)^2)).sum

/-- Preserve exact zero and boundary vectors before rounding. Outside the
    ball, divide by a positive outward square root of the exact norm. -/
def designRadial {p : Nat} (radius : Rat) (u : Fin p → Rat) (i : Fin p) : Rat :=
  let q := designNormSq u
  if q ≤ radius^2 then u i else u i * (radius / momentSqrtUpper q)

theorem designRadial_bound {p : Nat} (radius : Rat) (u : Fin p → Rat) :
    designNormSq (designRadial radius u) ≤ radius^2 := by
  by_cases h : designNormSq u ≤ radius^2
  · have he : designRadial radius u = u := funext (fun _ => by simp [designRadial,h])
    rwa [he]
  · have he : designRadial radius u = fun i => u i * (radius / momentSqrtUpper (designNormSq u)) :=
      funext (fun _ => by simp [designRadial,h])
    rw [he]
    have hq : 0 < designNormSq u := lt_of_le_of_lt (sq_nonneg radius) (lt_of_not_ge h)
    obtain ⟨hs,hupper⟩ := momentSqrtUpper_positive_bound hq
    let root := momentSqrtUpper (designNormSq u)
    change designNormSq (fun i => u i * (radius/root)) ≤ _
    have he : designNormSq (fun i => u i * (radius/root)) =
        designNormSq u * (radius/root)^2 := by
      simp only [designNormSq,List.sum_ofFn,mul_pow,Finset.sum_mul]
    rw [he, div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hs),
      mul_comm (designNormSq u)]
    exact mul_le_mul_of_nonneg_left hupper (sq_nonneg radius)

def designRoundRows {p : Nat} (u : Fin p → Rat) : FloatArray :=
  ⟨Array.ofFn (fun i => designRound (u i))⟩

theorem designRoundRows_member {p : Nat} (c : DesignClip) (u : Fin p → Rat)
    (hr : 0 ≤ c.radius) (hu : designNormSq u ≤ c.radius^2) :
    Domain.member (c.field p) (designRoundRows u) := by
  have hi (i : Fin p) : momentRowCoordinate (designRoundRows u) i.val = designRound (u i) := by
    simp [momentRowCoordinate,designRoundRows,FloatArray.get?,FloatArray.size,FloatArray.get,i.isLt]
  have hc (i : Fin p) := designRound_contract (u i)
  refine ⟨by simp [designRoundRows, DesignClip.field, FloatArray.size], hr, ?_, ?_, by simp [DesignClip.field]⟩
  · intro i
    obtain ⟨r,h,_⟩ := hc i
    rw [hi i,h]
    rfl
  · change designNormSq (fun i => momentRowRat (designRoundRows u) i.val) ≤ c.radius^2
    apply le_trans _ hu
    simp only [designNormSq,List.sum_ofFn]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨r,h,hm⟩ := hc i
    rw [momentRowRat,hi i,h,Option.getD_some, ← sq_abs r, ← sq_abs (u i)]
    exact pow_le_pow_left₀ (abs_nonneg _) hm 2

/-- Products and affine preparation are exact rationals, even when a
    product or normalized coordinate would overflow binary64. -/
def designTermsRow (terms : List LinearTerm) (c : DesignClip) (row : Array FloatArray) : FloatArray :=
  let ts := terms.toArray
  let u (i : Fin terms.length) :=
    let z := (ts[i.val]!.map fun (f,j) => momentRowRat (momentField row f) j).prod
    (z-c.center[i.val]!) / c.scale[i.val]!
  designRoundRows (designRadial c.radius u)

theorem designTermsRow_member (terms : List LinearTerm) (c : DesignClip) (row : Array FloatArray)
    (hr : 0 ≤ c.radius) : Domain.member (c.field terms.length) (designTermsRow terms c row) :=
  designRoundRows_member c _ hr (designRadial_bound _ _)

def designRow (d : LinearFitDesign) (c : DesignClip) (row : Array FloatArray) : FloatArray :=
  designTermsRow d.terms c row

theorem designRow_member (d : LinearFitDesign) (c : DesignClip) (row : Array FloatArray)
    (hr : 0 ≤ c.radius) : Domain.member (c.field d.terms.length) (designRow d c row) :=
  designTermsRow_member d.terms c row hr

/-- Append a certified field without reordering or modifying the source fields. -/
theorem momentAppendField_member (d : MomentFieldDomain) (target : L2FloatRowDomain)
    (x : Array FloatArray) (z : FloatArray) (hx : Domain.member d x) (hz : Domain.member target z) :
    Domain.member (⟨d.fields.push target⟩ : MomentFieldDomain) (x.push z) := by
  change (x.push z).size = (d.fields.push target).size ∧ _
  refine ⟨by simp [hx.1],?_⟩
  intro i
  change Domain.member (d.fields.push target)[i.val] (momentField (x.push z) i.val)
  by_cases h : i.val < d.fields.size
  · have hr : i.val < x.size := hx.1 ▸ h
    rw [Array.getElem_push_lt h]
    simpa only [momentField,Array.getElem?_push_lt hr,Array.getElem?_eq_getElem hr]
      using hx.2 ⟨i.val,h⟩
  · have hi : i.val = d.fields.size := by
      have := i.isLt
      change i.val < (d.fields.push target).size at this
      simp only [Array.size_push] at this
      omega
    have hf : (d.fields.push target)[i.val] = target := by simp only [hi,Array.getElem_push_eq]
    have hr : (x.push z)[d.fields.size]? = some z := by rw [← hx.1,Array.getElem?_push_size]
    rwa [hf,show momentField (x.push z) i.val = z by simp [momentField,hi,hr]]

theorem appendDesignRow_member (l : LinearFitLayout) (c : DesignClip) (row : Array FloatArray)
    (hr : 0 ≤ c.radius) (hx : Domain.member l.fields row) :
    Domain.member (l.mapped c).fields (row.push (designRow l.design c row)) :=
  momentAppendField_member _ _ _ _ hx (designRow_member _ _ _ hr)

def makeDesignTermsRows (d : MomentDatasetDomain MomentFieldDomain) (terms : List LinearTerm)
    (c : DesignClip) (hr : 0 ≤ c.radius) :
    Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      (MomentDatasetDomain MomentFieldDomain) SymmetricDistance :=
  let source := d.vector.elementDomain
  let target : MomentFieldDomain := ⟨source.fields.push (c.field terms.length)⟩
  makeMomentUnitMap source target d.maxRows d.vector.size.isSome
    (fun row => row.push (designTermsRow terms c row))
    (fun row hx => momentAppendField_member _ _ _ _ hx (designTermsRow_member terms c row hr))

def makeDesignRows? (l : LinearFitLayout) (c : DesignClip) :
    Option (Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      (MomentDatasetDomain MomentFieldDomain) SymmetricDistance) :=
  if h : l.valid ∧ 0 < c.radius ∧ c.valid l.design then
    some (makeDesignTermsRows l.domain l.design.terms c h.2.1.le)
  else none

end OpenDP
