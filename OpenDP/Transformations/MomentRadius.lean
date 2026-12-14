module

public import OpenDP.Transformations.MomentTransformation
public import OpenDP.Numerics

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Lossless public comparison against the rounded candidate. Positive
    infinity is the conservative result when a finite radius is not
    representable. No private data participates in this conversion. -/
def outwardFloatRadius (q : Rat) :
    {x : Float // match decodeFloat x with
      | some r => q ≤ r
      | none => ExactRatCast.isPosInf x = true} :=
  let x := Numerics.toFloat (Numerics.roundUp q)
  let inf := Float.ofBits 0x7ff0000000000000
  have hinf : decodeFloat inf = none := by decide
  have hpos : ExactRatCast.isPosInf inf = true := by decide
  let fallback := ⟨inf, by simp only [hinf,hpos]⟩
  match h : decodeFloat x with
  | some r =>
    if hr : q ≤ r then ⟨x, by simpa only [h] using hr⟩
    else fallback
  | none => fallback

theorem floatVectorClose_outward (x y : List Float) (q : Rat)
    (h : floatVectorClose 2 x y q) :
    floatVectorClose 2 x y (outwardFloatRadius q).val := by
  let r := outwardFloatRadius q
  have hr := r.property
  change 0 ≤ q ∧ x.length = y.length ∧ floatVectorCompatible x y ∧
    floatVectorCost 2 x y ≤ q^2 at h
  change (match decodeFloat r.val with
    | none => ExactRatCast.isPosInf r.val = true
    | some p => 0 ≤ p ∧ x.length = y.length ∧ floatVectorCompatible x y ∧
      floatVectorCost 2 x y ≤ p^2)
  cases hd : decodeFloat r.val with
  | none =>
    simpa only [hd] using hr
  | some p =>
    have hp : q ≤ p := by simpa only [hd] using hr
    exact ⟨h.1.trans hp,h.2.1,h.2.2.1,
      h.2.2.2.trans (pow_le_pow_left₀ h.1 hp 2)⟩

/-- The native boundary uses the existing binary64 L2 metric. Only the
    public stability map is rounded; evaluation and descriptors are
    otherwise unchanged. -/
def roundL2Stability {DI MI : Type} [Domain DI] [Metric MI] [MetricSpace DI MI]
    (t : VerifiedTransformation DI MI FloatArrayDomain (L2Distance Rat)) :
    VerifiedTransformation DI MI FloatArrayDomain (L2Distance Float) where
  inputDomain := t.inputDomain
  inputMetric := t.inputMetric
  outputDomain := t.outputDomain
  outputMetric := .unit
  eval := t.eval
  map d := (outwardFloatRadius (t.map d)).val
  inputCompatible := t.inputCompatible
  outputCompatible := t.outputCompatible
  valid := t.valid
  stable xs ys d hx hy hxy := by
    have h := t.stable xs ys d hx hy hxy
    exact floatVectorClose_outward _ _ (t.map d) h

end OpenDP
