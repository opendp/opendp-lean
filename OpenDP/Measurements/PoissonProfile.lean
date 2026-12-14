module

public import OpenDP.Measurements.AmplificationNumerics
public import OpenDP.Reporting

@[expose] public section

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Validate the actual binary64 input to the base profile, rather than
    merely the rational inverse candidate before rounding. -/
def poissonProfileCutoff (q e : Rat) : Option (Numerics.Binary64 × Rat) := do
  let x := Model.ofRat FloatFormat.binary64 (poissonEpsilonInverseLower q e) (mode := .down)
  let a ← Model.toRat? x
  if 0 ≤ a ∧ poissonEpsilonUpper q a ≤ e then some (x,a) else none

theorem poissonProfileCutoff_sound (q e : Rat) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (x : Numerics.Binary64) (a : Rat)
    (h : poissonProfileCutoff q e = some (x,a)) :
    Model.toRat? x = some a ∧ 0 ≤ a ∧
      1+(q : ℝ)*(Real.exp (a : ℝ)-1) ≤ Real.exp (e : ℝ) := by
  unfold poissonProfileCutoff at h
  let v := Model.ofRat FloatFormat.binary64 (poissonEpsilonInverseLower q e) (mode := .down)
  change (do
    let b ← Model.toRat? v
    if 0 ≤ b ∧ poissonEpsilonUpper q b ≤ e then some (v,b) else none) = some (x,a) at h
  cases hv : Model.toRat? v with
  | none => simp [hv] at h
  | some b =>
    by_cases hb : 0 ≤ b ∧ poissonEpsilonUpper q b ≤ e
    · have he : (v,b) = (x,a) := by simpa [hv,hb] using h
      have hx : v = x := congrArg Prod.fst he
      have ha : b = a := congrArg Prod.snd he
      rw [← hx,← ha]
      exact ⟨hv,hb.1,(poissonEpsilonUpper_sound q b hq hq1 hb.1).2.trans
        (Real.exp_le_exp.mpr (by exact_mod_cast hb.2))⟩
    · simp [hv,hb] at h

/-- Log-space slack for a group of n neighboring steps. This is the same
    conservative geometric-sum bound used for approximate DP. Negative
    infinity remains exact, and the logarithmic representation avoids
    an intermediate rounded probability. -/
def poissonProfileLogSlack (q e : Rat) (n : Nat) (v : Numerics.Binary64) :
    Numerics.Binary64 :=
  if n = 0 ∨ q = 0 ∨ v = Model.negInf FloatFormat.binary64 then
    Model.negInf FloatFormat.binary64
  else match Model.toRat? v with
    | none => Model.posZero FloatFormat.binary64
    | some l => Numerics.roundUp (min 0 (l+Numerics.logUpper (q*n)+(↑(n-1) : Rat)*e))

/-- Query the existing reporting curve at the certified inverse cutoff.
    Group distances use epsilon/n before inversion; missing evaluations
    yield a trivial log-delta bound. -/
def poissonProfilePoint (g : DirectionalGuarantee) (q : Rat) (n : Nat)
    (e : Rat) : Numerics.Binary64 :=
  if n = 0 ∨ q = 0 then Model.negInf FloatFormat.binary64
  else
    let step := e/n
    match poissonProfileCutoff q step with
    | none => Model.posZero FloatFormat.binary64
    | some (x,_) =>
      match g.logDeltaBatch #[x] with
      | none => Model.posZero FloatFormat.binary64
      | some ys => poissonProfileLogSlack q step n ys[0]

/-- The proposed curve uses only existing certificates. Its measurement
    soundness is established separately from the numerical evaluation. -/
def poissonProfile (g : DirectionalGuarantee) (q : Rat) (n : Nat) : Profile :=
  ⟨fun xs => some (Vector.ofFn fun i =>
    match Model.toRat? xs[i.val] with
    | some e => poissonProfilePoint g q n e
    | none => Model.posZero FloatFormat.binary64),0⟩

end OpenDP
