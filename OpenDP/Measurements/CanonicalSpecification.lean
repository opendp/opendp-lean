module

public import OpenDP.Measurements.CanonicalReporting

@[expose] public section

namespace OpenDP.Canonical

open OpenDP.Numerics
open FloatLib.Floats.Formats.BinaryInterchange
open scoped ENNReal

set_option warningAsError true

/-- A sampled log-delta is converted upward, never rounded to a
    smaller ordinary probability. The cap is only for very negative
    finite logs; negative infinity represents exact zero. -/
def deltaFromLog (v : Binary64) : Rat :=
  if v = Model.negInf FloatFormat.binary64 then 0
  else match Model.toRat? v with
    | some l => min 1 (max 0 (FloatLib.Numerics.Enclosure.expGrid (max l (-1024)) 80).hi)
    | none => 1

theorem deltaFromLog_valid (v : Binary64) : 0 ≤ deltaFromLog v ∧ deltaFromLog v ≤ 1 := by
  unfold deltaFromLog
  split
  · exact ⟨le_rfl,by norm_num⟩
  · split
    · exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
    · exact ⟨by norm_num,le_rfl⟩

/-- The finite log conversion bounds the corresponding ordinary delta
    after clipping to the probability range. The precision cap cannot
    invalidate this direction of rounding. -/
theorem deltaFromLog_upper (v : Binary64) (l : Rat)
    (hv : v ≠ Model.negInf FloatFormat.binary64) (hl : Model.toRat? v = some l) :
    min 1 (Real.exp (l : ℝ)) ≤ (deltaFromLog v : ℝ) := by
  unfold deltaFromLog
  rw [ite_eq_right hv,hl]
  push_cast
  apply min_le_min le_rfl
  have hcap : (l : ℝ) ≤ ((max l (-1024) : Rat) : ℝ) := by
    exact_mod_cast le_max_left l (-1024 : Rat)
  have h := ((FloatLib.Numerics.Enclosure.converges_expGrid (max l (-1024))).contains 80).2
  exact (Real.exp_le_exp.mpr hcap).trans (h.trans (le_max_right _ _))

theorem deltaFromLog_zero :
    deltaFromLog (Model.negInf FloatFormat.binary64) = 0 := by
  simp [deltaFromLog]

def sampledLine (e l : Binary64) : Option Line := do
  let eps ← Model.toRat? e
  if 0 ≤ eps ∧ Model.isNaN l = false then
    some ⟨slopeLower eps,deltaFromLog l⟩
  else none

theorem sampledLine_valid (e l : Binary64) (v : Line)
    (h : sampledLine e l = some v) : v.Valid := by
  unfold sampledLine at h
  cases he : Model.toRat? e with
  | none => simp [he] at h
  | some eps =>
    rw [he] at h
    change (if 0 ≤ eps ∧ Model.isNaN l = false then some (⟨slopeLower eps,deltaFromLog l⟩ : Line) else none) = some v at h
    split at h
    · have hv := (Option.some.inj h).symm
      subst v
      exact ⟨slopeLower_nonneg eps,deltaFromLog_valid l⟩
    · contradiction

def canonicalGrid : Array Binary64 :=
  (#[0,1/8,1/4,1/2,1,2,4,8,16,32,64,128,256,512] : Array Rat).map roundUp

/-- Include both directional approximate-DP certificate endpoints.
    For a symmetric certificate this is just the one Rust endpoint. -/
def specificationGrid (g : PrivacyGuarantee) : Array Binary64 :=
  canonicalGrid ++ ([g.forward,g.reverse].filterMap fun d => do
    let b ← d.approxDP
    if validEpsilon b.epsilon then some b.epsilon else none).toArray

def supplementalGrid (tv : Rat) : Array Binary64 :=
  if 0 < tv ∧ tv < 1/8 then
    ((#[1/8,1/4,1/2,1,2,4,8] : Array Rat).map (fun f => f*tv)).filterMap
      (fun e => if 0 < e ∧ e < 1/8 then some (roundUp e) else none)
  else #[]

def sampleLines (g : PrivacyGuarantee) (xs : Array Binary64) : Option (List Line) := do
  let ys ← g.logDeltaBatch xs
  (xs.toList.zip ys.toArray.toList).mapM (fun (e,l) => sampledLine e l)

def constraintsFromSpecification (g : PrivacyGuarantee) : Option Constraints := do
  let xs ← sampleLines g (specificationGrid g)
  match xs with
  | [] => none
  | l :: ls =>
    let extra ← sampleLines g (supplementalGrid l.delta)
    some ⟨l,ls++extra⟩

/-- Validate the finite exact description before exposing an executable
    mechanism. No classical decidability is used by the constructor. -/
def validConstraints (s : Constraints Rat) : Bool :=
  (s.head :: s.tail).all (fun l => decide (0 ≤ l.a ∧ 0 ≤ l.delta ∧ l.delta ≤ 1))

theorem validConstraints_iff (s : Constraints Rat) :
    validConstraints s = true ↔ s.Valid := by
  simp [validConstraints,Constraints.Valid,Line.Valid]

/-- The requested sampled constraints are met in exact rational
    arithmetic, prior to the outward rounding of their reported logs. -/
theorem sampledLine_profile_bound (s : Constraints Rat) (hc : 0 ≤ s.fixed)
    (e l : Binary64) (v : Line) (h : sampledLine e l = some v)
    (hm : v ∈ s.head :: s.tail) :
    profile s v.a ≤ deltaFromLog l := by
  have hv : v.delta = deltaFromLog l := by
    unfold sampledLine at h
    cases he : Model.toRat? e with
    | none => simp [he] at h
    | some eps =>
      rw [he] at h
      change (if 0 ≤ eps ∧ Model.isNaN l = false then some (⟨slopeLower eps,deltaFromLog l⟩ : Line) else none) = some v at h
      split at h
      · exact congrArg Line.delta (Option.some.inj h).symm
      · contradiction
  rw [← hv]
  exact profile_sample_bound s hc v hm

end OpenDP.Canonical
