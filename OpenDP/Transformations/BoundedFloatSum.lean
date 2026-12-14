module

public import OpenDP.Transformations.BoundedRatSum
public import OpenDP.Transformations.FloatBounds
import FloatLib.Numerics.Exact.Dyadic.Arithmetic.Proof
import all Init.Data.FloatArray.Basic

@[expose] public section

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange (Model)

/-- Packed fold correspondence, adapted from TorchLean/Tensor/Storage.lean
    (MIT, TorchLean Team). No boxed array is constructed at runtime. -/
theorem packedFold {B : Type} (f : B → Float → B) (init : B) (xs : FloatArray) :
    xs.foldl f init = xs.data.foldl f init := by
  have loop (bound : Nat) (h₁ : bound ≤ xs.size) (h₂ : bound ≤ xs.data.size)
      (i j : Nat) (b : B) :
      FloatArray.foldlM.loop (m := Id) (fun a x => pure (f a x)) xs bound h₁ i j b =
        Array.foldlM.loop (m := Id) (fun a x => pure (f a x)) xs.data bound h₂ i j b := by
    induction i generalizing j b with
    | zero => unfold FloatArray.foldlM.loop Array.foldlM.loop; rfl
    | succ i ih =>
      unfold FloatArray.foldlM.loop Array.foldlM.loop
      by_cases hlt : j < bound
      · simp only [hlt, ↓reduceDIte, ih]
        rfl
      · simp only [hlt, ↓reduceDIte]
  unfold FloatArray.foldl Array.foldl FloatArray.foldlM Array.foldlM
  have hsize : xs.data.size = xs.size := rfl
  simp only [hsize, Nat.le_refl, ↓reduceDIte]
  exact congrArg Id.run (loop ..)

def floatSumContribution (x : Float) : FloatLib.Numerics.Dyadic :=
  (Model.toDyadic? (Numerics.ofFloat x)).getD .zero

/-- Retain the exact location for subsequent continuous noise. Nonfinite
    inputs contribute zero outside the bounded constructor's domain. -/
def exactFloatSum (xs : FloatArray) : Rat :=
  (xs.foldl (fun acc x => acc.add (floatSumContribution x)) FloatLib.Numerics.Dyadic.zero).toRat

private theorem contribution_rat (x : Float) :
    (floatSumContribution x).toRat = (decodeFloat x).getD 0 := by
  change ((Model.toDyadic? (Numerics.ofFloat x)).getD .zero).toRat =
    ((Model.toDyadic? (Numerics.ofFloat x)).map FloatLib.Numerics.Dyadic.toRat).getD 0
  cases Model.toDyadic? (Numerics.ofFloat x) <;>
    simp [FloatLib.Numerics.Dyadic.zero, FloatLib.Numerics.Dyadic.toRat_mk_zero]

private theorem foldExact (xs : List Float) (init : FloatLib.Numerics.Dyadic) :
    (xs.foldl (fun acc x => acc.add (floatSumContribution x)) init).toRat =
      init.toRat + (xs.map (fun x => (decodeFloat x).getD 0)).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, FloatLib.Numerics.Dyadic.add_toRat, contribution_rat]
    simp only [List.map_cons, List.sum_cons, add_assoc]

theorem exactFloatSum_eq (xs : FloatArray) :
    exactFloatSum xs = (xs.data.toList.map (fun x => (decodeFloat x).getD 0)).sum := by
  rw [exactFloatSum, packedFold, ← Array.foldl_toList, foldExact]
  rw [show FloatLib.Numerics.Dyadic.zero.toRat = 0 from
    FloatLib.Numerics.Dyadic.toRat_mk_zero false 0, zero_add]

/-- Bounded packed domain members have finite rational coordinates. -/
theorem boundedFloatArray_decode (lo hi : Float) (a b : Rat)
    (ha : decodeFloat lo = some a) (hb : decodeFloat hi = some b)
    {size : Option Nat} (zs : FloatArray)
    (hz : Domain.member (⟨{bounds := ⟨some lo,some hi⟩},size⟩ : FloatArrayDomain) zs)
    (x : Float) (hm : x ∈ zs.data.toList) :
    ∃ q : Rat, decodeFloat x = some q ∧ |q| ≤ max |a| |b| := by
  have hm' : x ∈ zs.data := by simpa using hm
  obtain ⟨i,hi',rfl⟩ := Array.mem_iff_getElem.mp hm'
  have h := hz.2 ⟨i,by simpa [FloatArray.size] using hi'⟩
  obtain ⟨q,hq,hl,hu⟩ := boundedFloat_decode lo hi _ a b ha hb h
  refine ⟨q,hq,abs_le.mpr ⟨?_,?_⟩⟩
  · have hh : |a| ≤ max |a| |b| := le_max_left _ _
    linarith [neg_abs_le a]
  · exact hu.trans ((le_abs_self b).trans (le_max_right _ _))

/-- Finite endpoint decodes are public construction certificates. -/
def makeBoundedFloatSum (lo hi : Float) (a b : Rat)
    (ha : decodeFloat lo = some a) (hb : decodeFloat hi = some b)
    (size : Option Nat := none) :
    VerifiedTransformation FloatArrayDomain SymmetricDistance RatDomain RatAbsoluteDistance where
  inputDomain := ⟨{bounds := ⟨some lo,some hi⟩},size⟩
  inputMetric := .unit
  outputDomain := {}
  outputMetric := .unit
  eval := exactFloatSum
  map (d : Nat) := (d : Rat)*max |a| |b|
  inputCompatible := True.intro
  outputCompatible := True.intro
  valid _ _ := ⟨True.intro,True.intro⟩
  stable (xs : FloatArray) (ys : FloatArray) (d : Nat) hx hy hxy := by
    let C := max |a| |b|
    have hC : 0 ≤ C := (abs_nonneg a).trans (le_max_left _ _)
    have bound (zs : FloatArray) (hz : Domain.member
        (⟨{bounds := ⟨some lo,some hi⟩},size⟩ : FloatArrayDomain) zs)
        (x : Float) (hm : x ∈ zs.data.toList) : |(decodeFloat x).getD 0| ≤ C := by
      obtain ⟨q,hq,hbq⟩ := boundedFloatArray_decode lo hi a b ha hb zs hz x hm
      rw [hq]
      exact hbq
    change |exactFloatSum xs-exactFloatSum ys| ≤ (d : Rat)*C
    rw [exactFloatSum_eq,exactFloatSum_eq]
    exact boundedRowSum (fun x => (decodeFloat x).getD 0) C hC
      xs.data.toList ys.data.toList d (bound xs hx) (bound ys hy) hxy

end OpenDP
