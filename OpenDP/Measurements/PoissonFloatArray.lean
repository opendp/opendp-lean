module

public import OpenDP.Measurements.PoissonProfile
import all Init.Data.FloatArray.Basic

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Packed binary64 populations have exactly the existing list semantics.
    These conversions do not round or compare floating-point records. -/
def FloatArrayDomain.asVector (d : FloatArrayDomain) : VectorDomain (FloatDomain Float) :=
  ⟨d.elementDomain,d.size⟩

def packFloatPopulation (xs : List Float) : FloatArray :=
  ⟨xs.toArray⟩

@[simp] theorem packFloatPopulation_toList (xs : List Float) :
    (packFloatPopulation xs).data.toList = xs := by
  simp [packFloatPopulation]

@[simp] theorem packFloatPopulation_roundtrip (xs : FloatArray) :
    packFloatPopulation xs.data.toList = xs := by
  cases xs
  simp [packFloatPopulation]

theorem FloatArrayDomain.member_asVector (d : FloatArrayDomain) (xs : FloatArray) :
    Domain.member d xs ↔ Domain.member d.asVector xs.data.toList := by
  cases xs with
  | mk a =>
    change ((match d.size with | none => True | some n => a.size = n) ∧
      ∀ i : Fin a.size, Domain.member d.elementDomain (a[i.val]'i.isLt)) ↔
      ((match d.size with | none => True | some n => a.toList.length = n) ∧
        ∀ x ∈ a.toList, Domain.member d.elementDomain x)
    rw [Array.length_toList]
    constructor
    · rintro ⟨hs,hm⟩
      refine ⟨hs,?_⟩
      intro x hx
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
      have hi' : i < a.size := by simpa using hi
      have h := hm ⟨i,hi'⟩
      have eq : a[i]'hi' = x := by simpa using he
      exact eq ▸ h
    · rintro ⟨hs,hm⟩
      refine ⟨hs,?_⟩
      intro i
      apply hm
      apply List.mem_iff_getElem.mpr
      refine ⟨i.val,by simp,?_⟩
      simp

/-- Reuse the proved list constructor via lossless packing and unpacking. -/
def makePoissonFloatArray (m : VerifiedMeasurement FloatArrayDomain SymmetricDistance B)
    (num den : Nat) : Option (VerifiedMeasurement FloatArrayDomain SymmetricDistance B) := do
  let listMeasurement : VerifiedMeasurement (VectorDomain (FloatDomain Float)) SymmetricDistance B := {
    inputDomain := m.inputDomain.asVector
    inputMetric := m.inputMetric
    inputCompatible := True.intro
    eval xs := m.eval (packFloatPopulation xs)
    map := m.map
    normalized xs hx := m.normalized _ ((m.inputDomain.member_asVector _).mpr (by simpa using hx))
    private' xs ys n hx hy h := m.private' _ _ n
      ((m.inputDomain.member_asVector _).mpr (by simpa using hx))
      ((m.inputDomain.member_asVector _).mpr (by simpa using hy))
      (show SymmetricClose (packFloatPopulation xs).data.toList
        (packFloatPopulation ys).data.toList n from by
        change SymmetricClose xs ys n at h
        simpa using h) }
  match h : makePoisson listMeasurement num den with
  | none => none
  | some sampled =>
    have hd : sampled.inputDomain = m.inputDomain.asVector :=
      makePoisson_inputDomain listMeasurement sampled num den h
    some {
      inputDomain := m.inputDomain
      inputMetric := m.inputMetric
      inputCompatible := m.inputCompatible
      eval xs := sampled.eval xs.data.toList
      map := sampled.map
      normalized xs hx := sampled.normalized _ (hd.symm ▸ (m.inputDomain.member_asVector xs).mp hx)
      private' xs ys n hx hy h := sampled.private' _ _ n
        (hd.symm ▸ (m.inputDomain.member_asVector xs).mp hx)
        (hd.symm ▸ (m.inputDomain.member_asVector ys).mp hy)
        (show SymmetricClose xs.data.toList ys.data.toList n from h) }

end OpenDP
