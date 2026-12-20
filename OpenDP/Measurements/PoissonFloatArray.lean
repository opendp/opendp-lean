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

/-- Reuse the list privacy proof via lossless packing and unpacking,
    while executing the same constructor as the native FloatArray path. -/
def makePoissonFloatArrayExact (m : Measurement FloatArrayDomain SymmetricDistance B Id Compact.Sampler)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hzero : (m.map (0 : Nat)).forward.zeroBound = true) :
    Measurement FloatArrayDomain SymmetricDistance B Id Compact.Sampler :=
  if num = den then m
  else if num = 0 then {
    toProgram := m.toProgram.poissonZeroUnchecked (packFloatPopulation [])
    checked := fun _ _ => {
      normalized := fun _ _ => m.normalized _ ((m.inputDomain.member_asVector _).mpr (by
        rw [packFloatPopulation_toList]
        exact ⟨by simp [FloatArrayDomain.asVector,hsize],by simp⟩))
      private' := fun _ _ _ _ _ _ => PrivacyGuarantee.pureDP_sound _ _ _
        (MaxDivergence.reflexive _) (MaxDivergence.reflexive _)
    }
    }
  else
    let listMeasurement : Measurement (VectorDomain (FloatDomain Float)) SymmetricDistance B Id Compact.Sampler := {
      inputDomain := m.inputDomain.asVector
      inputMetric := m.inputMetric
      inputCompatible := True.intro
      eval xs := m.eval (packFloatPopulation xs)
      map := m.map
      checked := fun _ _ => {
        normalized xs hx := m.normalized _ ((m.inputDomain.member_asVector _).mpr (by simpa using hx))
        private' xs ys n hx hy h := m.private' _ _ n
          ((m.inputDomain.member_asVector _).mpr (by simpa using hx))
          ((m.inputDomain.member_asVector _).mpr (by simpa using hy))
          (show SymmetricClose (packFloatPopulation xs).data.toList
            (packFloatPopulation ys).data.toList n from by
            change SymmetricClose xs ys n at h
            simpa using h)
      }
      }
    {
      toProgram := m.toProgram.poissonInteriorUnchecked (fun xs => xs.data.toList)
        packFloatPopulation num den hd hn (m.map (1 : Nat)).forward (fun s k => s.bind k)
      checked := fun _ _ => {
        normalized xs hx := poissonRelease_normalized listMeasurement.inputDomain hsize num den hd hn
          xs.data.toList listMeasurement.eval ((m.inputDomain.member_asVector xs).mp hx)
          listMeasurement.normalized
        private' xs ys n hx hy h := by
          change (poissonMap (m.map (1 : Nat)).forward ((num : Rat)/den) n).Holds
            ((poissonSample num den hd hn xs.data.toList).bind listMeasurement.eval).law
            ((poissonSample num den hd hn ys.data.toList).bind listMeasurement.eval).law
          rw [poissonRelease_eq_kernel,poissonRelease_eq_kernel]
          exact poissonMap_sound listMeasurement.poissonAccountingInput hsize num den hd hn hzero
            xs.data.toList ys.data.toList n
            ((m.inputDomain.member_asVector xs).mp hx)
            ((m.inputDomain.member_asVector ys).mp hy)
            (show SymmetricClose xs.data.toList ys.data.toList n from h)
      }
      }

theorem makePoissonFloatArrayExact_toProgram
    (m : Measurement FloatArrayDomain SymmetricDistance B Id Compact.Sampler)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hzero : (m.map (0 : Nat)).forward.zeroBound = true) :
    (makePoissonFloatArrayExact m hsize num den hd hn hzero).toProgram =
      m.toProgram.poissonUnchecked (fun xs => xs.data.toList) packFloatPopulation
        num den hd hn (m.map (1 : Nat)).forward (fun s k => s.bind k) := by
  by_cases hf : num = den
  · simp [makePoissonFloatArrayExact,Internal.MeasurementProgram.poissonUnchecked,hf]
  · by_cases hz : num = 0
    · simp [makePoissonFloatArrayExact,Internal.MeasurementProgram.poissonUnchecked,hz,Ne.symm (Nat.ne_of_gt hd)]
    · simp [makePoissonFloatArrayExact,Internal.MeasurementProgram.poissonUnchecked,hf,hz]

def makePoissonFloatArray (m : Measurement FloatArrayDomain SymmetricDistance B Id Compact.Sampler)
    (num den : Nat) : Option (Measurement FloatArrayDomain SymmetricDistance B Id Compact.Sampler) :=
  if hs : m.inputDomain.size = none then
    if hd : 0 < den then
      if hn : num ≤ den then
        if hz : (m.map (0 : Nat)).forward.zeroBound = true then
          some (makePoissonFloatArrayExact m hs num den hd hn hz)
        else none
      else none
    else none
  else none

end OpenDP
