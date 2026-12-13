module

public import OpenDP.Metrics

@[expose] public section

set_option warningAsError true

namespace OpenDP


theorem edits_length (h : Edits xs ys d) :
    xs.length ≤ ys.length + d ∧ ys.length ≤ xs.length + d := by
  induction h with
  | nil d => simp
  | keep a h ih => simp only [List.length_cons] at *; omega
  | left a h ih => simp only [List.length_cons] at *; omega
  | right a h ih => simp only [List.length_cons] at *; omega

def makeCount [Domain D] (domain : VectorDomain D) (metric : InsertDeleteDistance) :
    Transformation (VectorDomain D) InsertDeleteDistance (IntDomain Nat) DirectionalDistance where
  inputDomain := domain
  inputMetric := metric
  outputDomain := {}
  outputMetric := .unit
  inputCompatible := True.intro
  outputCompatible := True.intro
  eval xs := xs.length
  map (d : Nat) := (d,d)
  valid _ _ := ⟨True.intro, True.intro⟩
  stable _ _ _ _ _ h := edits_length h

/-- Packed-array count under the weaker length-only metric. -/
def makeFloatArrayCount (domain : FloatArrayDomain) (metric : LengthDistance) :
    Transformation FloatArrayDomain LengthDistance (IntDomain Nat) DirectionalDistance where
  inputDomain := domain
  inputMetric := metric
  outputDomain := {}
  outputMetric := .unit
  inputCompatible := True.intro
  outputCompatible := True.intro
  eval (xs : FloatArray) := xs.size
  map (d : Nat) := (d,d)
  valid _ _ := ⟨True.intro, True.intro⟩
  stable _ _ _ _ _ h := h

/-- Exact bounded sum on nonnegative integer records. Clipping is fused
    into accumulation; the public bound is not a domain promise. -/
def boundedSumEval (k : Nat) (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => acc + min k x) 0

theorem boundedSumEval_cons (k a : Nat) (xs : List Nat) :
    boundedSumEval k (a :: xs) = min k a + boundedSumEval k xs := by
  have fold (ys : List Nat) (acc : Nat) :
      ys.foldl (fun n x => n + min k x) acc =
        acc + ys.foldl (fun n x => n + min k x) 0 := by
    induction ys generalizing acc with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + min k y), ih (min k y), Nat.add_assoc]
  simpa [boundedSumEval] using fold xs (min k a)

theorem boundedSum_stable (k : Nat) (h : Edits xs ys d) :
    boundedSumEval k xs ≤ boundedSumEval k ys + k*d ∧
    boundedSumEval k ys ≤ boundedSumEval k xs + k*d := by
  induction h with
  | nil d => simp [boundedSumEval]
  | keep a h ih =>
    simp only [boundedSumEval_cons] at *
    omega
  | left a h ih =>
    have ha : min k a ≤ k := Nat.min_le_left _ _
    simp only [boundedSumEval_cons,Nat.mul_succ] at *
    omega
  | right a h ih =>
    have ha : min k a ≤ k := Nat.min_le_left _ _
    simp only [boundedSumEval_cons,Nat.mul_succ] at *
    omega

def makeBoundedSum (domain : VectorDomain (IntDomain Nat)) (metric : InsertDeleteDistance)
    (k : Nat) :
    Transformation (VectorDomain (IntDomain Nat)) InsertDeleteDistance (IntDomain Nat) DirectionalDistance where
  inputDomain := domain
  inputMetric := metric
  outputDomain := {}
  outputMetric := .unit
  inputCompatible := True.intro
  outputCompatible := True.intro
  eval := boundedSumEval k
  map (d : Nat) := (k*d,k*d)
  valid _ _ := ⟨True.intro, True.intro⟩
  stable _ _ _ _ _ h := boundedSum_stable k h

def makeClamp (domain : IntDomain Nat) (metric : DirectionalDistance) (k : Nat) :
    Transformation (IntDomain Nat) DirectionalDistance (IntDomain Nat) DirectionalDistance where
  inputDomain := domain
  inputMetric := metric
  outputDomain := {bounds := {upper := some k}}
  outputMetric := .unit
  inputCompatible := True.intro
  outputCompatible := True.intro
  eval x := Nat.min x k
  map d := d
  valid x _ := ⟨True.intro, Nat.min_le_right _ _⟩
  stable (x : Nat) (y : Nat) (d : Nat × Nat) _ _ h := by
    have bound (a b e : Nat) (h : a ≤ b+e) : min a k ≤ min b k+e := by omega
    exact ⟨bound x y d.1 h.1, bound y x d.2 h.2⟩

def nonzero (domain : IntDomain Nat) :
    Transformation (IntDomain Nat) DirectionalDistance BoolDomain DiscreteDistance where
  inputDomain := domain
  inputMetric := .unit
  outputDomain := .all
  outputMetric := .unit
  inputCompatible := True.intro
  outputCompatible := True.intro
  eval (x : Nat) := x != 0
  map (d : Nat × Nat) := d.1 != 0 || d.2 != 0
  valid _ _ := True.intro
  stable (x : Nat) (y : Nat) (d : Nat × Nat) _ _ h := by
    change Nat.le x (Nat.add y d.1) ∧ Nat.le y (Nat.add x d.2) at h
    change (d.1 != 0 || d.2 != 0) = true ∨ (x != 0) = (y != 0)
    by_cases h₁ : d.1 = 0
    · by_cases h₂ : d.2 = 0
      · right
        have hxy : (x : Nat) ≤ y := by simpa [h₁] using h.1
        have hyx : (y : Nat) ≤ x := by simpa [h₂] using h.2
        have he : x = y := Nat.le_antisymm hxy hyx
        rw [he]
      · left
        simp [h₂]
    · left
      simp [h₁]


end OpenDP
