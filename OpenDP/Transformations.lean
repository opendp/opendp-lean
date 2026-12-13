module

public import OpenDP.Metrics

@[expose] public section

set_option warningAsError true

namespace OpenDP


def makeCount [Domain D] (domain : VectorDomain D) (metric : SymmetricDistance) :
    Transformation (VectorDomain D) SymmetricDistance (IntDomain Int) AbsoluteDistance where
  inputDomain := domain
  inputMetric := metric
  outputDomain := {}
  outputMetric := .unit
  inputCompatible := True.intro
  outputCompatible := True.intro
  eval xs := Int.ofNat xs.length
  map (d : Nat) := d
  valid _ _ := ⟨⟨True.intro, True.intro⟩, ⟨True.intro, True.intro⟩⟩
  stable x y d _ _ h := by
    change SymmetricClose x y d at h
    obtain ⟨c,a,b,hx,hy,hd⟩ := h
    have lx := hx.length_eq
    have ly := hy.length_eq
    simp only [List.length_append] at lx ly
    have h₁ : x.length ≤ y.length + d := by omega
    have h₂ : y.length ≤ x.length + d := by omega
    change ((x.length : Int) ≤ (y.length : Int) + (d : Int)) ∧
      ((y.length : Int) ≤ (x.length : Int) + (d : Int))
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

/-- Saturating a count to a machine carrier is a verified, 1-stable cast.
    The resulting space retains the carrier interval independently of
    analyst-specified bounds. -/
def makeSaturateInt (domain : IntDomain Int) (metric : AbsoluteDistance)
    (range : Bounds Int) (h : range.consistent) :
    Transformation (IntDomain Int) AbsoluteDistance (IntDomain Int) AbsoluteDistance where
  inputDomain := domain
  inputMetric := metric
  outputDomain := {carrierBounds := range}
  outputMetric := metric
  inputCompatible := True.intro
  outputCompatible := True.intro
  eval := range.saturate
  map d := d
  valid x _ := ⟨⟨True.intro,True.intro⟩, range.saturate_member h x⟩
  stable x y d _ _ hxy :=
    ⟨range.saturate_le_add x y d hxy.1, range.saturate_le_add y x d hxy.2⟩

def makeSignedCount [Domain D] (domain : VectorDomain D) (metric : SymmetricDistance)
    (width : Nat) :
    Transformation (VectorDomain D) SymmetricDistance (IntDomain Int) AbsoluteDistance :=
  chainCompatible (makeCount domain metric)
    (makeSaturateInt {} .unit (signedCarrierBounds width) (signedCarrierBounds_consistent width))
    rfl rfl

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
  valid _ _ := ⟨⟨True.intro, True.intro⟩, ⟨True.intro, True.intro⟩⟩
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

theorem boundedSum_append (k : Nat) (xs ys : List Nat) :
    boundedSumEval k (xs ++ ys) = boundedSumEval k xs + boundedSumEval k ys := by
  induction xs with
  | nil => simp [boundedSumEval]
  | cons x xs ih => simp [boundedSumEval_cons, ih, Nat.add_assoc]

theorem boundedSum_perm (k : Nat) (h : List.Perm xs ys) :
    boundedSumEval k xs = boundedSumEval k ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [boundedSumEval_cons, ih]
  | swap x y xs => simp only [boundedSumEval_cons]; omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem boundedSum_le (k : Nat) (xs : List Nat) :
    boundedSumEval k xs ≤ k * xs.length := by
  induction xs with
  | nil => simp [boundedSumEval]
  | cons x xs ih =>
    have hx := Nat.min_le_left k x
    simp only [boundedSumEval_cons,List.length_cons,Nat.mul_succ]
    omega

theorem boundedSum_stable (k : Nat) (h : SymmetricClose xs ys d) :
    boundedSumEval k xs ≤ boundedSumEval k ys + k*d ∧
    boundedSumEval k ys ≤ boundedSumEval k xs + k*d := by
  obtain ⟨c,a,b,hx,hy,hd⟩ := h
  rw [boundedSum_perm k hx, boundedSum_perm k hy, boundedSum_append, boundedSum_append]
  have ha := (boundedSum_le k a).trans (Nat.mul_le_mul_left k (show a.length ≤ d by omega))
  have hb := (boundedSum_le k b).trans (Nat.mul_le_mul_left k (show b.length ≤ d by omega))
  omega

def makeBoundedSum (domain : VectorDomain (IntDomain Nat)) (metric : SymmetricDistance)
    (k : Nat) :
    Transformation (VectorDomain (IntDomain Nat)) SymmetricDistance (IntDomain Nat) DirectionalDistance where
  inputDomain := domain
  inputMetric := metric
  outputDomain := {}
  outputMetric := .unit
  inputCompatible := True.intro
  outputCompatible := True.intro
  eval := boundedSumEval k
  map (d : Nat) := (k*d,k*d)
  valid _ _ := ⟨⟨True.intro, True.intro⟩, ⟨True.intro, True.intro⟩⟩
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
  valid x _ := ⟨⟨True.intro, Nat.min_le_right _ _⟩, ⟨True.intro, True.intro⟩⟩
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
