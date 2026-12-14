module

public import OpenDP.Relational
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

set_option warningAsError true

namespace OpenDP.Relational

private theorem sumMap_bound (f : A → Int) (k : Nat) (xs : List A)
    (h : ∀ x ∈ xs, (f x).natAbs ≤ k) :
    ((xs.map f).sum).natAbs ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans (by omega)

/-- Both aggregates use the same proof: cancel the sum of the common
    rows, then bound the sum over each unmatched portion. -/
theorem sumMap_stable (f : A → Int) (k : Nat) {xs ys : List A} {d : Nat}
    (hxs : ∀ x ∈ xs, (f x).natAbs ≤ k)
    (hys : ∀ y ∈ ys, (f y).natAbs ≤ k)
    (h : SymmetricClose xs ys d) :
    integerAbsoluteClose (xs.map f).sum (ys.map f).sum (d*k) := by
  obtain ⟨c,a,b,hx,hy,hd⟩ := h
  have ha := sumMap_bound f k a (fun x h => hxs x
    (hx.mem_iff.mpr (List.mem_append.mpr (Or.inr h))))
  have hb := sumMap_bound f k b (fun y h => hys y
    (hy.mem_iff.mpr (List.mem_append.mpr (Or.inr h))))
  have hxa : (xs.map f).sum = (c.map f).sum + (a.map f).sum := by
    simpa only [List.map_append,List.sum_append] using (hx.map f).sum_eq
  have hyb : (ys.map f).sum = (c.map f).sum + (b.map f).sum := by
    simpa only [List.map_append,List.sum_append] using (hy.map f).sum_eq
  have he : (xs.map f).sum - (ys.map f).sum = (a.map f).sum - (b.map f).sum := by
    rw [hxa,hyb]
    omega
  have hdiff : ((xs.map f).sum - (ys.map f).sum).natAbs ≤ d*k := by
    rw [he]
    calc
      _ ≤ ((a.map f).sum).natAbs + ((b.map f).sum).natAbs := Int.natAbs_sub_le _ _
      _ ≤ a.length*k + b.length*k := Nat.add_le_add ha hb
      _ = (a.length+b.length)*k := (Nat.add_mul _ _ _).symm
      _ ≤ d*k := Nat.mul_le_mul_right k hd
  have hf : (xs.map f).sum - (ys.map f).sum ≤
      (((xs.map f).sum - (ys.map f).sum).natAbs : Int) := Int.le_natAbs
  have hr : -((xs.map f).sum - (ys.map f).sum) ≤
      (((xs.map f).sum - (ys.map f).sum).natAbs : Int) := by
    simpa only [Int.natAbs_neg] using
      (Int.le_natAbs (a := -((xs.map f).sum - (ys.map f).sum)))
  change (xs.map f).sum ≤ (ys.map f).sum + (↑(d*k) : Int) ∧
    (ys.map f).sum ≤ (xs.map f).sum + (↑(d*k) : Int)
  omega

/-- An executable, proof-bearing bound from the existing scalar descriptor.
    Initially only explicitly bounded analyst domains are accepted. -/
def Expr.magnitude (e : Expr n) (d : RowDomain n) :
    Option {k : Nat // ∀ row, Domain.member d row → (e.eval row).natAbs ≤ k} :=
  match hlo : (e.domain d).bounds.lower, hhi : (e.domain d).bounds.upper with
  | some lo, some hi =>
    some ⟨max lo.natAbs hi.natAbs, by
      intro x hx
      have hv : (e.domain d).bounds.member (e.eval x) := (e.valid d x hx).1
      have h : lo ≤ e.eval x ∧ e.eval x ≤ hi := by
        simpa [Bounds.member,hlo,hhi] using hv
      have hl : -lo ≤ (lo.natAbs : Int) := by
        simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -lo))
      have hu : hi ≤ (hi.natAbs : Int) := Int.le_natAbs
      have h₁ : lo.natAbs ≤ max lo.natAbs hi.natAbs := le_max_left _ _
      have h₂ : hi.natAbs ≤ max lo.natAbs hi.natAbs := le_max_right _ _
      rcases Int.natAbs_eq (e.eval x) with he | he <;> omega⟩
  | _, _ => none

/-- Exact integer semantics, including zero for the empty relation. -/
inductive Aggregate (n : Nat) where
  | count
  | sum : Expr n → Aggregate n

def Aggregate.term (a : Aggregate n) (row : Fin n → Int) : Int :=
  match a with
  | .count => 1
  | .sum e => e.eval row

def Aggregate.eval (a : Aggregate n) (xs : List (Fin n → Int)) : Int :=
  (xs.map a.term).sum

def Aggregate.magnitude (a : Aggregate n) (d : RowDomain n) :
    Option {k : Nat // ∀ row, Domain.member d row → (a.term row).natAbs ≤ k} :=
  match a with
  | .count => some ⟨1, fun _ _ => by simp [Aggregate.term]⟩
  | .sum e => e.magnitude d

/-- No externally supplied stability map or implementation function. -/
def Aggregate.certify (a : Aggregate n) (d : RelationDomain n) :
    Option (VerifiedTransformation (RelationDomain n) SymmetricDistance
      (IntDomain Int) AbsoluteDistance) := do
  let ⟨k,h⟩ ← a.magnitude d.elementDomain
  return {
    inputDomain := d
    inputMetric := .unit
    outputDomain := {}
    outputMetric := .unit
    eval := a.eval
    map := fun (r : Nat) => r*k
    inputCompatible := True.intro
    outputCompatible := True.intro
    valid := fun _ _ => ⟨⟨True.intro,True.intro⟩,⟨True.intro,True.intro⟩⟩
    stable := fun _ _ _ hx hy hxy => (integralRadiusClose_nat _ _).mpr
      (sumMap_stable a.term k (fun x hm => h x (hx.2 x hm))
        (fun y hm => h y (hy.2 y hm)) hxy)
  }

end OpenDP.Relational
