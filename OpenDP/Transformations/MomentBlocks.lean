module

public import OpenDP.Transformations.MomentBatch
public import OpenDP.Math.ListSum
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
# Monomials and product blocks

Exact monomial arithmetic (Cartesian product indices, collecting like
monomials) and product blocks: all products of one coordinate per field, with
their energy bound on a member row and under replacement of a row.
-/

namespace OpenDP

set_option warningAsError true

open scoped BigOperators

/-- Ordered Cartesian products of public coordinate sets. The empty
    product represents a count or a public constant. -/
def momentProductIndices {I : Type} : List (List I) → List (List I)
  | [] => [[]]
  | is :: rest => is.flatMap fun i =>
      (momentProductIndices rest).map (fun js => i :: js)

theorem momentProductIndices_sum {I : Type} (v : I → Rat) (fields : List (List I)) :
    ((momentProductIndices fields).map (fun is => (is.map v).prod)).sum =
      (fields.map (fun is => (is.map v).sum)).prod := by
  induction fields with
  | nil => simp [momentProductIndices]
  | cons is fields ih =>
    simp only [momentProductIndices,List.map_cons,List.prod_cons]
    induction is with
    | nil => simp
    | cons i is ih' =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,
        List.map_cons,List.sum_cons,ih']
      rw [List.map_map]
      change ((momentProductIndices fields).map (fun js => v i * (js.map v).prod)).sum +
          (is.map v).sum * (fields.map (fun is => (is.map v).sum)).prod = _
      rw [List.sum_map_mul_left,ih]
      ring

theorem momentFold_product {I : Type} (xs : List I) (a : Rat) (x : I → Rat) :
    xs.foldl (fun r i => r * x i) a = a * (xs.map x).prod := by
  induction xs generalizing a with
  | nil => simp
  | cons i xs ih =>
    simp only [List.foldl_cons,List.map_cons,List.prod_cons,ih]
    ring

/-- Collect coefficients of equal commutative monomials. The existing
    alias checker takes the inexpensive permutation path; this stronger
    normalization also permits cancellation and linear combinations. -/
def momentInsertMonomial {I : Type} [DecidableEq I] (t : Rat × Multiset I) :
    List (Rat × Multiset I) → List (Rat × Multiset I)
  | [] => [t]
  | u::us => if t.2 = u.2 then (t.1+u.1,u.2)::us
    else u::momentInsertMonomial t us

def momentMonomialsValue {I : Type} (ts : List (Rat × Multiset I)) (x : I → Rat) : Rat :=
  (ts.map (fun t => t.1*(t.2.map x).prod)).sum

theorem momentInsertMonomial_exact {I : Type} [DecidableEq I] (t : Rat × Multiset I)
    (ts : List (Rat × Multiset I)) (x : I → Rat) :
    momentMonomialsValue (momentInsertMonomial t ts) x =
      t.1*(t.2.map x).prod + momentMonomialsValue ts x := by
  induction ts with
  | nil => simp [momentInsertMonomial,momentMonomialsValue]
  | cons u us ih =>
    by_cases h : t.2 = u.2
    · simp [momentInsertMonomial,momentMonomialsValue,h,add_mul]
      ring
    · simp only [momentInsertMonomial,h,ite_false,momentMonomialsValue,List.map_cons,List.sum_cons]
      unfold momentMonomialsValue at ih
      rw [ih]
      ring

def momentCollectMonomials {I : Type} [DecidableEq I] (ts : List (Rat × Multiset I)) :
    List (Rat × Multiset I) :=
  (ts.foldr momentInsertMonomial []).filter (fun t => t.1 != 0)

theorem momentCollectMonomials_exact {I : Type} [DecidableEq I]
    (ts : List (Rat × Multiset I)) (x : I → Rat) :
    momentMonomialsValue (momentCollectMonomials ts) x = momentMonomialsValue ts x := by
  have hf (us : List (Rat × Multiset I)) :
      momentMonomialsValue (us.filter (fun t => t.1 != 0)) x = momentMonomialsValue us x := by
    induction us with
    | nil => rfl
    | cons u us ih =>
      by_cases h : u.1 = 0
      · simp [h,momentMonomialsValue] at ih ⊢
        exact ih
      · simp [h,momentMonomialsValue] at ih ⊢
        exact ih
  unfold momentCollectMonomials
  rw [hf]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldr_cons,momentInsertMonomial_exact,ih]
    rfl

theorem MomentMonomial.exact_sq {I : Type} (t : MomentMonomial I) (x : I → Rat) :
    (t.exact x)^2 =
      ((decodeFloat t.scale).getD 0)^2 * (t.factors.map (fun i => (x i)^2)).prod := by
  rw [MomentMonomial.exact,momentFold_product,mul_pow]
  congr 1
  induction t.factors with
  | nil => simp
  | cons i is ih => simp only [List.map_cons,List.prod_cons,mul_pow,ih]

/-- A full selected field product: first moment, Gram, cross-product,
    weighted variants and count all share the same representation.
    Scaling is public; products of length one and two are sufficient
    for unweighted first and second moments. -/
structure MomentProductBlock (d : MomentFieldDomain) where
  scale : Float
  fields : List (Fin d.fields.size)

def momentFieldChoices (d : MomentFieldDomain) (i : Fin d.fields.size) :
    List (MomentFieldIndex d) :=
  List.ofFn (fun j => ⟨i,j⟩)

def MomentProductBlock.terms (b : MomentProductBlock d) :
    List (MomentMonomial (MomentFieldIndex d)) :=
  (momentProductIndices (b.fields.map (momentFieldChoices d))).map
    (fun is => ⟨b.scale,is⟩)

def MomentProductBlock.sqBound (b : MomentProductBlock d) : Rat :=
  ((decodeFloat b.scale).getD 0)^2 *
    (b.fields.map (fun i => (d.fields[i.val]'i.isLt).radius^2)).prod

theorem momentProduct_le {I : Type} (xs : List I) (f g : I → Rat)
    (hf : ∀ i ∈ xs, 0 ≤ f i) (h : ∀ i ∈ xs, f i ≤ g i) :
    (xs.map f).prod ≤ (xs.map g).prod := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.prod_cons]
    have hi := h i (by simp)
    have htail := ih (fun j hj => hf j (by simp [hj])) (fun j hj => h j (by simp [hj]))
    have hpos : 0 ≤ (xs.map f).prod := by
      apply List.prod_nonneg
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact hf j (by simp [hj])
    exact mul_le_mul hi htail hpos ((hf i (by simp)).trans hi)

/-- Squared norm of a complete field-product block is bounded by the
    product of the public squared field radii, independent of widths. -/
theorem MomentProductBlock.energy_le (b : MomentProductBlock d)
    (xs : Array FloatArray) (hx : Domain.member d xs) :
    (b.terms.map (fun t => (t.exact
      (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0))^2)).sum ≤ b.sqBound := by
  let x (i : MomentFieldIndex d) : Rat :=
    (decodeFloat (momentFieldCoordinate d xs i)).getD 0
  have hfield (i : Fin d.fields.size) :
      0 ≤ ((momentFieldChoices d i).map (fun j => (x j)^2)).sum ∧
      ((momentFieldChoices d i).map (fun j => (x j)^2)).sum ≤
        (d.fields[i.val]'i.isLt).radius^2 := by
    have hm := hx.2 i
    rw [momentFieldChoices,List.map_ofFn]
    change 0 ≤ (List.ofFn (fun j : Fin (d.fields[i.val]'i.isLt).width =>
      (momentRowRat (momentField xs i.val) j.val)^2)).sum ∧
      (List.ofFn (fun j : Fin (d.fields[i.val]'i.isLt).width =>
      (momentRowRat (momentField xs i.val) j.val)^2)).sum ≤ _ 
    refine ⟨?_,hm.2.2.2.1⟩
    apply List.sum_nonneg
    intro q hq
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
    exact sq_nonneg _
  unfold MomentProductBlock.terms MomentProductBlock.sqBound
  rw [List.map_map]
  simp_rw [MomentMonomial.exact_sq]
  change ((momentProductIndices (b.fields.map (momentFieldChoices d))).map
    (fun is => ((decodeFloat b.scale).getD 0)^2 * (is.map (fun i => (x i)^2)).prod)).sum ≤ _
  rw [List.sum_map_mul_left,momentProductIndices_sum,List.map_map]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply momentProduct_le b.fields
  · intro i _
    exact (hfield i).1
  · intro i _
    exact (hfield i).2

/-- Inner products of complete field products factor in the same way
    as their squared norms. Work over rationals, so the certificate is
    independent of the floating-point implementation. -/
theorem MomentProductBlock.inner_eq (b : MomentProductBlock d)
    (x y : MomentFieldIndex d → Rat) :
    (b.terms.map (fun t => t.exact x * t.exact y)).sum =
      ((decodeFloat b.scale).getD 0)^2 *
        (b.fields.map (fun i => ((momentFieldChoices d i).map
          (fun j => x j * y j)).sum)).prod := by
  have hprod (is : List (MomentFieldIndex d)) :
      (is.map x).prod * (is.map y).prod =
        (is.map (fun j => x j * y j)).prod := by
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons,List.prod_cons,← ih]
      ring
  unfold MomentProductBlock.terms
  rw [List.map_map]
  have hterm (is : List (MomentFieldIndex d)) :
      (⟨b.scale,is⟩ : MomentMonomial (MomentFieldIndex d)).exact x *
        (⟨b.scale,is⟩ : MomentMonomial (MomentFieldIndex d)).exact y =
      ((decodeFloat b.scale).getD 0)^2 *
        (is.map (fun j => x j * y j)).prod := by
    simp only [MomentMonomial.exact,momentFold_product,← hprod]
    ring
  simp only [Function.comp_def,hterm]
  rw [List.sum_map_mul_left,momentProductIndices_sum,List.map_map]
  rfl

/-- Odd powers can only be certified nonnegative for nonnegative
    fields. Even powers of an arbitrary field's inner product are
    nonnegative. This includes weighted and partitioned Grams. -/
def MomentProductBlock.nonnegativeInner (b : MomentProductBlock d) : Prop :=
  ∀ i : Fin d.fields.size,
    (d.fields[i.val]'i.isLt).nonnegative = true ∨ b.fields.count i % 2 = 0

instance (b : MomentProductBlock d) : Decidable b.nonnegativeInner := by
  unfold MomentProductBlock.nonnegativeInner
  infer_instance

/-- Full product inner products are nonnegative under the existing
    sign/multiplicity criterion, independently of the output encoding. -/
theorem MomentProductBlock.inner_nonnegative (b : MomentProductBlock d)
    (xs ys : Array FloatArray) (hx : Domain.member d xs) (hy : Domain.member d ys)
    (hp : b.nonnegativeInner) :
    (0 : Rat) ≤ (b.terms.map (fun t =>
      t.exact (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0) *
      t.exact (fun i => (decodeFloat (momentFieldCoordinate d ys i)).getD 0))).sum := by
  let x (i : MomentFieldIndex d) : Rat :=
    (decodeFloat (momentFieldCoordinate d xs i)).getD 0
  let y (i : MomentFieldIndex d) : Rat :=
    (decodeFloat (momentFieldCoordinate d ys i)).getD 0
  have hfield (i : Fin d.fields.size)
      (hi : (d.fields[i.val]'i.isLt).nonnegative = true) :
      0 ≤ ((momentFieldChoices d i).map (fun j => x j*y j)).sum := by
    rw [momentFieldChoices,List.map_ofFn]
    apply List.sum_nonneg
    intro q hq
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
    exact mul_nonneg ((hx.2 i).2.2.2.2 hi j) ((hy.2 i).2.2.2.2 hi j)
  change 0 ≤ (b.terms.map (fun t => t.exact x*t.exact y)).sum
  rw [b.inner_eq,Finset.prod_list_map_count]
  apply mul_nonneg (sq_nonneg _)
  apply Finset.prod_nonneg
  intro i _
  rcases hp i with hpos | heven
  · exact pow_nonneg (hfield i hpos) _
  · have hcount : b.fields.count i = 2*(b.fields.count i / 2) := by omega
    rw [hcount,pow_mul]
    exact pow_nonneg (sq_nonneg _) _

/-- Constants cancel; products with nonnegative inner product have
    squared replacement diameter at most twice their energy bound. -/
def MomentProductBlock.replacementSqBound (b : MomentProductBlock d) : Rat :=
  if b.fields = [] then 0
  else if b.nonnegativeInner then 2*b.sqBound else 4*b.sqBound

theorem MomentProductBlock.replacement_energy_le (b : MomentProductBlock d)
    (xs ys : Array FloatArray) (hx : Domain.member d xs) (hy : Domain.member d ys) :
    (b.terms.map (fun t => (t.exact
      (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0) -
      t.exact (fun i => (decodeFloat (momentFieldCoordinate d ys i)).getD 0))^2)).sum
      ≤ b.replacementSqBound := by
  let x (i : MomentFieldIndex d) : Rat :=
    (decodeFloat (momentFieldCoordinate d xs i)).getD 0
  let y (i : MomentFieldIndex d) : Rat :=
    (decodeFloat (momentFieldCoordinate d ys i)).getD 0
  have hx' : (b.terms.map (fun t => (t.exact x)^2)).sum ≤ b.sqBound :=
    b.energy_le xs hx
  have hy' : (b.terms.map (fun t => (t.exact y)^2)).sum ≤ b.sqBound :=
    b.energy_le ys hy
  have hgeneral : (b.terms.map (fun t => (t.exact x-t.exact y)^2)).sum ≤ 4*b.sqBound := by
    have h (ts : List (MomentMonomial (MomentFieldIndex d))) :
        (ts.map (fun t => (t.exact x-t.exact y)^2)).sum ≤
          2*(ts.map (fun t => (t.exact x)^2)).sum +
          2*(ts.map (fun t => (t.exact y)^2)).sum := by
      induction ts with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons,List.sum_cons]
        nlinarith [sq_nonneg (t.exact x+t.exact y)]
    linarith [h b.terms]
  have hnonneg (hp : b.nonnegativeInner) :
      (b.terms.map (fun t => (t.exact x-t.exact y)^2)).sum ≤ 2*b.sqBound := by
    have hn := b.inner_nonnegative xs ys hx hy hp
    have hd (ts : List (MomentMonomial (MomentFieldIndex d))) :
        (ts.map (fun t => (t.exact x-t.exact y)^2)).sum =
          (ts.map (fun t => (t.exact x)^2)).sum +
          (ts.map (fun t => (t.exact y)^2)).sum -
          2*(ts.map (fun t => t.exact x*t.exact y)).sum := by
      induction ts with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons,List.sum_cons,ih]
        ring
    rw [hd]
    linarith
  change (b.terms.map (fun t => (t.exact x-t.exact y)^2)).sum ≤ _
  unfold MomentProductBlock.replacementSqBound
  split
  next hf =>
    simp [MomentProductBlock.terms,hf,momentProductIndices,MomentMonomial.exact]
  next _ =>
    split
    next hp => exact hnonneg hp
    next _ => exact hgeneral

end OpenDP
