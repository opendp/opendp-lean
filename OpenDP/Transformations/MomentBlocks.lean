module

public import OpenDP.Transformations.SelectedMoments
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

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

/-- Constructor-time symbolic terms for checking a proposed scaled alias.
    Products commute in the ideal rational semantics; the native evaluation
    schedule is unchanged. This check does not search for polynomial identities. -/
def MomentCoordinate.aliasTerms {I : Type} (c : MomentCoordinate I) (q : Rat) :
    List (Rat × Multiset I) :=
  match c with
  | .term t => [(q * (decodeFloat t.scale).getD 0, (t.factors : Multiset I))]
  | .add a b => a.aliasTerms q ++ b.aliasTerms q
  | .scale a s => a.aliasTerms (q * (decodeFloat s).getD 0)

theorem MomentCoordinate.aliasTerms_exact {I : Type} (c : MomentCoordinate I)
    (q : Rat) (x : I → Rat) :
    ((c.aliasTerms q).map (fun t => t.1 * (t.2.map x).prod)).sum = q * c.exact x := by
  induction c generalizing q with
  | term t =>
    simp [MomentCoordinate.aliasTerms,MomentCoordinate.exact,MomentTerm.exact,
      momentFold_product,mul_assoc]
  | add a b ha hb =>
    simp [MomentCoordinate.aliasTerms,MomentCoordinate.exact,ha,hb,mul_add]
  | scale a s ha =>
    simp [MomentCoordinate.aliasTerms,MomentCoordinate.exact,ha]
    ring

/-- Check an index and its exact decoder scale against the original logical
    coordinate. The checked view points into the actual certified terms. -/
structure CertifiedMomentAlias {I : Type} (physical : Array (MomentCoordinate I))
    (logical : MomentCoordinate I) where
  index : Fin physical.size
  ratio : Rat
  sound : ∀ x, logical.exact x = ratio * physical[index.val].exact x

def certifyMomentAlias? {I : Type} [DecidableEq I] (physical : Array (MomentCoordinate I))
    (logical : MomentCoordinate I) (index : Nat) (ratio : Rat) :
    Option (CertifiedMomentAlias physical logical) :=
  if hi : index < physical.size then
    if h : (logical.aliasTerms 1).Perm (physical[index].aliasTerms ratio) then
      some ⟨⟨index,hi⟩,ratio,fun x => by
        have he := (h.map (fun t => t.1 * (t.2.map x).prod)).sum_eq
        simpa only [MomentCoordinate.aliasTerms_exact,one_mul] using he⟩
    else none
  else none

/-- A checked per-unit alias is also exact after summing complete units. -/
theorem CertifiedMomentAlias.sum_exact {I : Type} {physical : Array (MomentCoordinate I)}
    {logical : MomentCoordinate I} (v : CertifiedMomentAlias physical logical)
    (rows : List (I → Rat)) :
    (rows.map (fun x => logical.exact x)).sum =
      v.ratio * (rows.map (fun x => physical[v.index.val].exact x)).sum := by
  simp only [v.sound]
  rw [List.sum_map_mul_left]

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

/-- Exact sparse linear reconstruction of a coordinate. The coefficients
    are rational, including those not representable in binary64. -/
structure CertifiedMomentLinearView {I : Type} (physical : Array (MomentCoordinate I))
    (logical : MomentCoordinate I) where
  weights : List (Fin physical.size × Rat)
  sound : ∀ x, logical.exact x =
    (weights.map (fun w => w.2*physical[w.1.val].exact x)).sum

def certifyMomentLinearView? {I : Type} [DecidableEq I]
    (physical : Array (MomentCoordinate I)) (logical : MomentCoordinate I)
    (weights : List (Nat × Rat)) : Option (CertifiedMomentLinearView physical logical) := do
  let ws : List (Fin physical.size × Rat) ← weights.mapM fun (j,q) => if h : j < physical.size then
    some (⟨j,h⟩,q) else none
  let expanded := ws.flatMap (fun (w : Fin physical.size × Rat) =>
    physical[w.1.val].aliasTerms w.2)
  if h : (momentCollectMonomials (logical.aliasTerms 1)).Perm
      (momentCollectMonomials expanded) then
    return ⟨ws,fun x => by
      have he := (h.map (fun t => t.1*(t.2.map x).prod)).sum_eq
      change momentMonomialsValue _ x = momentMonomialsValue _ x at he
      rw [momentCollectMonomials_exact,momentCollectMonomials_exact] at he
      have hl : momentMonomialsValue (logical.aliasTerms 1) x = logical.exact x := by
        simp [momentMonomialsValue,MomentCoordinate.aliasTerms_exact]
      have hr (ls : List (Fin physical.size × Rat)) :
          momentMonomialsValue (ls.flatMap (fun w => physical[w.1.val].aliasTerms w.2)) x =
            (ls.map (fun w => w.2*physical[w.1.val].exact x)).sum := by
        induction ls with
        | nil => rfl
        | cons t ls ih =>
          simp only [List.flatMap_cons,momentMonomialsValue,List.map_append,List.sum_append,
            List.map_cons,List.sum_cons,MomentCoordinate.aliasTerms_exact]
          unfold momentMonomialsValue at ih
          rw [ih]
      dsimp only [expanded] at he
      rw [hl,hr] at he
      exact he⟩
  else none

/-- An exact sparse per-unit view remains exact after dataset reduction. -/
theorem CertifiedMomentLinearView.sum_exact {I : Type}
    {physical : Array (MomentCoordinate I)} {logical : MomentCoordinate I}
    (v : CertifiedMomentLinearView physical logical) (rows : List (I → Rat)) :
    (rows.map (fun x => logical.exact x)).sum =
      (v.weights.map (fun w => w.2*(rows.map
        (fun x => physical[w.1.val].exact x)).sum)).sum := by
  simp only [v.sound]
  induction rows with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    induction v.weights with
    | nil => simp
    | cons w ws ih' =>
      simp only [List.map_cons,List.sum_cons] at ih' ⊢
      rw [mul_add,← ih']
      ring

/-- One sparse row, including repeated indices, evaluates as a linear
    form on the physical coordinates. -/
theorem momentSparseRow_eval {n : Nat} (ws : List (Fin n × Rat)) (z : Fin n → Rat) :
    (ws.map (fun w => w.2*z w.1)).sum =
      ∑ j, (ws.map (fun w => if w.1 = j then w.2 else 0)).sum*z j := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,← ih]
    congr 1
    rw [Finset.sum_eq_single w.1]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

/-- The adjoint of the sparse linear view is a scatter-add, not an
    independently privatized contrast vector. -/
theorem momentSparse_adjoint {m n : Nat} (ws : Fin m → List (Fin n × Rat))
    (u : Fin m → Rat) (z : Fin n → Rat) :
    (∑ i, u i*( (ws i).map (fun w => w.2*z w.1)).sum) =
      ∑ j, (∑ i, u i*((ws i).map (fun w => if w.1 = j then w.2 else 0)).sum)*z j := by
  calc
    _ = ∑ i, ∑ j, u i*((ws i).map (fun w => if w.1 = j then w.2 else 0)).sum*z j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [momentSparseRow_eval,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j, ∑ i, u i*((ws i).map (fun w => if w.1 = j then w.2 else 0)).sum*z j :=
      Finset.sum_comm
    _ = _ := by simp_rw [Finset.sum_mul]

/-- Sparse single-coordinate views have the scatter-add adjoint used for
    rational contrasts. Repeated indices add to the same noise coordinate. -/
theorem momentAlias_adjoint {m n : Nat} (ix : Fin m → Fin n) (r u : Fin m → Rat)
    (z : Fin n → Rat) :
    (∑ i, u i * (r i * z (ix i))) =
      ∑ j, (∑ i, if ix i = j then r i * u i else 0) * z j := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul,zero_mul]
  rw [Finset.sum_eq_single (ix i)]
  · simp [mul_comm,mul_left_comm]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem MomentTerm.exact_sq {I : Type} (t : MomentTerm I) (x : I → Rat) :
    (t.exact x)^2 =
      ((decodeFloat t.scale).getD 0)^2 * (t.factors.map (fun i => (x i)^2)).prod := by
  rw [MomentTerm.exact,momentFold_product,mul_pow]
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
    List (MomentTerm (MomentFieldIndex d)) :=
  (momentProductIndices (b.fields.map (momentFieldChoices d))).map
    (fun is => ⟨b.scale,is⟩)

theorem momentProductIndices_append_one (fields : List (List I)) (right : List I) :
    momentProductIndices (fields ++ [right]) =
      (momentProductIndices fields).flatMap (fun is => right.map (fun j => is ++ [j])) := by
  induction fields with
  | nil =>
    simp only [List.nil_append,momentProductIndices,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    induction right with
    | nil => rfl
    | cons j js ih =>
      change [[j]] ++ List.flatMap (fun i => List.map (fun zs => i :: zs) [[]]) js =
        [[j]] ++ (List.map (fun k => [k]) js)
      exact congrArg (List.append [ [j] ]) ih
  | cons is rest ih =>
    simp [momentProductIndices,ih,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,
      List.map_map,Function.comp_def]

/-- Keep the original rectangle rather than forming the left operand
    again for every selected right coordinate. Counts and first
    moments use the ordinary reduction. -/
def MomentProductBlock.program (b : MomentProductBlock d) :
    MomentProgram (b.terms.map MomentCoordinate.term) :=
  match h : b.fields.reverse with
  | last :: next :: rest => by
    let preFields := (next :: rest).reverse
    have hs : b.fields = preFields ++ [last] := by
      simpa [preFields] using congrArg List.reverse h
    let left : MomentProductBlock d := ⟨b.scale,preFields⟩
    simpa [momentCrossTerms,MomentProductBlock.terms,left,hs,
      momentProductIndices_append_one,List.map_flatMap,List.flatMap_map,List.map_map,
      Function.comp_def] using MomentProgram.cross left.terms (momentFieldChoices d last)
  | _ => MomentProgram.scalar _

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
  simp_rw [MomentTerm.exact_sq]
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
      (⟨b.scale,is⟩ : MomentTerm (MomentFieldIndex d)).exact x *
        (⟨b.scale,is⟩ : MomentTerm (MomentFieldIndex d)).exact y =
      ((decodeFloat b.scale).getD 0)^2 *
        (is.map (fun j => x j * y j)).prod := by
    simp only [MomentTerm.exact,momentFold_product,← hprod]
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
    have h (ts : List (MomentTerm (MomentFieldIndex d))) :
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
    have hd (ts : List (MomentTerm (MomentFieldIndex d))) :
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
    simp [MomentProductBlock.terms,hf,momentProductIndices,MomentTerm.exact]
  next _ =>
    split
    next hp => exact hnonneg hp
    next _ => exact hgeneral

/-- A block's public description and its proved ideal energy budgets.
    All proofs are erased; the runtime still evaluates the selected terms. -/
structure CertifiedMomentBlock (d : MomentFieldDomain) where
  terms : List (MomentCoordinate (MomentFieldIndex d))
  sqBound : Rat
  replacementSqBound : Rat
  energy_le : ∀ xs, Domain.member d xs →
    (terms.map (fun t => (t.exact
      (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0))^2)).sum ≤ sqBound
  replacement_energy_le : ∀ xs ys, Domain.member d xs → Domain.member d ys →
    (terms.map (fun t => (t.exact
      (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0) -
      t.exact (fun i => (decodeFloat (momentFieldCoordinate d ys i)).getD 0))^2)).sum
      ≤ replacementSqBound
  program : MomentProgram terms

/-- A monomial certificate lifts without any change in runtime operations
    or in its exact energy bounds. -/
def certifyMomentTerms (terms : List (MomentTerm (MomentFieldIndex d))) (C D : Rat)
    (hC : ∀ xs, Domain.member d xs →
      (terms.map (fun t => (t.exact
        (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0))^2)).sum ≤ C)
    (hD : ∀ xs ys, Domain.member d xs → Domain.member d ys →
      (terms.map (fun t => (t.exact
        (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0) -
        t.exact (fun i => (decodeFloat (momentFieldCoordinate d ys i)).getD 0))^2)).sum ≤ D) :
    CertifiedMomentBlock d :=
  ⟨terms.map MomentCoordinate.term,C,D,
    fun xs hx => by
      simpa only [List.map_map,Function.comp_def,MomentCoordinate.exact] using hC xs hx,
    fun xs ys hx hy => by
      simpa only [List.map_map,Function.comp_def,MomentCoordinate.exact] using hD xs ys hx hy,
    MomentProgram.scalar _⟩

/-- An ordered encoding contracts the ideal energy of one full product,
    both for a single row and for a replacement. The full product is
    retained as geometry, not evaluated by the numerical kernel. -/
structure MomentProductEncoding (d : MomentFieldDomain) where
  full : MomentProductBlock d
  terms : List (MomentTerm (MomentFieldIndex d))
  energy_le : ∀ x : MomentFieldIndex d → Rat,
    (terms.map (fun t => (t.exact x)^2)).sum ≤
      (full.terms.map (fun t => (t.exact x)^2)).sum
  replacement_energy_le : ∀ x y : MomentFieldIndex d → Rat,
    (terms.map (fun t => (t.exact x-t.exact y)^2)).sum ≤
      (full.terms.map (fun t => (t.exact x-t.exact y)^2)).sum

def MomentProductBlock.encoding (b : MomentProductBlock d) : MomentProductEncoding d :=
  ⟨b,b.terms,fun _ => le_rfl,fun _ _ => le_rfl⟩

def MomentProductEncoding.certify (e : MomentProductEncoding d) : CertifiedMomentBlock d :=
  certifyMomentTerms e.terms e.full.sqBound e.full.replacementSqBound
    (fun xs hx => (e.energy_le _).trans (e.full.energy_le xs hx))
    (fun xs ys hx hy => (e.replacement_energy_le _ _).trans (e.full.replacement_energy_le xs ys hx hy))

def MomentProductBlock.certify (b : MomentProductBlock d) : CertifiedMomentBlock d :=
  { b.encoding.certify with program := b.program }

theorem blockSum_le {B T : Type} (bs : List B) (terms : B → List T)
    (energy : T → Rat) (bound : B → Rat)
    (hb : ∀ b ∈ bs, ((terms b).map energy).sum ≤ bound b) :
    ((bs.flatMap terms).map energy).sum ≤ (bs.map bound).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    exact add_le_add (hb b (by simp)) (ih (fun a ha => hb a (by simp [ha])))

/-- A coordinate can use any native computation with the common numerical
    certificate. Polynomials and occupied contractions share this interface. -/
structure CertifiedUnitCoordinate {D : Type} [Domain D] (d : D) where
  eval : Domain.Carrier D → Float
  ideal : Domain.Carrier D → Rat
  bounds : MomentBounds
  sound : ∀ x, Domain.member d x →
    |ideal x| ≤ bounds.ideal ∧ ∃ q : Rat, decodeFloat (eval x) = some q ∧
      |q| ≤ bounds.rounded ∧ |q-ideal x| ≤ bounds.error

structure CertifiedUnitBlock {D : Type} [Domain D] (d : D) where
  coordinates : List (CertifiedUnitCoordinate d)
  sqBound : Rat
  replacementSqBound : Rat
  energy_le : ∀ xs, Domain.member d xs →
    (coordinates.map (fun c => (c.ideal xs)^2)).sum ≤ sqBound
  replacement_energy_le : ∀ xs ys, Domain.member d xs → Domain.member d ys →
    (coordinates.map (fun c => (c.ideal xs-c.ideal ys)^2)).sum ≤ replacementSqBound
  run : List (Domain.Carrier D) → List Float
  run_sound : ∀ xs, run xs = coordinates.map (fun c => nativeMomentCoordinate c.eval xs)

/-- Reuse an existing block on a larger privacy unit via a certified
    deterministic unit map. The computation retains the original tensor
    schedule, and its ideal energy and numerical budgets are unchanged. -/
def CertifiedUnitBlock.pullback {D E : Type} [Domain D] [Domain E]
    {d : D} {e : E} (b : CertifiedUnitBlock e)
    (f : Domain.Carrier D → Domain.Carrier E)
    (hf : ∀ x, Domain.member d x → Domain.member e (f x)) : CertifiedUnitBlock d :=
  let pull (c : CertifiedUnitCoordinate e) : CertifiedUnitCoordinate d :=
    ⟨fun x => c.eval (f x),fun x => c.ideal (f x),c.bounds,
      fun x hx => c.sound (f x) (hf x hx)⟩
  ⟨b.coordinates.map pull,b.sqBound,b.replacementSqBound,
    fun x hx => by
      simpa only [List.map_map,Function.comp_def,pull] using b.energy_le (f x) (hf x hx),
    fun x y hx hy => by
      simpa only [List.map_map,Function.comp_def,pull] using
        b.replacement_energy_le (f x) (f y) (hf x hx) (hf y hy),
    fun xs => b.run (xs.map f),
    fun xs => by
      rw [b.run_sound]
      simp only [List.map_map,Function.comp_def,pull,nativeMomentCoordinate_map]⟩

/-- A fixed-width tensor workload lowers without enumerating its
    geometry a second time or duplicating the outer reduction. -/
def CertifiedUnitBlock.ofFn {D : Type} [Domain D] {d : D} {k : Nat}
    (cs : Fin k → CertifiedUnitCoordinate d) (C2 D2 : Rat)
    (hC : ∀ x, Domain.member d x →
      (List.ofFn (fun i => ((cs i).ideal x)^2)).sum ≤ C2)
    (hD : ∀ x y, Domain.member d x → Domain.member d y →
      (List.ofFn (fun i => ((cs i).ideal x-(cs i).ideal y)^2)).sum ≤ D2)
    (compute : List (Domain.Carrier D) → Array Float)
    (hcompute : ∀ xs, compute xs = nativeMoments (fun x i => (cs i).eval x) xs) :
    CertifiedUnitBlock d :=
  ⟨List.ofFn cs,C2,D2,
    fun x hx => by simpa only [List.map_ofFn,Function.comp_def] using hC x hx,
    fun x y hx hy => by simpa only [List.map_ofFn,Function.comp_def] using hD x y hx hy,
    fun xs => (compute xs).toList,
    fun xs => by
      rw [hcompute]
      simp [nativeMoments,nativeMomentCoordinate,List.map_ofFn,Function.comp_def]⟩

/-- Concatenate independently certified blocks, retaining their tensor
    schedules and adding their squared energy bounds. -/
def CertifiedUnitBlock.concat {D : Type} [Domain D] {d : D}
    (blocks : List (CertifiedUnitBlock d)) : CertifiedUnitBlock d :=
  ⟨blocks.flatMap CertifiedUnitBlock.coordinates,
    (blocks.map CertifiedUnitBlock.sqBound).sum,
    (blocks.map CertifiedUnitBlock.replacementSqBound).sum,
    fun x hx => blockSum_le blocks CertifiedUnitBlock.coordinates
      (fun c => (c.ideal x)^2) CertifiedUnitBlock.sqBound
      (fun b _ => b.energy_le x hx),
    fun x y hx hy => blockSum_le blocks CertifiedUnitBlock.coordinates
      (fun c => (c.ideal x-c.ideal y)^2) CertifiedUnitBlock.replacementSqBound
      (fun b _ => b.replacement_energy_le x y hx hy),
    fun xs => blocks.flatMap (fun b => b.run xs),
    fun xs => by
      induction blocks with
      | nil => rfl
      | cons b bs ih => simp only [List.flatMap_cons,List.map_append,b.run_sound,ih]⟩

def CertifiedUnitBlock.coordinate {D : Type} [Domain D] {d : D}
    (b : CertifiedUnitBlock d) (i : Fin b.coordinates.length) : CertifiedUnitCoordinate d :=
  b.coordinates[i.val]'i.isLt

/-- Materialize coordinates once for public certificate construction.
    The proof-only list view and the indexed executable view agree. -/
def CertifiedUnitBlock.indexed {D : Type} [Domain D] {d : D}
    (b : CertifiedUnitBlock d) :
    {f : Fin b.coordinates.length → CertifiedUnitCoordinate d // f = b.coordinate} :=
  let cs := b.coordinates.toArray
  ⟨fun i => cs[i.val]'(by simp [cs]), by
    funext i
    simp [cs,CertifiedUnitBlock.coordinate]⟩

theorem CertifiedUnitBlock.coordinates_ofFn {D : Type} [Domain D] {d : D}
    (b : CertifiedUnitBlock d) : List.ofFn b.coordinate = b.coordinates := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [CertifiedUnitBlock.coordinate]

theorem CertifiedUnitBlock.coordinate_sum {D : Type} [Domain D] {d : D}
    (b : CertifiedUnitBlock d) (energy : CertifiedUnitCoordinate d → Rat) :
    (List.ofFn (fun i => energy (b.coordinate i))).sum =
      (b.coordinates.map energy).sum := by
  have h := congrArg (List.map energy) b.coordinates_ofFn
  rw [List.map_ofFn] at h
  exact congrArg List.sum h

def CertifiedUnitBlock.compute {D : Type} [Domain D] {d : D}
    (b : CertifiedUnitBlock d) :
    {f : List (Domain.Carrier D) → Array Float //
      ∀ xs, f xs = nativeMoments (fun x i => (b.coordinate i).eval x) xs} :=
  ⟨fun xs => (b.run xs).toArray,fun xs => by
    change (b.run xs).toArray = _
    rw [b.run_sound]
    apply Array.ext
    · simp [nativeMoments]
    · intro i hi hj
      simp [nativeMoments,nativeMomentCoordinate,CertifiedUnitBlock.coordinate]⟩

/-- Charge the joint ideal and numerical bounds once. -/
def makeCertifiedUnitBlocksWithEval? {D : Type} [Domain D] (domain : D) (n : Nat)
    (blocks : List (CertifiedUnitBlock domain)) (fixed : Bool := true) :
    Option {t : Transformation (MomentDatasetDomain D) SymmetricDistance
      FloatArrayDomain (L2Distance Rat) // ∀ xs, t.eval xs = ⟨(blocks.flatMap fun b => b.run xs).toArray⟩} :=
  let b := CertifiedUnitBlock.concat blocks
  let indexed := b.indexed
  makeBoundedMomentsWithEval? domain n fixed (fun x i => (indexed.val i).eval x)
    (fun x i => (indexed.val i).ideal x) (fun i => (indexed.val i).bounds)
    (fun x hx i => (indexed.val i).sound x hx)
    (some ⟨b.sqBound,fun xs hx => by
      rw [indexed.property,b.coordinate_sum (fun c => (c.ideal xs)^2)]
      exact b.energy_le xs hx⟩)
    (some ⟨b.replacementSqBound,fun xs ys hx hy => by
      rw [indexed.property,b.coordinate_sum (fun c => (c.ideal xs-c.ideal ys)^2)]
      exact b.replacement_energy_le xs ys hx hy⟩)
    ⟨b.compute.val,fun xs => by
      rw [indexed.property]
      exact b.compute.property xs⟩

@[inline] def makeCertifiedUnitBlocks? {D : Type} [Domain D] (domain : D) (n : Nat)
    (blocks : List (CertifiedUnitBlock domain)) (fixed : Bool := true) :
    Option (Transformation (MomentDatasetDomain D) SymmetricDistance
      FloatArrayDomain (L2Distance Rat)) :=
  (makeCertifiedUnitBlocksWithEval? domain n blocks fixed).map Subtype.val

/-- Lower the existing polynomial geometry and execution certificates to
    the shared unit-block representation. All bounds are public. -/
def CertifiedMomentBlock.lowerWithRun? {d : MomentFieldDomain} (b : CertifiedMomentBlock d)
    (hr : ∀ i : Fin d.fields.size, 0 ≤ (d.fields[i.val]'i.isLt).radius) :
    Option {l : CertifiedUnitBlock d // l.run = b.program.run (momentFieldCoordinate d)} :=
  let mag := momentFieldMagnitude d
  let value (xs : Array FloatArray) := momentFieldCoordinate d xs
  let exactValue (xs : Array FloatArray) (i : MomentFieldIndex d) :=
    (decodeFloat (value xs i)).getD 0
  if hbs : ∀ t ∈ b.terms, (t.bounds? mag).isSome = true then
    let lower (t : {t // t ∈ b.terms}) : CertifiedUnitCoordinate d :=
      let bounds := (t.val.bounds? mag).getD ⟨0,0,0⟩
      have hb : t.val.bounds? mag = some bounds := by
        have h := hbs t.val t.property
        cases ht : t.val.bounds? mag <;> simp_all [bounds]
      ⟨fun xs => t.val.eval (value xs),fun xs => t.val.exact (exactValue xs),bounds,
        fun xs hx => ((t.val.bounds_sound mag (fun i => hr i.1) bounds hb
          (value xs) (exactValue xs) (fun i => (momentRow_decode
            (d.fields[i.1.val]'i.1.isLt) (momentField xs i.1.val) (hx.2 i.1) i.2).1)
          (fun i => (momentRow_decode
            (d.fields[i.1.val]'i.1.isLt) (momentField xs i.1.val) (hx.2 i.1) i.2).2)).2)⟩
    let cs := b.terms.attach.map lower
    have hmap {A : Type} (f : CertifiedUnitCoordinate d → A)
        (g : MomentCoordinate (MomentFieldIndex d) → A)
        (h : ∀ t, f (lower t) = g t.val) : cs.map f = b.terms.map g := by
      apply List.ext_getElem
      · simp [cs]
      · intro i hi hj
        simp [cs,h]
    some ⟨⟨cs,b.sqBound,b.replacementSqBound,
      (fun xs hx => by
        rw [hmap (fun c => (c.ideal xs)^2)
          (fun t => (t.exact (exactValue xs))^2) (fun _ => rfl)]
        exact b.energy_le xs hx),
      (fun xs ys hx hy => by
        rw [hmap (fun c => (c.ideal xs-c.ideal ys)^2)
          (fun t => (t.exact (exactValue xs)-t.exact (exactValue ys))^2) (fun _ => rfl)]
        exact b.replacement_energy_le xs ys hx hy),
      b.program.run value,
      (fun xs => by
        rw [b.program.sound,hmap (fun c => nativeMomentCoordinate c.eval xs)
          (fun t => nativeMomentCoordinate (fun x => t.eval (value x)) xs) (fun _ => rfl)]
        rfl)⟩,rfl⟩
  else none

@[inline] def CertifiedMomentBlock.lower? {d : MomentFieldDomain} (b : CertifiedMomentBlock d)
    (hr : ∀ i : Fin d.fields.size, 0 ≤ (d.fields[i.val]'i.isLt).radius) :
    Option (CertifiedUnitBlock d) :=
  (b.lowerWithRun? hr).map Subtype.val

def lowerFieldBlocks? {d : MomentFieldDomain}
    (hr : ∀ i : Fin d.fields.size, 0 ≤ (d.fields[i.val]'i.isLt).radius)
    (blocks : List (CertifiedMomentBlock d)) :
    Option {ls : List (CertifiedUnitBlock d) // ∀ xs, (ls.flatMap fun l => l.run xs) =
      (blocks.flatMap fun b => b.program.run (momentFieldCoordinate d) xs)} :=
  match blocks with
  | [] => some ⟨[], fun _ => rfl⟩
  | b :: bs => do
    let l ← b.lowerWithRun? hr
    let ls ← lowerFieldBlocks? hr bs
    return ⟨l.val :: ls.val, fun xs => by simp only [List.flatMap_cons,l.property,ls.property]⟩

def makeCertifiedFieldBlocksWithEval? (domain : MomentFieldDomain) (n : Nat)
    (blocks : List (CertifiedMomentBlock domain)) (fixed : Bool := true) :
    Option {t : Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      FloatArrayDomain (L2Distance Rat) // ∀ xs, t.eval xs =
        ⟨(blocks.flatMap fun b => b.program.run (momentFieldCoordinate domain) xs).toArray⟩} := do
  if hr : ∀ i : Fin domain.fields.size, 0 ≤ (domain.fields[i.val]'i.isLt).radius then
    let lowered ← lowerFieldBlocks? hr blocks
    let t ← makeCertifiedUnitBlocksWithEval? domain n lowered.val fixed
    return ⟨t.val, fun xs => by rw [t.property,lowered.property]⟩
  else none

@[inline] def makeCertifiedFieldBlocks? (domain : MomentFieldDomain) (n : Nat)
    (blocks : List (CertifiedMomentBlock domain)) (fixed : Bool := true) :
    Option (Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      FloatArrayDomain (L2Distance Rat)) :=
  (makeCertifiedFieldBlocksWithEval? domain n blocks fixed).map Subtype.val

def makeFieldBlockMoments? (domain : MomentFieldDomain) (n : Nat)
    (blocks : List (MomentProductBlock domain)) (fixed : Bool := true) :
    Option (Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      FloatArrayDomain (L2Distance Rat)) :=
  makeCertifiedFieldBlocks? domain n (blocks.map MomentProductBlock.certify) fixed


/-- Triangle inequality for a sum of aligned rational moment vectors.
    Bounds are on complete vectors, not on individual coordinates. -/
theorem momentSumEnergy_le {A : Type} {k : Nat} (bs : List A)
    (f : A → Fin k → Rat) (r : A → Rat)
    (hr : ∀ b ∈ bs, 0 ≤ r b)
    (hf : ∀ b ∈ bs, (List.ofFn (fun i => (f b i)^2)).sum ≤ (r b)^2) :
    (List.ofFn (fun i : Fin k => ((bs.map (fun b => f b i)).sum)^2)).sum ≤
      ((bs.map r).sum)^2 := by
  let v (ls : List A) : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 (fun i => (((ls.map (fun b => f b i)).sum : Rat) : ℝ))
  let w (b : A) : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 (fun i => (f b i : ℝ))
  have hnorm (ls : List A) (hr' : ∀ b ∈ ls, 0 ≤ r b)
      (hf' : ∀ b ∈ ls, (List.ofFn (fun i => (f b i)^2)).sum ≤ (r b)^2) :
      ‖v ls‖ ≤ (((ls.map r).sum : Rat) : ℝ) := by
    induction ls with
    | nil =>
      have hz : v [] = 0 := by
        ext i
        change ((0 : Rat) : ℝ) = 0
        simp
      simp [hz]
    | cons b ls ih =>
      have hb : ‖w b‖ ≤ (r b : ℝ) := by
        apply (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast hr' b (by simp))).mp
        rw [EuclideanSpace.real_norm_sq_eq]
        have h := hf' b (by simp)
        rw [List.sum_ofFn] at h
        change (∑ i, (f b i : ℝ)^2) ≤ (r b : ℝ)^2
        exact_mod_cast h
      have he : v (b::ls) = w b + v ls := by
        ext i
        change ((f b i + (ls.map (fun a => f a i)).sum : Rat) : ℝ) =
          (f b i : ℝ) + ((ls.map (fun a => f a i)).sum : Rat)
        exact Rat.cast_add _ _
      rw [he]
      simp only [List.map_cons,List.sum_cons,Rat.cast_add]
      exact (norm_add_le _ _).trans (add_le_add hb
        (ih (fun a ha => hr' a (by simp [ha])) (fun a ha => hf' a (by simp [ha]))))
  have hR : 0 ≤ (bs.map r).sum := by
    apply List.sum_nonneg
    intro q hq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    exact hr b hb
  have h := (sq_le_sq₀ (norm_nonneg (v bs)) (by exact_mod_cast hR)).mpr
    (hnorm bs hr hf)
  rw [EuclideanSpace.real_norm_sq_eq] at h
  change (∑ i : Fin k, (((bs.map (fun b => f b i)).sum : Rat) : ℝ)^2) ≤
    (((bs.map r).sum : Rat) : ℝ)^2 at h
  rw [List.sum_ofFn]
  exact_mod_cast h

/-- A sum of equally wide complete product encodings. The certificate
    uses the sum of their vector radii for both addition and replacement.
    No separate private arithmetic or caller-supplied bound is needed. -/
def certifyAlignedProductSum? (d : MomentFieldDomain) (k : Nat)
    (blocks : List (MomentProductBlock d)) : Option (CertifiedMomentBlock d) := do
  let bs ← blocks.mapM fun b =>
    if h : b.terms.length = k then
      some (⟨b,h⟩ : {b : MomentProductBlock d // b.terms.length = k})
    else none
  let term (b : {b : MomentProductBlock d // b.terms.length = k}) (i : Fin k) :=
    b.val.terms[i.val]'(by rw [b.property]; exact i.isLt)
  let C (b : {b : MomentProductBlock d // b.terms.length = k}) :=
    momentSqrtUpper b.val.sqBound
  let D (b : {b : MomentProductBlock d // b.terms.length = k}) :=
    momentSqrtUpper b.val.replacementSqBound
  if h : ∀ b ∈ bs, 0 ≤ C b ∧ b.val.sqBound ≤ (C b)^2 ∧
      0 ≤ D b ∧ b.val.replacementSqBound ≤ (D b)^2 then
    let polys (i : Fin k) := MomentCoordinate.sum (bs.map (fun b => term b i))
    have hterms (b : {b : MomentProductBlock d // b.terms.length = k}) :
        List.ofFn (term b) = b.val.terms := by
      apply List.ext_getElem
      · simp [b.property]
      · intro i hi hj
        simp [term]
    have hmap (b : {b : MomentProductBlock d // b.terms.length = k})
        (g : MomentTerm (MomentFieldIndex d) → Rat) :
        List.ofFn (fun i => g (term b i)) = b.val.terms.map g := by
      simpa only [List.map_ofFn,Function.comp_def] using congrArg (List.map g) (hterms b)
    let value (xs : Array FloatArray) (i : MomentFieldIndex d) :=
      (decodeFloat (momentFieldCoordinate d xs i)).getD 0
    return ⟨List.ofFn polys,((bs.map C).sum)^2,((bs.map D).sum)^2,
      (fun xs hx => by
        have he := momentSumEnergy_le bs (fun b i => (term b i).exact (value xs)) C
          (fun b hb => (h b hb).1) (fun b hb => by
            rw [hmap b (fun t => (t.exact (value xs))^2)]
            exact (b.val.energy_le xs hx).trans (h b hb).2.1)
        rw [List.map_ofFn]
        simpa only [polys,MomentCoordinate.sum_exact,List.map_map,Function.comp_def] using he),
      (fun xs ys hx hy => by
        let x := value xs
        let y := value ys
        have he := momentSumEnergy_le bs (fun b i => (term b i).exact x-(term b i).exact y) D
          (fun b hb => (h b hb).2.2.1) (fun b hb => by
            rw [hmap b (fun t => (t.exact x-t.exact y)^2)]
            exact (b.val.replacement_energy_le xs ys hx hy).trans (h b hb).2.2.2)
        have hs (ls : List {b : MomentProductBlock d // b.terms.length = k}) (i : Fin k) :
            (ls.map (fun b => (term b i).exact x)).sum -
              (ls.map (fun b => (term b i).exact y)).sum =
              (ls.map (fun b => (term b i).exact x-(term b i).exact y)).sum := by
          induction ls with
          | nil => simp
          | cons b ls ih =>
            simp only [List.map_cons,List.sum_cons,← ih]
            ring
        rw [List.map_ofFn]
        simp only [polys,MomentCoordinate.sum_exact,List.map_map,Function.comp_def]
        change (List.ofFn (fun i : Fin k =>
          ((bs.map (fun b => (term b i).exact x)).sum -
            (bs.map (fun b => (term b i).exact y)).sum)^2)).sum ≤ _
        simp only [hs]
        exact he),MomentProgram.scalar _⟩
  else none


/-- Conservative scalar fallback, using the same public ideal coordinate
    bounds as the numerical certificate. It composes with structured blocks
    without an additional transformation or release. -/
def certifyPolynomialCoordinate? (d : MomentFieldDomain)
    (t : MomentCoordinate (MomentFieldIndex d)) : Option (CertifiedMomentBlock d) := do
  match hb : t.bounds? (momentFieldMagnitude d) with
  | none => none
  | some b => do
    if hr : ∀ i : Fin d.fields.size, 0 ≤ (d.fields[i.val]'i.isLt).radius then
      let v (xs : Array FloatArray) (i : MomentFieldIndex d) :=
        (decodeFloat (momentFieldCoordinate d xs i)).getD 0
      have h (xs : Array FloatArray) (hx : Domain.member d xs) :
          |t.exact (v xs)| ≤ b.ideal :=
        (t.bounds_sound (momentFieldMagnitude d) (fun i => hr i.1) b hb
          (momentFieldCoordinate d xs) (v xs)
          (fun i => (momentRow_decode (d.fields[i.1.val]'i.1.isLt)
            (momentField xs i.1.val) (hx.2 i.1) i.2).1)
          (fun i => (momentRow_decode (d.fields[i.1.val]'i.1.isLt)
            (momentField xs i.1.val) (hx.2 i.1) i.2).2)).2.1
      return ⟨[t],b.ideal^2,(2*b.ideal)^2,
        (fun xs hx => by
          have he := pow_le_pow_left₀ (abs_nonneg _) (h xs hx) 2
          rw [sq_abs] at he
          simpa using he),
        (fun xs ys hx hy => by
          have hd : |t.exact (v xs)-t.exact (v ys)| ≤ 2*b.ideal := by
            have ht := abs_sub_le (t.exact (v xs)) 0 (t.exact (v ys))
            simp only [sub_zero,zero_sub,abs_neg] at ht
            linarith only [ht,h xs hx,h ys hy]
          have he := pow_le_pow_left₀ (abs_nonneg _) hd 2
          rw [sq_abs] at he
          simpa using he),MomentProgram.scalar _⟩
    else none

end OpenDP
