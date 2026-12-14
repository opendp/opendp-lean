module

public import OpenDP.Transformations.SelectedMoments
public import Mathlib.Algebra.BigOperators.Ring.List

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

private theorem momentFold_product {I : Type} (xs : List I) (a : Rat) (x : I → Rat) :
    xs.foldl (fun r i => r * x i) a = a * (xs.map x).prod := by
  induction xs generalizing a with
  | nil => simp
  | cons i xs ih =>
    simp only [List.foldl_cons,List.map_cons,List.prod_cons,ih]
    ring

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

def MomentProductBlock.sqBound (b : MomentProductBlock d) : Rat :=
  ((decodeFloat b.scale).getD 0)^2 *
    (b.fields.map (fun i => (d.fields[i.val]'i.isLt).radius^2)).prod

private theorem momentProduct_le {I : Type} (xs : List I) (f g : I → Rat)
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
    refine ⟨?_,hm.2.2.2⟩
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

/-- Exact squared distance of a list of moment coordinates. -/
theorem momentDifferenceEnergy_eq {I : Type} (ts : List (MomentTerm I)) (x y : I → Rat) :
    (ts.map (fun t => (t.exact x-t.exact y)^2)).sum =
      (ts.map (fun t => (t.exact x)^2)).sum +
      (ts.map (fun t => (t.exact y)^2)).sum -
      2*(ts.map (fun t => t.exact x*t.exact y)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

def momentDifferenceEnergy (d : MomentFieldDomain) (xs ys : Array FloatArray)
    (t : MomentTerm (MomentFieldIndex d)) : Rat :=
  (t.exact (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0) -
    t.exact (fun i => (decodeFloat (momentFieldCoordinate d ys i)).getD 0))^2

theorem MomentProductBlock.sqBound_nonneg (b : MomentProductBlock d) : 0 ≤ b.sqBound := by
  unfold MomentProductBlock.sqBound
  apply mul_nonneg (sq_nonneg _)
  apply List.prod_nonneg
  intro q hq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
  exact sq_nonneg _

/-- Squared replacement bounds for ordinary blocks. Constants cancel
    exactly; a Gram has nonnegative inner products; other blocks retain
    the general diameter bound. -/
def MomentProductBlock.replacementSqBound (b : MomentProductBlock d) : Rat :=
  match b.fields with
  | [] => 0
  | [i,j] => if i = j then 2*b.sqBound else 4*b.sqBound
  | _ => 4*b.sqBound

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
  have hgram (i : Fin d.fields.size) (hf : b.fields = [i,i]) :
      (b.terms.map (fun t => (t.exact x-t.exact y)^2)).sum ≤ 2*b.sqBound := by
    have hi := b.inner_eq x y
    rw [hf] at hi
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hi
    have hn : 0 ≤ (b.terms.map (fun t => t.exact x*t.exact y)).sum := by
      rw [hi]
      exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
    rw [momentDifferenceEnergy_eq]
    linarith
  change (b.terms.map (fun t => (t.exact x-t.exact y)^2)).sum ≤ _
  unfold MomentProductBlock.replacementSqBound
  split
  next hf =>
    simp [MomentProductBlock.terms,hf,momentProductIndices,MomentTerm.exact]
  next i j hf =>
    split
    next hij =>
      subst j
      exact hgram i hf
    next _ => exact hgeneral
  next _ => exact hgeneral

private theorem blockSum_le {B T : Type} (bs : List B) (terms : B → List T)
    (energy : T → Rat) (bound : B → Rat)
    (hb : ∀ b, ((terms b).map energy).sum ≤ bound b) :
    ((bs.flatMap terms).map energy).sum ≤ (bs.map bound).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    exact add_le_add (hb b) ih

/-- A public block description with its proved ideal energy and diameter.
    Proof fields are erased. Different encodings share the same numerical
    kernel and the same joint workload constructor. -/
structure CertifiedMomentBlock (d : MomentFieldDomain) where
  terms : List (MomentTerm (MomentFieldIndex d))
  sqBound : Rat
  replacementSqBound : Rat
  energy_le : ∀ xs : Array FloatArray, Domain.member d xs →
    (terms.map (fun t => (t.exact
      (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0))^2)).sum ≤ sqBound
  replacement_energy_le : ∀ xs ys : Array FloatArray,
    Domain.member d xs → Domain.member d ys →
    (terms.map (fun t => (t.exact
      (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0) -
      t.exact (fun i => (decodeFloat (momentFieldCoordinate d ys i)).getD 0))^2)).sum
      ≤ replacementSqBound

def MomentProductBlock.certified (b : MomentProductBlock d) : CertifiedMomentBlock d :=
  ⟨b.terms,b.sqBound,b.replacementSqBound,b.energy_le,b.replacement_energy_le⟩

/-- The complete joint block workload uses one bound and one numerical
    reduction. Its flattened terms are the same kernel used for sparse
    selected-coordinate workloads. -/
def makeCertifiedBlockMoments? (domain : MomentFieldDomain) (n : Nat)
    (blocks : List (CertifiedMomentBlock domain)) (fixed : Bool := true)
    (jointDiameter : Option {Q : Rat // ∀ xs ys : Array FloatArray,
      Domain.member domain xs → Domain.member domain ys →
      ((blocks.flatMap CertifiedMomentBlock.terms).map
        (momentDifferenceEnergy domain xs ys)).sum ≤ Q} := none) :
    Option (VerifiedTransformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      FloatArrayDomain (L2Distance Rat)) :=
  if hr : ∀ i : Fin domain.fields.size, 0 ≤ (domain.fields[i.val]'i.isLt).radius then
    let ts := (blocks.flatMap CertifiedMomentBlock.terms).toArray
    let terms (i : Fin ts.size) := ts[i.val]'i.isLt
    let C2 := (blocks.map CertifiedMomentBlock.sqBound).sum
    let D2 := jointDiameter.map Subtype.val |>.getD
      (blocks.map CertifiedMomentBlock.replacementSqBound).sum
    have hts : List.ofFn (fun i : Fin ts.size => ts[i.val]'i.isLt) = ts.toList := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp
    have termsSum (energy : MomentTerm (MomentFieldIndex domain) → Rat) :
        (List.ofFn (fun i => energy (terms i))).sum =
          ((blocks.flatMap CertifiedMomentBlock.terms).map energy).sum := by
      have hm := congrArg (List.map energy) hts
      rw [List.map_ofFn] at hm
      change List.ofFn (fun i : Fin ts.size => energy (ts[i.val]'i.isLt)) =
        ts.toList.map energy at hm
      change (List.ofFn (fun i => energy (ts[i.val]'i.isLt))).sum = _
      rw [hm]
      rfl
    have blockSum (energy : MomentTerm (MomentFieldIndex domain) → Rat)
        (bound : CertifiedMomentBlock domain → Rat)
        (hb : ∀ b, (b.terms.map energy).sum ≤ bound b) :
        (List.ofFn (fun i => energy (terms i))).sum ≤ (blocks.map bound).sum := by
      rw [termsSum]
      exact blockSum_le blocks CertifiedMomentBlock.terms energy bound hb
    have hbound (xs : Array FloatArray) (hx : Domain.member domain xs) :
        (List.ofFn (fun i => ((terms i).exact
          (fun j => (decodeFloat (momentFieldCoordinate domain xs j)).getD 0))^2)).sum ≤ C2 :=
      blockSum (fun t => (t.exact
        (fun j => (decodeFloat (momentFieldCoordinate domain xs j)).getD 0))^2)
        CertifiedMomentBlock.sqBound (fun b => b.energy_le xs hx)
    have hdiam (xs ys : Array FloatArray) (hx : Domain.member domain xs)
        (hy : Domain.member domain ys) :
        (List.ofFn (fun i => ((terms i).exact
          (fun j => (decodeFloat (momentFieldCoordinate domain xs j)).getD 0) -
          (terms i).exact (fun j => (decodeFloat (momentFieldCoordinate domain ys j)).getD 0))^2)).sum
          ≤ D2 := by
      change (List.ofFn (fun i => momentDifferenceEnergy domain xs ys (terms i))).sum ≤ D2
      cases hd : jointDiameter with
      | none =>
        have h := blockSum (momentDifferenceEnergy domain xs ys)
          CertifiedMomentBlock.replacementSqBound (fun b => b.replacement_energy_le xs ys hx hy)
        simpa [D2,hd] using h
      | some cert =>
        rw [termsSum]
        simpa [D2,hd] using cert.property xs ys hx hy
    makeCoordinateMoments? (D := MomentFieldDomain) (I := MomentFieldIndex domain)
      domain n fixed (momentFieldCoordinate domain)
      (momentFieldMagnitude domain) (fun i => hr i.1)
      (fun xs hx i => momentRow_decode (domain.fields[i.1.val]'i.1.isLt)
        (momentField xs i.1.val) (hx.2 i.1) i.2) terms (some ⟨C2,hbound⟩) (some ⟨D2,hdiam⟩)
  else none

/-- The ordinary product constructor is the same certified block kernel. -/
def makeFieldBlockMoments? (domain : MomentFieldDomain) (n : Nat)
    (blocks : List (MomentProductBlock domain)) (fixed : Bool := true) :
    Option (VerifiedTransformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      FloatArrayDomain (L2Distance Rat)) :=
  makeCertifiedBlockMoments? domain n (blocks.map MomentProductBlock.certified) fixed

end OpenDP
