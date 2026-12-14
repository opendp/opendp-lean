module

public import OpenDP.Transformations.MomentBlocks

@[expose] public section

namespace OpenDP

set_option warningAsError true

private theorem momentDot_abs_le {I : Type} (is : List I) (x y : I → Rat) :
    2*|(is.map (fun i => x i*y i)).sum| ≤
      (is.map (fun i => (x i)^2)).sum + (is.map (fun i => (y i)^2)).sum := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have hp : 2*|x i*y i| ≤ (x i)^2+(y i)^2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|x i|-|y i|),sq_abs (x i),sq_abs (y i)]
    simp only [List.map_cons,List.sum_cons]
    have h := mul_le_mul_of_nonneg_left
      (abs_add_le (x i*y i) (is.map (fun j => x j*y j)).sum) (by decide : (0 : Rat) ≤ 2)
    linarith

def momentFieldDot (d : MomentFieldDomain) (xs ys : Array FloatArray)
    (i : Fin d.fields.size) : Rat :=
  ((momentFieldChoices d i).map (fun j =>
    (decodeFloat (momentFieldCoordinate d xs j)).getD 0 *
    (decodeFloat (momentFieldCoordinate d ys j)).getD 0)).sum

theorem momentFieldDot_abs_le (d : MomentFieldDomain) (xs ys : Array FloatArray)
    (hx : Domain.member d xs) (hy : Domain.member d ys) (i : Fin d.fields.size) :
    |momentFieldDot d xs ys i| ≤ (d.fields[i.val]'i.isLt).radius^2 := by
  let x (j : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d xs j)).getD 0
  let y (j : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d ys j)).getD 0
  have h := momentDot_abs_le (momentFieldChoices d i) x y
  have hx' : ((momentFieldChoices d i).map (fun j => (x j)^2)).sum ≤
      (d.fields[i.val]'i.isLt).radius^2 := by
    rw [momentFieldChoices,List.map_ofFn]
    exact (hx.2 i).2.2.2
  have hy' : ((momentFieldChoices d i).map (fun j => (y j)^2)).sum ≤
      (d.fields[i.val]'i.isLt).radius^2 := by
    rw [momentFieldChoices,List.map_ofFn]
    exact (hy.2 i).2.2.2
  change |((momentFieldChoices d i).map (fun j => x j*y j)).sum| ≤ _
  linarith

def momentNormalizedDot (d : MomentFieldDomain) (xs ys : Array FloatArray)
    (i : Fin d.fields.size) : Rat :=
  momentFieldDot d xs ys i / (d.fields[i.val]'i.isLt).radius^2

/-- The angular relaxation includes zero-radius fields without division
    by zero in any proof obligation. Their dot products vanish. -/
theorem momentNormalizedDot_spec (d : MomentFieldDomain) (xs ys : Array FloatArray)
    (hx : Domain.member d xs) (hy : Domain.member d ys) (i : Fin d.fields.size) :
    |momentNormalizedDot d xs ys i| ≤ 1 ∧
      momentFieldDot d xs ys i =
        (d.fields[i.val]'i.isLt).radius^2 * momentNormalizedDot d xs ys i := by
  let B := (d.fields[i.val]'i.isLt).radius^2
  have hB : 0 ≤ B := sq_nonneg _
  have hd : |momentFieldDot d xs ys i| ≤ B := momentFieldDot_abs_le d xs ys hx hy i
  change |momentFieldDot d xs ys i / B| ≤ 1 ∧
    momentFieldDot d xs ys i = B * (momentFieldDot d xs ys i / B)
  by_cases hz : B = 0
  · have hz' : momentFieldDot d xs ys i = 0 :=
      abs_eq_zero.mp (le_antisymm (hd.trans_eq hz) (abs_nonneg _))
    simp [hz,hz']
  · have hp : 0 < B := lt_of_le_of_ne hB (Ne.symm hz)
    constructor
    · rw [abs_div,abs_of_nonneg hB]
      exact (div_le_one hp).mpr hd
    · field_simp

/-- Normalized field inner products factor the inner product of any
    complete product block. All arithmetic here is exact and proof-only. -/
theorem MomentProductBlock.inner_normalized (b : MomentProductBlock d)
    (xs ys : Array FloatArray) (hx : Domain.member d xs) (hy : Domain.member d ys) :
    (b.terms.map (fun t =>
      t.exact (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0) *
      t.exact (fun i => (decodeFloat (momentFieldCoordinate d ys i)).getD 0))).sum =
      b.sqBound * (b.fields.map (momentNormalizedDot d xs ys)).prod := by
  rw [MomentProductBlock.inner_eq]
  change ((decodeFloat b.scale).getD 0)^2 *
    (b.fields.map (momentFieldDot d xs ys)).prod = _
  have hprod (is : List (Fin d.fields.size)) :
      (is.map (momentFieldDot d xs ys)).prod =
        (is.map (fun i => (d.fields[i.val]'i.isLt).radius^2)).prod *
        (is.map (momentNormalizedDot d xs ys)).prod := by
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons,List.prod_cons,ih]
      rw [(momentNormalizedDot_spec d xs ys hx hy i).2]
      ring
  rw [hprod,MomentProductBlock.sqBound]
  ring

/-- Exact maximum of the scalar angular relaxation on [0,1].
    The case split avoids division when Gram precision is zero. -/
def momentStarDiameterSq (g b : Rat) : Rat :=
  if 2*g ≤ b then 4*b else 2*(g+b)+b^2/(2*g)

theorem momentStarDiameterSq_le (g b t : Rat) (hg : 0 ≤ g) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    2*(g+b)+2*b*t-2*g*t^2 ≤ momentStarDiameterSq g b := by
  unfold momentStarDiameterSq
  split
  next h =>
    have hm : g*(1+t) ≤ 2*g := by
      nlinarith [mul_nonneg hg (sub_nonneg.mpr ht')]
    have hh := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr (hm.trans h))
    nlinarith
  next h =>
    have hp : 0 < 2*g := by linarith
    apply (mul_le_mul_left₀ hp).mp
    have he : (2*g)*(b^2/(2*g)) = b^2 := by field_simp
    rw [mul_add,he]
    nlinarith [sq_nonneg (2*g*t-b)]

/-- The angular objective upper-bounds a replacement once all row norms
    are relaxed to their public maximum values. -/
theorem MomentProductBlock.angularDifference_le (b : MomentProductBlock d)
    (xs ys : Array FloatArray) (hx : Domain.member d xs) (hy : Domain.member d ys) :
    (b.terms.map (momentDifferenceEnergy d xs ys)).sum ≤
      2*b.sqBound - 2*b.sqBound*(b.fields.map (momentNormalizedDot d xs ys)).prod := by
  let x (i : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d xs i)).getD 0
  let y (i : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d ys i)).getD 0
  change (b.terms.map (fun t => (t.exact x-t.exact y)^2)).sum ≤ _
  have hx' : (b.terms.map (fun t => (t.exact x)^2)).sum ≤ b.sqBound := b.energy_le xs hx
  have hy' : (b.terms.map (fun t => (t.exact y)^2)).sum ≤ b.sqBound := b.energy_le ys hy
  have hi : (b.terms.map (fun t => t.exact x*t.exact y)).sum =
      b.sqBound*(b.fields.map (momentNormalizedDot d xs ys)).prod :=
    b.inner_normalized xs ys hx hy
  rw [momentDifferenceEnergy_eq,hi]
  linarith

def momentStarObjective (g b t : Rat) : Rat :=
  2*(g+b)+2*b*|t|-2*g*t^2

/-- A star certificate records just the two public coefficients of the
    shared angular objective. The proof composes over a concatenation
    of blocks, without treating their replacement directions independently. -/
structure MomentStarCertificate (d : MomentFieldDomain) (center : Fin d.fields.size)
    (terms : List (MomentTerm (MomentFieldIndex d))) where
  gram : Rat
  linear : Rat
  gram_nonneg : 0 ≤ gram
  linear_nonneg : 0 ≤ linear
  bound : ∀ xs ys : Array FloatArray, Domain.member d xs → Domain.member d ys →
    (terms.map (momentDifferenceEnergy d xs ys)).sum ≤
      momentStarObjective gram linear (momentNormalizedDot d xs ys center)

def MomentProductBlock.starCertificate? (b : MomentProductBlock d) (center : Fin d.fields.size) :
    Option (MomentStarCertificate d center b.terms) :=
  match hf : b.fields with
  | [] => some ⟨0,0,le_rfl,le_rfl,fun xs ys hx hy => by
      have h := b.angularDifference_le xs ys hx hy
      rw [hf] at h
      simpa [momentStarObjective] using h⟩
  | [i] =>
    if hi : i = center then
      some ⟨0,b.sqBound,le_rfl,b.sqBound_nonneg,fun xs ys hx hy => by
        let t := momentNormalizedDot d xs ys center
        have h := b.angularDifference_le xs ys hx hy
        rw [hf,hi] at h
        simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h
        have ht := mul_le_mul_of_nonneg_left (neg_abs_le t) b.sqBound_nonneg
        change _ ≤ momentStarObjective 0 b.sqBound t
        unfold momentStarObjective
        change _ ≤ 2*b.sqBound - 2*b.sqBound*t at h
        linarith⟩
    else none
  | [i,j] =>
    if hg : i = center ∧ j = center then
      some ⟨b.sqBound,0,b.sqBound_nonneg,le_rfl,fun xs ys hx hy => by
        let t := momentNormalizedDot d xs ys center
        have h := b.angularDifference_le xs ys hx hy
        rw [hf,hg.1,hg.2] at h
        simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h
        change _ ≤ 2*b.sqBound - 2*b.sqBound*(t*t) at h
        change _ ≤ momentStarObjective b.sqBound 0 t
        unfold momentStarObjective
        nlinarith⟩
    else if hc : i = center ∨ j = center then
      some ⟨0,b.sqBound,le_rfl,b.sqBound_nonneg,fun xs ys hx hy => by
        let t := momentNormalizedDot d xs ys center
        let u := momentNormalizedDot d xs ys i
        let v := momentNormalizedDot d xs ys j
        have h := b.angularDifference_le xs ys hx hy
        rw [hf] at h
        simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h
        change _ ≤ 2*b.sqBound - 2*b.sqBound*(u*v) at h
        have hp : |u*v| ≤ |t| := by
          change |momentNormalizedDot d xs ys i * momentNormalizedDot d xs ys j| ≤
            |momentNormalizedDot d xs ys center|
          rw [abs_mul]
          rcases hc with hi | hj
          · rw [hi]
            exact mul_le_of_le_one_right (abs_nonneg _)
              (momentNormalizedDot_spec d xs ys hx hy j).1
          · rw [hj,mul_comm]
            exact mul_le_of_le_one_right (abs_nonneg _)
              (momentNormalizedDot_spec d xs ys hx hy i).1
        have hp' := mul_le_mul_of_nonneg_left
          ((neg_le_neg hp).trans (neg_abs_le (u*v))) b.sqBound_nonneg
        change _ ≤ momentStarObjective 0 b.sqBound t
        unfold momentStarObjective
        linarith⟩
    else none
  | _ => none

def momentStarCertificate? (d : MomentFieldDomain) (center : Fin d.fields.size) :
    (blocks : List (MomentProductBlock d)) →
      Option (MomentStarCertificate d center (blocks.flatMap MomentProductBlock.terms))
  | [] => some ⟨0,0,le_rfl,le_rfl,fun _ _ _ _ => by simp [momentStarObjective]⟩
  | b::bs => do
    let a ← b.starCertificate? center
    let c ← momentStarCertificate? d center bs
    return {
      gram := a.gram+c.gram
      linear := a.linear+c.linear
      gram_nonneg := add_nonneg a.gram_nonneg c.gram_nonneg
      linear_nonneg := add_nonneg a.linear_nonneg c.linear_nonneg
      bound := fun xs ys hx hy => by
        let t := momentNormalizedDot d xs ys center
        simp only [List.flatMap_cons,List.map_append,List.sum_append]
        calc
          _ ≤ momentStarObjective a.gram a.linear t +
              momentStarObjective c.gram c.linear t :=
            add_le_add (a.bound xs ys hx hy) (c.bound xs ys hx hy)
          _ = _ := by unfold momentStarObjective; ring }

def MomentStarCertificate.diameter (c : MomentStarCertificate d center terms) :
    {Q : Rat // ∀ xs ys : Array FloatArray, Domain.member d xs → Domain.member d ys →
      (terms.map (momentDifferenceEnergy d xs ys)).sum ≤ Q} :=
  ⟨momentStarDiameterSq c.gram c.linear,fun xs ys hx hy => by
    let t := momentNormalizedDot d xs ys center
    have h := momentStarDiameterSq_le c.gram c.linear |t| c.gram_nonneg c.linear_nonneg
      (abs_nonneg _) (momentNormalizedDot_spec d xs ys hx hy center).1
    rw [sq_abs] at h
    exact (c.bound xs ys hx hy).trans h⟩

/-- Try the public star geometry before falling back to the additive
    block diameter. The proof is supplied to the common constructor. -/
def makeAngularFieldMoments? (domain : MomentFieldDomain) (n : Nat)
    (blocks : List (MomentProductBlock domain)) (fixed : Bool := true) :
    Option (VerifiedTransformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      FloatArrayDomain (L2Distance Rat)) :=
  let bs := blocks.map MomentProductBlock.certified
  let joint := (List.finRange domain.fields.size).findSome? (fun center =>
    (momentStarCertificate? domain center blocks).map (·.diameter))
  have hterms : bs.flatMap CertifiedMomentBlock.terms = blocks.flatMap MomentProductBlock.terms := by
    simp [bs,List.flatMap_map,Function.comp_def,MomentProductBlock.certified]
  let cert := joint.map (fun c => ⟨c.val,fun xs ys hx hy => by
    rw [hterms]
    exact c.property xs ys hx hy⟩ :
    {Q : Rat // ∀ xs ys : Array FloatArray, Domain.member domain xs → Domain.member domain ys →
      ((bs.flatMap CertifiedMomentBlock.terms).map (momentDifferenceEnergy domain xs ys)).sum ≤ Q})
  makeCertifiedBlockMoments? domain n bs fixed (if fixed then cert else none)

end OpenDP
