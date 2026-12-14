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

end OpenDP
