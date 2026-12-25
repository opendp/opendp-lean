module

public import OpenDP.Transformations.MomentBlocks
public import OpenDP.Transformations.MomentFloat
public import OpenDP.Transformations.MomentTermStability
import Mathlib.Data.List.SplitBy
import Mathlib.Data.List.Perm.Subperm
public import OpenDP.Transformations.MomentWindowSample

@[expose] public section

/-!
# Row bounds

Bounds on the change of row moments from field radii: normalized dot products of product
blocks, quadratic minima on a box, joint pair sums and feature lifts, then the row bound.
-/

/-! ## Normalized dot products -/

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
    exact (hx.2 i).2.2.2.1
  have hy' : ((momentFieldChoices d i).map (fun j => (y j)^2)).sum ≤
      (d.fields[i.val]'i.isLt).radius^2 := by
    rw [momentFieldChoices,List.map_ofFn]
    exact (hy.2 i).2.2.2.1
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
    (_ht : 0 ≤ t) (ht' : t ≤ 1) :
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
    have he : (2*g)*(b^2/(2*g)) = b^2 := by
      have hn : g ≠ 0 := by linarith
      field_simp [hn]
    by_contra hbad
    have hd := mul_pos hp (sub_pos.mpr (lt_of_not_ge hbad))
    nlinarith only [hd,he,sq_nonneg (2*g*t-b)]

/-- Expand replacement energy once, retaining the common field angles. -/
theorem MomentProductBlock.replacement_normalized_le (b : MomentProductBlock d)
    (xs ys : Array FloatArray) (hx : Domain.member d xs) (hy : Domain.member d ys) :
    (b.terms.map (fun t => (t.exact
      (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0) -
      t.exact (fun i => (decodeFloat (momentFieldCoordinate d ys i)).getD 0))^2)).sum ≤
      2*b.sqBound - 2*b.sqBound*(b.fields.map (momentNormalizedDot d xs ys)).prod := by
  let x (i : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d xs i)).getD 0
  let y (i : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d ys i)).getD 0
  have h (ts : List (MomentMonomial (MomentFieldIndex d))) :
      (ts.map (fun t => (t.exact x-t.exact y)^2)).sum =
        (ts.map (fun t => (t.exact x)^2)).sum +
        (ts.map (fun t => (t.exact y)^2)).sum -
        2*(ts.map (fun t => t.exact x*t.exact y)).sum := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      ring
  change (b.terms.map (fun t => (t.exact x-t.exact y)^2)).sum ≤ _
  rw [h]
  have hi := b.inner_normalized xs ys hx hy
  change (b.terms.map (fun t => t.exact x*t.exact y)).sum = _ at hi
  rw [hi]
  have hx' : (b.terms.map (fun t => (t.exact x)^2)).sum ≤ b.sqBound := b.energy_le xs hx
  have hy' : (b.terms.map (fun t => (t.exact y)^2)).sum ≤ b.sqBound := b.energy_le ys hy
  linarith

theorem momentBlockSq_nonneg (p : MomentProductBlock d) : 0 ≤ p.sqBound := by
  unfold MomentProductBlock.sqBound
  apply mul_nonneg (sq_nonneg _)
  apply List.prod_nonneg
  intro q hq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
  exact sq_nonneg _

private theorem starCross_lower (t u : Rat) (hu : |u| ≤ 1) : -|t| ≤ t*u := by
  have h : |t*u| ≤ |t| := by
    rw [abs_mul]
    calc
      |t| * |u| ≤ |t| * 1 := mul_le_mul_of_nonneg_left hu (abs_nonneg _)
      _ = |t| := mul_one _
  exact (neg_le_neg h).trans (neg_abs_le _)

end OpenDP

/-! ## Quadratic minima on a box -/

namespace OpenDP

set_option warningAsError true

def momentQuadraticValue (a b c x : Rat) : Rat := a*x^2+b*x+c

def quadraticIntervalMin (a b c l r : Rat) : Rat :=
  if 0 < a then momentQuadraticValue a b c (max l (min r (-b/(2*a))))
  else min (momentQuadraticValue a b c l) (momentQuadraticValue a b c r)

private theorem quadratic_at_left_le (a b c l x : Rat)
    (ha : 0 ≤ a) (hd : 0 ≤ 2*a*l+b) (hx : l ≤ x) :
    momentQuadraticValue a b c l ≤ momentQuadraticValue a b c x := by
  unfold momentQuadraticValue
  nlinarith only [mul_nonneg ha (sq_nonneg (x-l)),
    mul_nonneg hd (sub_nonneg.mpr hx)]

private theorem quadratic_at_right_le (a b c r x : Rat)
    (ha : 0 ≤ a) (hd : 2*a*r+b ≤ 0) (hx : x ≤ r) :
    momentQuadraticValue a b c r ≤ momentQuadraticValue a b c x := by
  unfold momentQuadraticValue
  nlinarith only [mul_nonneg ha (sq_nonneg (x-r)),
    mul_nonneg (neg_nonneg.mpr hd) (sub_nonneg.mpr hx)]

private theorem quadraticIntervalMin_le (a b c l r x : Rat)
    (hl : l ≤ x) (hr : x ≤ r) :
    quadraticIntervalMin a b c l r ≤ momentQuadraticValue a b c x := by
  unfold quadraticIntervalMin
  split
  next ha =>
    let t := -b/(2*a)
    have hd : 2*a*t+b = 0 := by
      dsimp [t]
      have hn : a ≠ 0 := ne_of_gt ha
      field_simp [hn]
      ring
    change momentQuadraticValue a b c (max l (min r t)) ≤ _
    by_cases hleft : t ≤ l
    · rw [min_eq_right (hleft.trans (hl.trans hr)),max_eq_left hleft]
      apply quadratic_at_left_le a b c l x ha.le _ hl
      nlinarith only [hd,mul_nonneg (show 0 ≤ 2*a by positivity) (sub_nonneg.mpr hleft)]
    · by_cases hright : r ≤ t
      · rw [min_eq_left hright,max_eq_right (hl.trans hr)]
        apply quadratic_at_right_le a b c r x ha.le _ hr
        nlinarith only [hd,mul_nonneg (show 0 ≤ 2*a by positivity) (sub_nonneg.mpr hright)]
      · rw [min_eq_right (le_of_not_ge hright),max_eq_right (le_of_not_ge hleft)]
        unfold momentQuadraticValue
        nlinarith only [mul_nonneg ha.le (sq_nonneg (x-t)),
          show (2*a*t+b)*(x-t) = 0 by rw [hd,zero_mul]]
  next ha =>
    by_cases h : l = r
    · have hx : x = l := le_antisymm (hr.trans_eq h.symm) hl
      subst x
      exact min_le_left _ _
    · have hlr : 0 < r-l := sub_pos.mpr (lt_of_le_of_ne (hl.trans hr) h)
      let m := min (momentQuadraticValue a b c l) (momentQuadraticValue a b c r)
      have h1 := mul_nonneg (sub_nonneg.mpr hr)
        (sub_nonneg.mpr (min_le_left (momentQuadraticValue a b c l) (momentQuadraticValue a b c r)))
      have h2 := mul_nonneg (sub_nonneg.mpr hl)
        (sub_nonneg.mpr (min_le_right (momentQuadraticValue a b c l) (momentQuadraticValue a b c r)))
      have h3 := mul_nonneg (sub_nonneg.mpr (hl.trans hr))
        (mul_nonneg (neg_nonneg.mpr (le_of_not_gt ha))
          (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)))
      change m ≤ momentQuadraticValue a b c x
      by_contra hbad
      have hp := mul_pos hlr (sub_pos.mpr (lt_of_not_ge hbad))
      change 0 ≤ (r-x)*(momentQuadraticValue a b c l-m) at h1
      change 0 ≤ (x-l)*(momentQuadraticValue a b c r-m) at h2
      unfold momentQuadraticValue at h1 h2 hp
      nlinarith only [h1,h2,h3,hp]

/-- A quadratic in two normalized field angles. The two diagonal
    coefficients are nonnegative, but the quadratic need not be convex. -/
def momentBoxQuadratic (a b c s t x y : Rat) : Rat :=
  a*x^2+b*y^2+c*x*y+s*x+t*y

def boxLeft (a b c s t : Rat) : Rat :=
  quadraticIntervalMin b (t-c) (a-s) (-1) 1

def boxRight (a b c s t : Rat) : Rat :=
  quadraticIntervalMin b (t+c) (a+s) (-1) 1

/-- Exact minimum over the box for nonnegative a,b,c. For positive
    a and c, eliminate x using its clipped conditional minimizer.
    The reduced function is quadratic on at most three intervals.
    Empty intervals contribute only an already feasible boundary value. -/
def momentBoxMinimum (a b c s t : Rat) : Rat :=
  if a = 0 then min (boxLeft a b c s t) (boxRight a b c s t)
  else if c = 0 then
    quadraticIntervalMin a s 0 (-1) 1 + quadraticIntervalMin b t 0 (-1) 1
  else
    let lo := (-2*a-s)/c
    let hi := (2*a-s)/c
    let l := max (-1) lo
    let r := min 1 hi
    let left := quadraticIntervalMin b (t+c) (a+s) (-1) (max (-1) (min 1 lo))
    let right := quadraticIntervalMin b (t-c) (a-s) (max (-1) (min 1 hi)) 1
    let edges := min left right
    if l ≤ r then
      min edges (quadraticIntervalMin (b-c^2/(4*a)) (t-s*c/(2*a))
        (-s^2/(4*a)) l r)
    else edges

theorem momentBoxMinimum_le (a b c s t x y : Rat)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    momentBoxMinimum a b c s t ≤ momentBoxQuadratic a b c s t x y := by
  obtain ⟨hxl,hxr⟩ := abs_le.mp hx
  obtain ⟨hyl,hyr⟩ := abs_le.mp hy
  unfold momentBoxMinimum
  split
  next hz =>
    have h1 := quadraticIntervalMin_le b (t-c) (a-s) (-1) 1 y hyl hyr
    have h2 := quadraticIntervalMin_le b (t+c) (a+s) (-1) 1 y hyl hyr
    by_cases hsign : 0 ≤ c*y+s
    · apply (min_le_left _ _).trans
      unfold boxLeft
      apply h1.trans
      unfold momentQuadraticValue momentBoxQuadratic
      nlinarith only [hz,mul_nonneg hsign (sub_nonneg.mpr hxl)]
    · apply (min_le_right _ _).trans
      unfold boxRight
      apply h2.trans
      unfold momentQuadraticValue momentBoxQuadratic
      nlinarith only [hz,mul_nonneg (neg_nonneg.mpr (le_of_not_ge hsign)) (sub_nonneg.mpr hxr)]
  next hza =>
    split
    next hzc =>
      have h1 := quadraticIntervalMin_le a s 0 (-1) 1 x hxl hxr
      have h2 := quadraticIntervalMin_le b t 0 (-1) 1 y hyl hyr
      unfold momentQuadraticValue at h1 h2
      unfold momentBoxQuadratic
      rw [hzc]
      linarith only [h1,h2]
    next hzc =>
      have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hza)
      have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hzc)
      let lo := (-2*a-s)/c
      let hi := (2*a-s)/c
      let l := max (-1) lo
      let r := min 1 hi
      let left := quadraticIntervalMin b (t+c) (a+s) (-1) (max (-1) (min 1 lo))
      let right := quadraticIntervalMin b (t-c) (a-s) (max (-1) (min 1 hi)) 1
      let edges := min left right
      let middle := quadraticIntervalMin (b-c^2/(4*a)) (t-s*c/(2*a)) (-s^2/(4*a)) l r
      change (if l ≤ r then min edges middle else edges) ≤ _
      have hedges : (if l ≤ r then min edges middle else edges) ≤ edges := by
        split
        · exact min_le_left _ _
        · exact le_rfl
      by_cases hlo : y ≤ lo
      · have hderiv : 2*a+(c*y+s) ≤ 0 := by
          have h := (le_div_iff₀ hcp).mp hlo
          nlinarith only [h]
        have hmin := quadraticIntervalMin_le b (t+c) (a+s) (-1) (max (-1) (min 1 lo)) y
          hyl ((le_min hyr hlo).trans (le_max_right _ _))
        have hquad := quadratic_at_right_le a (c*y+s) (b*y^2+t*y) 1 x ha
          (by linarith only [hderiv]) hxr
        apply hedges.trans ((min_le_left left right).trans _)
        apply hmin.trans
        unfold momentQuadraticValue at hquad ⊢
        unfold momentBoxQuadratic
        linarith only [hquad]
      · by_cases hhi : hi ≤ y
        · have hderiv : 0 ≤ -2*a+(c*y+s) := by
            have h := (div_le_iff₀ hcp).mp hhi
            nlinarith only [h]
          have hmin := quadraticIntervalMin_le b (t-c) (a-s) (max (-1) (min 1 hi)) 1 y
            (max_le hyl ((min_le_right _ _).trans hhi)) hyr
          have hquad := quadratic_at_left_le a (c*y+s) (b*y^2+t*y) (-1) x ha
            (by linarith only [hderiv]) hxl
          apply hedges.trans ((min_le_right left right).trans _)
          apply hmin.trans
          unfold momentQuadraticValue at hquad ⊢
          unfold momentBoxQuadratic
          linarith only [hquad]
        · have hl : l ≤ y := max_le hyl (le_of_not_ge hlo)
          have hr : y ≤ r := le_min hyr (le_of_not_ge hhi)
          rw [ite_eq_left (hl.trans hr)]
          apply (min_le_right edges middle).trans
          apply (quadraticIntervalMin_le _ _ _ l r y hl hr).trans
          unfold momentQuadraticValue momentBoxQuadratic
          by_contra hbad
          have hp := mul_pos (show 0 < 4*a by positivity) (sub_pos.mpr (lt_of_not_ge hbad))
          have he : 4*a*((b-c^2/(4*a))*y^2+(t-s*c/(2*a))*y+ -s^2/(4*a)) =
              4*a*b*y^2+4*a*t*y-(c*y+s)^2 := by
            have hn : a ≠ 0 := ne_of_gt hap
            field_simp [hn]
            ring
          nlinarith only [hp,he,sq_nonneg (2*a*x+c*y+s)]

end OpenDP

/-! ## Joint pair sums -/

namespace OpenDP

set_option warningAsError true

def jointPairs : List I → List (I × I)
  | [] => []
  | i :: is => is.map (i, ·) ++ jointPairs is

private theorem jointPair_mem (p : I × I) {is : List I} (hp : p ∈ jointPairs is) :
    p.1 ∈ is ∧ p.2 ∈ is := by
  induction is with
  | nil => simp [jointPairs] at hp
  | cons j js ih =>
    simp only [jointPairs,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨k,hk,rfl⟩ | h
    · exact ⟨by simp,by simp [hk]⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,List.mem_cons_of_mem _ (ih h).2⟩

private theorem jointPairs_some (is : List I) :
    jointPairs (is.map some) = (jointPairs is).map (fun p => (some p.1,some p.2)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,jointPairs,List.map_append,List.map_map,ih,Function.comp_def]

def jointSum (is : List I) (f : I → Rat) : Rat := (is.map f).sum

private theorem jointSum_congr (is : List I) {f g : I → Rat}
    (h : ∀ i ∈ is, f i = g i) : jointSum is f = jointSum is g :=
  congrArg List.sum (List.map_congr_left h)

private theorem jointSum_le (is : List I) {f g : I → Rat}
    (h : ∀ i ∈ is, f i ≤ g i) : jointSum is f ≤ jointSum is g :=
  List.sum_le_sum h

private theorem jointSum_const (is : List I) (c : Rat) :
    jointSum is (fun _ => c) = (is.length : Rat) * c := by
  simp [jointSum,List.sum_replicate,nsmul_eq_mul]

private theorem jointSum_add (is : List I) (f g : I → Rat) :
    jointSum is (fun i => f i + g i) = jointSum is f + jointSum is g := by
  simp [jointSum,List.sum_map_add]

private theorem jointSum_sub (is : List I) (f g : I → Rat) :
    jointSum is (fun i => f i - g i) = jointSum is f - jointSum is g := by
  induction is with
  | nil => simp [jointSum]
  | cons i is ih =>
    simp only [jointSum,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem jointSum_mul (is : List I) (c : Rat) (f : I → Rat) :
    jointSum is (fun i => c * f i) = c * jointSum is f := by
  induction is with
  | nil => simp [jointSum]
  | cons i is ih =>
    simp only [jointSum,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem jointSum_abs (is : List I) (f : I → Rat) :
    |jointSum is f| ≤ jointSum is (fun i => |f i|) := by
  induction is with
  | nil => simp [jointSum]
  | cons i is ih =>
    change |f i + jointSum is f| ≤ |f i| + jointSum is (fun i => |f i|)
    calc
      _ ≤ |f i| + |jointSum is f| := abs_add_le _ _
      _ ≤ _ := add_le_add (le_refl _) ih

private theorem jointPairs_inner (is : List I) (f : I → Rat) :
    2 * jointSum (jointPairs is) (fun (i,j) => f i * f j) =
      jointSum is f ^ 2 - jointSum is (fun i => f i ^ 2) := by
  induction is with
  | nil => simp [jointPairs,jointSum]
  | cons i is ih =>
    have hc : jointSum (jointPairs (i :: is)) (fun (i,j) => f i * f j) =
        f i * jointSum is f + jointSum (jointPairs is) (fun (i,j) => f i * f j) := by
      simpa [jointPairs,jointSum,Function.comp_def] using jointSum_mul is (f i) f
    rw [hc]
    simp only [jointSum,List.map_cons,List.sum_cons] at ih ⊢
    linear_combination ih

private theorem jointPairs_difference (is : List I) (x y : I → Rat) :
    2 * jointSum (jointPairs is) (fun (i,j) => (x i * x j - y i * y j)^2) =
      jointSum is (fun i => x i ^ 2)^2 + jointSum is (fun i => y i ^ 2)^2 -
      2 * jointSum is (fun i => x i * y i)^2 -
      jointSum is (fun i => (x i ^ 2 - y i ^ 2)^2) := by
  have hp := jointSum_congr (jointPairs is) (f := fun (i,j) => (x i*x j-y i*y j)^2)
    (g := fun (i,j) => x i^2*x j^2 + y i^2*y j^2 - 2*(x i*y i*(x j*y j))) (by
      rintro ⟨i,j⟩ _
      ring)
  have hd := jointSum_congr is (f := fun i => (x i^2-y i^2)^2)
    (g := fun i => (x i^2)^2 + (y i^2)^2 - 2*(x i*y i)^2) (by intros; ring)
  simp only [jointSum_sub,jointSum_add,jointSum_mul] at hp hd
  rw [hp,hd]
  linarith only [jointPairs_inner is (fun i => x i^2),jointPairs_inner is (fun i => y i^2),
    jointPairs_inner is (fun i => x i*y i)]

private theorem jointDeficit_bounds {x : Rat} (hx : |x| ≤ 1) :
    0 ≤ 1-x^2 ∧ 1-x^2 ≤ 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  constructor
  · nlinarith only [mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 1+x by linarith)]
  · linarith only [sq_nonneg x]

private theorem jointDeficit_diff {a b : Rat}
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : (a-b)^2 ≤ a+b := by
  nlinarith only [mul_nonneg ha.1 (sub_nonneg.mpr ha.2),mul_nonneg hb.1 (sub_nonneg.mpr hb.2),
    mul_nonneg ha.1 hb.1]

private theorem jointSigns (is : List I) (f : I → Rat) :
    ∃ z : Int, jointSum is (fun i => if 0 ≤ f i then 1 else -1) =
      2 * (z : Rat) - (is.length : Rat) := by
  induction is with
  | nil => exact ⟨0,by simp [jointSum]⟩
  | cons i is ih =>
    obtain ⟨z,hz⟩ := ih
    simp only [jointSum,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at hz ⊢
    split
    · refine ⟨z+1,?_⟩
      push_cast
      linarith
    · exact ⟨z,by linarith⟩

private theorem jointSign_gap (is : List I) (x y : I → Rat)
    (he : is.length % 2 = 0)
    (hx : ∀ i ∈ is, |x i| ≤ 1) (hy : ∀ i ∈ is, |y i| ≤ 1) :
    1 - jointSum is (fun i => (1-x i^2) + (1-y i^2)) ≤
      |1 + jointSum is (fun i => x i*y i)| := by
  let f (i : I) := x i*y i
  let s (i : I) : Rat := if 0 ≤ f i then 1 else -1
  obtain ⟨z,hz⟩ := jointSigns is f
  have hs : 1 ≤ |1 + jointSum is s| := by
    change _ ≤ |1 + jointSum is (fun i => if 0 ≤ f i then 1 else -1)|
    rw [hz]
    obtain ⟨n,hn⟩ : ∃ n, is.length = 2*n := ⟨is.length/2,by omega⟩
    rw [hn]
    push_cast
    rcases le_or_gt z (n : Int) with h | h
    · rcases eq_or_lt_of_le h with h | h
      · simp [h]
      · have h' : (z : Rat) + 1 ≤ n := by exact_mod_cast (show z+1 ≤ (n : Int) by omega)
        exact le_abs.mpr (Or.inr (by linarith))
    · have h' : (n : Rat) ≤ z := by exact_mod_cast h.le
      exact le_abs.mpr (Or.inl (by linarith))
  have herr : |jointSum is s - jointSum is f| ≤
      jointSum is (fun i => (1-x i^2) + (1-y i^2)) := by
    rw [← jointSum_sub]
    apply (jointSum_abs is _).trans
    apply jointSum_le
    intro i hi
    have x1 := hx i hi
    have y1 := hy i hi
    have hf : |f i| ≤ 1 := by
      rw [show f i = x i*y i by rfl,abs_mul]
      exact (mul_le_mul_of_nonneg_right x1 (abs_nonneg _)).trans (by simpa using y1)
    have heq : |s i-f i| = 1-|f i| := by
      unfold s
      split
      next h =>
        rw [abs_of_nonneg h, abs_of_nonneg]
        exact sub_nonneg.mpr (le_of_abs_le hf)
      next h =>
        rw [abs_of_neg (lt_of_not_ge h),abs_of_nonpos]
        · ring
        · have hh := neg_le_of_abs_le hf
          linarith
    rw [heq,show f i = x i*y i by rfl,abs_mul]
    have bx : (x i)^2 ≤ |x i| := by
      rw [← sq_abs]
      nlinarith only [mul_nonneg (abs_nonneg (x i)) (sub_nonneg.mpr x1)]
    have by' : (y i)^2 ≤ |y i| := by
      rw [← sq_abs]
      nlinarith only [mul_nonneg (abs_nonneg (y i)) (sub_nonneg.mpr y1)]
    nlinarith only [bx,by',mul_nonneg (sub_nonneg.mpr x1) (sub_nonneg.mpr y1)]
  have htri := abs_add_le (1 + jointSum is f) (jointSum is s - jointSum is f)
  rw [show 1 + jointSum is f + (jointSum is s - jointSum is f) = 1 + jointSum is s by ring] at htri
  linarith only [hs,htri,herr]

def jointParity (q : Nat) : Rat := if q % 2 = 0 then 1 else 0

def jointSquareLimit (q : Nat) : Rat := ((q : Rat)+3)/2-jointParity q/q

theorem jointReplacement (is : List I) (x y : I → Rat) (k : Rat)
    (hq : 3 ≤ is.length) (hk : 1 ≤ k) (hlim : k ≤ jointSquareLimit is.length)
    (hx : ∀ i ∈ is, |x i| ≤ 1) (hy : ∀ i ∈ is, |y i| ≤ 1) :
    jointSum (jointPairs (none :: is.map some)) (fun (i,j) =>
      ((i.elim 1 x) * (j.elim 1 x) - (i.elim 1 y) * (j.elim 1 y))^2) +
      k * jointSum is (fun i => (x i^2-y i^2)^2)
      ≤ ((is.length : Rat)+1)^2-jointParity is.length := by
  let q : Rat := is.length
  let H := jointSum is (fun i => 1-x i^2)
  let J := jointSum is (fun i => 1-y i^2)
  let U := H+J
  let t := 1+jointSum is (fun i => x i*y i)
  let d := jointSum is (fun i => (x i^2-y i^2)^2)
  have hq3 : 3 ≤ q := by dsimp [q]; exact_mod_cast hq
  have hH : 0 ≤ H ∧ H ≤ q := by
    constructor
    · rw [← show jointSum is (fun _ => 0) = 0 by simp [jointSum_const]]
      exact jointSum_le is (fun i hi => (jointDeficit_bounds (hx i hi)).1)
    · rw [← show jointSum is (fun _ => 1) = q by simp [jointSum_const,q]]
      exact jointSum_le is (fun i hi => (jointDeficit_bounds (hx i hi)).2)
  have hJ : 0 ≤ J ∧ J ≤ q := by
    constructor
    · rw [← show jointSum is (fun _ => 0) = 0 by simp [jointSum_const]]
      exact jointSum_le is (fun i hi => (jointDeficit_bounds (hy i hi)).1)
    · rw [← show jointSum is (fun _ => 1) = q by simp [jointSum_const,q]]
      exact jointSum_le is (fun i hi => (jointDeficit_bounds (hy i hi)).2)
  have hd : d ≤ U := by
    unfold U H J
    rw [← jointSum_add]
    apply jointSum_le
    intro i hi
    rw [show x i^2-y i^2 = -((1-x i^2)-(1-y i^2)) by ring,neg_sq]
    exact jointDeficit_diff (jointDeficit_bounds (hx i hi)) (jointDeficit_bounds (hy i hi))
  have hpx : jointSum (none :: is.map some) (fun i => (i.elim 1 x)^2) = q+1-H := by
    unfold H
    rw [jointSum_sub,jointSum_const]
    simp [jointSum,Function.comp_def,q]
  have hpy : jointSum (none :: is.map some) (fun i => (i.elim 1 y)^2) = q+1-J := by
    unfold J
    rw [jointSum_sub,jointSum_const]
    simp [jointSum,Function.comp_def,q]
  have he := jointPairs_difference (none :: is.map some) (fun i => i.elim 1 x) (fun i => i.elim 1 y)
  rw [hpx,hpy] at he
  have ht : jointSum (none :: is.map some) (fun i => i.elim 1 x * i.elim 1 y) = t := by
    simp [jointSum,t,Function.comp_def]
  have hd' : jointSum (none :: is.map some) (fun i => ((i.elim 1 x)^2-(i.elim 1 y)^2)^2) = d := by
    simp [jointSum,d,Function.comp_def]
  rw [ht,hd'] at he
  change _ + k*d ≤ (q+1)^2-jointParity is.length
  have hgap : jointParity is.length ≤ t^2 + (q+1)*U - (H^2+J^2)/2 - (k-1/2)*d := by
    have hU : 0 ≤ U := add_nonneg hH.1 hJ.1
    have hcap : H^2+J^2 ≤ U * min q U := by
      have hmH : H ≤ min q U := le_min hH.2 (by dsimp [U]; linarith [hJ.1])
      have hmJ : J ≤ min q U := le_min hJ.2 (by dsimp [U]; linarith [hH.1])
      dsimp [U] at *
      nlinarith only [mul_le_mul_of_nonneg_left hmH hH.1,mul_le_mul_of_nonneg_left hmJ hJ.1]
    have ha := mul_le_mul_of_nonneg_left hd (show 0 ≤ k-1/2 by linarith)
    have hb := mul_le_mul_of_nonneg_left hlim hU
    have hlocal : jointParity is.length ≤
        t^2+U*((q-min q U)/2+jointParity is.length/q) := by
      unfold jointParity
      split
      next heven =>
        have hq4 : 4 ≤ q := by dsimp [q]; exact_mod_cast (show 4 ≤ is.length by omega)
        have hq0 : 0 < q := by linarith
        rcases le_or_gt q U with hu | hu
        · rw [min_eq_left hu,sub_self,zero_div,zero_add]
          have h1 : 1 ≤ U * (1/q) := by
            rw [mul_one_div,le_div_iff₀ hq0,one_mul]
            exact hu
          linarith only [sq_nonneg t,h1]
        · rw [min_eq_right hu.le]
          by_cases hU1 : 1 ≤ U
          · have hqinv : 1/q ≤ 1/2 := by
              rw [div_le_div_iff₀ hq0 (by norm_num : (0:Rat)<2)]
              linarith
            have hprod := mul_nonneg (sub_nonneg.mpr hu.le)
              (show 0 ≤ U/2-1/q by linarith)
            have hid : U*((q-U)/2+1/q)-1 = (q-U)*(U/2-1/q) := by
              field_simp
              ring
            linarith only [hprod,hid,sq_nonneg t]
          · have hs := jointSign_gap is x y heven hx hy
            rw [jointSum_add] at hs
            have hs' : 1-U ≤ |t| := by simpa [U,t,H,J] using hs
            have hsq : (1-U)^2 ≤ t^2 := by
              rw [← sq_abs t]
              exact pow_le_pow_left₀ (by linarith) hs' 2
            have hprod := mul_nonneg hU
              (show 0 ≤ q/2+U/2+1/q-2 by linarith only [hq4,hU,show 0 ≤ 1/q by positivity])
            nlinarith only [hsq,hprod]
      next _ =>
        rw [zero_div,add_zero]
        exact add_nonneg (sq_nonneg _) (mul_nonneg hU (by linarith [min_le_left q U]))
    unfold jointSquareLimit at hb
    change U * k ≤ U * ((q+3)/2-jointParity is.length/q) at hb
    nlinarith only [hlocal,hcap,ha,hb]
  dsimp [U] at hgap
  generalize jointPairs (none :: is.map some) = ps at he ⊢
  generalize jointSum ps (fun (i,j) =>
    ((i.elim 1 x) * (j.elim 1 x) - (i.elim 1 y) * (j.elim 1 y))^2) = P at he ⊢
  have heq : (q+1)^2-(P+k*d) =
      t^2+(q+1)*(H+J)-(H^2+J^2)/2-(k-1/2)*d := by
    linear_combination -he/2
  linarith only [hgap,heq]

private theorem jointSquare_exact (s : Float) (k : Rat) (hs : decodeFloat s = some k)
    (x : I → Rat) (i : I) :
    (⟨s,[i,i]⟩ : MomentMonomial I).exact x = k*x i^2 := by
  simp [MomentMonomial.exact,hs]
  ring

/-- Local slack for a pair of normalized field energies, independently of
    the field widths or the weights of the surrounding workload. -/
theorem momentCrossDeficit (u v : Rat) :
    1-u*v = ((1-u)^2+(1-v)^2+(u-v)^2)/2 + u*(1-u)+v*(1-v) := by
  ring

theorem momentWeightedDeficits (u v a b c : Rat)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a+b)*(1-u)^2 + c*((1-u)^2+(1-v)^2+(u-v)^2)/2 ≤
      a*(1-u)+b*(1-u^2)+c*(1-u*v) := by
  have h₁ : 1-u = (1-u)^2+u*(1-u) := by ring
  have h₂ : 1-u^2 = (1-u)^2+2*u*(1-u) := by ring
  have h := momentCrossDeficit u v
  have un := mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
  have vn := mul_nonneg hv.1 (sub_nonneg.mpr hv.2)
  calc
    _ ≤ (a+b)*(1-u)^2+c*((1-u)^2+(1-v)^2+(u-v)^2)/2 +
        a*(u*(1-u))+b*(2*(u*(1-u)))+c*(u*(1-u))+c*(v*(1-v)) := by
      linarith only [mul_nonneg ha un,mul_nonneg hb (mul_nonneg (by norm_num : (0:Rat)≤2) un),
        mul_nonneg hc un,mul_nonneg hc vn]
    _ = _ := by nth_rw 2 [h₁]; rw [h₂,h]; ring

private theorem jointPairEndpoints (is : List I) (f : I → Rat) :
    jointSum (jointPairs is) (fun (i,j) => f i+f j) = ((is.length : Rat)-1)*jointSum is f := by
  induction is with
  | nil => simp [jointPairs,jointSum]
  | cons i is ih =>
    have hc : jointSum (jointPairs (i :: is)) (fun (i,j) => f i+f j) =
        (is.length : Rat)*f i + jointSum is f +
          jointSum (jointPairs is) (fun (i,j) => f i+f j) := by
      have h := jointSum_add is (fun _ => f i) f
      rw [jointSum_const] at h
      simp only [jointSum,jointPairs,List.map_append,List.sum_append,List.map_map,Function.comp_def] at h ⊢
      rw [h]
    rw [hc,ih]
    simp only [jointSum,List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons]
    ring

end OpenDP

/-! ## Feature lifts -/

namespace OpenDP

open scoped BigOperators
set_option warningAsError true

/-- Public coordinates refer to the existing checked field domain. The
    key projection is public, but its values are private. -/
def momentCrossLift {d : MomentFieldDomain} {K : Type}
    (key : K → Nat → Nat) (features : Array (MomentFieldIndex d)) (row : K × Array FloatArray) :
    MomentCrossObservation :=
  ⟨key row.1,
   fun j => if h : j < features.size then
      (decodeFloat (momentFieldCoordinate d row.2 features[j])).getD 0 else 0⟩

def momentFeatureMagnitude {d : MomentFieldDomain}
    (features : Array (MomentFieldIndex d)) (j : Nat) : Rat :=
  if h : j < features.size then momentFieldMagnitude d features[j] else 0

theorem momentFeatureMagnitude_nonneg {d : MomentFieldDomain}
    (features : Array (MomentFieldIndex d))
    (h : ∀ j : Fin features.size, 0 ≤ momentFieldMagnitude d features[j.val]) (j : Nat) :
    0 ≤ momentFeatureMagnitude features j := by
  unfold momentFeatureMagnitude
  split
  · exact h ⟨j,by assumption⟩
  · decide

theorem momentCrossLift_bound {d : MomentFieldDomain} {K : Type}
    (key : K → Nat → Nat) (features : Array (MomentFieldIndex d)) (row : K × Array FloatArray)
    (hx : Domain.member d row.2) (j : Nat) :
    |(momentCrossLift key features row).value j| ≤ momentFeatureMagnitude features j := by
  unfold momentCrossLift momentFeatureMagnitude
  by_cases hj : j < features.size
  · simp only [dite_eq_left hj]
    let f := features[j]
    obtain ⟨hq,hb⟩ := momentRow_decode (d.fields[f.1.val]'f.1.isLt)
      (momentField row.2 f.1.val) (hx.2 f.1) f.2
    change |(decodeFloat (momentFieldCoordinate d row.2 f)).getD 0| ≤ momentFieldMagnitude d f
    rw [show decodeFloat (momentFieldCoordinate d row.2 f) =
      some (momentRowRat (momentField row.2 f.1.val) f.2.val) from hq]
    exact hb
  · simp [hj]

/-- A valid typed monomial belongs to its complete field product.
    This membership proof does not enumerate that product at runtime. -/
theorem momentProductIndices_mem_fields {d : MomentFieldDomain}
    (is : List (MomentFieldIndex d)) :
    is ∈ momentProductIndices ((is.map (fun i => i.1)).map (momentFieldChoices d)) := by
  induction is with
  | nil => simp [momentProductIndices]
  | cons i is ih =>
    simp only [List.map_cons,momentProductIndices,List.mem_flatMap,List.mem_map]
    refine ⟨i,?_,is,ih,rfl⟩
    exact List.mem_ofFn.mpr ⟨i.2,by cases i; rfl⟩

/-- A nonduplicated selection of monomials has energy at most that of
    the complete product. The larger tensor occurs only in the proof. -/
theorem momentProductBasis_energy {d : MomentFieldDomain} (feature : MomentProductBlock d)
    (ls : List (List (MomentFieldIndex d))) (hn : ls.Nodup)
    (hf : ∀ is ∈ ls, is.map (fun i => i.1) = feature.fields)
    (hs : (decodeFloat feature.scale).getD 0 = 1)
    (xs : Array FloatArray) (hx : Domain.member d xs) :
    (ls.map (fun is => ((is.map (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0)).prod)^2)).sum ≤
      feature.sqBound := by
  have hsubset : ls ⊆ momentProductIndices (feature.fields.map (momentFieldChoices d)) := by
    intro is hi
    rw [← hf is hi]
    exact momentProductIndices_mem_fields is
  obtain ⟨mid,hperm,hsub⟩ := hn.subperm hsubset
  let f (is : List (MomentFieldIndex d)) :=
    ((is.map (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0)).prod)^2
  have hle := (hsub.map f).sum_le_sum (fun q hq => by
    obtain ⟨is,hi,rfl⟩ := List.mem_map.mp hq
    exact sq_nonneg _)
  rw [(hperm.map f).sum_eq] at hle
  apply hle.trans
  simpa only [MomentProductBlock.terms,List.map_map,Function.comp_def,MomentMonomial.exact,
    momentFold_product,hs,one_mul,f] using feature.energy_le xs hx

attribute [local instance] lexOrd

end OpenDP

/-!
## The row bound for row moments

MOMENT_MODEL_DESIGN.md, stage 3 step 3, certificate P1 for row moments.

A physical request whose terms all have an outer singleton is a sum over rows
of one function of the row, `MomentStatRequest.rowValue`. For the vector of
such requests, changing `n` rows moves it by at most `n` times the largest
norm of that function on a member row (`momentRowEnergy`).

`momentRowCertificate?` bounds that norm from the field radii:

* weighted Cauchy–Schwarz on each request: φ² ≤ (Σ|c|)·Σ|c|·m²;
* regrouping by monomial, read as a list of typed coordinates;
* per field class, the largest weight times the complete-product bound
  (`momentProductBasis_energy`), so a vector field pays its L2 radius once
  rather than once per coordinate.
-/

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-! ## List inequalities -/

theorem momentList_sum_eq_fin {α : Type} (L : List α) (f : α → Rat) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i] := by
  rw [← List.sum_ofFn]
  congr 1
  exact (List.ofFn_getElem_eq_map L f).symm

theorem momentArray_sum {α : Type} (a : Array α) (f : α → Rat) :
    ∑ i : Fin a.size, f a[i] = (a.toList.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

theorem momentList_sq_le {α : Type} (L : List α) (u : α → Rat) :
    (L.map u).sum^2 ≤ L.length * (L.map fun x => u x^2).sum := by
  rw [momentList_sum_eq_fin,momentList_sum_eq_fin]
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Fin L.length))
    (r := fun i => u L[i]) (f := fun _ => 1) (g := fun i => u L[i]^2)
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by rw [one_mul])
  simpa using h

theorem momentList_weighted_sq_le {α : Type} (L : List α) (a m : α → Rat) :
    (L.map fun x => a x * m x).sum^2 ≤
      (L.map fun x => |a x|).sum * (L.map fun x => |a x| * m x^2).sum := by
  have h1 : |(L.map fun x => a x * m x).sum| ≤ (L.map fun x => |a x| * |m x|).sum :=
    momentAbsListSum_le L _ _ (fun x _ => le_of_eq (abs_mul _ _))
  have h2 : (L.map fun x => |a x| * |m x|).sum^2 ≤
      (L.map fun x => |a x|).sum * (L.map fun x => |a x| * m x^2).sum := by
    rw [momentList_sum_eq_fin,momentList_sum_eq_fin,momentList_sum_eq_fin]
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro i _; exact abs_nonneg _
    · intro i _; exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
    · intro i _
      apply le_of_eq
      rw [mul_pow,sq_abs,sq_abs,pow_two,← mul_assoc,abs_mul_abs_self]
  calc _ = |(L.map fun x => a x * m x).sum|^2 := (sq_abs _).symm
    _ ≤ (L.map fun x => |a x| * |m x|).sum^2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ _ := h2

/-- Collect a sum by the value of a key. -/
theorem momentList_regroup {α β : Type} [DecidableEq β] (L : List α) (key : α → β)
    (f : α → Rat) (g : β → Rat) (D : List β) (hD : D.Nodup) (hk : ∀ x ∈ L, key x ∈ D) :
    (L.map fun x => f x * g (key x)).sum =
      (D.map fun k => ((L.filter fun x => key x = k).map f).sum * g k).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons,List.sum_cons,ih (fun y hy => hk y (by simp [hy]))]
    have he : (D.map fun k => (((x::L).filter fun y => key y = k).map f).sum * g k) =
        D.map fun k => (if key x = k then f x * g k else 0) +
          ((L.filter fun y => key y = k).map f).sum * g k := by
      apply List.map_congr_left
      intro k _
      by_cases h : key x = k <;> simp [h,add_mul]
    rw [he,List.sum_map_add]
    congr 1
    rw [← List.sum_toFinset _ hD,Finset.sum_ite_eq]
    simp [hk x (by simp)]

theorem momentList_sum_neg {α : Type} (L : List α) (f : α → Rat) :
    (L.map fun x => -f x).sum = -(L.map f).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem momentFinset_list_comm {α : Type} {k : Nat} (L : List α) (g : α → Fin k → Rat) :
    ∑ i, (L.map fun p => g p i).sum = (L.map fun p => ∑ i, g p i).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]

/-- The largest entry, at least 0. -/
def momentListMax (xs : List Rat) : Rat := xs.foldr max 0

theorem momentListMax_nonneg (xs : List Rat) : 0 ≤ momentListMax xs := by
  induction xs with
  | nil => simp [momentListMax]
  | cons x xs ih => exact ih.trans (le_max_right _ _)

theorem le_momentListMax {xs : List Rat} {x : Rat} (h : x ∈ xs) : x ≤ momentListMax xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-! ## Reading the table's coordinates -/

/-- The table's coordinates in field order. -/
def momentCoordinates (d : MomentFieldDomain) : Array (MomentFieldIndex d) :=
  ((List.ofFn (fun i : Fin d.fields.size =>
    List.ofFn (fun j : Fin (d.fields[i.val]'i.isLt).width => (⟨i,j⟩ : MomentFieldIndex d)))).flatten).toArray

/-- The decoded coordinates of one row. -/
def momentDecodeRow (d : MomentFieldDomain) (r : MomentKeyedRow) : Nat → Rat :=
  (momentCrossLift (K := Unit) (fun _ _ => 0) (momentCoordinates d) ((),r.2)).value

/-- One coordinate of a row. -/
def momentCoordinateValue (d : MomentFieldDomain) (xs : Array FloatArray) (i : MomentFieldIndex d) : Rat :=
  (decodeFloat (momentFieldCoordinate d xs i)).getD 0

/-- A monomial read as typed coordinates. -/
def momentTypedMonomial (d : MomentFieldDomain) (m : List MomentFactor) : List (MomentFieldIndex d) :=
  m.filterMap fun f => (momentCoordinates d)[f.field]?

/-- Every factor reads a coordinate at offset 0. -/
def momentMonomialValid (d : MomentFieldDomain) (m : List MomentFactor) : Bool :=
  m.all fun f => f.offset == 0 && decide (f.field < (momentCoordinates d).size)

theorem momentRowProduct_typed (d : MomentFieldDomain) (r : MomentKeyedRow) (m : List MomentFactor)
    (hm : momentMonomialValid d m = true) :
    momentRowProduct (momentDecodeRow d r) m =
      ((momentTypedMonomial d m).map (momentCoordinateValue d r.2)).prod := by
  induction m with
  | nil => simp [momentRowProduct,momentTypedMonomial]
  | cons f fs ih =>
    simp only [momentMonomialValid,List.all_cons,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hm
    obtain ⟨⟨h0,hlt⟩,hrest⟩ := hm
    have ih' := ih (by simpa [momentMonomialValid] using hrest)
    simp only [momentRowProduct,List.map_cons,List.prod_cons,h0,ite_true] at ih' ⊢
    rw [ih']
    simp [momentTypedMonomial,hlt,momentDecodeRow,momentCrossLift,
      momentCoordinateValue]

/-! ## Row requests -/

/-- The terms the bounds cover: raw rows, unweighted mass counted over raw rows. -/
def MomentStatTerm.supported (t : MomentStatTerm) : Bool :=
  t.sample == .rows && t.mass == ⟨.rows,none⟩

theorem MomentStatTerm.supported_iff (t : MomentStatTerm) :
    t.supported = true ↔ t.sample = .rows ∧ t.mass = ⟨.rows,none⟩ := by
  simp [MomentStatTerm.supported]

/-- Whether coordinate `j` lies in a nonnegative field. -/
def momentCoordinateNonneg (d : MomentFieldDomain) (j : Nat) : Bool :=
  match (momentCoordinates d)[j]? with
  | some c => (d.fields[c.1.val]'c.1.isLt).nonnegative
  | none => false

theorem momentDecodeRow_nonneg (d : MomentFieldDomain) (r : MomentKeyedRow) (hr : Domain.member d r.2)
    {j : Nat} (hj : momentCoordinateNonneg d j = true) : 0 ≤ momentDecodeRow d r j := by
  unfold momentCoordinateNonneg at hj
  unfold momentDecodeRow momentCrossLift
  by_cases hlt : j < (momentCoordinates d).size
  · simp only [dite_eq_left hlt]
    rw [Array.getElem?_eq_getElem hlt] at hj
    let c := (momentCoordinates d)[j]
    obtain ⟨hq,_⟩ := momentRow_decode (d.fields[c.1.val]'c.1.isLt) (momentField r.2 c.1.val) (hr.2 c.1) c.2
    change 0 ≤ (decodeFloat (momentFieldCoordinate d r.2 c)).getD 0
    rw [show decodeFloat (momentFieldCoordinate d r.2 c) = some (momentRowRat (momentField r.2 c.1.val) c.2.val)
      from hq]
    exact (hr.2 c.1).2.2.2.2 hj c.2
  · rw [Array.getElem?_eq_none (by omega)] at hj
    simp at hj

/-- The terms the compiler bounds on raw rows: unweighted mass, or keyed
    weighted terms whose weight lies in a nonnegative field. -/
def MomentStatTerm.rowsCoveredOn (t : MomentStatTerm) (d : MomentFieldDomain) : Bool :=
  t.supported || match t.mass.weight with
    | some wf => t.weightedBy wf && momentCoordinateNonneg d wf
    | none => false

/-- A window term whose term on the derived table is a raw-row term: an
    unweighted one, one weighted by the flag, or one weighted by the derived
    column of a weight in a nonnegative field. -/
def MomentStatTerm.windowCovered (t : MomentStatTerm) (d : MomentFieldDomain) : Bool :=
  match t.derived? with
  | some t' => t'.supported || t'.weightedBy 0 || match t.mass.weight with
    | some wf => t'.weightedBy (momentLagCoordinate wf 0) && momentCoordinateNonneg d wf
    | none => false
  | none => false

/-- The terms the compiler bounds on a target domain. -/
def MomentStatTerm.coveredOn (t : MomentStatTerm) (d : MomentFieldDomain) : Bool :=
  t.rowsCoveredOn d || t.windowCovered d

theorem MomentStatTerm.derived_sample {t t' : MomentStatTerm} (h : t.derived? = some t') :
    ∃ S τ Λ Ag, t.sample = .windows S τ Λ Ag := by
  unfold MomentStatTerm.derived? at h
  split at h
  · simp at h
  · next S τ Λ Ag hs => exact ⟨S,τ,Λ,Ag,hs⟩

/-- How a derived window term is covered. -/
def MomentStatTerm.DerivedCovered (t' : MomentStatTerm) (d : MomentFieldDomain) : Prop :=
  t'.supported = true ∨ t'.weightedBy 0 = true ∨
    ∃ wf, t'.weightedBy (momentLagCoordinate wf 0) = true ∧ momentCoordinateNonneg d wf = true

theorem MomentStatTerm.coveredOn_cases {t : MomentStatTerm} {d : MomentFieldDomain} (h : t.coveredOn d = true) :
    t.supported = true ∨ (∃ wf, t.mass.weight = some wf ∧ t.weightedBy wf = true ∧ momentCoordinateNonneg d wf = true) ∨
      ∃ t' S τ Λ Ag, t.sample = .windows S τ Λ Ag ∧ t.derived? = some t' ∧ t'.DerivedCovered d := by
  unfold MomentStatTerm.coveredOn MomentStatTerm.rowsCoveredOn at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact Or.inl h
    · right; left
      split at h
      · next wf hw => exact ⟨wf,hw,(Bool.and_eq_true_iff.mp h).1,(Bool.and_eq_true_iff.mp h).2⟩
      · simp at h
  · right; right
    unfold MomentStatTerm.windowCovered at h
    split at h
    · next t' hd =>
      obtain ⟨S,τ,Λ,Ag,hs⟩ := MomentStatTerm.derived_sample hd
      refine ⟨t',S,τ,Λ,Ag,hs,hd,?_⟩
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact (Bool.or_eq_true_iff.mp h).imp id Or.inl
      · right; right
        split at h
        · next wf _ => exact ⟨wf,(Bool.and_eq_true_iff.mp h).1,(Bool.and_eq_true_iff.mp h).2⟩
        · simp at h
    · simp at h

theorem MomentStatTerm.weightedBy_keys {t : MomentStatTerm} {wf : Nat} (h : t.weightedBy wf = true) :
    t.outer ≠ .singleton := by
  intro ho
  simp [MomentStatTerm.weightedBy,ho] at h

theorem MomentStatTerm.weightedBy_mass {t : MomentStatTerm} {wf : Nat} (h : t.weightedBy wf = true) :
    t.mass.weight = some wf := by
  simp only [MomentStatTerm.weightedBy,Bool.and_eq_true,beq_iff_eq] at h
  rw [h.1.1.1.2]

theorem MomentStatTerm.weightedBy_sample {t : MomentStatTerm} {wf : Nat} (h : t.weightedBy wf = true) :
    t.sample = .rows := by
  simp only [MomentStatTerm.weightedBy,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1.1.1.1

/-- Every term reads raw rows with an outer singleton: the request is a sum over rows. -/
def MomentStatRequest.rowOnly (r : MomentStatRequest) : Bool :=
  r.all fun t => t.outer == .singleton && t.sample == .rows

/-- The request's contribution of one row. -/
def MomentStatRequest.rowValue (r : MomentStatRequest) (v : Nat → Rat) : Rat :=
  (r.map fun t => t.coefficient * momentRowProduct v (t.left++t.right)).sum

theorem MomentStatRequest.value_rows (r : MomentStatRequest) (hs : ∀ t ∈ r, t.supported = true)
    (ho : r.rowOnly = true) (rs : MomentTermRows) :
    r.value (MomentTermData.ofRows rs) = (rs.map fun row => r.rowValue row.2).sum := by
  induction r with
  | nil => simp [MomentStatRequest.value,MomentStatRequest.rowValue]
  | cons t ts ih =>
    simp only [MomentStatRequest.rowOnly,List.all_cons,Bool.and_eq_true,beq_iff_eq] at ho
    have ht := (t.supported_iff).mp (hs t (by simp))
    have ih' := ih (fun t' h => hs t' (by simp [h])) (by simpa [MomentStatRequest.rowOnly] using ho.2)
    have hv : t.value (MomentTermData.ofRows rs) =
        (rs.map fun row => momentRowProduct row.2 (t.left++t.right)).sum := by
      rcases t with ⟨s,g,h,l,r',m,c⟩
      simp only at ht ho
      obtain ⟨rfl,rfl⟩ := ht
      obtain ⟨⟨rfl,_⟩,_⟩ := ho
      exact momentTermValue_rows_row h l r' rs
    simp only [MomentStatRequest.value,MomentStatRequest.rowValue,List.map_cons,List.sum_cons] at ih' ⊢
    rw [ih',hv,← List.sum_map_mul_left,← List.sum_map_add]

theorem MomentStatRequest.supported_of_rowOnly {r : MomentStatRequest} {d : MomentFieldDomain}
    (hs : ∀ t ∈ r, t.coveredOn d = true) (ho : r.rowOnly = true) : ∀ t ∈ r, t.supported = true := by
  intro t ht
  have ho' : t.outer = .singleton ∧ t.sample = .rows := by
    simpa using (List.all_eq_true.mp ho) t ht
  rcases MomentStatTerm.coveredOn_cases (hs t ht) with h | ⟨wf,_,hw,_⟩ | ⟨_,S,τ,Λ,_,hsw,_,_⟩
  · exact h
  · exact absurd ho'.1 (MomentStatTerm.weightedBy_keys hw)
  · rw [ho'.2] at hsw; cases hsw

/-- Σ over row-only requests of the row's squared contribution. -/
def momentRowEnergy (physical : Array MomentStatRequest) (v : Nat → Rat) : Rat :=
  ∑ i : Fin physical.size, if physical[i].rowOnly then (physical[i].rowValue v)^2 else 0

/-- Σ over row-only requests of the squared change when one row replaces another. -/
def momentRowSpread (physical : Array MomentStatRequest) (v w : Nat → Rat) : Rat :=
  ∑ i : Fin physical.size, if physical[i].rowOnly then (physical[i].rowValue v - physical[i].rowValue w)^2 else 0

/-- A bound on `momentRowEnergy` over every member row, and on `momentRowSpread`
    over every pair of member rows. -/
structure MomentRowCertificate (d : MomentFieldDomain) (physical : Array MomentStatRequest) where
  bound : Rat
  nonneg : 0 ≤ bound
  sound : ∀ r : MomentKeyedRow, Domain.member d r.2 → momentRowEnergy physical (momentDecodeRow d r) ≤ bound
  spread : Rat
  spread_nonneg : 0 ≤ spread
  spread_sound : ∀ r r' : MomentKeyedRow, Domain.member d r.2 → Domain.member d r'.2 →
    momentRowSpread physical (momentDecodeRow d r) (momentDecodeRow d r') ≤ spread

/-! ## The certificate from field radii -/

/-- A monomial's factors in coordinate order, so equal monomials have one key. -/
def momentSortFactors (m : List MomentFactor) : List MomentFactor :=
  m.mergeSort fun a b => decide (a.field ≤ b.field)

theorem momentRowProduct_perm (v : Nat → Rat) {m m' : List MomentFactor} (h : m.Perm m') :
    momentRowProduct v m = momentRowProduct v m' :=
  (h.map _).prod_eq

theorem momentMonomialValid_perm (d : MomentFieldDomain) {m m' : List MomentFactor} (h : m.Perm m') :
    momentMonomialValid d m = momentMonomialValid d m' := by
  unfold momentMonomialValid
  exact Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true]; exact ⟨fun H a ha => H a (h.mem_iff.mpr ha),
    fun H a ha => H a (h.mem_iff.mp ha)⟩)

/-- Each row-only term as its sorted typed monomial with weight (Σ|c|)·|c|. -/
def momentRowEntries (d : MomentFieldDomain) (rs : List MomentStatRequest) :
    List (List (MomentFieldIndex d) × Rat) :=
  rs.flatMap fun r => if r.rowOnly then
    r.map fun t => (momentTypedMonomial d (momentSortFactors (t.left++t.right)),
      (r.map fun t => |t.coefficient|).sum*|t.coefficient|)
  else []

def momentRowWeight {d : MomentFieldDomain} (es : List (List (MomentFieldIndex d) × Rat))
    (m : List (MomentFieldIndex d)) : Rat :=
  ((es.filter fun e => e.1 = m).map Prod.snd).sum

def momentMonomialFields {d : MomentFieldDomain} (m : List (MomentFieldIndex d)) : List (Fin d.fields.size) :=
  m.map fun i => i.1

/-- The distinct orderings of a monomial with its field pattern. The complete
    product of the pattern holds each of them once. -/
def momentOrderings {d : MomentFieldDomain} (m : List (MomentFieldIndex d)) : List (List (MomentFieldIndex d)) :=
  (m.permutations.filter fun o => decide (momentMonomialFields o = momentMonomialFields m)).dedup

def momentOrderCount {d : MomentFieldDomain} (m : List (MomentFieldIndex d)) : Rat :=
  (momentOrderings m).length

theorem momentOrderCount_pos {d : MomentFieldDomain} (m : List (MomentFieldIndex d)) :
    0 < momentOrderCount m := by
  unfold momentOrderCount
  have : m ∈ momentOrderings m := by
    simp [momentOrderings,List.mem_permutations]
  exact_mod_cast List.length_pos_of_mem this

/-- The largest weight per ordering of a field class. -/
def momentClassWeight {d : MomentFieldDomain} (es : List (List (MomentFieldIndex d) × Rat))
    (ms : List (List (MomentFieldIndex d))) (K : List (Fin d.fields.size)) : Rat :=
  momentListMax ((ms.filter fun m => momentMonomialFields m = K).map fun m =>
    momentRowWeight es m / momentOrderCount m)

theorem momentRowEntries_sum_with (d : MomentFieldDomain) (rs : List MomentStatRequest)
    (P : List MomentFactor → Rat) (Q : List (MomentFieldIndex d) → Rat)
    (hPQ : ∀ q ∈ rs, q.rowOnly = true → ∀ t ∈ q,
      P (t.left++t.right) = Q (momentTypedMonomial d (momentSortFactors (t.left++t.right)))) :
    (rs.map fun q => if q.rowOnly then
        (q.map fun t => |t.coefficient|).sum * (q.map fun t => |t.coefficient| * P (t.left++t.right)).sum
      else 0).sum =
    ((momentRowEntries d rs).map fun e => e.2 * Q e.1).sum := by
  induction rs with
  | nil => simp [momentRowEntries]
  | cons q qs ih =>
    rw [List.map_cons,List.sum_cons,ih (fun q' h => hPQ q' (by simp [h]))]
    simp only [momentRowEntries,List.flatMap_cons,List.map_append,List.sum_append]
    congr 1
    by_cases ho : q.rowOnly = true
    · simp only [ho,ite_true,List.map_map,Function.comp_def]
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro t ht
      rw [hPQ q (by simp) ho t ht]
      ring
    · simp [ho]

theorem momentRowProduct_sorted (d : MomentFieldDomain) (r : MomentKeyedRow) (m : List MomentFactor)
    (hm : momentMonomialValid d (momentSortFactors m) = true) :
    momentRowProduct (momentDecodeRow d r) m =
      ((momentTypedMonomial d (momentSortFactors m)).map (momentCoordinateValue d r.2)).prod := by
  rw [momentRowProduct_perm _ (List.mergeSort_perm m (fun a b => decide (a.field ≤ b.field))).symm]
  rw [← momentRowProduct_typed d r _ hm]
  rfl

theorem momentRowEnergy_le (physical : Array MomentStatRequest) (v : Nat → Rat) :
    momentRowEnergy physical v ≤
      (physical.toList.map fun q => if q.rowOnly then
        (q.map fun t => |t.coefficient|).sum *
          (q.map fun t => |t.coefficient| * (momentRowProduct v (t.left++t.right))^2).sum
      else 0).sum := by
  unfold momentRowEnergy
  rw [momentArray_sum physical (fun q => if q.rowOnly then (q.rowValue v)^2 else 0)]
  apply List.sum_le_sum
  intro q _
  by_cases ho : q.rowOnly = true
  · simp only [ho,ite_true,MomentStatRequest.rowValue]
    exact momentList_weighted_sq_le q (fun t => t.coefficient) (fun t => momentRowProduct v (t.left++t.right))
  · simp [ho]

theorem momentFlatMap_sum {α β : Type} (L : List α) (g : α → List β) (Q : β → Rat) :
    ((L.flatMap g).map Q).sum = (L.map fun a => ((g a).map Q).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons,List.sum_append,ih]

theorem momentList_sum_sub {α : Type} (L : List α) (f g : α → Rat) :
    (L.map fun a => f a - g a).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem momentRowSpread_le (physical : Array MomentStatRequest) (v w : Nat → Rat) :
    momentRowSpread physical v w ≤
      (physical.toList.map fun q => if q.rowOnly then
        (q.map fun t => |t.coefficient|).sum *
          (q.map fun t => |t.coefficient| *
            (momentRowProduct v (t.left++t.right) - momentRowProduct w (t.left++t.right))^2).sum
      else 0).sum := by
  unfold momentRowSpread
  rw [momentArray_sum physical (fun q => if q.rowOnly then (q.rowValue v - q.rowValue w)^2 else 0)]
  apply List.sum_le_sum
  intro q _
  by_cases ho : q.rowOnly = true
  · simp only [ho,ite_true]
    have h : q.rowValue v - q.rowValue w = (q.map fun t => t.coefficient *
        (momentRowProduct v (t.left++t.right) - momentRowProduct w (t.left++t.right))).sum := by
      simp only [MomentStatRequest.rowValue,mul_sub]
      rw [momentList_sum_sub]
    rw [h]
    exact momentList_weighted_sq_le q (fun t => t.coefficient)
      (fun t => momentRowProduct v (t.left++t.right) - momentRowProduct w (t.left++t.right))
  · simp [ho]

/-- Orderings of a complete product change by at most the product's full
    replacement change. -/
theorem momentProductBasis_replacement_terms {d : MomentFieldDomain} (feature : MomentProductBlock d)
    (ls : List (List (MomentFieldIndex d))) (hn : ls.Nodup)
    (hf : ∀ is ∈ ls, is.map (fun i => i.1) = feature.fields)
    (hs : (decodeFloat feature.scale).getD 0 = 1) (xs ys : Array FloatArray) :
    (ls.map (fun is => ((is.map (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0)).prod -
      (is.map (fun i => (decodeFloat (momentFieldCoordinate d ys i)).getD 0)).prod)^2)).sum ≤
      (feature.terms.map (fun t => (t.exact
        (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0) -
        t.exact (fun i => (decodeFloat (momentFieldCoordinate d ys i)).getD 0))^2)).sum := by
  have hsubset : ls ⊆ momentProductIndices (feature.fields.map (momentFieldChoices d)) := by
    intro is hi
    rw [← hf is hi]
    exact momentProductIndices_mem_fields is
  obtain ⟨mid,hperm,hsub⟩ := hn.subperm hsubset
  let f (is : List (MomentFieldIndex d)) :=
    ((is.map (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0)).prod -
      (is.map (fun i => (decodeFloat (momentFieldCoordinate d ys i)).getD 0)).prod)^2
  have hle := (hsub.map f).sum_le_sum (fun q hq => by
    obtain ⟨is,hi,rfl⟩ := List.mem_map.mp hq
    exact sq_nonneg _)
  rw [(hperm.map f).sum_eq] at hle
  apply hle.trans (le_of_eq _)
  simp only [MomentProductBlock.terms,List.map_map,Function.comp_def,MomentMonomial.exact,
    momentFold_product,hs,one_mul,f]

/-- The replacement analogue of `momentProductBasis_energy`. -/
theorem momentProductBasis_replacement {d : MomentFieldDomain} (feature : MomentProductBlock d)
    (ls : List (List (MomentFieldIndex d))) (hn : ls.Nodup)
    (hf : ∀ is ∈ ls, is.map (fun i => i.1) = feature.fields)
    (hs : (decodeFloat feature.scale).getD 0 = 1)
    (xs ys : Array FloatArray) (hx : Domain.member d xs) (hy : Domain.member d ys) :
    (ls.map (fun is => ((is.map (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0)).prod -
      (is.map (fun i => (decodeFloat (momentFieldCoordinate d ys i)).getD 0)).prod)^2)).sum ≤
      feature.replacementSqBound :=
  (momentProductBasis_replacement_terms feature ls hn hf hs xs ys).trans
    (feature.replacement_energy_le xs ys hx hy)

theorem momentList_abs_prod_le_one {α : Type} (K : List α) (v : α → Rat) (hv : ∀ f, |v f| ≤ 1) :
    |(K.map v).prod| ≤ 1 := by
  induction K with
  | nil => simp
  | cons f K ih =>
    simp only [List.map_cons,List.prod_cons,abs_mul]
    exact (mul_le_mul (hv f) ih (abs_nonneg _) zero_le_one).trans (by rw [one_mul])

theorem momentList_abs_prod_le {α : Type} (K : List α) (v : α → Rat) (hv : ∀ f, |v f| ≤ 1)
    {c : α} (hc : c ∈ K) : |(K.map v).prod| ≤ |v c| := by
  induction K with
  | nil => simp at hc
  | cons f K ih =>
    simp only [List.map_cons,List.prod_cons,abs_mul]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact mul_le_of_le_one_right (abs_nonneg _) (momentList_abs_prod_le_one K v hv)
    · exact (mul_le_mul (hv f) (ih hc) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])

/-- A complete product's replacement change in the angle of a center field c,
    as α + 2β·a − 2γ·a² with a = |⟨x_c,y_c⟩|/r_c²: the center's Gram uses the
    angle exactly, a class with c and no sign certificate moves by at most
    2·sq·(1+a), and any other class keeps its replacement bound. -/
def momentStarShape {d : MomentFieldDomain} (c : Fin d.fields.size) (b : MomentProductBlock d) :
    Rat × Rat × Rat :=
  if b.fields = [c,c] then (2*b.sqBound,0,b.sqBound)
  else if !decide b.nonnegativeInner && decide (c ∈ b.fields) then (2*b.sqBound,b.sqBound,0)
  else (b.replacementSqBound,0,0)

theorem momentStarShape_nonneg {d : MomentFieldDomain} (c : Fin d.fields.size) (b : MomentProductBlock d) :
    0 ≤ (momentStarShape c b).2.1 ∧ 0 ≤ (momentStarShape c b).2.2 := by
  have := momentBlockSq_nonneg b
  unfold momentStarShape
  split
  · exact ⟨le_refl _,this⟩
  · split
    · exact ⟨this,le_refl _⟩
    · exact ⟨le_refl _,le_refl _⟩

theorem momentStarShape_le {d : MomentFieldDomain} (c : Fin d.fields.size) (b : MomentProductBlock d)
    (ls : List (List (MomentFieldIndex d))) (hn : ls.Nodup)
    (hf : ∀ is ∈ ls, is.map (fun i => i.1) = b.fields)
    (hs : (decodeFloat b.scale).getD 0 = 1)
    (xs ys : Array FloatArray) (hx : Domain.member d xs) (hy : Domain.member d ys) :
    (ls.map (fun is => ((is.map (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0)).prod -
      (is.map (fun i => (decodeFloat (momentFieldCoordinate d ys i)).getD 0)).prod)^2)).sum ≤
      (momentStarShape c b).1 + 2*(momentStarShape c b).2.1*|momentNormalizedDot d xs ys c| -
        2*(momentStarShape c b).2.2*|momentNormalizedDot d xs ys c|^2 := by
  have ht := momentProductBasis_replacement_terms b ls hn hf hs xs ys
  have hN := b.replacement_normalized_le xs ys hx hy
  have hq := momentBlockSq_nonneg b
  have hv (f : Fin d.fields.size) := (momentNormalizedDot_spec d xs ys hx hy f).1
  unfold momentStarShape
  split
  · next h =>
    rw [h] at hN
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hN
    have : momentNormalizedDot d xs ys c * momentNormalizedDot d xs ys c =
        |momentNormalizedDot d xs ys c|^2 := by rw [sq_abs]; ring
    rw [this] at hN
    simp only
    linarith
  · split
    · next h =>
      simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq] at h
      have hp := momentList_abs_prod_le b.fields (momentNormalizedDot d xs ys) hv h.2
      have hl := neg_abs_le (b.fields.map (momentNormalizedDot d xs ys)).prod
      have := mul_le_mul_of_nonneg_left (hl.trans' (neg_le_neg hp)) hq
      simp only
      nlinarith
    · simp only
      linarith [b.replacement_energy_le xs ys hx hy]

theorem momentList_affine {α : Type} (L : List α) (w p q r : α → Rat) (a : Rat) :
    (L.map fun K => w K * (p K + 2*q K*a - 2*r K*a^2)).sum =
      (L.map fun K => w K * p K).sum + 2*(L.map fun K => w K * q K).sum*a -
        2*(L.map fun K => w K * r K).sum*a^2 := by
  induction L with
  | nil => simp
  | cons K L ih => simp only [List.map_cons,List.sum_cons,ih]; ring

/-- Regroup weighted monomial entries by field class: each class pays its
    largest weight per ordering times a bound `g` on the sum of `Q` over every
    ordering in the class. -/
theorem momentRowClasses_le {d : MomentFieldDomain} (es : List (List (MomentFieldIndex d) × Rat))
    (ms : List (List (MomentFieldIndex d))) (hms : ms.Nodup) (hes : ∀ e ∈ es, e.1 ∈ ms)
    (classes : List (List (Fin d.fields.size))) (hcl : classes.Nodup)
    (hmc : ∀ m ∈ ms, momentMonomialFields m ∈ classes)
    (Q : List (MomentFieldIndex d) → Rat) (hQ : ∀ m, 0 ≤ Q m)
    (hQp : ∀ m o, o ∈ momentOrderings m → Q o = Q m)
    (g : List (Fin d.fields.size) → Rat)
    (hg : ∀ K ∈ classes, (((ms.filter fun m => momentMonomialFields m = K).flatMap momentOrderings).map Q).sum ≤ g K) :
    (es.map fun e => e.2 * Q e.1).sum ≤ (classes.map fun K => momentClassWeight es ms K * g K).sum := by
  -- collect the entries by monomial
  rw [momentList_regroup es Prod.fst Prod.snd Q ms hms hes]
  change (ms.map fun m => momentRowWeight es m * Q m).sum ≤ _
  -- each monomial's weight per ordering is at most its class's largest
  have h2 : (ms.map fun m => momentRowWeight es m * Q m).sum ≤
      (ms.map fun m => (momentOrderCount m * Q m) * momentClassWeight es ms (momentMonomialFields m)).sum := by
    apply List.sum_le_sum
    intro m hm
    have hc := momentOrderCount_pos m
    have hw : momentRowWeight es m / momentOrderCount m ≤ momentClassWeight es ms (momentMonomialFields m) :=
      le_momentListMax (List.mem_map_of_mem (List.mem_filter.mpr ⟨hm,by simp⟩))
    calc momentRowWeight es m * Q m
        = (momentRowWeight es m / momentOrderCount m) * (momentOrderCount m * Q m) := by
          field_simp
      _ ≤ momentClassWeight es ms (momentMonomialFields m) * (momentOrderCount m * Q m) :=
          mul_le_mul_of_nonneg_right hw (mul_nonneg hc.le (hQ m))
      _ = _ := mul_comm _ _
  refine h2.trans ?_
  -- collect the monomials by field class
  rw [momentList_regroup ms momentMonomialFields (fun m => momentOrderCount m * Q m)
    (momentClassWeight es ms) classes hcl hmc]
  apply List.sum_le_sum
  intro K hK
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (momentListMax_nonneg _)
  -- every ordering of the class once
  have he : ((ms.filter fun m => momentMonomialFields m = K).map fun m => momentOrderCount m * Q m).sum =
      (((ms.filter fun m => momentMonomialFields m = K).flatMap momentOrderings).map Q).sum := by
    rw [momentFlatMap_sum]
    congr 1
    apply List.map_congr_left
    intro m _
    rw [List.map_congr_left (fun o ho => hQp m o ho),List.map_const',List.sum_replicate,nsmul_eq_mul]
    rfl
  rw [he]
  exact hg K hK

/-! ## Joint replacement for unit coordinates (P5, fixed size)

The old `certifyJointReplacement` bound: on q ≥ 3 coordinates with |x_i| ≤ 1,
the distinct pairs of (1,x) plus k times the squares move by at most
(q+1)² − parity(q) under a replacement, for 1 ≤ k ≤ `jointSquareLimit q`.
It applies to any row-only requests whose monomials have degree ≤ 2 over such
coordinates: non-squares pay their largest weight c, squares at most k·c. -/

/-- A monomial of degree 1 or 2 as a pair of (1,x). -/
def momentJointPair {I : Type} : List I → Option I × Option I
  | [i] => (none,some i)
  | [i,j] => (some i,some j)
  | _ => (none,none)

/-- The pair in the order `jointPairs` lists it. -/
def momentJointOf {I : Type} [DecidableEq I] (L : List (Option I)) (m : List I) : Option I × Option I :=
  if momentJointPair m ∈ jointPairs L then momentJointPair m else ((momentJointPair m).2,(momentJointPair m).1)

def momentJointBack {I : Type} (p : Option I × Option I) : List I := p.1.toList ++ p.2.toList

theorem momentJointPairs_mem_or {I : Type} {a b : I} (hab : a ≠ b) :
    ∀ {L : List I}, a ∈ L → b ∈ L → (a,b) ∈ jointPairs L ∨ (b,a) ∈ jointPairs L
  | [], ha, _ => by simp at ha
  | c :: L, ha, hb => by
    simp only [jointPairs,List.mem_append,List.mem_map,Prod.mk.injEq]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · exact Or.inl (Or.inl ⟨b,hb',rfl,rfl⟩)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr (Or.inl ⟨a,ha',rfl,rfl⟩)
      · rcases momentJointPairs_mem_or hab ha' hb' with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)

/-- Degree 1, or degree 2 with distinct coordinates. -/
def momentJointOff {I : Type} [DecidableEq I] (m : List I) : Bool :=
  match m with
  | [_] => true
  | [i,j] => decide (i ≠ j)
  | _ => false

def momentJointSquare {I : Type} [DecidableEq I] (m : List I) : Bool :=
  match m with
  | [i,j] => decide (i = j)
  | _ => false

theorem momentJointOf_mem {I : Type} [DecidableEq I] (is : List I) (m : List I)
    (hm : momentJointOff m = true) (hs : ∀ i ∈ m, i ∈ is) :
    momentJointOf (none :: is.map some) m ∈ jointPairs (none :: is.map some) := by
  unfold momentJointOf
  split
  · assumption
  · next h =>
    match m, hm with
    | [i], _ =>
      exact absurd (List.mem_append_left _ (List.mem_map.mpr ⟨some i,
        List.mem_map.mpr ⟨i,hs i (by simp),rfl⟩,rfl⟩)) h
    | [i,j], hm =>
      have hij : some i ≠ some j := by simpa [momentJointOff] using hm
      have hi : some i ∈ none :: is.map some := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hs i (by simp),rfl⟩)
      have hj : some j ∈ none :: is.map some := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,hs j (by simp),rfl⟩)
      rcases momentJointPairs_mem_or hij hi hj with h' | h'
      · exact absurd h' h
      · exact h'

theorem momentJointOf_back {I : Type} [DecidableEq I] (L : List (Option I)) (m : List I)
    (hm : momentJointOff m = true) : (momentJointBack (momentJointOf L m)).Perm m := by
  match m, hm with
  | [i], _ =>
    unfold momentJointOf
    split <;> simp [momentJointBack,momentJointPair]
  | [i,j], _ =>
    unfold momentJointOf
    split
    · simp [momentJointBack,momentJointPair]
    · simp only [momentJointBack,momentJointPair,Option.toList_some,List.singleton_append]
      exact List.Perm.swap _ _ _

theorem momentJointOf_value {I : Type} [DecidableEq I] (L : List (Option I)) (m : List I)
    (hm : momentJointOff m = true) (x y : I → Rat) :
    (fun (p : Option I × Option I) => match p with
      | (i,j) => ((i.elim 1 x) * (j.elim 1 x) - (i.elim 1 y) * (j.elim 1 y))^2) (momentJointOf L m) =
      ((m.map x).prod - (m.map y).prod)^2 := by
  match m, hm with
  | [i], _ =>
    unfold momentJointOf
    split <;> simp [momentJointPair]
  | [i,j], _ =>
    unfold momentJointOf
    split
    · simp [momentJointPair]
    · simp [momentJointPair]
      ring

theorem momentList_split3 {α : Type} (L : List α) (p1 p2 : α → Bool) (Q : α → Rat) (k : Rat) :
    (L.map fun m => if p1 m then Q m else if p2 m then k * Q m else 0).sum =
      ((L.filter p1).map Q).sum + k * ((L.filter p2).map Q).sum - k * ((L.filter fun m => p1 m && p2 m).map Q).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.filter_cons]
    by_cases h1 : p1 a = true <;> by_cases h2 : p2 a = true <;> simp [h1,h2] <;> ring

/-- The joint replacement bound on the row-only requests, when it applies. -/
def momentJointSpread? (d : MomentFieldDomain) (physical : Array MomentStatRequest) :
    Option {v : Rat // ∀ r r' : MomentKeyedRow, Domain.member d r.2 → Domain.member d r'.2 →
      momentRowSpread physical (momentDecodeRow d r) (momentDecodeRow d r') ≤ v} :=
  let es := momentRowEntries d physical.toList
  let ms := (es.map Prod.fst).dedup
  let off := ms.filter momentJointOff
  let sqs := ms.filter momentJointSquare
  let is := (ms.flatMap id).dedup
  let c := momentListMax (off.map (momentRowWeight es))
  let k := max 1 (momentListMax (sqs.map (momentRowWeight es)) / c)
  let q := is.length
  if hv : ∀ q ∈ physical.toList, q.rowOnly = true → ∀ t ∈ q,
      momentMonomialValid d (momentSortFactors (t.left++t.right)) = true then
  if hdeg : ∀ m ∈ ms, m.length ≤ 2 then
  if hperm : ∀ m ∈ off, ∀ m' ∈ off, m.Perm m' → m = m' then
  if hmag : ∀ i ∈ is, momentFieldMagnitude d i ≤ 1 then
  if hq : 3 ≤ q then
  if hc : 0 < c then
  if hk : k ≤ jointSquareLimit q then
    some ⟨c * (((q : Rat)+1)^2 - jointParity q),fun r r' hr hr' => by
      let x := momentCoordinateValue d r.2
      let y := momentCoordinateValue d r'.2
      let Q (m : List (MomentFieldIndex d)) : Rat := ((m.map x).prod - (m.map y).prod)^2
      have hQ (m : List (MomentFieldIndex d)) : 0 ≤ Q m := sq_nonneg _
      refine (momentRowSpread_le physical _ _).trans ?_
      rw [momentRowEntries_sum_with d physical.toList (fun m => (momentRowProduct (momentDecodeRow d r) m -
          momentRowProduct (momentDecodeRow d r') m)^2) Q (fun q hq ho t ht => by
        simp only [Q,x,y]
        rw [momentRowProduct_sorted d r _ (hv q hq ho t ht),momentRowProduct_sorted d r' _ (hv q hq ho t ht)])]
      rw [momentList_regroup es Prod.fst Prod.snd Q ms (List.nodup_dedup _)
        (fun e he => List.mem_dedup.mpr (List.mem_map_of_mem he))]
      change (ms.map fun m => momentRowWeight es m * Q m).sum ≤ _
      have hk1 : 1 ≤ k := le_max_left _ _
      -- each monomial against its class: off-diagonal c, squares k·c, constants 0
      let A (m : List (MomentFieldIndex d)) : Rat :=
        if momentJointOff m then Q m else if momentJointSquare m then k * Q m else 0
      have hA : ∀ m ∈ ms, momentRowWeight es m * Q m ≤ c * A m := by
        intro m hm
        have hw0 : 0 ≤ momentRowWeight es m := List.sum_nonneg fun w hw => by
          obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
          have he' := (List.mem_filter.mp he).1
          obtain ⟨q',_,hq'⟩ := List.mem_flatMap.mp he'
          split at hq'
          · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hq'
            exact mul_nonneg (List.sum_nonneg fun z hz => by
              obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz; exact abs_nonneg _) (abs_nonneg _)
          · simp at hq'
        simp only [A]
        by_cases ho : momentJointOff m = true
        · simp only [ho,ite_true]
          have := le_momentListMax (List.mem_map_of_mem (f := momentRowWeight es) (List.mem_filter.mpr ⟨hm,ho⟩))
          exact mul_le_mul_of_nonneg_right this (hQ m)
        · simp only [ho]
          by_cases hs : momentJointSquare m = true
          · simp only [hs,ite_true,Bool.false_eq_true,ite_false]
            have h1 := le_momentListMax (List.mem_map_of_mem (f := momentRowWeight es) (List.mem_filter.mpr ⟨hm,hs⟩))
            have h2 : momentListMax (sqs.map (momentRowWeight es)) ≤ k * c := by
              have := le_max_right 1 (momentListMax (sqs.map (momentRowWeight es)) / c)
              rw [div_le_iff₀ hc] at this
              exact this
            have := mul_le_mul_of_nonneg_right (h1.trans h2) (hQ m)
            linarith
          · simp only [hs,Bool.false_eq_true,ite_false,mul_zero]
            -- a constant: degree 0
            have hl := hdeg m hm
            match m, ho, hs, hl with
            | [], _, _, _ => simp [Q]
            | [_], ho, _, _ => simp [momentJointOff] at ho
            | [i,j], ho, hs, _ =>
              by_cases hij : i = j
              · simp [momentJointSquare,hij] at hs
              · simp [momentJointOff,hij] at ho
      refine (List.sum_le_sum hA).trans ?_
      rw [List.sum_map_mul_left,momentList_split3]
      have hdisj : (ms.filter fun m => momentJointOff m && momentJointSquare m) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro m _
        match m with
        | [] => simp [momentJointOff]
        | [_] => simp [momentJointSquare]
        | [i,j] => by_cases hij : i = j <;> simp [momentJointOff,momentJointSquare,hij]
        | _ :: _ :: _ :: _ => simp [momentJointOff]
      rw [hdisj]
      simp only [List.map_nil,List.sum_nil,mul_zero,sub_zero]
      -- off-diagonal monomials embed in the pairs of (1,x)
      have hmem (m) (hm : m ∈ ms) : ∀ i ∈ m, i ∈ is := fun i hi =>
        List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨m,hm,hi⟩)
      let Qp := fun (p : Option (MomentFieldIndex d) × Option (MomentFieldIndex d)) => match p with
        | (i,j) => ((i.elim 1 x) * (j.elim 1 x) - (i.elim 1 y) * (j.elim 1 y))^2
      let L := none :: is.map some
      have hoff : (off.map Q).sum ≤ ((jointPairs L).map Qp).sum := by
        have he : (off.map Q).sum = ((off.map (momentJointOf L)).map Qp).sum := by
          rw [List.map_map]
          congr 1
          apply List.map_congr_left
          intro m hm
          exact (momentJointOf_value L m (List.mem_filter.mp hm).2 x y).symm
        rw [he]
        have hnd : (off.map (momentJointOf L)).Nodup := by
          refine List.Nodup.map_on ?_ ((List.nodup_dedup _).filter _)
          intro m hm m' hm' h
          have h1 := momentJointOf_back L m (List.mem_filter.mp hm).2
          have h2 := momentJointOf_back L m' (List.mem_filter.mp hm').2
          rw [h] at h1
          exact hperm m hm m' hm' (h1.symm.trans h2)
        have hsub : off.map (momentJointOf L) ⊆ jointPairs L := by
          intro p hp
          obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hp
          exact momentJointOf_mem is m (List.mem_filter.mp hm).2 (hmem m (List.mem_filter.mp hm).1)
        obtain ⟨mid,hp,hs⟩ := hnd.subperm hsub
        have hle := (hs.map Qp).sum_le_sum (fun q hq => by
          obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
          exact sq_nonneg _)
        rwa [(hp.map Qp).sum_eq] at hle
      -- squares embed in the squares of the coordinates
      have hsq : (sqs.map Q).sum ≤ (is.map fun i => (x i^2 - y i^2)^2).sum := by
        have hsub : sqs ⊆ is.map (fun i => [i,i]) := by
          intro m hm
          have hs := (List.mem_filter.mp hm).2
          match m, hs with
          | [i,j], hs =>
            have hij : i = j := by simpa [momentJointSquare] using hs
            subst hij
            exact List.mem_map.mpr ⟨i,hmem _ (List.mem_filter.mp hm).1 i (by simp),rfl⟩
        obtain ⟨mid,hp,hs⟩ := ((List.nodup_dedup _).filter _).subperm hsub
        have h := (hs.map Q).sum_le_sum (fun q hq => by
          obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
          exact hQ _)
        rw [(hp.map Q).sum_eq] at h
        refine h.trans (le_of_eq ?_)
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro i _
        simp [Q]
        ring
      have hx (i) (hi : i ∈ is) : |x i| ≤ 1 :=
        ((momentRow_decode _ _ (hr.2 i.1) i.2).2).trans (hmag i hi)
      have hy (i) (hi : i ∈ is) : |y i| ≤ 1 :=
        ((momentRow_decode _ _ (hr'.2 i.1) i.2).2).trans (hmag i hi)
      have hj := jointReplacement is x y k hq hk1 hk hx hy
      unfold jointSum at hj
      have hk0 : (0 : Rat) ≤ k := le_trans zero_le_one hk1
      have := add_le_add hoff (mul_le_mul_of_nonneg_left hsq hk0)
      nlinarith⟩
  else none else none else none else none else none else none else none

/-! ## Two-field box (the old `makeTwoFieldMomentBlock?`)

When every field class lies in {[], [i], [j], [i,i], [j,j], [i,j], [j,i]}, the
replacement change is at most 2·Σ w_K·(1 − Π normalized dots), a quadratic in
the two angles u, v, and its exact minimum over [−1,1]² is `momentBoxMinimum`. -/

/-- The indicator of one class shape. -/
def momentBoxIs {n : Nat} (K : List (Fin n)) (shape : List (List (Fin n))) : Rat :=
  if K ∈ shape then 1 else 0

theorem momentList_box5 {α : Type} (L : List α) (f1 f2 f3 f4 f5 : α → Rat) (e1 e2 e3 e4 e5 : Rat) :
    (L.map fun K => 2*(f1 K*e1 + f2 K*e2 + f3 K*e3 + f4 K*e4 + f5 K*e5)).sum =
      2*((L.map f1).sum*e1 + (L.map f2).sum*e2 + (L.map f3).sum*e3 + (L.map f4).sum*e4 + (L.map f5).sum*e5) := by
  induction L with
  | nil => simp
  | cons K L ih => simp only [List.map_cons,List.sum_cons,ih]; ring

/-- **The row certificate.** Checks that every row-only term reads coordinates
    at offset 0 and that the orderings of each field class are distinct, and
    returns Σ over field classes of the class's largest weight per ordering
    times its complete-product bound, for one row and for a replacement. -/
def momentRowCertificate? (d : MomentFieldDomain) (physical : Array MomentStatRequest) :
    Option (MomentRowCertificate d physical) :=
  let es := momentRowEntries d physical.toList
  let ms := (es.map Prod.fst).dedup
  let classes := (ms.map momentMonomialFields).dedup
  let block (K : List (Fin d.fields.size)) : MomentProductBlock d := ⟨1,K⟩
  let S := (classes.map fun K => momentClassWeight es ms K * (block K).sqBound).sum
  let plain := (classes.map fun K => momentClassWeight es ms K * (block K).replacementSqBound).sum
  let part (c : Fin d.fields.size) (sel : Rat × Rat × Rat → Rat) :=
    (classes.map fun K => momentClassWeight es ms K * sel (momentStarShape c (block K))).sum
  let star (c : Fin d.fields.size) :=
    part c (·.1) - 2*(part c (·.2.2) + part c (·.2.1)) + momentStarDiameterSq (part c (·.2.2)) (part c (·.2.1))
  let best := (List.finRange d.fields.size).foldr (fun c acc => min (star c) acc) plain
  let w (K : List (Fin d.fields.size)) := momentClassWeight es ms K * (block K).sqBound
  let boxPart (shape : List (List (Fin d.fields.size))) := (classes.map fun K => w K * momentBoxIs K shape).sum
  let boxValue (i j : Fin d.fields.size) : Option Rat :=
    if i ≠ j ∧ ∀ K ∈ classes, K ∈ [[],[i],[j],[i,i],[j,j],[i,j],[j,i]] then
      let a := boxPart [[i,i]]
      let b := boxPart [[j,j]]
      let c := boxPart [[i,j],[j,i]]
      let s := boxPart [[i]]
      let t := boxPart [[j]]
      some (2*(a+b+c+s+t-momentBoxMinimum a b c s t))
    else none
  let pairs := (List.finRange d.fields.size).flatMap fun i => (List.finRange d.fields.size).map fun j => (i,j)
  let boxed := pairs.foldr (fun p acc => ((boxValue p.1 p.2).elim acc fun v => min v acc)) best
  let joint := momentJointSpread? d physical
  let D := max 0 (joint.elim boxed fun v => min v.val boxed)
  if hv : ∀ q ∈ physical.toList, q.rowOnly = true → ∀ t ∈ q,
      momentMonomialValid d (momentSortFactors (t.left++t.right)) = true then
  if hn : ∀ K ∈ classes, ((ms.filter fun m => momentMonomialFields m = K).flatMap momentOrderings).Nodup then
  if hs : (decodeFloat (1 : Float)).getD 0 = 1 then
    have hsq (K : List (Fin d.fields.size)) : 0 ≤ (block K).sqBound := by
      unfold MomentProductBlock.sqBound
      refine mul_nonneg (sq_nonneg _) ?_
      apply List.prod_nonneg
      intro q hq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
      exact sq_nonneg _
    have hrep (K : List (Fin d.fields.size)) : 0 ≤ (block K).replacementSqBound := by
      unfold MomentProductBlock.replacementSqBound
      have := hsq K
      split
      · exact le_refl _
      · split <;> positivity
    have hS : 0 ≤ S := List.sum_nonneg (fun q hq => by
      obtain ⟨K,_,rfl⟩ := List.mem_map.mp hq
      exact mul_nonneg (momentListMax_nonneg _) (hsq K))
    have hord {m o : List (MomentFieldIndex d)} (h : o ∈ momentOrderings m) : o.Perm m := by
      simp only [momentOrderings,List.mem_dedup,List.mem_filter,List.mem_permutations] at h
      exact h.1
    have hfK : ∀ K ∈ classes, ∀ o ∈ (ms.filter fun m => momentMonomialFields m = K).flatMap momentOrderings,
        o.map (fun i => i.1) = (block K).fields := by
      intro K _ o ho
      obtain ⟨m,hm,ho⟩ := List.mem_flatMap.mp ho
      simp only [momentOrderings,List.mem_dedup,List.mem_filter,decide_eq_true_eq] at ho
      have hmK := of_decide_eq_true (List.mem_filter.mp hm).2
      exact ho.2.trans hmK
    have hes : ∀ e ∈ es, e.1 ∈ ms := fun e he => List.mem_dedup.mpr (List.mem_map_of_mem he)
    have hmc : ∀ m ∈ ms, momentMonomialFields m ∈ classes :=
      fun m hm => List.mem_dedup.mpr (List.mem_map_of_mem hm)
    -- the spread from any per-class bound in the pair's geometry
    have hsp : ∀ r r' : MomentKeyedRow, Domain.member d r.2 → Domain.member d r'.2 →
        ∀ g : List (Fin d.fields.size) → Rat,
        (∀ K ∈ classes, (((ms.filter fun m => momentMonomialFields m = K).flatMap momentOrderings).map
          (fun m => ((m.map (momentCoordinateValue d r.2)).prod -
            (m.map (momentCoordinateValue d r'.2)).prod)^2)).sum ≤ g K) →
        momentRowSpread physical (momentDecodeRow d r) (momentDecodeRow d r') ≤
          (classes.map fun K => momentClassWeight es ms K * g K).sum := by
      intro r r' _ _ g hg
      let Q (m : List (MomentFieldIndex d)) : Rat :=
        ((m.map (momentCoordinateValue d r.2)).prod - (m.map (momentCoordinateValue d r'.2)).prod)^2
      refine (momentRowSpread_le physical _ _).trans ?_
      rw [momentRowEntries_sum_with d physical.toList (fun m => (momentRowProduct (momentDecodeRow d r) m -
          momentRowProduct (momentDecodeRow d r') m)^2) Q (fun q hq ho t ht => by
        simp only [Q]
        rw [momentRowProduct_sorted d r _ (hv q hq ho t ht),momentRowProduct_sorted d r' _ (hv q hq ho t ht)])]
      exact momentRowClasses_le es ms (List.nodup_dedup _) hes classes (List.nodup_dedup _) hmc Q
        (fun _ => sq_nonneg _) (fun m o h => by simp only [Q,((hord h).map _).prod_eq]) g hg
    have hplain : ∀ r r' : MomentKeyedRow, Domain.member d r.2 → Domain.member d r'.2 →
        momentRowSpread physical (momentDecodeRow d r) (momentDecodeRow d r') ≤ plain :=
      fun r r' hr hr' => hsp r r' hr hr' _
        (fun K hK => momentProductBasis_replacement (block K) _ (hn K hK) (hfK K hK) hs r.2 r'.2 hr hr')
    have hstar : ∀ c, ∀ r r' : MomentKeyedRow, Domain.member d r.2 → Domain.member d r'.2 →
        momentRowSpread physical (momentDecodeRow d r) (momentDecodeRow d r') ≤ star c := by
      intro c r r' hr hr'
      let a := |momentNormalizedDot d r.2 r'.2 c|
      have h := hsp r r' hr hr' (fun K => (momentStarShape c (block K)).1 +
          2*(momentStarShape c (block K)).2.1*a - 2*(momentStarShape c (block K)).2.2*a^2)
        (fun K hK => momentStarShape_le c (block K) _ (hn K hK) (hfK K hK) hs r.2 r'.2 hr hr')
      rw [momentList_affine] at h
      have hw (K : List (Fin d.fields.size)) : 0 ≤ momentClassWeight es ms K := momentListMax_nonneg _
      have hG : 0 ≤ part c (·.2.2) := List.sum_nonneg fun q hq => by
        obtain ⟨K,_,rfl⟩ := List.mem_map.mp hq
        exact mul_nonneg (hw K) (momentStarShape_nonneg c (block K)).2
      have hB : 0 ≤ part c (·.2.1) := List.sum_nonneg fun q hq => by
        obtain ⟨K,_,rfl⟩ := List.mem_map.mp hq
        exact mul_nonneg (hw K) (momentStarShape_nonneg c (block K)).1
      have hm := momentStarDiameterSq_le _ _ a hG hB (abs_nonneg _)
        (momentNormalizedDot_spec d r.2 r'.2 hr hr' c).1
      change _ ≤ part c (·.1) + 2*part c (·.2.1)*a - 2*part c (·.2.2)*a^2 at h
      change _ ≤ part c (·.1) - 2*(part c (·.2.2) + part c (·.2.1)) +
        momentStarDiameterSq (part c (·.2.2)) (part c (·.2.1))
      linarith
    have hfold : ∀ (cs : List (Fin d.fields.size)) (v : Rat),
        (∀ c ∈ cs, v ≤ star c) → v ≤ plain → v ≤ cs.foldr (fun c acc => min (star c) acc) plain := by
      intro cs v h hp
      induction cs with
      | nil => exact hp
      | cons c cs ih =>
        exact le_min (h c (by simp)) (ih fun c' hc' => h c' (by simp [hc']))
    have hbox : ∀ i j v, boxValue i j = some v → ∀ r r' : MomentKeyedRow, Domain.member d r.2 →
        Domain.member d r'.2 → momentRowSpread physical (momentDecodeRow d r) (momentDecodeRow d r') ≤ v := by
      intro i j v hv r r' hr hr'
      simp only [boxValue] at hv
      split at hv
      · next hc =>
        obtain ⟨hij,hcl⟩ := hc
        cases hv
        let nd := momentNormalizedDot d r.2 r'.2
        let u := nd i
        let v := nd j
        have h := hsp r r' hr hr' (fun K => 2*(block K).sqBound*(1-(K.map nd).prod)) (fun K hK => by
          have ht := momentProductBasis_replacement_terms (block K) _ (hn K hK) (hfK K hK) hs r.2 r'.2
          have hN := (block K).replacement_normalized_le r.2 r'.2 hr hr'
          change _ ≤ 2*(block K).sqBound - 2*(block K).sqBound*(K.map nd).prod at hN
          exact ht.trans (hN.trans (le_of_eq (by ring))))
        have hpt : ∀ K ∈ classes, momentClassWeight es ms K * (2*(block K).sqBound*(1-(K.map nd).prod)) =
            2*(w K * momentBoxIs K [[i,i]] * (1-u^2) + w K * momentBoxIs K [[j,j]] * (1-v^2) +
              w K * momentBoxIs K [[i,j],[j,i]] * (1-u*v) + w K * momentBoxIs K [[i]] * (1-u) +
              w K * momentBoxIs K [[j]] * (1-v)) := by
          intro K hK
          have hji : j ≠ i := fun h => hij h.symm
          rcases List.mem_cons.mp (hcl K hK) with rfl | h
          · simp [momentBoxIs,w]
          rcases List.mem_cons.mp h with rfl | h
          · simp [momentBoxIs,w,hij,u]; ring
          rcases List.mem_cons.mp h with rfl | h
          · simp [momentBoxIs,w,hji,v]; ring
          rcases List.mem_cons.mp h with rfl | h
          · simp [momentBoxIs,w,hij,u]; ring
          rcases List.mem_cons.mp h with rfl | h
          · simp [momentBoxIs,w,hji,v]; ring
          rcases List.mem_cons.mp h with rfl | h
          · simp [momentBoxIs,w,hij,hji,u,v]; ring
          rcases List.mem_cons.mp h with rfl | h
          · simp [momentBoxIs,w,hij,hji,u,v]; ring
          · simp at h
        rw [List.map_congr_left hpt,momentList_box5] at h
        have hw (K : List (Fin d.fields.size)) (shape : List (List (Fin d.fields.size))) :
            0 ≤ w K * momentBoxIs K shape := by
          refine mul_nonneg (mul_nonneg (momentListMax_nonneg _) (hsq K)) ?_
          unfold momentBoxIs; split <;> norm_num
        have ha : 0 ≤ boxPart [[i,i]] := List.sum_nonneg fun q hq => by
          obtain ⟨K,_,rfl⟩ := List.mem_map.mp hq; exact hw K _
        have hc : 0 ≤ boxPart [[i,j],[j,i]] := List.sum_nonneg fun q hq => by
          obtain ⟨K,_,rfl⟩ := List.mem_map.mp hq; exact hw K _
        have hm := momentBoxMinimum_le (boxPart [[i,i]]) (boxPart [[j,j]]) (boxPart [[i,j],[j,i]])
          (boxPart [[i]]) (boxPart [[j]]) u v ha hc
          (momentNormalizedDot_spec d r.2 r'.2 hr hr' i).1 (momentNormalizedDot_spec d r.2 r'.2 hr hr' j).1
        unfold momentBoxQuadratic at hm
        change _ ≤ 2*(boxPart [[i,i]]*(1-u^2) + boxPart [[j,j]]*(1-v^2) + boxPart [[i,j],[j,i]]*(1-u*v) +
          boxPart [[i]]*(1-u) + boxPart [[j]]*(1-v)) at h
        linarith
      · cases hv
    have hboxed : ∀ (ps : List (Fin d.fields.size × Fin d.fields.size)) (z : Rat) (r r' : MomentKeyedRow),
        Domain.member d r.2 → Domain.member d r'.2 →
        momentRowSpread physical (momentDecodeRow d r) (momentDecodeRow d r') ≤ z →
        momentRowSpread physical (momentDecodeRow d r) (momentDecodeRow d r') ≤
          ps.foldr (fun p acc => ((boxValue p.1 p.2).elim acc fun v => min v acc)) z := by
      intro ps z r r' hr hr' hz
      induction ps with
      | nil => exact hz
      | cons p ps ih =>
        simp only [List.foldr_cons]
        cases hb : boxValue p.1 p.2 with
        | none => exact ih
        | some v => exact le_min (hbox p.1 p.2 v hb r r' hr hr') ih
    have hspread : ∀ r r' : MomentKeyedRow, Domain.member d r.2 → Domain.member d r'.2 →
        momentRowSpread physical (momentDecodeRow d r) (momentDecodeRow d r') ≤ D :=
      fun r r' hr hr' => by
        have hb := hboxed pairs _ r r' hr hr'
          (hfold (List.finRange d.fields.size) _ (fun c _ => hstar c r r' hr hr') (hplain r r' hr hr'))
        refine le_max_of_le_right ?_
        cases joint with
        | none => exact hb
        | some v => exact le_min (v.property r r' hr hr') hb
    have hD : 0 ≤ D := le_max_left _ _
    some ⟨S,hS,fun r hr => by
      let Q (m : List (MomentFieldIndex d)) : Rat := ((m.map (momentCoordinateValue d r.2)).prod)^2
      refine (momentRowEnergy_le physical _).trans ?_
      rw [momentRowEntries_sum_with d physical.toList (fun m => (momentRowProduct (momentDecodeRow d r) m)^2) Q
        (fun q hq ho t ht => by
          simp only [Q]
          rw [momentRowProduct_sorted d r _ (hv q hq ho t ht)])]
      exact momentRowClasses_le es ms (List.nodup_dedup _) hes classes (List.nodup_dedup _) hmc Q
        (fun _ => sq_nonneg _) (fun m o h => by simp only [Q,((hord h).map _).prod_eq])
        (fun K => (block K).sqBound)
        (fun K hK => momentProductBasis_energy (block K) _ (hn K hK) (hfK K hK) hs r.2 hr),
      D,hD,hspread⟩
  else none
  else none
  else none

end OpenDP
