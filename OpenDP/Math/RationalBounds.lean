module

public import OpenDP.Math.ListSum
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.Ring
public meta import Mathlib.Tactic.FieldSimp
public meta import Mathlib.Tactic.LinearCombination
public meta import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Rational bounds for row certificates

Exact extrema of small rational polynomials, used by the row certificates of
moment releases: the maximum of a scalar angular relaxation on [0,1], the
minimum of a quadratic on an interval and on the box [−1,1]², and the change of
the distinct pairs of (1,x) under replacement of unit coordinates.
-/

/-! ## A scalar relaxation on [0,1] -/

namespace OpenDP

set_option warningAsError true

/-- Exact maximum of the scalar angular relaxation on [0,1].
    The case split avoids division when Gram precision is zero. -/
def starDiameterSq (g b : Rat) : Rat :=
  if 2*g ≤ b then 4*b else 2*(g+b)+b^2/(2*g)

theorem starDiameterSq_le (g b t : Rat) (hg : 0 ≤ g) (hb : 0 ≤ b)
    (_ht : 0 ≤ t) (ht' : t ≤ 1) :
    2*(g+b)+2*b*t-2*g*t^2 ≤ starDiameterSq g b := by
  unfold starDiameterSq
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

end OpenDP

/-! ## Quadratic minima on a box -/

namespace OpenDP

set_option warningAsError true

def quadraticValue (a b c x : Rat) : Rat := a*x^2+b*x+c

def quadraticIntervalMin (a b c l r : Rat) : Rat :=
  if 0 < a then quadraticValue a b c (max l (min r (-b/(2*a))))
  else min (quadraticValue a b c l) (quadraticValue a b c r)

private theorem quadratic_at_left_le (a b c l x : Rat)
    (ha : 0 ≤ a) (hd : 0 ≤ 2*a*l+b) (hx : l ≤ x) :
    quadraticValue a b c l ≤ quadraticValue a b c x := by
  unfold quadraticValue
  nlinarith only [mul_nonneg ha (sq_nonneg (x-l)),
    mul_nonneg hd (sub_nonneg.mpr hx)]

private theorem quadratic_at_right_le (a b c r x : Rat)
    (ha : 0 ≤ a) (hd : 2*a*r+b ≤ 0) (hx : x ≤ r) :
    quadraticValue a b c r ≤ quadraticValue a b c x := by
  unfold quadraticValue
  nlinarith only [mul_nonneg ha (sq_nonneg (x-r)),
    mul_nonneg (neg_nonneg.mpr hd) (sub_nonneg.mpr hx)]

private theorem quadraticIntervalMin_le (a b c l r x : Rat)
    (hl : l ≤ x) (hr : x ≤ r) :
    quadraticIntervalMin a b c l r ≤ quadraticValue a b c x := by
  unfold quadraticIntervalMin
  split
  next ha =>
    let t := -b/(2*a)
    have hd : 2*a*t+b = 0 := by
      dsimp [t]
      have hn : a ≠ 0 := ne_of_gt ha
      field_simp [hn]
      ring
    change quadraticValue a b c (max l (min r t)) ≤ _
    by_cases hleft : t ≤ l
    · rw [min_eq_right (hleft.trans (hl.trans hr)),max_eq_left hleft]
      apply quadratic_at_left_le a b c l x ha.le _ hl
      nlinarith only [hd,mul_nonneg (show 0 ≤ 2*a by positivity) (sub_nonneg.mpr hleft)]
    · by_cases hright : r ≤ t
      · rw [min_eq_left hright,max_eq_right (hl.trans hr)]
        apply quadratic_at_right_le a b c r x ha.le _ hr
        nlinarith only [hd,mul_nonneg (show 0 ≤ 2*a by positivity) (sub_nonneg.mpr hright)]
      · rw [min_eq_right (le_of_not_ge hright),max_eq_right (le_of_not_ge hleft)]
        unfold quadraticValue
        nlinarith only [mul_nonneg ha.le (sq_nonneg (x-t)),
          show (2*a*t+b)*(x-t) = 0 by rw [hd,zero_mul]]
  next ha =>
    by_cases h : l = r
    · have hx : x = l := le_antisymm (hr.trans_eq h.symm) hl
      subst x
      exact min_le_left _ _
    · have hlr : 0 < r-l := sub_pos.mpr (lt_of_le_of_ne (hl.trans hr) h)
      let m := min (quadraticValue a b c l) (quadraticValue a b c r)
      have h1 := mul_nonneg (sub_nonneg.mpr hr)
        (sub_nonneg.mpr (min_le_left (quadraticValue a b c l) (quadraticValue a b c r)))
      have h2 := mul_nonneg (sub_nonneg.mpr hl)
        (sub_nonneg.mpr (min_le_right (quadraticValue a b c l) (quadraticValue a b c r)))
      have h3 := mul_nonneg (sub_nonneg.mpr (hl.trans hr))
        (mul_nonneg (neg_nonneg.mpr (le_of_not_gt ha))
          (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)))
      change m ≤ quadraticValue a b c x
      by_contra hbad
      have hp := mul_pos hlr (sub_pos.mpr (lt_of_not_ge hbad))
      change 0 ≤ (r-x)*(quadraticValue a b c l-m) at h1
      change 0 ≤ (x-l)*(quadraticValue a b c r-m) at h2
      unfold quadraticValue at h1 h2 hp
      nlinarith only [h1,h2,h3,hp]

/-- A quadratic in two normalized field angles. The two diagonal
    coefficients are nonnegative, but the quadratic need not be convex. -/
def boxQuadratic (a b c s t x y : Rat) : Rat :=
  a*x^2+b*y^2+c*x*y+s*x+t*y

def boxLeft (a b c s t : Rat) : Rat :=
  quadraticIntervalMin b (t-c) (a-s) (-1) 1

def boxRight (a b c s t : Rat) : Rat :=
  quadraticIntervalMin b (t+c) (a+s) (-1) 1

/-- Exact minimum over the box for nonnegative a,b,c. For positive
    a and c, eliminate x using its clipped conditional minimizer.
    The reduced function is quadratic on at most three intervals.
    Empty intervals contribute only an already feasible boundary value. -/
def boxMinimum (a b c s t : Rat) : Rat :=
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

theorem boxMinimum_le (a b c s t x y : Rat)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    boxMinimum a b c s t ≤ boxQuadratic a b c s t x y := by
  obtain ⟨hxl,hxr⟩ := abs_le.mp hx
  obtain ⟨hyl,hyr⟩ := abs_le.mp hy
  unfold boxMinimum
  split
  next hz =>
    have h1 := quadraticIntervalMin_le b (t-c) (a-s) (-1) 1 y hyl hyr
    have h2 := quadraticIntervalMin_le b (t+c) (a+s) (-1) 1 y hyl hyr
    by_cases hsign : 0 ≤ c*y+s
    · apply (min_le_left _ _).trans
      unfold boxLeft
      apply h1.trans
      unfold quadraticValue boxQuadratic
      nlinarith only [hz,mul_nonneg hsign (sub_nonneg.mpr hxl)]
    · apply (min_le_right _ _).trans
      unfold boxRight
      apply h2.trans
      unfold quadraticValue boxQuadratic
      nlinarith only [hz,mul_nonneg (neg_nonneg.mpr (le_of_not_ge hsign)) (sub_nonneg.mpr hxr)]
  next hza =>
    split
    next hzc =>
      have h1 := quadraticIntervalMin_le a s 0 (-1) 1 x hxl hxr
      have h2 := quadraticIntervalMin_le b t 0 (-1) 1 y hyl hyr
      unfold quadraticValue at h1 h2
      unfold boxQuadratic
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
        unfold quadraticValue at hquad ⊢
        unfold boxQuadratic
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
          unfold quadraticValue at hquad ⊢
          unfold boxQuadratic
          linarith only [hquad]
        · have hl : l ≤ y := max_le hyl (le_of_not_ge hlo)
          have hr : y ≤ r := le_min hyr (le_of_not_ge hhi)
          rw [ite_eq_left (hl.trans hr)]
          apply (min_le_right edges middle).trans
          apply (quadraticIntervalMin_le _ _ _ l r y hl hr).trans
          unfold quadraticValue boxQuadratic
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
    jointSum is (fun i => f i - g i) = jointSum is f - jointSum is g :=
  listSum_sub is f g

private theorem jointSum_mul (is : List I) (c : Rat) (f : I → Rat) :
    jointSum is (fun i => c * f i) = c * jointSum is f :=
  List.sum_map_mul_left is f c

private theorem jointSum_abs (is : List I) (f : I → Rat) :
    |jointSum is f| ≤ jointSum is (fun i => |f i|) :=
  listSum_abs_le is f (fun i => |f i|) (fun _ _ => le_rfl)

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

end OpenDP
