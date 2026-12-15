module

public import OpenDP.Transformations.MomentAngular

@[expose] public section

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


def boxWeight (es : List (AngularMomentBlock d)) (fs : List (Fin d.fields.size)) : Rat :=
  (es.map (fun e => if e.full.fields = fs then e.full.sqBound else 0)).sum

private theorem boxWeight_nonneg (es : List (AngularMomentBlock d)) (fs : List (Fin d.fields.size)) :
    0 ≤ boxWeight es fs := by
  unfold boxWeight
  apply List.sum_nonneg
  intro q hq
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq
  split
  · unfold MomentProductBlock.sqBound
    apply mul_nonneg (sq_nonneg _)
    apply List.prod_nonneg
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact sq_nonneg _
  · exact le_rfl

def boxEnergy (es : List (AngularMomentBlock d))
    (i j : Fin d.fields.size) (u v : Rat) : Rat :=
  2*(boxWeight es [i,i]*(1-u^2)+boxWeight es [j,j]*(1-v^2)+
    (boxWeight es [i,j]+boxWeight es [j,i])*(1-u*v)+
    boxWeight es [i]*(1-u)+boxWeight es [j]*(1-v))

private theorem boxEnergy_sum (es : List (AngularMomentBlock d))
    (i j : Fin d.fields.size) (u v : Rat) :
    (es.map (fun e => boxEnergy [e] i j u v)).sum = boxEnergy es i j u v := by
  induction es with
  | nil => simp [boxEnergy,boxWeight]
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    unfold boxEnergy boxWeight
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring

private theorem boxEnergy_single_le (e : AngularMomentBlock d)
    (i j : Fin d.fields.size) (hij : i ≠ j)
    (hs : e.full.fields ∈ [[],[i],[j],[i,i],[j,j],[i,j],[j,i]])
    (xs ys : Array FloatArray) (hx : Domain.member d xs) (hy : Domain.member d ys) :
    (e.block.terms.map (fun t => (t.exact
      (fun k => (decodeFloat (momentFieldCoordinate d xs k)).getD 0) -
      t.exact (fun k => (decodeFloat (momentFieldCoordinate d ys k)).getD 0))^2)).sum ≤
      boxEnergy [e] i j (momentNormalizedDot d xs ys i) (momentNormalizedDot d xs ys j) := by
  have h := e.normalized_le xs ys hx hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with hfs | hfs | hfs | hfs | hfs | hfs | hfs <;>
    simp [boxEnergy,boxWeight,hfs,hij,Ne.symm hij] at h ⊢ <;> nlinarith only [h]

/-- All first and second moments on two fields share a single exact
    angular relaxation, including compact or full Grams in either order. -/
def makeTwoFieldMomentBlock? (d : MomentFieldDomain) (i j : Fin d.fields.size)
    (es : List (AngularMomentBlock d)) : Option (CertifiedMomentBlock d) :=
  if hij : i ≠ j then
    if hs : ∀ fs ∈ es.map (fun e => e.full.fields), fs ∈ [[],[i],[j],[i,i],[j,j],[i,j],[j,i]] then
      let a := boxWeight es [i,i]
      let b := boxWeight es [j,j]
      let c := boxWeight es [i,j]+boxWeight es [j,i]
      let s := boxWeight es [i]
      let t := boxWeight es [j]
      let C := (es.map (fun e => e.block.sqBound)).sum
      let D := 2*(a+b+c+s+t-momentBoxMinimum a b c s t)
      some ⟨es.flatMap (fun e => e.block.terms),C,D,
        (fun xs hx => by
          let x (k : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d xs k)).getD 0
          exact blockSum_le es (fun e => e.block.terms)
            (fun term => (term.exact x)^2) (fun e => e.block.sqBound)
            (fun e _ => e.block.energy_le xs hx)),
        (fun xs ys hx hy => by
          let x (k : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d xs k)).getD 0
          let y (k : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d ys k)).getD 0
          let u := momentNormalizedDot d xs ys i
          let v := momentNormalizedDot d xs ys j
          have he := blockSum_le es (fun e => e.block.terms)
            (fun term => (term.exact x-term.exact y)^2)
            (fun e => boxEnergy [e] i j u v)
            (fun e hmem => boxEnergy_single_le e i j hij
              (hs e.full.fields (List.mem_map.mpr ⟨e,hmem,rfl⟩)) xs ys hx hy)
          rw [boxEnergy_sum] at he
          have h := momentBoxMinimum_le a b c s t u v
            (boxWeight_nonneg es [i,i])
            (add_nonneg (boxWeight_nonneg es [i,j]) (boxWeight_nonneg es [j,i]))
            (momentNormalizedDot_spec d xs ys hx hy i).1
            (momentNormalizedDot_spec d xs ys hx hy j).1
          change ((es.flatMap (fun e => e.block.terms)).map
            (fun term => (term.exact x-term.exact y)^2)).sum ≤ D
          apply he.trans
          change 2*(a*(1-u^2)+b*(1-v^2)+c*(1-u*v)+s*(1-u)+t*(1-v)) ≤ D
          unfold momentBoxQuadratic at h
          dsimp [D]
          linarith only [h]),
        MomentProgram.concat es (fun e => e.block.terms) (fun e => e.block.program)⟩
    else none
  else none

/-- Keep the strongest available joint certificate without changing
    physical coordinate order or the common numerical kernel. -/
def certifyJointAngularMomentProducts (d : MomentFieldDomain)
    (es : List (AngularMomentBlock d)) : List (CertifiedMomentBlock d) :=
  let baseline := certifyAngularMomentProducts d es
  let fields := es.flatMap (fun e => e.full.fields)
  match fields with
  | [] => baseline
  | i :: rest =>
    match rest.find? (fun j => j != i) with
    | none => baseline
    | some j =>
      match makeTwoFieldMomentBlock? d i j es with
      | none => baseline
      | some joint =>
        if joint.replacementSqBound < (baseline.map CertifiedMomentBlock.replacementSqBound).sum
          then [joint] else baseline

def certifyJointMomentProducts (d : MomentFieldDomain)
    (es : List (MomentProductEncoding d)) : List (CertifiedMomentBlock d) :=
  certifyJointAngularMomentProducts d (es.map MomentProductEncoding.angular)

end OpenDP
