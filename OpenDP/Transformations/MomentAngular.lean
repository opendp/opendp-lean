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
  have h (ts : List (MomentTerm (MomentFieldIndex d))) :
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

def starPolynomial (g b t : Rat) : Rat :=
  2*(g+b)+2*b*t-2*g*t^2

/-- A contribution in the shared star angle. Constants, center Grams,
    center sums and incident cross-products need no separate kernel. -/
structure StarContribution (d : MomentFieldDomain) (center : Fin d.fields.size) where
  encoding : MomentProductEncoding d
  g : Rat
  b : Rat
  hg : 0 ≤ g
  hb : 0 ≤ b
  bound : ∀ xs ys, Domain.member d xs → Domain.member d ys →
    (encoding.terms.map (fun t => (t.exact
      (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0) -
      t.exact (fun i => (decodeFloat (momentFieldCoordinate d ys i)).getD 0))^2)).sum ≤
      starPolynomial g b |momentNormalizedDot d xs ys center|

private theorem starLinear_le (p : MomentProductBlock d) (center : Fin d.fields.size)
    (xs ys : Array FloatArray) (hx : Domain.member d xs) (hy : Domain.member d ys)
    (h : -|momentNormalizedDot d xs ys center| ≤
      (p.fields.map (momentNormalizedDot d xs ys)).prod) :
    (p.terms.map (fun t => (t.exact
      (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0) -
      t.exact (fun i => (decodeFloat (momentFieldCoordinate d ys i)).getD 0))^2)).sum ≤
      starPolynomial 0 p.sqBound |momentNormalizedDot d xs ys center| := by
  have hp := mul_le_mul_of_nonneg_left h (momentBlockSq_nonneg p)
  have he := p.replacement_normalized_le xs ys hx hy
  unfold starPolynomial
  nlinarith only [he,hp]

private theorem starCross_lower (t u : Rat) (hu : |u| ≤ 1) : -|t| ≤ t*u := by
  have h : |t*u| ≤ |t| := by
    rw [abs_mul]
    calc
      |t| * |u| ≤ |t| * 1 := mul_le_mul_of_nonneg_left hu (abs_nonneg _)
      _ = |t| := mul_one _
  exact (neg_le_neg h).trans (neg_abs_le _)

def starContribution? (e : MomentProductEncoding d) (center : Fin d.fields.size) :
    Option (StarContribution d center) :=
  let p := e.full
  if h : p.fields = [] then
    some ⟨e,0,0,by decide,by decide,fun xs ys hx hy => by
      refine (e.replacement_energy_le _ _).trans ?_
      have he := p.replacement_normalized_le xs ys hx hy
      rw [h] at he
      simp only [List.map_nil,List.prod_nil,mul_one,sub_self] at he
      simpa [starPolynomial] using he⟩
  else if h : p.fields = [center,center] then
    some ⟨e,p.sqBound,0,momentBlockSq_nonneg p,by decide,fun xs ys hx hy => by
      refine (e.replacement_energy_le _ _).trans ?_
      have he := p.replacement_normalized_le xs ys hx hy
      simp only [h,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at he
      unfold starPolynomial
      rw [sq_abs]
      nlinarith only [he]⟩
  else
    match h : p.fields with
    | [i] =>
      if hi : i = center then
        some ⟨e,0,p.sqBound,by decide,momentBlockSq_nonneg p,fun xs ys hx hy => by
          refine (e.replacement_energy_le _ _).trans ?_
          apply starLinear_le p center xs ys hx hy
          rw [h,hi]
          simpa using (neg_abs_le (momentNormalizedDot d xs ys center))⟩
      else none
    | [i,j] =>
      if hi : i = center then
        some ⟨e,0,p.sqBound,by decide,momentBlockSq_nonneg p,fun xs ys hx hy => by
          refine (e.replacement_energy_le _ _).trans ?_
          apply starLinear_le p center xs ys hx hy
          rw [h,hi]
          simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
          exact starCross_lower _ _ (momentNormalizedDot_spec d xs ys hx hy j).1⟩
      else if hj : j = center then
        some ⟨e,0,p.sqBound,by decide,momentBlockSq_nonneg p,fun xs ys hx hy => by
          refine (e.replacement_energy_le _ _).trans ?_
          apply starLinear_le p center xs ys hx hy
          rw [h,hj]
          simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
          rw [mul_comm]
          exact starCross_lower _ _ (momentNormalizedDot_spec d xs ys hx hy i).1⟩
      else none
    | _ => none

/-- Jointly certify an ordered star workload using its shared angle.
    Unsupported shapes are rejected at construction; evaluation remains
    the existing selected-product kernel. -/
def makeStarMomentBlock? (d : MomentFieldDomain) (center : Fin d.fields.size)
    (blocks : List (MomentProductEncoding d)) : Option (CertifiedMomentBlock d) := do
  let cs ← blocks.mapM (fun p => starContribution? p center)
  let ts := cs.flatMap (fun c => c.encoding.terms)
  let C := (cs.map (fun c => c.encoding.full.sqBound)).sum
  let g := (cs.map StarContribution.g).sum
  let b := (cs.map StarContribution.b).sum
  have hg : 0 ≤ g := by
    apply List.sum_nonneg
    intro q hq
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hq
    exact c.hg
  have hb : 0 ≤ b := by
    apply List.sum_nonneg
    intro q hq
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hq
    exact c.hb
  return certifyMomentTerms ts C (momentStarDiameterSq g b)
    (fun xs hx => by
      let x (i : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d xs i)).getD 0
      change (ts.map (fun t => (t.exact x)^2)).sum ≤ C
      have h (ls : List (StarContribution d center)) :
          ((ls.flatMap (fun c => c.encoding.terms)).map (fun t => (t.exact x)^2)).sum ≤
            (ls.map (fun c => c.encoding.full.sqBound)).sum := by
        induction ls with
        | nil => simp
        | cons c ls ih =>
          simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
          exact add_le_add ((c.encoding.energy_le x).trans (c.encoding.full.energy_le xs hx)) ih
      exact h cs)
    (fun xs ys hx hy => by
      let x (i : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d xs i)).getD 0
      let y (i : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d ys i)).getD 0
      let a := |momentNormalizedDot d xs ys center|
      have h (ls : List (StarContribution d center)) :
          ((ls.flatMap (fun c => c.encoding.terms)).map (fun t => (t.exact x-t.exact y)^2)).sum ≤
            starPolynomial (ls.map StarContribution.g).sum (ls.map StarContribution.b).sum a := by
        induction ls with
        | nil => simp [starPolynomial]
        | cons c ls ih =>
          simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
          have hc := c.bound xs ys hx hy
          change (c.encoding.terms.map (fun t => (t.exact x-t.exact y)^2)).sum ≤
            starPolynomial c.g c.b a at hc
          unfold starPolynomial at hc ih ⊢
          nlinarith only [hc,ih]
      exact (h cs).trans (momentStarDiameterSq_le g b a hg hb (abs_nonneg _)
        (momentNormalizedDot_spec d xs ys hx hy center).1))

/-- Select the joint star certificate only when it improves the ordinary
    product certificate. Non-star workloads retain their existing bounds. -/
def certifyMomentProducts (d : MomentFieldDomain)
    (blocks : List (MomentProductEncoding d)) : List (CertifiedMomentBlock d) :=
  let baseline := blocks.map MomentProductEncoding.certify
  let diameter := (baseline.map CertifiedMomentBlock.replacementSqBound).sum
  let centers := (blocks.find? (fun e => !e.full.fields.isEmpty)).map
    (fun e => e.full.fields) |>.getD []
  match centers.findSome? (fun i => makeStarMomentBlock? d i blocks) with
  | some joint => if joint.replacementSqBound < diameter then [joint] else baseline
  | none => baseline

end OpenDP
