module

public import OpenDP.Transformations.CompactGram
public import OpenDP.Transformations.MomentQuadratic

@[expose] public section

namespace OpenDP

set_option warningAsError true

def momentFieldEnergy (d : MomentFieldDomain) (i : Fin d.fields.size)
    (x : MomentFieldIndex d → Rat) : Rat :=
  ((momentFieldChoices d i).map (fun j => (x j)^2)).sum

theorem momentFieldEnergy_bounds (d : MomentFieldDomain) (i : Fin d.fields.size)
    (xs : Array FloatArray) (hx : Domain.member d xs) :
    0 ≤ momentFieldEnergy d i (fun j => (decodeFloat (momentFieldCoordinate d xs j)).getD 0) ∧
    momentFieldEnergy d i (fun j => (decodeFloat (momentFieldCoordinate d xs j)).getD 0) ≤
      (d.fields[i.val]'i.isLt).radius^2 := by
  constructor
  · unfold momentFieldEnergy
    apply List.sum_nonneg
    intro q hq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
    exact sq_nonneg _
  · unfold momentFieldEnergy
    rw [momentFieldChoices,List.map_ofFn]
    exact (hx.2 i).2.2.2.1

/-- The row's inner product in a prefix tensor is the product of its
    constituent field inner products. No prefix tensor is materialized. -/
def momentPrefixInner (d : MomentFieldDomain) (fs : List (Fin d.fields.size))
    (x y : MomentFieldIndex d → Rat) : Rat :=
  (fs.map (fun i => ((momentFieldChoices d i).map (fun j => x j*y j)).sum)).prod

def momentPrefixBound (d : MomentFieldDomain) (fs : List (Fin d.fields.size)) : Rat :=
  (fs.map (fun i => (d.fields[i.val]'i.isLt).radius^2)).prod

theorem momentPrefixInner_self (d : MomentFieldDomain) (fs : List (Fin d.fields.size))
    (xs : Array FloatArray) (hx : Domain.member d xs) :
    let x (j : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d xs j)).getD 0
    0 ≤ momentPrefixInner d fs x x ∧ momentPrefixInner d fs x x ≤ momentPrefixBound d fs := by
  dsimp only
  let x (j : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d xs j)).getD 0
  have hfield (i : Fin d.fields.size) := momentFieldEnergy_bounds d i xs hx
  have h (i : Fin d.fields.size) :
      ((momentFieldChoices d i).map (fun j => x j*x j)).sum = momentFieldEnergy d i x := by
    unfold momentFieldEnergy
    simp only [pow_two]
  change 0 ≤ (fs.map (fun i => ((momentFieldChoices d i).map (fun j => x j*x j)).sum)).prod ∧
    (fs.map (fun i => ((momentFieldChoices d i).map (fun j => x j*x j)).sum)).prod ≤ momentPrefixBound d fs
  simp_rw [h]
  unfold momentPrefixBound
  constructor
  · apply List.prod_nonneg
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact (hfield i).1
  · exact momentProduct_le fs (fun i => momentFieldEnergy d i x)
      (fun i => (d.fields[i.val]'i.isLt).radius^2)
      (fun i _ => (hfield i).1) (fun i _ => (hfield i).2)

theorem momentPrefixInner_nonneg (d : MomentFieldDomain) (fs : List (Fin d.fields.size))
    (hn : ∀ i ∈ fs, (d.fields[i.val]'i.isLt).nonnegative = true)
    (xs ys : Array FloatArray) (hx : Domain.member d xs) (hy : Domain.member d ys) :
    0 ≤ momentPrefixInner d fs
      (fun j => (decodeFloat (momentFieldCoordinate d xs j)).getD 0)
      (fun j => (decodeFloat (momentFieldCoordinate d ys j)).getD 0) := by
  unfold momentPrefixInner
  apply List.prod_nonneg
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  rw [momentFieldChoices,List.map_ofFn]
  apply List.sum_nonneg
  intro q hq
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
  exact mul_nonneg ((hx.2 i).2.2.2.2 (hn i hi) j)
    ((hy.2 i).2.2.2.2 (hn i hi) j)

/-- A weighted or partitioned trace uses exactly the same prefix factors
    as the corresponding compact Gram. -/
def prefixedTraceCoordinate (d : MomentFieldDomain) (i : Fin d.fields.size)
    (scale offset : Float) (ps : List (MomentFieldIndex d)) :
    MomentCoordinate (MomentFieldIndex d) :=
  MomentCoordinate.sum (⟨offset,ps⟩ ::
    (momentFieldChoices d i).map (fun j => gramTerm scale j j ps))

theorem prefixedTraceCoordinate_exact (d : MomentFieldDomain) (i : Fin d.fields.size)
    (scale offset : Float) (ps : List (MomentFieldIndex d)) (x : MomentFieldIndex d → Rat) :
    (prefixedTraceCoordinate d i scale offset ps).exact x =
      ((decodeFloat offset).getD 0 + (decodeFloat scale).getD 0 * momentFieldEnergy d i x) *
        (ps.map x).prod := by
  unfold prefixedTraceCoordinate
  rw [MomentCoordinate.sum_exact]
  simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,gramTerm_exact]
  have h (j : MomentFieldIndex d) :
      (decodeFloat scale).getD 0 * (ps.map x).prod * x j * x j =
        ((decodeFloat scale).getD 0 * (ps.map x).prod) * (x j)^2 := by ring
  simp_rw [h]
  rw [List.sum_map_mul_left]
  unfold MomentTerm.exact momentFieldEnergy
  rw [momentFold_product]
  ring

def prefixedTraceCoordinates (d : MomentFieldDomain) (i : Fin d.fields.size)
    (scale offset : Float) (fs : List (Fin d.fields.size)) :
    List (MomentCoordinate (MomentFieldIndex d)) :=
  (momentProductIndices (fs.map (momentFieldChoices d))).map
    (prefixedTraceCoordinate d i scale offset)

theorem prefixedTrace_inner_eq (d : MomentFieldDomain) (i : Fin d.fields.size)
    (scale offset : Float) (fs : List (Fin d.fields.size)) (x y : MomentFieldIndex d → Rat) :
    ((prefixedTraceCoordinates d i scale offset fs).map (fun t => t.exact x*t.exact y)).sum =
      ((decodeFloat offset).getD 0 + (decodeFloat scale).getD 0 * momentFieldEnergy d i x) *
      ((decodeFloat offset).getD 0 + (decodeFloat scale).getD 0 * momentFieldEnergy d i y) *
      momentPrefixInner d fs x y := by
  let a := (decodeFloat offset).getD 0 + (decodeFloat scale).getD 0 * momentFieldEnergy d i x
  let b := (decodeFloat offset).getD 0 + (decodeFloat scale).getD 0 * momentFieldEnergy d i y
  have hprod (ps : List (MomentFieldIndex d)) :
      (ps.map x).prod * (ps.map y).prod = (ps.map (fun j => x j*y j)).prod := by
    induction ps with
    | nil => simp
    | cons j ps ih =>
      simp only [List.map_cons,List.prod_cons,← ih]
      ring
  have h (ps : List (MomentFieldIndex d)) :
      (prefixedTraceCoordinate d i scale offset ps).exact x *
        (prefixedTraceCoordinate d i scale offset ps).exact y =
      (a*b)*(ps.map (fun j => x j*y j)).prod := by
    rw [prefixedTraceCoordinate_exact,prefixedTraceCoordinate_exact,← hprod]
    dsimp [a,b]
    ring
  unfold prefixedTraceCoordinates momentPrefixInner
  simp only [List.map_map,Function.comp_def,h]
  rw [List.sum_map_mul_left,momentProductIndices_sum,List.map_map]
  rfl

theorem prefixedTrace_energy_eq (d : MomentFieldDomain) (i : Fin d.fields.size)
    (scale offset : Float) (fs : List (Fin d.fields.size)) (x : MomentFieldIndex d → Rat) :
    ((prefixedTraceCoordinates d i scale offset fs).map (fun t => (t.exact x)^2)).sum =
      ((decodeFloat offset).getD 0 + (decodeFloat scale).getD 0 * momentFieldEnergy d i x)^2 *
      momentPrefixInner d fs x x := by
  simpa only [pow_two] using prefixedTrace_inner_eq d i scale offset fs x x

theorem momentNormalizedDot_self_nonneg (d : MomentFieldDomain) (xs : Array FloatArray)
    (i : Fin d.fields.size) : 0 ≤ momentNormalizedDot d xs xs i := by
  unfold momentNormalizedDot momentFieldDot
  apply div_nonneg _ (sq_nonneg _)
  apply List.sum_nonneg
  intro q hq
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
  exact mul_self_nonneg _

theorem momentProduct_le_member {I : Type} (fs : List I) (v : I → Rat)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (i : I) (hi : i ∈ fs) :
    (fs.map v).prod ≤ v i := by
  induction fs with
  | nil => simp at hi
  | cons j fs ih =>
    simp only [List.map_cons,List.prod_cons]
    have h0 : 0 ≤ (fs.map v).prod := by
      apply List.prod_nonneg
      intro q hq
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hq
      exact (hv k).1
    rcases List.mem_cons.mp hi with rfl | hi
    · have h1 : (fs.map v).prod ≤ 1 := by
        simpa using momentProduct_le fs v (fun _ => 1)
          (fun k _ => (hv k).1) (fun k _ => (hv k).2)
      simpa using mul_le_mul_of_nonneg_left h1 (hv i).1
    · exact (mul_le_mul_of_nonneg_right (hv j).2 h0).trans (by simpa using ih hi)

theorem productEnergy_radial_le (p : MomentProductBlock d)
    (i : Fin d.fields.size) (hi : i ∈ p.fields) (xs : Array FloatArray) (hx : Domain.member d xs) :
    (p.terms.map (fun t => (t.exact
      (fun j => (decodeFloat (momentFieldCoordinate d xs j)).getD 0))^2)).sum ≤
      p.sqBound * momentNormalizedDot d xs xs i := by
  have he := p.inner_normalized xs xs hx hx
  have hv (j : Fin d.fields.size) :
      0 ≤ momentNormalizedDot d xs xs j ∧ momentNormalizedDot d xs xs j ≤ 1 :=
    ⟨momentNormalizedDot_self_nonneg d xs j,
      (le_abs_self _).trans (momentNormalizedDot_spec d xs xs hx hx j).1⟩
  have h := mul_le_mul_of_nonneg_left
    (momentProduct_le_member p.fields (momentNormalizedDot d xs xs) hv i hi) (momentBlockSq_nonneg p)
  simpa only [pow_two] using he.trans_le h

theorem momentProduct_abs_le_one {I : Type} (fs : List I) (v : I → Rat)
    (hv : ∀ i, |v i| ≤ 1) : |(fs.map v).prod| ≤ 1 := by
  induction fs with
  | nil => simp
  | cons i fs ih =>
    rw [List.map_cons,List.prod_cons,abs_mul]
    simpa using mul_le_mul (hv i) ih (abs_nonneg _) (by decide : (0 : Rat) ≤ 1)


theorem momentFieldEnergy_normalized (d : MomentFieldDomain) (i : Fin d.fields.size)
    (xs : Array FloatArray) (hx : Domain.member d xs) :
    momentFieldEnergy d i (fun j => (decodeFloat (momentFieldCoordinate d xs j)).getD 0) =
      (d.fields[i.val]'i.isLt).radius^2 * momentNormalizedDot d xs xs i := by
  simpa only [momentFieldEnergy,momentFieldDot,pow_two] using
    (momentNormalizedDot_spec d xs xs hx hx i).2

theorem prefixedProduct_energy_eq (e : MomentProductEncoding d)
    (fs tail : List (Fin d.fields.size)) (hp : e.full.fields = fs++tail)
    (x : MomentFieldIndex d → Rat) :
    (e.full.terms.map (fun t => (t.exact x)^2)).sum =
      momentPrefixInner d fs x x *
        ((⟨e.full.scale,tail⟩ : MomentProductBlock d).terms.map (fun t => (t.exact x)^2)).sum := by
  simp only [pow_two,MomentProductBlock.inner_eq,hp,List.map_append,List.prod_append,
    momentPrefixInner]
  ring

theorem momentDifferenceEnergy_eq {T : Type} (ts : List T) (x y : T → Rat) :
    (ts.map (fun t => (x t-y t)^2)).sum =
      (ts.map (fun t => (x t)^2)).sum + (ts.map (fun t => (y t)^2)).sum -
      2*(ts.map (fun t => x t*y t)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

/-- Nonnegative prefix factors, including the empty prefix, multiply
    both the product and its deficit. Their combined energy retains
    the original bound and the deficit inner product is nonnegative,
    so the original angular polynomial remains valid. -/
def makeAngularTraceBlock? (e : MomentProductEncoding d) (i : Fin d.fields.size)
    (scale offset : Float) (fs : List (Fin d.fields.size) := []) :
    Option (AngularMomentBlock d) :=
  let tail := e.full.fields.drop fs.length
  if hp : e.full.fields = fs++tail then
    if hi : i ∈ tail then
      if hn : ∀ j ∈ fs, (d.fields[j.val]'j.isLt).nonnegative = true then
        if !(decodeFloat scale).isSome || !(decodeFloat offset).isSome ||
            !(decodeFloat e.full.scale).isSome then none
        else
          let p : MomentProductBlock d := ⟨e.full.scale,tail⟩
          let B := (d.fields[i.val]'i.isLt).radius^2
          let s := (decodeFloat scale).getD 0
          let C := e.full.sqBound
          let G := p.sqBound
          let P := momentPrefixBound d fs
          if hc : (decodeFloat offset).getD 0 = -s*B then
            if hs : (s*B)^2 ≤ G then
              let tr := prefixedTraceCoordinates d i scale offset fs
              let ts := e.terms.map MomentCoordinate.term ++ tr
              let xval (xs : Array FloatArray) (j : MomentFieldIndex d) :=
                (decodeFloat (momentFieldCoordinate d xs j)).getD 0
              let u (xs : Array FloatArray) := momentNormalizedDot d xs xs i
              let fullEnergy (xs : Array FloatArray) :=
                (e.full.terms.map (fun t => (t.exact (xval xs))^2)).sum
              let traceEnergy (xs : Array FloatArray) :=
                (tr.map (fun t => (t.exact (xval xs))^2)).sum
              have hC : 0 ≤ C := momentBlockSq_nonneg e.full
              have hG : 0 ≤ G := momentBlockSq_nonneg p
              have hCP : C = P*G := by
                dsimp [C,P,G,p,MomentProductBlock.sqBound,momentPrefixBound]
                rw [hp,List.map_append,List.prod_append]
                ring
              have hu (xs : Array FloatArray) (hx : Domain.member d xs) :
                  0 ≤ u xs ∧ u xs ≤ 1 :=
                ⟨momentNormalizedDot_self_nonneg d xs i,
                  (le_abs_self _).trans (momentNormalizedDot_spec d xs xs hx hx i).1⟩
              have hval (xs : Array FloatArray) (hx : Domain.member d xs) :
                  (decodeFloat offset).getD 0+s*momentFieldEnergy d i (xval xs) =
                    s*B*(u xs-1) := by
                rw [hc,momentFieldEnergy_normalized d i xs hx]
                change -s*B+s*(B*u xs) = _
                ring
              have hbound (xs : Array FloatArray) (hx : Domain.member d xs) :
                  fullEnergy xs+traceEnergy xs ≤ C := by
                let a := momentPrefixInner d fs (xval xs) (xval xs)
                have ha : 0 ≤ a ∧ a ≤ P := momentPrefixInner_self d fs xs hx
                have he := productEnergy_radial_le p i hi xs hx
                change (p.terms.map (fun t => (t.exact (xval xs))^2)).sum ≤ G*u xs at he
                have h1 := mul_le_mul_of_nonneg_left he ha.1
                have h2 := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hs (sq_nonneg (u xs-1))) ha.1
                have hrad : u xs+(u xs-1)^2 ≤ 1 := by
                  nlinarith only [mul_nonneg (hu xs hx).1 (sub_nonneg.mpr (hu xs hx).2)]
                have h3 := mul_le_mul_of_nonneg_left hrad (mul_nonneg ha.1 hG)
                have h4 := mul_le_mul_of_nonneg_right ha.2 hG
                unfold fullEnergy traceEnergy tr
                rw [prefixedProduct_energy_eq e fs tail hp,prefixedTrace_energy_eq]
                change a*(p.terms.map (fun t => (t.exact (xval xs))^2)).sum +
                  ((decodeFloat offset).getD 0+s*momentFieldEnergy d i (xval xs))^2*a ≤ C
                rw [hval xs hx]
                nlinarith only [h1,h2,h3,h4,hCP]
              have hnorm (xs : Array FloatArray) (hx : Domain.member d xs) :
                  (ts.map (fun t => (t.exact (xval xs))^2)).sum ≤ C := by
                unfold ts
                simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,
                  MomentCoordinate.exact]
                exact (add_le_add (e.energy_le _) (le_refl (traceEnergy xs))).trans (hbound xs hx)
              have hpair (xs ys : Array FloatArray) (hx : Domain.member d xs) (hy : Domain.member d ys) :
                  (ts.map (fun t => (t.exact (xval xs)-t.exact (xval ys))^2)).sum ≤
                    2*C-2*C*(e.full.fields.map (momentNormalizedDot d xs ys)).prod := by
                let x := xval xs
                let y := xval ys
                have ht : 0 ≤ (tr.map (fun t => t.exact x*t.exact y)).sum := by
                  unfold tr
                  rw [prefixedTrace_inner_eq]
                  change 0 ≤ ((decodeFloat offset).getD 0+s*momentFieldEnergy d i (xval xs))*
                    ((decodeFloat offset).getD 0+s*momentFieldEnergy d i (xval ys))*
                    momentPrefixInner d fs x y
                  rw [hval xs hx,hval ys hy]
                  have h := mul_nonneg (sub_nonneg.mpr (hu xs hx).2)
                    (sub_nonneg.mpr (hu ys hy).2)
                  have h' := mul_nonneg (sq_nonneg (s*B)) h
                  have hh : 0 ≤ (s*B*(u xs-1))*(s*B*(u ys-1)) := by
                    nlinarith only [h']
                  exact mul_nonneg hh (momentPrefixInner_nonneg d fs hn xs ys hx hy)
                have h1 := e.replacement_energy_le x y
                rw [momentDifferenceEnergy_eq e.full.terms (fun t => t.exact x) (fun t => t.exact y)] at h1
                have hin := e.full.inner_normalized xs ys hx hy
                change (e.full.terms.map (fun t => t.exact x*t.exact y)).sum =
                  C*(e.full.fields.map (momentNormalizedDot d xs ys)).prod at hin
                rw [hin] at h1
                have h2 := momentDifferenceEnergy_eq tr (fun t => t.exact x) (fun t => t.exact y)
                change _ = traceEnergy xs+traceEnergy ys-2*(tr.map (fun t => t.exact x*t.exact y)).sum at h2
                change _ ≤ fullEnergy xs+fullEnergy ys-
                  2*(C*(e.full.fields.map (momentNormalizedDot d xs ys)).prod) at h1
                unfold ts
                simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,
                  MomentCoordinate.exact]
                linarith only [h1,h2,ht,hbound xs hx,hbound ys hy]
              let block : CertifiedMomentBlock d :=
                ⟨ts,C,e.full.replacementSqBound,hnorm,(fun xs ys hx hy => by
                  have h := hpair xs ys hx hy
                  unfold MomentProductBlock.replacementSqBound
                  have hne : e.full.fields ≠ [] := by
                    intro hz
                    simp [tail,hz] at hi
                  rw [ite_eq_right hne]
                  split
                  next hp =>
                    have hp' := e.full.inner_nonnegative xs ys hx hy hp
                    rw [e.full.inner_normalized xs ys hx hy] at hp'
                    change 0 ≤ C*(e.full.fields.map (momentNormalizedDot d xs ys)).prod at hp'
                    linarith only [h,hp']
                  next _ =>
                    have hp := momentProduct_abs_le_one e.full.fields (momentNormalizedDot d xs ys)
                      (fun j => (momentNormalizedDot_spec d xs ys hx hy j).1)
                    have hprod := mul_le_mul_of_nonneg_left (abs_le.mp hp).1 hC
                    linarith only [h,hprod]),MomentProgram.scalar _⟩
              some ⟨e.full,block,hpair⟩
            else none
          else none
      else none
    else none
  else none

end OpenDP
