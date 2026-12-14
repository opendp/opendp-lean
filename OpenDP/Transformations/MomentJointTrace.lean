module

public import OpenDP.Transformations.MomentTrace

@[expose] public section

namespace OpenDP

set_option warningAsError true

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

theorem radialTrace_exact (d : MomentFieldDomain) (i : Fin d.fields.size)
    (scale offset : Float) (hc : (decodeFloat offset).getD 0 =
      -(decodeFloat scale).getD 0 * (d.fields[i.val]'i.isLt).radius^2)
    (xs : Array FloatArray) (hx : Domain.member d xs) :
    (traceMomentCoordinate d i scale offset).exact
      (fun j => (decodeFloat (momentFieldCoordinate d xs j)).getD 0) =
      (decodeFloat scale).getD 0 * (d.fields[i.val]'i.isLt).radius^2 *
        (momentNormalizedDot d xs xs i-1) := by
  rw [traceMomentCoordinate_exact,hc]
  have h := (momentNormalizedDot_spec d xs xs hx hx i).2
  change ((momentFieldChoices d i).map (fun j =>
    (decodeFloat (momentFieldCoordinate d xs j)).getD 0 *
    (decodeFloat (momentFieldCoordinate d xs j)).getD 0)).sum = _ at h
  rw [momentFieldEnergy]
  simp only [pow_two]
  rw [h]
  ring

theorem radialPair_le (u v : Rat) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    u+v+(u-v)^2 ≤ 2 := by
  rcases le_total u v with h | h
  · have hd : 0 ≤ v-u := sub_nonneg.mpr h
    have hd' : 0 ≤ 1-(v-u) := by linarith only [hu.1,hv.2]
    nlinarith only [mul_nonneg hd hd',hv.2]
  · have hd : 0 ≤ u-v := sub_nonneg.mpr h
    have hd' : 0 ≤ 1-(u-v) := by linarith only [hv.1,hu.2]
    nlinarith only [mul_nonneg hd hd',hu.2]

theorem momentProduct_abs_le_one {I : Type} (fs : List I) (v : I → Rat)
    (hv : ∀ i, |v i| ≤ 1) : |(fs.map v).prod| ≤ 1 := by
  induction fs with
  | nil => simp
  | cons i fs ih =>
    rw [List.map_cons,List.prod_cons,abs_mul]
    simpa using mul_le_mul (hv i) ih (abs_nonneg _) (by decide : (0 : Rat) ≤ 1)

/-- Allocate the radial slack of one product to a scalar deficit of
    any participating field. The original angular polynomial remains
    valid, including when several such allocations share a joint star
    or two-field certificate. All actual coefficients are exact rationals. -/
def makeAngularTraceBlock? (e : MomentProductEncoding d) (i : Fin d.fields.size)
    (scale offset : Float) : Option (AngularMomentBlock d) :=
  if hi : i ∈ e.full.fields then
    if !(decodeFloat scale).isSome || !(decodeFloat offset).isSome then none else
      let B := (d.fields[i.val]'i.isLt).radius^2
      let s := (decodeFloat scale).getD 0
      let C := e.full.sqBound
      if hc : (decodeFloat offset).getD 0 = -s*B then
        if hs : (s*B)^2 ≤ C then
          let tr := traceMomentCoordinate d i scale offset
          let ts := e.terms.map MomentCoordinate.term ++ [tr]
          let xval (xs : Array FloatArray) (j : MomentFieldIndex d) :=
            (decodeFloat (momentFieldCoordinate d xs j)).getD 0
          let u (xs : Array FloatArray) := momentNormalizedDot d xs xs i
          have hu (xs : Array FloatArray) (hx : Domain.member d xs) :
              0 ≤ u xs ∧ u xs ≤ 1 :=
            ⟨momentNormalizedDot_self_nonneg d xs i,
              (le_abs_self _).trans (momentNormalizedDot_spec d xs xs hx hx i).1⟩
          have htrace (xs : Array FloatArray) (hx : Domain.member d xs) :
              tr.exact (xval xs) = s*B*(u xs-1) :=
            radialTrace_exact d i scale offset hc xs hx
          have hC : 0 ≤ C := momentBlockSq_nonneg e.full
          have hnorm (xs : Array FloatArray) (hx : Domain.member d xs) :
              (ts.map (fun t => (t.exact (xval xs))^2)).sum ≤ C := by
            unfold ts
            simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,
              MomentCoordinate.exact,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
            rw [htrace xs hx]
            have he := (e.energy_le (xval xs)).trans (productEnergy_radial_le e.full i hi xs hx)
            change _ ≤ C*u xs at he
            have ht := mul_le_mul_of_nonneg_right hs (sq_nonneg (u xs-1))
            have h := hu xs hx
            have hrad : u xs+(u xs-1)^2 ≤ 1 := by
              nlinarith only [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
            have hr := mul_le_mul_of_nonneg_left hrad hC
            nlinarith only [he,ht,hr]
          have hpair (xs ys : Array FloatArray) (hx : Domain.member d xs) (hy : Domain.member d ys) :
              (ts.map (fun t => (t.exact (xval xs)-t.exact (xval ys))^2)).sum ≤
                2*C-2*C*(e.full.fields.map (momentNormalizedDot d xs ys)).prod := by
            let x := xval xs
            let y := xval ys
            have expand (ls : List (MomentTerm (MomentFieldIndex d))) :
                (ls.map (fun t => (t.exact x-t.exact y)^2)).sum =
                  (ls.map (fun t => (t.exact x)^2)).sum+(ls.map (fun t => (t.exact y)^2)).sum-
                  2*(ls.map (fun t => t.exact x*t.exact y)).sum := by
              induction ls with
              | nil => simp
              | cons t ls ih =>
                simp only [List.map_cons,List.sum_cons,ih]
                ring
            have he := e.replacement_energy_le x y
            rw [expand e.full.terms] at he
            have hx' := productEnergy_radial_le e.full i hi xs hx
            have hy' := productEnergy_radial_le e.full i hi ys hy
            change (e.full.terms.map (fun t => (t.exact x)^2)).sum ≤ C*u xs at hx'
            change (e.full.terms.map (fun t => (t.exact y)^2)).sum ≤ C*u ys at hy'
            have hin := e.full.inner_normalized xs ys hx hy
            change (e.full.terms.map (fun t => t.exact x*t.exact y)).sum = _ at hin
            rw [hin] at he
            unfold ts
            simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,
              MomentCoordinate.exact,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
            rw [htrace xs hx,htrace ys hy]
            have ht := mul_le_mul_of_nonneg_right hs (sq_nonneg (u xs-u ys))
            have hr := mul_le_mul_of_nonneg_left (radialPair_le _ _ (hu xs hx) (hu ys hy)) hC
            nlinarith only [he,hx',hy',ht,hr]
          let block : CertifiedMomentBlock d :=
            ⟨ts,C,e.full.replacementSqBound,hnorm,fun xs ys hx hy => by
              have h := hpair xs ys hx hy
              unfold MomentProductBlock.replacementSqBound
              have hn : e.full.fields ≠ [] := by
                intro hz
                rw [hz] at hi
                simp at hi
              rw [ite_eq_right hn]
              split
              next hp =>
                have hp' := e.full.inner_nonnegative xs ys hx hy hp
                rw [e.full.inner_normalized xs ys hx hy] at hp'
                change 0 ≤ C*(e.full.fields.map (momentNormalizedDot d xs ys)).prod at hp'
                linarith only [h,hp']
              next _ =>
                have hp := momentProduct_abs_le_one e.full.fields (momentNormalizedDot d xs ys)
                  (fun j => (momentNormalizedDot_spec d xs ys hx hy j).1)
                have hl := (abs_le.mp hp).1
                have hprod := mul_le_mul_of_nonneg_left hl hC
                linarith only [h,hprod]⟩
          some ⟨e.full,block,hpair⟩
        else none
      else none
  else none

end OpenDP
