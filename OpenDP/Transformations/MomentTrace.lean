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

/-- The additional scalar is an affine function of the Gram trace.
    The constant is per row; at fixed size it is public. -/
def traceMomentCoordinate (d : MomentFieldDomain) (i : Fin d.fields.size)
    (scale offset : Float) : MomentCoordinate (MomentFieldIndex d) :=
  MomentCoordinate.sum (⟨offset,[]⟩ ::
    (momentFieldChoices d i).map (fun j => ⟨scale,[j,j]⟩))

theorem traceMomentCoordinate_exact (d : MomentFieldDomain) (i : Fin d.fields.size)
    (scale offset : Float) (x : MomentFieldIndex d → Rat) :
    (traceMomentCoordinate d i scale offset).exact x =
      (decodeFloat offset).getD 0 + (decodeFloat scale).getD 0 * momentFieldEnergy d i x := by
  unfold traceMomentCoordinate
  rw [MomentCoordinate.sum_exact]
  simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,MomentTerm.exact,List.foldl_nil]
  unfold momentFieldEnergy
  rw [← List.sum_map_mul_left]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  simp only [List.foldl_cons,List.foldl_nil]
  ring

private theorem gram_energy_eq (p : MomentProductBlock d) (i : Fin d.fields.size)
    (hp : p.fields = [i,i]) (x : MomentFieldIndex d → Rat) :
    (p.terms.map (fun t => (t.exact x)^2)).sum =
      ((decodeFloat p.scale).getD 0)^2 * (momentFieldEnergy d i x)^2 := by
  have h := p.inner_eq x x
  rw [hp] at h
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h
  unfold momentFieldEnergy
  simpa only [pow_two] using h

private theorem gram_replacement_radial_le (p : MomentProductBlock d) (i : Fin d.fields.size)
    (hp : p.fields = [i,i]) (x y : MomentFieldIndex d → Rat) :
    (p.terms.map (fun t => (t.exact x-t.exact y)^2)).sum ≤
      ((decodeFloat p.scale).getD 0)^2 *
        ((momentFieldEnergy d i x)^2+(momentFieldEnergy d i y)^2) := by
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
  rw [h,gram_energy_eq p i hp x,gram_energy_eq p i hp y,p.inner_eq,hp]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  have hn := mul_nonneg (sq_nonneg ((decodeFloat p.scale).getD 0))
    (mul_self_nonneg (((momentFieldChoices d i).map (fun j => x j*y j)).sum))
  linarith only [hn]

/-- The exact deficit offset uses the radial slack of the Gram. For
    other public offsets use the ordinary absolute magnitude bound. -/
def traceGramNormSq (g s c B : Rat) : Rat :=
  if c = -s*B then g*B^2 else g*B^2+(|c|+|s| * B)^2

theorem traceGramNormSq_le (g s c B u : Rat) (hg : 0 ≤ g) (hs : s^2 ≤ g)
    (hu : 0 ≤ u) (huB : u ≤ B) :
    g*u^2+(c+s*u)^2 ≤ traceGramNormSq g s c B := by
  unfold traceGramNormSq
  split
  next h =>
    rw [h]
    have h1 : u^2+(u-B)^2 ≤ B^2 := by
      nlinarith only [mul_nonneg hu (sub_nonneg.mpr huB)]
    have h2 := mul_le_mul_of_nonneg_right hs (sq_nonneg (u-B))
    have h3 := mul_le_mul_of_nonneg_left h1 hg
    nlinarith only [h2,h3]
  next _ =>
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huB 2) hg
    have h2 : |c+s*u| ≤ |c|+|s| * B := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg hu]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left huB (abs_nonneg s))
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at h3
    linarith only [h1,h3]

theorem traceGramReplacementSq_le (g s B u v : Rat) (hg : 0 ≤ g) (hs : s^2 ≤ g)
    (hu : 0 ≤ u) (huB : u ≤ B) (hv : 0 ≤ v) (hvB : v ≤ B) :
    g*(u^2+v^2)+s^2*(u-v)^2 ≤ 2*g*B^2 := by
  have h : u^2+v^2+(u-v)^2 ≤ 2*B^2 := by
    rcases le_total u v with huv | hvu
    · have h1 := mul_nonneg hu (sub_nonneg.mpr huv)
      have h2 := pow_le_pow_left₀ hv hvB 2
      nlinarith only [h1,h2]
    · have h1 := mul_nonneg hv (sub_nonneg.mpr hvu)
      have h2 := pow_le_pow_left₀ hu huB 2
      nlinarith only [h1,h2]
  have h1 := mul_le_mul_of_nonneg_right hs (sq_nonneg (u-v))
  have h2 := mul_le_mul_of_nonneg_left h hg
  nlinarith only [h1,h2]

/-- Append one scalar trace-precision coordinate without increasing the
    ideal replacement bound of a Gram. The normalized deficit also
    preserves its addition bound. Full and compact Gram encodings share
    this proof. All coefficients are the actual decoded binary64 values. -/
def makeTraceGramBlock? (d : MomentFieldDomain) (i : Fin d.fields.size)
    (e : MomentProductEncoding d) (scale offset : Float) : Option (CertifiedMomentBlock d) :=
  if hp : e.full.fields = [i,i] then
    if !(decodeFloat scale).isSome || !(decodeFloat offset).isSome ||
        !(decodeFloat e.full.scale).isSome then none
    else
      let g := ((decodeFloat e.full.scale).getD 0)^2
      let s := (decodeFloat scale).getD 0
      let c := (decodeFloat offset).getD 0
      let B := (d.fields[i.val]'i.isLt).radius^2
      if hs : s^2 ≤ g then
        let trace := traceMomentCoordinate d i scale offset
        some ⟨e.terms.map MomentCoordinate.term ++ [trace],
          traceGramNormSq g s c B,2*g*B^2,
          (fun xs hx => by
            let x (j : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d xs j)).getD 0
            let u := momentFieldEnergy d i x
            have hu : 0 ≤ u ∧ u ≤ B := momentFieldEnergy_bounds d i xs hx
            have he := (e.energy_le x).trans_eq (gram_energy_eq e.full i hp x)
            change (((e.terms.map MomentCoordinate.term ++ [trace]).map (fun t => (t.exact x)^2)).sum) ≤ _
            simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,
              MomentCoordinate.exact,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
            have ht : trace.exact x = c+s*u := traceMomentCoordinate_exact d i scale offset x
            rw [ht]
            change (e.terms.map (fun t => (t.exact x)^2)).sum ≤ g*u^2 at he
            exact (add_le_add he (le_refl ((c+s*u)^2))).trans
              (traceGramNormSq_le g s c B u (sq_nonneg _) hs hu.1 hu.2)),
          (fun xs ys hx hy => by
            let x (j : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d xs j)).getD 0
            let y (j : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d ys j)).getD 0
            let u := momentFieldEnergy d i x
            let v := momentFieldEnergy d i y
            have hu : 0 ≤ u ∧ u ≤ B := momentFieldEnergy_bounds d i xs hx
            have hv : 0 ≤ v ∧ v ≤ B := momentFieldEnergy_bounds d i ys hy
            have he := (e.replacement_energy_le x y).trans (gram_replacement_radial_le e.full i hp x y)
            change (((e.terms.map MomentCoordinate.term ++ [trace]).map
              (fun t => (t.exact x-t.exact y)^2)).sum) ≤ _
            simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,
              MomentCoordinate.exact,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
            have htx : trace.exact x = c+s*u := traceMomentCoordinate_exact d i scale offset x
            have hty : trace.exact y = c+s*v := traceMomentCoordinate_exact d i scale offset y
            rw [htx,hty]
            have h := traceGramReplacementSq_le g s B u v (sq_nonneg _) hs hu.1 hu.2 hv.1 hv.2
            change (e.terms.map (fun t => (t.exact x-t.exact y)^2)).sum +
              (c+s*u-(c+s*v))^2 ≤ _
            rw [show (c+s*u-(c+s*v))^2 = s^2*(u-v)^2 by ring]
            change (e.terms.map (fun t => (t.exact x-t.exact y)^2)).sum ≤ g*(u^2+v^2) at he
            exact (add_le_add he (le_refl (s^2*(u-v)^2))).trans h)⟩
      else none
  else none

end OpenDP
