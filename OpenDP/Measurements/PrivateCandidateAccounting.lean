module

public import OpenDP.Reporting

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

def selectionReverseCandidate (b : RenyiRepresentation) (L : Rat) :
    Option (RenyiCandidate b) :=
  let l := Numerics.toFloat (Numerics.roundUp L)
  let score := fun (beta eps : Float) => ((beta-1)*eps+l)/beta
  bestRenyiCandidate (searchRenyi b #[score]) score

/-- All rounding takes place after the rational cost is evaluated.
    Lm bounds log(mean), Lg bounds log(1/gamma), shape is 1+eta. -/
def selectionRenyiCost (Lm Lg shape a b e f : Rat) : Rat :=
  max 0 (e+Lm/(a-1)+shape*((b-1)*f+Lg)/b)

theorem selectionRenyiCost_sound (mean Lm Lg shape a b e f : Rat) (gammaInv : ℝ≥0∞)
    (hm : (mean : ℝ) ≤ Real.exp (Lm : ℝ))
    (hg : gammaInv ≤ ENNReal.ofReal (Real.exp (Lg : ℝ)))
    (hs : 0 ≤ shape) (ha : 1 < a) (hb : 1 < b) :
    ENNReal.ofReal (mean : ℝ) * gammaInv^((shape : ℝ)*((a : ℝ)-1)/(b : ℝ)) *
      (ENNReal.ofReal (Real.exp (((b : ℝ)-1)*(f : ℝ))))^((shape : ℝ)*((a : ℝ)-1)/(b : ℝ)) *
      ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(e : ℝ))) ≤
      ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(selectionRenyiCost Lm Lg shape a b e f : ℝ))) := by
  let t : ℝ := (shape : ℝ)*((a : ℝ)-1)/(b : ℝ)
  have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb' : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hs' : (0 : ℝ) ≤ (shape : ℝ) := by exact_mod_cast hs
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hs' (by linarith)) (by linarith)
  have hraw : (e : ℝ)+(Lm : ℝ)/((a : ℝ)-1)+
      (shape : ℝ)*(((b : ℝ)-1)*(f : ℝ)+(Lg : ℝ))/(b : ℝ) ≤
        (selectionRenyiCost Lm Lg shape a b e f : ℝ) := by
    exact_mod_cast (le_max_right (0 : Rat) (e+Lm/(a-1)+shape*((b-1)*f+Lg)/b))
  calc
    _ ≤ ENNReal.ofReal (Real.exp (Lm : ℝ)) *
        (ENNReal.ofReal (Real.exp (Lg : ℝ)))^t *
        (ENNReal.ofReal (Real.exp (((b : ℝ)-1)*(f : ℝ))))^t *
        ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(e : ℝ))) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hm)
        (ENNReal.rpow_le_rpow hg ht)) le_rfl) le_rfl
    _ = ENNReal.ofReal (Real.exp ((Lm : ℝ)+(Lg : ℝ)*t+
          (((b : ℝ)-1)*(f : ℝ))*t+((a : ℝ)-1)*(e : ℝ))) := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),← Real.exp_mul,← Real.exp_mul,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have he : (Lm : ℝ)+(Lg : ℝ)*t+(((b : ℝ)-1)*(f : ℝ))*t+((a : ℝ)-1)*(e : ℝ) =
          ((a : ℝ)-1)*((e : ℝ)+(Lm : ℝ)/((a : ℝ)-1)+
            (shape : ℝ)*(((b : ℝ)-1)*(f : ℝ)+(Lg : ℝ))/(b : ℝ)) := by
        dsimp [t]
        field_simp [ne_of_gt (sub_pos.mpr ha'),ne_of_gt (show (0 : ℝ) < (b : ℝ) by linarith)]
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_left hraw (by linarith)

open FloatLib.Floats.Formats.BinaryInterchange

/-- A missing coordinate or reverse witness must never become a finite
    cost. The chosen reverse sample is reused across the forward batch. -/
def selectionRenyiCurve (forward reverse : Curve) (Lm Lg shape : Rat) : Curve := fun xs =>
  let b : RenyiRepresentation := ⟨reverse,0,none⟩
  match forward xs, selectionReverseCandidate b Lg with
  | some fs, some c =>
    match Model.toRat? c.sample.orders[c.index.val], Model.toRat? c.sample.values[c.index.val] with
    | some beta, some f =>
      if 1 < beta then
        some (Vector.ofFn fun i =>
          match Model.toRat? xs[i.val], Model.toRat? fs[i.val] with
          | some a, some e => Numerics.roundUp (selectionRenyiCost Lm Lg shape a beta e f)
          | _,_ => Model.posInf FloatFormat.binary64)
      else none
    | _,_ => none
  | _,_ => none

/-- A single numerical evaluator for any selection theorem with a
    forward moment, a reverse moment and public distribution constants. -/
theorem selectionRenyiCurve_sound (forward reverse : Curve) (mean Lm Lg shape : Rat)
    (gammaInv : ℝ≥0∞) (p q : Law A) (P Q : Law B)
    (hP : P.IsProbability) (hQ : Q.IsProbability)
    (hm : (mean : ℝ) ≤ Real.exp (Lm : ℝ))
    (hgamma : gammaInv ≤ ENNReal.ofReal (Real.exp (Lg : ℝ)))
    (hs : 0 ≤ shape)
    (hbound : ∀ a b : ℝ, 1 < a → 1 < b → ∀ F R : ℝ≥0∞, R ≠ ∞ →
      (∑' z,p z^a*q z^(1-a)) ≤ F →
      (∑' z,q z^b*p z^(1-b)) ≤ R →
      (∑' z,P z^a*Q z^(1-a)) ≤ ENNReal.ofReal (mean : ℝ) *
        gammaInv^((shape : ℝ)*(a-1)/b)*R^((shape : ℝ)*(a-1)/b)*F)
    (hf : RenyiCoreHolds forward p q)
    (hr : RenyiCoreHolds reverse q p) :
    RenyiCoreHolds (selectionRenyiCurve forward reverse Lm Lg shape) P Q := by
  refine ⟨fun z => ⟨P.point_ne_top hP z,Q.point_ne_top hQ z⟩,?_⟩
  intro xs ys hy i a ha ha1
  let b : RenyiRepresentation := ⟨reverse,0,none⟩
  change (match forward xs, selectionReverseCandidate b Lg with
    | some fs, some c =>
      match Model.toRat? c.sample.orders[c.index.val], Model.toRat? c.sample.values[c.index.val] with
      | some beta, some f =>
        if 1 < beta then some (Vector.ofFn fun j : Fin xs.size =>
          match Model.toRat? xs[j.val], Model.toRat? fs[j.val] with
          | some a, some e => Numerics.roundUp (selectionRenyiCost Lm Lg shape a beta e f)
          | _,_ => Model.posInf FloatFormat.binary64)
        else none
      | _,_ => none
    | _,_ => none) = some ys at hy
  cases hfs : forward xs with
  | none => simp [hfs] at hy
  | some fs =>
    cases hcs : selectionReverseCandidate b Lg with
    | none => simp [hfs,hcs] at hy
    | some c =>
      cases hbeta : Model.toRat? c.sample.orders[c.index.val] with
      | none => simp [hfs,hcs,hbeta] at hy
      | some beta =>
        cases hfr : Model.toRat? c.sample.values[c.index.val] with
        | none => simp [hfs,hcs,hbeta,hfr] at hy
        | some f =>
          by_cases hb : 1 < beta
          · have hys : (Vector.ofFn fun j : Fin xs.size =>
                match Model.toRat? xs[j.val], Model.toRat? fs[j.val] with
                | some a, some e => Numerics.roundUp (selectionRenyiCost Lm Lg shape a beta e f)
                | _,_ => Model.posInf FloatFormat.binary64) = ys := by
              simpa [hfs,hcs,hbeta,hfr,hb] using hy
            have hyi : ys[i.val] = (match Model.toRat? fs[i.val] with
                | some e => Numerics.roundUp (selectionRenyiCost Lm Lg shape a beta e f)
                | none => Model.posInf FloatFormat.binary64) := by
              rw [← hys,Vector.getElem_ofFn,show Model.toRat? xs[i.val] = some a from ha]
              cases Model.toRat? fs[i.val] <;> rfl
            dsimp only
            rw [hyi]
            cases he : Model.toRat? fs[i.val] with
            | none =>
              refine ⟨Model.isNaN_posInf _,?_,?_⟩
              · rw [Model.toEReal_posInf _ (by decide)]
                exact le_top
              · intro g hg
                rw [Model.toEReal_posInf _ (by decide)] at hg
                simp at hg
            | some e =>
              let cost := selectionRenyiCost Lm Lg shape a beta e f
              refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),?_,?_⟩
              · exact (show (0 : EReal) ≤ ((cost : ℝ) : EReal) by
                  exact_mod_cast (le_max_left (0 : Rat) (e+Lm/(a-1)+shape*((beta-1)*f+Lg)/beta))).trans
                    (Numerics.roundUp_sound cost)
              · intro g hg
                have hcost : (cost : ℝ) ≤ g := by
                  exact_mod_cast (Numerics.roundUp_sound cost).trans hg
                have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
                have hb' : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hb
                have hF := (hf.2 xs fs hfs i a ha ha1).2.2 (e : ℝ)
                  (decode_epsilon _ _ he).le
                have hR := (hr.2 c.sample.orders c.sample.values c.sample.evaluated
                  c.index beta hbeta hb).2.2 (f : ℝ) (decode_epsilon _ _ hfr).le
                calc
                  _ ≤ ENNReal.ofReal (mean : ℝ)*gammaInv^((shape : ℝ)*((a : ℝ)-1)/(beta : ℝ)) *
                      (ENNReal.ofReal (Real.exp (((beta : ℝ)-1)*(f : ℝ))))^((shape : ℝ)*((a : ℝ)-1)/(beta : ℝ)) *
                      ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(e : ℝ))) :=
                    hbound _ _ ha' hb' _ _ ENNReal.ofReal_ne_top hF hR
                  _ ≤ _ := (selectionRenyiCost_sound mean Lm Lg shape a beta e f gammaInv
                    hm hgamma hs ha1 hb).trans
                      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
                        (mul_le_mul_of_nonneg_left hcost (by linarith))))
          · simp [hfs,hcs,hbeta,hfr,hb] at hy

end OpenDP
