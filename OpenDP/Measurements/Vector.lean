module

public import OpenDP.Measurements.Laplace
public import OpenDP.Measurements.Gaussian
public import OpenDP.Samplers.Bulk

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Independent coordinate sampling, preserving the order and length. -/
abbrev vectorNoise (p : Int → Sampler Int) : List Int → Sampler (List Int) :=
  Sampler.traverse p

theorem vectorNoise_normalized (p : Int → Sampler Int) (hp : ∀ x, (p x).Normalized)
    (x : List Int) : (vectorNoise p x).Normalized := by
  induction x with
  | nil => exact Sampler.pure_normalized _
  | cons a xs ih => exact Sampler.map_normalized _ _ (Sampler.pair_normalized _ _ (hp a) ih)

private theorem vectorNoise_nil_output (p : Int → Sampler Int) (x : Int) (xs : List Int) :
    (vectorNoise p (x::xs)).law [] = 0 := by
  simp only [vectorNoise,Sampler.traverse,Sampler.map,Sampler.law_bind,Sampler.law_pure]
  simp

private theorem vectorNoise_cons_output (p : Int → Sampler Int) (x : Int) (xs : List Int)
    (z : Int) (zs : List Int) :
    (vectorNoise p (x::xs)).law (z::zs) = (p x).law z * (vectorNoise p xs).law zs := by
  simp only [vectorNoise,Sampler.traverse,Sampler.map,Sampler.law_bind]
  rw [tsum_eq_single (z,zs)]
  · rw [Sampler.law_pure,ite_eq_left rfl,mul_one,Sampler.pair_law]
  · rintro ⟨a,b⟩ h
    have he : z::zs ≠ a::b := by
      intro he
      simp only [List.cons.injEq] at he
      exact h (Prod.ext he.1.symm he.2.symm)
    simp [Sampler.law_pure,he]

private theorem coordinateDistance_comm (power : Nat) (x y : List Int) :
    coordinateDistance power x y = coordinateDistance power y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys =>
      have hab : (a-b).natAbs = (b-a).natAbs := by omega
      simp only [coordinateDistance,List.zipWith,List.sum_cons]
      rw [hab]
      exact congrArg ((b-a).natAbs ^ power + ·) (ih ys)

private theorem coordinate_bound (x y : Int) :
    x ≤ y+((x-y).natAbs : Int) ∧ y ≤ x+((x-y).natAbs : Int) := by
  omega

private theorem vectorLaplace_point (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x y : List Int) (h : x.length = y.length) (z : List Int) :
    (vectorNoise (laplaceAt num den hn hd) x).law z ≤
      ENNReal.ofReal (Real.exp ((den : ℝ)*(coordinateDistance 1 x y : ℝ)/num)) *
        (vectorNoise (laplaceAt num den hn hd) y).law z := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | nil => simp [vectorNoise,Sampler.traverse,coordinateDistance]
    | cons b ys => simp at h
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      have hlen : xs.length = ys.length := by simpa using h
      cases z with
      | nil => simp [vectorNoise_nil_output]
      | cons c zs =>
        rw [vectorNoise_cons_output,vectorNoise_cons_output]
        have hb := coordinate_bound a b
        have ha := Law.point_le_mul _ _ _
          (laplaceAt_bound num den hn hd a b (a-b).natAbs hb.1 hb.2) c
        calc
          _ ≤ (ENNReal.ofReal (Real.exp ((den : ℝ)*((a-b).natAbs : ℝ)/num)) *
                (laplaceAt num den hn hd b).law c) *
              (ENNReal.ofReal (Real.exp ((den : ℝ)*(coordinateDistance 1 xs ys : ℝ)/num)) *
                (vectorNoise (laplaceAt num den hn hd) ys).law zs) :=
            mul_le_mul' ha (ih ys hlen zs)
          _ = _ := by
            rw [show coordinateDistance 1 (a::xs) (b::ys) =
                (a-b).natAbs + coordinateDistance 1 xs ys by simp [coordinateDistance],
              Nat.cast_add,mul_add,add_div,Real.exp_add,
              ENNReal.ofReal_mul (Real.exp_nonneg _)]
            ac_rfl

/-- List output is the disjoint union of the empty list and head/tail pairs. -/
private def listSplit : List A ≃ Unit ⊕ (A × List A) where
  toFun
    | [] => .inl ()
    | a::as => .inr (a,as)
  invFun
    | .inl _ => []
    | .inr (a,as) => a::as
  left_inv xs := by cases xs <;> rfl
  right_inv s := by rcases s with ⟨⟩ | ⟨a,as⟩ <;> rfl

private theorem vectorGaussian_zCDP (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x y : List Int) (h : x.length = y.length) :
    ZCDP.Holds ((coordinateDistance 2 x y : Rat)*den*den/(2*(num : Rat)*num))
      (vectorNoise (gaussianAt num den hn hd) x).law
      (vectorNoise (gaussianAt num den hn hd) y).law := by
  let p := gaussianAt num den hn hd
  let r (x y : List Int) : Rat :=
    (coordinateDistance 2 x y : Rat)*den*den/(2*(num : Rat)*num)
  change ZCDP.Holds (r x y) (vectorNoise p x).law (vectorNoise p y).law
  induction x generalizing y with
  | nil =>
    cases y with
    | nil =>
      refine ⟨by simp [r,coordinateDistance],fun z => ⟨
        ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _),
        ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _)⟩,?_⟩
      intro alpha ha
      change (∑' z, (Sampler.pure ([] : List Int)).law z ^ alpha *
          (Sampler.pure ([] : List Int)).law z ^ (1-alpha)) ≤ _
      rw [tsum_eq_single ([] : List Int)]
      · simp [Sampler.law_pure,r,coordinateDistance]
      · intro z hz
        simp [Sampler.law_pure,hz,ENNReal.zero_rpow_of_pos (show 0 < alpha by linarith)]
    | cons b ys => simp at h
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      have hlen : xs.length = ys.length := by simpa using h
      have hb := coordinate_bound a b
      have hc := gaussianAt_zCDP num den hn hd a b (a-b).natAbs hb.1 hb.2
      have hp := ZCDP.product _ _ _ _ _ _ hc (ih ys hlen)
      have hr : r (a::xs) (b::ys) = gaussianRho num den (a-b).natAbs + r xs ys := by
        simp only [r,coordinateDistance,List.zipWith,List.sum_cons,gaussianRho,Nat.cast_add,Nat.cast_pow]
        ring
      refine ⟨by rw [hr]; exact hp.1,fun z => ⟨
        ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _),
        ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _)⟩,?_⟩
      intro alpha ha
      let f (z : List Int) := (vectorNoise p (a::xs)).law z ^ alpha *
        (vectorNoise p (b::ys)).law z ^ (1-alpha)
      change (∑' z, f z) ≤ _
      have he : (∑' z, f z) =
          ∑' ab : Int × List Int, (Law.product (p a).law (vectorNoise p xs).law ab)^alpha *
            (Law.product (p b).law (vectorNoise p ys).law ab)^(1-alpha) := by
        rw [← (listSplit.symm : (Unit ⊕ (Int × List Int)) ≃ List Int).tsum_eq f,
          Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
        change (∑' _ : Unit, f []) + (∑' ab : Int × List Int, f (ab.1::ab.2)) = _
        have hz : f [] = 0 := by
          simp [f,vectorNoise_nil_output,ENNReal.zero_rpow_of_pos (show 0 < alpha by linarith)]
        rw [hz]
        simp only [tsum_zero,zero_add]
        apply tsum_congr
        rintro ⟨c,cs⟩
        simp only [f,vectorNoise_cons_output,Law.product]
      rw [he,hr]
      exact hp.2.2 alpha ha

/-- The canonical release map depends only on the machine carrier. -/
def vectorReleaseFinish (domain : VectorDomain (IntDomain Int)) : List Int → List Int :=
  if domain.elementDomain.carrierBounds = {} then id
  else List.map domain.elementDomain.carrierBounds.saturate

def makeVectorLaplace (domain : VectorDomain (IntDomain Int)) (metric : L1Distance)
    (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    Measurement (VectorDomain (IntDomain Int)) L1Distance (List Int) :=
  let m : Measurement (VectorDomain (IntDomain Int)) L1Distance (List Int) := {
    inputDomain := domain
    inputMetric := metric
    inputCompatible := True.intro
    eval := vectorNoise (laplaceAt num den hn hd)
    map d := PrivacyGuarantee.pureDP (Numerics.roundUp ((den : Rat)*(d : Rat)/num))
    normalized x _ := vectorNoise_normalized _ (laplaceAt_normalized num den hn hd) x
    private' x y d _ _ h := by
      have bound (u v : List Int) (hlen : u.length = v.length)
          (hdist : coordinateDistance 1 u v ≤ d) :
          MaxDivergence.Holds (Numerics.roundUp ((den : Rat)*(d : Rat)/num))
            (vectorNoise (laplaceAt num den hn hd) u).law
            (vectorNoise (laplaceAt num den hn hd) v).law := by
        apply MaxDivergence.of_exp_bound
        · positivity
        · intro event
          apply Law.mass_le_mul
          intro z
          apply (vectorLaplace_point num den hn hd u v hlen z).trans
          apply mul_le_mul' _ le_rfl
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          push_cast
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hdist) (by positivity)) (by positivity)
      exact PrivacyGuarantee.pureDP_sound _ _ _ (bound x y h.1 h.2)
        (bound y x h.1.symm (by rw [coordinateDistance_comm 1 y x]; exact h.2))
  }
  m.postprocess (vectorReleaseFinish domain)


def makeVectorGaussian (domain : VectorDomain (IntDomain Int)) (metric : (L2Distance Float))
    (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    Measurement (VectorDomain (IntDomain Int)) (L2Distance Float) (List Int) :=
  let m : Measurement (VectorDomain (IntDomain Int)) (L2Distance Float) (List Int) := {
    inputDomain := domain
    inputMetric := metric
    inputCompatible := True.intro
    eval := vectorNoise (gaussianAt num den hn hd)
    map (d : Float) := match decodeFloat d with
      | none => .symmetric {}
      | some q => PrivacyGuarantee.zCDP (q*q*den*den/(2*(num : Rat)*num))
    normalized x _ := vectorNoise_normalized _ (fun a =>
      Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized num den hn hd)) x
    private' x y (d : Float) _ _ h := by
      change (match decodeFloat d with
        | none => d.toBits = 0x7ff0000000000000
        | some q => 0 ≤ q ∧ x.length = y.length ∧ (coordinateDistance 2 x y : Rat) ≤ q*q) at h
      change (match decodeFloat d with
        | none => PrivacyGuarantee.symmetric {}
        | some q => PrivacyGuarantee.zCDP (q*q*den*den/(2*(num : Rat)*num))).Holds _ _
      cases hd' : decodeFloat d with
      | none =>
        simp only
        constructor <;> repeat' first | constructor | intro b hb; contradiction
      | some q =>
        simp only [hd'] at h ⊢
        have bound (u v : List Int) (hlen : u.length = v.length)
            (hdist : (coordinateDistance 2 u v : Rat) ≤ q*q) :
            ZCDP.Holds (q*q*den*den/(2*(num : Rat)*num))
              (vectorNoise (gaussianAt num den hn hd) u).law
              (vectorNoise (gaussianAt num den hn hd) v).law := by
          apply ZCDP.weaken _ _ _ _ (vectorGaussian_zCDP num den hn hd u v hlen)
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdist (by positivity)) (by positivity))
            (by positivity)
        exact PrivacyGuarantee.zCDP_sound _ _ _ (bound x y h.2.1 h.2.2)
          (bound y x h.2.1.symm (by rw [coordinateDistance_comm 2 y x]; exact h.2.2))
  }
  m.postprocess (vectorReleaseFinish domain)


def makeVectorLaplaceFloatDistance (domain : VectorDomain (IntDomain Int))
    (metric : L1Distance Float) (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    Measurement (VectorDomain (IntDomain Int)) (L1Distance Float) (List Int) :=
  (makeVectorLaplace domain (L1Distance.unit : L1Distance Nat) num den hn hd).withDistance
    metric integralFloatRadius True.intro
    (fun _ _ _ _ hr h => floatIntegralClose_of_some hr h)

def makeVectorLaplaceFloat (domain : VectorDomain (IntDomain Int)) (metric : L1Distance)
    (scale : Float) :
    Option (Measurement (VectorDomain (IntDomain Int)) L1Distance (List Int)) := do
  let s ← Model.toRat? (Numerics.ofFloat scale)
  if h : 0 < s.num.toNat then
    some (makeVectorLaplace domain metric s.num.toNat s.den h s.den_pos)
  else none

def makeVectorGaussianFloat (domain : VectorDomain (IntDomain Int)) (metric : L2Distance Float)
    (scale : Float) :
    Option (Measurement (VectorDomain (IntDomain Int)) (L2Distance Float) (List Int)) := do
  let s ← Model.toRat? (Numerics.ofFloat scale)
  if h : 0 < s.num.toNat then
    some (makeVectorGaussian domain metric s.num.toNat s.den h s.den_pos)
  else none

end OpenDP
