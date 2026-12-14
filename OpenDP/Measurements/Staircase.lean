module

public import OpenDP.Measurements.Vector
public import OpenDP.Samplers.Staircase

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

/-- Translate the prefix of a list by public integer coordinates.
    Retaining any unmatched suffix makes translation a bijection on
    the whole list carrier, not just lists of the intended length. -/
def staircaseTranslate : List Int → List Int → List Int
  | [], zs => zs
  | _::_, [] => []
  | a::as, z::zs => (a+z)::staircaseTranslate as zs

theorem staircaseTranslate_length (x z : List Int) :
    (staircaseTranslate x z).length = z.length := by
  induction x generalizing z with
  | nil => rfl
  | cons a xs ih =>
    cases z <;> simp [staircaseTranslate,ih]

theorem staircaseTranslate_inverse (x z : List Int) :
    staircaseTranslate (x.map Neg.neg) (staircaseTranslate x z) = z := by
  induction x generalizing z with
  | nil => rfl
  | cons a xs ih =>
    cases z <;> simp [staircaseTranslate,ih]

theorem staircaseTranslate_inverse' (x z : List Int) :
    staircaseTranslate x (staircaseTranslate (x.map Neg.neg) z) = z := by
  induction x generalizing z with
  | nil => rfl
  | cons a xs ih =>
    cases z <;> simp [staircaseTranslate,ih]

def staircaseTranslation (x : List Int) : List Int ≃ List Int where
  toFun := staircaseTranslate x
  invFun := staircaseTranslate (x.map Neg.neg)
  left_inv := staircaseTranslate_inverse x
  right_inv := staircaseTranslate_inverse' x

/-- The same centered noise law is used for every location of a given
    dimension. No data-dependent normalization is introduced. -/
def staircaseAt (p : Nat → Sampler (List Int)) (x : List Int) : Sampler (List Int) :=
  Sampler.map (staircaseTranslate x) (p x.length)

theorem staircaseAt_normalized (p : Nat → Sampler (List Int))
    (hp : ∀ n, (p n).Normalized) (x : List Int) :
    (staircaseAt p x).Normalized :=
  Sampler.map_normalized _ _ (hp _)

theorem staircaseAt_law (p : Nat → Sampler (List Int)) (x z : List Int) :
    (staircaseAt p x).law z =
      (p x.length).law (staircaseTranslate (x.map Neg.neg) z) :=
  Sampler.map_equiv_law (staircaseTranslation x) _ z

/-- Pointwise privacy for any normalized staircase law with a shared
    radial weight. Only the one-sided radius bound depends on the norm. -/
theorem staircaseAt_point (p : Nat → Sampler (List Int)) (radius : List Int → Nat)
    (delta r en ed k : Nat) (hd : 0 < delta) (hed : 0 < ed)
    (hlaw : ∀ n, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : List Int,
      ((p n).law z).toReal =
        if z.length = n then
          c * Real.exp (-(en : ℝ)*(Sampler.staircaseLevel delta r (radius z) : ℝ)/ed)
        else 0)
    (x y z : List Int) (hlen : x.length = y.length)
    (h : radius (staircaseTranslate (y.map Neg.neg) z) ≤
      radius (staircaseTranslate (x.map Neg.neg) z) + delta*k) :
    (staircaseAt p x).law z ≤ ENNReal.ofReal (Real.exp ((en : ℝ)*k/ed)) *
      (staircaseAt p y).law z := by
  let u := staircaseTranslate (x.map Neg.neg) z
  let v := staircaseTranslate (y.map Neg.neg) z
  have hu := Sampler.staircaseLevel_bound delta r (radius v) (radius u) k hd h
  have hf (s : Sampler (List Int)) (a : List Int) : s.law a ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _)
  rw [staircaseAt_law,staircaseAt_law,← hlen]
  change (p x.length).law u ≤ _ * (p x.length).law v
  apply (ENNReal.toReal_le_toReal (hf _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _ _))).1
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  obtain ⟨c,hc,hcLaw⟩ := hlaw x.length
  rw [hcLaw u,hcLaw v]
  have hul : u.length = z.length := staircaseTranslate_length _ _
  have hvl : v.length = z.length := staircaseTranslate_length _ _
  rw [hul,hvl]
  by_cases hz : z.length = x.length
  · rw [ite_eq_left hz,ite_eq_left hz]
    have hreal : (Sampler.staircaseLevel delta r (radius v) : ℝ) ≤
        (Sampler.staircaseLevel delta r (radius u) : ℝ) + k := by exact_mod_cast hu
    have hmul := mul_le_mul_of_nonneg_left hreal (show 0 ≤ (en : ℝ) by positivity)
    have hdiv := div_le_div_of_nonneg_right hmul (show 0 ≤ (ed : ℝ) by positivity)
    calc
      _ ≤ c * Real.exp ((en : ℝ)*k/ed -
          (en : ℝ)*(Sampler.staircaseLevel delta r (radius v) : ℝ)/ed) := by
        apply mul_le_mul_of_nonneg_left _ hc
        apply Real.exp_le_exp.mpr
        rw [mul_add,add_div] at hdiv
        rw [neg_mul,neg_div]
        linarith only [hdiv]
      _ = _ := by rw [sub_eq_add_neg,Real.exp_add]; ring
  · simp [hz]

/-- Ceiling of an integer radius divided by the staircase width. -/
def staircaseGroups (delta d : Nat) : Nat := (d + (delta-1))/delta

theorem staircaseGroups_covers (delta d : Nat) (hd : 0 < delta) :
    d ≤ delta * staircaseGroups delta d := by
  unfold staircaseGroups
  have h := Nat.div_add_mod (d + (delta-1)) delta
  have hm := Nat.mod_lt (d + (delta-1)) hd
  omega

theorem staircaseL1_radius_bound [IntegerCarrier A] (x y : List A)
    (z : List Int) (h : x.length = y.length) :
    Sampler.l1Radius (staircaseTranslate ((y.map IntegerCarrier.embed).map Neg.neg) z) ≤
      Sampler.l1Radius (staircaseTranslate ((x.map IntegerCarrier.embed).map Neg.neg) z) +
        coordinateDistance 1 x y := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | nil => simp [staircaseTranslate,coordinateDistance]
    | cons b ys => simp at h
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      have hl : xs.length = ys.length := by simpa using h
      cases z with
      | nil => simp [staircaseTranslate,Sampler.l1Radius]
      | cons c cs =>
        have ht := ih ys cs hl
        have hab : -IntegerCarrier.embed b+c =
            (-IntegerCarrier.embed a+c)+(IntegerCarrier.embed a-IntegerCarrier.embed b) := by omega
        have hc := Int.natAbs_add_le (-IntegerCarrier.embed a+c)
          (IntegerCarrier.embed a-IntegerCarrier.embed b)
        rw [← hab] at hc
        simp only [List.map_cons,staircaseTranslate,Sampler.l1Radius,List.sum_cons,
          coordinateDistance,List.zipWith,pow_one] at ht ⊢
        omega

/-- The executable L1 kernel with an exact rational pure-DP map, rounded
    upward only at the public privacy accounting boundary. -/
def makeVectorL1Staircase [LE A] [IntegerCarrier A] [ExactRatCast Q]
    (domain : VectorDomain (IntDomain A)) (metric : L1Distance Q)
    (delta r en ed : Nat) (hd : 0 < delta) (hr : 0 < r ∧ r ≤ delta)
    (he : 0 < en) (hed : 0 < ed) :
    VerifiedMeasurement (VectorDomain (IntDomain A)) (L1Distance Q) (List A) :=
  let p := fun n => Sampler.discreteL1Staircase n delta r en ed hd he hed
  let eval := fun (x : List A) => staircaseAt p (x.map IntegerCarrier.embed)
  let eps := fun d => (en : Rat)*(staircaseGroups delta d : Rat)/ed
  let m : VerifiedMeasurement (VectorDomain (IntDomain A)) L1Distance (List Int) := {
    inputDomain := domain
    inputMetric := .unit
    inputCompatible := True.intro
    eval := eval
    map d := PrivacyGuarantee.pureDP (Numerics.roundUp (eps d))
    normalized x _ := staircaseAt_normalized p
      (fun n => Sampler.discreteL1Staircase_normalized n delta r en ed hd he hed) _
    private' x y d _ _ h := by
      have h := (integralRadiusClose_nat d
        (fun r => x.length = y.length ∧ coordinateDistance 1 x y ≤ r)).mp h
      have bound (u v : List A) (hl : u.length = v.length)
          (hb : coordinateDistance 1 u v ≤ d) :
          MaxDivergence.Holds (Numerics.roundUp (eps d)) (eval u).law (eval v).law := by
        apply MaxDivergence.of_exp_bound
        · dsimp [eps]
          positivity
        · intro event
          apply Law.mass_le_mul
          intro z
          have hl' : (u.map IntegerCarrier.embed).length =
              (v.map IntegerCarrier.embed).length := by simpa using hl
          have hrad := staircaseL1_radius_bound u v z hl
          have hrad' : Sampler.l1Radius
              (staircaseTranslate ((v.map IntegerCarrier.embed).map Neg.neg) z) ≤
              Sampler.l1Radius
                (staircaseTranslate ((u.map IntegerCarrier.embed).map Neg.neg) z) +
                delta*staircaseGroups delta d :=
            hrad.trans (Nat.add_le_add_left (hb.trans (staircaseGroups_covers delta d hd)) _)
          have hp := staircaseAt_point p Sampler.l1Radius delta r en ed
            (staircaseGroups delta d) hd hed
            (fun n => Sampler.discreteL1Staircase_law n delta r en ed hd he hed hr.2)
            (u.map IntegerCarrier.embed) (v.map IntegerCarrier.embed) z hl' hrad'
          dsimp [eval,eps]
          push_cast
          exact hp
      exact PrivacyGuarantee.pureDP_sound _ _ _ (bound x y h.1 h.2)
        (bound y x h.1.symm (by rw [coordinateDistance_comm 1 y x]; exact h.2))
  }
  (m.postprocess (vectorReleaseFinish domain)).withDistance metric integralRadius True.intro
    (by
      intro x y d r hr h
      change Q at d
      change Nat at r
      change integralRadiusClose d (fun n => x.length = y.length ∧ coordinateDistance 1 x y ≤ n) at h
      change integralRadiusClose r (fun n => x.length = y.length ∧ coordinateDistance 1 x y ≤ n)
      exact (integralRadiusClose_nat r _).2 (integralRadiusClose_of_some hr h))

#print axioms makeVectorL1Staircase

end OpenDP
