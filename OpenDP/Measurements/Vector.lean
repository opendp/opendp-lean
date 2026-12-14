module

public import OpenDP.Measurements.Laplace
public import OpenDP.Measurements.Gaussian
public import OpenDP.Measurements.Continuous
public import OpenDP.Samplers.Bulk

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Independent coordinate sampling, preserving the order and length. -/
abbrev vectorNoise (p : A → Sampler B) : List A → Sampler (List B) :=
  Sampler.traverse p

theorem vectorNoise_normalized (p : A → Sampler B) (hp : ∀ x, (p x).Normalized)
    (x : List A) : (vectorNoise p x).Normalized := by
  exact composition_normalized p x (fun a _ => hp a)

private theorem vectorNoise_nil_output (p : A → Sampler B) (x : A) (xs : List A) :
    (vectorNoise p (x::xs)).law [] = 0 := by
  classical
  simp only [vectorNoise,Sampler.traverse_cons,Sampler.map,Sampler.law_bind,Sampler.law_pure]
  simp

private theorem vectorNoise_cons_output (p : A → Sampler B) (x : A) (xs : List A)
    (z : B) (zs : List B) :
    (vectorNoise p (x::xs)).law (z::zs) = (p x).law z * (vectorNoise p xs).law zs := by
  classical
  simp only [vectorNoise,Sampler.traverse_cons,Sampler.map,Sampler.law_bind]
  rw [tsum_eq_single (z,zs)]
  · rw [Sampler.law_pure,ite_eq_left rfl,mul_one,Sampler.pair_law]
  · rintro ⟨a,b⟩ h
    have he : z::zs ≠ a::b := by
      intro he
      simp only [List.cons.injEq] at he
      exact h (Prod.ext he.1.symm he.2.symm)
    simp [Sampler.law_pure,he]

/-- Coordinate-wise dominated laws give a dominated product law, with
    the product of the individual weights. The input list is shared,
    while the two kernels may select different coordinate distributions. -/
theorem vectorNoise_dominated (p q : A → Sampler B) (w : A → ℝ≥0∞)
    (xs : List A) (h : ∀ x ∈ xs, ∀ z, w x * (q x).law z ≤ (p x).law z)
    (zs : List B) :
    (xs.map w).prod * (vectorNoise q xs).law zs ≤ (vectorNoise p xs).law zs := by
  classical
  induction xs generalizing zs with
  | nil => simp [vectorNoise,Sampler.traverse_nil]
  | cons x xs ih =>
    cases zs with
    | nil => simp [vectorNoise_nil_output]
    | cons z zs =>
      rw [List.map_cons,List.prod_cons,vectorNoise_cons_output,vectorNoise_cons_output]
      calc
        _ = (w x * (q x).law z) * ((xs.map w).prod * (vectorNoise q xs).law zs) := by ac_rfl
        _ ≤ _ := mul_le_mul' (h x (by simp) z)
          (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) zs)

/-- Independent coordinate releases all produce the designated suppression
    outcome with at least the product of their individual lower bounds. -/
theorem vectorNoise_constant_lower (p : A → Sampler B) (xs : List A)
    (z : B) (c : ℝ≥0∞) (h : ∀ x ∈ xs, c ≤ (p x).law z) :
    c^xs.length ≤ (vectorNoise p xs).law (List.replicate xs.length z) := by
  classical
  induction xs with
  | nil => simp [vectorNoise,Sampler.traverse_nil,Sampler.law_pure]
  | cons a xs ih =>
    simp only [List.length_cons,List.replicate_succ,vectorNoise_cons_output,pow_succ']
    exact mul_le_mul' (h a (by simp)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem coordinateDistance_comm [IntegerCarrier A] (power : Nat) (x y : List A) :
    coordinateDistance power x y = coordinateDistance power y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys =>
      have hab : (IntegerCarrier.embed a-IntegerCarrier.embed b).natAbs =
          (IntegerCarrier.embed b-IntegerCarrier.embed a).natAbs := by omega
      simp only [coordinateDistance,List.zipWith,List.sum_cons]
      rw [hab]
      exact congrArg ((IntegerCarrier.embed b-IntegerCarrier.embed a).natAbs ^ power + ·) (ih ys)

private theorem coordinate_bound (x y : Int) :
    x ≤ y+((x-y).natAbs : Int) ∧ y ≤ x+((x-y).natAbs : Int) := by
  omega

/-- Independent releases add their exact pointwise log-likelihood bounds.
    The coordinate cost may depend on any input carrier. -/
theorem vectorPointBoundWith (p q : A → Sampler B) (cost : A → A → ℝ)
    (x y : List A) (h : x.length = y.length)
    (bound : ∀ a b, (a,b) ∈ x.zip y → ∀ z, (p a).law z ≤
      ENNReal.ofReal (Real.exp (cost a b)) * (q b).law z) (z : List B) :
    (vectorNoise p x).law z ≤
      ENNReal.ofReal (Real.exp (List.zipWith cost x y).sum) *
        (vectorNoise q y).law z := by
  classical
  induction x generalizing y z with
  | nil =>
    cases y with
    | nil => simp [vectorNoise,Sampler.traverse_nil]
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
        calc
          _ ≤ (ENNReal.ofReal (Real.exp (cost a b)) * (q b).law c) *
              (ENNReal.ofReal (Real.exp (List.zipWith cost xs ys).sum) *
                (vectorNoise q ys).law zs) :=
            mul_le_mul' (bound a b (by simp) c)
              (ih ys hlen (fun a b hab => bound a b (List.mem_cons_of_mem _ hab)) zs)
          _ = _ := by
            rw [List.zipWith,List.sum_cons,Real.exp_add,
              ENNReal.ofReal_mul (Real.exp_nonneg _)]
            ac_rfl

theorem vectorPointBound (p : A → Sampler B) (cost : A → A → ℝ)
    (x y : List A) (h : x.length = y.length)
    (bound : ∀ a b, (a,b) ∈ x.zip y → ∀ z, (p a).law z ≤
      ENNReal.ofReal (Real.exp (cost a b)) * (p b).law z) (z : List B) :
    (vectorNoise p x).law z ≤
      ENNReal.ofReal (Real.exp (List.zipWith cost x y).sum) *
        (vectorNoise p y).law z :=
  vectorPointBoundWith p p cost x y h bound z

private theorem vectorLaplace_point [IntegerCarrier A] (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x y : List A) (h : x.length = y.length) (z : List Int) :
    (vectorNoise (fun a : A => laplaceAt num den hn hd (IntegerCarrier.embed a)) x).law z ≤
      ENNReal.ofReal (Real.exp ((den : ℝ)*(coordinateDistance 1 x y : ℝ)/num)) *
        (vectorNoise (fun a : A => laplaceAt num den hn hd (IntegerCarrier.embed a)) y).law z := by
  let cost (a b : A) : ℝ := (den : ℝ)*((IntegerCarrier.embed a-IntegerCarrier.embed b).natAbs : ℝ)/num
  have he (u v : List A) : (List.zipWith cost u v).sum =
      (den : ℝ)*(coordinateDistance 1 u v : ℝ)/num := by
    induction u generalizing v with
    | nil => simp [coordinateDistance]
    | cons a us ih =>
      cases v with
      | nil => simp [coordinateDistance]
      | cons b vs =>
        rw [show coordinateDistance 1 (a::us) (b::vs) =
            (IntegerCarrier.embed a-IntegerCarrier.embed b).natAbs + coordinateDistance 1 us vs by simp [coordinateDistance],
          List.zipWith,List.sum_cons,ih vs,Nat.cast_add]
        dsimp [cost]
        ring
  rw [← he x y]
  refine vectorPointBound (fun a : A => laplaceAt num den hn hd (IntegerCarrier.embed a)) cost x y h ?_ z
  intro a b _ c
  have hb := coordinate_bound (IntegerCarrier.embed a) (IntegerCarrier.embed b)
  exact Law.point_le_mul _ _ _
    (laplaceAt_bound num den hn hd (IntegerCarrier.embed a) (IntegerCarrier.embed b) (IntegerCarrier.embed a-IntegerCarrier.embed b).natAbs hb.1 hb.2) c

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

/-- The moment of two independent head/tail releases factors, including
    the zero mass of the empty output. -/
theorem vectorRenyiMoment_consWith (p q : A → Sampler B)
    (a b : A) (xs ys : List A) (alpha : ℝ) (ha : 1 < alpha) :
    (∑' z, (vectorNoise p (a::xs)).law z^alpha *
      (vectorNoise q (b::ys)).law z^(1-alpha)) =
    (∑' z, (p a).law z^alpha * (q b).law z^(1-alpha)) *
    (∑' z, (vectorNoise p xs).law z^alpha *
      (vectorNoise q ys).law z^(1-alpha)) := by
  classical
  let f (z : List B) := (vectorNoise p (a::xs)).law z ^ alpha *
    (vectorNoise q (b::ys)).law z ^ (1-alpha)
  change (∑' z, f z) = _
  have he : (∑' z, f z) =
      ∑' ab : B × List B, (Law.product (p a).law (vectorNoise p xs).law ab)^alpha *
        (Law.product (q b).law (vectorNoise q ys).law ab)^(1-alpha) := by
    rw [← (listSplit.symm : (Unit ⊕ (B × List B)) ≃ List B).tsum_eq f,
      Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
    change (∑' _ : Unit, f []) + (∑' ab : B × List B, f (ab.1::ab.2)) = _
    have hz : f [] = 0 := by
      simp [f,vectorNoise_nil_output,ENNReal.zero_rpow_of_pos (show 0 < alpha by linarith)]
    rw [hz]
    simp only [tsum_zero,zero_add]
    apply tsum_congr
    rintro ⟨c,cs⟩
    simp only [f,vectorNoise_cons_output,Law.product]
  rw [he]
  exact renyiMoment_product _ _ _ _ alpha
    (fun z => ⟨ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _),
      ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _)⟩)
    (fun z => ⟨ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _),
      ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _)⟩)

theorem vectorRenyiMoment_cons (p : A → Sampler B)
    (a b : A) (xs ys : List A) (alpha : ℝ) (ha : 1 < alpha) :
    (∑' z, (vectorNoise p (a::xs)).law z^alpha *
      (vectorNoise p (b::ys)).law z^(1-alpha)) =
    (∑' z, (p a).law z^alpha * (p b).law z^(1-alpha)) *
    (∑' z, (vectorNoise p xs).law z^alpha *
      (vectorNoise p ys).law z^(1-alpha)) :=
  vectorRenyiMoment_consWith p p a b xs ys alpha ha

/-- Independent coordinate log-moment bounds add. The bound can depend
    on a fixed Rényi order; no assumption of quadratic dependence. -/
theorem vectorLogMomentWith (p q : A → Sampler B) (cost : A → A → ℝ)
    (x y : List A) (hlen : x.length = y.length) (alpha : ℝ) (ha : 1 < alpha)
    (bound : ∀ a b, (a,b) ∈ x.zip y →
      (∑' z, (p a).law z^alpha*(q b).law z^(1-alpha)) ≤
        ENNReal.ofReal (Real.exp (cost a b))) :
    (∑' z, (vectorNoise p x).law z^alpha*(vectorNoise q y).law z^(1-alpha)) ≤
      ENNReal.ofReal (Real.exp (List.zipWith cost x y).sum) := by
  classical
  induction x generalizing y with
  | nil =>
    cases y with
    | cons b ys => simp at hlen
    | nil =>
      simp only [vectorNoise,Sampler.traverse_nil]
      rw [tsum_eq_single ([] : List B)]
      · simp [Sampler.law_pure]
      · intro z hz
        simp [Sampler.law_pure,hz,ENNReal.zero_rpow_of_pos (show 0 < alpha by linarith)]
  | cons a xs ih =>
    cases y with
    | nil => simp at hlen
    | cons b ys =>
      have hlen' : xs.length = ys.length := by simpa using hlen
      rw [vectorRenyiMoment_consWith p q a b xs ys alpha ha]
      calc
        _ ≤ ENNReal.ofReal (Real.exp (cost a b)) *
            ENNReal.ofReal (Real.exp (List.zipWith cost xs ys).sum) :=
          mul_le_mul' (bound a b (by simp))
            (ih ys hlen' (fun a b hab => bound a b (List.mem_cons_of_mem _ hab)))
        _ = _ := by
          rw [List.zipWith,List.sum_cons,Real.exp_add,
            ENNReal.ofReal_mul (Real.exp_nonneg _)]

theorem vectorLogMoment (p : A → Sampler B) (cost : A → A → ℝ)
    (x y : List A) (hlen : x.length = y.length) (alpha : ℝ) (ha : 1 < alpha)
    (bound : ∀ a b, (a,b) ∈ x.zip y →
      (∑' z, (p a).law z^alpha*(p b).law z^(1-alpha)) ≤
        ENNReal.ofReal (Real.exp (cost a b))) :
    (∑' z, (vectorNoise p x).law z^alpha*(vectorNoise p y).law z^(1-alpha)) ≤
      ENNReal.ofReal (Real.exp (List.zipWith cost x y).sum) :=
  vectorLogMomentWith p p cost x y hlen alpha ha bound

/-- The Rényi moment of independent coordinate releases factors,
    so coordinate zCDP costs add for any input and output carrier. -/
theorem vectorZCDP (p : A → Sampler B) (cost : A → A → Rat)
    (r : List A → List A → Rat) (zero : r [] [] = 0)
    (add : ∀ a b xs ys, r (a::xs) (b::ys) = cost a b + r xs ys)
    (x y : List A) (h : x.length = y.length)
    (bound : ∀ a b, (a,b) ∈ x.zip y → ZCDP.Holds (cost a b) (p a).law (p b).law) :
    ZCDP.Holds (r x y) (vectorNoise p x).law (vectorNoise p y).law := by
  classical
  induction x generalizing y with
  | nil =>
    cases y with
    | nil =>
      refine ⟨by rw [zero],fun z => ⟨
        ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _),
        ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _)⟩,?_⟩
      intro alpha ha
      simp only [vectorNoise,Sampler.traverse_nil]
      change (∑' z, (Sampler.pure ([] : List B)).law z ^ alpha *
          (Sampler.pure ([] : List B)).law z ^ (1-alpha)) ≤ _
      rw [tsum_eq_single ([] : List B)]
      · simp [Sampler.law_pure,zero]
      · intro z hz
        simp [Sampler.law_pure,hz,ENNReal.zero_rpow_of_pos (show 0 < alpha by linarith)]
    | cons b ys => simp at h
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      have hlen : xs.length = ys.length := by simpa using h
      have hc := bound a b (by simp)
      have hp := ZCDP.product _ _ _ _ _ _ hc
        (ih ys hlen (fun a b hab => bound a b (List.mem_cons_of_mem _ hab)))
      have hr := add a b xs ys
      refine ⟨by rw [hr]; exact hp.1,fun z => ⟨
        ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _),
        ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _)⟩,?_⟩
      intro alpha ha
      rw [vectorRenyiMoment_cons p a b xs ys alpha ha,hr]
      rw [← renyiMoment_product _ _ _ _ alpha hc.2.1
        (ih ys hlen (fun a b hab => bound a b (List.mem_cons_of_mem _ hab))).2.1]
      exact hp.2.2 alpha ha

private theorem vectorGaussian_zCDP [IntegerCarrier A] (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x y : List A) (h : x.length = y.length) :
    ZCDP.Holds ((coordinateDistance 2 x y : Rat)*den*den/(2*(num : Rat)*num))
      (vectorNoise (fun a : A => gaussianAt num den hn hd (IntegerCarrier.embed a)) x).law
      (vectorNoise (fun a : A => gaussianAt num den hn hd (IntegerCarrier.embed a)) y).law := by
  refine vectorZCDP (fun a : A => gaussianAt num den hn hd (IntegerCarrier.embed a))
    (fun a b => gaussianRho num den (IntegerCarrier.embed a-IntegerCarrier.embed b).natAbs)
    (fun u v => (coordinateDistance 2 u v : Rat)*den*den/(2*(num : Rat)*num)) ?_ ?_ x y h ?_
  · simp [coordinateDistance]
  · intro a b xs ys
    simp only [coordinateDistance,List.zipWith,List.sum_cons,gaussianRho,Nat.cast_add,Nat.cast_pow]
    ring
  · intro a b _
    have hb := coordinate_bound (IntegerCarrier.embed a) (IntegerCarrier.embed b)
    exact gaussianAt_zCDP num den hn hd (IntegerCarrier.embed a) (IntegerCarrier.embed b) (IntegerCarrier.embed a-IntegerCarrier.embed b).natAbs hb.1 hb.2

/-- The canonical release map depends only on the machine carrier. -/
def vectorReleaseFinish [IntegerCarrier A] (domain : VectorDomain (IntDomain A)) : List Int → List A :=
  List.map (IntegerCarrier.release domain.elementDomain.carrierBounds)

def makeVectorLaplace [LE A] [IntegerCarrier A] [ExactRatCast Q] (domain : VectorDomain (IntDomain A))
    (metric : L1Distance Q) (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    VerifiedMeasurement (VectorDomain (IntDomain A)) (L1Distance Q) (List A) :=
  let m : VerifiedMeasurement (VectorDomain (IntDomain A)) L1Distance (List Int) := {
    inputDomain := domain
    inputMetric := .unit
    inputCompatible := True.intro
    eval := vectorNoise (fun a => laplaceAt num den hn hd (IntegerCarrier.embed a))
    map d := PrivacyGuarantee.pureDP (Numerics.roundUp ((den : Rat)*(d : Rat)/num))
    normalized x _ := vectorNoise_normalized _ (fun a => laplaceAt_normalized num den hn hd (IntegerCarrier.embed a)) x
    private' x y d _ _ h := by
      have h := (integralRadiusClose_nat d (fun r => x.length = y.length ∧ coordinateDistance 1 x y ≤ r)).mp h
      have bound (u v : List A) (hlen : u.length = v.length)
          (hdist : coordinateDistance 1 u v ≤ d) :
          MaxDivergence.Holds (Numerics.roundUp ((den : Rat)*(d : Rat)/num))
            (vectorNoise (fun a : A => laplaceAt num den hn hd (IntegerCarrier.embed a)) u).law
            (vectorNoise (fun a : A => laplaceAt num den hn hd (IntegerCarrier.embed a)) v).law := by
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
  (m.postprocess (vectorReleaseFinish domain)).withDistance metric integralRadius True.intro
    (by
      intro x y d r hr h
      change Q at d
      change Nat at r
      change integralRadiusClose d (fun n => x.length = y.length ∧ coordinateDistance 1 x y ≤ n) at h
      change integralRadiusClose r (fun n => x.length = y.length ∧ coordinateDistance 1 x y ≤ n)
      exact (integralRadiusClose_nat r _).2 (integralRadiusClose_of_some hr h))

def makeVectorGaussian [LE A] [IntegerCarrier A] [ExactRatCast Q] (domain : VectorDomain (IntDomain A))
    (metric : L2Distance Q) (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    VerifiedMeasurement (VectorDomain (IntDomain A)) (L2Distance Q) (List A) :=
  let m : VerifiedMeasurement (VectorDomain (IntDomain A)) (L2Distance Rat) (List Int) := {
    inputDomain := domain
    inputMetric := .unit
    inputCompatible := True.intro
    eval := vectorNoise (fun a => gaussianAt num den hn hd (IntegerCarrier.embed a))
    map (q : Rat) := PrivacyGuarantee.zCDP (q*q*den*den/(2*(num : Rat)*num))
    normalized x _ := vectorNoise_normalized _ (fun a =>
      Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized num den hn hd)) x
    private' x y (q : Rat) _ _ h := by
      have bound (u v : List A) (hlen : u.length = v.length)
          (hdist : (coordinateDistance 2 u v : Rat) ≤ q*q) :
          ZCDP.Holds (q*q*den*den/(2*(num : Rat)*num))
            (vectorNoise (fun a : A => gaussianAt num den hn hd (IntegerCarrier.embed a)) u).law
            (vectorNoise (fun a : A => gaussianAt num den hn hd (IntegerCarrier.embed a)) v).law := by
        apply ZCDP.weaken _ _ _ _ (vectorGaussian_zCDP num den hn hd u v hlen)
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdist (by positivity)) (by positivity))
          (by positivity)
      exact PrivacyGuarantee.zCDP_sound _ _ _ (bound x y h.2.1 h.2.2)
        (bound y x h.2.1.symm (by rw [coordinateDistance_comm 2 y x]; exact h.2.2))
  }
  (m.postprocess (vectorReleaseFinish domain)).withDistance metric ExactRatCast.toRat?
    True.intro (by
      intro x y d q hr h
      change (match ExactRatCast.toRat? d with
        | none => ExactRatCast.isPosInf d = true
        | some r => 0 ≤ r ∧ x.length = y.length ∧ (coordinateDistance 2 x y : Rat) ≤ r*r) at h
      rwa [hr] at h)

def makeVectorLaplaceFloat [LE A] [IntegerCarrier A] [ExactRatCast Q] (domain : VectorDomain (IntDomain A))
    (metric : L1Distance Q) (scale : Float) :
    Option (VerifiedMeasurement (VectorDomain (IntDomain A)) (L1Distance Q) (List A)) :=
  match decodeFloat scale with
  | none => none
  | some s =>
    integerNoiseAtScale s (fun _ => makeZeroVectorLaplace domain metric)
      (makeVectorLaplace domain metric)

def makeVectorGaussianFloat [LE A] [IntegerCarrier A] [ExactRatCast Q] (domain : VectorDomain (IntDomain A)) (metric : L2Distance Q)
    (scale : Float) :
    Option (VerifiedMeasurement (VectorDomain (IntDomain A)) (L2Distance Q) (List A)) :=
  match decodeFloat scale with
  | none => none
  | some s =>
    integerNoiseAtScale s (fun _ => makeZeroVectorGaussian domain metric)
      (makeVectorGaussian domain metric)

private theorem vectorFloatLaplace_bound [FloatCarrier A] (scale : Rat) (hs : 0 < scale)
    (x y : List A) (d : Rat) (hd : 0 ≤ d)
    (hlen : x.length = y.length) (hc : floatVectorCompatible x y)
    (h : floatVectorCost 1 x y ≤ d) :
    MaxDivergence.Holds (Numerics.roundUp (d/scale))
      (vectorNoise (floatRelease false scale) x).law
      (vectorNoise (floatRelease false scale) y).law := by
  apply MaxDivergence.of_exp_bound (d/scale) (div_nonneg hd hs.le)
  intro event
  apply Law.mass_le_mul
  intro z
  let cost (a b : A) : ℝ := ((floatCoordinateCost a b / scale : Rat) : ℝ)
  have he (u v : List A) : (List.zipWith cost u v).sum =
      ((floatVectorCost 1 u v / scale : Rat) : ℝ) := by
    induction u generalizing v with
    | nil => simp [floatVectorCost]
    | cons a us ih =>
      cases v with
      | nil => simp [floatVectorCost]
      | cons b vs =>
        rw [show floatVectorCost 1 (a::us) (b::vs) =
            floatCoordinateCost a b + floatVectorCost 1 us vs by simp [floatVectorCost],
          List.zipWith,List.sum_cons,ih vs]
        dsimp [cost]
        push_cast
        ring
  apply (vectorPointBound (floatRelease false scale) cost x y hlen
    (fun a b hab => floatCoordinate_point scale hs a b (hc a b hab)) z).trans
  rw [he]
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact_mod_cast (div_le_div_of_nonneg_right h hs.le)

private theorem vectorFloatGaussian_bound [FloatCarrier A] (scale : Rat) (hs : 0 < scale)
    (x y : List A) (d : Rat) (hlen : x.length = y.length)
    (hc : floatVectorCompatible x y) (h : floatVectorCost 2 x y ≤ d*d) :
    ZCDP.Holds (d^2/(2*scale^2))
      (vectorNoise (floatRelease true scale) x).law
      (vectorNoise (floatRelease true scale) y).law := by
  apply ZCDP.weaken _ _ _ _ (vectorZCDP (floatRelease true scale)
    (fun a b => floatCoordinateCost a b ^ 2 / (2*scale^2))
    (fun u v => floatVectorCost 2 u v / (2*scale^2)) _ _ x y hlen
    (fun a b hab => floatCoordinate_zCDP scale hs a b (hc a b hab)))
  · simpa only [pow_two] using div_le_div_of_nonneg_right h
      (show 0 ≤ 2*scale^2 by positivity)
  · simp [floatVectorCost]
  · intro a b xs ys
    simp only [floatVectorCost,List.zipWith,List.sum_cons]
    ring

/-- Both norm mechanisms share the same packed vector representation.
    The scalar release is rounded once, before deterministic packing. -/
def floatVectorRelease (gaussian : Bool) (scale : Rat) (x : FloatArray) : Sampler FloatArray :=
  Sampler.map (fun zs => (zs.map Numerics.toFloat).toFloatArray)
    (vectorNoise (floatRelease gaussian scale) x.data.toList)

theorem floatVectorRelease_normalized (gaussian : Bool) (scale : Rat)
    (hs : 0 < scale) (x : FloatArray) : (floatVectorRelease gaussian scale x).Normalized :=
  Sampler.map_normalized _ _ (vectorNoise_normalized _ (floatRelease_normalized gaussian scale hs) _)

theorem floatVectorKernel_sound [FloatCarrier A] [ExactRatCast Q] (gaussian : Bool) (scale : Rat) (hs : 0 < scale)
    (x y : List A) (d : Q)
    (h : floatVectorClose (if gaussian then 2 else 1) x y d) :
    (continuousFloatMap gaussian scale d).Holds
      (vectorNoise (floatRelease gaussian scale) x).law
      (vectorNoise (floatRelease gaussian scale) y).law := by
  cases hd : ExactRatCast.toRat? d with
  | none =>
    simp only [continuousFloatMap,hd]
    constructor <;> repeat' first | constructor | intro b hb; contradiction
  | some q =>
    rw [floatVectorClose,hd] at h
    obtain ⟨hq,hlen,hc,hcost⟩ := h
    cases gaussian
    · simp only [Bool.false_eq_true,ite_false,pow_one] at hcost
      simp only [continuousFloatMap,hd,Bool.false_eq_true,ite_false]
      exact PrivacyGuarantee.pureDP_sound _ _ _
        (vectorFloatLaplace_bound scale hs _ _ q hq hlen hc hcost)
        (vectorFloatLaplace_bound scale hs _ _ q hq hlen.symm
          (floatVectorCompatible_comm hc) (by rwa [floatVectorCost_comm]))
    · simp only [ite_true,pow_two] at hcost
      simp only [continuousFloatMap,hd,ite_true]
      exact PrivacyGuarantee.zCDP_sound _ _ _
        (vectorFloatGaussian_bound scale hs _ _ q hlen hc hcost)
        (vectorFloatGaussian_bound scale hs _ _ q hlen.symm
          (floatVectorCompatible_comm hc) (by rwa [floatVectorCost_comm]))

theorem floatVectorMap_sound [FloatCarrier A] [ExactRatCast Q] (gaussian : Bool) (scale : Rat) (hs : 0 < scale)
    (finish : List (FloatLib.Floats.Formats.BinaryInterchange.Model
      (FloatCarrier.format (A := A)).val) → B)
    (x y : List A) (d : Q)
    (h : floatVectorClose (if gaussian then 2 else 1) x y d) :
    (continuousFloatMap gaussian scale d).Holds
      (Sampler.map finish (vectorNoise (floatRelease gaussian scale) x)).law
      (Sampler.map finish (vectorNoise (floatRelease gaussian scale) y)).law := by
  apply PrivacyGuarantee.postprocess_sound
  · exact floatVectorKernel_sound gaussian scale hs _ _ d h
  · exact vectorNoise_normalized _ (floatRelease_normalized gaussian scale hs) _
  · exact vectorNoise_normalized _ (floatRelease_normalized gaussian scale hs) _

/-- List carriers share the same verified coordinate kernel as packed binary64. -/
def floatListRelease [FloatCarrier A] (gaussian : Bool) (scale : Rat) (xs : List A) :
    Sampler (List A) :=
  Sampler.map (List.map FloatCarrier.decode) (vectorNoise (floatRelease gaussian scale) xs)

theorem floatListRelease_normalized [FloatCarrier A] (gaussian : Bool) (scale : Rat)
    (hs : 0 < scale) (xs : List A) : (floatListRelease gaussian scale xs).Normalized :=
  Sampler.map_normalized _ _ (vectorNoise_normalized _ (floatRelease_normalized gaussian scale hs) _)

def makeFloatListLaplace [LE A] [FloatCarrier A] [ExactRatCast Q] (domain : VectorDomain (FloatDomain A))
    (metric : L1Distance Q) (hc : domain.elementDomain.nan = false)
    (scale : Rat) (hs : 0 < scale) :
    VerifiedMeasurement (VectorDomain (FloatDomain A)) (L1Distance Q) (List A) where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  eval := floatListRelease false scale
  map := continuousFloatMap false scale
  normalized x _ := floatListRelease_normalized false scale hs x
  private' x y d _ _ h := floatVectorMap_sound false scale hs _ x y d h

def makeFloatListGaussian [LE A] [FloatCarrier A] [ExactRatCast Q] (domain : VectorDomain (FloatDomain A))
    (metric : L2Distance Q) (hc : domain.elementDomain.nan = false)
    (scale : Rat) (hs : 0 < scale) :
    VerifiedMeasurement (VectorDomain (FloatDomain A)) (L2Distance Q) (List A) where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  eval := floatListRelease true scale
  map := continuousFloatMap true scale
  normalized x _ := floatListRelease_normalized true scale hs x
  private' x y d _ _ h := floatVectorMap_sound true scale hs _ x y d h

def makeFloatVectorLaplace [ExactRatCast Q] (domain : FloatArrayDomain) (metric : L1Distance Q)
    (hc : domain.elementDomain.nan = false) (scale : Rat) (hs : 0 < scale) :
    VerifiedMeasurement FloatArrayDomain (L1Distance Q) FloatArray where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  eval := floatVectorRelease false scale
  map := continuousFloatMap false scale
  normalized x _ := floatVectorRelease_normalized false scale hs x
  private' x y d _ _ h := floatVectorMap_sound false scale hs _ x.data.toList y.data.toList d h

def makeFloatVectorGaussian [ExactRatCast Q] (domain : FloatArrayDomain) (metric : L2Distance Q)
    (hc : domain.elementDomain.nan = false) (scale : Rat) (hs : 0 < scale) :
    VerifiedMeasurement FloatArrayDomain (L2Distance Q) FloatArray where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  eval := floatVectorRelease true scale
  map := continuousFloatMap true scale
  normalized x _ := floatVectorRelease_normalized true scale hs x
  private' x y d _ _ h := floatVectorMap_sound true scale hs _ x.data.toList y.data.toList d h

end OpenDP

