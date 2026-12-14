module

public import OpenDP.Measurements.PoissonPrivacy
public import OpenDP.Measurements.AmplificationNumerics
public meta import Mathlib.Tactic.Ring
public meta import Mathlib.Tactic.Linarith

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Coarsening a shared latent draw bounds the output moment by the
    expectation of the conditional moments. Only reachable latent
    values need normalized conditional laws. Keeping the expectation,
    rather than its supremum, retains the sampling probabilities. -/
theorem renyiMoment_commonWeights (w : Law A) (f g : A → Law B)
    (hw : w.IsProbability)
    (hf : ∀ x, w x ≠ 0 → (f x).IsProbability)
    (hg : ∀ x, w x ≠ 0 → (g x).IsProbability)
    (a : ℝ) (ha : 1 < a) :
    (∑' y, (∑' x, w x*f x y)^a*(∑' x, w x*g x y)^(1-a)) ≤
      ∑' x, w x*(∑' y, f x y^a*g x y^(1-a)) := by
  let q : Law B := fun y => ∑' x, w x*g x y
  have hq : q.IsProbability := by
    change (∑' y, ∑' x, w x*g x y) = 1
    rw [tsum_comm]
    simp only [ENNReal.tsum_mul_left]
    calc
      _ = ∑' x, w x := by
        apply tsum_congr
        intro x
        by_cases hx : w x = 0
        · simp [hx]
        · rw [show (∑' y, g x y) = 1 from hg x hx,mul_one]
      _ = 1 := hw
  calc
    _ ≤ ∑' y, ∑' x, (w x*f x y)^a*(w x*g x y)^(1-a) := by
      apply tsum_le_tsum
      intro y
      exact renyiMoment_coarsen (fun x => w x*f x y) (fun x => w x*g x y)
        a ha (q.point_ne_top hq y)
    _ = _ := by
      rw [tsum_comm]
      apply tsum_congr
      intro x
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro y
      by_cases hx : w x = 0
      · simp [hx,ENNReal.zero_rpow_of_pos (by linarith : 0 < a)]
      · have hwf := w.point_ne_top hw x
        rw [ENNReal.mul_rpow_of_ne_top hwf ((f x).point_ne_top (hf x hx) y),
          ENNReal.mul_rpow_of_ne_top hwf ((g x).point_ne_top (hg x hx) y)]
        calc
          _ = (w x^a*w x^(1-a))*(f x y^a*g x y^(1-a)) := by ac_rfl
          _ = _ := by
            rw [← ENNReal.rpow_add _ _ hx hwf,show a+(1-a)=1 by ring,ENNReal.rpow_one]

/-- Specialize the shared latent draw to a sample from a common
    population. This inequality is valid for both orientations. -/
theorem poissonRelease_moment (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (xs : List A) (f g : List A → Sampler B)
    (hf : ∀ u, (poissonSample num den hd hn xs).law u ≠ 0 → (f u).Normalized)
    (hg : ∀ u, (poissonSample num den hd hn xs).law u ≠ 0 → (g u).Normalized)
    (a : ℝ) (ha : 1 < a) :
    (∑' y, ((poissonSample num den hd hn xs).bind f).law y^a*
      ((poissonSample num den hd hn xs).bind g).law y^(1-a)) ≤
      poissonExpectation num den hd hn xs
        (fun u => ∑' y, (f u).law y^a*(g u).law y^(1-a)) := by
  simp only [Sampler.law_bind,poissonExpectation]
  exact renyiMoment_commonWeights (poissonSample num den hd hn xs).law
    (fun u => (f u).law) (fun u => (g u).law)
    (poissonSample_normalized num den hd hn xs) hf hg a ha

/-- Joint convexity of the exponentiated Rényi divergence, with the
    same mixture weights in both laws. -/
theorem renyiMoment_mixture (rate : Rat) (p r q s : Law B)
    (_hrate : 0 ≤ rate) (hrate1 : rate ≤ 1)
    (hp : p.IsProbability) (hr : r.IsProbability)
    (hq : q.IsProbability) (hs : s.IsProbability)
    (a : ℝ) (ha : 1 < a) :
    (∑' y, (Law.mixture rate p r) y^a*(Law.mixture rate q s) y^(1-a)) ≤
      (1-slack rate)*(∑' y, p y^a*q y^(1-a))+
        slack rate*(∑' y, r y^a*s y^(1-a)) := by
  let w : Law Bool := fun b => if b then slack rate else 1-slack rate
  have hle : slack rate ≤ 1 := by
    unfold slack
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hrate1)
  have hw : w.IsProbability := by
    unfold Law.IsProbability
    rw [tsum_fintype,Fintype.sum_bool]
    simp only [w,ite_true,Bool.false_eq_true,ite_false]
    simpa only [add_comm] using tsub_add_cancel_of_le hle
  have h := renyiMoment_commonWeights w
    (fun b => if b then r else p) (fun b => if b then s else q) hw
    (fun b _ => by cases b <;> simp [hp,hr])
    (fun b _ => by cases b <;> simp [hq,hs]) a ha
  have hf (y : B) : (∑' b, w b*(if b then r else p) y) = Law.mixture rate p r y := by
    rw [tsum_fintype,Fintype.sum_bool]
    simp [w,Law.mixture,add_comm]
  have hg (y : B) : (∑' b, w b*(if b then s else q) y) = Law.mixture rate q s y := by
    rw [tsum_fintype,Fintype.sum_bool]
    simp [w,Law.mixture,add_comm]
  rw [show (∑' y, (∑' b, w b*(if b then r else p) y)^a*
      (∑' b, w b*(if b then s else q) y)^(1-a)) =
      ∑' y, (Law.mixture rate p r) y^a*(Law.mixture rate q s) y^(1-a)
    from tsum_congr (fun y => by rw [hf,hg])] at h
  have hsum : (∑' b : Bool, w b*(∑' y, (if b then r else p) y^a*
      (if b then s else q) y^(1-a))) =
      (1-slack rate)*(∑' y, p y^a*q y^(1-a))+
        slack rate*(∑' y, r y^a*s y^(1-a)) := by
    rw [tsum_fintype,Fintype.sum_bool]
    simp [w,add_comm]
  rw [hsum] at h
  exact h

/-- A normalized law has unit moment against itself, including its
    zero-mass points. -/
theorem poissonMoment_refl (p : Law B) (hp : p.IsProbability)
    (a : ℝ) (ha : 1 < a) : (∑' y, p y^a*p y^(1-a)) = 1 := by
  calc
    _ = ∑' y, p y := by
      apply tsum_congr
      intro y
      by_cases hy : p y = 0
      · simp [hy,ENNReal.zero_rpow_of_pos (by linarith : 0 < a)]
      · rw [← ENNReal.rpow_add _ _ hy (p.point_ne_top hp y),
          show a+(1-a)=1 by ring,ENNReal.rpow_one]
    _ = 1 := hp

/-- A first, all-real-order amplification bound. The two ordered
    moments are distinct; neither is inferred from the other. This
    convexity bound does not claim the tighter integer-order formula. -/
theorem renyiMoment_poisson (rate : Rat) (p r : Law B)
    (hrate : 0 ≤ rate) (hrate1 : rate ≤ 1)
    (hp : p.IsProbability) (hr : r.IsProbability)
    (a : ℝ) (ha : 1 < a) :
    (∑' y, (Law.mixture rate p r) y^a*p y^(1-a)) ≤
      1-slack rate+slack rate*(∑' y, r y^a*p y^(1-a)) ∧
    (∑' y, p y^a*(Law.mixture rate p r) y^(1-a)) ≤
      1-slack rate+slack rate*(∑' y, p y^a*r y^(1-a)) := by
  have he : Law.mixture rate p p = p := by
    have hle : slack rate ≤ 1 := by
      unfold slack
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hrate1)
    funext y
    unfold Law.mixture
    rw [← add_mul,tsub_add_cancel_of_le hle,one_mul]
  have hf := renyiMoment_mixture rate p r p p hrate hrate1 hp hr hp hp a ha
  have hb := renyiMoment_mixture rate p p p r hrate hrate1 hp hp hp hr a ha
  rw [he,poissonMoment_refl p hp a ha,mul_one] at hf hb
  exact ⟨hf,hb⟩

/-- A uniform conditional moment bound also holds after forgetting
    the shared sample. -/
theorem poissonRelease_moment_le (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (xs : List A) (f g : List A → Sampler B)
    (hf : ∀ u, (poissonSample num den hd hn xs).law u ≠ 0 → (f u).Normalized)
    (hg : ∀ u, (poissonSample num den hd hn xs).law u ≠ 0 → (g u).Normalized)
    (a : ℝ) (ha : 1 < a) (M : ℝ≥0∞)
    (hM : ∀ u, (poissonSample num den hd hn xs).law u ≠ 0 →
      (∑' y, (f u).law y^a*(g u).law y^(1-a)) ≤ M) :
    (∑' y, ((poissonSample num den hd hn xs).bind f).law y^a*
      ((poissonSample num den hd hn xs).bind g).law y^(1-a)) ≤ M := by
  apply (poissonRelease_moment num den hd hn xs f g hf hg a ha).trans
  unfold poissonExpectation
  calc
    _ ≤ ∑' u, (poissonSample num den hd hn xs).law u*M := by
      apply tsum_le_tsum
      intro u
      by_cases hu : (poissonSample num den hd hn xs).law u = 0
      · simp [hu]
      · exact mul_le_mul' le_rfl (hM u hu)
    _ = M := by rw [ENNReal.tsum_mul_right,poissonSample_normalized num den hd hn xs,one_mul]

/-- At order two the forward mixture moment is a quadratic polynomial.
    All terms on the right are nonnegative for rates in [0,1]. -/
theorem poissonMomentTwo_forward_point (q p r : ℝ) (hp : 0 < p) :
    ((1-q)*p+q*r)^2/p =
      (1-q)^2*p+2*q*(1-q)*r+q^2*(r^2/p) := by
  field_simp [ne_of_gt hp]
  ring

/-- The reverse moment has a quadratic remainder as well. Bounding its
    denominator below by (1-q)*p avoids a lower likelihood-ratio bound.
    The extra linear term cancels when summed over probability laws. -/
theorem poissonMomentTwo_reverse_point (q p r : ℝ)
    (hq : 0 ≤ q) (hq1 : q < 1) (hp : 0 < p) (hr : 0 ≤ r) :
    let k := q^2/(1-q)
    p^2/((1-q)*p+q*r)+(q+2*k)*r ≤ (1+q+k)*p+k*(r^2/p) := by
  dsimp only
  let w := (1-q)*p+q*r
  have hq' : 0 < 1-q := sub_pos.mpr hq1
  have hw : 0 < w := add_pos_of_pos_of_nonneg (mul_pos hq' hp) (mul_nonneg hq hr)
  have hden : (1-q)*p ≤ w := le_add_of_nonneg_right (mul_nonneg hq hr)
  have hrem : q^2*(r-p)^2/w ≤ q^2*(r-p)^2/((1-q)*p) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hq' hp) hden
  have he : p^2/w = p-q*(r-p)+q^2*(r-p)^2/w := by
    dsimp [w]
    field_simp [ne_of_gt (show 0 < (1-q)*p+q*r from hw)]
    ring
  rw [he]
  calc
    _ ≤ (p-q*(r-p)+q^2*(r-p)^2/((1-q)*p))+(q+2*(q^2/(1-q)))*r := by
      dsimp [w] at hrem
      linarith only [hrem]
    _ = _ := by
      field_simp [ne_of_gt hp,ne_of_gt hq']
      ring

private theorem momentTwo_div (p r : ℝ≥0∞) :
    r^(2 : ℝ)*p^(1-(2 : ℝ)) = r^2/p := by
  rw [ENNReal.rpow_two,show (1-(2 : ℝ)) = -1 by norm_num,
    ENNReal.rpow_neg_one,div_eq_mul_inv]

/-- Lift the quadratic pointwise bounds, including zero-probability
    outcomes. Finite child moments imply the needed support inclusion. -/
theorem poissonMomentTwo_laws (q : Rat) (p r : Law B)
    (hq : 0 ≤ q) (hq1 : q < 1)
    (hp : p.IsProbability) (hr : r.IsProbability)
    (M : ℝ≥0∞) (hM : M ≠ ∞)
    (hm : (∑' y, r y^(2 : ℝ)*p y^(1-(2 : ℝ))) ≤ M) :
    let k := (q : ℝ)^2/(1-(q : ℝ))
    let w := Law.mixture q p r
    (∑' y, w y^(2 : ℝ)*p y^(1-(2 : ℝ))) ≤
      ENNReal.ofReal ((1-(q : ℝ))^2+2*(q : ℝ)*(1-(q : ℝ)))+
        ENNReal.ofReal ((q : ℝ)^2)*M ∧
    (∑' y, p y^(2 : ℝ)*w y^(1-(2 : ℝ)))+
      ENNReal.ofReal ((q : ℝ)+2*k) ≤ ENNReal.ofReal (1+(q : ℝ)+k)+ENNReal.ofReal k*M := by
  dsimp only
  let t : ℝ := q
  let k := t^2/(1-t)
  let w := Law.mixture q p r
  have ht : 0 ≤ t := by dsimp [t]; exact_mod_cast hq
  have ht1 : t < 1 := by dsimp [t]; exact_mod_cast hq1
  have ht' : 0 < 1-t := sub_pos.mpr ht1
  have hk : 0 ≤ k := div_nonneg (sq_nonneg _) ht'.le
  have hmoment (y : B) : r y^2/p y ≠ ∞ := by
    apply ne_top_of_le_ne_top hM
    rw [← momentTwo_div]
    exact (le_tsum (fun y => r y^(2 : ℝ)*p y^(1-(2 : ℝ))) y).trans hm
  have habs (y : B) (hy : p y = 0) : r y = 0 := by
    by_contra hz
    have h := hmoment y
    rw [hy,div_eq_mul_inv,ENNReal.inv_zero] at h
    simp [hz] at h
  have hwt (y : B) :
      w y = ENNReal.ofReal ((1-t)*(p y).toReal+t*(r y).toReal) := by
    unfold w Law.mixture slack
    change (1-ENNReal.ofReal t)*p y+ENNReal.ofReal t*r y = _
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ ht,
      ENNReal.ofReal_add (mul_nonneg ht'.le ENNReal.toReal_nonneg)
        (mul_nonneg ht ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul ht'.le,ENNReal.ofReal_mul ht,
      ENNReal.ofReal_toReal (p.point_ne_top hp y),ENNReal.ofReal_toReal (r.point_ne_top hr y)]
  have hf (y : B) :
      w y^2/p y =
        ENNReal.ofReal ((1-t)^2)*p y+
        ENNReal.ofReal (2*t*(1-t))*r y+ENNReal.ofReal (t^2)*(r y^2/p y) := by
    by_cases hy : p y = 0
    · simp [hy,habs y hy,w,Law.mixture]
    have hp' : 0 < (p y).toReal := ENNReal.toReal_pos hy (p.point_ne_top hp y)
    have h := congrArg ENNReal.ofReal (poissonMomentTwo_forward_point t _ (r y).toReal hp')
    rw [ENNReal.ofReal_div_of_pos hp',ENNReal.ofReal_pow (by positivity),← hwt,
      ENNReal.ofReal_toReal (p.point_ne_top hp y),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_mul (by positivity : 0 ≤ 2*t*(1-t)),
      ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_div_of_pos hp',
      ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (p.point_ne_top hp y),ENNReal.ofReal_toReal (r.point_ne_top hr y)] at h
    exact h
  have hb (y : B) :
      p y^2/w y+ENNReal.ofReal (t+2*k)*r y ≤
        ENNReal.ofReal (1+t+k)*p y+ENNReal.ofReal k*(r y^2/p y) := by
    by_cases hy : p y = 0
    · simp [hy,habs y hy,w,Law.mixture]
    have hp' : 0 < (p y).toReal := ENNReal.toReal_pos hy (p.point_ne_top hp y)
    have hw' : 0 < (1-t)*(p y).toReal+t*(r y).toReal :=
      add_pos_of_pos_of_nonneg (mul_pos ht' hp') (mul_nonneg ht ENNReal.toReal_nonneg)
    have h := ENNReal.ofReal_le_ofReal
      (poissonMomentTwo_reverse_point t _ (r y).toReal ht ht1 hp' ENNReal.toReal_nonneg)
    change ENNReal.ofReal ((p y).toReal^2/((1-t)*(p y).toReal+t*(r y).toReal)+
      (t+2*k)*(r y).toReal) ≤ ENNReal.ofReal ((1+t+k)*(p y).toReal+
        k*((r y).toReal^2/(p y).toReal)) at h
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_div_of_pos hw',ENNReal.ofReal_pow ENNReal.toReal_nonneg,← hwt,
      ENNReal.ofReal_mul (by positivity : 0 ≤ t+2*k),
      ENNReal.ofReal_add (by positivity : 0 ≤ (1+t+k)*(p y).toReal)
        (mul_nonneg hk (by positivity : 0 ≤ (r y).toReal^2/(p y).toReal)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 1+t+k),ENNReal.ofReal_mul hk,
      ENNReal.ofReal_div_of_pos hp',ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (p.point_ne_top hp y),ENNReal.ofReal_toReal (r.point_ne_top hr y)] at h
    exact h
  have hm' : (∑' y, r y^2/p y) ≤ M := by
    simpa only [momentTwo_div] using hm
  simp only [momentTwo_div]
  constructor
  · calc
      _ = ∑' y, (ENNReal.ofReal ((1-t)^2)*p y+
          ENNReal.ofReal (2*t*(1-t))*r y+ENNReal.ofReal (t^2)*(r y^2/p y)) :=
        tsum_congr hf
      _ ≤ _ := by
        simp only [tsum_add,ENNReal.tsum_mul_left]
        rw [show (∑' y, p y) = 1 from hp,show (∑' y, r y) = 1 from hr,mul_one,mul_one]
        rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity : 0 ≤ 2*t*(1-t))]
        exact add_le_add le_rfl (mul_le_mul' le_rfl hm')
  · calc
      _ = ∑' y, (p y^2/w y+ENNReal.ofReal (t+2*k)*r y) := by
        rw [tsum_add,ENNReal.tsum_mul_left,show (∑' y, r y) = 1 from hr,mul_one]
      _ ≤ ∑' y, (ENNReal.ofReal (1+t+k)*p y+ENNReal.ofReal k*(r y^2/p y)) :=
        tsum_le_tsum hb
      _ ≤ _ := by
        simp only [tsum_add,ENNReal.tsum_mul_left]
        rw [show (∑' y, p y) = 1 from hp,mul_one]
        exact add_le_add le_rfl (mul_le_mul' le_rfl hm')

/-- For rates at most one half, both directions have a common
    quadratic moment bound. At larger rates the ordinary convexity
    bound is at least as good. -/
theorem poissonMomentTwo_bound (q : Rat) (p r : Law B)
    (hq : 0 ≤ q) (hq1 : q ≤ 1/2)
    (hp : p.IsProbability) (hr : r.IsProbability)
    (M : ℝ) (hM : 1 ≤ M)
    (hm : (∑' y, r y^(2 : ℝ)*p y^(1-(2 : ℝ))) ≤ ENNReal.ofReal M) :
    let k := (q : ℝ)^2/(1-(q : ℝ))
    let w := Law.mixture q p r
    (∑' y, w y^(2 : ℝ)*p y^(1-(2 : ℝ))) ≤ ENNReal.ofReal (1+k*(M-1)) ∧
    (∑' y, p y^(2 : ℝ)*w y^(1-(2 : ℝ))) ≤ ENNReal.ofReal (1+k*(M-1)) := by
  dsimp only
  let t : ℝ := q
  let k := t^2/(1-t)
  have ht : 0 ≤ t := by dsimp [t]; exact_mod_cast hq
  have ht1 : t ≤ 1/2 := by
    dsimp [t]
    have h : (2 : Rat)*q ≤ 1 := by linarith
    have h' : (2 : ℝ)*(q : ℝ) ≤ 1 := by exact_mod_cast h
    linarith
  have ht' : 0 < 1-t := by linarith
  have hk : 0 ≤ k := div_nonneg (sq_nonneg _) ht'.le
  have hk2 : t^2 ≤ k := by
    dsimp [k]
    apply (le_div_iff₀ ht').mpr
    nlinarith [mul_nonneg (sq_nonneg t) ht]
  have h := poissonMomentTwo_laws q p r hq (by linarith) hp hr
    (ENNReal.ofReal M) (by simp) hm
  change _ ≤ ENNReal.ofReal ((1-t)^2+2*t*(1-t))+
      ENNReal.ofReal (t^2)*ENNReal.ofReal M ∧
    _+ENNReal.ofReal (t+2*k) ≤ ENNReal.ofReal (1+t+k)+ENNReal.ofReal k*ENNReal.ofReal M at h
  constructor
  · apply h.1.trans
    rw [← ENNReal.ofReal_mul (sq_nonneg t),
      ← ENNReal.ofReal_add (by positivity : 0 ≤ (1-t)^2+2*t*(1-t))
        (mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ M))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = 1+t^2*(M-1) := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hk2 (sub_nonneg.mpr hM))
  · apply (ENNReal.add_le_add_iff_right (by simp : ENNReal.ofReal (t+2*k) ≠ ∞)).mp
    apply h.2.trans
    rw [← ENNReal.ofReal_mul hk,← ENNReal.ofReal_add (by positivity : 0 ≤ 1+t+k)
      (mul_nonneg hk (by linarith : 0 ≤ M)),
      ← ENNReal.ofReal_add (by positivity : 0 ≤ 1+k*(M-1))
        (by positivity : 0 ≤ t+2*k)]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    exact le_rfl


/-- Ordered moments of the two actual releases on a population and
    its extension by one record. Uniform child certificates are only
    used on valid sampled populations. -/
theorem poissonRelease_neighbor_parts [Domain D]
    (m : VerifiedMeasurement (VectorDomain D) SymmetricDistance B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (x : Domain.Carrier D) (xs : List (Domain.Carrier D))
    (hx : Domain.member m.inputDomain.elementDomain x)
    (hxs : Domain.member m.inputDomain xs) :
    let p : Law B := ((poissonSample num den hd hn xs).bind m.eval).law
    let r : Law B := ((poissonSample num den hd hn xs).bind (fun u => m.eval (x::u))).law
    p.IsProbability ∧ r.IsProbability ∧
      ∀ (a : ℝ) (_ha : 1 < a) (M : ℝ≥0∞),
        (∀ u v, Domain.member m.inputDomain u → Domain.member m.inputDomain v →
          SymmetricClose u v 1 → (∑' y, (m.eval u).law y^a*(m.eval v).law y^(1-a)) ≤ M) →
        (∑' y, r y^a*p y^(1-a)) ≤ M ∧ (∑' y, p y^a*r y^(1-a)) ≤ M := by
  dsimp only
  have hcons (u : List (Domain.Carrier D)) (hu : Domain.member m.inputDomain u) :
      Domain.member m.inputDomain (x::u) := by
    refine ⟨by simp [hsize],?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · simpa [h] using hx
    · exact hu.2 y h
  let p : Law B := ((poissonSample num den hd hn xs).bind m.eval).law
  let r : Law B := ((poissonSample num den hd hn xs).bind (fun u => m.eval (x::u))).law
  have hp : p.IsProbability :=
    poissonRelease_normalized m.inputDomain hsize num den hd hn xs m.eval hxs m.normalized
  have hr : r.IsProbability :=
    poissonRelease_normalized m.inputDomain hsize num den hd hn xs
      (fun u => m.eval (x::u)) hxs (fun u hu => m.normalized _ (hcons u hu))
  have hbase (u : List (Domain.Carrier D))
      (hu : (poissonSample num den hd hn xs).law u ≠ 0) : Domain.member m.inputDomain u :=
    poissonSample_member _ hsize _ _ hd hn xs u hxs hu
  have hnorm (u : List (Domain.Carrier D))
      (hu : (poissonSample num den hd hn xs).law u ≠ 0) : (m.eval u).Normalized :=
    m.normalized _ (hbase u hu)
  have hnorm' (u : List (Domain.Carrier D))
      (hu : (poissonSample num den hd hn xs).law u ≠ 0) : (m.eval (x::u)).Normalized :=
    m.normalized _ (hcons u (hbase u hu))
  refine ⟨hp,hr,?_⟩
  intro a ha M hM
  have hrp : (∑' y, r y^a*p y^(1-a)) ≤ M := by
    apply poissonRelease_moment_le num den hd hn xs (fun u => m.eval (x::u)) m.eval
      hnorm' hnorm a ha M
    intro u hu
    have hc : SymmetricClose (x::u) u 1 :=
      ⟨u,[x],[],by simpa using (List.perm_append_comm : ([x]++u).Perm (u++[x])),by simp,by simp⟩
    exact hM _ _ (hcons u (hbase u hu)) (hbase u hu) hc
  have hpr : (∑' y, p y^a*r y^(1-a)) ≤ M := by
    apply poissonRelease_moment_le num den hd hn xs m.eval (fun u => m.eval (x::u))
      hnorm hnorm' a ha M
    intro u hu
    have hc : SymmetricClose u (x::u) 1 :=
      ⟨u,[],[x],by simp,by simpa using (List.perm_append_comm : ([x]++u).Perm (u++[x])),by simp⟩
    exact hM _ _ (hbase u hu) (hcons u (hbase u hu)) hc
  exact ⟨hrp,hpr⟩

theorem poissonRelease_neighbor_moment [Domain D]
    (m : VerifiedMeasurement (VectorDomain D) SymmetricDistance B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (a : ℝ) (ha : 1 < a) (M : ℝ≥0∞)
    (hM : ∀ u v, Domain.member m.inputDomain u → Domain.member m.inputDomain v →
      SymmetricClose u v 1 → (∑' y, (m.eval u).law y^a*(m.eval v).law y^(1-a)) ≤ M)
    (N : ℝ≥0∞)
    (hAmp : ∀ p r : Law B, p.IsProbability → r.IsProbability →
      (∑' y, r y^a*p y^(1-a)) ≤ M → (∑' y, p y^a*r y^(1-a)) ≤ M →
      (∑' y, (Law.mixture ((num : Rat)/den) p r) y^a*p y^(1-a)) ≤ N ∧
      (∑' y, p y^a*(Law.mixture ((num : Rat)/den) p r) y^(1-a)) ≤ N)
    (x : Domain.Carrier D) (xs : List (Domain.Carrier D))
    (hx : Domain.member m.inputDomain.elementDomain x)
    (hxs : Domain.member m.inputDomain xs) :
    let p : Law B := ((poissonSample num den hd hn xs).bind m.eval).law
    let r : Law B := ((poissonSample num den hd hn (x::xs)).bind m.eval).law
    (∑' y, r y^a*p y^(1-a)) ≤ N ∧
      (∑' y, p y^a*r y^(1-a)) ≤ N := by
  dsimp only
  rw [poissonRelease_cons_mixture]
  obtain ⟨hp,hr,hparts⟩ := poissonRelease_neighbor_parts m hsize num den hd hn x xs hx hxs
  obtain ⟨hrp,hpr⟩ := hparts a ha M hM
  exact hAmp _ _ hp hr hrp hpr

/-- Transfer a relation on release laws from a single insertion/deletion
    and reflexive pairs to all unit symmetric-distance pairs. -/
theorem poissonRelease_unit_relation [Domain D]
    (m : VerifiedMeasurement (VectorDomain D) SymmetricDistance B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hzero : (m.map (0 : Nat)).forward.zeroBound = true)
    (H : Law B → Law B → Prop)
    (hrefl : ∀ p : Law B, p.IsProbability → H p p)
    (hneighbor : ∀ x xs, Domain.member m.inputDomain.elementDomain x →
      Domain.member m.inputDomain xs →
      let p := ((poissonSample num den hd hn xs).bind m.eval).law
      let r := ((poissonSample num den hd hn (x::xs)).bind m.eval).law
      H r p ∧ H p r)
    (xs ys : List (Domain.Carrier D))
    (hx : Domain.member m.inputDomain xs) (hy : Domain.member m.inputDomain ys)
    (hxy : SymmetricClose xs ys 1) :
    H ((poissonSample num den hd hn xs).bind m.eval).law
      ((poissonSample num den hd hn ys).bind m.eval).law := by
  let release (u : List (Domain.Carrier D)) : Law B :=
    ((poissonSample num den hd hn u).bind m.eval).law
  have perm (u v : List (Domain.Carrier D)) (hu : Domain.member m.inputDomain u)
      (h : u.Perm v) : release u = release v :=
    poissonRelease_perm_member _ hsize _ _ hd hn u v hu h m.eval (m.perm_law hzero hsize)
  obtain ⟨c,u,v,hxu,hyv,hlen⟩ := hxy
  have hc : Domain.member m.inputDomain c := by
    refine ⟨by simp [hsize],?_⟩
    intro z hz
    exact hx.2 z (hxu.mem_iff.mpr (List.mem_append_left _ hz))
  change H (release xs) (release ys)
  rw [perm xs (c++u) hx hxu,perm ys (c++v) hy hyv]
  cases u with
  | nil =>
    cases v with
    | nil =>
      simp only [List.append_nil]
      exact hrefl (release c) (poissonRelease_normalized _ hsize _ _ hd hn c m.eval hc m.normalized)
    | cons b bs =>
      have hbs : bs = [] := List.length_eq_zero_iff.mp (by change 0 + (bs.length+1) ≤ 1 at hlen; omega)
      subst bs
      have hb : Domain.member m.inputDomain.elementDomain b :=
        hy.2 b (hyv.mem_iff.mpr (by simp))
      have hmem : Domain.member m.inputDomain (c++[b]) := by
        refine ⟨by simp [hsize],?_⟩
        intro z hz
        exact hy.2 z (hyv.mem_iff.mpr hz)
      simp only [List.append_nil]
      rw [perm (c++[b]) (b::c) hmem (by exact List.perm_append_comm.trans (List.Perm.refl _))]
      exact (hneighbor b c hb hc).2
  | cons b bs =>
    have hbs : bs = [] := List.length_eq_zero_iff.mp (by change bs.length+1+v.length ≤ 1 at hlen; omega)
    have hv : v = [] := List.length_eq_zero_iff.mp (by change bs.length+1+v.length ≤ 1 at hlen; omega)
    subst bs
    subst v
    have hb : Domain.member m.inputDomain.elementDomain b :=
      hx.2 b (hxu.mem_iff.mpr (by simp))
    have hmem : Domain.member m.inputDomain (c++[b]) := by
      refine ⟨by simp [hsize],?_⟩
      intro z hz
      exact hx.2 z (hxu.mem_iff.mpr hz)
    simp only [List.append_nil]
    rw [perm (c++[b]) (b::c) hmem (by exact List.perm_append_comm.trans (List.Perm.refl _))]
    exact (hneighbor b c hb hc).1

/-- All pairs at unit symmetric distance are permutations of a common
    population and at most one inserted record. The equal-population
    case has moment one. -/
theorem poissonRelease_unit_moment [Domain D]
    (m : VerifiedMeasurement (VectorDomain D) SymmetricDistance B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hzero : (m.map (0 : Nat)).forward.zeroBound = true)
    (a : ℝ) (ha : 1 < a) (M : ℝ≥0∞)
    (hM : ∀ u v, Domain.member m.inputDomain u → Domain.member m.inputDomain v →
      SymmetricClose u v 1 → (∑' y, (m.eval u).law y^a*(m.eval v).law y^(1-a)) ≤ M)
    (N : ℝ≥0∞)
    (hAmp : ∀ p r : Law B, p.IsProbability → r.IsProbability →
      (∑' y, r y^a*p y^(1-a)) ≤ M → (∑' y, p y^a*r y^(1-a)) ≤ M →
      (∑' y, (Law.mixture ((num : Rat)/den) p r) y^a*p y^(1-a)) ≤ N ∧
      (∑' y, p y^a*(Law.mixture ((num : Rat)/den) p r) y^(1-a)) ≤ N)
    (hN : 1 ≤ N)
    (xs ys : List (Domain.Carrier D))
    (hx : Domain.member m.inputDomain xs) (hy : Domain.member m.inputDomain ys)
    (hxy : SymmetricClose xs ys 1) :
    (∑' z, ((poissonSample num den hd hn xs).bind m.eval).law z^a*
      ((poissonSample num den hd hn ys).bind m.eval).law z^(1-a)) ≤ N := by
  apply poissonRelease_unit_relation m hsize num den hd hn hzero
    (fun p r => (∑' z, p z^a*r z^(1-a)) ≤ N) ?_ ?_ xs ys hx hy hxy
  · intro p hp
    rw [poissonMoment_refl p hp a ha]
    exact hN
  · exact poissonRelease_neighbor_moment m hsize num den hd hn a ha M hM N hAmp

/-- Select the stronger proven moment coefficient at order two,
    retaining the original real-order convexity bound elsewhere. -/
def poissonRenyiRate (q a : Rat) : Rat :=
  if a = 2 ∧ q ≤ 1/2 then q^2/(1-q) else q

theorem poissonRenyiRate_bounds (q a : Rat) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ poissonRenyiRate q a ∧ poissonRenyiRate q a ≤ 1 := by
  unfold poissonRenyiRate
  split
  next h =>
    have hd : 0 < 1-q := by linarith [h.2]
    refine ⟨div_nonneg (sq_nonneg _) hd.le,?_⟩
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg hq (sub_nonneg.mpr h.2)]
  next _ => exact ⟨hq,hq1⟩

theorem poissonRenyiMoment_bound (q a : Rat) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (ha : 1 < a) (M : ℝ) (hM : 1 ≤ M)
    (p r : Law B) (hp : p.IsProbability) (hr : r.IsProbability)
    (hf : (∑' y, r y^(a : ℝ)*p y^(1-(a : ℝ))) ≤ ENNReal.ofReal M)
    (hb : (∑' y, p y^(a : ℝ)*r y^(1-(a : ℝ))) ≤ ENNReal.ofReal M) :
    let t := slack (poissonRenyiRate q a)
    (∑' y, (Law.mixture q p r) y^(a : ℝ)*p y^(1-(a : ℝ))) ≤ 1-t+t*ENNReal.ofReal M ∧
    (∑' y, p y^(a : ℝ)*(Law.mixture q p r) y^(1-(a : ℝ))) ≤ 1-t+t*ENNReal.ofReal M := by
  dsimp only
  unfold poissonRenyiRate
  split
  next h =>
    obtain ⟨rfl,hqhalf⟩ := h
    let k : Rat := q^2/(1-q)
    have hk := poissonRenyiRate_bounds q 2 hq hq1
    have hk' : 0 ≤ k ∧ k ≤ 1 := by
      rw [poissonRenyiRate,ite_eq_left ⟨rfl,hqhalf⟩] at hk
      exact hk
    have hk0 : 0 ≤ (k : ℝ) := by exact_mod_cast hk'.1
    have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast hk'.2
    have he : 1-slack k+slack k*ENNReal.ofReal M =
        ENNReal.ofReal (1+(k : ℝ)*(M-1)) := by
      unfold slack
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ hk0,
        ← ENNReal.ofReal_mul hk0,← ENNReal.ofReal_add (sub_nonneg.mpr hk1)
          (mul_nonneg hk0 (by linarith : 0 ≤ M))]
      congr 1
      ring
    change _ ≤ 1-slack k+slack k*ENNReal.ofReal M ∧
      _ ≤ 1-slack k+slack k*ENNReal.ofReal M
    rw [he]
    have hf' : (∑' y, r y^(2 : ℝ)*p y^(1-(2 : ℝ))) ≤ ENNReal.ofReal M := by
      simpa only [Rat.cast_ofNat] using hf
    have h := poissonMomentTwo_bound q p r hq hqhalf hp hr M hM hf'
    simpa [k,Rat.cast_div,Rat.cast_pow,Rat.cast_sub] using h
  next _ =>
    have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have h := renyiMoment_poisson q p r hq hq1 hp hr (a : ℝ) ha'
    exact ⟨h.1.trans (add_le_add le_rfl (mul_le_mul' le_rfl hf)),
      h.2.trans (add_le_add le_rfl (mul_le_mul' le_rfl hb))⟩

/-- Reuse the scalar amplification kernel on the log moment, not on
    the Rényi divergence. The only floating-point rounding is at the
    output boundary. -/
def poissonRenyiUpper (q a g : Rat) : Rat :=
  poissonEpsilonUpper q ((a-1)*g)/(a-1)

theorem poissonRenyiUpper_sound (q a g : Rat) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (ha : 1 < a) (hg : 0 ≤ g) :
    0 ≤ poissonRenyiUpper q a g ∧
      1-slack q+slack q*ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(g : ℝ))) ≤
        ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(poissonRenyiUpper q a g : ℝ))) := by
  have hpos : 0 < a-1 := sub_pos.mpr ha
  have h := poissonEpsilonUpper_sound q ((a-1)*g) hq hq1
    (mul_nonneg hpos.le hg)
  refine ⟨div_nonneg h.1 hpos.le,?_⟩
  have hq' : 0 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1' : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  have hpos' : 0 < (a : ℝ)-1 := by exact_mod_cast hpos
  have he : ((a : ℝ)-1)*(poissonRenyiUpper q a g : ℝ) =
      (poissonEpsilonUpper q ((a-1)*g) : ℝ) := by
    unfold poissonRenyiUpper
    push_cast
    field_simp
  rw [he]
  unfold slack
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ hq',
    ← ENNReal.ofReal_mul hq',← ENNReal.ofReal_add (sub_nonneg.mpr hq1')
      (mul_nonneg hq' (Real.exp_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  push_cast at h
  linarith [h.2]

/-- Transform an exact Rényi curve pointwise. Invalid orders and
    unavailable child bounds produce infinity, not a finite claim. -/
def poissonRenyiPoint (q a : Rat) (v : Numerics.Binary64) : Numerics.Binary64 :=
  match Model.toRat? v with
  | some g => if 1 < a ∧ 0 ≤ g then Numerics.roundUp (poissonRenyiUpper q a g)
      else Model.posInf FloatFormat.binary64
  | none => Model.posInf FloatFormat.binary64

def poissonRenyiCurveWithRate (rate : Rat → Rat) (c : Curve) : Curve := fun xs => do
  let ys ← c xs
  return Vector.ofFn fun i =>
    match Model.toRat? xs[i.val] with
    | some a => poissonRenyiPoint (rate a) a ys[i.val]
    | none => Model.posInf FloatFormat.binary64

def poissonRenyiCurve (q : Rat) (c : Curve) : Curve :=
  poissonRenyiCurveWithRate (poissonRenyiRate q) c

/-- Certify a pointwise moment transformation independently of the
    sampling law or choice of good-law witnesses. -/
theorem poissonRenyiCurveWithRate_sound (rate : Rat → Rat) (c : Curve)
    (p r : Law B) (hp : p.IsProbability) (hr : r.IsProbability)
    (hRate : ∀ a : Rat, 1 < a → 0 ≤ rate a ∧ rate a ≤ 1)
    (hMoment : ∀ inputs vs, c inputs = some vs → ∀ (i : Fin inputs.size) (a : Rat),
      Model.toRat? inputs[i.val] = some a → 1 < a → ∀ g : Rat,
      Model.toRat? vs[i.val] = some g → 0 ≤ g →
      (∑' z, p z^(a : ℝ)*r z^(1-(a : ℝ))) ≤
        1-slack (rate a)+slack (rate a)*ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(g : ℝ)))) :
    RenyiCoreHolds (poissonRenyiCurveWithRate rate c) p r := by
  refine ⟨fun z => ⟨p.point_ne_top hp z,r.point_ne_top hr z⟩,?_⟩
  intro inputs outputs hout i a ha ha1
  unfold poissonRenyiCurveWithRate at hout
  cases hv : c inputs with
  | none => simp [hv] at hout
  | some vs =>
    have he : (Vector.ofFn fun j : Fin inputs.size =>
        match Model.toRat? inputs[j.val] with
        | some b => poissonRenyiPoint (rate b) b vs[j.val]
        | none => Model.posInf FloatFormat.binary64) = outputs := by
      simpa [hv] using hout
    have hi : outputs[i.val] = poissonRenyiPoint (rate a) a vs[i.val] := by
      rw [← he,Vector.getElem_ofFn,show Model.toRat? inputs[i.val] = some a from ha]
    dsimp only
    rw [hi]
    have hinf : Model.isNaN (Model.posInf FloatFormat.binary64) = false ∧
        0 ≤ Model.toEReal (Model.posInf FloatFormat.binary64) ∧
        ∀ g : ℝ, Model.toEReal (Model.posInf FloatFormat.binary64) ≤ (g : EReal) →
          (∑' z, p z^(a : ℝ)*r z^(1-(a : ℝ))) ≤
            ENNReal.ofReal (Real.exp (((a : ℝ)-1)*g)) := by
      refine ⟨Model.isNaN_posInf _,?_,?_⟩
      · rw [Model.toEReal_posInf _ (by decide)]
        exact le_top
      · intro g hg
        rw [Model.toEReal_posInf _ (by decide)] at hg
        simp at hg
    unfold poissonRenyiPoint
    cases hg : Model.toRat? vs[i.val] with
    | none => exact hinf
    | some g =>
      by_cases hg0 : 0 ≤ g
      · simp only [ha1,hg0,and_self,ite_true]
        have hrate := hRate a ha1
        have hnum := poissonRenyiUpper_sound (rate a) a g hrate.1 hrate.2 ha1 hg0
        refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),?_,?_⟩
        · exact (show (0 : EReal) ≤ ((poissonRenyiUpper (rate a) a g : ℝ) : EReal) by
            exact_mod_cast hnum.1).trans (Numerics.roundUp_sound _)
        intro b hb
        have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
        have hb' : (poissonRenyiUpper (rate a) a g : ℝ) ≤ b := by
          exact_mod_cast (Numerics.roundUp_sound (poissonRenyiUpper (rate a) a g)).trans hb
        exact ((hMoment inputs vs hv i a ha ha1 g hg hg0).trans hnum.2).trans
          (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr ha'.le))))
      · simp only [hg0,and_false,ite_false]
        exact hinf

/-- A finite reported child moment is transferred to every unit-distance
    pair of sampled releases. Infinite child bounds remain vacuous. -/
theorem poissonRenyiCurve_sound [Domain D]
    (m : VerifiedMeasurement (VectorDomain D) SymmetricDistance B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hzero : (m.map (0 : Nat)).forward.zeroBound = true)
    (c : Curve) (hc : (m.map (1 : Nat)).forward.exactRenyi = some c)
    (xs ys : List (Domain.Carrier D))
    (hx : Domain.member m.inputDomain xs) (hy : Domain.member m.inputDomain ys)
    (hxy : SymmetricClose xs ys 1) :
    RenyiCoreHolds (poissonRenyiCurve ((num : Rat)/den) c)
      ((poissonSample num den hd hn xs).bind m.eval).law
      ((poissonSample num den hd hn ys).bind m.eval).law := by
  let q : Rat := (num : Rat)/den
  let p : Law B := ((poissonSample num den hd hn xs).bind m.eval).law
  let r : Law B := ((poissonSample num den hd hn ys).bind m.eval).law
  have hp : p.IsProbability :=
    poissonRelease_normalized _ hsize _ _ hd hn xs m.eval hx m.normalized
  have hr : r.IsProbability :=
    poissonRelease_normalized _ hsize _ _ hd hn ys m.eval hy m.normalized
  have hq : 0 ≤ q := div_nonneg (by positivity) (by positivity)
  have hq1 : q ≤ 1 :=
    (div_le_one (by exact_mod_cast hd : (0 : Rat) < den)).mpr (by exact_mod_cast hn)
  change RenyiCoreHolds (poissonRenyiCurveWithRate (poissonRenyiRate q) c) p r
  apply poissonRenyiCurveWithRate_sound _ _ _ _ hp hr
    (fun a _ => poissonRenyiRate_bounds q a hq hq1)
  intro inputs vs hv i a ha ha1 g hg hg0
  let rate := poissonRenyiRate q a
  have hrate := poissonRenyiRate_bounds q a hq hq1
  have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hg' : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg0
  have hM : 1 ≤ ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(g : ℝ))) := by
    calc
      1 = ENNReal.ofReal (Real.exp 0) := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_nonneg (sub_nonneg.mpr ha'.le) hg'))
  have hbase (u v : List (Domain.Carrier D)) (hu : Domain.member m.inputDomain u)
      (hv' : Domain.member m.inputDomain v) (huv : SymmetricClose u v 1) :
      (∑' z, (m.eval u).law z^(a : ℝ)*(m.eval v).law z^(1-(a : ℝ))) ≤
        ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(g : ℝ))) := by
    have h := (m.map (1 : Nat)).forward.exactRenyi_sound _ _
      (m.private' u v (1 : Nat) hu hv' huv).1
      (m.normalized u hu) (m.normalized v hv') c hc
    exact (h.2 inputs vs hv i a ha ha1).2.2 (g : ℝ)
      (decode_epsilon _ _ hg).le
  let M := Real.exp (((a : ℝ)-1)*(g : ℝ))
  let N := 1-slack rate+slack rate*ENNReal.ofReal M
  have hM' : 1 ≤ M := by
    dsimp [M]
    simpa using Real.exp_le_exp.mpr (mul_nonneg (sub_nonneg.mpr ha'.le) hg')
  have hN : 1 ≤ N := by
    have hs : slack rate ≤ 1 := by
      unfold slack
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hrate.2)
    change 1 ≤ 1-slack rate+slack rate*ENNReal.ofReal M
    calc
      _ = 1-slack rate+slack rate := (tsub_add_cancel_of_le hs).symm
      _ ≤ _ := add_le_add le_rfl (by simpa using mul_le_mul' (le_rfl : slack rate ≤ slack rate) hM)
  have hunit := poissonRelease_unit_moment m hsize num den hd hn hzero
    (a : ℝ) ha' (ENNReal.ofReal M) hbase N
    (fun p r hp hr hf hb => poissonRenyiMoment_bound q a hq hq1 ha1 M hM' p r hp hr hf hb)
    hN xs ys hx hy hxy
  exact hunit

end OpenDP
