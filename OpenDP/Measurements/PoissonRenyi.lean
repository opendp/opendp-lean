module

public import OpenDP.Measurements.PoissonRelease
public meta import Mathlib.Tactic.Ring
public meta import Mathlib.Tactic.Linarith

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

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

end OpenDP
