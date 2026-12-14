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

end OpenDP
