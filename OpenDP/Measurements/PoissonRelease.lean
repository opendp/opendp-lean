module

public import OpenDP.Measurements.PoissonCoupling
public import OpenDP.Measurements.Amplification

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

/-- A sequential release need only be normalized on reachable samples. -/
theorem poissonKernel_normalized [Domain D] (domain : VectorDomain D)
    (hsize : domain.size = none) (num den : Nat) (hd : 0 < den)
    (hn : num ≤ den) (xs : List (Domain.Carrier D))
    (m : List (Domain.Carrier D) → Law B)
    (hx : Domain.member domain xs)
    (hm : ∀ u, Domain.member domain u → (m u).IsProbability) :
    (poissonKernel num den hd hn xs m).IsProbability := by
  change (∑' z, ∑' u, (poissonSample num den hd hn xs).law u * m u z) = 1
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_left]
  calc
    _ = ∑' u, (poissonSample num den hd hn xs).law u := by
      apply tsum_congr
      intro u
      by_cases hu : (poissonSample num den hd hn xs).law u = 0
      · simp [hu]
      · rw [show (∑' z, m u z) = 1 from
          hm u (poissonSample_member domain hsize num den hd hn xs u hx hu),mul_one]
    _ = 1 := poissonSample_normalized num den hd hn xs

theorem poissonRelease_normalized [Domain D] (domain : VectorDomain D)
    (hsize : domain.size = none) (num den : Nat) (hd : 0 < den)
    (hn : num ≤ den) (xs : List (Domain.Carrier D))
    (m : List (Domain.Carrier D) → Sampler B)
    (hx : Domain.member domain xs)
    (hm : ∀ u, Domain.member domain u → (m u).Normalized) :
    ((poissonSample num den hd hn xs).bind m).Normalized := by
  change Law.IsProbability ((poissonSample num den hd hn xs).bind m).law
  rw [poissonRelease_eq_kernel]
  exact poissonKernel_normalized domain hsize num den hd hn xs _ hx hm

/-- Restrict permutation invariance to the domain rather than assuming
    anything about the behavior of the underlying release outside it. -/
theorem poissonExpectation_perm_member [Domain D] (domain : VectorDomain D)
    (hsize : domain.size = none) (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (xs ys : List (Domain.Carrier D)) (hx : Domain.member domain xs)
    (h : xs.Perm ys) (f : List (Domain.Carrier D) → ℝ≥0∞)
    (hf : ∀ u v, u.Perm v → Domain.member domain u → f u = f v) :
    poissonExpectation num den hd hn xs f = poissonExpectation num den hd hn ys f := by
  classical
  have permMember {u v : List (Domain.Carrier D)} (hp : u.Perm v)
      (hu : Domain.member domain u) : Domain.member domain v := by
    refine ⟨by simp [hsize],?_⟩
    intro a ha
    exact hu.2 a (hp.mem_iff.mpr ha)
  let g : List (Domain.Carrier D) → ℝ≥0∞ :=
    fun u => if Domain.member domain u then f u else 0
  have hg : ∀ u v, u.Perm v → g u = g v := by
    intro u v hp
    by_cases hu : Domain.member domain u
    · simp [g,hu,permMember hp hu,hf u v hp hu]
    · have hv : ¬Domain.member domain v := fun hv => hu (permMember hp.symm hv)
      simp [g,hu,hv]
  have he (u : List (Domain.Carrier D)) (hu : Domain.member domain u) :
      poissonExpectation num den hd hn u f = poissonExpectation num den hd hn u g := by
    unfold poissonExpectation
    apply tsum_congr
    intro v
    by_cases hv : (poissonSample num den hd hn u).law v = 0
    · simp [hv]
    · simp [g,poissonSample_member domain hsize num den hd hn u v hu hv]
  rw [he xs hx,he ys (permMember h hx)]
  exact poissonExpectation_perm num den hd hn h g hg

theorem poissonKernel_perm_member [Domain D] (domain : VectorDomain D)
    (hsize : domain.size = none) (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (xs ys : List (Domain.Carrier D)) (hx : Domain.member domain xs)
    (h : xs.Perm ys) (p : List (Domain.Carrier D) → Law B)
    (hp : ∀ u v, u.Perm v → Domain.member domain u → p u = p v) :
    poissonKernel num den hd hn xs p = poissonKernel num den hd hn ys p := by
  funext z
  exact poissonExpectation_perm_member domain hsize num den hd hn xs ys hx h
    (fun u => p u z) (fun u v huv hu => congrFun (hp u v huv hu) z)

/-- Exact Bernoulli weights coincide with the rational mixture coefficient. -/
theorem poissonKernel_cons_mixture (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (x : A) (xs : List A) (p : List A → Law B) :
    poissonKernel num den hd hn (x::xs) p =
      Law.mixture ((num : Rat)/den) (poissonKernel num den hd hn xs p)
        (poissonKernel num den hd hn xs (fun u => p (x::u))) := by
  have hden : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hd
  have hle : (num : ℝ) ≤ (den : ℝ) := by exact_mod_cast hn
  have ht : (Sampler.bernoulli num den hd hn).law true = slack ((num : Rat)/den) := by
    rw [Sampler.bernoulli_true]
    unfold slack
    push_cast
    rw [ENNReal.ofReal_div_of_pos hden]
    simp
  have hf : (Sampler.bernoulli num den hd hn).law false = 1-slack ((num : Rat)/den) := by
    rw [Sampler.bernoulli_false]
    unfold slack
    push_cast
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (div_nonneg (by positivity) hden.le)]
    have he : (1 : ℝ)-(num : ℝ)/den = ((den-num : Nat) : ℝ)/den := by
      rw [Nat.cast_sub hn]
      rw [sub_div,div_self hden.ne']
    rw [he,ENNReal.ofReal_div_of_pos hden]
    simp
  funext z
  change poissonExpectation num den hd hn (x::xs) (fun u => p u z) = _
  rw [poissonExpectation_cons,ht,hf]
  rfl

end OpenDP
