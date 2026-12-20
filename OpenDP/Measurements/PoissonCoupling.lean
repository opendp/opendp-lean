module

public import OpenDP.Measurements.PoissonSampling
public meta import Mathlib.Tactic.Ring

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

/-- Expectations of the actual native sampler. The test may be an event
    probability of a subsequent private release. -/
noncomputable def poissonExpectation (num den : Nat) (hd : 0 < den)
    (hn : num ≤ den) (xs : List A) (f : List A → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' ys, (poissonSample num den hd hn xs).law ys * f ys

theorem poissonExpectation_cons (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (x : A) (xs : List A) (f : List A → ℝ≥0∞) :
    poissonExpectation num den hd hn (x::xs) f =
      (Sampler.bernoulli num den hd hn).law false * poissonExpectation num den hd hn xs f +
      (Sampler.bernoulli num den hd hn).law true *
        poissonExpectation num den hd hn xs (fun ys => f (x::ys)) := by
  have hs : (poissonMask num den hd hn (xs.length+1)).law =
      (Sampler.map (fun (b,bs) => b::bs)
        (Sampler.pair (Sampler.bernoulli num den hd hn)
          (poissonMask num den hd hn xs.length))).law := by
    unfold poissonMask
    rw [List.replicate_succ,Sampler.traverse_cons]
  simp only [poissonExpectation,poissonSample,Sampler.map_law_push,Law.push_expectation,
    List.length_cons,hs]
  rw [tsum_prod']
  simp only [Sampler.pair_law,selectMask,mul_assoc,← ENNReal.tsum_mul_left]
  rw [tsum_fintype,Fintype.sum_bool]
  simp [add_comm]

/-- A permutation-invariant test has the same expectation after sampling
    any permutation of the population. No decidable equality on records
    and no distinctness assumption are needed. -/
theorem poissonExpectation_perm (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    {xs ys : List A} (h : xs.Perm ys) (f : List A → ℝ≥0∞)
    (hf : ∀ u v, u.Perm v → f u = f v) :
    poissonExpectation num den hd hn xs f =
      poissonExpectation num den hd hn ys f := by
  induction h generalizing f with
  | nil => rfl
  | cons x _ ih =>
    simp only [poissonExpectation_cons]
    rw [ih f hf,ih (fun zs => f (x::zs)) (fun u v h => hf _ _ (h.cons x))]
  | swap x y zs =>
    have he : (fun ws => f (x::y::ws)) = (fun ws => f (y::x::ws)) := by
      funext ws
      exact hf _ _ (List.Perm.swap y x ws)
    simp only [poissonExpectation_cons,he]
    ring
  | trans _ _ ih₁ ih₂ =>
    exact (ih₁ f hf).trans (ih₂ f hf)

/-- A single inserted record contributes one independent Bernoulli
    mixture, even if the larger population was arbitrarily reordered. -/
theorem poissonRelease_insert (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (x : A) (xs ys : List A) (h : ys.Perm (x::xs))
    (m : List A → Sampler B)
    (hm : ∀ u v, u.Perm v → (m u).law = (m v).law) (z : B) :
    ((poissonSample num den hd hn ys).bind m).law z =
      (Sampler.bernoulli num den hd hn).law false *
        ((poissonSample num den hd hn xs).bind m).law z +
      (Sampler.bernoulli num den hd hn).law true *
        ((poissonSample num den hd hn xs).bind (fun u => m (x::u))).law z := by
  simp only [Sampler.law_bind]
  change poissonExpectation num den hd hn ys (fun u => (m u).law z) = _
  rw [poissonExpectation_perm num den hd hn h _ (fun u v h => congrFun (hm u v h) z)]
  rw [poissonExpectation_cons]
  rfl

/-- The law of a Poisson sample followed by any output kernel. Only the
    native subsampler contributes a finite-tape law here. -/
noncomputable def poissonKernel (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (xs : List A) (p : List A → Law B) : Law B :=
  fun z => poissonExpectation num den hd hn xs (fun u => p u z)

theorem poissonRelease_eq_kernel (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (xs : List A) (m : List A → Sampler B) :
    ((poissonSample num den hd hn xs).bind m).law =
      poissonKernel num den hd hn xs (fun u => (m u).law) := by
  funext z
  exact Sampler.law_bind _ _ _

/-- Event mass of a sampled release is the expectation of conditional event mass. -/
theorem poissonKernel_mass (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (xs : List A) (p : List A → Law B) (event : B → Bool) :
    Law.mass (poissonKernel num den hd hn xs p) event =
      poissonExpectation num den hd hn xs (fun u => Law.mass (p u) event) := by
  unfold Law.mass poissonKernel poissonExpectation
  calc
    _ = ∑' z, ∑' u, if event z then
        (poissonSample num den hd hn xs).law u * p u z else 0 := by
      apply tsum_congr
      intro z
      cases event z <;> simp
    _ = _ := by
      rw [tsum_comm]
      apply tsum_congr
      intro u
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro z
      cases event z <;> simp

/-- Integrate a uniform conditional event bound over the common sample.
    The hypothesis is required only on the support of the sampling law. -/
theorem poissonKernel_bound (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (xs : List A) (m n : List A → Law B) (event : B → Bool)
    (c d : ℝ≥0∞)
    (h : ∀ u, (poissonSample num den hd hn xs).law u ≠ 0 →
      Law.mass (m u) event ≤ c*Law.mass (n u) event+d) :
    Law.mass (poissonKernel num den hd hn xs m) event ≤
      c*Law.mass (poissonKernel num den hd hn xs n) event+d := by
  rw [poissonKernel_mass,poissonKernel_mass]
  unfold poissonExpectation
  let p := (poissonSample num den hd hn xs).law
  have hp : (∑' u, p u) = 1 := poissonSample_normalized num den hd hn xs
  calc
    _ ≤ ∑' u, p u*(c*Law.mass (n u) event+d) := by
      apply tsum_le_tsum
      intro u
      by_cases hu : p u = 0
      · change p u * _ ≤ p u * _
        rw [hu,zero_mul,zero_mul]
      · exact mul_le_mul' le_rfl (h u hu)
    _ = c*(∑' u, p u*Law.mass (n u) event)+d := by
      simp only [mul_add,tsum_add]
      rw [show (∑' u, p u*(c*Law.mass (n u) event)) =
          c*(∑' u, p u*Law.mass (n u) event) by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro u
        ac_rfl, ENNReal.tsum_mul_right,hp,one_mul]

end OpenDP
