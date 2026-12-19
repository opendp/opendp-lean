module

public import OpenDP.Probability.Definitions

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP

theorem Law.push_expectation (p : Law A) (f : A → B) (w : B → ℝ≥0∞) :
    (∑' b, p.push f b*w b) = ∑' x,p x*w (f x) := by
  classical
  unfold Law.push
  simp only [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  apply tsum_congr
  intro x
  rw [tsum_eq_single (f x)]
  · simp
  · intro b hb
    simp [Ne.symm hb]

theorem Law.push_probability (p : Law A) (hp : p.IsProbability) (f : A → B) :
    (p.push f).IsProbability := by
  simpa only [Law.IsProbability,mul_one] using
    (p.push_expectation f (fun _ => 1)).trans (by simpa only [mul_one] using (show (∑' x,p x) = 1 from hp))

theorem Law.push_mixture (d : Rat) (p q : Law A) (f : A → B) :
    (Law.mixture d p q).push f = Law.mixture d (p.push f) (q.push f) := by
  classical
  funext b
  unfold Law.push Law.mixture
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← tsum_add]
  apply tsum_congr
  intro x
  by_cases h : f x = b <;> simp [h]

theorem Law.push_mass_le_one (p : Law A) (hp : p.IsProbability) (f : A → B) (b : B) :
    p.push f b ≤ 1 :=
  (le_tsum (p.push f) b).trans (p.push_probability hp f).le

/-- A nonzero pushed outcome has a nonzero-mass preimage. -/
theorem Law.exists_of_push_ne_zero (p : Law A) (f : A → B) (b : B) (h : p.push f b ≠ 0) :
    ∃ a, f a = b ∧ p a ≠ 0 := by
  classical
  by_contra no
  apply h
  unfold Law.push
  exact tsum_eq_zero_iff.mpr fun a => by
    by_cases he : f a = b
    · simp [he,show p a = 0 from by by_contra ha; exact no ⟨a,he,ha⟩]
    · simp [he]

/-- A nonzero mass after binding has a supported intermediate outcome. -/
theorem Law.exists_of_bind_ne_zero (p : Law A) (f : A → Law B) (b : B) (h : p.bind f b ≠ 0) :
    ∃ a, p a ≠ 0 ∧ f a b ≠ 0 := by
  classical
  by_contra no
  apply h
  exact tsum_eq_zero_iff.mpr fun a => by
    by_cases ha : p a = 0
    · rw [ha,zero_mul]
    · rw [show f a b = 0 from by by_contra hb; exact no ⟨a,ha,hb⟩,mul_zero]

/-- Pointwise multiplicative domination is preserved by deterministic postprocessing. -/
theorem Law.push_le_mul (p q : Law A) (f : A → B) (c : ℝ≥0∞)
    (h : ∀ a, p a ≤ c*q a) (b : B) :
    p.push f b ≤ c*q.push f b := by
  classical
  unfold Law.push
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro a
  by_cases he : f a = b
  · simpa only [he,ite_true] using h a
  · simp [he]

/-- Mixture weights distribute through event mass. -/
theorem Law.mixture_mass (delta : Rat) (good bad : Law A) (event : A → Bool) :
    (Law.mixture delta good bad).mass event =
      (1 - slack delta)*good.mass event + slack delta*bad.mass event := by
  unfold Law.mass
  calc
    _ = ∑' x, ((1 - slack delta)*(if event x then good x else 0) +
        slack delta*(if event x then bad x else 0)) := by
      apply tsum_congr
      intro x
      cases hx : event x <;> simp [Law.mixture]
    _ = _ := by rw [tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left]

theorem Law.mass_le_one_of_probability (p : Law A) (hp : p.IsProbability) (event : A → Bool) :
    p.mass event ≤ 1 := by
  rw [← hp]
  unfold Law.mass
  apply tsum_le_tsum
  intro x
  cases hx : event x <;> simp [hx]

theorem Law.product_probability (p : Law A) (r : Law B)
    (hp : p.IsProbability) (hr : r.IsProbability) : (p.product r).IsProbability := by
  unfold Law.IsProbability Law.product
  rw [tsum_prod']
  simp only [ENNReal.tsum_mul_left]
  change (∑' a, p a * (∑' b, r b)) = 1
  rw [show (∑' b, r b) = 1 from hr]
  simpa only [mul_one] using (show (∑' a, p a) = 1 from hp)

/-- Summation commutes with subtracting a dominated finite-mass function.
    Cancel the common finite mass rather than subtracting infinite sums. -/
theorem sum_dominated_residual (p g : A → ℝ≥0∞) (hg : (∑' a, g a) ≠ ∞)
    (h : ∀ a, g a ≤ p a) :
    (∑' a, (p a - g a)) = (∑' a, p a) - ∑' a, g a := by
  have he : (∑' a, g a) + (∑' a, (p a-g a)) = ∑' a, p a := by
    rw [← tsum_add]
    apply tsum_congr
    intro a
    rw [add_comm]
    exact tsub_add_cancel_of_le (h a)
  have hl : (∑' a, g a) ≤ ∑' a, p a := tsum_le_tsum h
  apply (ENNReal.add_right_inj hg).mp
  rw [he,add_comm (∑' a, g a),tsub_add_cancel_of_le hl]

/-- A normalized law has finite point masses. -/
theorem Law.point_ne_top (p : Law A) (h : p.IsProbability) (x : A) : p x ≠ ∞ := by
  apply ne_top_of_le_ne_top (show (1 : ℝ≥0∞) ≠ ∞ by simp)
  rw [← h]
  exact le_tsum p x

theorem Law.dirac_probability (a : A) : (Law.dirac a).IsProbability := by
  classical
  unfold Law.IsProbability Law.dirac
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    simp [hb]

theorem Law.bind_probability (p : Law A) (f : A → Law B)
    (hp : p.IsProbability) (hf : ∀ a, (f a).IsProbability) :
    (p.bind f).IsProbability := by
  change (∑' b, ∑' a, p a * f a b) = 1
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_left,
    show ∀ a, (∑' b, f a b) = 1 from hf, mul_one]
  exact hp

theorem Law.dirac_bind (a : A) (f : A → Law B) :
    (Law.dirac a).bind f = f a := by
  classical
  funext b
  change (∑' x, Law.dirac a x * f x b) = f a b
  rw [tsum_eq_single a]
  · simp [Law.dirac]
  · intro x hx
    simp [Law.dirac,hx]

/-- A deterministic continuation is a pushforward. -/
theorem Law.bind_dirac (p : Law A) (f : A → B) :
    p.bind (fun a => Law.dirac (f a)) = p.push f := by
  classical
  funext b
  unfold Law.bind Law.dirac Law.push
  apply tsum_congr
  intro a
  by_cases h : f a = b
  · subst b
    simp
  · have hn : b ≠ f a := Ne.symm h
    simp [h,hn]

/-- Only states of nonzero weight constrain a conditional continuation. -/
theorem Law.bind_congr_support (p : Law A) (f g : A → Law B)
    (agree : ∀ a, p a ≠ 0 → f a = g a) : p.bind f = p.bind g := by
  funext b
  unfold Law.bind
  apply tsum_congr
  intro a
  by_cases h : p a = 0
  · simp [h]
  · rw [agree a h]

theorem Law.bind_assoc (p : Law A) (f : A → Law B) (g : B → Law C) :
    (p.bind f).bind g = p.bind (fun a => (f a).bind g) := by
  funext c
  change (∑' b : B, (∑' a : A, p a * f a b) * g b c) =
    ∑' a : A, p a * ∑' b : B, f a b * g b c
  calc
    _ = ∑' b : B, ∑' a : A, p a * (f a b * g b c) := by
      apply tsum_congr
      intro b
      rw [← ENNReal.tsum_mul_right]
      exact tsum_congr (fun a => mul_assoc _ _ _)
    _ = ∑' a : A, ∑' b : B, p a * (f a b * g b c) := tsum_comm
    _ = _ := by
      apply tsum_congr
      intro a
      rw [ENNReal.tsum_mul_left]

theorem Law.push_bind (p : Law A) (f : A → B) (g : B → Law C) :
    (p.push f).bind g = p.bind (g ∘ f) := by
  funext c
  exact p.push_expectation f (fun b => g b c)

/-- Two deterministic changes of state coordinates compose. -/
theorem Law.push_comp (p : Law A) (f : A → B) (g : B → C) :
    Law.push (Law.push p f) g = Law.push p (g ∘ f) := by
  classical
  funext c
  change (∑' b, if g b = c then p.push f b else 0) =
    ∑' a, if g (f a) = c then p a else 0
  have h := p.push_expectation f (fun b => if g b = c then 1 else 0)
  simpa only [mul_ite,mul_one,mul_zero] using h

theorem Law.push_id (p : Law A) : p.push id = p := by
  classical
  funext a
  unfold Law.push
  rw [tsum_eq_single a]
  · simp
  · intro t ht
    simp [ht]

theorem Law.dirac_push (a : A) (f : A → B) :
    Law.push (Law.dirac a) f = Law.dirac (f a) := by
  rw [← Law.bind_dirac,Law.dirac_bind]

theorem Law.bind_point_bound (p q : Law A) (f g : A → Law B)
    (m n : ℝ≥0∞) (hp : ∀ a, p a ≤ m * q a)
    (hf : ∀ a b, f a b ≤ n * g a b) (b : B) :
    p.bind f b ≤ (m*n) * q.bind g b := by
  change (∑' a, p a * f a b) ≤ (m*n) * ∑' a, q a * g a b
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro a
  calc
    _ ≤ (m * q a) * (n * g a b) := mul_le_mul' (hp a) (hf a b)
    _ = _ := by ac_rfl

/-- Integrate a conditional event probability against the initial law. -/
theorem Law.bind_mass (p : Law A) (f : A → Law B) (event : B → Bool) :
    (p.bind f).mass event = ∑' a, p a * (f a).mass event := by
  unfold Law.mass
  calc
    _ = ∑' b : B, ∑' a : A, p a * (if event b then f a b else 0) := by
      apply tsum_congr
      intro b
      cases event b <;> simp [Law.bind]
    _ = ∑' a : A, ∑' b : B, p a * (if event b then f a b else 0) := tsum_comm
    _ = _ := by
      apply tsum_congr
      intro a
      rw [ENNReal.tsum_mul_left]

/-- Pointwise domination of discrete laws implies domination of every event. -/
theorem Law.mass_le_mul (p q : Law A) (m : ℝ≥0∞)
    (h : ∀ a, p a ≤ m * q a) (event : A → Bool) :
    p.mass event ≤ m * q.mass event := by
  unfold Law.mass
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro a
  cases he : event a
  · simp [he]
  · simpa [he] using h a

/-- The event formulation includes all singleton events. -/
theorem Law.point_le_mul (p q : Law A) (m : ℝ≥0∞)
    (h : ∀ event, p.mass event ≤ m * q.mass event) (a : A) :
    p a ≤ m * q a := by
  classical
  have singleton (r : Law A) : r.mass (fun b => decide (b = a)) = r a := by
    unfold Law.mass
    rw [tsum_eq_single a]
    · simp
    · intro b hb
      simp [hb]
  simpa only [singleton] using h (fun b => decide (b = a))

/-- Event mass under a pushforward is the mass of the preimage. -/
theorem Law.push_mass (p : Law A) (f : A → B) (event : B → Bool) :
    (p.push f).mass event = p.mass (event ∘ f) := by
  have h := p.push_expectation f (fun b => if event b then 1 else 0)
  simpa only [Law.mass,Function.comp_apply,mul_ite,mul_one,mul_zero] using h

end OpenDP
