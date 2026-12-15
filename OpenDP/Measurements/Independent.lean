module

public import OpenDP.Core
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open scoped ENNReal BigOperators

namespace OpenDP

set_option warningAsError true

open Compact (Sampler)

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

theorem vectorNoise_cons_output (p : A → Sampler B) (x : A) (xs : List A)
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

theorem vectorNoise_length_zero (p : A → Sampler B) (xs : List A) (zs : List B)
    (h : xs.length ≠ zs.length) : (vectorNoise p xs).law zs = 0 := by
  classical
  induction xs generalizing zs with
  | nil =>
    cases zs with
    | nil => simp at h
    | cons z zs => simp [vectorNoise,Sampler.traverse_nil,Sampler.law_pure]
  | cons x xs ih =>
    cases zs with
    | nil =>
      exact vectorNoise_nil_output p x xs
    | cons z zs =>
      rw [vectorNoise_cons_output,ih zs (by simpa using h),mul_zero]

theorem vectorNoise_fin (p : A → Sampler B) {n : Nat}
    (x : Fin n → A) (z : Fin n → B) :
    (vectorNoise p (List.ofFn x)).law (List.ofFn z) = ∏ i, (p (x i)).law (z i) := by
  classical
  induction n with
  | zero => simp [vectorNoise,Sampler.traverse_nil,Sampler.law_pure]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,vectorNoise_cons_output,Fin.prod_univ_succ]
    rw [ih]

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

/-- The Rényi moment of independent coordinate releases factors,
    so coordinate zCDP costs add for any input and output carrier. -/
theorem vectorZCDPWith (p q : A → Sampler B) (cost : A → A → Rat)
    (r : List A → List A → Rat) (zero : r [] [] = 0)
    (add : ∀ a b xs ys, r (a::xs) (b::ys) = cost a b + r xs ys)
    (x y : List A) (h : x.length = y.length)
    (bound : ∀ a b, (a,b) ∈ x.zip y → ZCDP.Holds (cost a b) (p a).law (q b).law) :
    ZCDP.Holds (r x y) (vectorNoise p x).law (vectorNoise q y).law := by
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
      let f (z : List B) := (vectorNoise p (a::xs)).law z ^ alpha *
        (vectorNoise q (b::ys)).law z ^ (1-alpha)
      change (∑' z, f z) ≤ _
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
      rw [he,hr]
      exact hp.2.2 alpha ha

theorem vectorZCDP (p : A → Sampler B) (cost : A → A → Rat)
    (r : List A → List A → Rat) (zero : r [] [] = 0)
    (add : ∀ a b xs ys, r (a::xs) (b::ys) = cost a b + r xs ys)
    (x y : List A) (h : x.length = y.length)
    (bound : ∀ a b, (a,b) ∈ x.zip y → ZCDP.Holds (cost a b) (p a).law (p b).law) :
    ZCDP.Holds (r x y) (vectorNoise p x).law (vectorNoise p y).law :=
  vectorZCDPWith p p cost r zero add x y h bound

theorem ZCDP.pure_self (a : B) (rho : Rat) (hr : 0 ≤ rho) :
    ZCDP.Holds rho (Sampler.pure a).law (Sampler.pure a).law := by
  classical
  refine ⟨hr,fun z => ⟨ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _),
    ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _)⟩,?_⟩
  intro alpha ha
  have he : (∑' z : B,
      (Sampler.pure a).law z ^ alpha * (Sampler.pure a).law z ^ (1-alpha)) = 1 := by
    rw [tsum_eq_single a]
    · simp [Sampler.law_pure]
    · intro b hb
      simp [Sampler.law_pure, hb, ENNReal.zero_rpow_of_pos (show 0 < alpha by linarith)]
  rw [he,← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  calc
    (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp ((rho : ℝ)*alpha*(alpha-1)) :=
      Real.exp_le_exp.mpr (mul_nonneg (mul_nonneg (by exact_mod_cast hr) (by linarith)) (by linarith))

end OpenDP
