import OpenDP
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.NormNum

open scoped ENNReal
set_option warningAsError true

namespace OpenDP.Dynamic.Multi

/-- Exact rational slack, and a multiplicative likelihood bound rather
    than its logarithm. The integer ratio is deliberately restricted in
    this experiment; it is not the final reporting representation. -/
structure Budget where
  ratio : Nat
  delta : Rat

abbrev Budget.Valid (b : Budget) : Prop :=
  1 ≤ b.ratio ∧ 0 ≤ b.delta ∧ b.delta ≤ 1

noncomputable def slack (d : Rat) : ℝ≥0∞ :=
  ENNReal.ofReal (d : ℝ)

def Budget.Holds (b : Budget) (p q : Law A) : Prop :=
  b.Valid ∧ ∀ event : A → Bool,
    p.mass event ≤ (b.ratio : ℝ≥0∞) * q.mass event + slack b.delta ∧
    q.mass event ≤ (b.ratio : ℝ≥0∞) * p.mass event + slack b.delta

def Normalized (p : Law A) : Prop := ∑' a, p a = 1

/-- A latent mixture, not conditioning on an event in the output type.
    This distinction matters after a many-to-one postprocessing. -/
def Mix (d : Rat) (p good bad : Law A) : Prop :=
  Normalized good ∧ Normalized bad ∧
    ∀ a, p a = (1 - slack d) * good a + slack d * bad a

/-- Apply a discrete kernel to a law. This is mathematical, not a
    second executable probabilistic computation type. -/
noncomputable def kernel (p : Law A) (k : A → Law B) : Law B :=
  fun b => ∑' a, p a * k a b

theorem kernel_normalized (p : Law A) (k : A → Law B)
    (hp : Normalized p) (hk : ∀ a, Normalized (k a)) :
    Normalized (kernel p k) := by
  unfold Normalized kernel
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left, show ∀ a, (∑' b, k a b) = 1 from hk, mul_one]
  exact hp

/-- Applying the same kernel to all three laws preserves latent mixtures.
    This is why the witness is a subdistribution, not an output event. -/
theorem Mix.applyKernel (d : Rat) (p g b : Law A) (k : A → Law B)
    (h : Mix d p g b) (hk : ∀ a, Normalized (k a)) :
    Mix d (kernel p k) (kernel g k) (kernel b k) := by
  refine ⟨kernel_normalized g k h.1 hk, kernel_normalized b k h.2.1 hk, ?_⟩
  intro x
  unfold kernel
  simp only [h.2.2, add_mul, mul_assoc, ENNReal.tsum_add, ENNReal.tsum_mul_left]

noncomputable def dirac (b : B) : Law B := by
  classical
  exact fun x => if x = b then 1 else 0

theorem dirac_normalized (b : B) : Normalized (dirac b) := by
  classical
  unfold Normalized dirac
  rw [tsum_eq_single b]
  · simp
  · intro x hx
    simp [hx]

noncomputable def push (p : Law A) (f : A → B) : Law B :=
  kernel p (fun a => dirac (f a))

theorem push_mass (p : Law A) (f : A → B) (event : B → Bool) :
    (push p f).mass event = p.mass (event ∘ f) := by
  classical
  unfold push kernel Law.mass
  calc
    _ = ∑' b, ∑' a, if event b then p a * dirac (f a) b else 0 := by
      apply tsum_congr
      intro b
      cases event b <;> simp
    _ = ∑' a, ∑' b, if event b then p a * dirac (f a) b else 0 := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro a
      rw [tsum_eq_single (f a)]
      · simp [dirac]
      · intro b hb
        simp [dirac, hb]

theorem Budget.postprocess (b : Budget) (p q : Law A) (f : A → B)
    (h : b.Holds p q) : b.Holds (push p f) (push q f) := by
  refine ⟨h.1, fun event => ?_⟩
  rw [push_mass, push_mass]
  exact h.2 (event ∘ f)

/-- Integer-order likelihood moments. An order n entry bounds
    exp((n-1)*epsilon(n)). The ENNReal conventions handle zero masses.
    All entries must hold on the same pair of normalized laws. -/
noncomputable def moment (n : Nat) (p q : Law A) : ℝ≥0∞ :=
  ∑' a, p a ^ n / q a ^ (n-1)

def Moments (bounds : List (Nat × Rat)) (p q : Law A) : Prop :=
  ∀ entry ∈ bounds, 2 ≤ entry.1 ∧ 1 ≤ entry.2 ∧
    moment entry.1 p q ≤ slack entry.2 ∧
    moment entry.1 q p ≤ slack entry.2

def ApproxMoments (bounds : List (Nat × Rat)) (d : Rat) (p q : Law A) : Prop :=
  0 ≤ d ∧ d ≤ 1 ∧
    (d = 1 ∨ ∃ pg qg pb qb : Law A,
      Mix d p pg pb ∧ Mix d q qg qb ∧ Moments bounds pg qg)

/-- Concatenating moment bounds is valid if the witnesses are shared.
    No converse is provided for two independent approximate certificates. -/
theorem moments_append (g h : List (Nat × Rat)) (p q : Law A) :
    Moments (g ++ h) p q ↔ Moments g p q ∧ Moments h p q := by
  simp only [Moments, List.mem_append]
  constructor
  · intro H
    exact ⟨fun e he => H e (Or.inl he), fun e he => H e (Or.inr he)⟩
  · rintro ⟨hg,hh⟩ e (he | he)
    · exact hg e he
    · exact hh e he

/-- A common witness supports all requested orders at once. -/
theorem approxMoments_append (g h : List (Nat × Rat)) (d : Rat)
    (p q pg qg pb qb : Law A)
    (hl : 0 ≤ d) (hu : d ≤ 1)
    (hp : Mix d p pg pb) (hq : Mix d q qg qb)
    (hg : Moments g pg qg) (hh : Moments h pg qg) :
    ApproxMoments (g ++ h) d p q :=
  ⟨hl, hu, Or.inr ⟨pg,qg,pb,qb,hp,hq,(moments_append g h pg qg).mpr ⟨hg,hh⟩⟩⟩

/-- A small closed family for the architectural experiment. A finite
    list of integer orders is NOT a certificate for every real order. -/
inductive Fact where
  | approxDP (b : Budget)
  | renyiMoments (bounds : List (Nat × Rat)) (delta : Rat)

def Fact.Holds (f : Fact) (p q : Law A) : Prop :=
  match f with
  | .approxDP b => b.Holds p q
  | .renyiMoments bounds d => ApproxMoments bounds d p q

abbrev Guarantee := List Fact

def Guarantee.Holds (g : Guarantee) (p q : Law A) : Prop :=
  ∀ f ∈ g, f.Holds p q

def multiDP : Measure :=
  ⟨Guarantee, fun p q g => g.Holds p q⟩

theorem holds_append (g h : Guarantee) (p q : Law A) :
    (g ++ h).Holds p q ↔ g.Holds p q ∧ h.Holds p q := by
  simp only [Guarantee.Holds, List.mem_append]
  constructor
  · intro H
    exact ⟨fun f hf => H f (Or.inl hf), fun f hf => H f (Or.inr hf)⟩
  · rintro ⟨hg, hh⟩ f (hf | hf)
    · exact hg f hf
    · exact hh f hf

/-- Conservative reporting: only a sufficient certificate may pass.
    A failed check does not mean the mechanism violates the budget. -/
def Budget.allows (b : Budget) (g : Guarantee) : Bool :=
  decide (1 ≤ b.ratio ∧ 0 ≤ b.delta ∧ b.delta ≤ 1) &&
    g.any (fun f => match f with
      | .approxDP c => decide (c.ratio ≤ b.ratio ∧ c.delta ≤ b.delta)
      | .renyiMoments _ _ => false)

theorem Budget.allows_sound (b : Budget) (g : Guarantee) (p q : Law A)
    (hg : g.Holds p q) (h : b.allows g = true) : b.Holds p q := by
  unfold Budget.allows at h
  have h' : _ ∧ _ := Bool.and_eq_true_iff.mp h
  obtain ⟨hv, ha⟩ := h'
  obtain ⟨f, hf, hc⟩ := List.any_eq_true.mp ha
  cases f with
  | renyiMoments bounds d => contradiction
  | approxDP c =>
    have hc' : c.ratio ≤ b.ratio ∧ c.delta ≤ b.delta := of_decide_eq_true hc
    have hm : (c.ratio : ℝ≥0∞) ≤ (b.ratio : ℝ≥0∞) := by exact_mod_cast hc'.1
    have hd : slack c.delta ≤ slack b.delta := by
      apply ENNReal.ofReal_le_ofReal
      exact_mod_cast hc'.2
    obtain ⟨_, hp⟩ := hg (.approxDP c) hf
    refine ⟨of_decide_eq_true hv, fun event => ?_⟩
    exact ⟨(hp event).1.trans (add_le_add (mul_le_mul' hm le_rfl) hd),
      (hp event).2.trans (add_le_add (mul_le_mul' hm le_rfl) hd)⟩

/-- Reuse the existing measurement type unchanged. No new generic
    dispatch or accounting preference in the mathematical measure. -/
def rr : Measurement Spec.bool.denote Bool multiDP where
  eval := rrSampler
  map d := [.approxDP ⟨if d then 3 else 1, 0⟩]
  normalized x _ := rr_normalized x
  private' x y d _ _ h := by
    change Guarantee.Holds [.approxDP ⟨if d then 3 else 1, 0⟩] _ _
    intro f hf
    simp only [List.mem_singleton] at hf
    subst f
    change Budget.Holds ⟨if d then 3 else 1, 0⟩ _ _
    refine ⟨?_, fun event => ?_⟩
    · unfold Budget.Valid
      cases d <;> decide
    · have h' : d = true ∨ y = x := h.imp_right Eq.symm
      simpa [slack] using And.intro (rr_bound x y d h event) (rr_bound y x d h' event)

/-- Analyst-indexed observations. The view family must be supplied by an
    actual protocol semantics before using any interactive composition theorem.
    The same numerical moment bounds are used on either side of the quantifier
    distinction. -/
def Ordinary (view : M → Analyst → Law A) (bounds : List (Nat × Rat))
    (d : Rat) (p q : M) : Prop :=
  ∀ analyst, ApproxMoments bounds d (view p analyst) (view q analyst)

def Strong (view : M → Analyst → Law A) (bounds : List (Nat × Rat))
    (d : Rat) (p q : M) : Prop :=
  0 ≤ d ∧ d ≤ 1 ∧
    (d = 1 ∨ ∃ pg qg pb qb : M, ∀ analyst,
      Mix d (view p analyst) (view pg analyst) (view pb analyst) ∧
      Mix d (view q analyst) (view qg analyst) (view qb analyst) ∧
      Moments bounds (view pg analyst) (view qg analyst))

theorem strong_ordinary (view : M → Analyst → Law A)
    (bounds : List (Nat × Rat)) (d : Rat) (p q : M)
    (h : Strong view bounds d p q) : Ordinary view bounds d p q := by
  intro analyst
  obtain ⟨hl, hu, hv⟩ := h
  refine ⟨hl, hu, ?_⟩
  rcases hv with hv | ⟨pg,qg,pb,qb,h⟩
  · exact Or.inl hv
  · exact Or.inr ⟨view pg analyst, view qg analyst, view pb analyst,
      view qb analyst, h analyst⟩

-- One nontrivial budget check for an actual private measurement.
example : (Budget.mk 3 0).allows (rr.map true) = true := by decide
example : (Budget.mk 2 0).allows (rr.map true) = false := by decide

#print axioms Mix.applyKernel
#print axioms Budget.postprocess
#print axioms approxMoments_append
#print axioms Budget.allows_sound
#print axioms rr
#print axioms strong_ordinary
end OpenDP.Dynamic.Multi
