module

public import OpenDP.Metrics
public meta import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.InformationTheory.Coding.Kraft
public meta import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP

open Compact (Sampler)

/-- Exact parameters. A pure-DP fact is approximate DP with zero slack. -/
structure ApproxDP where
  ratio : Nat
  delta : Rat

inductive PrivacyFact where
  | approxDP (bound : ApproxDP)

abbrev PrivacyGuarantee := List PrivacyFact

theorem Law.product_ratio (p q : Law A) (r s : Law B) (m n : Nat)
    (hp : ∀ event, p.mass event ≤ (m : ℝ≥0∞) * q.mass event)
    (hr : ∀ event, r.mass event ≤ (n : ℝ≥0∞) * s.mass event) :
    ∀ event, (p.product r).mass event ≤ ((m*n : Nat) : ℝ≥0∞) * (q.product s).mass event := by
  intro event
  apply Law.mass_le_mul _ _ _ _ event
  rintro ⟨a,b⟩
  have hf := Law.point_le_mul _ _ _ hp a
  have hg := Law.point_le_mul _ _ _ hr b
  change p a * r b ≤ _ * (q a * s b)
  calc
    p a * r b ≤ ((m : ℝ≥0∞) * q a) * ((n : ℝ≥0∞) * s b) := mul_le_mul' hf hg
    _ = _ := by rw [Nat.cast_mul]; ac_rfl

noncomputable def slack (d : Rat) : ℝ≥0∞ := ENNReal.ofReal (d : ℝ)

abbrev ApproxDP.Valid (b : ApproxDP) : Prop :=
  1 ≤ b.ratio ∧ 0 ≤ b.delta ∧ b.delta ≤ 1

/-- Directional; symmetric adjacency gives both inequalities. -/
def ApproxDP.Holds (b : ApproxDP) (p q : Law A) : Prop :=
  b.Valid ∧ ∀ event, p.mass event ≤ (b.ratio : ℝ≥0∞) * q.mass event + slack b.delta

def PrivacyFact.Holds (f : PrivacyFact) (p q : Law A) : Prop :=
  match f with
  | .approxDP b => b.Holds p q

def PrivacyGuarantee.Holds (g : PrivacyGuarantee) (p q : Law A) : Prop :=
  ∀ f ∈ g, f.Holds p q

abbrev multiDP : Measure :=
  ⟨PrivacyGuarantee, fun p q g => g.Holds p q⟩

/-- A budget checks a requirement against an independently sufficient fact.
    Failure to certify does not establish violation. -/
def ApproxDP.allows (b : ApproxDP) (g : PrivacyGuarantee) : Bool :=
  decide (1 ≤ b.ratio ∧ 0 ≤ b.delta ∧ b.delta ≤ 1) &&
    g.any (fun f => match f with
      | .approxDP c => decide (c.ratio ≤ b.ratio ∧ c.delta ≤ b.delta))

theorem ApproxDP.allows_sound (b : ApproxDP) (g : PrivacyGuarantee)
    (p q : Law A) (hg : g.Holds p q) (h : b.allows g = true) : b.Holds p q := by
  unfold ApproxDP.allows at h
  obtain ⟨hv,ha⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨f,hf,hc⟩ := List.any_eq_true.mp ha
  cases f with
  | approxDP c =>
    have hc' : c.ratio ≤ b.ratio ∧ c.delta ≤ b.delta := of_decide_eq_true hc
    have hm : (c.ratio : ℝ≥0∞) ≤ (b.ratio : ℝ≥0∞) := by exact_mod_cast hc'.1
    have hd : slack c.delta ≤ slack b.delta := by
      apply ENNReal.ofReal_le_ofReal
      exact_mod_cast hc'.2
    obtain ⟨_,hp⟩ := hg (.approxDP c) hf
    exact ⟨of_decide_eq_true hv, fun event =>
      (hp event).trans (add_le_add (mul_le_mul' hm le_rfl) hd)⟩

/-- Only the implemented pure product rule produces a certificate.
    Positive-slack product accounting is deliberately not implemented yet. -/
def PrivacyFact.product : PrivacyFact → PrivacyFact → Option PrivacyFact
  | .approxDP b, .approxDP c =>
    if b.delta = 0 ∧ c.delta = 0 then some (.approxDP ⟨b.ratio*c.ratio,0⟩)
    else none

def PrivacyGuarantee.product (g h : PrivacyGuarantee) : PrivacyGuarantee :=
  g.flatMap fun f => h.filterMap (PrivacyFact.product f)

theorem PrivacyFact.product_sound (f g k : PrivacyFact) (p q : Law A) (r s : Law B)
    (hf : f.Holds p q) (hg : g.Holds r s) (hk : f.product g = some k) :
    k.Holds (p.product r) (q.product s) := by
  cases f with
  | approxDP b =>
    cases g with
    | approxDP c =>
      by_cases h : b.delta = 0 ∧ c.delta = 0
      · have he : PrivacyFact.approxDP ⟨b.ratio*c.ratio,0⟩ = k := by
          simpa [PrivacyFact.product,h] using hk
        subst k
        change ApproxDP.Holds b p q at hf
        change ApproxDP.Holds c r s at hg
        change ApproxDP.Holds ⟨b.ratio*c.ratio,0⟩ _ _
        have hb : ∀ event, p.mass event ≤ (b.ratio : ℝ≥0∞) * q.mass event :=
          fun event => by simpa [h.1,slack] using hf.2 event
        have hc : ∀ event, r.mass event ≤ (c.ratio : ℝ≥0∞) * s.mass event :=
          fun event => by simpa [h.2,slack] using hg.2 event
        refine ⟨⟨Nat.mul_pos hf.1.1 hg.1.1,by change (0:Rat) ≤ 0; decide,by change (0:Rat) ≤ 1; decide⟩,?_⟩
        intro event
        simpa [slack] using Law.product_ratio p q r s b.ratio c.ratio hb hc event
      · simp [PrivacyFact.product,h] at hk

theorem PrivacyGuarantee.product_sound (p q : Law A) (r s : Law B)
    (g h : PrivacyGuarantee) (hg : g.Holds p q) (hh : h.Holds r s) :
    (g.product h).Holds (p.product r) (q.product s) := by
  intro k hk
  obtain ⟨f,hf,hk⟩ := List.mem_flatMap.mp hk
  obtain ⟨j,hj,he⟩ := List.mem_filterMap.mp hk
  exact PrivacyFact.product_sound f j k p q r s (hg f hf) (hh j hj) he

def rrEval (x : Bool) (b : Sampling.Byte) : Bool := if b.val < 64 then !x else x

def rrSampler (x : Bool) : Sampler Bool :=
  Sampler.byte.bind fun b => Sampler.pure (rrEval x b)

set_option maxRecDepth 4096 in
theorem rr_point (x y : Bool) :
    (rrSampler x).law y =
      ((if x = y then 192 else 64 : Nat) : ℝ≥0∞) * (1 / 256) := by
  unfold rrSampler
  rw [Sampler.law_bind]
  simp only [Sampler.law_byte, Sampler.law_pure, tsum_fintype, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter fun b : Sampling.Byte => y = rrEval x b).card =
      (if x = y then 192 else 64) := by cases x <;> cases y <;> decide
  rw [hc]

theorem rr_normalized (x : Bool) : (rrSampler x).Normalized := by
  change (∑' a, (rrSampler x).law a) = 1
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [rr_point]
  rw [← add_mul, ← Nat.cast_add]
  have h : (if x = true then 192 else 64 : Nat) +
      (if x = false then 192 else 64 : Nat) = 256 := by cases x <;> decide
  rw [h]
  simpa [one_div] using (ENNReal.mul_inv_cancel (a := (256 : ℝ≥0∞)) (by simp) (by simp))

theorem rr_bound (x y d : Bool) (h : d = true ∨ x = y) (event : Bool → Bool) :
    Law.mass (rrSampler x).law event ≤ ((if d then 3 else 1 : Nat) : ℝ≥0∞) * Law.mass (rrSampler y).law event := by
  apply Law.mass_le_mul _ _ _ _ event
  intro a
  rw [rr_point, rr_point, ← mul_assoc]
  apply mul_le_mul' ?_ le_rfl
  have hc : (if x = a then 192 else 64 : Nat) ≤
      (if d then 3 else 1 : Nat) * (if y = a then 192 else 64 : Nat) := by
    cases x <;> cases y <;> cases d <;> cases a <;> simp_all
  exact_mod_cast hc

def randomizedResponse : Measurement BoolDomain DiscreteDistance Bool multiDP where
  inputDomain := .all
  inputMetric := .unit
  inputCompatible := True.intro
  eval := rrSampler
  map (d : Bool) := [.approxDP ⟨if d then 3 else 1,0⟩]
  normalized x _ := rr_normalized x
  private' (x : Bool) (y : Bool) (d : Bool) _ _ h := by
    change PrivacyGuarantee.Holds [.approxDP ⟨if d then 3 else 1,0⟩] _ _
    intro f hf
    simp only [List.mem_singleton] at hf
    subst f
    change ApproxDP.Holds ⟨if d then 3 else 1,0⟩ _ _
    refine ⟨?_,fun event => ?_⟩
    · cases d <;> decide
    · simpa [slack] using rr_bound x y d h event

/-- The difference of independent geometric draws has the two-sided
    geometric law. Clamp the released count at zero by postprocessing. -/
def noisyCount (x : Nat) : Sampler Nat :=
  (Sampler.pair Sampler.geom Sampler.geom).bind fun (a,b) =>
    Sampler.pure (x+a-b)

noncomputable def countMass (x : Nat) (event : Nat → Bool) (ab : Nat × Nat) : ℝ≥0∞ :=
  if event (x+ab.1-ab.2) then Sampler.geom.law ab.1 * Sampler.geom.law ab.2 else 0

theorem noisyCount_mass (x : Nat) (event : Nat → Bool) :
    Law.mass (noisyCount x).law event = ∑' ab, countMass x event ab := by
  rw [noisyCount,mass_bind_pure]
  unfold Law.mass
  apply tsum_congr
  rintro ⟨a,b⟩
  rw [Sampler.pair_law]
  rfl

/-- An injective shift of one noise draw preserves the released value and
    costs exactly a factor two in probability. No convolution formula. -/
theorem noisyCount_step (x : Nat) (event : Nat → Bool) :
    Law.mass (noisyCount x).law event ≤ 2 * Law.mass (noisyCount (x+1)).law event ∧
    Law.mass (noisyCount (x+1)).law event ≤ 2 * Law.mass (noisyCount x).law event := by
  simp only [noisyCount_mass]
  constructor
  · let shift : Nat × Nat → Nat × Nat := fun ab => (ab.1,ab.2+1)
    have hs : Function.Injective shift := by
      rintro ⟨a,b⟩ ⟨c,d⟩ h
      simp [shift] at h
      simp [h]
    calc
      _ = ∑' ab, 2 * countMass (x+1) event (shift ab) := by
        apply tsum_congr
        rintro ⟨a,b⟩
        have he : x+1+a-(b+1) = x+a-b := by omega
        simp only [countMass,shift,he]
        split
        · rw [← Sampler.geom_two_succ b]
          ac_rfl
        · simp
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective hs _)
  · let shift : Nat × Nat → Nat × Nat := fun ab => (ab.1+1,ab.2)
    have hs : Function.Injective shift := by
      rintro ⟨a,b⟩ ⟨c,d⟩ h
      simp [shift] at h
      simp [h]
    calc
      _ = ∑' ab, 2 * countMass x event (shift ab) := by
        apply tsum_congr
        rintro ⟨a,b⟩
        have he : x+(a+1)-b = x+1+a-b := by omega
        simp only [countMass,shift,he]
        split
        · rw [← Sampler.geom_two_succ a]
          ac_rfl
        · simp
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective hs _)

theorem noisyCount_distance (x k : Nat) (event : Nat → Bool) :
    Law.mass (noisyCount x).law event ≤ ((2^k : Nat) : ℝ≥0∞) *
      Law.mass (noisyCount (x+k)).law event ∧
    Law.mass (noisyCount (x+k)).law event ≤ ((2^k : Nat) : ℝ≥0∞) *
      Law.mass (noisyCount x).law event := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := noisyCount_step (x+k) event
    constructor
    · calc
        _ ≤ ((2^k : Nat) : ℝ≥0∞) * Law.mass (noisyCount (x+k)).law event := ih.1
        _ ≤ ((2^k : Nat) : ℝ≥0∞) * (2 * Law.mass (noisyCount (x+k+1)).law event) :=
          mul_le_mul' le_rfl hs.1
        _ = _ := by simp only [pow_succ,Nat.cast_mul,Nat.cast_ofNat,Nat.add_assoc,mul_assoc]
    · calc
        _ ≤ 2 * Law.mass (noisyCount (x+k)).law event := hs.2
        _ ≤ 2 * (((2^k : Nat) : ℝ≥0∞) * Law.mass (noisyCount x).law event) :=
          mul_le_mul' le_rfl ih.2
        _ = _ := by
          simp only [pow_succ,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
          exact mul_left_comm _ _ _

theorem noisyCount_bound (x y a b : Nat) (h₁ : x ≤ y+a) (h₂ : y ≤ x+b)
    (event : Nat → Bool) :
    Law.mass (noisyCount x).law event ≤ ((2^(max a b) : Nat) : ℝ≥0∞) *
      Law.mass (noisyCount y).law event := by
  by_cases h : x ≤ y
  · have he : y = x+(y-x) := by omega
    have hk : y-x ≤ max a b := by omega
    have hm : (2^(y-x) : Nat) ≤ 2^(max a b) := Nat.pow_le_pow_right (by decide) hk
    have hm' : ((2^(y-x) : Nat) : ℝ≥0∞) ≤ ((2^(max a b) : Nat) : ℝ≥0∞) := by exact_mod_cast hm
    have hp := (noisyCount_distance x (y-x) event).1
    rw [← he] at hp
    exact hp.trans (mul_le_mul' hm' le_rfl)
  · have he : x = y+(x-y) := by omega
    have hk : x-y ≤ max a b := by omega
    have hm : (2^(x-y) : Nat) ≤ 2^(max a b) := Nat.pow_le_pow_right (by decide) hk
    have hm' : ((2^(x-y) : Nat) : ℝ≥0∞) ≤ ((2^(max a b) : Nat) : ℝ≥0∞) := by exact_mod_cast hm
    have hp := (noisyCount_distance y (x-y) event).2
    rw [← he] at hp
    exact hp.trans (mul_le_mul' hm' le_rfl)

def discreteLaplaceCount : Measurement (IntDomain Nat) DirectionalDistance Nat multiDP where
  inputDomain := {}
  inputMetric := .unit
  inputCompatible := True.intro
  eval := noisyCount
  map (d : Nat × Nat) := [.approxDP ⟨Nat.pow 2 (max d.1 d.2),0⟩]
  normalized x _ := Sampler.normalized_bind _ _
    (Sampler.pair_normalized _ _ Sampler.geom_normalized Sampler.geom_normalized)
    fun _ => Sampler.pure_normalized _
  private' (x : Nat) (y : Nat) (d : Nat × Nat) _ _ h := by
    change PrivacyGuarantee.Holds [.approxDP ⟨2^(max d.1 d.2),0⟩] _ _
    intro f hf
    simp only [List.mem_singleton] at hf
    subst f
    change ApproxDP.Holds ⟨2^(max d.1 d.2),0⟩ _ _
    refine ⟨⟨Nat.pow_pos (by decide),by change (0:Rat) ≤ 0; decide,by change (0:Rat) ≤ 1; decide⟩,fun event => ?_⟩
    exact (noisyCount_bound x y d.1 d.2 h.1 h.2 event).trans (by simp [slack])


end OpenDP
