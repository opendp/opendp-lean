module

public import OpenDP.Adaptive
public import OpenDP.Core

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

/-- A finite pure-DP cost must certify both directions. Missing certificates
    are not treated as zero, nor converted from approximate privacy. -/
def PrivacyGuarantee.finitePureCost (g : PrivacyGuarantee) : Option Rat := do
  let a ← g.forward.pureBound
  let b ← g.reverse.pureBound
  return max a b

theorem PrivacyGuarantee.finitePureCost_sound (g : PrivacyGuarantee)
    (p q : Law A) (hg : g.Holds p q) (e : Rat) (he : g.finitePureCost = some e) :
    0 ≤ e ∧
      (∀ a, p a ≤ ENNReal.ofReal (Real.exp (e : ℝ)) * q a) ∧
      (∀ a, q a ≤ ENNReal.ofReal (Real.exp (e : ℝ)) * p a) := by
  cases hf : g.forward.pureBound with
  | none => simp [PrivacyGuarantee.finitePureCost,hf] at he
  | some f =>
    cases hr : g.reverse.pureBound with
    | none => simp [PrivacyGuarantee.finitePureCost,hf,hr] at he
    | some b =>
      have hmax : max f b = e := by
        simpa [PrivacyGuarantee.finitePureCost,hf,hr] using he
      have h₁ := g.forward.pureBound_sound p q hg.1 f hf
      have h₂ := g.reverse.pureBound_sound q p hg.2 b hr
      have hfe : f ≤ e := hmax ▸ le_max_left f b
      have hbe : b ≤ e := hmax ▸ le_max_right f b
      have hexp (v : Rat) (hv : v ≤ e) :
          ENNReal.ofReal (Real.exp (v : ℝ)) ≤ ENNReal.ofReal (Real.exp (e : ℝ)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by exact_mod_cast hv))
      exact ⟨h₁.1.trans hfe,
        fun a => (Law.point_le_mul _ _ _ h₁.2 a).trans (mul_le_mul' (hexp f hfe) le_rfl),
        fun a => (Law.point_le_mul _ _ _ h₂.2 a).trans (mul_le_mul' (hexp b hbe) le_rfl)⟩

/-- The sampler-level interpretation of a completed ready-state reservation.
    Rejection does not evaluate the private sampler. -/
def budgetSamplerStep (reply : X → Q → Sampler A)
    (admit : R → Q → Option R) (x : X) (r : R) (q : Q) :
    Sampler (R × Option A) :=
  match (reserveBudgetStep admit (some r) q).2 with
  | some next => Sampler.map (fun a => (next,some a)) (reply x q)
  | none => Sampler.pure (r,none)

theorem budgetSamplerStep_law (reply : X → Q → Sampler A)
    (hn : ∀ x q, (reply x q).Normalized) (admit : R → Q → Option R)
    (initial : R) (x : X) (r : R) (q : Q) :
    (budgetSamplerStep reply admit x r q).law =
      (budgetProtocol (fun x q => (reply x q).law) hn admit initial).step x r q := by
  have hpure (a : R × Option A) : (Sampler.pure a).law = Law.dirac a := by
    classical
    funext b
    rw [Sampler.law_pure]
    by_cases h : b = a <;> simp [Law.dirac,h]
  cases he : admit r q with
  | none =>
    simpa [budgetSamplerStep,reserveBudgetStep,budgetProtocol,he] using hpure (r,none)
  | some next =>
    simpa [budgetSamplerStep,reserveBudgetStep,budgetProtocol,he] using
      (Sampler.map_law_push (reply x q) (fun a => (next,some a)))

/-- The shared admission step induces the protocol's entire finite
    adaptive transcript law, not merely its one-step marginals. -/
theorem budgetSamplerView_law (reply : X → Q → Sampler A)
    (hn : ∀ x q, (reply x q).Normalized) (admit : R → Q → Option R)
    (initial : R) (x : X) (analyst : Analyst Q (Option A)) (n : Nat) :
    (viewSamplerProtocol (Sampler.pure initial)
      (budgetSamplerStep reply admit x) analyst n).law =
      (budgetProtocol (fun x q => (reply x q).law) hn admit initial).view x analyst n := by
  refine viewSamplerProtocol_law
    (budgetProtocol (fun x q => (reply x q).law) hn admit initial) x
    (Sampler.pure initial) (budgetSamplerStep reply admit x) ?_
    (budgetSamplerStep_law reply hn admit initial x) analyst n
  classical
  funext r
  exact Sampler.law_pure initial r

def pureDPFilterStep (reply : X → Q → Sampler A)
    (cost : Q → Option Rat) (x : X) (r : Rat) (q : Q) : Sampler (Rat × Option A) :=
  budgetSamplerStep reply (fun r q => pureDPCharge r (cost q)) x r q

theorem pureDPFilterStep_law (reply : X → Q → Sampler A)
    (hn : ∀ x q, (reply x q).Normalized) (cost : Q → Option Rat)
    (budget : Rat) (x : X) (r : Rat) (q : Q) :
    (pureDPFilterStep reply cost x r q).law =
      (pureDPFilter (fun x q => (reply x q).law) hn cost budget).step x r q :=
  budgetSamplerStep_law reply hn (fun r q => pureDPCharge r (cost q)) budget x r q

section
variable [Domain D] [Metric K] [MetricSpace D K]

/-- The native boundary establishes these descriptor equalities before
    accepting a query. They do not depend on the private input. -/
abbrev CompatibleQuery (domain : D) (metric : K) (A : Type) :=
  {m : VerifiedMeasurement D K A // m.inputDomain = domain ∧ m.inputMetric = metric}

abbrev ValidInput (domain : D) := {x : Domain.Carrier D // Domain.member domain x}

def measurementFilterCost (domain : D) (metric : K) (d : Metric.Distance K)
    (q : CompatibleQuery domain metric A) : Option Rat :=
  (q.val.map d).finitePureCost

def measurementFilterStep (domain : D) (metric : K) (d : Metric.Distance K)
    (x : ValidInput domain) (r : Rat) (q : CompatibleQuery domain metric A) :
    Sampler (Rat × Option A) :=
  pureDPFilterStep (fun x q => q.val.eval x.val)
    (measurementFilterCost domain metric d) x r q

theorem measurementFilter_normalized (domain : D) (metric : K)
    (x : ValidInput domain) (q : CompatibleQuery domain metric A) :
    (q.val.eval x.val).Normalized :=
  q.val.normalized _ (q.property.1.symm ▸ x.property)

noncomputable def measurementFilter (domain : D) (metric : K)
    (d : Metric.Distance K) (budget : Rat) :
    Protocol (ValidInput domain) (CompatibleQuery domain metric A) (Option A) :=
  pureDPFilter (fun x q => (q.val.eval x.val).law)
    (measurementFilter_normalized domain metric)
    (measurementFilterCost domain metric d) budget

theorem measurementFilterStep_law (domain : D) (metric : K) (d : Metric.Distance K)
    (budget : Rat) (x : ValidInput domain) (r : Rat)
    (q : CompatibleQuery domain metric A) :
    (measurementFilterStep domain metric d x r q).law =
      (measurementFilter (A := A) domain metric d budget).step x r q :=
  pureDPFilterStep_law _ (measurementFilter_normalized domain metric) _ _ _ _ _

/-- No caller-provided costs occur in the transcript privacy theorem. Each
    charge is extracted from the query's verified privacy map. -/
theorem measurementFilter_view_bound (domain : D) (metric : K)
    (d : Metric.Distance K) (budget : Rat) (hb : 0 ≤ budget)
    (x y : ValidInput domain)
    (hxy : MetricSpace.close domain metric x.val y.val d)
    (analyst : Analyst (CompatibleQuery domain metric A) (Option A)) (n : Nat)
    (event : History (CompatibleQuery domain metric A) (Option A) → Bool) :
    ((measurementFilter domain metric d budget).view x analyst n).mass event ≤
      ENNReal.ofReal (Real.exp (budget : ℝ)) *
        ((measurementFilter domain metric d budget).view y analyst n).mass event := by
  exact pureDPFilter_view_bound _ (measurementFilter_normalized domain metric)
    (measurementFilterCost domain metric d) budget hb x y (by
      intro q e he
      have hclose : MetricSpace.close q.val.inputDomain q.val.inputMetric x.val y.val d := by
        rw [q.property.1,q.property.2]
        exact hxy
      have hp := q.val.private' x.val y.val d
        (q.property.1.symm ▸ x.property) (q.property.1.symm ▸ y.property) hclose
      exact ((q.val.map d).finitePureCost_sound _ _ hp e he).2.1) analyst n event
end

end OpenDP
