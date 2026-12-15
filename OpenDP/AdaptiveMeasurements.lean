module

public import OpenDP.Adaptive
public import OpenDP.Core

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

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

/-- Compatibility transfers the measurement's privacy guarantee to the
    common input space. All query accounting uses the actual map. -/
theorem CompatibleQuery.map_sound (domain : D) (metric : K)
    (d : Metric.Distance K) (x y : ValidInput domain)
    (hxy : MetricSpace.close domain metric x.val y.val d)
    (q : CompatibleQuery domain metric A) :
    (q.val.map d).Holds (q.val.eval x.val).law (q.val.eval y.val).law := by
  have hclose : MetricSpace.close q.val.inputDomain q.val.inputMetric x.val y.val d := by
    rw [q.property.1,q.property.2]
    exact hxy
  exact q.val.private' x.val y.val d
    (q.property.1.symm ▸ x.property) (q.property.1.symm ▸ y.property) hclose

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
      have hp := CompatibleQuery.map_sound domain metric d x y hxy q
      exact ((q.val.map d).finitePureCost_sound _ _ hp e he).2.1) analyst n event
end

end OpenDP
