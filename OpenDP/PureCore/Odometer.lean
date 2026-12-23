module

public import OpenDP.PureCore.Composition
public import OpenDP.PureCore.Budget
public import OpenDP.PureCore.HistoryTurns

@[expose] public section

open scoped ENNReal

namespace OpenDP.PureCore

set_option warningAsError true

/-! # Odometers and privacy filters

As in OpenDP, an odometer is a function from the data to a queryable that
also reports its privacy loss, and it has no privacy contract of its own.
`makePrivacyFilter` turns any odometer into a measurement: the queryable is
wrapped once, by `OdometerQueryable.filter`, which refuses the first query
whose loss would leave the budget and every query after it. What an
odometer proves is that every such filtered release is private at its
budget (`Odometer.private'`). -/

/-- A queryable that also reports its privacy loss, as OpenDP's
    `OdometerQueryable`. The loss is a function of the state: asking it
    draws nothing and changes nothing. `none` means no loss is certified at
    that distance. `exhausted` reports, as public as the loss, that the
    queryable refuses every query from now on, as a filter does once a
    query would have left its budget. Rust signals this with the error of the
    refused query; here a refusal is `none`, and `exhausted` gives the
    reason. -/
structure OdometerQueryable (Q : Type u) (A : Type v) (QU : Type) extends Queryable Q A where
  loss : State → QU → Option PrivacyGuarantee
  exhausted : State → Bool := fun _ => false

namespace OdometerQueryable

variable {Q : Type u} {A : Type v} {QU : Type}

/-- The privacy loss so far at input distance `d`. -/
def privacyLoss (o : OdometerQueryable Q A QU) (d : QU) : Option PrivacyGuarantee :=
  o.loss o.state d

/-- Invoke one query. A refused query may still change the state. -/
def invoke (o : OdometerQueryable Q A QU) (q : Q) : Random (OdometerQueryable Q A QU × Option A) :=
  (o.step o.state q).map fun (s, a) => ({ o with state := s }, a)

/-- Refuses every query and reports no loss. -/
def refuse : OdometerQueryable Q A QU :=
  { Queryable.refuse with loss := fun _ _ => none, exhausted := fun _ => true }

variable [Observable.{v, va, wa} A]

/-- One transition of the observation of an odometer queryable and its
    handles. An invocation is observed as a queryable's query is: an answer
    becomes the next handle. A report, the loss at a distance or whether
    the queryable is exhausted, is answered with its value, takes no handle
    and changes nothing. -/
def observe (s : OdometerQueryable Q A QU × List (Observable.State A)) :
    ConcurrentQuery Q (Observable.Query A) ⊕ (QU ⊕ Unit) →
      Random ((OdometerQueryable Q A QU × List (Observable.State A)) ×
        (ConcurrentAnswer (Observable.Answer A) ⊕ (Option PrivacyGuarantee ⊕ Bool)))
  | .inl (.inl q) => (s.1.step s.1.state q).map fun (t, a) =>
    match a with
    | none => (({ s.1 with state := t }, s.2), .inl none)
    | some a => (({ s.1 with state := t }, s.2 ++ [Observable.start a]), .inl (some (.inl s.2.length)))
  | .inl (.inr (k, q)) =>
    match s.2[k]? with
    | none => Random.pure (s, .inl none)
    | some t => (Observable.step t q).map fun (u, b) => ((s.1, s.2.set k u), .inl (some (.inr b)))
  | .inr (.inl d) => Random.pure (s, .inr (.inl (s.1.loss s.1.state d)))
  | .inr (.inr _) => Random.pure (s, .inr (.inr (s.1.exhausted s.1.state)))

theorem observe_normalized (s : OdometerQueryable Q A QU × List (Observable.State A))
    (query : ConcurrentQuery Q (Observable.Query A) ⊕ (QU ⊕ Unit)) : (observe s query).Normalized := by
  rcases query with (q | ⟨k, q⟩) | d | _
  · exact Random.map_normalized _ _ (s.1.normalized _ _)
  · cases h : s.2[k]? with
    | none => simpa only [observe, h] using Random.pure_normalized _
    | some t =>
      simpa only [observe, h] using Random.map_normalized
        (fun (u, b) => ((s.1, s.2.set k u),
          (Sum.inl (some (.inr b)) :
            ConcurrentAnswer (Observable.Answer A) ⊕ (Option PrivacyGuarantee ⊕ Bool))))
        _ (Observable.normalized t q)
  · exact Random.pure_normalized _
  · exact Random.pure_normalized _

/-- An invocation or a report reads the registry of handles only through
    its length, as `Queryable.observe_inl_registry`. -/
theorem observe_own_registry (o : OdometerQueryable Q A QU) (L L' : List (Observable.State A))
    (hl : L'.length = L.length) (x : Q ⊕ (QU ⊕ Unit)) :
    observe (o, L') (x.elim (fun q => .inl (.inl q)) .inr) =
      (observe (o, L) (x.elim (fun q => .inl (.inl q)) .inr)).map
        fun (s, a) => ((s.1, L' ++ s.2.drop L.length), a) := by
  rcases x with q | d | _
  · simp only [Sum.elim_inl, observe, Random.map_map]
    congr 1
    funext ta
    obtain ⟨t, a⟩ := ta
    cases a <;> simp [hl]
  · simp [observe, Random.map]
  · simp [observe, Random.map]

/-- A query to handle `k` steps only that handle's state. -/
theorem observe_inr_registry (o : OdometerQueryable Q A QU) (L : List (Observable.State A)) (k : Nat)
    (t : Observable.State A) (h : L[k]? = some t) (x : Observable.Query A) :
    observe (o, L) (.inl (.inr (k, x))) =
      (Observable.step t x).map fun (u, b) => ((o, L.set k u), .inl (some (.inr b))) := by
  simp only [observe, h]

end OdometerQueryable

instance (Q : Type u) (A : Type v) (QU : Type) [Observable.{v, va, wa} A] :
    Observable (OdometerQueryable Q A QU) where
  Query := ConcurrentQuery Q (Observable.Query A) ⊕ (QU ⊕ Unit)
  Answer := ConcurrentAnswer (Observable.Answer A) ⊕ (Option PrivacyGuarantee ⊕ Bool)
  State := OdometerQueryable Q A QU × List (Observable.State A)
  start o := (o, [])
  default := (OdometerQueryable.refuse, [])
  step := OdometerQueryable.observe
  normalized := OdometerQueryable.observe_normalized

instance (Q : Type u) (A : Type v) (QU : Type) [Observable.{v, va, wa} A] :
    Inhabited (Observable.Answer (OdometerQueryable Q A QU)) :=
  ⟨(Sum.inl none : ConcurrentAnswer (Observable.Answer A) ⊕ (Option PrivacyGuarantee ⊕ Bool))⟩

/-! ## The filter -/

namespace OdometerQueryable

variable {Q : Type u} {A : Type v} {QU : Type}

/-- The filter's decision after the inner step: keep the new state if its
    loss at `d_in` is within the budget, else keep the old one, withhold the
    answer and stop. -/
def filterDecide (o : OdometerQueryable Q A QU) (d_in : QU) (budget : PrivacyBudget)
    (old : o.State) (p : o.State × Option A) : (o.State × Bool) × Option A :=
  if budget.allowsLoss (o.loss p.1 d_in) then ((p.1, true), p.2) else ((old, false), none)

/-- OpenDP's continuation rule: the odometer queryable stopped at `budget`
    for inputs at distance `d_in`. While live, each query runs the inner
    step and is kept only if the loss stays within the budget. The first
    query that would leave it is refused, the state before it is kept, and
    every query after it is refused, and the filter reports itself
    exhausted. Loss queries report the inner loss of the kept state. -/
def filter (d_in : QU) (budget : PrivacyBudget) (o : OdometerQueryable Q A QU) :
    OdometerQueryable Q A QU where
  State := o.State × Bool
  state := (o.state, true)
  step s q := if s.2 then (o.step s.1 q).map (o.filterDecide d_in budget s.1)
    else Random.pure ((s.1, false), none)
  normalized s q := by
    split
    · exact Random.map_normalized _ _ (o.normalized _ _)
    · exact Random.pure_normalized _
  loss s := o.loss s.1
  exhausted s := !s.2 || o.exhausted s.1

/-- The filter's decision never keeps a state whose loss leaves the budget,
    if the old state's did not. -/
theorem filterDecide_allowed (o : OdometerQueryable Q A QU) (d_in : QU) (budget : PrivacyBudget)
    (old : o.State) (p : o.State × Option A) (hold : budget.allowsLoss (o.loss old d_in)) :
    budget.allowsLoss (o.loss (o.filterDecide d_in budget old p).1.1 d_in) := by
  unfold filterDecide
  split
  · assumption
  · exact hold

/-- A filtered queryable never reports a loss at `d_in` that the budget
    does not allow, if its current loss is allowed: every state a step can
    reach, in every environment, has an allowed loss. With
    `filter_loss_initial`, this holds along every run whose initial loss is
    allowed. -/
theorem filter_loss_allowed (o : OdometerQueryable Q A QU) (d_in : QU) (budget : PrivacyBudget)
    (E : Env) (s : (o.filter d_in budget).State) (q : Q)
    (hs : budget.allowsLoss ((o.filter d_in budget).loss s d_in))
    (t : (o.filter d_in budget).State × Option A) (ht : ((o.filter d_in budget).step s q).law E t ≠ 0) :
    budget.allowsLoss ((o.filter d_in budget).loss t.1 d_in) := by
  classical
  change budget.allowsLoss (o.loss s.1 d_in) at hs
  change budget.allowsLoss (o.loss t.1.1 d_in)
  change ((if s.2 then (o.step s.1 q).map (o.filterDecide d_in budget s.1)
    else Random.pure ((s.1, false), none)).law E) t ≠ 0 at ht
  split at ht
  · rw [Random.map_law] at ht
    by_contra hno
    apply ht
    unfold Law.push
    refine tsum_eq_zero_iff.mpr fun z => ?_
    split
    next h =>
      subst h
      exact absurd (filterDecide_allowed o d_in budget s.1 z hs) hno
    next => rfl
  · rw [Random.pure_law] at ht
    unfold Law.dirac at ht
    split at ht
    next h => subst h; exact hs
    next => exact absurd rfl ht

/-- A filter starts at the inner queryable's state and loss. -/
theorem filter_loss_initial (o : OdometerQueryable Q A QU) (d_in : QU) (budget : PrivacyBudget) :
    (o.filter d_in budget).privacyLoss d_in = o.privacyLoss d_in := rfl

end OdometerQueryable

/-! ## Odometers -/

variable [Domain D] [Metric K] [MetricSpace D K]

section Filtered

variable {Q : Type u} {A : Type v} [Observable.{v, va, wa} A]

/-- The release of an odometer stopped at `budget` for inputs at distance
    `d_in`, as a program: the odometer's queryable, filtered. Its map
    certifies the budget at every distance `d_in` covers. -/
def filteredProgram (domain : D) (metric : K) (compatible : MetricSpace.compatible domain metric)
    (function : ValidInput domain → Random (OdometerQueryable Q A (Metric.Distance K)))
    (normalized : ∀ x, (function x).Normalized) (d_in : Metric.Distance K) (budget : PrivacyBudget) :
    MeasurementProgram D K (OdometerQueryable Q A (Metric.Distance K)) where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := compatible
  function x := (function x).map (OdometerQueryable.filter d_in budget)
  map d := if (MetricSpace.covers (D := D) d d_in).val && budget.valid then some budget.toGuarantee
    else none
  normalized x := Random.map_normalized _ _ (normalized x)

end Filtered

/-- A privacy odometer, as OpenDP's `Odometer`: input descriptors and a
    function from the data to an odometer queryable. It has no privacy map.
    Its proof is that the queryable, filtered at any valid budget for inputs
    at distance `d_in`, is private at that budget for inputs at that
    distance. -/
structure Odometer (D K : Type) [Domain D] [Metric K] [MetricSpace D K] (Q : Type u) (A : Type v)
    [Observable.{v, va, wa} A] where
  inputDomain : D
  inputMetric : K
  inputCompatible : MetricSpace.compatible inputDomain inputMetric
  function : ValidInput inputDomain → Random (OdometerQueryable Q A (Metric.Distance K))
  normalized : ∀ x, (function x).Normalized
  private' : ∀ (E : Env) (x y : ValidInput inputDomain) (d_in : Metric.Distance K)
    (budget : PrivacyBudget), MetricSpace.close inputDomain inputMetric x.val y.val d_in →
    budget.valid → RosterLeafPrivacy
      ((filteredProgram inputDomain inputMetric inputCompatible function normalized d_in budget).world E)
      x y budget.toGuarantee

namespace Odometer

variable {Q : Type u} {A : Type v} [Observable.{v, va, wa} A]

/-- Invoke the odometer: its queryable on the data. -/
def invoke (o : Odometer D K Q A) (x : ValidInput o.inputDomain) :
    Random (OdometerQueryable Q A (Metric.Distance K)) :=
  o.function x

end Odometer

/-- OpenDP's `make_privacy_filter`: the odometer, stopped at `budget` for
    inputs at distance `d_in`, is a measurement whose map gives the budget
    at every distance `d_in` covers, if the budget is valid. -/
def makePrivacyFilter {Q : Type u} {A : Type v} [Observable.{v, va, wa} A] (o : Odometer D K Q A)
    (d_in : Metric.Distance K) (budget : PrivacyBudget) :
    Measurement D K (OdometerQueryable Q A (Metric.Distance K)) :=
  { filteredProgram o.inputDomain o.inputMetric o.inputCompatible o.function o.normalized d_in budget with
    private' := by
      intro E x y d g close hmap
      change (if (MetricSpace.covers (D := D) d d_in).val && budget.valid then
        some budget.toGuarantee else none) = some g at hmap
      split at hmap
      next h =>
        cases Option.some.inj hmap
        obtain ⟨hcov, hvalid⟩ := Bool.and_eq_true_iff.mp h
        exact o.private' E x y d_in budget
          ((MetricSpace.covers (D := D) d d_in).property hcov _ _ x.val y.val close) hvalid
      next => contradiction }

end OpenDP.PureCore
