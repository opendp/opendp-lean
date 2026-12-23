module

public import OpenDP.PureCore.Measurement
public import OpenDP.PureCore.Accountant

@[expose] public section

open scoped ENNReal

namespace OpenDP.PureCore

set_option warningAsError true

variable [Domain D] [Metric K] [MetricSpace D K] [DecidableEq D] [DecidableEq K]
variable {TO : Type u} [Observable.{u, v, w} TO]

/-- A child is on the compositor's input space. Like OpenDP, the
    compositor checks the descriptors of every query at runtime. -/
abbrev OnSpace (domain : D) (metric : K) (m : Measurement D K TO) : Prop :=
  m.inputDomain = domain ∧ m.inputMetric = metric

def castInput {domain : D} (m : Measurement D K TO) (h : m.inputDomain = domain)
    (x : ValidInput domain) : ValidInput m.inputDomain :=
  ⟨x.val, by rw [h]; exact x.property⟩

/-- The public admission rule: descriptors match and the accountant can
    charge the child's map at `d_in`. -/
def compositionCharge (a : Accountant) (domain : D) (metric : K) (d_in : Metric.Distance K)
    (r : a.State) (m : Measurement D K TO) : Option a.State :=
  if OnSpace domain metric m then a.chargeMap d_in r m.map else none

/-- Answer a measurement query by invoking it on the data. The output,
    queryable or not, goes to the analyst; nothing of it is kept. -/
def compositionStep (a : Accountant) (domain : D) (metric : K) (d_in : Metric.Distance K)
    (x : ValidInput domain) (r : a.State) (m : Measurement D K TO) :
    Random (a.State × Option TO) :=
  if h : OnSpace domain metric m then
    match a.chargeMap d_in r m.map with
    | some next => (m.invoke (castInput m h.1 x)).map fun o => (next, some o)
    | none => Random.pure (r, none)
  else Random.pure (r, none)

theorem compositionStep_normalized (a : Accountant) (domain : D) (metric : K)
    (d_in : Metric.Distance K) (x : ValidInput domain) (r : a.State) (m : Measurement D K TO) :
    (compositionStep a domain metric d_in x r m).Normalized := by
  unfold compositionStep
  split
  · split
    · exact Random.map_normalized _ _ (m.normalized _)
    · exact Random.pure_normalized _
  · exact Random.pure_normalized _

/-- The compositor's queryable. Its state is the accountant state alone. -/
def compositionQueryable (a : Accountant) (domain : D) (metric : K) (d_in : Metric.Distance K)
    (x : ValidInput domain) (r : a.State) : Queryable (Measurement D K TO) TO where
  State := a.State
  state := r
  step := compositionStep a domain metric d_in x
  normalized := compositionStep_normalized a domain metric d_in x

/-- The executable part of `makeAdaptiveComposition`. -/
def adaptiveCompositionProgram (domain : D) (metric : K)
    (compatible : MetricSpace.compatible domain metric)
    (a : Accountant) (d_in : Metric.Distance K) :
    MeasurementProgram D K (Queryable (Measurement D K TO) TO) where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := compatible
  function x := Random.pure (compositionQueryable a domain metric d_in x a.initial)
  map d := if (MetricSpace.covers (D := D) d d_in).val then some a.guarantee else none
  normalized _ := Random.pure_normalized _

/-! ### Privacy

The proof compares the observation of the compositor's queryable with the
concurrent composition of its children's observations. The registry of
handles exists only in this comparison. -/

/-- The observation of a child, indexed by the measurement queried. An
    inadmissible child is never started; its protocol is arbitrary. -/
noncomputable def compositionChild (E : Env) (domain : D) (metric : K) (m : Measurement D K TO) :
    Protocol (ValidInput domain) (Observable.Query TO) (Observable.Answer TO) where
  State := Observable.State TO
  init x := if h : OnSpace domain metric m then
    ((m.invoke (castInput m h.1 x)).law E).push Observable.start else Law.dirac Observable.default
  step _ s q := (Observable.step s q).law E
  init_probability x := by
    split
    · exact (m.toMeasurementProgram.world E).init_probability _
    · exact Law.dirac_probability _
  step_probability _ s q := (Observable.step s q).law_probability E (Observable.normalized s q)

private theorem push_push_eq (p : Law α) (f : α → β) (g : β → γ) (k : α → γ)
    (h : ∀ a, g (f a) = k a) : (p.push f).push g = p.push k := by
  rw [Law.push_comp]
  exact congrArg (Law.push p) (funext h)

/-- An admissible child is observed exactly as its own measurement is. -/
noncomputable def compositionChild_refinement (E : Env) (domain : D) (metric : K) (m : Measurement D K TO)
    (h : OnSpace domain metric m) (x : ValidInput domain) :
    (compositionChild E domain metric m).StateRefinement (m.toMeasurementProgram.world E) x
      (castInput m h.1 x) where
  project := id
  init_eq := by
    have e : (compositionChild E domain metric m).init x =
        ((m.invoke (castInput m h.1 x)).law E).push Observable.start := dite_eq_left h
    exact (congrArg (fun l => Law.push l id) e).trans (Law.push_id _)
  step_eq s q := by
    change Law.push ((Observable.step s q).law E) (fun a => (a.1, a.2)) = (Observable.step s q).law E
    exact Law.push_id _

/-- Executing the compositor is observed as the concurrent composition of
    the children it admits, with the accountant state as the ledger. -/
noncomputable def composition_refinement (E : Env) (domain : D) (metric : K)
    (compatible : MetricSpace.compatible domain metric) (a : Accountant)
    (d_in : Metric.Distance K) (x : ValidInput domain) :
    (concurrentProtocol (compositionChild (TO := TO) E domain metric)
      (compositionCharge a domain metric d_in) a.initial).StateRefinement
      ((adaptiveCompositionProgram (TO := TO) domain metric compatible a d_in).world E) x x where
  project s := (compositionQueryable a domain metric d_in x s.1, s.2.map Sigma.snd)
  init_eq := by
    change Law.push (Law.dirac (a.initial, [])) _ =
      Law.push ((Random.pure (compositionQueryable a domain metric d_in x a.initial)).law E) _
    rw [Random.pure_law]
    exact (Law.dirac_push _ _).trans
      (Law.dirac_push (compositionQueryable a domain metric d_in x a.initial) Observable.start).symm
  step_eq := by
    rintro ⟨r, cs⟩ (m | ⟨k, q⟩)
    all_goals change List ((i : Measurement D K TO) × Observable.State TO) at cs
    · change Law.push ((concurrentProtocol (compositionChild (TO := TO) E domain metric)
          (compositionCharge a domain metric d_in) a.initial).step x (r, cs) (.inl m)) _ =
        (Queryable.observe (compositionQueryable a domain metric d_in x r, cs.map Sigma.snd) (.inl m)).law E
      rw [Queryable.observe_law_inl]
      simp only [concurrentProtocol]
      by_cases h : OnSpace domain metric m
      · cases hc : a.chargeMap d_in r m.map with
        | none =>
          have hr : compositionCharge a domain metric d_in r m = none := by
            rw [compositionCharge, ite_eq_left h, hc]
          have hs : compositionStep a domain metric d_in x r m = Random.pure (r, none) := by
            rw [compositionStep, dite_eq_left h]
            simp only [hc]
          simp only [concurrentStep, hr, compositionQueryable, hs, Random.pure_law]
          refine (Law.dirac_push _ _).trans (Eq.trans ?_ (Law.dirac_push _ _).symm)
          rfl
        | some next =>
          have hr : compositionCharge a domain metric d_in r m = some next := by
            rw [compositionCharge, ite_eq_left h, hc]
          have hs : compositionStep a domain metric d_in x r m =
              (m.invoke (castInput m h.1 x)).map fun o => (next, some o) := by
            rw [compositionStep, dite_eq_left h]
            simp only [hc]
          simp only [concurrentStep, hr, compositionQueryable, hs, Random.map_law,
            compositionChild, dite_eq_left h, Law.push_comp]
          refine push_push_eq _ _ _ _ fun o => ?_
          exact congrArg₂ (fun l n => ((compositionQueryable a domain metric d_in x next, l),
              (some (Sum.inl n) : ConcurrentAnswer (Observable.Answer TO))))
            (List.map_append (f := Sigma.snd) (l₁ := cs) (l₂ := [⟨m, Observable.start o⟩]))
            (List.length_map (f := Sigma.snd) (as := cs)).symm
      · have hr : compositionCharge a domain metric d_in r m = none := by
          rw [compositionCharge, ite_eq_right h]
        have hs : compositionStep a domain metric d_in x r m = Random.pure (r, none) := by
          rw [compositionStep, dite_eq_right h]
        simp only [concurrentStep, hr, compositionQueryable, hs, Random.pure_law]
        refine (Law.dirac_push _ _).trans (Eq.trans ?_ (Law.dirac_push _ _).symm)
        rfl
    · change Law.push ((concurrentProtocol (compositionChild (TO := TO) E domain metric)
          (compositionCharge a domain metric d_in) a.initial).step x (r, cs) (.inr (k, q))) _ =
        (Queryable.observe (compositionQueryable a domain metric d_in x r, cs.map Sigma.snd) (.inr (k, q))).law E
      rw [Queryable.observe_law_inr]
      simp only [concurrentProtocol]
      dsimp only [compositionChild]
      cases hk : cs[k]? with
      | none =>
        simp only [concurrentStep, hk, List.getElem?_map, Option.map_none]
        exact Law.dirac_push _ _
      | some e =>
        obtain ⟨i, t⟩ := e
        simp only [concurrentStep, hk, List.getElem?_map, Option.map_some]
        refine push_push_eq _ _ _ _ fun ub => ?_
        rw [List.map_set]
        rfl

/-- OpenDP's `make_adaptive_composition`, for any accountant: a measurement
    whose output is a queryable of measurements on the same space. Since
    a compositor is itself a measurement, it can be a query to another. -/
def makeAdaptiveComposition (domain : D) (metric : K)
    (compatible : MetricSpace.compatible domain metric)
    (a : Accountant.{max 1 u, 0, v, w}) (d_in : Metric.Distance K) :
    Measurement D K (Queryable (Measurement D K TO) TO) :=
  { adaptiveCompositionProgram domain metric compatible a d_in with
    private' := by
      intro E x y d g close hmap
      change (if (MetricSpace.covers (D := D) d d_in).val then some a.guarantee else none) = some g at hmap
      split at hmap
      next hcov =>
        cases Option.some.inj hmap
        have near := (MetricSpace.covers (D := D) d d_in).property hcov domain metric x.val y.val close
        have concurrent := a.sound (compositionChild (TO := TO) E domain metric) x y
          (fun m => m.map d_in) (compositionCharge a domain metric d_in) a.initial id rfl
          (by
            intro r m next hr
            unfold compositionCharge at hr
            split at hr
            · exact a.chargeMap_sound d_in r next m.map hr
            · contradiction)
          (by
            rintro m gi hg ⟨r, next, hr⟩
            have h : OnSpace domain metric m := by
              unfold compositionCharge at hr
              split at hr
              · assumption
              · contradiction
            have close' : MetricSpace.close m.inputDomain m.inputMetric x.val y.val d_in := by
              rw [h.1, h.2]
              exact near
            exact RosterLeafPrivacy.of_refinement (compositionChild_refinement E domain metric m h x)
              (compositionChild_refinement E domain metric m h y)
              (m.private' E (castInput m h.1 x) (castInput m h.1 y) d_in gi close' hg))
        exact RosterLeafPrivacy.of_views
          (fun h n => ((composition_refinement E domain metric compatible a d_in x).view_eq h n).symm)
          (fun h n => ((composition_refinement E domain metric compatible a d_in y).view_eq h n).symm)
          concurrent
      next => contradiction }

end OpenDP.PureCore
