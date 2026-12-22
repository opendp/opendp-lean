module

public import OpenDP.Dynamic.ContextualLaw
public import OpenDP.Dynamic.Core
import all OpenDP.Dynamic.Definitions

@[expose] public section

open MeasureTheory
open scoped ENNReal

set_option warningAsError true

namespace OpenDP.Dynamic

local instance terminalOutcomeDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance terminalOutcomeMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance terminalOutcomeSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst :=
  k.spaceInst

/-- The terminal adapter and its law share the same boundary as submission. -/
abbrev runTerminalOutcome (r : Release (Except Error A)) := runReleaseOutcome r
def terminalResult : EST.Out Error IO.RealWorld A → Except Error A
  | .ok a _ => .ok a
  | .error e _ => .error e
abbrev terminalOutcomeEvent := @NativeSession.outcomeEvent

theorem terminalOutcome_law {g : NativeSession.Guard} {env : Entropy.Stream → Entropy.Session}
    (opened : NativeSession.Opened g env) {r : Release (Except Error A)} {p : PMF (Except Error A)}
    (realizes : NativeSession.Realizes (NativeSession.observe NativeSession.coins g) r p)
    (test : Except Error A → Bool) :
    NativeSession.coins (terminalOutcomeEvent env r test) = (p.map test) true :=
  NativeSession.actual_outcome_law opened realizes test

#print axioms terminalOutcome_law

/-- The public map of a live measurement of outcomes applies to the same
    joint success/error laws that describe its terminal invocation. -/
theorem Contextual.observedTerminalOutcome
    [Domain D] [Metric M] [MetricSpace D M] {g : NativeSession.Guard}
    {m : Contextual.EvalMeasurement D M (Except Error A)} (h : Contextual.Sound g m) :
    ∃ p : Contextual.InputLaw m, Contextual.Private m p ∧
      ∀ env, NativeSession.Opened g env → ∀ x hx test,
        NativeSession.coins (NativeSession.outcomeEvent env (m.eval x) test) = ((p x hx).map test) true := by
  obtain ⟨p,realizes,privateLaw⟩ := h
  exact ⟨p,privateLaw, fun _ opened x hx test => NativeSession.actual_outcome_law opened (realizes x hx) test⟩

#print axioms Contextual.observedTerminalOutcome

/-- Encode the declared outcome for the existing Value ABI. A true tag
    carries the released value and a false tag carries an ABI error code. -/
def encodeOutcome : Except Error Value → Value
  | .ok a => .product (.mk .bool true) a
  | .error e => .product (.mk .bool false) (.mk .nat e.codeNat)

theorem encodeOutcome_injective : Function.Injective encodeOutcome := by
  intro a b h
  cases a with
  | ok a => cases b <;> simp_all [encodeOutcome]
  | error e =>
    cases b with
    | ok b => simp [encodeOutcome] at h
    | error f =>
      cases e <;> cases f <;> simp_all [encodeOutcome,Error.codeNat]

/-- A typed release of explicit outcomes can cross the ABI as a normal
    packed measurement. Its privacy map accounts for both outcome tags
    and is inherited unchanged from the typed measurement. -/
@[no_expose] def packOutcomeMeasurement (k : SpaceKey) (m : k.LiveMeasurement (Except Error Value)) :
    PackedMeasurement :=
  .ofLive k (Contextual.postprocess m encodeOutcome) False False.elim

theorem packOutcomeMeasurement_inputSpace (k : SpaceKey) (m : k.LiveMeasurement (Except Error Value)) :
    (packOutcomeMeasurement k m).inputSpace = ⟨k,m.inputDomain,m.inputMetric,m.inputCompatible⟩ := by
  unfold packOutcomeMeasurement
  rfl

theorem packOutcomeMeasurement_assumptions (k : SpaceKey) (m : k.LiveMeasurement (Except Error Value))
    (g : NativeSession.Guard) : (packOutcomeMeasurement k m).assumptions g ↔ m.assumptions g := by
  unfold packOutcomeMeasurement
  rfl

theorem ffiMeasureMap_outcome (k : SpaceKey) (m : k.LiveMeasurement (Except Error Value))
    (v : Value) (raw : k.distance.denote) (decoded : v.readDistance k = .ok raw) (b : PrivacyGuarantee) :
    ffiMeasureMap (packOutcomeMeasurement k m) v = .ok (.mk .guarantee b) ↔
      m.map (cast k.distance_eq.symm raw) = .ok b := by
  exact ffiMeasureMap_ok (packOutcomeMeasurement k m) v raw decoded b

/-- The map's outcome law gives the mass of every event in the actual
    exported tagged return after checked decoding. -/
theorem ffiMeasureInvoke_outcome (k : SpaceKey) (m : k.LiveMeasurement (Except Error Value))
    {g : NativeSession.Guard} (live : m.assumptions g) :
    ∃ p : Contextual.InputLaw m.toProgram, Contextual.Private m.toProgram p ∧
      ∀ env, NativeSession.Opened g env → ∀ v (x : Domain.Carrier k.D),
        (⟨k,m.inputDomain,m.inputMetric,m.inputCompatible⟩ : PackedSpace).readMember v = .ok x →
        ∀ (valid : Domain.member m.inputDomain x) (test : Value → Bool),
        NativeSession.coins {z | ∃ a u,
          ffiMeasureInvoke (packOutcomeMeasurement k m) v ((env z.2).before z.1) = .ok a u ∧
            test a = true} = (((p x valid).map encodeOutcome).map test) true := by
  obtain ⟨p,realizes,privateLaw⟩ := m.checked g live
  refine ⟨p,privateLaw,fun env opened v x decoded valid test => ?_⟩
  have read : (packOutcomeMeasurement k m).inputSpace.readMember v = .ok x := decoded
  have bridge : {z : NativeSession.Sources | ∃ a u,
      ffiMeasureInvoke (packOutcomeMeasurement k m) v ((env z.2).before z.1) = .ok a u ∧ test a = true} =
      NativeSession.event env (encodeOutcome <$> m.eval x) test := by
    ext z
    exact exists_congr (fun a => exists_congr (fun u =>
      and_congr_left' (ffiMeasureInvoke_ok (packOutcomeMeasurement k m) v x read _ u a)))
  rw [bridge]
  exact NativeSession.actual_law opened (NativeSession.Realizes.map (realizes x valid) encodeOutcome) test

end OpenDP.Dynamic
