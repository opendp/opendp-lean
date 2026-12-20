module

public import OpenDP.Dynamic.ContextualLaw
public import OpenDP.Dynamic.Core
import all OpenDP.Dynamic.Definitions
import all Init.System.IO
import all Init.System.ST

@[expose] public section

open MeasureTheory
open scoped ENNReal

set_option warningAsError true

namespace OpenDP.Dynamic

local instance terminalOutcomeDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance terminalOutcomeMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance terminalOutcomeSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst :=
  k.spaceInst

/-- A declared public error is a value inside the release session. Translate
    it to an IO error only at the terminal boundary, after committing the
    release's entropy use. -/
def runTerminalOutcome (r : Release (Except Error A)) : EIO Error A :=
  runRelease r >>= EIO.ofExcept

/-- Read the visible tag and payload of a terminal call. -/
def terminalResult : EST.Out Error IO.RealWorld A → Except Error A
  | .ok a _ => .ok a
  | .error e _ => .error e

private theorem runTerminalOutcome_success {r : Release (Except Error A)} {w u : NativeSession.World}
    {a : Except Error A} (h : runRelease r w = .ok a u) :
    terminalResult (runTerminalOutcome r w) = a := by
  unfold runTerminalOutcome
  change terminalResult (EST.bind (runRelease r) EIO.ofExcept w) = a
  unfold EST.bind
  rw [h]
  cases a <;> rfl

/-- The actual terminal observation includes both successful values and
    errors. It ignores the opaque final IO world. -/
def terminalOutcomeEvent (env : Entropy.Stream → Entropy.Session)
    (r : Release (Except Error A)) (test : Except Error A → Bool) : Set NativeSession.Sources :=
  {z | test (terminalResult (runTerminalOutcome r ((env z.2).before z.1))) = true}

/-- Declared errors contribute their actual mass. The live premise gives
    almost-sure completion of the underlying release of an explicit outcome,
    which accounts for source and evaluator failures outside that law. -/
theorem terminalOutcome_law {g : NativeSession.Guard} {env : Entropy.Stream → Entropy.Session}
    (opened : NativeSession.Opened g env) {r : Release (Except Error A)} {p : PMF (Except Error A)}
    (realizes : NativeSession.Realizes (NativeSession.observe NativeSession.coins g) r p)
    (test : Except Error A → Bool) :
    NativeSession.coins (terminalOutcomeEvent env r test) = (p.map test) true := by
  rw [← NativeSession.actual_law opened realizes test]
  apply measure_congr
  filter_upwards [NativeSession.successful opened realizes] with z hz
  obtain ⟨a,u,he⟩ := hz
  simp only [terminalOutcomeEvent, NativeSession.event, Set.mem_ofPred_eq,
    runTerminalOutcome_success he, he, EST.Out.ok.injEq]
  exact ⟨fun h => ⟨a,u,⟨rfl,rfl⟩,h⟩, fun ⟨b,_,⟨hab,_⟩,hb⟩ => hab.symm ▸ hb⟩

/-- The public map of a live measurement of outcomes applies to the same
    joint success/error laws that describe its terminal invocation. -/
theorem Contextual.observedTerminalOutcome
    [Domain D] [Metric M] [MetricSpace D M] {g : NativeSession.Guard}
    {m : Contextual.EvalMeasurement D M (Except Error A)} (h : Contextual.Sound g m) :
    ∃ p : Contextual.InputLaw m, Contextual.Private m p ∧
      ∀ env, NativeSession.Opened g env → ∀ x hx test,
        NativeSession.coins (terminalOutcomeEvent env (m.eval x) test) = ((p x hx).map test) true := by
  obtain ⟨p,realizes,privateLaw⟩ := h
  exact ⟨p,privateLaw, fun _ opened x hx test => terminalOutcome_law opened (realizes x hx) test⟩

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
  let encoded := Contextual.postprocess m encodeOutcome
  .ofProgram k encoded.toProgram false False False.elim encoded.assumptions
    (fun g h => ⟨rfl,encoded.checked g h⟩)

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
  unfold packOutcomeMeasurement
  exact ffiMeasureMap_ok (.ofProgram k (Contextual.postprocess m encodeOutcome).toProgram
    false False False.elim (Contextual.postprocess m encodeOutcome).assumptions
    (fun g h => ⟨rfl,(Contextual.postprocess m encodeOutcome).checked g h⟩))
    v raw decoded b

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
