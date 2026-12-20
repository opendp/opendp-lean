module

public import OpenDP.Dynamic.Core
public import OpenDP.Dynamic.StateDefinitions
public import OpenDP.Samplers.EntropyLawDefinitions
import all Init.System.IO

@[expose] public section

open MeasureTheory

namespace OpenDP.Dynamic

set_option warningAsError true

/-- Mass of each actual tagged result, with no conditioning on success. -/
noncomputable def nativeReleaseLaw (m : PackedMeasurement) (v : Value) (s : Entropy.Session) : Law Value :=
  fun a => Entropy.iid {ω | ∃ u, ffiMeasureInvoke m v (s.before ω) = .ok a u}

def resultWorld (result : EST.Out E IO.RealWorld A) : Void IO.RealWorld :=
  match result with
  | .ok _ u | .error _ u => u

/-- The outcome and final world of an admitted release, after its parent
    finalizer. The finalizer changes neither the release value nor its error. -/
def submissionResult (result : EST.Out Error IO.RealWorld Value)
    (u : Void IO.RealWorld) : EST.Out Error IO.RealWorld Value :=
  match result with
  | .ok a _ => .ok a u
  | .error e _ => .error e u

/-- Law of the successful tagged values of an actual call, with no
    renormalization. The corresponding completion theorem accounts for
    the complementary error event. -/
noncomputable def submissionLaw (q : PackedQueryable) (p : PackedMeasurement)
    (before : Entropy.Stream → Void IO.RealWorld) : Law Value :=
  fun a => Entropy.iid {ω | ∃ u, q.submit p (before ω) = .ok a u}

/-- Decode only the two supported outcomes. An error matching this tag
    is not necessarily a public denial without a separate phase proof. -/
def submissionResponse (a : Option Value) (u : Void IO.RealWorld) : EST.Out Error IO.RealWorld Value :=
  match a with
  | none => .error .failedFunction u
  | some v => .ok v u

/-- The ABI encodes a checked submission's denial with its existing
    error code; all successful answers and worlds are unchanged. -/
def nativeSubmissionResponse (a : Option Value) (u : Void IO.RealWorld) :
    EST.Out UInt64 IO.RealWorld Value :=
  match a with
  | none => .error Error.failedFunction.code u
  | some v => .ok v u

theorem adapt_submission_iff (call : EIO Error Value) (w u : Void IO.RealWorld) (a : Option Value) :
    EIO.adapt Error.code call w = nativeSubmissionResponse a u ↔ call w = submissionResponse a u := by
  unfold EIO.adapt
  cases hr : call w with
  | ok value z => cases a <;> simp [nativeSubmissionResponse,submissionResponse]
  | error err z =>
    cases a with
    | some value => simp [nativeSubmissionResponse,submissionResponse]
    | none => cases err <;> simp [nativeSubmissionResponse,submissionResponse,Error.code,Error.codeNat]

/-- Observe a real call's tagged outcome and a relation to its return
    world. No normalization or conditioning on completion is performed. -/
noncomputable def observedSubmissionStepLawOn {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (atState : S → Void IO.RealWorld → Prop)
    (call : EIO Error Value) (before : Ω → Void IO.RealWorld) : Law (S × Option Value) :=
  fun (s,a) => μ {ω | ∃ u, atState s u ∧ call (before ω) = submissionResponse a u}

/-- Observe the exported response and the owned state in its return world. -/
noncomputable def ffiQueryableEvalStepLaw {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (atState : S → Void IO.RealWorld → Prop)
    (handle : PackedQueryable) (request : PackedMeasurement) (before : Ω → Void IO.RealWorld) :
    Law (S × Option Value) :=
  fun (s,a) => μ {ω | ∃ u, atState s u ∧
    ffiQueryableEval (.queryable handle) request (before ω) = nativeSubmissionResponse a u}

theorem ffiQueryableEvalStepLaw_eq {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (atState : S → Void IO.RealWorld → Prop)
    (handle : PackedQueryable) (request : PackedMeasurement) (before : Ω → Void IO.RealWorld) :
    ffiQueryableEvalStepLaw μ atState handle request before =
      observedSubmissionStepLawOn μ atState (handle.submit request) before := by
  funext z
  obtain ⟨slot,a⟩ := z
  simp only [ffiQueryableEvalStepLaw,observedSubmissionStepLawOn,ffiQueryableEval_bound,adapt_submission_iff]

/-- Single-source observation of a submission. -/
noncomputable def observedSubmissionStepLaw (atState : S → Void IO.RealWorld → Prop)
    (call : EIO Error Value) (before : Entropy.Stream → Void IO.RealWorld) : Law (S × Option Value) :=
  fun (s,a) => Entropy.iid {ω | ∃ u, atState s u ∧ call (before ω) = submissionResponse a u}

/-- The joint call law when observing just the owned slot. -/
noncomputable def submissionStepLaw {state : Std.Mutex S} (rt : SerialMutex state)
    (call : EIO Error Value) (before : Entropy.Stream → Void IO.RealWorld) : Law (S × Option Value) :=
  observedSubmissionStepLaw rt.atState call before

/-- Observe all live cells in the same world. The index can include the
    root as well as nested handles, and the slots need not have the same
    type. The immutable routing metadata is kept outside these slots. -/
def liveRegistryAt {Slot : I → Type} (observe : ∀ i, Slot i → Void IO.RealWorld → Prop)
    (s : ∀ i, Slot i) (w : Void IO.RealWorld) : Prop := ∀ i, observe i (s i) w

end OpenDP.Dynamic
