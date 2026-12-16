module

public import OpenDP.Dynamic.ChildRefinement

@[expose] public section

open MeasureTheory

namespace OpenDP.Dynamic

set_option warningAsError true

/-- Observe all live cells in the same world. The index can include the
    root as well as nested handles, and the slots need not have the same
    type. The immutable routing metadata is kept outside these slots. -/
def liveRegistryAt {Slot : I → Type} (observe : ∀ i, Slot i → Void IO.RealWorld → Prop)
    (s : ∀ i, Slot i) (w : Void IO.RealWorld) : Prop := ∀ i, observe i (s i) w

/-- A routed native call lifts its *joint* local kernel to the whole
    registry. The external frame is on observations of untouched cells
    in the actual return world, not on conditional response probabilities.
    This covers a logical interleaving boundary, not competing writers
    to the addressed cell, busy replies, or scheduling observations. -/
theorem routedSubmissionStepLaw {I : Type} [DecidableEq I] {Slot : I → Type}
    (prior : ∀ i, Slot i) (observe : ∀ i, Slot i → Void IO.RealWorld → Prop)
    (i : I) {cell : Std.Mutex (Slot i)} (rt : SerialMutex cell)
    (owns : ∀ s u, observe i s u ↔ rt.atState s u)
    (unique : ∀ j s t u, observe j s u → observe j t u → s = t)
    (call : EIO Error Value) (before : Entropy.Stream → Void IO.RealWorld)
    (frame : ∀ᵐ ω ∂Entropy.iid, ∀ a u, call (before ω) = submissionResponse a u →
      ∀ j, j ≠ i → observe j (prior j) u) :
    observedSubmissionStepLaw (liveRegistryAt observe) call before =
      (submissionStepLaw rt call before).push (fun (s,a) => (Function.update prior i s,a)) := by
  classical
  funext z
  obtain ⟨t,a⟩ := z
  have heq : {ω | ∃ u, liveRegistryAt observe t u ∧ call (before ω) = submissionResponse a u} =ᵐ[Entropy.iid]
      {ω | ∃ u, rt.atState (t i) u ∧ call (before ω) = submissionResponse a u ∧
        Function.update prior i (t i) = t} := by
    filter_upwards [frame] with ω framed
    constructor
    · rintro ⟨u,hw,hr⟩
      refine ⟨u,(owns _ _).mp (hw i),hr,?_⟩
      funext j
      by_cases h : j = i
      · subst j
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne h]
        exact unique j _ _ u (framed a u hr j h) (hw j)
    · rintro ⟨u,hi,hr,ht⟩
      refine ⟨u,fun j => ?_,hr⟩
      by_cases h : j = i
      · subst j
        exact (owns _ _).mpr hi
      · rw [← ht,Function.update_of_ne h]
        exact framed a u hr j h
  change Entropy.iid {ω | ∃ u, liveRegistryAt observe t u ∧ call (before ω) = submissionResponse a u} = _
  rw [measure_congr heq]
  unfold Law.push
  rw [tsum_eq_single (t i,a)]
  · by_cases h : Function.update prior i (t i) = t
    · simp only [h,ite_true,and_true,submissionStepLaw,observedSubmissionStepLaw]
    · simp [h]
  · intro z hz
    apply ite_eq_right
    intro h
    apply hz
    simpa only [Function.update_self] using congrArg (fun p : (∀ j, Slot j) × Option Value => (p.1 i,p.2)) h

/-- The usual registry instantiation uses the value and uniqueness of the
    concrete mutex snapshots, for heterogeneous live cells. -/
theorem routedMutexSubmissionStepLaw {I : Type} [DecidableEq I] {Slot : I → Type}
    (prior : ∀ i, Slot i) (cells : ∀ i, Std.Mutex (Slot i)) (mutex : ∀ i, SerialMutex (cells i))
    (i : I) (call : EIO Error Value) (before : Entropy.Stream → Void IO.RealWorld)
    (frame : ∀ᵐ ω ∂Entropy.iid, ∀ a u, call (before ω) = submissionResponse a u →
      ∀ j, j ≠ i → (mutex j).atState (prior j) u) :
    observedSubmissionStepLaw (liveRegistryAt fun j => (mutex j).atState) call before =
      (submissionStepLaw (mutex i) call before).push (fun (s,a) => (Function.update prior i s,a)) :=
  routedSubmissionStepLaw prior (fun j s w => (mutex j).atState s w) i (mutex i) (fun _ _ => Iff.rfl)
    (fun j _ _ _ => (mutex j).unique) call before frame

end OpenDP.Dynamic
