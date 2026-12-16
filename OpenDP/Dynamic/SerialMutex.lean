module

public import OpenDP.Dynamic.Core
public import OpenDP.Dynamic.StateDefinitions

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

theorem SerialMutex.unique {state : Std.Mutex S} (rt : SerialMutex state)
    {s t : S} {w : Void IO.RealWorld} (hs : rt.atState s w) (ht : rt.atState t w) : s = t := by
  obtain ⟨u,hu,_⟩ := rt.snapshot id s w hs
  obtain ⟨v,hv,_⟩ := rt.snapshot id t w ht
  exact congrArg ST.Out.val (hu.symm.trans hv)

/-- Thread an ambient observation through the actual primitive equations.
    This lets the same admission and finalization proofs account for all
    other cells without repeating the native reservation algorithm. -/
def SerialMutex.withFrame {cell : Std.Mutex S} (rt : SerialMutex cell)
    (ambient : Void IO.RealWorld → Prop) (read : snapshotFrame cell ambient)
    (write : transitionFrame cell ambient) : SerialMutex cell where
  atState s w := rt.atState s w ∧ ambient w
  snapshot f s w h := by
    obtain ⟨u,he,hu⟩ := rt.snapshot f s w h.1
    exact ⟨u,he,hu,read f h.2 he⟩
  transition f s w h := by
    obtain ⟨u,he,hu⟩ := rt.transition f s w h.1
    exact ⟨u,he,hu,write f h.2 he⟩

/-- The reservation obtained from the actual driver when the entry slot
    is idle. Denial leaves the slot unchanged; a charge is visible before
    the release, including when that release later fails. -/
theorem SerialMutex.reserve {state : Std.Mutex (BudgetSlot R)} (rt : SerialMutex state)
    (charge : R → C → Option R) (cost : C) (slot : BudgetSlot R)
    (idle : slot.busy = false) (w : Void IO.RealWorld) (entry : rt.atState slot w) :
    ∃ u, match charge slot.budget cost with
      | none => reserveBudgetQuery state charge cost w = .mk none u ∧ rt.atState slot u
      | some next =>
        let ticket := slot.generation + 1
        reserveBudgetQuery state charge cost w =
          .mk (some (mutexTransition state (fun s => (finishBudgetSlot s ticket,())))) u ∧
          rt.atState ⟨ticket,true,next⟩ u := by
  obtain ⟨v,snap,hv⟩ := rt.snapshot id slot w entry
  cases hc : charge slot.budget cost with
  | none =>
    refine ⟨v,?_,hv⟩
    simp [reserveBudgetQuery_apply,snap,BudgetSlot.ready,idle,hc]
  | some next =>
    let commit := fun s => commitBudgetSlot s slot.generation next
    obtain ⟨u,hcommit,hu⟩ := rt.transition commit slot v hv
    have h : commit slot = (⟨slot.generation+1,true,next⟩,some (slot.generation+1)) := by
      simp [commit,commitBudgetSlot,idle]
    rw [h] at hcommit hu
    refine ⟨u,?_,hu⟩
    simp only [reserveBudgetQuery_apply,snap,id_eq,BudgetSlot.ready,idle,Bool.false_eq_true,ite_false,Option.bind_some,hc]
    exact congrArg (fun t => match t with
      | .mk token s => ST.Out.mk (token.map fun ticket =>
          mutexTransition state (fun slot => (finishBudgetSlot slot ticket,()))) s) hcommit

/-- Finalizing the charged generation clears only the busy bit. The premise
    is a frame condition on the parent allocation across the admitted action;
    child operations may affect their own allocations. -/
theorem SerialMutex.finish {state : Std.Mutex (BudgetSlot R)} (rt : SerialMutex state)
    (generation : Nat) (budget : R) (w : Void IO.RealWorld)
    (charged : rt.atState ⟨generation,true,budget⟩ w) :
    ∃ u, mutexTransition state (fun s => (finishBudgetSlot s generation,())) w = .mk () u ∧
      rt.atState ⟨generation,false,budget⟩ u := by
  obtain ⟨u,h,hu⟩ := rt.transition (fun s => (finishBudgetSlot s generation,())) _ w charged
  exact ⟨u,h,by simpa [finishBudgetSlot] using hu⟩

end OpenDP.Dynamic
