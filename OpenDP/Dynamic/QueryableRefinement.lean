module

public import OpenDP.Dynamic.Core
public import OpenDP.QueryableRefinement

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

/-- An authorized native odometer reservation identifies its two mutex
    operations and generation-bound finalizer. At the commit's linearization
    point, histories up to that point and since the read suffice to extend
    the very same reservation trace. Neither private success nor completion
    is needed. The histories of the actual mutex are a runtime obligation. -/
theorem PackedOdometer.reserve_replay (o : PackedOdometer)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R) (initial : R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (m : o.ChildMap)
    (w u : Void IO.RealWorld) (finish : BaseIO Unit)
    (he : o.reserve prepare charge state m w = .ok (some finish) u) :
    let policy := preparedBudgetCharge charge (fun i => (prepare i).toOption)
    ∃ snapshot v next ticket,
      mutexSnapshot state id w = .mk snapshot v ∧
      mutexTransition state (fun s => commitBudgetSlot s snapshot.generation next) v = .mk (some ticket) u ∧
      finish = mutexTransition state (fun s => (finishBudgetSlot s ticket,())) ∧
      next.2 = m :: snapshot.budget.2 ∧
      ∀ current, ReservationTrace policy (BudgetSlot.initial (initial,[])) current →
        ReservationTrace policy snapshot current →
        ReservationTrace policy (BudgetSlot.initial (initial,[]))
          (commitBudgetSlot current snapshot.generation next).1 := by
  rw [o.reserve_apply] at he
  cases hp : prepare m with
  | error e => simp [hp] at he
  | ok c =>
    simp only [hp] at he
    cases hr : reserveBudgetQuery state (recordBudgetCharge charge) (c,m) w with
    | mk token t =>
      simp only [hr] at he
      injection he with ht hu
      cases ht
      cases hu
      obtain ⟨snapshot,v,next,ticket,hs,hn,hc,hf⟩ :=
        reserveBudgetQuery_authorized state (recordBudgetCharge charge) (c,m) w u finish hr
      have hcharge : recordBudgetCharge charge snapshot.budget (c,m) = some next := by
        by_cases hb : snapshot.busy = true
        · simp [BudgetSlot.ready,hb] at hn
        · simpa [BudgetSlot.ready,hb] using hn
      have hn' : preparedBudgetCharge charge (fun i => (prepare i).toOption) snapshot.budget m = some next := by
        simpa [preparedBudgetCharge,hp,Except.toOption] using hcharge
      refine ⟨snapshot,v,next,ticket,hs,hc,hf,?_,fun _ hprev hinterval =>
        ReservationTrace.commit _ hprev hinterval hn'⟩
      cases hcost : charge snapshot.budget.1 c with
      | none => simp [recordBudgetCharge,hcost] at hcharge
      | some cost => simpa [recordBudgetCharge,hcost] using (congrArg (Option.map Prod.snd) hcharge).symm

/-- A report reads the ledger at one point, may finish at another, and
    needs no idle-state hypothesis. With the observed slot and an admitted
    routing transcript for that prefix, it computes exactly the report
    of replay, and the transcript is compatible with the actual cap.
    The snapshot and routing hypotheses are at the runtime boundary;
    this does not give a privacy law for observable failures or timing. -/
theorem PackedOdometer.report_replay (o : PackedOdometer)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R) (initial : R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (d : @Metric.Distance _ o.input.kind.metricInst)
    (hd : o.covers d = true) (w v : Void IO.RealWorld)
    (slot : BudgetSlot (R × List o.ChildMap))
    (hread : mutexSnapshot state (fun s => s.budget.2) w = .mk slot.budget.2 v)
    (htrace : ReservationTrace (preparedBudgetCharge charge (fun m => (prepare m).toOption))
      (BudgetSlot.initial (initial,[])) slot)
    (h : History (ConcurrentQuery o.ChildMap Q) (ConcurrentAnswer A))
    (hs : List (o.ChildMap × History Q A))
    (hu : concurrentReplay (fun (_ : Unit) (_ : o.ChildMap) => some ()) () h = some ((),hs))
    (hledger : concurrentSpawnHistory h = slot.budget.2.map fun m => (m,some ())) :
    concurrentReplay (fun r m => (prepare m).toOption.bind (charge r)) initial h =
      some (slot.budget.1,hs) ∧
    o.report state d w = EIO.ofExcept (((hs.map Prod.fst).mapM (fun m : o.ChildMap => m d)).map realizedCosts) v := by
  refine ⟨ReservationTrace.concurrentReplay charge _ initial htrace h hs hu hledger,?_⟩
  have hids := concurrentSpawnHistory_ids h hs hu
  rw [hledger,List.map_map] at hids
  have hmaps : slot.budget.2.reverse = hs.map Prod.fst := by
    simpa [Function.comp_def] using congrArg List.reverse hids
  rw [o.report_apply state d hd w, hread]
  simp only [reportBudgetLedger,hmaps]

end OpenDP.Dynamic
