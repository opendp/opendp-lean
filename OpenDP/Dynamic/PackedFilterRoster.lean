module

public import OpenDP.Dynamic.PackedMixed
public import Mathlib.Algebra.BigOperators.Fin
import all Init.System.IO

@[expose] public section

open scoped BigOperators

namespace OpenDP.Dynamic

set_option warningAsError true

local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

private def zCap (rho delta : Rat) : PrivacyGuarantee := .symmetric {zcdp := some ⟨rho,delta⟩}

private theorem zCap_product (rho sigma delta eta : Rat) :
    (zCap rho delta).product (zCap sigma eta) = zCap (rho+sigma) (productSlack delta eta) := rfl

private theorem zCap_fold (rho : I → Rat) (delta : Rat) (covered : Bool) (i : I) (ids : List I) :
    compositionGuaranteeM (F := Except Error) (fun j =>
      if covered then .ok (zCap (rho j) delta) else .error .invalidDistance) (i :: ids) =
    if covered then .ok (zCap (((i :: ids).map rho).sum)
      (1-((i :: ids).map fun _ => 1-delta).prod)) else .error .invalidDistance := by
  cases covered
  · cases ids <;> rfl
  · induction ids generalizing i with
    | nil => simp [compositionGuaranteeM]
    | cons j ids ih =>
      change (do
        let rest ← compositionGuaranteeM (F := Except Error) (fun k => .ok (zCap (rho k) delta)) (j :: ids)
        pure ((zCap (rho i) delta).product rest)) = _
      have tail := ih j
      simp only [ite_true] at tail ⊢
      rw [tail]
      simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,zCap_product,List.map_cons,List.sum_cons,
        List.prod_cons,productSlack,sub_sub_cancel]

/-- All occurrences have the same checked space and charge rule, but
    carry their own public cap. -/
def zCDPRosterLeaf (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (rho delta : Rat) : PackedMeasurement :=
  packOdometerFilter o d (rho,1) (zCDPFilterCharge delta)
    (approxZCDPBudgetMap (fun e => o.input.covers e d) (rho,delta))

private theorem zCDPRosterLeaf_space (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (rho delta : Rat) : (zCDPRosterLeaf o d rho delta).inputSpace = o.input :=
  packOdometerFilter_inputSpace _ _ _ _ _

private def zRosterKey (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (rho delta : Rat) : {p : PackedMeasurement // p.input = o.input.kind} :=
  ⟨zCDPRosterLeaf o d rho delta,congrArg PackedSpace.kind (zCDPRosterLeaf_space o d rho delta)⟩

def allocateZSlot (o : PackedOdometer) (rho : Rat) :
    Release (Std.Mutex (BudgetSlot ((Rat × Rat) × List o.ChildMap))) := fun _ c w =>
  match Std.Mutex.new (BudgetSlot.initial ((rho,1),([] : List o.ChildMap))) w with
  | .mk cell u => .ok (cell,c) u

/-- The concrete initialization obligations for any nonempty finite
    roster. The trace lists only actual mutex allocations, not a presumed
    observation law. Distinct slots are owned at the end of startup. -/
structure ZCDPFilterRosterLaunch {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {n : Nat} {delta : Rat} (rho : Fin (n+1) → Rat)
    (run : FilterRosterRuntime (Fin (n+1)) o d (zCDPFilterCharge delta)) where
  before : ValidInput o.input.domain → Void IO.RealWorld
  open_allocate : ∀ x, ∃ h s u,
    Entropy.openSource (before x) = .ok h s ∧
    Release.Traverses h ((List.finRange (n+1)).map fun i => allocateZSlot o (rho i))
      ((List.finRange (n+1)).map (run.cell x)) (Compact.cursor []) s (Compact.cursor []) u ∧
    Function.Injective (run.cell x) ∧
    ∀ i, ((run.runs [] (fun j => (0,(rho j,1),[])) i).mutex x).atState
      (BudgetSlot.initial ((rho i,1),[])) u

/-- Actual full decoded-map privacy for nonempty flat rosters of scalar
    zCDP filters with arbitrary (possibly different) rho caps and a common
    slack. The same cells found in the startup result are used for every
    adaptive routed submission. -/
theorem FilterRosterRuntime.packed_zCDPRoster {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {n : Nat} (delta : Rat) (validDelta : 0 ≤ delta ∧ delta < 1) (rho : Fin (n+1) → Rat)
    (validRho : ∀ i, 0 ≤ rho i) (run : FilterRosterRuntime (Fin (n+1)) o d (zCDPFilterCharge delta))
    (init : ZCDPFilterRosterLaunch rho run) (builtin : o.input.kind.Builtin) (r : PackedMeasurement)
    (made : PackedMeasurement.compose ((List.finRange (n+1)).map fun i => zCDPRosterLeaf o d (rho i) delta) = .ok r) :
    r.ViewRefines o.input (filterRosterProtocol (d := d) (zCDPFilterCharge delta) (fun i => (rho i,1)))
      ((run.protocol (fun i => (rho i,1))).view) ∧
    ∀ (x : ValidInput o.input.domain) v, o.input.readMember v = .ok x.val →
      let bound := fun i => o.bindFilterState d x.val x.property (zCDPFilterCharge delta) (run.cell x i)
      let xs := (List.finRange (n+1)).map (Value.queryable ∘ bound)
      ∃ u, ffiMeasureInvoke r v (init.before x) = .ok (.list xs.toArray) u ∧
        Function.Injective (run.cell x) ∧
        (∀ i, ((run.runs [] (fun j => (0,(rho j,1),[])) i).mutex x).atState
          (BudgetSlot.initial ((rho i,1),[])) u) ∧
        ∀ history prior (i : Fin (n+1)) req,
          rosterCall xs i.val req = some (EIO.adapt Error.code
            ((o.bindFilterState d x.val x.property (zCDPFilterCharge delta)
              (((run.runs history prior) i).cell x)).submit req)) := by
  let p := fun i => zRosterKey o d (rho i) delta
  let tail := (List.finRange n).map Fin.succ
  have roster : List.finRange (n+1) = 0 :: tail := List.finRange_succ
  have made' : PackedMeasurement.compose ((p 0 :: tail.map p).map Subtype.val) = .ok r := by
    simpa only [roster,List.map_cons,List.map_map,Function.comp_def,p,zRosterKey] using made
  obtain ⟨key,_,mapped⟩ := PackedMeasurement.ordered_execution o.input.kind (p 0) (tail.map p) r made'
  obtain ⟨_,invoked⟩ := PackedMeasurement.ordered_invoke o.input.kind (p 0) (tail.map p) r made'
  have space : r.inputSpace = o.input :=
    ((p 0).val.compose_inputSpace ((tail.map p).map Subtype.val) r made').trans
      (zCDPRosterLeaf_space o d _ _)
  refine ⟨⟨space,builtin,?_,run.view_eq _⟩,?_⟩
  · intro e g x y claim close
    change (show o.input.kind.Meas Value from key ▸ r.value).map e = .ok g at claim
    rw [mapped] at claim
    have leaf (i : Fin (n+1)) : (show o.input.kind.Meas Value from (p i).property ▸ (p i).val.value).map e =
        if o.input.covers e d then .ok (zCap (rho i) delta) else .error .invalidDistance := by
      calc
        _ = (match approxZCDPBudgetMap (fun e => o.input.covers e d) (rho i,delta) e with
          | some b => Except.ok b | none => Except.error Error.invalidDistance) :=
            packOdometerFilter_map o d (rho i,1) (zCDPFilterCharge delta) _ (p i).property e
        _ = _ := by cases h : o.input.covers e d <;> simp [approxZCDPBudgetMap,h,zCap]
    have eq : compositionGuaranteeM (fun (m : o.input.kind.Meas Value) => m.map e)
        ((p 0 :: tail.map p).map fun (q : {p : PackedMeasurement // p.input = o.input.kind}) =>
          q.property ▸ q.val.value) =
        compositionGuaranteeM (F := Except Error) (fun i => if o.input.covers e d then
          .ok (zCap (rho i) delta) else .error .invalidDistance) (0 :: tail) := by
      -- The roster map is exactly the original order and right-fold, with
      -- each native map evaluated at the checked distance.
      rw [show (p 0 :: tail.map p) = (0 :: tail).map p from rfl,List.map_map]
      rw [compositionGuaranteeM_map]
      congr 1
      funext i
      exact leaf i
    rw [eq,zCap_fold] at claim
    by_cases covered : o.input.covers e d = true
    · simp only [covered,ite_true] at claim
      have eg := Except.ok.inj claim
      subst g
      have xy := o.input.covers_sound builtin.1 builtin.2 e d covered x.val y.val close
      intro analyst k
      have h := run.approxZCDP delta validDelta rho validRho x y xy analyst k
      change (zCap (∑ i, rho i) (1-∏ _ : Fin (n+1), (1-delta))).Holds
        ((run.protocol (fun i => (rho i,1))).view x analyst k)
        ((run.protocol (fun i => (rho i,1))).view y analyst k) at h
      rw [run.view_eq _ x,run.view_eq _ y] at h
      simpa only [← roster,← Fin.sum_univ_def,← Fin.prod_univ_def,zCap] using h
    · simp [covered] at claim
  · intro x v decoded
    obtain ⟨h,s,u,opened,allocations,distinct,live⟩ := init.open_allocate x
    refine ⟨u,?_,distinct,live,?_⟩
    swap
    · intro history prior i req
      rw [run.owns]
      exact rosterCall_at (by simpa only [List.length_map,List.length_finRange] using i.isLt)
        (by simp [Function.comp_def]) req
    let bound := fun i => o.bindFilterState d x.val x.property (zCDPFilterCharge delta) (run.cell x i)
    apply (invoked x.val v h (init.before x) s u _
      (readMember_rekey _ _ space key v x.val decoded) opened).mpr
    refine ⟨_,Compact.cursor [],?_,rfl⟩
    have allocated (i : Fin (n+1)) (c : Compact.Cursor) (w : Void IO.RealWorld) :
        (show o.input.kind.Meas Value from (p i).property ▸ (p i).val.value).eval x.val h c w =
        match Std.Mutex.new (BudgetSlot.initial ((rho i,1),([] : List o.ChildMap))) w with
        | .mk cell z => .ok (.queryable (o.bindFilterState d x.val x.property (zCDPFilterCharge delta) cell),c) z := by
      obtain ⟨_,eq⟩ := packOdometerFilter_eval_allocated o d (rho i,1) (zCDPFilterCharge delta)
        (approxZCDPBudgetMap (fun e => o.input.covers e d) (rho i,delta)) x.val x.property h c w
      exact eq
    have steps := allocations.mapOccurrences
      (fun i => (show o.input.kind.Meas Value from (p i).property ▸ (p i).val.value).eval x.val)
      (Value.queryable ∘ bound) (by
        intro i _ c w d' z alloc
        rw [allocated]
        unfold allocateZSlot at alloc
        cases hnew : Std.Mutex.new (BudgetSlot.initial ((rho i,(1 : Rat)),([] : List o.ChildMap))) w with
        | mk cell u' =>
          rw [hnew] at alloc
          cases alloc
          rfl)
    simpa only [roster,List.map_cons,List.map_map,Function.comp_def] using steps

end OpenDP.Dynamic
