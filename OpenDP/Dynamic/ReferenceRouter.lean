module

public import OpenDP.Dynamic.ReferenceStartupLayout
import all OpenDP.Dynamic.Core
import all OpenDP.Dynamic.Release
import all Init.System.IO

@[expose] public section

namespace OpenDP.Dynamic.ReferenceModel

set_option warningAsError true

variable {I A H : Type} {Slot : I → Type} [DecidableEq I]

/-- Deployment correspondence for the C client-reference operations on
    one routed native value. `h` is a native handle, not the Lean mutex.
    No premise is made about reclamation or stale pointers. -/
structure NativeAliases (refs : NativeReferences H) (h : H) (name : Nat)
    (related : Void IO.RealWorld → World Slot → Prop) : Prop where
  count : ∀ {nw w n}, related nw w → w.aliases name = n → refs.references h n nw
  retain : ∀ {nw nu w n}, related nw w → w.aliases name = n+1 → refs.retain h nw nu →
    related nu (setAliases w name (n+2))
  release : ∀ {nw nu w n}, related nw w → w.aliases name = n+1 → refs.release h nw nu →
    related nu (setAliases w name n)

/-- The only logical change of a successful ownership turn is the token
    count of the selected name, including when its route disappears. -/
inductive AliasAction where
  | retain | release

def AliasAction.count : AliasAction → Nat → Nat
  | .retain, n => n+2
  | .release, n => n

def AliasAction.call (op : AliasAction) (refs : NativeReferences H) (h : H) :=
  match op with
  | .retain => refs.retain h
  | .release => refs.release h

theorem NativeAliases.turn {refs : NativeReferences H} {h name related}
    (sim : NativeAliases (Slot := Slot) refs h name related) (op : AliasAction)
    {nw nu w n} (start : related nw w) (owned : w.aliases name = n+1) (good : WellNamed w)
    (call : op.call refs h nw nu) :
    let u := setAliases w name (op.count n)
    related nu u ∧ Boundary w u ∧ WellNamed u ∧ refs.references h (op.count n) nu ∧
      u.cells = w.cells ∧ u.locks = w.locks ∧ u.owner = w.owner ∧
      u.stream = w.stream ∧ u.head = w.head ∧
      (∀ other, other ≠ name → route u other = route w other) ∧
      route u name = if op.count n = 0 then none else route w name := by
  let u := setAliases w name (op.count n)
  have next : related nu u := by
    cases op
    · exact sim.retain start owned call
    · exact sim.release start owned call
  have step : Boundary w u := by
    cases op
    · exact .retain ⟨n,owned,rfl⟩
    · exact .release ⟨n,owned,rfl⟩
  refine ⟨next,step,step.preserves good,sim.count next (by simp [u,setAliases]),rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro other ne
    simp [route,setAliases,Function.update_of_ne ne]
  · simp [route,setAliases,owned]

/-- Tie a receipt chosen from the exact startup output to the C handle
    used by the current ownership operation. `bind` is the deployment's
    value-to-handle correspondence; it cannot authorize an unrelated raw
    value, or an alias whose count is already zero. -/
theorem NativeStartupRoster.alias_turn
    {named : ∀ i, Std.Mutex (Slot i) → CellName → Prop}
    {render : ∀ i, A → Option (Std.Mutex (Slot i)) → Value}
    {ids vs cs raws} {initial current : World Slot}
    (roster : NativeStartupRoster named render ids vs cs raws)
    (live : StartupLive initial ids vs cs) (good : WellNamed initial)
    (steps : Relation.ReflTransGen Boundary initial current)
    {k : Nat} {i name raw} (tag : ids[k]? = some i) (receipt : cs[k]? = some (some name))
    (value : raws[k]? = some raw) (idle : heapView.locked name.2 current = some false)
    {refs : NativeReferences H} {h : H} {related : Void IO.RealWorld → World Slot → Prop}
    (bind : ∀ a cell, named i cell name → raw = render i a (some cell) → NativeAliases refs h name.2 related)
    (op : AliasAction) {nw nu n} (start : related nw current) (owned : current.aliases name.2 = n+1)
    (call : op.call refs h nw nu) :
    let u := setAliases current name.2 (op.count n)
    related nu u ∧ Relation.ReflTransGen Boundary initial u ∧ WellNamed u ∧
      u.stream = current.stream ∧ u.head = current.head ∧
      (∀ other, other ≠ name.2 → route u other = route current other) ∧
      route u name.2 = (if op.count n = 0 then none else some (i,name.1)) ∧
      ∃ a slot cell, named i cell name ∧ raw = render i a (some cell) ∧ atCell i name slot u := by
  obtain ⟨a,slot,cell,isNamed,encode,here,routed⟩ := roster.resolve_alias live good steps tag receipt value
    (by simp [owned]) idle
  obtain ⟨_,_,_,_,_,initialCell,_⟩ := roster.lookup live tag receipt value
  have currentGood := (reachableOwner steps good initialCell.2.2).1
  obtain ⟨next,step,well,_,_,_,_,streams,heads,others,routeEq⟩ :=
    (bind a cell isNamed encode).turn op start owned currentGood call
  exact ⟨next,steps.tail step,well,streams,heads,others,routeEq.trans (by rw [routed]),a,slot,cell,isNamed,encode,here⟩

local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- The closure returned by filter startup is also the closure used for
    reporting. Its exported query is exactly the submission proved by
    `ffi_admittedPath`, `ffi_admittedContinue`, and `ffi_denied`, not an
    observationally equivalent substitute. -/
theorem ffi_filterSubmit (o : PackedOdometer)
    (radius : Metric.Distance o.input.kind.M) (x : Domain.Carrier o.input.kind.D)
    (hx : Domain.member o.input.domain x) {R : Type} (charge : R → PrivacyGuarantee → Option R)
    (cell : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (p : PackedMeasurement) :
    ffiQueryableEval (.queryable (o.bindFilterState radius x hx charge cell)) p =
      ffiQueryableEval (.queryable (o.bindState x hx (· radius) charge cell)) p := by
  simp only [ffiQueryableEval_bound,o.bindFilterState_submit]

open MeasureTheory in
omit [DecidableEq I] in
/-- A deterministic turn can be inserted into a finite experiment on the
    same two-source prefix. `step` relates the actual ABI return world to
    the designated reference successor; no law for the turn is assumed. -/
theorem deterministicContinue {B : Type} (xs ys : List Sampling.Byte)
    (call : (Entropy.Stream × Entropy.Stream) → EST.Out UInt64 IO.RealWorld B)
    (afterWorld : (Entropy.Stream × Entropy.Stream) → World Slot)
    (related : Void IO.RealWorld → World Slot → Prop) (tag : Except UInt64 B)
    (step : ∀ z ∈ history xs ys, related (resultWorld (call z)) (afterWorld z) ∧ resultTag (call z) = tag)
    (cont : (Entropy.Stream × Entropy.Stream) → Void IO.RealWorld → World Slot → Prop)
    (mass : ENNReal)
    (after : let next := history xs ys ∩ {z | cont z (resultWorld (call z)) (afterWorld z)}
      MeasurableSet next ∧ coins next = coins (history xs ys) * mass) :
    let event := history xs ys ∩ {z | related (resultWorld (call z)) (afterWorld z) ∧
      resultTag (call z) = tag ∧ cont z (resultWorld (call z)) (afterWorld z)}
    MeasurableSet event ∧ coins event = coins (history xs ys) * mass := by
  dsimp only at after ⊢
  rw [show history xs ys ∩ _ = history xs ys ∩ {z | cont z (resultWorld (call z)) (afterWorld z)} by
    ext z
    constructor
    · rintro ⟨past,_,_,more⟩; exact ⟨past,more⟩
    · rintro ⟨past,more⟩; exact ⟨past,(step z past).1,(step z past).2,more⟩]
  exact after

/-- Checked no-entropy operations on the exact filter closure. The
    report returns the result of re-evaluating the stored maps at the
    covered distance, not a cached value at the admission radius. -/
inductive FilterRead (o : PackedOdometer) (radius : Metric.Distance o.input.kind.M)
    {R : Type} (charge : R → PrivacyGuarantee → Option R) (slot : BudgetSlot (R × List o.ChildMap)) :
    (PackedQueryable → EIO UInt64 Value) → Except UInt64 Value → Prop where
  | deny (p : PackedMeasurement) (hk : p.input = o.input.kind)
      (compatible : let m : o.input.kind.Meas Value := hk ▸ p.value
        o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
      (cost : PrivacyGuarantee) (prepared : (show o.input.kind.Meas Value from hk ▸ p.value).map radius = .ok cost)
      (denied : charge slot.budget.1 cost = none) :
      FilterRead o radius charge slot (fun q => ffiQueryableEval (.queryable q) p) (.error Error.failedFunction.code)
  | report (distance : Value) (raw : o.input.kind.distance.denote)
      (decoded : distance.readDistance o.input.kind = .ok raw)
      (covered : o.input.covers (cast o.input.kind.distance_eq.symm raw) radius = true) :
      FilterRead o radius charge slot (fun q => ffiOdometerPrivacyLoss (.queryable q) distance)
        (((reportBudgetLedger slot.budget.2 (· (cast o.input.kind.distance_eq.symm raw))).map
          Value.realizedLoss).mapError Error.code)

/-- The actual denial or report returns related to precisely the entry
    world. The same live mutex and ledger are available to the next turn. -/
theorem FilterRead.native (other : I → Type) {o : PackedOdometer}
    {radius : Metric.Distance o.input.kind.M} (x : Domain.Carrier o.input.kind.D)
    (hx : Domain.member o.input.domain x) {R : Type} {charge : R → PrivacyGuarantee → Option R}
    {slot : BudgetSlot (R × List o.ChildMap)} {op tag} (checked : FilterRead o radius charge slot op tag)
    (cell : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (name : CellName)
    {related : Void IO.RealWorld → World (AdmissionSlots other (BudgetSlot (R × List o.ChildMap))) → Prop}
    (heap : NativeCell none name cell related) {nw w} (start : related nw w) (live : atCell none name slot w) :
    let result := op (o.bindFilterState radius x hx charge cell) nw
    related (resultWorld result) w ∧ resultTag result = tag := by
  cases checked with
  | deny p hk compatible cost prepared denied =>
    obtain ⟨nu,returned,finish⟩ := ffi_denied other o x hx (· radius) charge cell name p hk compatible
      slot cost prepared denied heap start live
    have actual := congrFun (ffi_filterSubmit o radius x hx charge cell p) nw
    dsimp only
    rw [actual,returned]
    exact ⟨finish,rfl⟩
  | report distance raw decoded covered =>
    obtain ⟨nu,returned,finish⟩ := ffi_report other o radius x hx charge cell name slot distance raw decoded covered heap start live
    dsimp only
    rw [returned]
    generalize ((reportBudgetLedger slot.budget.2 (· (cast o.input.kind.distance_eq.symm raw))).map
      Value.realizedLoss).mapError Error.code = ans
    cases ans <;> simp only [EIO.ofExcept,eioPure_apply,eioThrow_apply,resultWorld,resultTag,finish,and_self]

open MeasureTheory in
/-- A covered repricing or denial contributes its exact deterministic
    observation, then resumes on the original physical stopping prefix. -/
theorem FilterRead.continue (other : I → Type) {o : PackedOdometer}
    {radius : Metric.Distance o.input.kind.M} (x : Domain.Carrier o.input.kind.D)
    (hx : Domain.member o.input.domain x) {R : Type} {charge : R → PrivacyGuarantee → Option R}
    {slot : BudgetSlot (R × List o.ChildMap)} {op tag} (checked : FilterRead o radius charge slot op tag)
    (cell : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (name : CellName)
    {related : Void IO.RealWorld → World (AdmissionSlots other (BudgetSlot (R × List o.ChildMap))) → Prop}
    (heap : NativeCell none name cell related) (xs ys : List Sampling.Byte)
    (w : (Entropy.Stream × Entropy.Stream) → World (AdmissionSlots other (BudgetSlot (R × List o.ChildMap))))
    (nw : (Entropy.Stream × Entropy.Stream) → Void IO.RealWorld)
    (ready : ∀ z ∈ history xs ys, related (nw z) (w z) ∧ atCell none name slot (w z))
    (cont : (Entropy.Stream × Entropy.Stream) → Void IO.RealWorld →
      World (AdmissionSlots other (BudgetSlot (R × List o.ChildMap))) → Prop)
    (mass : ENNReal)
    (after : let next := history xs ys ∩ {z | cont z (resultWorld (op (o.bindFilterState radius x hx charge cell) (nw z))) (w z)}
      MeasurableSet next ∧ coins next = coins (history xs ys) * mass) :
    let call := fun z => op (o.bindFilterState radius x hx charge cell) (nw z)
    let event := history xs ys ∩ {z | related (resultWorld (call z)) (w z) ∧
      resultTag (call z) = tag ∧ cont z (resultWorld (call z)) (w z)}
    MeasurableSet event ∧ coins event = coins (history xs ys) * mass :=
  deterministicContinue xs ys _ w related tag
    (fun z past => checked.native other x hx cell name heap (ready z past).1 (ready z past).2) cont mass after

#print axioms FilterRead.continue
#print axioms deterministicContinue
#print axioms ffi_filterSubmit
#print axioms NativeAliases.turn
#print axioms NativeStartupRoster.alias_turn

end OpenDP.Dynamic.ReferenceModel
