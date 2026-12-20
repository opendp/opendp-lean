module

public import OpenDP.Dynamic.RecursiveMixedRDP
public import OpenDP.Dynamic.PackedBudgetLeaves
import all OpenDP.Dynamic.Core

@[expose] public section

open scoped ENNReal
open FloatLib.Floats.Formats.BinaryInterchange

namespace OpenDP.Dynamic

set_option warningAsError true

local instance rdpLeavesDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance rdpLeavesMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance rdpLeavesSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- For a native exact grid filter with an ordinary request catalogue,
    choose each good response kernel once, before any observations. All
    grid moments are proved on this same protocol and the same ledger. -/
theorem exactRDPFilter_strong {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) {orders : Array Numerics.Binary64}
    (caps : Vector Rat orders.size) (delta : Rat) (initial : RDPFilterState orders)
    (checked : exactRDPInitial orders caps delta = some initial)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (rev : Bool) :
    ((BudgetChildMode.filter o initial (fun s g => s.addRDPWithin g caps delta)).protocol
      (d := d) catalogue).StrongMixture (if rev then y else x) (if rev then x else y) delta
      (RenyiCoreHolds (tableCurve orders (renyiCapTable orders caps).values)) :=
  exactRDPBudget_strong (fun z q => ((catalogue q).sampler z).law)
    (fun z q => (catalogue q).normalized z) (fun q => (catalogue q).cost) caps delta initial checked x y
    (fun q => (catalogue q).map_holds d x y close) rev

/-- The initializer is exactly the packed native filter, not a second
    implementation of the grid accountant. -/
def exactRDPFilterStart (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    {orders : Array Numerics.Binary64} (caps : Vector Rat orders.size) (delta : Rat)
    (initial : RDPFilterState orders)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ()) :
    SerialChildRequest o (BudgetSlot (RDPFilterState orders × List o.ChildMap)) :=
  let charge (s : RDPFilterState orders) g := s.addRDPWithin g caps delta
  let privacy e := exactRDPFilterMap orders caps (fun e => o.input.covers e d) e delta
  let space := packOdometerFilter_inputSpace o d initial charge privacy
  .filter o d initial charge privacy (congrArg PackedSpace.kind space) (checked_rekey _ _ space _ checked)

/-- Checked ABI arguments build exactly the initializer used by the leaf
    theorem, with no replacement of the public map or charge function. -/
theorem exactRDPFilterStart_builder (o : PackedOdometer) (distance : Value)
    (d : Metric.Distance o.input.kind.M) (decoded : o.filterDistance distance = .ok d)
    (xs ys : Array Float) (rs : List Rat) (bounds : ys.toList.mapM decodeFloat = some rs)
    (size : rs.toArray.size = (xs.map Numerics.ofFloat).size)
    (bits : UInt64) (delta : Rat) (slack : decodeFloat (Float.ofBits bits) = some delta)
    (initial : RDPFilterState (xs.map Numerics.ofFloat))
    (validated : exactRDPInitial (xs.map Numerics.ofFloat) ⟨rs.toArray,size⟩ delta = some initial)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ()) :
    ffiMakeExactRDPFilter (.odometer o) distance (.mk .f64Array ⟨xs⟩) (.mk .f64Array ⟨ys⟩) bits =
      .ok (exactRDPFilterStart o d ⟨rs.toArray,size⟩ delta initial checked).packed := by
  simp [ffiMakeExactRDPFilter,decoded,Value.read,Value.as,bounds,size,slack,validated,
    exactRDPFilterStart,SerialChildRequest.filter,Bind.bind,Except.bind,Except.mapError,Except.pure,Pure.pure]

private theorem exactRDPFilterStart_map (o : PackedOdometer) (d e : Metric.Distance o.input.kind.M)
    {orders : Array Numerics.Binary64} (caps : Vector Rat orders.size) (delta : Rat) (initial : RDPFilterState orders)
    (checked) : (exactRDPFilterStart o d caps delta initial checked).publicMap e =
      if o.input.covers e d then .ok (.symmetric {renyi := some (RecursiveBranch.rdpCap orders caps delta).representation})
      else .error .invalidDistance := by
  let privacy e := exactRDPFilterMap orders caps (fun e => o.input.covers e d) e delta
  let charge (s : RDPFilterState orders) g := s.addRDPWithin g caps delta
  calc
    _ = (match privacy e with | some g => .ok g | none => .error .invalidDistance) :=
      packOdometerFilter_map o d initial charge privacy
        (congrArg PackedSpace.kind (packOdometerFilter_inputSpace o d initial charge privacy)) e
    _ = _ := by cases h : o.input.covers e d <;> simp [privacy,exactRDPFilterMap,RecursiveBranch.rdpCap,h]

/-- A successful native exact-RDP map supplies the full positional leaf
    contract, including positive slack. This is an input to the shared
    pair/list startup and continuation theorems. -/
theorem exactRDPFilterStart_rosterLeaf {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) {orders : Array Numerics.Binary64}
    (caps : Vector Rat orders.size) (delta : Rat) (initial : RDPFilterState orders)
    (validated : exactRDPInitial orders caps delta = some initial)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (exactRDPFilterStart o d caps delta initial checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e) :
    RosterLeafPrivacy ((BudgetChildMode.filter o initial (fun s g => s.addRDPWithin g caps delta)).protocol
      (d := d) catalogue) x y g := by
  rw [exactRDPFilterStart_map] at mapped
  split at mapped
  next cover =>
    cases Except.ok.inj mapped
    have near := o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close
    exact RecursiveBranch.rdpCap_rosterLeaf _ x y caps delta
      (exactRDPFilter_strong catalogue caps delta initial validated x y near false)
      (exactRDPFilter_strong catalogue caps delta initial validated x y near true)
  next => contradiction

/-- A standalone grid filter can be admitted as a child by the same
    finite-table selector as a recursively composed grid filter. -/
theorem exactRDPFilterStart_asChild {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) {orders parentOrders : Array Numerics.Binary64}
    (caps : Vector Rat orders.size) (delta : Rat) (initial : RDPFilterState orders)
    (validated : exactRDPInitial orders caps delta = some initial)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (exactRDPFilterStart o d caps delta initial checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e)
    (rev : Bool) (t : RenyiTable parentOrders) (selected : (RecursiveBranch.rdpDirection g rev).mixtureTable parentOrders = some t)
    (finite : ∀ j : Fin parentOrders.size, Model.isFinite t.values[j.val] = true) :
    ((BudgetChildMode.filter o initial (fun s g => s.addRDPWithin g caps delta)).protocol (d := d) catalogue).StrongMixture
      (if rev then y else x) (if rev then x else y) t.delta (GridRenyiBound parentOrders (fun j => Model.toReal t.values[j.val])) := by
  rw [exactRDPFilterStart_map] at mapped
  split at mapped
  next cover =>
    have near := o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close
    exact RecursiveBranch.rdpCap_asChild _ x y caps delta g (Except.ok.inj mapped).symm rev t selected finite
      (exactRDPFilter_strong catalogue caps delta initial validated x y near rev)
  next => contradiction

/-- Recover the parent's finite table from successful admission. The child's
    actual startup map supplies its declared slack and cap; tabulation transports
    the same good protocol to the selected parent orders. -/
theorem exactRDPFilterStart_contextualAsChild {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q H : Type} {g : NativeSession.Guard} (catalogue : Q → ContextualSerialRequest o.input g (· d))
    {orders parentOrders : Array Numerics.Binary64}
    (caps : Vector Rat orders.size) (delta : Rat) (initial : RDPFilterState orders)
    (validated : exactRDPInitial orders caps delta = some initial)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) {cost : PrivacyGuarantee}
    (mapped : (exactRDPFilterStart o d caps delta initial checked).publicMap e = .ok cost)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e)
    (rev : Bool) {t : RenyiTable parentOrders}
    (selected : (RecursiveBranch.rdpDirection cost rev).mixtureTable parentOrders = some t)
    (parentCaps : Vector Rat parentOrders.size) (parentSlack : Rat) (strict : parentSlack < 1)
    (admitted : ∃ s next : RDPFilterState parentOrders, s.addRDPWithin cost parentCaps parentSlack = some next) :
    ((RecursiveNode.contextualFilterLeaf o d initial (fun s c => s.addRDPWithin c caps delta)
      catalogue : RecursiveNode _ _ _ H).spec).StrongMixture (if rev then y else x) (if rev then x else y)
      t.delta (GridRenyiBound parentOrders (fun j => Model.toReal t.values[j.val])) := by
  rw [exactRDPFilterStart_map] at mapped
  split at mapped
  next cover =>
    have near := o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close
    apply RecursiveBranch.rdpCap_asChild _ x y caps delta cost (Except.ok.inj mapped).symm rev t selected
      (RecursiveBranch.rdp_selected_finite parentCaps parentSlack strict selected admitted)
    exact exactRDPBudget_strong (fun z q => ((catalogue q).reply z : Law Value))
      (fun z q => ((catalogue q).reply z).tsum_coe) (fun q => (catalogue q).cost)
      caps delta initial validated x y (fun q => (catalogue q).map_holds x y near) rev
  next => contradiction

/-- Each admitted request uses the same direction-specific singleton
    table regardless of which slot admitted it. This lets us choose one
    good response per query while accounting against the declared slots. -/
theorem fixedRDP_strong {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (order : Numerics.Binary64)
    (slots : List (Rat × Rat)) (validSlots : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (rev : Bool) :
    let total := scalarMixtureTotal slots
    ((BudgetChildMode.fixed slots (fixedSlotCharge (fixedApproxRenyiAllows order))).protocol (d := d) catalogue).StrongMixture
      (if rev then y else x) (if rev then x else y) total.2
      (RenyiCoreHolds (tableCurve #[order] (renyiCapTable #[order] ⟨#[total.1],rfl⟩).values)) :=
  fixedRDPBudget_strong (fun z q => ((catalogue q).sampler z).law)
    (fun z q => (catalogue q).normalized z) (fun q => (catalogue q).cost) order slots validSlots x y
    (fun q => (catalogue q).map_holds d x y close) rev

/-- Proof-side request for the existing fixed single-order builder. -/
def fixedRDPStart (o : PackedOdometer) (d : Metric.Distance o.input.kind.M) (order : Numerics.Binary64)
    (slots : List (Rat × Rat))
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ()) :
    SerialChildRequest o (BudgetSlot (List (Rat × Rat))) :=
  let charge := fixedSlotCharge (fixedApproxRenyiAllows order)
  let cap := fixedApproxRenyiMap order (fun e => o.input.covers e d) slots
  let h := packBudgetComposition_inputSpace o.input d slots charge cap
  .fixed o d slots charge cap (congrArg PackedSpace.kind h) (checked_rekey _ _ h _ checked)

/-- Identification with the actual single-order ABI constructor, after
    public validation of distance, arrays and Rényi order. -/
theorem fixedRDPStart_builder (o : PackedOdometer) (distance : Value)
    (raw : o.input.kind.distance.denote) (decoded : distance.readDistance o.input.kind = .ok raw)
    (xs ys : Array Float) (costs slacks : List Rat)
    (cost : xs.toList.mapM decodeFloat = some costs) (slack : ys.toList.mapM decodeFloat = some slacks)
    (len : costs.length = slacks.length) (orderBits : UInt64) (alpha : Rat)
    (ha : Model.toRat? (Numerics.ofFloat (Float.ofBits orderBits)) = some alpha) (above : 1 < alpha)
    (valid : ∀ b ∈ costs.zip slacks, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ()) :
    let d := cast o.input.kind.distance_eq.symm raw
    ffiMakeAdaptiveRenyi o.input distance (.mk .f64Array ⟨xs⟩) (.mk .f64Array ⟨ys⟩) orderBits =
      .ok (fixedRDPStart o d (Numerics.ofFloat (Float.ofBits orderBits)) (costs.zip slacks) checked).packed := by
  simp [ffiMakeAdaptiveRenyi,decoded,Value.read,Value.as,cost,slack,len,ha,above,fixedRDPStart,
    SerialChildRequest.fixed,Bind.bind,Except.bind,Except.mapError,Except.pure,Pure.pure]
  rw [ite_eq_left (And.intro above valid)]

private theorem fixedRDPStart_map (o : PackedOdometer) (d e : Metric.Distance o.input.kind.M)
    (order : Numerics.Binary64) (slots : List (Rat × Rat)) (checked) :
    let total := scalarMixtureTotal slots
    (fixedRDPStart o d order slots checked).publicMap e =
      if o.input.covers e d then .ok (.symmetric
        {renyi := some (RecursiveBranch.rdpCap #[order] ⟨#[total.1],rfl⟩ total.2).representation})
      else .error .invalidDistance := by
  let privacy := fixedApproxRenyiMap order (fun e => o.input.covers e d) slots
  let charge := fixedSlotCharge (fixedApproxRenyiAllows order)
  calc
    _ = (match privacy e with | some g => .ok g | none => .error .invalidDistance) :=
      packBudgetComposition_map o.input d slots charge privacy
        (congrArg PackedSpace.kind (packBudgetComposition_inputSpace o.input d slots charge privacy)) e
    _ = _ := by cases h : o.input.covers e d <;> simp [privacy,fixedApproxRenyiMap,RecursiveBranch.rdpCap,h]

/-- The emitted single-order table has its full leaf contract. It is
    not extrapolated to other Rényi orders. -/
theorem fixedRDPStart_rosterLeaf {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (order : Numerics.Binary64) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (fixedRDPStart o d order slots checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e) :
    RosterLeafPrivacy ((BudgetChildMode.fixed slots (fixedSlotCharge (fixedApproxRenyiAllows order))).protocol
      (d := d) catalogue) x y g := by
  rw [fixedRDPStart_map] at mapped
  split at mapped
  next cover =>
    cases Except.ok.inj mapped
    have near := o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close
    let total := scalarMixtureTotal slots
    exact RecursiveBranch.rdpCap_rosterLeaf (orders := #[order]) _ x y ⟨#[total.1],rfl⟩ total.2
      (fixedRDP_strong catalogue order slots valid x y near false)
      (fixedRDP_strong catalogue order slots valid x y near true)
  next => contradiction

/-- Reuse the fixed-order cap without changing the parent's selection
    rule or inventing a certificate at unsupported orders. -/
theorem fixedRDPStart_asChild {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (order : Numerics.Binary64) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (fixedRDPStart o d order slots checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e)
    {parentOrders : Array Numerics.Binary64} (rev : Bool) (t : RenyiTable parentOrders)
    (selected : (RecursiveBranch.rdpDirection g rev).mixtureTable parentOrders = some t)
    (finite : ∀ j : Fin parentOrders.size, Model.isFinite t.values[j.val] = true) :
    ((BudgetChildMode.fixed slots (fixedSlotCharge (fixedApproxRenyiAllows order))).protocol (d := d) catalogue).StrongMixture
      (if rev then y else x) (if rev then x else y) t.delta (GridRenyiBound parentOrders (fun j => Model.toReal t.values[j.val])) := by
  rw [fixedRDPStart_map] at mapped
  split at mapped
  next cover =>
    have near := o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close
    let total := scalarMixtureTotal slots
    exact RecursiveBranch.rdpCap_asChild (orders := #[order]) _ x y ⟨#[total.1],rfl⟩ total.2 g
      (Except.ok.inj mapped).symm rev t selected finite (fixedRDP_strong catalogue order slots valid x y near rev)
  next => contradiction

/-- A live fixed-order child can be routed by an exact filter at the
    parent's selected table, without extrapolating unsupported orders. -/
theorem fixedRDPStart_contextualAsChild {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q H : Type} {g : NativeSession.Guard} (catalogue : Q → ContextualSerialRequest o.input g (· d))
    (order : Numerics.Binary64) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) {cost : PrivacyGuarantee}
    (mapped : (fixedRDPStart o d order slots checked).publicMap e = .ok cost)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e)
    {parentOrders : Array Numerics.Binary64} (rev : Bool) {t : RenyiTable parentOrders}
    (selected : (RecursiveBranch.rdpDirection cost rev).mixtureTable parentOrders = some t)
    (parentCaps : Vector Rat parentOrders.size) (parentSlack : Rat) (strict : parentSlack < 1)
    (admitted : ∃ s next : RDPFilterState parentOrders, s.addRDPWithin cost parentCaps parentSlack = some next) :
    ((RecursiveNode.contextualFixedLeaf o.input d slots (fixedSlotCharge (fixedApproxRenyiAllows order))
      catalogue : RecursiveNode _ _ _ H).spec).StrongMixture (if rev then y else x) (if rev then x else y)
      t.delta (GridRenyiBound parentOrders (fun j => Model.toReal t.values[j.val])) := by
  rw [fixedRDPStart_map] at mapped
  split at mapped
  next cover =>
    have near := o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close
    let total := scalarMixtureTotal slots
    exact RecursiveBranch.rdpCap_asChild (orders := #[order]) _ x y ⟨#[total.1],rfl⟩ total.2 cost
      (Except.ok.inj mapped).symm rev t selected
      (RecursiveBranch.rdp_selected_finite parentCaps parentSlack strict selected admitted)
      (RecursiveNode.contextualFixedLeaf_strongRenyi catalogue order slots valid x y near rev)
  next => contradiction

end OpenDP.Dynamic
