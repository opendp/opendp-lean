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

private theorem gridGoodKernels {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) {orders : Array Numerics.Binary64}
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (rev : Bool) (active : Q → Prop) (t : Q → RenyiTable orders)
    (selected : ∀ q, active q → (RecursiveBranch.rdpDirection (catalogue q).cost rev).mixtureTable orders = some (t q) ∧
      (t q).delta < 1 ∧ ∀ j : Fin orders.size, Model.isFinite (t q).values[j.val] = true) (q : Q) :
    let l := if rev then y else x
    let r := if rev then x else y
    ∃ a b : Law Value, a.IsProbability ∧ b.IsProbability ∧
      (active q → GridRenyiBound orders (fun j => Model.toReal (t q).values[j.val]) a b ∧
        (∀ v, (1-slack (t q).delta)*a v ≤ ((catalogue q).sampler l).law v) ∧
        (∀ v, (1-slack (t q).delta)*b v ≤ ((catalogue q).sampler r).law v)) := by
  classical
  let l := if rev then y else x
  let r := if rev then x else y
  let reply (z : ValidInput o.input.domain) : Law Value := ((catalogue q).sampler z).law
  let prob (z : ValidInput o.input.domain) : (reply z).IsProbability := (catalogue q).normalized z
  by_cases h : active q
  · obtain ⟨table,strict,finite⟩ := selected q h
    have cert := (catalogue q).cost.withPureZCDP_sound _ _ ((catalogue q).map_holds d x y close) (prob x) (prob y)
    let dir := RecursiveBranch.rdpDirection (catalogue q).cost rev
    have holds : dir.Holds (reply l) (reply r) := by
      cases rev <;> first | exact cert.1 | exact cert.2
    have law := dir.mixtureTable_sound orders _ _ holds (prob l) (prob r) (t q) table
    have mix := (t q).indexedMixture _ _ law finite
    obtain ⟨a,b,ha,hb,core,left,right⟩ := WithMixture.good _ _ _ _ mix (prob l) (prob r) strict
    exact ⟨a,b,ha,hb,fun _ => ⟨core,left,right⟩⟩
  · exact ⟨reply l,reply r,prob l,prob r,fun admitted => (h admitted).elim⟩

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
      (RenyiCoreHolds (tableCurve orders (renyiCapTable orders caps).values)) := by
  classical
  obtain ⟨hd,strict,fits,zero⟩ := exactRDPInitial_sound checked
  subst initial
  let initial := RDPFilterState.zero orders
  let l := if rev then y else x
  let r := if rev then x else y
  let valid (s : RDPFilterState orders) := s.Valid caps delta rev
  let remaining (s : RDPFilterState orders) := s.slackLeft delta rev
  let pot (s : RDPFilterState orders) := s.potential caps rev
  let reply (z : ValidInput o.input.domain) (q : Q) : Law Value := ((catalogue q).sampler z).law
  let prob (z : ValidInput o.input.domain) (q : Q) : (reply z q).IsProbability := (catalogue q).normalized z
  let admit (s : RDPFilterState orders) (q : Q) := s.addRDPWithin (catalogue q).cost caps delta
  let dir q := RecursiveBranch.rdpDirection (catalogue q).cost rev
  let t q := ((dir q).mixtureTable orders).getD (RenyiTable.zero orders)
  have charged s q next (h : admit s q = some next) :
      (dir q).mixtureTable orders = some (t q) ∧ (t q).fits caps delta = true ∧ valid next ∧
      (∀ j : RenyiGridIndex orders,
        ((j.val.2 : ℝ)-1)*Model.toReal (t q).values[j.val.1.val] + pot next j ≤ pot s j) ∧
      productSlack (t q).delta (remaining next) = remaining s := by
    obtain ⟨c,hc,hf,hv,hm,hs⟩ := s.addRDPWithin_budget next (catalogue q).cost caps delta rev strict h
    have eq : t q = c := by simp [t,dir,RecursiveBranch.rdpDirection,hc]
    simpa only [eq] using And.intro hc (And.intro hf (And.intro hv (And.intro hm hs)))
  have kernels := gridGoodKernels catalogue x y close rev (CanAdmit admit) t (by
    rintro q ⟨s,next,accepted⟩
    obtain ⟨selected,fit,_,_,_⟩ := charged s q next accepted
    exact ⟨selected,((t q).fits_slack caps delta fit).2.trans_lt strict,
      fun j => ((t q).fits_mixture_coordinate caps delta fit j).2.1⟩)
  choose a b ha hb evidence using kernels
  let good (v : Bool) q := if v then b q else a q
  have norm v q : (good v q).IsProbability := by cases v <;> first | exact ha q | exact hb q
  have initValid : valid initial := by cases rev <;> exact fits
  have initSlack : remaining initial = delta := RDPFilterState.zero_slack delta rev
  have common : (budgetProtocol reply prob admit initial).StrongMixture l r (remaining initial)
      (GridRenyiBound orders (fun j => (caps[j.val] : ℝ))) := by
    apply budgetProtocol_strongOfGood reply good prob norm admit initial l r remaining valid initValid
      (by rw [initSlack]; exact ⟨hd,strict⟩)
    · intro s q next _ h
      obtain ⟨_,fit,hv,_,hs⟩ := charged s q next h
      obtain ⟨_,left,right⟩ := evidence q ⟨s,next,h⟩
      refine ⟨hv,1-slack (t q).delta,?_,left,right⟩
      have ht := (t q).fits_slack caps delta fit
      have hn := next.valid_sound caps delta rev strict hv
      rw [← productSlack_weight _ _ ht.1 (ht.2.trans strict.le) hn.2.1 hn.2.2,hs]
    · intro analyst n j
      have moment := budgetProtocol_run_moment good norm admit initial (fun s => pot s j) valid
        (fun s hs => (s.valid_sound caps delta rev strict hs).1 j) false true
        (j.val.2 : ℝ) 1 j.order_gt_one zero_le_one (by
          intro s q next _ accepted
          obtain ⟨_,_,hv,hp,_⟩ := charged s q next accepted
          exact ⟨_,hv,hp j,by simpa only [one_mul,good,Bool.false_eq_true,ite_false,ite_true] using (evidence q ⟨s,next,accepted⟩).1 j⟩)
        analyst n initial initValid []
      simpa only [one_mul,Bool.false_eq_true,ite_false, show pot initial j = _ from RDPFilterState.zero_potential caps rev j] using moment
  rw [initSlack] at common
  exact Protocol.StrongMixture.imp _ _ _ _ _ _ common fun a b ha hb h =>
    h.capCore caps a b ha hb (RenyiTable.zero_caps_nonneg caps delta fits)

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
      (RenyiCoreHolds (tableCurve #[order] (renyiCapTable #[order] ⟨#[total.1],rfl⟩).values)) := by
  classical
  let l := if rev then y else x
  let r := if rev then x else y
  let orders := #[order]
  let total := scalarMixtureTotal
  let caps : Vector Rat orders.size := ⟨#[(total slots).1],rfl⟩
  let valid (rs : List (Rat × Rat)) := ∀ b ∈ rs, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1
  have bounds rs (hr : valid rs) : 0 ≤ (total rs).1 ∧ 0 ≤ (total rs).2 ∧ (total rs).2 < 1 :=
    let hv := scalarMixtureTotal_valid rs (fun b hb => ⟨(hr b hb).1,(hr b hb).2.1,(hr b hb).2.2.le⟩)
    ⟨hv.1,hv.2.1,scalarMixtureTotal_lt_one rs (fun b hb => (hr b hb).2.2)⟩
  let reply (z : ValidInput o.input.domain) (q : Q) : Law Value := ((catalogue q).sampler z).law
  let prob (z : ValidInput o.input.domain) (q : Q) : (reply z q).IsProbability := (catalogue q).normalized z
  let accept b (q : Q) := fixedApproxRenyiAllows order b (catalogue q).cost
  let admit := fixedSlotCharge accept
  let dir q := RecursiveBranch.rdpDirection (catalogue q).cost rev
  let t q := ((dir q).mixtureTable orders).getD (RenyiTable.zero orders)
  have selected b q (h : accept b q = true) :
      (dir q).mixtureTable orders = some (t q) ∧ (t q).fits ⟨#[b.1],rfl⟩ b.2 = true := by
    obtain ⟨c,hc,hf⟩ := fixedApproxRenyiAllows_step order b (catalogue q).cost h rev
    have eq : t q = c := by simp [t,dir,orders,RecursiveBranch.rdpDirection,hc]
    exact ⟨eq.symm ▸ hc,eq.symm ▸ hf⟩
  have kernels := gridGoodKernels catalogue x y close rev (fun q => ∃ slot, accept slot q = true) t (by
    rintro q ⟨slot,accepted⟩
    obtain ⟨table,fit⟩ := selected slot q accepted
    have strict : slot.2 < 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).1
    exact ⟨table,((t q).fits_slack _ _ fit).2.trans_lt strict,
      fun j => ((t q).fits_mixture_coordinate _ _ fit j).2.1⟩)
  choose a b ha hb evidence using kernels
  let good (v : Bool) q := if v then b q else a q
  have norm v q : (good v q).IsProbability := by cases v <;> first | exact ha q | exact hb q
  have common : (budgetProtocol reply prob admit slots).StrongMixture l r (total slots).2
      (GridRenyiBound orders (fun j => (caps[j.val] : ℝ))) := by
    apply budgetProtocol_strongOfGood reply good prob norm admit slots l r (fun rs => (total rs).2) valid validSlots
      (bounds slots validSlots).2
    · intro rs q next hv h
      obtain ⟨slot,rfl,accepted⟩ := fixedSlotCharge_sound accept rs next q h
      have hn : valid next := fun c hc => hv c (List.mem_cons_of_mem _ hc)
      have fit := (selected slot q accepted).2
      have ht := (t q).fits_slack _ _ fit
      have nextBounds := (bounds next hn).2
      have hslot := (hv slot List.mem_cons_self).2.2.le
      obtain ⟨_,left,right⟩ := evidence q ⟨slot,accepted⟩
      refine ⟨hn,1-slack (t q).delta,?_,left,right⟩
      rw [← productSlack_weight _ _ ht.1 (ht.2.trans hslot) nextBounds.1 nextBounds.2.le]
      have hs : productSlack (t q).delta (total next).2 ≤ productSlack slot.2 (total next).2 := by
        unfold productSlack
        exact sub_le_sub_left (mul_le_mul_of_nonneg_right (sub_le_sub_left ht.2 1) (sub_nonneg.mpr nextBounds.2.le)) 1
      exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (by exact_mod_cast hs)) 1
    · intro analyst n j
      have moment := budgetProtocol_run_moment good norm admit slots (fun rs => ((total rs).1 : ℝ)) valid
        (fun rs h => by exact_mod_cast (bounds rs h).1) false true
        (j.val.2 : ℝ) ((j.val.2 : ℝ)-1) j.order_gt_one (sub_nonneg.mpr j.order_gt_one.le) (by
          intro rs q next hv accepted
          obtain ⟨slot,rfl,step⟩ := fixedSlotCharge_sound accept rs next q accepted
          have fit := (selected slot q step).2
          have coord := (t q).fits_mixture_coordinate _ _ fit j.val.1
          refine ⟨Model.toReal (t q).values[j.val.1.val],(fun c hc => hv c (List.mem_cons_of_mem _ hc)),?_,?_⟩
          · simp only [total,scalarMixtureTotal,Rat.cast_add]
            exact add_le_add (by simpa using coord.2.2.2) le_rfl
          · simpa only [good,Bool.false_eq_true,ite_false,ite_true] using (evidence q ⟨slot,step⟩).1 j)
        analyst n slots validSlots []
      simpa [caps,Bool.false_eq_true] using moment
  exact Protocol.StrongMixture.imp _ _ _ _ _ _ common (fun a b ha hb h =>
    h.capCore caps a b ha hb (fun j => by simpa [caps] using (bounds slots validSlots).1))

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

end OpenDP.Dynamic
