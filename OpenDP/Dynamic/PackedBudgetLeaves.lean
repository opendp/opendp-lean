module

public import OpenDP.Dynamic.PackedMixed
public import OpenDP.AdaptiveStrong
import all OpenDP.Dynamic.Core

@[expose] public section

open scoped ENNReal
open FloatLib.Floats.Formats.BinaryInterchange

namespace OpenDP.Dynamic

set_option warningAsError true

local instance budgetLeavesDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance budgetLeavesMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance budgetLeavesSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

private def scalarValid (minimum : Rat) (r : Rat × Rat) : Prop :=
  0 ≤ r.1 ∧ 0 < minimum ∧ minimum ≤ r.2 ∧ r.2 ≤ 1

private theorem scalarRemaining_valid (minimum : Rat) (r : Rat × Rat) (hr : scalarValid minimum r) :
    0 ≤ (scalarMassRemaining minimum r).1 ∧ 0 ≤ (scalarMassRemaining minimum r).2 ∧
      (scalarMassRemaining minimum r).2 < 1 := by
  have hp : 0 < r.2 := hr.2.1.trans_le hr.2.2.1
  exact ⟨hr.1,sub_nonneg.mpr ((div_le_one hp).mpr hr.2.2.1),sub_lt_self _ (div_pos hr.2.1 hp)⟩

/-- DP and zCDP filters use the same exact scalar ledger. Only cost
    selection and the good-kernel privacy core differ. -/
private theorem scalarChecked {Q : Type u} (select : Q → Option (Rat × Rat))
    (minimum : Rat) (r : Rat × Rat) (q : Q) (next : Rat × Rat)
    (hr : scalarValid minimum r) (h : (select q).bind (scalarMassCharge minimum r) = some next) :
    let c := (select q).getD (0,0)
    let remain := scalarMassRemaining minimum
    select q = some c ∧ scalarValid minimum next ∧ 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 < 1 ∧
      c.1+(remain next).1 = (remain r).1 ∧ productSlack c.2 (remain next).2 = (remain r).2 := by
  cases hq : select q with
  | none => simp [hq] at h
  | some c =>
    simp only [Option.getD_some]
    have hc : scalarMassCharge minimum r c = some next := by simpa [hq] using h
    have v := scalarMassCharge_valid minimum r c next hr.2 hc
    have casted := scalarMassCharge_refines minimum r c hr.2
    rw [hc,Option.map_some] at casted
    have law := scalarBudgetCharge_sound _ _ _ casted.symm
    have allowed : 0 ≤ c.1 ∧ c.1 ≤ (scalarMassRemaining minimum r).1 ∧ 0 ≤ c.2 ∧
        c.2 ≤ (scalarMassRemaining minimum r).2 ∧ (scalarMassRemaining minimum r).2 < 1 :=
      (show _ ∧ _ from by simpa [scalarBudgetCharge] using casted).1
    exact ⟨trivial,⟨law.1.1,v⟩,allowed.1,allowed.2.2.1,allowed.2.2.2.1.trans_lt allowed.2.2.2.2,law.2⟩

/-- The scalar filter's exact public charge conserves both remaining
    coordinates. Its joint good protocol comes from the individual
    checked requests, not from a mixture of complete transcript laws. -/
theorem scalarDPFilter_strongDP {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (eps delta : Rat) (he : 0 ≤ eps) (hd : 0 ≤ delta) (strict : delta < 1)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (rev : Bool) :
    ((BudgetChildMode.filter o (eps,1) (scalarDPFilterCharge delta)).protocol
      (d := d) catalogue).StrongMixture (if rev then y else x) (if rev then x else y) delta (PureRatioBound (ENNReal.ofReal (Real.exp (eps : ℝ)))) := by
  let minimum := 1-delta
  let valid := scalarValid minimum
  let remain := scalarMassRemaining minimum
  let reqCost (q : Q) := (catalogue q).cost.approxDPCost.getD (0,0)
  let admit := fun r (q : Q) => scalarDPFilterCharge delta r (catalogue q).cost
  have hi : valid (eps,1) := ⟨he,sub_pos.mpr strict,sub_le_self _ hd,le_rfl⟩
  let checked := scalarChecked (fun q => (catalogue q).cost.approxDPCost) minimum
  let hv := scalarRemaining_valid minimum
  have good := budgetProtocol_strongDP (fun z (q : Q) => ((catalogue q).sampler z).law)
    (fun z q => (catalogue q).normalized z) admit (eps,1) (fun r => (remain r).1) (fun r => (remain r).2) reqCost valid hv
    (if rev then y else x) (if rev then x else y) (by
      intro q h
      obtain ⟨r,next,hr,h⟩ := h
      obtain ⟨hq,_,ce,cd,cs,_,_⟩ := checked r q next hr h
      have localDP := ((catalogue q).cost.approxDPCost_sound _ _ ((catalogue q).map_holds d x y close) _ hq).2
      exact ⟨ce,cd,cs,by cases rev; exact localDP.1; exact localDP.2⟩)
    (by intro r q next hr h; obtain ⟨_,hn,_,_,_,e,d⟩ := checked r q next hr h; exact ⟨hn,e.le,d.le⟩) hi
  have init : (remain (eps,1)).2 = delta := by simp [remain,scalarMassRemaining,minimum]
  rw [init] at good
  exact good

/-- The scalar zCDP filter has one good protocol for all real Rényi
    orders, derived from the checked requests at its actual charges. -/
theorem scalarZCDPFilter_strong {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (budget : Rat × Rat)
    (h : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (rev : Bool) :
    ((BudgetChildMode.filter o (budget.1,1) (zCDPFilterCharge budget.2)).protocol
      (d := d) catalogue).StrongMixture (if rev then y else x) (if rev then x else y) budget.2
      (ZCDP.Holds budget.1) := by
  let minimum := 1-budget.2
  let valid := scalarValid minimum
  let remaining (r : Rat × Rat) : ZCDPRepresentation :=
    ⟨r.1,(scalarMassRemaining minimum r).2⟩
  let admit r (q : Q) := zCDPFilterCharge budget.2 r (catalogue q).cost
  let cost (q : Q) : ZCDPRepresentation :=
    let c := (catalogue q).cost.approxZCDPScalarCost.getD (0,0)
    ⟨c.1,c.2⟩
  have hi : valid (budget.1,1) := ⟨h.1,sub_pos.mpr h.2.2,sub_le_self _ h.2.1,le_rfl⟩
  let checked := scalarChecked (fun q => (catalogue q).cost.approxZCDPScalarCost) minimum
  have good := budgetProtocol_strongZCDP (fun z (q : Q) => ((catalogue q).sampler z).law)
    (fun z q => (catalogue q).normalized z) admit (budget.1,1) remaining cost valid
    (scalarRemaining_valid minimum) (if rev then y else x) (if rev then x else y) (by
      intro q localAdmit
      obtain ⟨r,next,hr,step⟩ := localAdmit
      obtain ⟨hq,_,_,_,strict,_,_⟩ := checked r q next hr step
      have localZ := (catalogue q).cost.approxZCDPScalarCost_sound _ _ ((catalogue q).map_holds d x y close)
        ((catalogue q).normalized x) ((catalogue q).normalized y) _ hq
      exact ⟨strict,by cases rev; exact localZ.1; exact localZ.2⟩)
    (by intro r q next hr step; obtain ⟨_,hn,_,_,_,e,s⟩ := checked r q next hr step; exact ⟨hn,e.le,s.le⟩) hi
  have init : (remaining (budget.1,1)).delta = budget.2 := by simp [remaining,scalarMassRemaining,minimum]
  rw [init] at good
  exact good

private def fixedValid (rs : List (Rat × Rat)) : Prop :=
  ∀ b ∈ rs, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1

private theorem fixedTotal_valid (rs : List (Rat × Rat)) (h : fixedValid rs) :
    0 ≤ (scalarMixtureTotal rs).1 ∧ 0 ≤ (scalarMixtureTotal rs).2 ∧ (scalarMixtureTotal rs).2 < 1 :=
  let v := scalarMixtureTotal_valid rs (fun b hb => ⟨(h b hb).1,(h b hb).2.1,(h b hb).2.2.le⟩)
  ⟨v.1,v.2.1,scalarMixtureTotal_lt_one rs (fun b hb => (h b hb).2.2)⟩

private theorem fixedChecked {Q : Type u} (select : Q → Option (Rat × Rat))
    (r : List (Rat × Rat)) (q : Q) (next : List (Rat × Rat)) (hr : fixedValid r)
    (h : fixedSlotCharge (fun b q => fixedScalarSlotAllows b (select q)) r q = some next) :
    let c := (select q).getD (0,0)
    select q = some c ∧ fixedValid next ∧ c.2 < 1 ∧
      c.1+(scalarMixtureTotal next).1 ≤ (scalarMixtureTotal r).1 ∧
      productSlack c.2 (scalarMixtureTotal next).2 ≤ (scalarMixtureTotal r).2 := by
  obtain ⟨b,rfl,can⟩ := fixedSlotCharge_sound _ r next q h
  obtain ⟨c,hc,he,hd,strict⟩ := fixedScalarSlotAllows_sound b _ can
  simp only [hc,Option.getD_some]
  have hv : fixedValid next := fun c h => hr c (List.mem_cons_of_mem _ h)
  refine ⟨trivial,hv,strict,add_le_add he le_rfl,?_⟩
  change productSlack c.2 (scalarMixtureTotal next).2 ≤ productSlack b.2 (scalarMixtureTotal next).2
  unfold productSlack
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (sub_le_sub_left hd 1)
    (sub_nonneg.mpr (fixedTotal_valid _ hv).2.2.le)) 1

/-- Fixed allocations use their declared slots, including any unused
    capacity; a denial leaves the list unchanged. -/
theorem fixedDP_strongDP {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (slots : List (Rat × Rat)) (validSlots : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (rev : Bool) :
    ((BudgetChildMode.fixed slots fixedDPCharge).protocol (d := d) catalogue).StrongMixture
      (if rev then y else x) (if rev then x else y) (scalarMixtureTotal slots).2
      (PureRatioBound (ENNReal.ofReal (Real.exp ((scalarMixtureTotal slots).1 : ℝ)))) := by
  let valid := fixedValid
  let reqCost (q : Q) := (catalogue q).cost.approxDPCost.getD (0,0)
  let admit := fun rs (q : Q) => fixedDPCharge rs (catalogue q).cost
  let hv := fixedTotal_valid
  let checked := fixedChecked (fun q => (catalogue q).cost.approxDPCost)
  exact budgetProtocol_strongDP (fun z (q : Q) => ((catalogue q).sampler z).law)
    (fun z q => (catalogue q).normalized z) admit slots (fun r => (scalarMixtureTotal r).1) (fun r => (scalarMixtureTotal r).2)
    reqCost valid hv (if rev then y else x) (if rev then x else y) (by
      intro q h
      obtain ⟨r,next,hr,h⟩ := h
      obtain ⟨hq,_,strict,_,_⟩ := checked r q next hr h
      have own := (catalogue q).cost.approxDPCost_sound _ _ ((catalogue q).map_holds d x y close) _ hq
      exact ⟨own.1.1,own.1.2.1,strict,by cases rev; exact own.2.1; exact own.2.2⟩)
    (by intro r q next hr h; obtain ⟨_,hn,_,e,d⟩ := checked r q next hr h; exact ⟨hn,e,d⟩) validSlots

/-- The native fixed concentrated accountant consumes one declared
    slot on admission, even when the selected charge is smaller. -/
def fixedZCDPCharge : List (Rat × Rat) → PrivacyGuarantee → Option (List (Rat × Rat)) :=
  fixedSlotCharge fun b g => fixedScalarSlotAllows b g.approxZCDPScalarCost

/-- The fixed concentrated roster uses the sum of the declared slots
    and their product slack, with one good protocol for all orders. -/
theorem fixedZCDP_strong {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (rev : Bool) :
    ((BudgetChildMode.fixed slots fixedZCDPCharge).protocol (d := d) catalogue).StrongMixture
      (if rev then y else x) (if rev then x else y) (scalarMixtureTotal slots).2
      (ZCDP.Holds (scalarMixtureTotal slots).1) := by
  let admit rs (q : Q) := fixedZCDPCharge rs (catalogue q).cost
  let remaining rs : ZCDPRepresentation := ⟨(scalarMixtureTotal rs).1,(scalarMixtureTotal rs).2⟩
  let cost (q : Q) : ZCDPRepresentation :=
    let c := (catalogue q).cost.approxZCDPScalarCost.getD (0,0)
    ⟨c.1,c.2⟩
  let checked := fixedChecked (fun q => (catalogue q).cost.approxZCDPScalarCost)
  exact budgetProtocol_strongZCDP (fun z (q : Q) => ((catalogue q).sampler z).law)
    (fun z q => (catalogue q).normalized z) admit slots remaining cost fixedValid fixedTotal_valid
    (if rev then y else x) (if rev then x else y) (by
      intro q h
      obtain ⟨r,next,hr,step⟩ := h
      obtain ⟨hq,_,strict,_,_⟩ := checked r q next hr step
      have localZ := (catalogue q).cost.approxZCDPScalarCost_sound _ _ ((catalogue q).map_holds d x y close)
        ((catalogue q).normalized x) ((catalogue q).normalized y) _ hq
      exact ⟨strict,by cases rev; exact localZ.1; exact localZ.2⟩)
    (by intro r q next hr step; obtain ⟨_,hn,_,e,s⟩ := checked r q next hr step; exact ⟨hn,e,s⟩) valid

/-- Turn exact scalar accounting into the contract for the actual
    rounded approximate-DP field. Pure promotion has zero slack, so it
    does not demand an additional mixture witness. -/
theorem rosterLeaf_of_scalarDP {X A : Type} {Q : Type u} (p : Protocol X Q A) (x y : X) (e d : Rat)
    (he : 0 ≤ e) (hd : 0 ≤ d) (strict : d < 1)
    (forward : p.StrongMixture x y d (PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ)))))
    (reverse : p.StrongMixture y x d (PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ))))) :
    RosterLeafPrivacy p x y (.symmetric {approxDP := some ⟨Numerics.roundUp e,d⟩}) := by
  let a : DirectionalGuarantee := {approxDP := some ⟨Numerics.roundUp e,d⟩}
  have fields (rev : Bool) : (renyiOperand (.symmetric a) rev).approxDP = a.approxDP ∧
      (renyiOperand (.symmetric a) rev).renyi = none ∧
      ∀ z, (renyiOperand (.symmetric a) rev).zcdp = some z → z.delta = 0 := by
    cases h : a.pureBound with
    | none => cases rev <;> simp [renyiOperand,PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,h,a]
    | some r => cases rev <;> simp [renyiOperand,PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,h,a]
  refine ⟨?_,?_,?_,?_⟩
  · intro analyst n
    have f := WithMixture.approxDP_of_pureRatio e d _ _ (forward.view p x y d _ analyst n) strict
    have r := WithMixture.approxDP_of_pureRatio e d _ _ (reverse.view p y x d _ analyst n) strict
    simpa [PrivacyGuarantee.Holds,DirectionalGuarantee.Holds,PrivacyGuarantee.symmetric,OptionalHolds] using
      And.intro (f.roundUp e d _ _ he hd strict.le) (r.roundUp e d _ _ he hd strict.le)
  · intro rev b t present decoded _ _
    rw [(fields rev).1] at present
    change some (⟨Numerics.roundUp e,d⟩ : ApproxDP) = some b at present
    cases Option.some.inj present
    have round : e ≤ t := by
      have ht := Model.Algebraic.toReal_of_toRat?_eq_some decoded
      have hf := Model.Algebraic.isFinite_of_toRat?_eq_some decoded
      have hh := Numerics.roundUp_sound e
      rw [Model.toEReal_eq_coe_toReal_of_isFinite _ hf,ht] at hh
      exact_mod_cast (EReal.coe_le_coe_iff.mp hh)
    have good : p.StrongMixture (if rev then y else x) (if rev then x else y) d
        (PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ)))) := by cases rev <;> assumption
    apply Protocol.StrongMixture.imp _ _ _ _ _ _ good
    intro u v _ _ hb out
    exact (hb out).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by exact_mod_cast round))) le_rfl)
  · intro rev b present
    rw [(fields rev).2.1] at present
    contradiction
  · intro rev b present pos
    rw [(fields rev).2.2 b present] at pos
    exact (lt_irrefl _ pos).elim

/-- Leaf contract for the capped scalar filter's successful native map. -/
theorem scalarDPFilterStart_rosterLeaf {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (budget : Rat × Rat) (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (scalarDPFilterStart o d budget checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e) :
    RosterLeafPrivacy ((BudgetChildMode.filter o (budget.1,1) (scalarDPFilterCharge budget.2)).protocol (d := d) catalogue) x y g := by
  rw [scalarDPFilterStart_map] at mapped
  split at mapped
  next covered =>
    cases Except.ok.inj mapped
    have near := o.input.covers_sound builtin.1 builtin.2 e d covered x.val y.val close
    exact rosterLeaf_of_scalarDP _ x y _ _ valid.1 valid.2.1 valid.2.2
      (scalarDPFilter_strongDP catalogue _ _ valid.1 valid.2.1 valid.2.2 x y near false)
      (scalarDPFilter_strongDP catalogue _ _ valid.1 valid.2.1 valid.2.2 x y near true)
  next => contradiction

/-- A symmetric zCDP cap exposes the same good protocol for all orders
    in each direction. Pure promotion cannot replace the existing field. -/
theorem rosterLeaf_of_scalarZCDP {X A : Type} {Q : Type u} (p : Protocol X Q A)
    (x y : X) (budget : Rat × Rat) (nonneg : 0 ≤ budget.1)
    (forward : p.StrongMixture x y budget.2 (ZCDP.Holds budget.1))
    (reverse : p.StrongMixture y x budget.2 (ZCDP.Holds budget.1)) :
    RosterLeafPrivacy p x y (.symmetric {zcdp := some ⟨budget.1,budget.2⟩}) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro analyst n
    simpa [PrivacyGuarantee.Holds,PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,OptionalHolds,
      ZCDPRepresentation.Holds] using
      And.intro (And.intro nonneg (Protocol.StrongMixture.view _ _ _ _ _ forward analyst n))
        (And.intro nonneg (Protocol.StrongMixture.view _ _ _ _ _ reverse analyst n))
  · intro rev b e present
    cases rev <;> simp [renyiOperand,PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,
      DirectionalGuarantee.pureBound] at present
  · intro rev b present
    cases rev <;> simp [renyiOperand,PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,
      DirectionalGuarantee.pureBound] at present
  · intro rev b present _ _
    cases rev <;>
      simp [renyiOperand,PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,
        DirectionalGuarantee.pureBound] at present <;>
      subst b <;> first | exact forward | exact reverse

/-- Proof-side request for the existing native concentrated scalar filter. -/
def scalarZCDPFilterStart (o : PackedOdometer) (d : Metric.Distance o.input.kind.M) (budget : Rat × Rat)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ()) :
    SerialChildRequest o (BudgetSlot ((Rat × Rat) × List o.ChildMap)) :=
  let cap := approxZCDPBudgetMap (fun e => o.input.covers e d) budget
  let h := packOdometerFilter_inputSpace o d (budget.1,1) (zCDPFilterCharge budget.2) cap
  .filter o d (budget.1,1) (zCDPFilterCharge budget.2) cap (congrArg PackedSpace.kind h)
    (checked_rekey _ _ h _ checked)

/-- Both scalar ABI modes use the same ledger and their checked cost
    selectors. The proof-side requests identify the actual packed values. -/
theorem scalarFilterStart_builder (o : PackedOdometer) (distance : Value)
    (d : Metric.Distance o.input.kind.M) (decoded : o.filterDistance distance = .ok d)
    (bits deltaBits : UInt64) (budget : Rat × Rat)
    (cost : decodeFloat (Float.ofBits bits) = some budget.1)
    (slack : decodeFloat (Float.ofBits deltaBits) = some budget.2)
    (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (concentrated : UInt8) :
    ffiMakeScalarPrivacyFilter (.odometer o) distance bits deltaBits concentrated = .ok
      (if concentrated != 0 then (scalarZCDPFilterStart o d budget checked).packed
        else (scalarDPFilterStart o d budget checked).packed) := by
  cases mode : concentrated != 0 <;>
    simp [ffiMakeScalarPrivacyFilter,decoded,cost,slack,valid,mode,scalarDPFilterStart,scalarZCDPFilterStart,
      SerialChildRequest.filter,Bind.bind,Except.bind,Except.mapError,Except.pure,Pure.pure] <;> rfl

private theorem scalarZCDPFilterStart_map (o : PackedOdometer) (d e : Metric.Distance o.input.kind.M)
    (budget : Rat × Rat) (checked) :
    (scalarZCDPFilterStart o d budget checked).publicMap e =
      if o.input.covers e d then .ok (.symmetric {zcdp := some ⟨budget.1,budget.2⟩})
      else .error .invalidDistance := by
  let privacy := approxZCDPBudgetMap (fun e => o.input.covers e d) budget
  calc
    _ = (match privacy e with | some g => .ok g | none => .error .invalidDistance) :=
      packOdometerFilter_map o d (budget.1,1) (zCDPFilterCharge budget.2) privacy
        (congrArg PackedSpace.kind (packOdometerFilter_inputSpace o d (budget.1,1) (zCDPFilterCharge budget.2) privacy)) e
    _ = _ := by cases h : o.input.covers e d <;> simp [privacy,approxZCDPBudgetMap,h]

/-- Full leaf contract at the successful native scalar zCDP map. -/
theorem scalarZCDPFilterStart_rosterLeaf {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (budget : Rat × Rat)
    (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (scalarZCDPFilterStart o d budget checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e) :
    RosterLeafPrivacy ((BudgetChildMode.filter o (budget.1,1) (zCDPFilterCharge budget.2)).protocol (d := d) catalogue) x y g := by
  rw [scalarZCDPFilterStart_map] at mapped
  split at mapped
  next cover =>
    cases Except.ok.inj mapped
    have near := o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close
    exact rosterLeaf_of_scalarZCDP _ x y budget valid.1
      (scalarZCDPFilter_strong catalogue budget valid x y near false)
      (scalarZCDPFilter_strong catalogue budget valid x y near true)
  next => contradiction

/-- A parent scalar zCDP accountant charges the child's declared cap,
    not its observed spend. Both directions use the same selected cost. -/
theorem scalarZCDPFilterStart_asChild {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (budget : Rat × Rat)
    (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (scalarZCDPFilterStart o d budget checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e) :
    g.approxZCDPScalarCost = some budget ∧
    let p := (BudgetChildMode.filter o (budget.1,1) (zCDPFilterCharge budget.2)).protocol (d := d) catalogue
    p.StrongMixture x y budget.2 (ZCDP.Holds budget.1) ∧ p.StrongMixture y x budget.2 (ZCDP.Holds budget.1) := by
  rw [scalarZCDPFilterStart_map] at mapped
  split at mapped
  next cover =>
    cases Except.ok.inj mapped
    have near := o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close
    refine ⟨?_,scalarZCDPFilter_strong catalogue budget valid x y near false,
      scalarZCDPFilter_strong catalogue budget valid x y near true⟩
    simp [PrivacyGuarantee.approxZCDPScalarCost,PrivacyGuarantee.approxZCDPCost,
      PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,DirectionalGuarantee.pureBound]
  next => contradiction

/-- Leaf contract for the fixed allocation's successful native map. -/
theorem fixedDPStart_rosterLeaf {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (fixedDPStart o d slots checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e) :
    RosterLeafPrivacy ((BudgetChildMode.fixed slots fixedDPCharge).protocol (d := d) catalogue) x y g := by
  rw [fixedDPStart_map] at mapped
  split at mapped
  next covered =>
    cases Except.ok.inj mapped
    have near := o.input.covers_sound builtin.1 builtin.2 e d covered x.val y.val close
    have h := scalarMixtureTotal_valid slots (fun b hb => ⟨(valid b hb).1,(valid b hb).2.1,(valid b hb).2.2.le⟩)
    exact rosterLeaf_of_scalarDP _ x y _ _ h.1 h.2.1 (scalarMixtureTotal_lt_one slots (fun b hb => (valid b hb).2.2))
      (fixedDP_strongDP catalogue slots valid x y near false) (fixedDP_strongDP catalogue slots valid x y near true)
  next => contradiction

/-- The parent gets the common-good protocol at the epsilon it actually
    decoded, not necessarily the exact rational epsilon of the child ledger. -/
theorem fixedDPStart_asChild {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (fixedDPStart o d slots checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e)
    (c : Rat × Rat) (selected : g.approxDPCost = some c) :
    ((BudgetChildMode.fixed slots fixedDPCharge).protocol (d := d) catalogue).StrongApproxDP x y c := by
  rw [fixedDPStart_map] at mapped
  split at mapped
  next cover =>
    cases Except.ok.inj mapped
    have near := o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close
    exact Protocol.StrongApproxDP.ofRoundedCost _ x y (scalarMixtureTotal slots) c
      ⟨fixedDP_strongDP catalogue slots valid x y near false,
        fixedDP_strongDP catalogue slots valid x y near true⟩ selected
  next => contradiction

/-- A scalar DP filter is reusable at the actual rounded native charge. -/
theorem scalarDPFilterStart_asChild {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (budget : Rat × Rat)
    (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (scalarDPFilterStart o d budget checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e)
    (c : Rat × Rat) (selected : g.approxDPCost = some c) :
    ((BudgetChildMode.filter o (budget.1,1) (scalarDPFilterCharge budget.2)).protocol (d := d) catalogue).StrongApproxDP x y c := by
  rw [scalarDPFilterStart_map] at mapped
  split at mapped
  next cover =>
    cases Except.ok.inj mapped
    have near := o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close
    exact Protocol.StrongApproxDP.ofRoundedCost _ x y budget c
      ⟨scalarDPFilter_strongDP catalogue budget.1 budget.2 valid.1 valid.2.1 valid.2.2 x y near false,
        scalarDPFilter_strongDP catalogue budget.1 budget.2 valid.1 valid.2.1 valid.2.2 x y near true⟩ selected
  next => contradiction

/-- Proof-side request for the native fixed scalar zCDP allocation. -/
def fixedZCDPStart (o : PackedOdometer) (d : Metric.Distance o.input.kind.M) (slots : List (Rat × Rat))
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ()) :
    SerialChildRequest o (BudgetSlot (List (Rat × Rat))) :=
  let cap := fixedApproxZCDPMap (fun e => o.input.covers e d) slots
  let h := packBudgetComposition_inputSpace o.input d slots fixedZCDPCharge cap
  .fixed o d slots fixedZCDPCharge cap (congrArg PackedSpace.kind h) (checked_rekey _ _ h _ checked)

/-- The two fixed scalar ABI modes produce the packed requests at the
    very same checked arrays (including their order and length). -/
theorem fixedScalarStart_builder (o : PackedOdometer) (distance : Value)
    (raw : o.input.kind.distance.denote) (decoded : distance.readDistance o.input.kind = .ok raw)
    (xs ys : Array Float) (costs slacks : List Rat)
    (cost : xs.toList.mapM decodeFloat = some costs) (slack : ys.toList.mapM decodeFloat = some slacks)
    (len : costs.length = slacks.length)
    (valid : ∀ b ∈ costs.zip slacks, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (concentrated : UInt8) :
    let d := cast o.input.kind.distance_eq.symm raw
    ffiMakeAdaptiveComposition o.input distance (.mk .f64Array ⟨xs⟩) (.mk .f64Array ⟨ys⟩) concentrated = .ok
      (if concentrated != 0 then (fixedZCDPStart o d (costs.zip slacks) checked).packed
        else (fixedDPStart o d (costs.zip slacks) checked).packed) := by
  cases mode : concentrated != 0 <;>
    simp [ffiMakeAdaptiveComposition,decoded,Value.read,Value.as,cost,slack,len,mode,fixedDPStart,fixedZCDPStart,
      SerialChildRequest.fixed,Bind.bind,Except.bind,Except.mapError,Except.pure,Pure.pure] <;>
      rw [ite_eq_left valid] <;> rfl

/-- A fixed zCDP child supplies the same common-good evidence for a
    parent's scalar selector as a scalar filter. -/
theorem fixedZCDPStart_asChild {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (fixedZCDPStart o d slots checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e) :
    g = .symmetric {zcdp := some ⟨(scalarMixtureTotal slots).1,(scalarMixtureTotal slots).2⟩} ∧
    g.approxZCDPScalarCost = some (scalarMixtureTotal slots) ∧
    ((BudgetChildMode.fixed slots fixedZCDPCharge).protocol (d := d) catalogue).StrongApproxZCDP x y
      (scalarMixtureTotal slots) := by
  let privacy := fixedApproxZCDPMap (fun e => o.input.covers e d) slots
  have mapEq : (fixedZCDPStart o d slots checked).publicMap e =
      (match privacy e with | some g => .ok g | none => .error .invalidDistance) :=
    packBudgetComposition_map o.input d slots fixedZCDPCharge privacy
      (congrArg PackedSpace.kind (packBudgetComposition_inputSpace o.input d slots fixedZCDPCharge privacy)) e
  rw [mapEq] at mapped
  by_cases cover : o.input.covers e d = true
  · have near := o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close
    have eq : PrivacyGuarantee.symmetric {zcdp := some ⟨(scalarMixtureTotal slots).1,(scalarMixtureTotal slots).2⟩} = g := by
      simpa [privacy,fixedApproxZCDPMap,approxZCDPBudgetMap,cover] using mapped
    subst g
    refine ⟨rfl,?_,fixedZCDP_strong catalogue slots valid x y near false,
      fixedZCDP_strong catalogue slots valid x y near true⟩
    simp [PrivacyGuarantee.approxZCDPScalarCost,PrivacyGuarantee.approxZCDPCost,
      PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,DirectionalGuarantee.pureBound]
  · simp [privacy,fixedApproxZCDPMap,approxZCDPBudgetMap,cover] at mapped

/-- Full leaf contract at the successful native fixed zCDP map. -/
theorem fixedZCDPStart_rosterLeaf {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (fixedZCDPStart o d slots checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e) :
    RosterLeafPrivacy ((BudgetChildMode.fixed slots fixedZCDPCharge).protocol (d := d) catalogue) x y g := by
  obtain ⟨rfl,_,f,r⟩ := fixedZCDPStart_asChild catalogue slots valid checked builtin g mapped x y close
  exact rosterLeaf_of_scalarZCDP _ x y _ (fixedTotal_valid _ valid).1 f r

end OpenDP.Dynamic
