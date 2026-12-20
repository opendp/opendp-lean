module

public import OpenDP.Dynamic.SerialTranscript

@[expose] public section

open MeasureTheory
open FloatLib.Floats.Formats.BinaryInterchange

namespace OpenDP.Dynamic

set_option warningAsError true

local instance fixedTranscriptDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance fixedTranscriptMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance fixedTranscriptSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- The handle is the closure produced by the checked fixed composition
    initializer, over the input and allocation in the runtime contract. -/
@[no_expose] def FixedBudgetRuntime.handle {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {charge : R → PrivacyGuarantee → Option R} (run : FixedBudgetRuntime o d charge)
    (x : ValidInput o.input.domain) : PackedQueryable :=
  bindBudgetState o.input d charge x.val x.property (run.cell x)

/-- The step is a measurement of the actual native call's joint outcome
    and finalized accounting state, not a separate executable sampler. -/
noncomputable def FixedBudgetRuntime.step {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {charge : R → PrivacyGuarantee → Option R} (run : FixedBudgetRuntime o d charge)
    (x : ValidInput o.input.domain) (s : Nat × R) (q : SerialRequest o (· d)) : Law ((Nat × R) × Option Value) :=
  (submissionStepLaw (run.mutex x) ((run.handle x).submit q.packed) (run.before x s q)).push
    (fun (slot,a) => ((slot.generation,slot.budget),a))

/-- The native fixed-budget driver uses the same reserve and finalize
    equations under a single-stream or a contextual source observation. -/
theorem fixed_submission_frameOn {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {space : PackedSpace} {d : Metric.Distance space.kind.M}
    (charge : R → PrivacyGuarantee → Option R)
    (x : ValidInput space.domain) (s : Nat × R) (p : PackedMeasurement) (key : p.input = space.kind)
    (checked : let m : space.kind.Meas Value := key ▸ p.value
      space.kind.checkDescriptors m.inputDomain space.domain m.inputMetric space.metric = .ok ())
    (cost : PrivacyGuarantee) (prepared : (key ▸ p.value : space.kind.Meas Value).map d = .ok cost)
    (cell : Std.Mutex (BudgetSlot R)) (rt : SerialMutex cell)
    (before releaseWorld : Ω → Void IO.RealWorld)
    (entry : ∀ᵐ ω ∂μ, rt.atState ⟨s.1,false,s.2⟩ (before ω))
    (source : ∀ next, charge s.2 cost = some next → ∀ᵐ ω ∂μ,
      releaseWorld ω = (reserveBudgetQuery cell charge cost (before ω)).state)
    (frame : ∀ next, charge s.2 cost = some next → ∀ᵐ ω ∂μ,
      let m : space.kind.Meas Value := key ▸ p.value
      rt.atState ⟨s.1+1,true,next⟩ (resultWorld (runRelease (m.eval x.val) (releaseWorld ω)))) :
    SubmissionFrameOn μ rt ((bindBudgetState space d charge x.val x.property cell).submit p) before
      ⟨s.1,false,s.2⟩ (charge s.2 cost) (fun n => ⟨s.1+1,false,n⟩)
      ((key ▸ p.value : space.kind.Meas Value).eval x.val) releaseWorld := by
  let slot : BudgetSlot R := ⟨s.1,false,s.2⟩
  let m : space.kind.Meas Value := key ▸ p.value
  let handle := bindBudgetState space d charge x.val x.property cell
  let call := handle.submit p
  have equation (w : Void IO.RealWorld) : call w =
      match reserveBudgetQuery cell charge cost w with
      | .mk none u => .error .failedFunction u
      | .mk (some finish) u => submissionResult (runRelease (m.eval x.val) u)
          (finish (resultWorld (runRelease (m.eval x.val) u))).state := by
    change (bindBudgetState space d charge x.val x.property cell).submit p w = _
    rw [bindBudgetState_submit_apply space d charge x.val x.property cell p key w]
    dsimp only
    rw [checked,prepared]
    cases hr : reserveBudgetQuery cell charge cost w with
    | mk token u =>
      cases token with
      | none => simp [hr]
      | some finish =>
        simp only [hr]
        cases runRelease (m.eval x.val) u <;> rfl
  change SubmissionFrameOn μ rt call before slot _ _ (m.eval x.val) releaseWorld
  cases hcharge : charge s.2 cost with
  | none =>
    have denied : ∀ᵐ ω ∂μ, ∃ u,
        call (before ω) = .error .failedFunction u ∧ rt.atState slot u := by
      filter_upwards [entry] with ω hentry
      obtain ⟨u,hr⟩ := rt.reserve charge cost slot rfl _ hentry
      change charge slot.budget cost = none at hcharge
      rw [hcharge] at hr
      exact ⟨u,by rw [equation,hr.1],hr.2⟩
    exact denied
  | some next =>
    change ∀ᵐ ω ∂μ, ∃ u, call (before ω) = submissionResult (runRelease (m.eval x.val) (releaseWorld ω)) u ∧
      rt.atState ⟨s.1+1,false,next⟩ u
    filter_upwards [entry,source next hcharge,frame next hcharge] with ω hentry hf hframe
    obtain ⟨v,hr⟩ := rt.reserve charge cost slot rfl _ hentry
    change charge slot.budget cost = some next at hcharge
    rw [hcharge] at hr
    obtain ⟨reserve,_⟩ := hr
    have hv : releaseWorld ω = v := hf.trans (congrArg ST.Out.state reserve)
    rw [hv] at hframe ⊢
    obtain ⟨u,hfinish,hu⟩ := rt.finish (s.1+1) next _ hframe
    refine ⟨u,?_,hu⟩
    rw [equation,reserve]
    exact congrArg (fun out => submissionResult (runRelease (m.eval x.val) v) out.state) hfinish

/-- The actual joint call kernel includes the finalized idle slot, before
    projecting away raw mutex fields. Denial leaves that slot unchanged. -/
theorem fixed_submission_frame {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {ready : Entropy.Stream → Prop} (charge : R → PrivacyGuarantee → Option R)
    (x : ValidInput o.input.domain) (s : Nat × R) (q : SerialRequest o (· d))
    (cell : Std.Mutex (BudgetSlot R)) (rt : SerialMutex cell)
    (before : Entropy.Stream → Void IO.RealWorld) (entropy : Entropy.Session)
    (entry : ∀ᵐ ω ∂Entropy.iid, rt.atState ⟨s.1,false,s.2⟩ (before ω))
    (source : ∀ next, charge s.2 q.cost = some next → ∀ᵐ ω ∂Entropy.iid,
      entropy.before ω = (reserveBudgetQuery cell charge q.cost (before ω)).state ∧ ready ω)
    (frame : ∀ next, charge s.2 q.cost = some next → ∀ᵐ ω ∂Entropy.iid,
      let m : o.input.kind.Meas Value := q.key ▸ q.packed.value
      rt.atState ⟨s.1+1,true,next⟩ (resultWorld (runRelease (m.eval x.val) (entropy.before ω)))) :
    SubmissionFrame rt ((bindBudgetState o.input d charge x.val x.property cell).submit q.packed) before
      ⟨s.1,false,s.2⟩ (charge s.2 q.cost) (fun n => ⟨s.1+1,false,n⟩)
      ((q.key ▸ q.packed.value : o.input.kind.Meas Value).eval x.val) entropy :=
  fixed_submission_frameOn Entropy.iid charge x s q.packed q.key q.checked q.cost q.prepared cell rt
    before entropy.before entry (fun n hn => (source n hn).mono fun _ h => h.1) frame

theorem fixed_submission_step_eq {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (charge : R → PrivacyGuarantee → Option R)
    (x : ValidInput o.input.domain) (s : Nat × R) (q : SerialRequest o (· d))
    (cell : Std.Mutex (BudgetSlot R)) (rt : SerialMutex cell)
    (before : Entropy.Stream → Void IO.RealWorld) (entropy : Entropy.Session)
    (entry : ∀ᵐ ω ∂Entropy.iid, rt.atState ⟨s.1,false,s.2⟩ (before ω))
    (source : ∀ next, charge s.2 q.cost = some next → ∀ᵐ ω ∂Entropy.iid,
      entropy.before ω = (reserveBudgetQuery cell charge q.cost (before ω)).state ∧
      Entropy.Opens ω (entropy.before ω) (entropy.handle ω) (entropy.after ω) (entropy.atOffset ω))
    (frame : ∀ next, charge s.2 q.cost = some next → ∀ᵐ ω ∂Entropy.iid,
      let m : o.input.kind.Meas Value := q.key ▸ q.packed.value
      rt.atState ⟨s.1+1,true,next⟩ (resultWorld (runRelease (m.eval x.val) (entropy.before ω)))) :
    submissionStepLaw rt ((bindBudgetState o.input d charge x.val x.property cell).submit q.packed) before =
      match charge s.2 q.cost with
      | none => Law.dirac (⟨s.1,false,s.2⟩,none)
      | some next => Law.push (q.sampler x).law (fun a => (⟨s.1+1,false,next⟩,some a)) :=
  SubmissionFrame.law rt _ q.packed before _ _ _ _ entropy _ (q.normalized x) (q.refines.eval x.val)
    (fun n hn => (source n hn).mono fun _ h => h.2)
    (fixed_submission_frame charge x s q cell rt before entropy entry source frame)

theorem FixedBudgetRuntime.submission_step_eq {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {charge : R → PrivacyGuarantee → Option R} (run : FixedBudgetRuntime o d charge)
    (x : ValidInput o.input.domain) (s : Nat × R) (q : SerialRequest o (· d)) :
    submissionStepLaw (run.mutex x) ((run.handle x).submit q.packed) (run.before x s q) =
      match charge s.2 q.cost with
      | none => Law.dirac (⟨s.1,false,s.2⟩,none)
      | some next => Law.push (q.sampler x).law (fun a => (⟨s.1+1,false,next⟩,some a)) :=
  fixed_submission_step_eq charge x s q (run.cell x) (run.mutex x) (run.before x s q)
    (run.entropy x s q) (run.entry x s q) (run.source x s q) (run.frame x s q)

/-- At an idle boundary the fixed allocation is consumed exactly once
    if authorized. Both projected outcomes follow from the raw joint law. -/
theorem FixedBudgetRuntime.step_eq {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {charge : R → PrivacyGuarantee → Option R} (run : FixedBudgetRuntime o d charge)
    (x : ValidInput o.input.domain) (s : Nat × R) (q : SerialRequest o (· d)) :
    run.step x s q = match charge s.2 q.cost with
      | none => Law.dirac (s,none)
      | some next => Law.push (q.sampler x).law (fun a => ((s.1+1,next),some a)) := by
  unfold FixedBudgetRuntime.step
  rw [run.submission_step_eq]
  split
  · rw [Law.dirac_push]
  · rw [Law.push_comp]
    rfl

noncomputable def FixedBudgetRuntime.protocol {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {charge : R → PrivacyGuarantee → Option R} (run : FixedBudgetRuntime o d charge) (initial : R) :
    Protocol (ValidInput o.input.domain) (SerialRequest o (· d)) (Option Value) where
  State := Nat × R
  init _ := Law.dirac (0,initial)
  step := run.step
  init_probability _ := Law.dirac_probability _
  step_probability x s q := by
    rw [run.step_eq]
    split
    · exact Law.dirac_probability _
    · exact Law.push_probability _ (q.normalized x) _

/-- The verified slot protocol forgets only the runtime generation. -/
theorem FixedBudgetRuntime.step_project {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {charge : R → PrivacyGuarantee → Option R} (run : FixedBudgetRuntime o d charge) (initial : R)
    (x : ValidInput o.input.domain) (s : Nat × R) (q : SerialRequest o (· d)) :
    Law.push (run.step x s q) (fun a => (a.1.2,a.2)) =
      (budgetProtocol (fun x (q : SerialRequest o (· d)) => (q.sampler x).law)
        (fun x q => q.normalized x) (fun r q => charge r q.cost) initial).step x s.2 q := by
  erw [run.step_eq x s q]
  cases hc : charge s.2 q.cost with
  | none =>
    simp only [budgetProtocol,hc]
    exact Law.dirac_push _ _
  | some next =>
    change ((Law.push (q.sampler x).law (fun a => ((s.1+1,next),some a))).push _) = _
    erw [Law.push_comp]
    simp only [budgetProtocol,hc]
    rfl

/-- The local joint refinement consumed by an enclosing dispatcher. -/
noncomputable def FixedBudgetRuntime.refinement {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {charge : R → PrivacyGuarantee → Option R} (run : FixedBudgetRuntime o d charge) (initial : R)
    (x : ValidInput o.input.domain) :
    (run.protocol initial).StateRefinement
      (budgetProtocol (fun x (q : SerialRequest o (· d)) => (q.sampler x).law)
        (fun x q => q.normalized x) (fun r q => charge r q.cost) initial) x x :=
  ⟨Prod.snd,Law.dirac_push _ _,run.step_project initial x⟩

/-- Forgetting the runtime generation preserves every finite adaptive
    transcript, including the exact denial and release values. -/
theorem FixedBudgetRuntime.view_eq {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {charge : R → PrivacyGuarantee → Option R} (run : FixedBudgetRuntime o d charge) (initial : R)
    (x : ValidInput o.input.domain) (analyst : Analyst (SerialRequest o (· d)) (Option Value)) (n : Nat) :
    (run.protocol initial).view x analyst n =
      (budgetProtocol (fun x (q : SerialRequest o (· d)) => (q.sampler x).law)
        (fun x q => q.normalized x) (fun r q => charge r q.cost) initial).view x analyst n :=
  (run.refinement initial x).view_eq analyst n

/-- On reachable fixed-slot states the stricter native scalar guard is
    equivalent to the mathematical slot check. Both checks retain the
    list on rejection and remove its head on admission. -/
theorem fixedScalarBudget_view_eq (reply : X → Q → Law A) (normalized : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option (Rat × Rat)) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, b.2 < 1) (x : X) (analyst : Analyst Q (Option A)) (n : Nat) :
    (budgetProtocol reply normalized (fixedSlotCharge fun b q => fixedScalarSlotAllows b (cost q)) slots).view x analyst n =
      (fixedSlotProtocol reply normalized (fun b q => scalarSlotAllows b (cost q)) slots).view x analyst n := by
  simp only [Protocol.view, fixedSlotProtocol, budgetProtocol, Law.dirac_bind]
  apply budgetProtocol_run_refines reply normalized _ _ id
    (fun rest : List (Rat × Rat) => ∀ b ∈ rest, b.2 < 1) _ _ slots x analyst n slots valid []
  · intro rest q next hvalid hnext
    obtain ⟨b,rfl,_⟩ := fixedSlotCharge_sound _ rest next q hnext
    exact fun c hc => hvalid c (List.mem_cons_of_mem _ hc)
  · intro rest q hvalid
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [id_eq,fixedSlotCharge,fixedScalarSlotAllows_eq _ _ (hvalid b (List.mem_cons_self ..))]
      split <;> rfl

theorem FixedBudgetRuntime.scalar_view_eq {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cost : PrivacyGuarantee → Option (Rat × Rat))
    (run : FixedBudgetRuntime o d (fixedSlotCharge fun b g => fixedScalarSlotAllows b (cost g)))
    (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, b.2 < 1)
    (x : ValidInput o.input.domain) (analyst : Analyst (SerialRequest o (· d)) (Option Value)) (n : Nat) :
    (run.protocol slots).view x analyst n =
      (fixedSlotProtocol (fun x (q : SerialRequest o (· d)) => (q.sampler x).law)
        (fun x q => q.normalized x) (fun b q => scalarSlotAllows b (cost q.cost)) slots).view x analyst n := by
  rw [run.view_eq]
  exact fixedScalarBudget_view_eq _ _ _ slots valid x analyst n

/-- The rounded approximate-DP cap for the actual scalar slot guard. -/
theorem fixedScalarBudget_approxDP (reply : X → Q → Law A) (normalized : ∀ x q, (reply x q).IsProbability)
    (cost : Q → PrivacyGuarantee) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) (x y : X)
    (private' : ∀ q, (cost q).Holds (reply x q) (reply y q))
    (analyst : Analyst Q (Option A)) (n : Nat) :
    let p := budgetProtocol reply normalized
      (fixedSlotCharge fun b q => fixedScalarSlotAllows b (cost q).approxDPCost) slots
    let total := scalarMixtureTotal slots
    (PrivacyGuarantee.symmetric {approxDP := some ⟨Numerics.roundUp total.1,total.2⟩}).Holds (p.view x analyst n) (p.view y analyst n) := by
  dsimp only
  have hv b h := (valid b h).2.2
  rw [fixedScalarBudget_view_eq reply normalized _ slots hv x analyst n,
    fixedScalarBudget_view_eq reply normalized _ slots hv y analyst n]
  have hs (b : Rat × Rat) (h : b ∈ slots) : 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1 :=
    ⟨(valid b h).1,(valid b h).2.1,(valid b h).2.2.le⟩
  have costs (q : Q) (c : Rat × Rat) (hc : (cost q).approxDPCost = some c) :=
    (cost q).approxDPCost_sound _ _ (private' q) c hc
  have h := fixedApproxDP_run reply normalized (fun q => (cost q).approxDPCost) slots x y
    (fun q c hc => (costs q c hc).2.1) analyst n slots hs []
  have hr := fixedApproxDP_run reply normalized (fun q => (cost q).approxDPCost) slots y x
    (fun q c hc => (costs q c hc).2.2) analyst n slots hs []
  have hb := scalarMixtureTotal_valid slots hs
  simpa [Protocol.view,fixedSlotProtocol,budgetProtocol,Law.dirac_bind,PrivacyGuarantee.Holds,
    PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,OptionalHolds] using
      And.intro (ApproxDPBound.roundUp _ _ _ _ hb.1 hb.2.1 hb.2.2 h)
        (ApproxDPBound.roundUp _ _ _ _ hb.1 hb.2.1 hb.2.2 hr)

/-- The same rounded fixed approximate-DP cap advertised by the native
    constructor bounds its finite serial transcript in both directions. -/
theorem FixedBudgetRuntime.approxDP {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (run : FixedBudgetRuntime o d (fixedSlotCharge fun b g => fixedScalarSlotAllows b g.approxDPCost))
    (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (analyst : Analyst (SerialRequest o (· d)) (Option Value)) (n : Nat) :
    let total := scalarMixtureTotal slots
    (PrivacyGuarantee.symmetric {approxDP := some ⟨Numerics.roundUp total.1,total.2⟩}).Holds
      ((run.protocol slots).view x analyst n) ((run.protocol slots).view y analyst n) := by
  rw [run.view_eq,run.view_eq]
  exact fixedScalarBudget_approxDP _ _ SerialRequest.cost slots valid x y
    (fun q => q.map_holds d x y close) analyst n

/-- The approximate zCDP cap for the actual scalar slot guard. -/
theorem fixedScalarBudget_approxZCDP (reply : X → Q → Law A) (normalized : ∀ x q, (reply x q).IsProbability)
    (cost : Q → PrivacyGuarantee) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) (x y : X)
    (private' : ∀ q, (cost q).Holds (reply x q) (reply y q))
    (analyst : Analyst Q (Option A)) (n : Nat) :
    let p := budgetProtocol reply normalized
      (fixedSlotCharge fun b q => fixedScalarSlotAllows b (cost q).approxZCDPScalarCost) slots
    let total := scalarMixtureTotal slots
    (PrivacyGuarantee.symmetric {zcdp := some ⟨total.1,total.2⟩}).Holds (p.view x analyst n) (p.view y analyst n) := by
  dsimp only
  have hv b h := (valid b h).2.2
  rw [fixedScalarBudget_view_eq reply normalized _ slots hv x analyst n,
    fixedScalarBudget_view_eq reply normalized _ slots hv y analyst n]
  have hs (b : Rat × Rat) (h : b ∈ slots) : 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1 :=
    ⟨(valid b h).1,(valid b h).2.1,(valid b h).2.2.le⟩
  have costs (q : Q) (c : Rat × Rat) (hc : (cost q).approxZCDPScalarCost = some c) :=
    (cost q).approxZCDPScalarCost_sound _ _ (private' q) (normalized x q) (normalized y q) c hc
  have h := fixedApproxZCDP_run reply normalized (fun q => (cost q).approxZCDPScalarCost) slots x y
    (fun q c hc => (costs q c hc).1) analyst n slots hs []
  have hr := fixedApproxZCDP_run reply normalized (fun q => (cost q).approxZCDPScalarCost) slots y x
    (fun q c hc => (costs q c hc).2) analyst n slots hs []
  simpa [Protocol.view,fixedSlotProtocol,budgetProtocol,Law.dirac_bind,PrivacyGuarantee.Holds,
    PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,OptionalHolds] using And.intro h hr

/-- Fixed zCDP slots use the product of their good weights, with no
    transfer of unused capacity and no realized report on the handle. -/
theorem FixedBudgetRuntime.approxZCDP {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (run : FixedBudgetRuntime o d (fixedSlotCharge fun b g => fixedScalarSlotAllows b g.approxZCDPScalarCost))
    (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (analyst : Analyst (SerialRequest o (· d)) (Option Value)) (n : Nat) :
    let total := scalarMixtureTotal slots
    (PrivacyGuarantee.symmetric {zcdp := some ⟨total.1,total.2⟩}).Holds
      ((run.protocol slots).view x analyst n) ((run.protocol slots).view y analyst n) := by
  rw [run.view_eq,run.view_eq]
  exact fixedScalarBudget_approxZCDP _ _ SerialRequest.cost slots valid x y
    (fun q => q.map_holds d x y close) analyst n

/-- The fixed Rényi order uses exactly the mixture certificate selected
    by the slot's existing admission rule. -/
theorem FixedBudgetRuntime.renyi {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (order : Numerics.Binary64) (alpha : Rat) (ha : Model.toRat? order = some alpha) (ha1 : 1 < alpha)
    (run : FixedBudgetRuntime o d (fixedSlotCharge (fixedApproxRenyiAllows order)))
    (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (analyst : Analyst (SerialRequest o (· d)) (Option Value)) (n : Nat) :
    let total := scalarMixtureTotal slots
    let t := { renyiCapTable #[order] ⟨#[total.1],rfl⟩ with delta := total.2 }
    (PrivacyGuarantee.symmetric {renyi := some t.representation}).Holds
      ((run.protocol slots).view x analyst n) ((run.protocol slots).view y analyst n) := by
  rw [run.view_eq,run.view_eq]
  exact fixedApproxRenyi_view (fun x (q : SerialRequest o (· d)) => (q.sampler x).law)
    (fun x q => q.normalized x) SerialRequest.cost order alpha ha ha1 slots valid
    x y (fun q => q.map_holds d x y close) analyst n

end OpenDP.Dynamic
