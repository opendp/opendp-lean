module

public import OpenDP.Dynamic.RecursiveMixed
public import OpenDP.Dynamic.PackedMixed
public import OpenDP.Protocols.Blocks
public import OpenDP.Protocols.PublicTurns
public import OpenDP.Protocols.PositionalLayout

@[expose] public section

namespace OpenDP.Dynamic.RecursiveBranch

open scoped ENNReal

set_option warningAsError true

local instance mixedPrivacyDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance mixedPrivacyMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance mixedPrivacySpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

variable {o : PackedOdometer} {I Q A H R P : Type} (cfg : RecursiveBranch o I Q A H R)

/-- The proof-side concurrent roster has one kind of occurrence for live
    children and one for ordinary draws. Ordinary draws are sampled on
    admission and the next internal query reveals precisely that draw. -/
noncomputable def mixedAccountingChild (catalogue : P → SerialRequest o (· cfg.radius)) :
    I ⊕ P → Protocol (ValidInput o.input.domain) (Q ⊕ Unit) (A ⊕ Value)
  | .inl i => (cfg.child i).spec.withPublicTurns (fun _ _ => .optional none)
  | .inr p => revealProtocol (Q ⊕ Unit)
      (fun x => Law.push ((catalogue p).sampler x).law Sum.inr)
      (fun x => Law.push_probability _ ((catalogue p).normalized x) _)

def mixedAccountingCost (catalogue : P → SerialRequest o (· cfg.radius)) : I ⊕ P → PrivacyGuarantee
  | .inl i => cfg.cost i
  | .inr p => (catalogue p).cost

/-- Public routing table: the counter counts all internal starts, while
    the table contains just the positions of admitted interactive starts.
    The internal reveal of a direct submission finishes its own turn;
    the analyst never sees its internal handle. -/
def mixedAccountingBlock (I Q A P : Type) : Protocol.Block (Nat × List Nat)
    (MixedQuery I Q P) (MixedAnswer A) (ConcurrentQuery (I ⊕ P) (Q ⊕ Unit)) (ConcurrentAnswer (A ⊕ Value)) where
  initial := (0,[])
  first c
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr (k,q)) => .inr ((c.2[k]?).getD c.1,.inl q)
    | .inr p => .inl (.inr p)
  rest c j a := match j,a with
    | .inl (.inl _), some (.inl k) => .inl ((c.1+1,c.2 ++ [k]),.inl (some (.inl c.2.length)))
    | .inl (.inr _), some (.inr (.inl a)) => .inl (c,.inl (some (.inr a)))
    | .inl _, _ => .inl (c,.inl none)
    | .inr _, some (.inl k) => .inr (.inr (k,.inr ()), fun reply =>
        ((c.1+1,c.2),.inr (match reply with | some (.inr (.inr v)) => some v | _ => none)))
    | .inr _, _ => .inl (c,.inr none)

noncomputable def mixedAccountingProtocol (catalogue : P → SerialRequest o (· cfg.radius)) :=
  (mixedAccountingBlock I Q A P).protocol
    (concurrentProtocol (cfg.mixedAccountingChild catalogue)
      (fun r i => cfg.charge r (cfg.mixedAccountingCost catalogue i)) cfg.initial)

private def decodeAccountingSlot (catalogue : P → SerialRequest o (· cfg.radius)) :
    ((i : I ⊕ P) × (cfg.mixedAccountingChild catalogue i).State) →
      Option ((i : I) × (cfg.child i).spec.State)
  | ⟨.inl i,s⟩ => some ⟨i,s.2⟩
  | ⟨.inr _,_⟩ => none

private def AccountingAligned (catalogue : P → SerialRequest o (· cfg.radius))
    (s : (cfg.mixedAccountingProtocol catalogue).State) (t : (cfg.mixedSpec catalogue).State) : Prop :=
  s.1.1 = s.2.2.length ∧ s.2.1 = t.1 ∧ PositionalLayout (cfg.decodeAccountingSlot catalogue) s.2.2 s.1.2 t.2

section

set_option allowUnsafeReducibility true in
attribute [local reducible] mixedAccountingProtocol Protocol.Block.protocol mixedSpec RecursiveBranch.spec
  concurrentProtocol mixedAccountingChild Protocol.withPublicTurns revealProtocol

private theorem mixedAccounting_step (catalogue : P → SerialRequest o (· cfg.radius))
    (x : ValidInput o.input.domain) (j : MixedQuery I Q P)
    (s : (cfg.mixedAccountingProtocol catalogue).State) (t : (cfg.mixedSpec catalogue).State)
    (aligned : cfg.AccountingAligned catalogue s t)
    (f : (cfg.mixedAccountingProtocol catalogue).State × MixedAnswer A → Law B)
    (g : (cfg.mixedSpec catalogue).State × MixedAnswer A → Law B)
    (next : ∀ u v a, cfg.AccountingAligned catalogue u v → f (u,a) = g (v,a)) :
    ((cfg.mixedAccountingProtocol catalogue).step x s j).bind f =
      ((cfg.mixedSpec catalogue).step x t j).bind g := by
  obtain ⟨counter,remaining,layout⟩ := aligned
  obtain ⟨⟨n,indices⟩,r,all⟩ := s
  obtain ⟨r',live⟩ := t
  change r = r' at remaining
  subst r'
  change n = all.length at counter
  subst n
  cases j with
  | inl q =>
    cases q with
    | inl i =>
      cases admits : cfg.charge r (cfg.cost i) with
      | none =>
        simp only [mixedAccountingProtocol,Protocol.Block.protocol,mixedAccountingBlock,mixedAccountingCost,
          concurrentProtocol,concurrentStep,admits,Law.dirac_bind,mixedSpec,RecursiveBranch.spec,Law.dirac_push]
        exact next _ _ _ ⟨rfl,rfl,layout⟩
      | some r₁ =>
        simp only [mixedAccountingProtocol,Protocol.Block.protocol,mixedAccountingBlock,mixedAccountingCost,
          concurrentProtocol,concurrentStep,admits,Law.push_bind,mixedSpec,
          RecursiveBranch.spec,Law.push_comp,mixedAccountingChild,Protocol.withPublicTurns]
        simp only [Law.bind_assoc]
        congr 1
        funext z
        simp only [Function.comp_def,Law.dirac_bind]
        rw [layout.size]
        apply next
        exact ⟨by simp,rfl,layout.appendLive rfl⟩
    | inr kq =>
      obtain ⟨k,q⟩ := kq
      cases atLive : live[k]? with
      | none =>
        have missing := layout.missing atLive
        simp only [mixedAccountingProtocol,Protocol.Block.protocol,mixedAccountingBlock,mixedAccountingCost,
          concurrentProtocol,concurrentStep,missing,Option.getD_none,List.getElem?_length,Law.dirac_bind,
          mixedSpec,RecursiveBranch.spec,atLive,Law.dirac_push]
        exact next _ _ _ ⟨rfl,rfl,layout⟩
      | some e =>
        obtain ⟨j,v,route,atAll,decoded⟩ := layout.locate atLive
        obtain ⟨i,state⟩ := v
        cases i with
        | inr p => cases decoded
        | inl i =>
          change some ⟨i,state.2⟩ = some e at decoded
          cases decoded
          simp only [mixedAccountingProtocol,Protocol.Block.protocol,mixedAccountingBlock,mixedAccountingCost,
            concurrentProtocol,concurrentStep,route,Option.getD_some,mixedSpec,RecursiveBranch.spec,atLive,
            Law.push_comp,mixedAccountingChild,Protocol.withPublicTurns]
          simp only [atAll,mixedAccountingChild,Protocol.withPublicTurns,Law.push_bind,Law.bind_assoc]
          congr 1
          funext z
          obtain ⟨u,a⟩ := z
          simp only [Function.comp_def,Law.dirac_bind]
          apply next
          exact ⟨by simp,rfl,layout.setLive route rfl⟩
  | inr p =>
    cases admits : cfg.charge r (catalogue p).cost with
    | none =>
      simp only [mixedAccountingProtocol,Protocol.Block.protocol,mixedAccountingBlock,mixedAccountingCost,
        concurrentProtocol,concurrentStep,admits,Law.dirac_bind,mixedSpec,BudgetChildMode.protocol,
        BudgetChildMode.filter,budgetProtocol,Law.dirac_push]
      exact next _ _ _ ⟨rfl,rfl,layout⟩
    | some r₁ =>
      simp only [mixedAccountingProtocol,Protocol.Block.protocol,mixedAccountingBlock,mixedAccountingCost,
        concurrentProtocol,concurrentStep,admits,Law.push_bind,mixedSpec,BudgetChildMode.protocol,
        BudgetChildMode.filter,budgetProtocol,Law.push_comp,mixedAccountingChild,revealProtocol]
      simp only [Law.bind_assoc]
      congr 1
      funext v
      dsimp only [Function.comp_def]
      have lookup : (all ++ [⟨.inr p,Sum.inr v⟩])[all.length]? = some ⟨.inr p,Sum.inr v⟩ := by simp
      rw [lookup]
      dsimp only
      simp only [Law.dirac_push,Law.dirac_bind]
      apply next
      let entry : (i : I ⊕ P) × (cfg.mixedAccountingChild catalogue i).State := ⟨.inr p,Sum.inr v⟩
      have keeps : (all ++ [entry]).set all.length entry = all ++ [entry] := by simp
      change cfg.AccountingAligned catalogue ((all.length+1,indices),r₁,(all ++ [entry]).set all.length entry) (r₁,live)
      rw [keeps]
      exact ⟨by simp,rfl,layout.appendHidden entry⟩

private theorem mixedAccounting_run (catalogue : P → SerialRequest o (· cfg.radius))
    (x : ValidInput o.input.domain) (analyst : Analyst (MixedQuery I Q P) (MixedAnswer A))
    (n : Nat) (s : (cfg.mixedAccountingProtocol catalogue).State) (t : (cfg.mixedSpec catalogue).State)
    (h : History (MixedQuery I Q P) (MixedAnswer A)) (align : cfg.AccountingAligned catalogue s t) :
    (cfg.mixedAccountingProtocol catalogue).run x analyst n s h = (cfg.mixedSpec catalogue).run x analyst n t h := by
  induction n generalizing s t h with
  | zero => rfl
  | succ n ih =>
    simp only [Protocol.run]
    cases pick : analyst h with
    | none => rfl
    | some j =>
      apply cfg.mixedAccounting_step catalogue x j s t align
      intro u v a post
      exact ih u v ((j,a)::h) post

/-- The internal accounting turns give exactly the same visible view as
    a checked submission at the root. In particular they do not consume
    a public child slot or an extra analyst turn. -/
theorem mixedAccounting_view_eq (catalogue : P → SerialRequest o (· cfg.radius))
    (x : ValidInput o.input.domain) (analyst : Analyst (MixedQuery I Q P) (MixedAnswer A)) (n : Nat) :
    (cfg.mixedAccountingProtocol catalogue).view x analyst n = (cfg.mixedSpec catalogue).view x analyst n := by
  simp only [Protocol.view,mixedAccountingProtocol,Protocol.Block.protocol,mixedAccountingBlock,
    mixedSpec,RecursiveBranch.spec,concurrentProtocol,Law.dirac_push,Law.dirac_bind]
  exact cfg.mixedAccounting_run catalogue x analyst n ((0,[]),cfg.initial,[]) (cfg.initial,[]) []
    ⟨rfl,rfl,PositionalLayout.nil _⟩

end

/-- Change the observation protocol without changing its good witness. -/
theorem mixedAccounting_strongMixture (catalogue : P → SerialRequest o (· cfg.radius))
    (x y : ValidInput o.input.domain) (delta : Rat)
    (core : Law (History (MixedQuery I Q P) (MixedAnswer A)) →
      Law (History (MixedQuery I Q P) (MixedAnswer A)) → Prop)
    (h : (cfg.mixedAccountingProtocol catalogue).StrongMixture x y delta core) :
    (cfg.mixedSpec catalogue).StrongMixture x y delta core := by
  obtain ⟨nonneg,strict,good,hgood⟩ := h
  refine ⟨nonneg,strict,good,fun analyst n => ?_⟩
  rw [← cfg.mixedAccounting_view_eq catalogue x,← cfg.mixedAccounting_view_eq catalogue y]
  exact hgood analyst n

/-- The shared native bridge for a mixed root. Only the accounting theorem
    for a successful cap is specific to the chosen budget representation. -/
theorem mixed_packed_view [DecidableEq H] (catalogue : P → SerialRequest o (· cfg.radius))
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee)
    (key : (packOdometerFilter o cfg.radius cfg.initial cfg.charge privacy).input = o.input.kind)
    (checked : let m : o.input.kind.Meas Value := key ▸ (packOdometerFilter o cfg.radius cfg.initial cfg.charge privacy).value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (run : RecursiveRegistryRuntime (cfg.mixedNode catalogue))
    (init : RegistryLaunch (cfg.startRequest privacy key checked) run.root)
    (builtin : o.input.kind.Builtin)
    (private_at : ∀ d g (x y : ValidInput o.input.domain), privacy d = some g →
      MetricSpace.close o.input.domain o.input.metric x.val y.val d → (cfg.mixedSpec catalogue).TranscriptPrivate x y g) :
    (packOdometerFilter o cfg.radius cfg.initial cfg.charge privacy).ViewRefines o.input (cfg.mixedSpec catalogue)
      ((run.execution.protocol (.inr none)).view) ∧
    ∀ (x : ValidInput o.input.domain) (v : Value), o.input.readMember v = .ok x.val →
      ∃ u, ffiMeasureInvoke (packOdometerFilter o cfg.radius cfg.initial cfg.charge privacy) v (init.before x) =
        .ok (.queryable (run.root x).queryable) u ∧ (run.root x).mutex.atState (cfg.mixedNode catalogue).initial u := by
  have space := packOdometerFilter_inputSpace o cfg.radius cfg.initial cfg.charge privacy
  refine run.packed_view (.inr none) (cfg.startRequest privacy key checked) space rfl init builtin ?_
  intro d g x y mapped close
  change (show o.input.kind.Meas Value from key ▸ (packOdometerFilter o cfg.radius cfg.initial cfg.charge privacy).value).map d = .ok g at mapped
  rw [packOdometerFilter_map] at mapped
  apply private_at d g x y _ close
  cases h : privacy d with
  | none => simp [h] at mapped
  | some b => simpa [h] using mapped

variable {cfg} in
/-- A single common-good protocol in each direction covers all finite
    mixed schedules in the accounting representation. Both kinds of
    occurrence use the same exact mass-ledger charge. -/
theorem mixedAccounting_strongDP {cfg : RecursiveBranch o I Q A H (Rat × Rat)}
    (catalogue : P → SerialRequest o (· cfg.radius)) (budget : Rat × Rat)
    (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (initial : cfg.initial = (budget.1,1)) (charge : cfg.charge = scalarDPFilterCharge budget.2)
    (x y : ValidInput o.input.domain)
    (close : MetricSpace.close o.input.domain o.input.metric x.val y.val cfg.radius)
    (leaves : ∀ i c, (cfg.cost i).approxDPCost = some c →
      (∃ r next, cfg.charge r (cfg.cost i) = some next) → (cfg.child i).spec.StrongApproxDP x y c) :
    (cfg.mixedAccountingProtocol catalogue).StrongApproxDP x y budget := by
  let child := cfg.mixedAccountingChild catalogue
  have leaf : ∀ i c, (cfg.mixedAccountingCost catalogue i).approxDPCost = some c →
      (∃ r next, scalarMassCharge (1-budget.2) r c = some next) → (child i).StrongApproxDP x y c := by
    intro i c hc started
    cases i with
    | inl i =>
      change (cfg.cost i).approxDPCost = some c at hc
      have h := leaves i c hc (by
        simpa only [charge,scalarDPFilterCharge,hc,Option.bind_some] using started)
      exact ⟨Protocol.withPublicTurns_strongMixture _ _ x y h.1
          (fun a b f _ _ core => PureRatioBound.push _ a b core f),
        Protocol.withPublicTurns_strongMixture _ _ y x h.2
          (fun a b f _ _ core => PureRatioBound.push _ a b core f)⟩
    | inr p =>
      change (catalogue p).cost.approxDPCost = some c at hc
      let q := catalogue p
      obtain ⟨⟨e,d,hle⟩,fwd,rev⟩ := q.cost.approxDPCost_sound _ _ (q.map_holds cfg.radius x y close) c hc
      have hlt : c.2 < 1 := by
        apply lt_of_le_of_ne hle
        intro eq
        obtain ⟨r,next,h⟩ := started
        simp [scalarMassCharge,eq,not_le_of_gt (show 0 < 1-budget.2 by linarith [valid.2.2])] at h
      let reply : ValidInput o.input.domain → Law (A ⊕ Value) :=
        fun z => Law.push (q.sampler z).law Sum.inr
      have prob z : (reply z).IsProbability := Law.push_probability _ (q.normalized z) Sum.inr
      have lift (u v : ValidInput o.input.domain) (dp : ApproxDPBound c.1 c.2 (q.sampler u).law (q.sampler v).law) :=
        WithMixture.push c.2 _ _ (Sum.inr : Value → A ⊕ Value) _ _
          (WithMixture.of_approxDP c.1 c.2 _ _ e d hlt (q.normalized u) (q.normalized v) dp)
          (q.normalized u) (q.normalized v) (fun a b _ _ core => PureRatioBound.push _ a b core Sum.inr)
      exact ⟨revealProtocol_strongMixture _ reply prob x y c.2 _ _ (lift x y fwd) hlt
          (fun a b _ _ core f => PureRatioBound.push _ a b core f),
        revealProtocol_strongMixture _ reply prob y x c.2 _ _ (lift y x rev) hlt
          (fun a b _ _ core f => PureRatioBound.push _ a b core f)⟩
  have h := scalarMassBranchStrong child x y (fun i => (cfg.mixedAccountingCost catalogue i).approxDPCost) budget valid leaf
  unfold mixedAccountingProtocol
  rw [initial,charge]
  exact ⟨Protocol.Block.strongMixture _ _ x y h.1 (fun a b f _ _ core => PureRatioBound.push _ a b core f),
    Protocol.Block.strongMixture _ _ y x h.2 (fun a b f _ _ core => PureRatioBound.push _ a b core f)⟩

/-- The mixed specification itself has the child-level common-good
    contract, so it can be used as a leaf premise by another accountant. -/
theorem mixed_strongDP {cfg : RecursiveBranch o I Q A H (Rat × Rat)}
    (catalogue : P → SerialRequest o (· cfg.radius)) (budget : Rat × Rat)
    (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (initial : cfg.initial = (budget.1,1)) (charge : cfg.charge = scalarDPFilterCharge budget.2)
    (x y : ValidInput o.input.domain)
    (close : MetricSpace.close o.input.domain o.input.metric x.val y.val cfg.radius)
    (leaves : ∀ i c, (cfg.cost i).approxDPCost = some c →
      (∃ r next, cfg.charge r (cfg.cost i) = some next) → (cfg.child i).spec.StrongApproxDP x y c) :
    (cfg.mixedSpec catalogue).StrongApproxDP x y budget := by
  have h := mixedAccounting_strongDP catalogue budget valid initial charge x y close leaves
  exact ⟨cfg.mixedAccounting_strongMixture catalogue x y _ _ h.1,
    cfg.mixedAccounting_strongMixture catalogue y x _ _ h.2⟩

/-- The actual successful map of the packed scalar filter bounds every
    finite view of the mixed recursive runtime. Starts use the declared
    child cap, direct submissions use their checked maps, and routing
    spends no second root charge. -/
theorem mixed_packed_scalarApproxDP {cfg : RecursiveBranch o I Q A H (Rat × Rat)} [DecidableEq H]
    (catalogue : P → SerialRequest o (· cfg.radius)) (budget : Rat × Rat)
    (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (initial : cfg.initial = (budget.1,1)) (charge : cfg.charge = scalarDPFilterCharge budget.2)
    (key : (packOdometerFilter o cfg.radius cfg.initial cfg.charge
      (approxDPBudgetMap (fun d => o.input.covers d cfg.radius) budget)).input = o.input.kind)
    (checked : let m : o.input.kind.Meas Value := key ▸ (packOdometerFilter o cfg.radius cfg.initial cfg.charge
      (approxDPBudgetMap (fun d => o.input.covers d cfg.radius) budget)).value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (run : RecursiveRegistryRuntime (cfg.mixedNode catalogue))
    (init : RegistryLaunch
      (cfg.startRequest (approxDPBudgetMap (fun d => o.input.covers d cfg.radius) budget) key checked) run.root)
    (builtin : o.input.kind.Builtin)
    (leaves : ∀ i c (x y : ValidInput o.input.domain), (cfg.cost i).approxDPCost = some c →
      (∃ r next, cfg.charge r (cfg.cost i) = some next) →
      MetricSpace.close o.input.domain o.input.metric x.val y.val cfg.radius → (cfg.child i).spec.StrongApproxDP x y c) :
    let p := packOdometerFilter o cfg.radius cfg.initial cfg.charge
      (approxDPBudgetMap (fun d => o.input.covers d cfg.radius) budget)
    p.ViewRefines o.input (cfg.mixedSpec catalogue) ((run.execution.protocol (.inr none)).view) ∧
    ∀ (x : ValidInput o.input.domain) (v : Value), o.input.readMember v = .ok x.val →
      ∃ u, ffiMeasureInvoke p v (init.before x) = .ok (.queryable (run.root x).queryable) u ∧
        (run.root x).mutex.atState (cfg.mixedNode catalogue).initial u := by
  let privacy := approxDPBudgetMap (fun d => o.input.covers d cfg.radius) budget
  refine cfg.mixed_packed_view catalogue privacy key checked run init builtin ?_
  intro d g x y mapped close
  by_cases covered : o.input.covers d cfg.radius = true
  · have eq : (.symmetric {approxDP := some ⟨Numerics.roundUp budget.1,budget.2⟩} : PrivacyGuarantee) = g := by
      simpa [privacy,approxDPBudgetMap,covered] using mapped
    subst g
    have near := o.input.covers_sound builtin.1 builtin.2 d cfg.radius covered x.val y.val close
    exact Protocol.StrongApproxDP.transcriptPrivate _ x y budget valid.1
      (mixed_strongDP catalogue budget valid initial charge x y near
        (fun i c hc fits => leaves i c x y hc fits near))
  · simp [privacy,approxDPBudgetMap,covered] at mapped

/-- Mixed scalar zCDP accounting. The admitted cost is the native exact
    scalar extractor. Every good protocol controls all real orders at
    once, even when the analyst switches between ordinary and live calls. -/
theorem mixed_strongZCDP {cfg : RecursiveBranch o I Q A H (Rat × Rat)}
    (catalogue : P → SerialRequest o (· cfg.radius)) (budget : Rat × Rat)
    (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (initial : cfg.initial = (budget.1,1)) (charge : cfg.charge = zCDPFilterCharge budget.2)
    (x y : ValidInput o.input.domain)
    (close : MetricSpace.close o.input.domain o.input.metric x.val y.val cfg.radius)
    (leaves : ∀ i c, (cfg.cost i).approxZCDPScalarCost = some c →
      (∃ r next, cfg.charge r (cfg.cost i) = some next) →
      (cfg.child i).spec.StrongMixture x y c.2 (ZCDP.Holds c.1) ∧
      (cfg.child i).spec.StrongMixture y x c.2 (ZCDP.Holds c.1)) :
    (cfg.mixedSpec catalogue).StrongMixture x y budget.2 (ZCDP.Holds budget.1) ∧
    (cfg.mixedSpec catalogue).StrongMixture y x budget.2 (ZCDP.Holds budget.1) := by
  let child := cfg.mixedAccountingChild catalogue
  let cost i := (cfg.mixedAccountingCost catalogue i).approxZCDPScalarCost
  let fits (c : Rat × Rat) := ∃ r next, scalarMassCharge (1-budget.2) r c = some next
  have lift (p : P) (c : Rat × Rat) (h : fits c) (u v : ValidInput o.input.domain)
      (bound : (ZCDPRepresentation.mk c.1 c.2).Holds ((catalogue p).sampler u).law ((catalogue p).sampler v).law) :
      (child (.inr p)).StrongMixture u v c.2 (ZCDP.Holds c.1) := by
    have strict : c.2 < 1 := by
      apply lt_of_le_of_ne bound.2.2.1
      intro eq
      change c.2 = 1 at eq
      obtain ⟨r,next,h⟩ := h
      simp [scalarMassCharge,eq,not_le_of_gt (sub_pos.mpr valid.2.2)] at h
    let reply : ValidInput o.input.domain → Law (A ⊕ Value) := fun z => Law.push ((catalogue p).sampler z).law Sum.inr
    have prob z : (reply z).IsProbability := Law.push_probability _ ((catalogue p).normalized z) Sum.inr
    have mixture : WithMixture c.2 (reply u) (reply v) (ZCDP.Holds c.1) :=
      WithMixture.push c.2 _ _ (Sum.inr : Value → A ⊕ Value) _ _ bound.2
        ((catalogue p).normalized u) ((catalogue p).normalized v) (fun a b ha hb h => ZCDP.push _ a b ha hb _ h)
    exact revealProtocol_strongMixture _ reply prob u v c.2 _ _ mixture strict
      (fun a b ha hb h f => ZCDP.push _ a b ha hb f h)
  have leaf i c (hc : cost i = some c) (started : fits c) :
      (child i).StrongMixture x y c.2 (ZCDP.Holds c.1) ∧ (child i).StrongMixture y x c.2 (ZCDP.Holds c.1) := by
    cases i with
    | inl i =>
      change (cfg.cost i).approxZCDPScalarCost = some c at hc
      have h := leaves i c hc (by simpa only [charge,zCDPFilterCharge,hc,Option.bind_some] using started)
      exact ⟨Protocol.withPublicTurns_strongMixture _ _ x y h.1 (fun a b f ha hb h => ZCDP.push _ a b ha hb f h),
        Protocol.withPublicTurns_strongMixture _ _ y x h.2 (fun a b f ha hb h => ZCDP.push _ a b ha hb f h)⟩
    | inr p =>
      let q := catalogue p
      have h := q.cost.approxZCDPScalarCost_sound _ _ (q.map_holds cfg.radius x y close)
        (q.normalized x) (q.normalized y) c hc
      exact ⟨lift p c started x y h.1,lift p c started y x h.2⟩
  have direction (u v : ValidInput o.input.domain)
      (good : ∀ i c, cost i = some c → fits c → (child i).StrongMixture u v c.2 (ZCDP.Holds c.1)) :
      (cfg.mixedSpec catalogue).StrongMixture u v budget.2 (ZCDP.Holds budget.1) := by
    let order (a : {a : ℝ // 1 < a}) : ℝ := a.val
    let weight (a : {a : ℝ // 1 < a}) : ℝ := a.val*(a.val-1)
    have h := concurrent_scalarMassRenyi child u v order weight (fun a => a.property)
      (fun a => mul_nonneg (by linarith [a.property]) (by linarith [a.property])) cost budget valid
      (fun i c hc started => Protocol.StrongMixture.imp _ _ _ _ _ _ (good i c hc started)
        (fun p q _ _ h => by simpa only [weight,order,mul_assoc] using
          ZCDP.indexedRenyiBound c.1 p q h order (fun a => a.property)))
    have z := Protocol.StrongMixture.imp _ _ _ _ _ (ZCDP.Holds budget.1) h (fun p q hp hq h => by
      refine ⟨valid.1,fun a => ⟨Law.point_ne_top p hp a,Law.point_ne_top q hq a⟩,fun a ha => ?_⟩
      simpa [order,weight,← mul_assoc,IndexedRenyiBound] using h ⟨a,ha⟩)
    apply cfg.mixedAccounting_strongMixture catalogue u v _ _
    unfold mixedAccountingProtocol
    rw [initial,charge]
    exact Protocol.Block.strongMixture _ _ u v z (fun a b f ha hb h => ZCDP.push _ a b ha hb f h)
  exact ⟨direction x y (fun i c hc h => (leaf i c hc h).1),direction y x (fun i c hc h => (leaf i c hc h).2)⟩

/-- Full privacy of the emitted scalar zCDP map for the configured mixed
    native view. The checked numerator and slack are unchanged. -/
theorem mixed_packed_scalarZCDP {cfg : RecursiveBranch o I Q A H (Rat × Rat)} [DecidableEq H]
    (catalogue : P → SerialRequest o (· cfg.radius)) (budget : Rat × Rat)
    (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (initial : cfg.initial = (budget.1,1)) (charge : cfg.charge = zCDPFilterCharge budget.2)
    (key : (packOdometerFilter o cfg.radius cfg.initial cfg.charge
      (approxZCDPBudgetMap (fun d => o.input.covers d cfg.radius) budget)).input = o.input.kind)
    (checked : let m : o.input.kind.Meas Value := key ▸ (packOdometerFilter o cfg.radius cfg.initial cfg.charge
      (approxZCDPBudgetMap (fun d => o.input.covers d cfg.radius) budget)).value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (run : RecursiveRegistryRuntime (cfg.mixedNode catalogue))
    (init : RegistryLaunch
      (cfg.startRequest (approxZCDPBudgetMap (fun d => o.input.covers d cfg.radius) budget) key checked) run.root)
    (builtin : o.input.kind.Builtin)
    (leaves : ∀ i c (x y : ValidInput o.input.domain), (cfg.cost i).approxZCDPScalarCost = some c →
      (∃ r next, cfg.charge r (cfg.cost i) = some next) →
      MetricSpace.close o.input.domain o.input.metric x.val y.val cfg.radius →
        (cfg.child i).spec.StrongMixture x y c.2 (ZCDP.Holds c.1) ∧
        (cfg.child i).spec.StrongMixture y x c.2 (ZCDP.Holds c.1)) :
    let p := packOdometerFilter o cfg.radius cfg.initial cfg.charge
      (approxZCDPBudgetMap (fun d => o.input.covers d cfg.radius) budget)
    p.ViewRefines o.input (cfg.mixedSpec catalogue) ((run.execution.protocol (.inr none)).view) ∧
    ∀ (x : ValidInput o.input.domain) (v : Value), o.input.readMember v = .ok x.val →
      ∃ u, ffiMeasureInvoke p v (init.before x) = .ok (.queryable (run.root x).queryable) u ∧
        (run.root x).mutex.atState (cfg.mixedNode catalogue).initial u := by
  let privacy := approxZCDPBudgetMap (fun d => o.input.covers d cfg.radius) budget
  refine cfg.mixed_packed_view catalogue privacy key checked run init builtin ?_
  intro d g x y mapped close
  by_cases covered : o.input.covers d cfg.radius = true
  · have eq : (.symmetric {zcdp := some ⟨budget.1,budget.2⟩} : PrivacyGuarantee) = g := by
      simpa [privacy,approxZCDPBudgetMap,covered] using mapped
    subst g
    have near := o.input.covers_sound builtin.1 builtin.2 d cfg.radius covered x.val y.val close
    obtain ⟨forward,reverse⟩ := mixed_strongZCDP catalogue budget valid initial charge x y near
      (fun i c hc fits => leaves i c x y hc fits near)
    intro analyst n
    simpa [PrivacyGuarantee.Holds,PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,OptionalHolds,
      ZCDPRepresentation.Holds] using
      And.intro (And.intro valid.1 (Protocol.StrongMixture.view _ _ _ _ _ forward analyst n))
        (And.intro valid.1 (Protocol.StrongMixture.view _ _ _ _ _ reverse analyst n))
  · simp [privacy,approxZCDPBudgetMap,covered] at mapped

end OpenDP.Dynamic.RecursiveBranch
