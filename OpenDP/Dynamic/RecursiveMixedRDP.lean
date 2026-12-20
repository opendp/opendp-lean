module

public import OpenDP.Dynamic.RecursiveMixedPrivacy
public import OpenDP.ConcurrentProduct

@[expose] public section

namespace OpenDP.Dynamic.RecursiveBranch

open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

local instance rdpDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance rdpMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance rdpSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

variable {o : PackedOdometer} {I Q A H P : Type} {orders : Array Numerics.Binary64}

/-- The two directions of admission use different tables, but the same
    executable, atomic `addRDPWithin` decision. -/
abbrev rdpDirection (g : PrivacyGuarantee) (reverse : Bool) : DirectionalGuarantee :=
  if reverse then g.withPureZCDP.reverse else g.withPureZCDP.forward

/-- One ordered good protocol at the exact Rényi cap for the mixed view.
    The supplied child contracts cover only admitted children; a direct
    release supplies its grid mixture from the checked sampler map. -/
theorem mixed_strongRDP_direction {cfg : RecursiveBranch o I Q A H (RDPFilterState orders)}
    (catalogue : P → MixedDirectRequest o cfg.radius) (caps : Vector Rat orders.size) (delta : Rat)
    (nonneg : 0 ≤ delta) (strict : delta < 1)
    (fits : (RenyiTable.zero orders).fits caps delta = true)
    (initial : cfg.initial = RDPFilterState.zero orders)
    (charge : cfg.charge = fun s g => s.addRDPWithin g caps delta)
    (x y : ValidInput o.input.domain) (reverse : Bool)
    (direct : ∀ p, (rdpDirection (catalogue p).cost reverse).Holds
      ((catalogue p).reply x) ((catalogue p).reply y))
    (leaves : ∀ i t, (rdpDirection (cfg.cost i) reverse).mixtureTable orders = some t →
      (∃ s next, cfg.charge s (cfg.cost i) = some next) →
      (cfg.child i).spec.StrongMixture x y t.delta
        (GridRenyiBound orders (fun j => Model.toReal t.values[j.val]))) :
    (cfg.mixedSpec catalogue).StrongMixture x y delta
      (RenyiCoreHolds (tableCurve orders (renyiCapTable orders caps).values)) := by
  let child := cfg.mixedAccountingChild catalogue
  let guarantee := cfg.mixedAccountingCost catalogue
  let admit (s : RDPFilterState orders) i := s.addRDPWithin (guarantee i) caps delta
  let cost i := ((rdpDirection (guarantee i) reverse).mixtureTable orders).getD (RenyiTable.zero orders)
  have selected s i next (h : admit s i = some next) :
      (rdpDirection (guarantee i) reverse).mixtureTable orders = some (cost i) ∧
      (cost i).fits caps delta = true := by
    obtain ⟨t,ht,fit,_,_,_⟩ := s.addRDPWithin_budget next (guarantee i) caps delta reverse strict h
    have eq : cost i = t := by simp [cost,rdpDirection,ht]
    simpa only [eq] using And.intro ht fit
  have good i (started : CanAdmit admit i) : (child i).StrongMixture x y (cost i).delta
      (GridRenyiBound orders (fun j => Model.toReal (cost i).values[j.val])) := by
    obtain ⟨s,next,admitted⟩ := started
    obtain ⟨table,fit⟩ := selected s i next admitted
    let bound {B : Type} := GridRenyiBound (A := B) orders (fun j => Model.toReal (cost i).values[j.val])
    have push {B C : Type} (p q : Law B) (f : B → C) (hp : p.IsProbability) (hq : q.IsProbability)
        (h : bound p q) : bound (p.push f) (q.push f) := by
      exact IndexedRenyiBound.push _ _ _ (fun a : RenyiGridIndex orders => a.order_gt_one) p q hp hq h f
    cases i with
    | inl i =>
      have h := leaves i _ table ⟨s,next,by rw [charge]; exact admitted⟩
      exact Protocol.withPublicTurns_strongMixture _ _ x y h (fun p q f hp hq h => push p q f hp hq h)
    | inr p =>
      let req := catalogue p
      let t := cost (.inr p)
      have h := (rdpDirection req.cost reverse).mixtureTable_sound orders _ _ (direct p) (req.normalized x) (req.normalized y) t table
      have mix := t.indexedMixture _ _ h (fun j => (t.fits_mixture_coordinate caps delta fit j).2.1)
      let reply : ValidInput o.input.domain → Law (A ⊕ Value) := fun z => Law.push (req.reply z) Sum.inr
      have prob z : (reply z).IsProbability := Law.push_probability _ (req.normalized z) Sum.inr
      have lifted : WithMixture t.delta (reply x) (reply y) bound :=
        WithMixture.push t.delta _ _ (Sum.inr : Value → A ⊕ Value) _ _ mix
          (req.normalized x) (req.normalized y) (fun a b ha hb h => push a b _ ha hb h)
      exact revealProtocol_strongMixture _ reply prob x y t.delta _ _ lifted
        ((t.fits_slack caps delta fit).2.trans_lt strict) (fun a b ha hb h f => push a b f ha hb h)
  have h := concurrent_accountantRenyiFilter_of_charge caps delta nonneg strict child x y reverse
    guarantee cost fits admit (fun _ _ _ h => h) (fun s i next h => (selected s i next h).1) good
  have push {B C : Type} (p q : Law B) (f : B → C) (hp : p.IsProbability) (hq : q.IsProbability)
      (h : GridRenyiBound orders (fun j => (caps[j.val] : ℝ)) p q) :
      GridRenyiBound orders (fun j => (caps[j.val] : ℝ)) (p.push f) (q.push f) := by
    exact IndexedRenyiBound.push _ _ _ (fun a : RenyiGridIndex orders => a.order_gt_one) p q hp hq h f
  have mixed : (cfg.mixedSpec catalogue).StrongMixture x y delta (GridRenyiBound orders (fun j => (caps[j.val] : ℝ))) := by
    apply cfg.mixedAccounting_strongMixture catalogue x y _ _
    unfold mixedAccountingProtocol
    rw [initial,charge]
    exact Protocol.Block.strongMixture _ _ x y h (fun a b f ha hb h => push a b f ha hb h)
  exact Protocol.StrongMixture.imp _ _ _ _ _ _ mixed
    (fun p q hp hq h => h.capCore caps p q hp hq (RenyiTable.zero_caps_nonneg caps delta fits))

/-- The selected tables may differ by direction. Ordinary requests need
    no extra premise: their certified maps supply both ordered bounds. -/
theorem mixed_strongRDP {cfg : RecursiveBranch o I Q A H (RDPFilterState orders)}
    (catalogue : P → MixedDirectRequest o cfg.radius) (caps : Vector Rat orders.size) (delta : Rat)
    (initial : exactRDPInitial orders caps delta = some cfg.initial)
    (charge : cfg.charge = fun s g => s.addRDPWithin g caps delta)
    (x y : ValidInput o.input.domain)
    (close : MetricSpace.close o.input.domain o.input.metric x.val y.val cfg.radius)
    (leaves : ∀ reverse i t, (rdpDirection (cfg.cost i) reverse).mixtureTable orders = some t →
      (∃ s next, cfg.charge s (cfg.cost i) = some next) →
      (cfg.child i).spec.StrongMixture (if reverse then y else x) (if reverse then x else y) t.delta
        (GridRenyiBound orders (fun j => Model.toReal t.values[j.val]))) :
    (cfg.mixedSpec catalogue).StrongMixture x y delta
      (RenyiCoreHolds (tableCurve orders (renyiCapTable orders caps).values)) ∧
    (cfg.mixedSpec catalogue).StrongMixture y x delta
      (RenyiCoreHolds (tableCurve orders (renyiCapTable orders caps).values)) := by
  obtain ⟨nonneg,strict,fits,zero⟩ := exactRDPInitial_sound initial
  have h p := (catalogue p).cost.withPureZCDP_sound _ _ ((catalogue p).map_holds x y close)
    ((catalogue p).normalized x) ((catalogue p).normalized y)
  exact ⟨mixed_strongRDP_direction catalogue caps delta nonneg strict fits zero charge x y false
      (fun p => (h p).1) (leaves false),
    mixed_strongRDP_direction catalogue caps delta nonneg strict fits zero charge y x true
      (fun p => (h p).2) (leaves true)⟩

/-- The cap emitted by a successful exact grid-filter map. -/
abbrev rdpCap (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size)
    (delta : Rat) : RenyiTable orders := { renyiCapTable orders caps with delta := delta }

/-- A grid cap's two common-good witnesses also supply the roster
    contract, including for a child with a live continuation. -/
theorem rdpCap_rosterLeaf {X C : Type} {B : Type u} (p : Protocol X B C) (x y : X)
    (caps : Vector Rat orders.size) (delta : Rat)
    (f : p.StrongMixture x y delta (RenyiCoreHolds (rdpCap orders caps delta).representation.curve))
    (r : p.StrongMixture y x delta (RenyiCoreHolds (rdpCap orders caps delta).representation.curve)) :
    RosterLeafPrivacy p x y (.symmetric {renyi := some (rdpCap orders caps delta).representation}) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro analyst n
    have hf := Protocol.StrongMixture.view _ _ _ _ _ f analyst n
    have hr := Protocol.StrongMixture.view _ _ _ _ _ r analyst n
    simpa [PrivacyGuarantee.Holds,PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,OptionalHolds,
      RenyiTable.representation,RenyiRepresentation.Holds,rdpCap] using And.intro hf hr
  · intro rev b e selected
    cases rev <;> simp [renyiOperand,PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,
      DirectionalGuarantee.pureBound] at selected
  · intro rev b selected _ _
    have eq : (rdpCap orders caps delta).representation = b := by
      cases rev <;> simpa [renyiOperand,PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,
        DirectionalGuarantee.pureBound] using selected
    subst b
    cases rev
    · exact f
    · exact r
  · intro rev b selected
    cases rev <;> simp [renyiOperand,PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,
      DirectionalGuarantee.pureBound] at selected

/-- For a child whose actual map consists of its grid cap, native admission
    selects that representation. A start on an unsupported grid cannot
    satisfy the selection premise. -/
theorem rdpCap_selected {childOrders parentOrders : Array Numerics.Binary64}
    (caps : Vector Rat childOrders.size) (delta : Rat) (reverse : Bool)
    (t : RenyiTable parentOrders)
    (selected : (rdpDirection (.symmetric {renyi := some (rdpCap childOrders caps delta).representation})
      reverse).mixtureTable parentOrders = some t) :
    (rdpCap childOrders caps delta).representation.tabulate parentOrders = some t := by
  by_cases zero : delta = 0
  all_goals cases reverse <;> simpa [rdpDirection,PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,
    DirectionalGuarantee.pureBound,DirectionalGuarantee.mixtureTable,DirectionalGuarantee.compositionRenyi,
    DirectionalGuarantee.exactRenyi,DirectionalGuarantee.zCDPBound,intersectOptionalRenyi,
    RenyiRepresentation.tabulate,RenyiTable.representation,rdpCap,zero] using selected

/-- A declared cap table certifies its exact batch. In particular, even a
    proper subset of the child's orders is not selected from this table. -/
theorem rdpCap_selected_grid {childOrders parentOrders : Array Numerics.Binary64}
    (caps : Vector Rat childOrders.size) (delta : Rat) (reverse : Bool)
    (t : RenyiTable parentOrders)
    (selected : (rdpDirection (.symmetric {renyi := some (rdpCap childOrders caps delta).representation})
      reverse).mixtureTable parentOrders = some t) : childOrders = parentOrders := by
  by_contra h
  have ht := rdpCap_selected caps delta reverse t selected
  simp [RenyiRepresentation.tabulate,RenyiTable.representation,tableCurve,h] at ht

/-- A native grid-cap witness is usable at the parent's selected finite
    table. It uses the child's exact declared batch, without extrapolation. -/
theorem rdpCap_asChild {X A : Type} {Q : Type u} (p : Protocol X Q A) (x y : X)
    {orders parentOrders : Array Numerics.Binary64} (caps : Vector Rat orders.size) (delta : Rat)
    (g : PrivacyGuarantee) (mapped : g = .symmetric {renyi := some (rdpCap orders caps delta).representation})
    (reverse : Bool) (t : RenyiTable parentOrders) (selected : (rdpDirection g reverse).mixtureTable parentOrders = some t)
    (finite : ∀ j : Fin parentOrders.size, Model.isFinite t.values[j.val] = true)
    (strong : p.StrongMixture (if reverse then y else x) (if reverse then x else y) delta
      (RenyiCoreHolds (tableCurve orders (renyiCapTable orders caps).values))) :
    p.StrongMixture (if reverse then y else x) (if reverse then x else y) t.delta
      (GridRenyiBound parentOrders (fun j => Model.toReal t.values[j.val])) := by
  subst g
  exact Protocol.StrongMixture.tabulateRenyi _ _ _ _ t (rdpCap_selected caps delta reverse t selected) finite strong

/-- An exact filter admits only finite coordinates in the selected
    direction-specific table. The public charge is the witness. -/
theorem rdp_selected_finite {orders : Array Numerics.Binary64}
    (caps : Vector Rat orders.size) (slack : Rat) (strict : slack < 1)
    {g : PrivacyGuarantee} {reverse : Bool} {t : RenyiTable orders}
    (selected : (rdpDirection g reverse).mixtureTable orders = some t)
    (admitted : ∃ s next : RDPFilterState orders, s.addRDPWithin g caps slack = some next) :
    ∀ j : Fin orders.size, Model.isFinite t.values[j.val] = true := by
  obtain ⟨s,next,h⟩ := admitted
  obtain ⟨charged,eq,fit,_,_,_⟩ := s.addRDPWithin_budget next g caps slack reverse strict h
  rw [selected] at eq
  cases Option.some.inj eq
  exact fun j => (t.fits_mixture_coordinate caps slack fit j).2.1

/-- Reuse the output contract of a mixed exact grid filter at a parent's
    actual checked admission. No new evidence about its interleaving or
    Rényi orders is needed when the child is used again. -/
theorem mixed_strongRDP_asChild {cfg : RecursiveBranch o I Q A H (RDPFilterState orders)}
    (catalogue : P → MixedDirectRequest o cfg.radius) (caps : Vector Rat orders.size) (delta : Rat)
    (initial : exactRDPInitial orders caps delta = some cfg.initial)
    (charge : cfg.charge = fun s g => s.addRDPWithin g caps delta)
    (x y : ValidInput o.input.domain)
    (close : MetricSpace.close o.input.domain o.input.metric x.val y.val cfg.radius)
    (leaves : ∀ reverse i t, (rdpDirection (cfg.cost i) reverse).mixtureTable orders = some t →
      (∃ s next, cfg.charge s (cfg.cost i) = some next) →
      (cfg.child i).spec.StrongMixture (if reverse then y else x) (if reverse then x else y) t.delta
        (GridRenyiBound orders (fun j => Model.toReal t.values[j.val])))
    {parentOrders : Array Numerics.Binary64} (parentCaps : Vector Rat parentOrders.size)
    (parentSlack : Rat) (strict : parentSlack < 1) (reverse : Bool)
    (g : PrivacyGuarantee) (mapped : g = .symmetric {renyi := some (rdpCap orders caps delta).representation})
    (t : RenyiTable parentOrders) (selected : (rdpDirection g reverse).mixtureTable parentOrders = some t)
    (admitted : ∃ s next : RDPFilterState parentOrders, s.addRDPWithin g parentCaps parentSlack = some next) :
    (cfg.mixedSpec catalogue).StrongMixture (if reverse then y else x) (if reverse then x else y) t.delta
      (GridRenyiBound parentOrders (fun j => Model.toReal t.values[j.val])) := by
  apply rdpCap_asChild _ x y caps delta g mapped reverse t selected
    (rdp_selected_finite parentCaps parentSlack strict selected admitted)
  obtain ⟨f,r⟩ := mixed_strongRDP catalogue caps delta initial charge x y close leaves
  cases reverse
  · exact f
  · exact r

/-- The actual successful grid-filter map bounds every finite mixed
    recursive view. The emitted table is the declared, rounded cap table,
    not one reconstructed from the realized spend or admitted children. -/
theorem mixed_packed_exactRDP {cfg : RecursiveBranch o I Q A H (RDPFilterState orders)} [DecidableEq H]
    (catalogue : P → MixedDirectRequest o cfg.radius) (caps : Vector Rat orders.size) (delta : Rat)
    (initial : exactRDPInitial orders caps delta = some cfg.initial)
    (charge : cfg.charge = fun s g => s.addRDPWithin g caps delta)
    (key : (packOdometerFilter o cfg.radius cfg.initial cfg.charge
      (fun d => exactRDPFilterMap orders caps (fun e => o.input.covers e cfg.radius) d delta)).input = o.input.kind)
    (checked : let m : o.input.kind.Meas Value := key ▸ (packOdometerFilter o cfg.radius cfg.initial cfg.charge
      (fun d => exactRDPFilterMap orders caps (fun e => o.input.covers e cfg.radius) d delta)).value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (run : RecursiveRegistryRuntime (cfg.mixedNode μ catalogue))
    (init : RegistryLaunch (cfg.startRequest
      (fun d => exactRDPFilterMap orders caps (fun e => o.input.covers e cfg.radius) d delta) key checked) run.root)
    (builtin : o.input.kind.Builtin)
    (leaves : ∀ reverse i t (x y : ValidInput o.input.domain),
      (rdpDirection (cfg.cost i) reverse).mixtureTable orders = some t →
      (∃ s next, cfg.charge s (cfg.cost i) = some next) →
      MetricSpace.close o.input.domain o.input.metric x.val y.val cfg.radius →
      (cfg.child i).spec.StrongMixture (if reverse then y else x) (if reverse then x else y) t.delta
        (GridRenyiBound orders (fun j => Model.toReal t.values[j.val]))) :
    let p := packOdometerFilter o cfg.radius cfg.initial cfg.charge
      (fun d => exactRDPFilterMap orders caps (fun e => o.input.covers e cfg.radius) d delta)
    p.ViewRefines o.input (cfg.mixedSpec catalogue) ((run.execution.protocol (.inr none)).view) ∧
    ∀ (x : ValidInput o.input.domain) (v : Value), o.input.readMember v = .ok x.val →
      ∃ u, ffiMeasureInvoke p v (init.before x) = .ok (.queryable (run.root x).queryable) u ∧
        (run.root x).mutex.atState (cfg.mixedNode μ catalogue).initial u := by
  let privacy d := exactRDPFilterMap orders caps (fun e => o.input.covers e cfg.radius) d delta
  refine cfg.mixed_packed_view catalogue privacy key checked run init builtin ?_
  intro d g x y mapped close
  by_cases covered : o.input.covers d cfg.radius = true
  · have eq : PrivacyGuarantee.symmetric {renyi := some (rdpCap orders caps delta).representation} = g := by
      simpa [privacy,exactRDPFilterMap,covered,rdpCap] using mapped
    subst g
    have near := o.input.covers_sound builtin.1 builtin.2 d cfg.radius covered x.val y.val close
    obtain ⟨forward,reverse⟩ := mixed_strongRDP catalogue caps delta initial charge x y near
      (fun b i t ht ha => leaves b i t x y ht ha near)
    exact (rdpCap_rosterLeaf _ x y caps delta forward reverse).views
  · simp [privacy,exactRDPFilterMap,covered] at mapped

end OpenDP.Dynamic.RecursiveBranch
