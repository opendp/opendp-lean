module

public import OpenDP.Dynamic.PackedNested
public import OpenDP.Dynamic.RecursiveRegistry
public import OpenDP.InteractiveLeaves
public import OpenDP.Protocols.Startup
public import OpenDP.ConcurrentProduct
import all OpenDP.Dynamic.RegistryGrowth
import all OpenDP.Dynamic.Definitions

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace OpenDP.Dynamic

set_option warningAsError true

local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- Mathematical obligation at the packed program's actual partial map.
    The protocol is fixed before either the analyst or horizon is chosen.
    No native observer, startup, or source coupling is needed to prove it. -/
abbrev PackedMeasurement.ProtocolMapSound (p : PackedMeasurement) (s : PackedSpace)
    (space : p.inputSpace = s) (spec : Protocol (ValidInput s.domain) Q A) : Prop :=
  ∀ (d : Metric.Distance s.kind.M) g (x y : ValidInput s.domain),
    (p.onSpace s space).map d = .ok g →
    MetricSpace.close s.domain s.metric x.val y.val d → spec.TranscriptPrivate x y g

/-- The stronger, reusable accountant obligation at the exact executable's
    partial map. It does not assert that the ABI implements `spec`. -/
abbrev PackedMeasurement.RosterMapSound (p : PackedMeasurement) (s : PackedSpace)
    (space : p.inputSpace = s) (spec : Protocol (ValidInput s.domain) Q A) : Prop :=
  ∀ (d : Metric.Distance s.kind.M) g (x y : ValidInput s.domain),
    (p.onSpace s space).map d = .ok g →
    MetricSpace.close s.domain s.metric x.val y.val d → RosterLeafPrivacy spec x y g

/-- A certified serial mode must be installed on the actual returned
    cell, at the same preparation radius and with the same charge. -/
inductive BudgetChildMode.Binds (o : PackedOdometer) (d : Metric.Distance o.input.kind.M) :
    (m : BudgetChildMode) → ((x : ValidInput o.input.domain) → Std.Mutex m.Slot → PackedQueryable) → Prop where
  | fixed (initial : R) (charge : R → PrivacyGuarantee → Option R) :
      Binds o d (BudgetChildMode.fixed initial charge) (fun x => bindBudgetState o.input d charge x.val x.property)
  | filter (initial : R) (charge : R → PrivacyGuarantee → Option R) :
      Binds o d (BudgetChildMode.filter o initial charge) (fun x => o.bindFilterState d x.val x.property charge)

/-- Correctness of the checked serial submission observation for this
    exact initializer and admission mode. The initializer already proves
    which cell and queryable the executable returns. Native call/source
    correspondence is a separate obligation. -/
structure SerialChildRequest.ObservationSound {o : PackedOdometer} (m : BudgetChildMode)
    (d : Metric.Distance o.input.kind.M) (start : SerialChildRequest o m.Slot) : Prop where
  initialized : start.initial = BudgetSlot.initial m.initial
  binding : m.Binds o d start.bind
  policy : o.input.SerialPolicySound start.publicMap d (m.remaining m.initial) m.charge

/-- The ABI can erase the typed initializer. A successful return is
    certified by identifying that exact packed value with one that has a
    checked submission observation. -/
def PackedMeasurement.SerialObservationSound (p : PackedMeasurement) (o : PackedOdometer)
    (m : BudgetChildMode) (d : Metric.Distance o.input.kind.M) : Prop :=
  ∃ start : SerialChildRequest o m.Slot, start.packed = p ∧ start.ObservationSound m d

/-- Transport a policy at the constructor's advertised map to the map at
    the executable start. The map equation is needed at every radius. -/
theorem SerialChildRequest.ObservationSound.ofPolicy {o : PackedOdometer} {m : BudgetChildMode}
    {d : Metric.Distance o.input.kind.M} {start : SerialChildRequest o m.Slot}
    {map : o.ChildMap} (initialized : start.initial = BudgetSlot.initial m.initial)
    (binding : m.Binds o d start.bind) (same : ∀ e, start.publicMap e = map e)
    (policy : o.input.SerialPolicySound map d (m.remaining m.initial) m.charge) :
    start.ObservationSound m d :=
  ⟨initialized,binding,fun e g x y mapped => policy e g x y ((same e).symm.trans mapped)⟩

/-- Attaching the filter evidence changes only the packed observation, not
    the typed initializer, installed binding or executable map. -/
theorem SerialChildRequest.ObservationSound.withFilterObservation {o : PackedOdometer}
    {m : BudgetChildMode} {d : Metric.Distance o.input.kind.M} {start : SerialChildRequest o m.Slot}
    (sound : start.ObservationSound m d) (attached : FilterSerialObservation start.packed.input start.packed.value) :
    (start.withFilterObservation attached).ObservationSound m d := by
  refine ⟨sound.initialized,sound.binding,?_⟩
  unfold SerialChildRequest.publicMap SerialChildRequest.withFilterObservation PackedMeasurement.withFilterObservation
  exact sound.policy

theorem SerialChildRequest.ObservationSound.protocolMap {o : PackedOdometer} {m : BudgetChildMode}
    {d : Metric.Distance o.input.kind.M} {start : SerialChildRequest o m.Slot}
    (sound : start.ObservationSound m d) (space : start.packed.inputSpace = o.input) :
    start.packed.ProtocolMapSound o.input space (m.protocol (d := d) id) := by
  intro e g x y mapped close
  change start.publicMap e = .ok g at mapped
  exact sound.policy e g x y mapped close (SerialRequest o (· d))
    (fun z q => (q.sampler z).law) (fun z q => q.normalized z) SerialRequest.cost
    (fun a b related q => q.map_holds d a b related)

/-- The filter initializer's installed closure reports the accepted-map
    replay for this serialized execution. The runtime still supplies the
    actual reached slot and any frame for other cells. -/
theorem SerialChildRequest.ffiFilterReport_after_prefix {o : PackedOdometer}
    {R : Type} (initial : R) {charge : R → PrivacyGuarantee → Option R}
    {radius : Metric.Distance o.input.kind.M}
    (start : SerialChildRequest o (BudgetSlot (R × List o.ChildMap)))
    (binding : start.bind = fun z => o.bindFilterState radius z.val z.property charge)
    (run : SerialOdometerRuntime o (· radius) charge) {Q : Type} (catalogue : Q → SerialRequest o (· radius))
    (x : ValidInput o.input.domain) (log : History (Q ⊕ Value)
      (Option Value ⊕ Except Error RealizedPrivacyLoss))
    (seen : History Q (Option Value)) (s : SerialBudgetState o R)
    (reachable : ((run.protocolFor initial catalogue).withPublicTurns (serialReportReply catalogue)).prefixState
      x log (seen,s) ≠ 0)
    (distance : Value) (w : Void IO.RealWorld) (entry : (run.mutex x).atState (serialSlot s) w)
    (ambient : Void IO.RealWorld → Prop) (frame : snapshotFrame (run.cell x) ambient) (preserved : ambient w) :
    ∃ u, ffiOdometerPrivacyLoss (.queryable (start.bind x (run.cell x))) distance w =
        EIO.ofExcept (((serialReportReply catalogue (publicTurnCalls log) distance).map
          Value.realizedLoss).mapError Error.code) u ∧
      (run.mutex x).atState (serialSlot s) u ∧ ambient u := by
  have same := congrFun (congrFun binding x) (run.cell x)
  obtain ⟨calls,nz⟩ := (run.protocolFor initial catalogue).withPublicTurns_prefix (serialReportReply catalogue)
    x log seen s reachable
  obtain ⟨u,result,after,framed⟩ := run.ffiFilterReport_after_prefix initial catalogue x seen s nz distance
    w entry ambient frame preserved
  subst seen
  exact ⟨u,(congrArg (fun q => ffiOdometerPrivacyLoss (.queryable q) distance w) same).trans result,after,framed⟩

-- The policy is proved at the universe of checked requests. A small
-- catalogue stores only request names in the public replay state.
private noncomputable def lowerCatalogue {X A Q : Type} (p : Protocol X (ULift.{1} Q) A) : Protocol X Q A where
  State := p.State
  init := p.init
  step x s q := p.step x s (ULift.up q)
  init_probability := p.init_probability
  step_probability x s q := p.step_probability x s (ULift.up q)

private theorem lowerCatalogue_private {X A Q : Type} (p : Protocol X (ULift.{1} Q) A)
    (x y : X) (g : PrivacyGuarantee) (safe : p.TranscriptPrivate x y g) :
    (lowerCatalogue p).TranscriptPrivate x y g := by
  intro analyst n
  let erase : History (ULift.{1} Q) A → History Q A := List.map fun (q,a) => (q.down,a)
  let drive := fun h => (analyst (erase h)).map ULift.up
  have eq (z : X) : (lowerCatalogue p).view z analyst n = (p.view z drive n).push erase := by
    have run (k : Nat) (s : p.State) (h : History (ULift.{1} Q) A) :
        (lowerCatalogue p).run z analyst k s (erase h) = (p.run z drive k s h).push erase := by
      induction k generalizing s h with
      | zero => simp only [Protocol.run,Law.dirac_push]
      | succ k ih =>
        simp only [Protocol.run,drive]
        cases pick : analyst (erase h) with
        | none => simp only [Option.map_none,Law.dirac_push]
        | some q =>
          simp only [Option.map_some,Law.push_bind_right,lowerCatalogue]
          congr 1
          funext result
          exact ih result.1 ((ULift.up q,result.2)::h)
    rw [Protocol.view,Protocol.view,Law.push_bind_right]
    congr 1
    funext s
    exact run n s []
  rw [eq x,eq y]
  exact g.push_sound _ _ _ (safe drive n) (p.view_probability x drive n) (p.view_probability y drive n)

/-- Raw ABI report turns preserve the privacy map checked for
    this initializer. They can precede the first submission or occur between
    submissions, and the next request can depend on the report. -/
theorem SerialChildRequest.ObservationSound.protocolMap_reports {o : PackedOdometer}
    {R : Type} {initial : R} {charge : R → PrivacyGuarantee → Option R}
    {radius : Metric.Distance o.input.kind.M}
    {start : SerialChildRequest o (BudgetChildMode.filter o initial charge).Slot}
    (sound : start.ObservationSound (BudgetChildMode.filter o initial charge) radius)
    (space : start.packed.inputSpace = o.input) {Q : Type} (catalogue : Q → SerialRequest o (· radius)) :
    start.packed.ProtocolMapSound o.input space
      (((BudgetChildMode.filter o initial charge).protocol catalogue).withPublicTurns (serialReportReply catalogue)) := by
  intro e g x y mapped close
  change start.publicMap e = .ok g at mapped
  exact Protocol.withPublicTurns_private _ _ x y g (lowerCatalogue_private _ x y g
    (sound.policy e g x y mapped close (ULift.{1} Q) (fun z q => ((catalogue q.down).sampler z).law)
      (fun z q => (catalogue q.down).normalized z) (fun q => (catalogue q.down).cost)
      (fun a b related q => (catalogue q.down).map_holds radius a b related)))

/-- Proof-only bridge for a selected observation of a packed measurement.
    `observe` is constructed from the native entry point and call plans,
    not stored on the packed value. The specification protocol remains an
    index, so admission can refer to its actual common-good witness. -/
structure PackedMeasurement.ViewRefines (p : PackedMeasurement) (s : PackedSpace)
    (spec : Protocol (ValidInput s.domain) Q A)
    (observe : ValidInput s.domain → Analyst Q A → Nat → Law (History Q A)) : Prop where
  space : p.inputSpace = s
  builtin : s.kind.Builtin
  private_at : p.ProtocolMapSound s space spec
  view_eq : ∀ x analyst n, observe x analyst n = spec.view x analyst n

/-- The native map's successful return is exactly the executable map at
    the checked distance. The casts transport representations, not costs. -/
theorem PackedMeasurement.nativeMap_iff (p : PackedMeasurement) (s : PackedSpace)
    (space : p.inputSpace = s) (d : Value) (raw : p.input.distance.denote)
    (decoded : d.readDistance p.input = .ok raw) (g : PrivacyGuarantee) :
    ffiMeasureMap p d = .ok (.mk .guarantee g) ↔
      (p.onSpace s space).map (cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) space)
        (cast p.input.distance_eq.symm raw)) = .ok g := by
  subst s
  change _ ↔ p.value.map (cast p.input.distance_eq.symm raw) = .ok g
  unfold ffiMeasureMap PackedMeasurement.map
  rw [decoded]
  change Except.mapError Error.code (do
    let g ← p.value.map (cast p.input.distance_eq.symm raw)
    pure (Value.mk .guarantee g)) = .ok (.mk .guarantee g) ↔ _
  cases p.value.map (cast p.input.distance_eq.symm raw) with
  | error e => simp [Bind.bind,Except.bind,Except.mapError]
  | ok a =>
    change Except.ok (Value.mk .guarantee a) = .ok (.mk .guarantee g) ↔ _
    constructor
    · intro h
      injection h with he
      cases he
      rfl
    · intro h
      cases h
      rfl

/-- No guarantee follows from an unsuccessful map. This implication uses
    precisely the decoded distance that the successful native map used. -/
theorem PackedMeasurement.ViewRefines.native_privacy {p : PackedMeasurement} {s : PackedSpace}
    {spec : Protocol (ValidInput s.domain) Q A} {observe}
    (h : p.ViewRefines s spec observe) (d : Value) (raw : p.input.distance.denote)
    (decoded : d.readDistance p.input = .ok raw) {g : PrivacyGuarantee}
    (mapped : ffiMeasureMap p d = .ok (.mk .guarantee g))
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val
      (cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) h.space)
        (cast p.input.distance_eq.symm raw)))
    (analyst : Analyst Q A) (n : Nat) : g.Holds (observe x analyst n) (observe y analyst n) := by
  rw [h.view_eq,h.view_eq]
  exact h.private_at _ _ _ _ ((p.nativeMap_iff s h.space d raw decoded g).mp mapped) close analyst n

/-- Expose the startup observations before running the caller's adaptive
    continuation, without dropping any emitted representation. The
    `ViewRefines` premise still has to be discharged by the constructor's
    native initialization and routing proofs. -/
theorem PackedMeasurement.ViewRefines.native_startup_privacy {p : PackedMeasurement} {s : PackedSpace}
    {spec : Protocol (ValidInput s.domain) Q A} {observe}
    (h : p.ViewRefines s spec observe) (d : Value) (raw : p.input.distance.denote)
    (decoded : d.readDistance p.input = .ok raw) {g : PrivacyGuarantee}
    (mapped : ffiMeasureMap p d = .ok (.mk .guarantee g))
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val
      (cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) h.space)
        (cast p.input.distance_eq.symm raw)))
    (requests : List Q) (initial : History Q A → B) (later : B → Analyst Q A) (n : Nat) :
    let view z := (observe z (startupAnalyst requests initial later) (requests.length+n)).push
      (startupObservation requests.length initial)
    g.Holds (view x) (view y) := by
  dsimp only
  rw [h.view_eq,h.view_eq]
  exact (h.private_at _ _ _ _ ((p.nativeMap_iff s h.space d raw decoded g).mp mapped) close).startupView
    requests initial later n

/-- Under checked decoding the actual return is the state sampled by
    `reveal`. A single public read gives the release itself; further reads
    in this proof-side protocol only reuse it, never call the sampler again. -/
theorem PackedMeasurement.reveal_refines (p : PackedMeasurement) (cert : p.certified) (Q : Type) :
    ∃ m : p.input.SamplerMeas Value, p.input.MeasurementRefines p.value m ∧
      ∀ (x : ValidInput m.inputDomain) v (s : Entropy.Session),
        p.inputSpace.readMember v = .ok x.val →
        (∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω)) →
        (show Law Value from (m.reveal Q).protocol.init x) = nativeReleaseLaw p v s ∧
        ∀ analyst n, (m.reveal Q).protocol.view x analyst n =
          (nativeReleaseLaw p v s).push (fun a => revealTrace a analyst n []) := by
  obtain ⟨_,_,m,hm⟩ := p.sound cert
  refine ⟨m,hm,?_⟩
  intro x v s decoded source
  have law : nativeReleaseLaw p v s = (m.eval x.val).law := funext
    (ffiMeasureInvoke_law p v x.val decoded _ (hm.eval _) (m.reveal_probability x) s source).2
  rw [law]
  exact ⟨rfl,fun a n => revealProtocol_view Q _ (m.reveal_probability) x a n⟩

/-- The certified one-shot case of the bridge. The native observation is
    the returned value used for one public read (or deterministic replay
    of that read). No native queryable is fabricated. -/
theorem PackedMeasurement.oneShot_view (p : PackedMeasurement) (cert : p.certified) (Q : Type)
    (value : ValidInput p.inputSpace.domain → Value)
    (session : ValidInput p.inputSpace.domain → Entropy.Session)
    (decoded : ∀ x, p.inputSpace.readMember (value x) = .ok x.val)
    (source : ∀ x, ∀ᵐ ω ∂Entropy.iid, let s := session x
      Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω)) :
    ∃ (m : p.input.SamplerMeas Value) (hm : p.input.MeasurementRefines p.value m),
      let f : ValidInput p.inputSpace.domain → ValidInput m.inputDomain := fun x =>
        ⟨x.val,hm.domain ▸ (show Domain.member p.value.inputDomain x.val from x.property)⟩
      p.ViewRefines p.inputSpace ((m.reveal Q).protocol.contramap f)
        (fun x analyst n => (nativeReleaseLaw p (value x) (session x)).push fun a => revealTrace a analyst n []) := by
  obtain ⟨m,hm,reveal⟩ := p.reveal_refines cert Q
  let f (x : ValidInput p.inputSpace.domain) : ValidInput m.inputDomain :=
    ⟨x.val,hm.domain ▸ (show Domain.member p.value.inputDomain x.val from x.property)⟩
  let spec : Protocol (ValidInput m.inputDomain) Q Value := (m.reveal Q).protocol
  refine ⟨m,hm,⟨rfl,(p.sound cert).1,?_,?_⟩⟩
  · intro d g x y claim close
    change p.value.map d = .ok g at claim
    let dist : Metric.Distance p.input.M := d
    have eq : m.map dist = g := Except.ok.inj ((hm.map dist).symm.trans claim)
    have hxy : @MetricSpace.close p.input.D p.input.M p.input.domainInst p.input.metricInst
        p.input.spaceInst m.inputDomain m.inputMetric x.val y.val dist := by
      rw [← hm.domain,← hm.metric]
      exact close
    intro analyst n
    change g.Holds ((spec.contramap f).view x analyst n) ((spec.contramap f).view y analyst n)
    rw [spec.contramap_view f x analyst n,spec.contramap_view f y analyst n]
    apply (m.reveal Q).private' (f x) (f y) dist g _ (congrArg some eq) analyst n
    change @MetricSpace.close p.input.D p.input.M p.input.domainInst p.input.metricInst
      p.input.spaceInst m.inputDomain m.inputMetric x.val y.val dist
    exact hxy
  · intro x analyst n
    change _ = (spec.contramap f).view x analyst n
    exact ((reveal (f x) _ _ (decoded x) (source x)).2 analyst n).symm.trans
      (spec.contramap_view f x analyst n).symm

/-- The checked release yields a one-draw protocol at the packed partial
    map. The witness is chosen before the input encoding, entropy session,
    or analyst. The follow-up steps of `revealProtocol` read only the
    sampled state, never the private input or entropy. -/
theorem PackedMeasurement.oneShot_protocol (p : PackedMeasurement) (Q : Type)
    {g : NativeSession.Guard} (hp : p.assumptions g) :
    ∃ (reply : ValidInput p.inputSpace.domain → Law Value) (normalized : ∀ x, (reply x).IsProbability),
      p.ProtocolMapSound p.inputSpace rfl (revealProtocol Q reply normalized) ∧
      ∀ (x : ValidInput p.inputSpace.domain) v env, p.inputSpace.readMember v = .ok x.val →
        NativeSession.Opened g env → contextualInvokeLaw p v env = reply x := by
  obtain ⟨law,privateLaw,observed⟩ := ffiMeasureInvoke_contextual_law p hp
  let reply (x : ValidInput p.inputSpace.domain) : Law Value := law x.val x.property
  have normalized (x : ValidInput p.inputSpace.domain) : (reply x).IsProbability := PMF.tsum_coe _
  refine ⟨reply,normalized,?_,fun x v env decoded source => observed env source v x.val decoded⟩
  intro d b x y claim close analyst n
  rw [revealProtocol_view,revealProtocol_view]
  exact b.push_sound _ _ _ (privateLaw x.val y.val d b x.property y.property close claim)
    (normalized x) (normalized y)

/-- The one initial sample is already public at continuation horizon zero.
    The prefix read represents publication of the existing sample, not a
    second invocation or a real native query. -/
theorem revealProtocol_startup (Q : Type) (reply : X → Law A)
    (normalized : ∀ x, (reply x).IsProbability) (x : X) (first : Q)
    (later : Option A → Analyst Q A) (n : Nat) :
    (revealProtocol Q reply normalized).startupView x [first] (fun log => log.head?.map Prod.snd) later n =
      (reply x).push (fun a => (some a,revealTrace a (later (some a)) n [])) := by
  rw [Protocol.startupView_bind]
  have init : (revealProtocol Q reply normalized).startupStateLaw x [first]
      (fun log => log.head?.map Prod.snd) = (reply x).push (fun a => (some a,a)) := by
    simp only [Protocol.startupStateLaw,revealProtocol,Protocol.runStartup,Law.bind_dirac,
      Law.dirac_push,Law.push_comp]
    rfl
  rw [init]
  erw [Law.push_bind]
  rw [← Law.bind_dirac]
  apply congrArg (Law.bind (reply x))
  funext a
  change ((revealProtocol Q reply normalized).run x (later (some a)) n a []).push (some a, ·) = _
  rw [revealProtocol_run,Law.dirac_push]

/-- A live release can initialize the same reveal protocol. Subsequent
    public reads reuse the actual FFI return, including for host-backed
    measurements whose callback premises have been proved. -/
theorem PackedMeasurement.oneShot_contextual_view (p : PackedMeasurement) (Q : Type)
    {g : NativeSession.Guard} (hp : p.assumptions g) (builtin : p.input.Builtin)
    (value : ValidInput p.inputSpace.domain → Value)
    (env : ValidInput p.inputSpace.domain → Entropy.Stream → Entropy.Session)
    (decoded : ∀ x, p.inputSpace.readMember (value x) = .ok x.val)
    (source : ∀ x, NativeSession.Opened g (env x)) :
    ∃ spec : Protocol.{0, 0} (ValidInput p.inputSpace.domain) Q Value,
      p.ViewRefines p.inputSpace spec
        (fun x analyst n => (contextualInvokeLaw p (value x) (env x)).push
          fun a => revealTrace a analyst n []) := by
  obtain ⟨reply,normalized,privateLaw,observed⟩ := p.oneShot_protocol Q hp
  refine ⟨revealProtocol Q reply normalized,⟨rfl,builtin,privateLaw,?_⟩⟩
  intro x analyst n
  rw [revealProtocol_view,observed x _ _ (decoded x) (source x)]

/-- The successful ABI map bounds the joint law of the actual one-shot
    return and any finite public continuation. The continuation can use
    the return to select its very first query. This includes the ABI
    return even when the caller issues no queries. -/
theorem PackedMeasurement.oneShot_contextual_startup_privacy (p : PackedMeasurement) {Q : Type}
    {g : NativeSession.Guard} (hp : p.assumptions g)
    (v w dist : Value) (raw : p.input.distance.denote) (decoded : dist.readDistance p.input = .ok raw)
    (x y : ValidInput p.inputSpace.domain) (vx : p.inputSpace.readMember v = .ok x.val)
    (wy : p.inputSpace.readMember w = .ok y.val)
    (close : @MetricSpace.close p.input.D p.input.M p.input.domainInst p.input.metricInst p.input.spaceInst
      p.value.inputDomain p.value.inputMetric x.val y.val (cast p.input.distance_eq.symm raw))
    (b : PrivacyGuarantee) (mapped : ffiMeasureMap p dist = .ok (.mk .guarantee b))
    (sx sy : Entropy.Stream → Entropy.Session) (hsx : NativeSession.Opened g sx) (hsy : NativeSession.Opened g sy)
    (first : Q) (later : Option Value → Analyst Q Value) (n : Nat) :
    let publicView := fun a => (some a,revealTrace a (later (some a)) n [])
    b.Holds ((contextualInvokeLaw p v sx).push publicView) ((contextualInvokeLaw p w sy).push publicView) := by
  obtain ⟨reply,normalized,privateLaw,observed⟩ := p.oneShot_protocol Q hp
  have proof := privateLaw _ b x y ((ffiMeasureMap_ok p dist raw decoded b).mp mapped) close
  have startup := proof.startupView [first] (fun log => log.head?.map Prod.snd) later n
  rw [revealProtocol_startup,revealProtocol_startup] at startup
  simpa only [observed x v sx vx hsx,observed y w sy wy hsy] using startup

/-- A configured registry must launch the very binding that its subsequent
    call plans address. The only extra premises are source opening and
    physical allocation/initialization at the initial call boundary. -/
structure RegistryLaunch {o : PackedOdometer} (start : SerialChildRequest o S)
    (root : ValidInput o.input.domain → LiveBinding H S) where
  before : ValidInput o.input.domain → Void IO.RealWorld
  allocate : ∀ x, ∃ h s u, Entropy.openSource (before x) = .ok h s ∧
    Std.Mutex.new start.initial s = .mk (root x).cell u ∧
    ((root x).mutex).atState start.initial u
  bound : ∀ x, (root x).queryable = start.bind x (root x).cell

theorem RegistryLaunch.invoke {o : PackedOdometer} {start : SerialChildRequest o S}
    {root : ValidInput o.input.domain → LiveBinding H S} (init : RegistryLaunch start root)
    (x : ValidInput o.input.domain) (v : Value) (decoded : start.packed.inputSpace.readMember v =
      .ok (show Domain.Carrier start.packed.input.D from start.key.symm ▸ x.val)) :
    ∃ u, ffiMeasureInvoke start.packed v (init.before x) = .ok (.queryable (root x).queryable) u ∧
      ((root x).mutex).atState start.initial u := by
  obtain ⟨h,s,u,opened,allocated,live⟩ := init.allocate x
  exact ⟨u,by rw [init.bound]; exact start.invoke_allocated x v decoded _ _ _ h opened _ allocated,live⟩

/-- Link the root of a configured registry to the actual packed start.
    Either native allocation mode can supply `start`; the registry can
    be a fixed or filter leaf or a recursive filter. The mathematical
    obligation uses the selected protocol and the start's actual map. -/
theorem RecursiveRegistryRuntime.packed_view {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H}
    (run : RecursiveRegistryRuntime node) (fallback : A)
    (start : SerialChildRequest o node.Slot) (space : start.packed.inputSpace = o.input)
    (initialized : start.initial = node.initial) (init : RegistryLaunch start run.root)
    (builtin : o.input.kind.Builtin)
    (private_at : ∀ d g (x y : ValidInput o.input.domain), start.publicMap d = .ok g →
      MetricSpace.close o.input.domain o.input.metric x.val y.val d → node.spec.TranscriptPrivate x y g) :
    start.packed.ViewRefines o.input node.spec ((run.execution.protocol fallback).view) ∧
    ∀ (x : ValidInput o.input.domain) (v : Value),
      o.input.readMember v = .ok x.val →
      ∃ u, ffiMeasureInvoke start.packed v (init.before x) = .ok (.queryable (run.root x).queryable) u ∧
        ((run.root x).mutex).atState node.initial u := by
  refine ⟨⟨space,builtin,private_at,run.view_eq fallback⟩,?_⟩
  intro x v decoded
  obtain ⟨u,actual,live⟩ := init.invoke x v (readMember_rekey _ _ space start.key v x.val decoded)
  exact ⟨u,actual,initialized ▸ live⟩

/-- Bridge for a bounded recursive filter, in the configured serial
    registry (starts and routed submissions). `private_at` is a mathematical
    bound on the specified protocol at the *actual* successful native map;
    the native observation equality is derived from the call plans. -/
theorem RecursiveBranch.packed_view {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R)
    [DecidableEq H] (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee)
    (key : (packOdometerFilter o cfg.radius cfg.initial cfg.charge privacy).input = o.input.kind)
    (checked : let m : o.input.kind.Meas Value := key ▸ (packOdometerFilter o cfg.radius cfg.initial cfg.charge privacy).value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (run : RecursiveRegistryRuntime cfg.node) (init : RegistryLaunch (cfg.startRequest privacy key checked) run.root)
    (builtin : o.input.kind.Builtin)
    (private_at : ∀ d g (x y : ValidInput o.input.domain), privacy d = some g →
      MetricSpace.close o.input.domain o.input.metric x.val y.val d → cfg.spec.TranscriptPrivate x y g) :
    (packOdometerFilter o cfg.radius cfg.initial cfg.charge privacy).ViewRefines o.input cfg.spec
      ((run.execution.protocol none).view) ∧
    ∀ (x : ValidInput o.input.domain) (v : Value),
      o.input.readMember v = .ok x.val →
      ∃ u, ffiMeasureInvoke (packOdometerFilter o cfg.radius cfg.initial cfg.charge privacy) v (init.before x) =
        .ok (.queryable (run.root x).queryable) u ∧ ((run.root x).mutex).atState cfg.node.initial u := by
  have space := packOdometerFilter_inputSpace o cfg.radius cfg.initial cfg.charge privacy
  refine run.packed_view none (cfg.startRequest privacy key checked) space rfl init builtin ?_
  intro d g x y claim close
  change (show o.input.kind.Meas Value from key ▸ (packOdometerFilter o cfg.radius cfg.initial cfg.charge privacy).value).map d = .ok g at claim
  rw [packOdometerFilter_map] at claim
  apply private_at d g x y _ close
  cases hm : privacy d with
  | none => simp [hm] at claim
  | some a => exact congrArg some (Except.ok.inj (by simpa only [hm] using claim))

/-- The native mass ledger has the same budget invariant as the residual
    slack ledger on every reachable state. This applies to arbitrarily
    many certified starts, not just to a single exhausted schedule. -/
theorem scalarMassBranchStrong (child : I → Protocol X Q A) (x y : X)
    (cost : I → Option (Rat × Rat)) (budget : Rat × Rat)
    (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (witness : ∀ i c, cost i = some c → (∃ r next, scalarMassCharge (1-budget.2) r c = some next) →
      (child i).StrongApproxDP x y c) :
    (concurrentProtocol child (fun r i => (cost i).bind (scalarMassCharge (1-budget.2) r))
      (budget.1,1)).StrongApproxDP x y budget := by
  let charge r i := (cost i).bind (scalarMassCharge (1-budget.2) r)
  let project := scalarMassRemaining (1-budget.2)
  let fits (r : Rat × Rat) := 0 < 1-budget.2 ∧ 1-budget.2 ≤ r.2 ∧ r.2 ≤ 1
  let invariant (r : Rat × Rat) := fits r ∧ 0 ≤ r.1
  have initFits : fits (budget.1,1) := ⟨by linarith [valid.2.2],by linarith [valid.2.1],le_rfl⟩
  have residual : (project (budget.1,1)).2 = budget.2 := by simp [project,scalarMassRemaining]
  have checked : ∀ r i next, charge r i = some next → ∃ c, cost i = some c ∧
      scalarMassCharge (1-budget.2) r c = some next := by
    intro r i next h
    cases hc : cost i with
    | none => simp [charge,hc] at h
    | some c => exact ⟨c,rfl,by simpa [charge,hc] using h⟩
  have direction (u v : X)
      (good : ∀ i c, cost i = some c → (∃ r next, scalarMassCharge (1-budget.2) r c = some next) →
        (child i).StrongMixture u v c.2
        (PureRatioBound (ENNReal.ofReal (Real.exp (c.1 : ℝ))))) :
      (concurrentProtocol child charge (budget.1,1)).StrongMixture u v budget.2
        (PureRatioBound (ENNReal.ofReal (Real.exp (budget.1 : ℝ)))) := by
    apply concurrent_strongDP child u v
      (fun i => ENNReal.ofReal (Real.exp (((cost i).getD (0,0)).1 : ℝ)))
      (fun r => ENNReal.ofReal (Real.exp (r.1 : ℝ)))
      (fun i => ((cost i).getD (0,0)).2) (fun r => 1-slack (project r).2)
      charge (budget.1,1) invariant budget.2 valid.2.1 valid.2.2 ⟨initFits,valid.1⟩
      (by rw [residual]) (fun _ _ => tsub_le_self) ?_ ?_ ?_
    · intro r hr
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by exact_mod_cast hr.2))
    · intro r i next hr h
      obtain ⟨c,hc,charged⟩ := checked r i next h
      have step := scalarMassCharge_refines (1-budget.2) r c hr.1
      rw [charged] at step
      have hn := scalarBudgetCharge_sound (project r) c (project next) step.symm
      have hd := good i c hc ⟨r,next,charged⟩
      simp only [hc,Option.getD_some]
      refine ⟨⟨scalarMassCharge_valid _ _ _ _ hr.1 charged,hn.1.1⟩,
        scalarCharge_weight_le _ _ _ ⟨hd.1,hd.2.1.le⟩ hn.1.2 hn.2.2.le,?_⟩
      simpa only [mul_one,project,scalarMassRemaining] using
        scalarCharge_exp_le (project r) c (project next) 1 zero_le_one hn.2.1.le
    · rintro i ⟨r,next,h⟩
      obtain ⟨c,hc,charged⟩ := checked r i next h
      simpa only [hc,Option.getD_some] using good i c hc ⟨r,next,charged⟩
  exact ⟨direction x y (fun i c hc started => (witness i c hc started).1),
    direction y x (fun i c hc started => (witness i c hc started).2)⟩

/-- A configured recursive registry with a capped scalar approximate-DP
    root. Each start is charged its selected public map once. Later routed
    submissions use the recursive child frames and do not charge the root
    again. Privacy is derived from the admitted children's strong costs,
    not supplied as a witness for the whole registry. -/
theorem RecursiveBranch.packed_scalarApproxDP {o : PackedOdometer}
    (cfg : RecursiveBranch o I Q A H (Rat × Rat)) [DecidableEq H]
    (budget : Rat × Rat) (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (initial : cfg.initial = (budget.1,1)) (charge : cfg.charge = scalarDPFilterCharge budget.2)
    (key : (packOdometerFilter o cfg.radius cfg.initial cfg.charge
      (approxDPBudgetMap (fun d => o.input.covers d cfg.radius) budget)).input = o.input.kind)
    (checked : let m : o.input.kind.Meas Value := key ▸ (packOdometerFilter o cfg.radius cfg.initial cfg.charge
      (approxDPBudgetMap (fun d => o.input.covers d cfg.radius) budget)).value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (run : RecursiveRegistryRuntime cfg.node)
    (init : RegistryLaunch
      (cfg.startRequest (approxDPBudgetMap (fun d => o.input.covers d cfg.radius) budget) key checked) run.root)
    (builtin : o.input.kind.Builtin)
    (leaves : ∀ i c (x y : ValidInput o.input.domain), (cfg.cost i).approxDPCost = some c →
      (∃ r next, cfg.charge r (cfg.cost i) = some next) →
      MetricSpace.close o.input.domain o.input.metric x.val y.val cfg.radius → (cfg.child i).spec.StrongApproxDP x y c) :
    (packOdometerFilter o cfg.radius cfg.initial cfg.charge
      (approxDPBudgetMap (fun d => o.input.covers d cfg.radius) budget)).ViewRefines o.input cfg.spec
      ((run.execution.protocol none).view) ∧
    ∀ (x : ValidInput o.input.domain) (v : Value), o.input.readMember v = .ok x.val →
      ∃ u, ffiMeasureInvoke (packOdometerFilter o cfg.radius cfg.initial cfg.charge
        (approxDPBudgetMap (fun d => o.input.covers d cfg.radius) budget)) v (init.before x) =
        .ok (.queryable (run.root x).queryable) u ∧ ((run.root x).mutex).atState cfg.node.initial u := by
  apply cfg.packed_view _ key checked run init builtin
  intro d g x y mapped close
  by_cases covered : o.input.covers d cfg.radius = true
  · have eq : (.symmetric {approxDP := some ⟨Numerics.roundUp budget.1,budget.2⟩} : PrivacyGuarantee) = g := by
      simpa [approxDPBudgetMap,covered] using mapped
    subst g
    have near := o.input.covers_sound builtin.1 builtin.2 d cfg.radius covered x.val y.val close
    apply Protocol.StrongApproxDP.transcriptPrivate _ x y budget valid.1
    unfold RecursiveBranch.spec
    rw [initial,charge]
    apply scalarMassBranchStrong _ x y _ budget valid
    intro i c hc ⟨r,next,started⟩
    apply leaves i c x y hc _ near
    exact ⟨r,next,by simpa only [charge,scalarDPFilterCharge,hc,Option.bind_some] using started⟩
  · simp [approxDPBudgetMap,covered] at mapped

theorem fixedDPStart_observationSound {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (builtin : o.input.kind.Builtin) (checked :
      o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ()) :
    (fixedDPStart o d slots checked).ObservationSound (BudgetChildMode.fixed slots fixedDPCharge) d :=
  .ofPolicy rfl (.fixed _ _) (fixedDPStart_map_eq o d slots checked)
    (o.input.fixedDPPolicy d slots valid builtin)

/-- Fixed scalar allocations on a built-in space. Only the checked
    one-shot requests in the serial catalogue are covered by this view. -/
theorem FixedBudgetRuntime.packed_approxDP {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (run : FixedBudgetRuntime o d fixedDPCharge) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) (builtin : o.input.kind.Builtin)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ()) :
    (fixedDPStart o d slots checked).packed.ViewRefines o.input
      ((BudgetChildMode.fixed slots fixedDPCharge).protocol id) (run.protocol slots |>.view) :=
  ⟨_,builtin,(fixedDPStart_observationSound slots valid builtin checked).protocolMap
    (fixedDPStart_inputSpace o d slots checked),run.view_eq slots⟩

/-- The scalar filter's constructor-level mathematical guarantee is
    independent of how the live cell and its source are implemented. -/
theorem scalarDPFilterStart_observationSound {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (budget : Rat × Rat) (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (builtin : o.input.kind.Builtin) (checked :
      o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ()) :
    (scalarDPFilterStart o d budget checked).ObservationSound
      (BudgetChildMode.filter o (budget.1,1) (scalarDPFilterCharge budget.2)) d :=
  .ofPolicy rfl (.filter _ _) (packOdometerFilter_map o d (budget.1,1) (scalarDPFilterCharge budget.2)
    (approxDPBudgetMap (fun e => o.input.covers e d) budget) (scalarDPFilterStart o d budget checked).key)
    (o.input.scalarDPPolicy d budget valid builtin)

/-- The scalar capped filter, with the native product-of-good-mass state.
    The read-only ledger is not part of this view; report-aware registry
    observations continue to use the corresponding replay theorems. -/
theorem SerialOdometerRuntime.packed_approxDP {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (budget : Rat × Rat) (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (run : SerialOdometerRuntime o (· d) (scalarDPFilterCharge budget.2)) (builtin : o.input.kind.Builtin)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ()) :
    (scalarDPFilterStart o d budget checked).packed.ViewRefines o.input
      ((BudgetChildMode.filter o (budget.1,1) (scalarDPFilterCharge budget.2)).protocol id)
      (run.protocol (budget.1,1) |>.view) :=
  ⟨_,builtin,(scalarDPFilterStart_observationSound budget valid builtin checked).protocolMap
    (scalarDPFilterStart_inputSpace o d budget checked),run.view_eq (budget.1,1)⟩

/-- Checked deterministic preprocessing calls the child's executable
    release on the transformed input. It preserves the entire result,
    including the return world on success or failure, and composes the
    partial privacy map with the verified stability map. No child
    privacy or observation equivalence is a premise. -/
theorem Packed.thenMeasurement_start (p : Packed) (q r : PackedMeasurement)
    (cert : p.certified) (made : p.thenMeasurement q = .ok r) (builtin : q.input.Builtin) :
    ∃ (f : ValidInput p.inputSpace.domain → ValidInput q.inputSpace.domain)
      (stability : Metric.Distance p.input.M → Metric.Distance q.input.M)
      (space : r.inputSpace = p.inputSpace),
      (∀ d, (r.onSpace p.inputSpace space).map d = q.value.map (stability d)) ∧
      (∀ (x y : ValidInput p.inputSpace.domain) (d : Metric.Distance p.input.M),
        @MetricSpace.close p.input.D p.input.M p.input.domainInst p.input.metricInst p.input.spaceInst
          p.value.inputDomain p.value.inputMetric x.val y.val d →
        @MetricSpace.close q.input.D q.input.M q.input.domainInst q.input.metricInst q.input.spaceInst
          q.value.inputDomain q.value.inputMetric (f x).val (f y).val (stability d)) ∧
      ∀ (x : ValidInput p.inputSpace.domain) v w,
        p.inputSpace.readMember v = .ok x.val → q.inputSpace.readMember w = .ok (f x).val →
        ffiMeasureInvoke r v = ffiMeasureInvoke q w := by
  obtain ⟨t,space,di,mi,doo,mo,eval,map⟩ := p.thenMeasurement_execution q r builtin cert made
  let f (x : ValidInput p.inputSpace.domain) : ValidInput q.inputSpace.domain :=
    ⟨t.eval x.val,show Domain.member q.value.inputDomain (t.eval x.val) from
      doo ▸ t.valid x.val (di.symm ▸ (show Domain.member p.value.inputDomain x.val from x.property))⟩
  have stable (x y : ValidInput p.inputSpace.domain) (d : Metric.Distance p.input.M)
      (close : @MetricSpace.close p.input.D p.input.M p.input.domainInst p.input.metricInst p.input.spaceInst
        p.value.inputDomain p.value.inputMetric x.val y.val d) :
      @MetricSpace.close q.input.D q.input.M q.input.domainInst q.input.metricInst q.input.spaceInst
        q.value.inputDomain q.value.inputMetric (f x).val (f y).val (t.map d) := by
    have hx : Domain.member p.value.inputDomain x.val := x.property
    have hy : Domain.member p.value.inputDomain y.val := y.property
    have related := t.stable x.val y.val d (di.symm ▸ hx) (di.symm ▸ hy) (by
      rw [di,mi]
      exact close)
    rw [doo,mo] at related
    exact related
  refine ⟨f,t.map,space,map,stable,?_⟩
  intro x v w hx hy
  have key : r.input = p.input := congrArg PackedSpace.kind space
  have hr := readMember_rekey _ _ space key v x.val hx
  unfold ffiMeasureInvoke PackedMeasurement.invoke
  simp only [hr,hy]
  have hEval : (key ▸ r.value : p.input.Meas Value).eval x.val = q.value.eval (t.eval x.val) := eval x.val
  have he := (eval_rekey key r.value x.val).symm.trans hEval
  change EIO.adapt Error.code (runRelease (r.value.eval (show Domain.Carrier r.input.D from key.symm ▸ x.val))) =
    EIO.adapt Error.code (runRelease (q.value.eval (t.eval x.val)))
  exact congrArg (fun rel => EIO.adapt Error.code (runRelease rel)) he

private theorem rosterPrivacy_contramap {p : Protocol X Q A} {x y : Y} {g : PrivacyGuarantee}
    (f : Y → X) (h : RosterLeafPrivacy p (f x) (f y) g) : RosterLeafPrivacy (p.contramap f) x y g := by
  refine ⟨fun a n => by simpa only [Protocol.contramap_view] using h.views a n,?_,?_,?_⟩
  · intro rev b e field decoded pos lt
    cases rev
    · simpa [Protocol.StrongMixture,Protocol.contramap_view] using h.approxDP false b e field decoded pos lt
    · simpa [Protocol.StrongMixture,Protocol.contramap_view] using h.approxDP true b e field decoded pos lt
  · intro rev b field pos lt
    cases rev
    · simpa [Protocol.StrongMixture,Protocol.contramap_view] using h.renyi false b field pos lt
    · simpa [Protocol.StrongMixture,Protocol.contramap_view] using h.renyi true b field pos lt
  · intro rev b field pos lt
    cases rev
    · simpa [Protocol.StrongMixture,Protocol.contramap_view] using h.zcdp false b field pos lt
    · simpa [Protocol.StrongMixture,Protocol.contramap_view] using h.zcdp true b field pos lt

/-- The certified ordinary constructor supplies the reusable roster bound
    for the very same sampler used by its native observation theorem. -/
theorem PackedMeasurement.oneShot_rosterView (p : PackedMeasurement) (cert : p.certified) (Q : Type)
    (value : ValidInput p.inputSpace.domain → Value)
    (session : ValidInput p.inputSpace.domain → Entropy.Session)
    (decoded : ∀ x, p.inputSpace.readMember (value x) = .ok x.val)
    (source : ∀ x, ∀ᵐ ω ∂Entropy.iid, let s := session x
      Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω)) :
    ∃ (m : p.input.SamplerMeas Value) (hm : p.input.MeasurementRefines p.value m),
      let f : ValidInput p.inputSpace.domain → ValidInput m.inputDomain := fun x =>
        ⟨x.val,hm.domain ▸ (show Domain.member p.value.inputDomain x.val from x.property)⟩
      let spec := (m.reveal Q).protocol.contramap f
      p.RosterMapSound p.inputSpace rfl spec ∧
      p.ViewRefines p.inputSpace spec
        (fun x analyst n => (nativeReleaseLaw p (value x) (session x)).push fun a => revealTrace a analyst n []) := by
  obtain ⟨m,hm,view⟩ := p.oneShot_view cert Q value session decoded source
  refine ⟨m,hm,?_,view⟩
  intro d g x y mapped close
  change p.value.map d = .ok g at mapped
  have mapEq : m.map d = g := Except.ok.inj ((hm.map d).symm.trans mapped)
  have related : @MetricSpace.close p.input.D p.input.M p.input.domainInst p.input.metricInst
      p.input.spaceInst m.inputDomain m.inputMetric x.val y.val d := by
    rw [← hm.domain,← hm.metric]
    exact close
  rw [← mapEq]
  exact rosterPrivacy_contramap _ (m.reveal_rosterLeafPrivacy Q _ _ d related)

#print axioms PackedMeasurement.oneShot_rosterView

/-- Checked `thenMeasurement` preserves accountant eligibility as well
    as the exact invocation and map. This reuses the existing executable
    equality; no native refinement or observation is postulated here. -/
theorem Packed.thenMeasurement_rosterMap (p : Packed) (q r : PackedMeasurement)
    (cert : p.certified) (made : p.thenMeasurement q = .ok r) (builtin : q.input.Builtin)
    {spec : Protocol (ValidInput q.inputSpace.domain) Q A}
    (child : q.RosterMapSound q.inputSpace rfl spec) :
    ∃ (f : ValidInput p.inputSpace.domain → ValidInput q.inputSpace.domain) (space : r.inputSpace = p.inputSpace),
      r.RosterMapSound p.inputSpace space (spec.contramap f) ∧
      ∀ (x : ValidInput p.inputSpace.domain) v w,
        p.inputSpace.readMember v = .ok x.val → q.inputSpace.readMember w = .ok (f x).val →
        ffiMeasureInvoke r v = ffiMeasureInvoke q w := by
  obtain ⟨f,stability,space,map,stable,start⟩ := p.thenMeasurement_start q r cert made builtin
  refine ⟨f,space,?_,start⟩
  intro d g x y claim close
  rw [map] at claim
  exact rosterPrivacy_contramap f (child (stability d) g (f x) (f y) claim (stable x y d close))

#print axioms Packed.thenMeasurement_rosterMap

/-- Preprocess a child observation without altering its adaptive
    continuation, partial map or return world. -/
theorem Packed.thenMeasurement_view (p : Packed) (q r : PackedMeasurement)
    (cert : p.certified) (made : p.thenMeasurement q = .ok r)
    {spec : Protocol (ValidInput q.inputSpace.domain) Q A} {observe}
    (child : q.ViewRefines q.inputSpace spec observe) :
    ∃ (f : ValidInput p.inputSpace.domain → ValidInput q.inputSpace.domain)
      (stability : Metric.Distance p.input.M → Metric.Distance q.input.M)
      (space : r.inputSpace = p.inputSpace),
      r.ViewRefines p.inputSpace (spec.contramap f) (fun x => observe (f x)) ∧
      (∀ d, (r.onSpace p.inputSpace space).map d = q.value.map (stability d)) ∧
      (∀ (x y : ValidInput p.inputSpace.domain) (d : Metric.Distance p.input.M),
        @MetricSpace.close p.input.D p.input.M p.input.domainInst p.input.metricInst p.input.spaceInst
          p.value.inputDomain p.value.inputMetric x.val y.val d →
        @MetricSpace.close q.input.D q.input.M q.input.domainInst q.input.metricInst q.input.spaceInst
          q.value.inputDomain q.value.inputMetric (f x).val (f y).val (stability d)) ∧
      ∀ (x : ValidInput p.inputSpace.domain) v w (before after : Void IO.RealWorld) a,
        p.inputSpace.readMember v = .ok x.val → q.inputSpace.readMember w = .ok (f x).val →
        (ffiMeasureInvoke r v before = .ok a after ↔ ffiMeasureInvoke q w before = .ok a after) := by
  obtain ⟨f,stability,space,map,stable,start⟩ := p.thenMeasurement_start q r cert made child.builtin
  refine ⟨f,stability,space,⟨space,(p.sound cert).1,?_,?_⟩,map,stable,?_⟩
  · intro d g x y claim close
    rw [map] at claim
    intro analyst n
    simpa only [Protocol.contramap_view] using
      child.private_at (stability d) g (f x) (f y) claim (stable x y d close) analyst n
  · intro x analyst n
    rw [Protocol.contramap_view,child.view_eq]
  · intro x v w before after a hx hy
    rw [start x v w hx hy]

/-- Transport a native observation across a verified preprocessor. The
    experiment takes the invocation to run, rather than a new proof of
    the observation's equality. It can inspect the complete return,
    run the same serial continuation, and integrate on the same streams. -/
theorem Packed.thenMeasurement_nativeObservation (p : Packed) (q r : PackedMeasurement)
    (cert : p.certified) (made : ffiThenMeasurement p q = .ok r) (builtin : q.input.Builtin)
    (observe : ValidInput q.inputSpace.domain → EIO UInt64 Value → Law B)
    (input : ValidInput q.inputSpace.domain → Value)
    (read : ∀ z, q.inputSpace.readMember (input z) = .ok z.val)
    (privateChild : ∀ d g (x y : ValidInput q.inputSpace.domain), q.value.map d = .ok g →
      @MetricSpace.close q.input.D q.input.M q.input.domainInst q.input.metricInst q.input.spaceInst
        q.value.inputDomain q.value.inputMetric x.val y.val d →
      g.Holds (observe x (ffiMeasureInvoke q (input x))) (observe y (ffiMeasureInvoke q (input y)))) :
    ∃ (f : ValidInput p.inputSpace.domain → ValidInput q.inputSpace.domain) (space : r.inputSpace = p.inputSpace),
      ∀ (d : Value) (raw : r.input.distance.denote) (g : PrivacyGuarantee)
        (x y : ValidInput p.inputSpace.domain) (v w : Value),
      d.readDistance r.input = .ok raw → ffiMeasureMap r d = .ok (.mk .guarantee g) →
      @MetricSpace.close p.input.D p.input.M p.input.domainInst p.input.metricInst p.input.spaceInst
        p.value.inputDomain p.value.inputMetric x.val y.val
        (cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) space) (cast r.input.distance_eq.symm raw)) →
      p.inputSpace.readMember v = .ok x.val → p.inputSpace.readMember w = .ok y.val →
      g.Holds (observe (f x) (ffiMeasureInvoke r v)) (observe (f y) (ffiMeasureInvoke r w)) := by
  have built : p.thenMeasurement q = .ok r := by
    unfold ffiThenMeasurement at made
    cases h : p.thenMeasurement q with
    | error e => simp [h,Except.mapError] at made
    | ok a => simpa [h,Except.mapError] using made
  obtain ⟨f,stab,space,map,stable,start⟩ := p.thenMeasurement_start q r cert built builtin
  refine ⟨f,space,?_⟩
  intro d raw g x y v w decoded mapped close vx wy
  have claim := (r.nativeMap_iff p.inputSpace space d raw decoded g).mp mapped
  rw [map] at claim
  rw [start x v _ vx (read (f x)),start y w _ wy (read (f y))]
  exact privateChild _ g (f x) (f y) claim (stable x y _ close)

end OpenDP.Dynamic
