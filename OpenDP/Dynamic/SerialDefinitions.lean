module

public import OpenDP.Dynamic.ObservationDefinitions

@[expose] public section

open MeasureTheory

namespace OpenDP.Dynamic

set_option warningAsError true

local instance serialDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance serialMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance serialSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- Logical request catalogue for a serial interaction with one odometer
    or cap-backed handle. A typed witness is used only in the proof model.
    Requests with malformed descriptors or unavailable public maps are
    outside this catalogue; they are not inferred from private failures. -/
structure SerialRequest (o : PackedOdometer) (prepare : o.ChildMap → Except Error C) where
  packed : PackedMeasurement
  key : packed.input = o.input.kind
  typed : o.input.kind.VerifiedMeas Value
  refines : o.input.kind.MeasurementRefines (key ▸ packed.value) typed
  domain : typed.inputDomain = o.input.domain
  metric : typed.inputMetric = o.input.metric
  checked : let m : o.input.kind.Meas Value := key ▸ packed.value
    o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ()
  cost : C
  prepared : prepare (show o.input.kind.Meas Value from key ▸ packed.value).map = .ok cost

def SerialRequest.publicMap {o : PackedOdometer} {prepare : o.ChildMap → Except Error C}
    (q : SerialRequest o prepare) : o.ChildMap :=
  (show o.input.kind.Meas Value from q.key ▸ q.packed.value).map

def SerialRequest.sampler {o : PackedOdometer} {prepare : o.ChildMap → Except Error C}
    (q : SerialRequest o prepare) (x : ValidInput o.input.domain) : Compact.Sampler Value :=
  q.typed.eval x.val

/-- End-of-call logical state; an in-flight reservation is not an analyst
    scheduling point on this handle. The generation and ledger are retained. -/
abbrev SerialBudgetState (o : PackedOdometer) (R : Type) := Nat × (R × List o.ChildMap)

def serialSlot {o : PackedOdometer} (s : SerialBudgetState o R) : BudgetSlot (R × List o.ChildMap) :=
  ⟨s.1,false,s.2⟩

/-- Runtime coupling for a serial interface. A session for an admitted
    call is fresh ideal entropy conditional on the prior observation and
    current hidden state. The frame fact is about the owned parent cell,
    not the output. No transition or transcript probability is assumed. -/
structure SerialOdometerRuntime (o : PackedOdometer) (prepare : o.ChildMap → Except Error C)
    (charge : R → C → Option R) where
  cell : ValidInput o.input.domain → Std.Mutex (BudgetSlot (R × List o.ChildMap))
  mutex : ∀ x, SerialMutex (cell x)
  before : ValidInput o.input.domain → SerialBudgetState o R → SerialRequest o prepare →
    Entropy.Stream → Void IO.RealWorld
  entropy : ValidInput o.input.domain → SerialBudgetState o R → SerialRequest o prepare → Entropy.Session
  entry : ∀ x s q, ∀ᵐ ω ∂Entropy.iid, (mutex x).atState (serialSlot s) (before x s q ω)
  source : ∀ x s (q : SerialRequest o prepare) next, charge s.2.1 q.cost = some next → ∀ᵐ ω ∂Entropy.iid,
    let e := entropy x s q
    e.before ω = resultWorld (o.reserve prepare charge (cell x) q.publicMap (before x s q ω)) ∧
      Entropy.Opens ω (e.before ω) (e.handle ω) (e.after ω) (e.atOffset ω)
  frame : ∀ x s (q : SerialRequest o prepare) next, charge s.2.1 q.cost = some next → ∀ᵐ ω ∂Entropy.iid,
    let m : o.input.kind.Meas Value := q.key ▸ q.packed.value
    (mutex x).atState ⟨s.1+1,true,(next,m.map::s.2.2)⟩
      (resultWorld (runRelease (m.eval x.val) ((entropy x s q).before ω)))

/-- Call-boundary contract for the actual fixed-budget allocation. `o`
    supplies the common input space and request catalogue; its reporting
    radius and odometer implementation are not used. `before` and
    `entropy` describe a fresh experiment conditional on the history
    and hidden state, not a source reused across calls. -/
structure FixedBudgetRuntime (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (charge : R → PrivacyGuarantee → Option R) where
  cell : ValidInput o.input.domain → Std.Mutex (BudgetSlot R)
  mutex : ∀ x, SerialMutex (cell x)
  before : ValidInput o.input.domain → Nat × R → SerialRequest o (· d) → Entropy.Stream → Void IO.RealWorld
  entropy : ValidInput o.input.domain → Nat × R → SerialRequest o (· d) → Entropy.Session
  entry : ∀ x s q, ∀ᵐ ω ∂Entropy.iid, (mutex x).atState ⟨s.1,false,s.2⟩ (before x s q ω)
  source : ∀ x s (q : SerialRequest o (· d)) next, charge s.2 q.cost = some next → ∀ᵐ ω ∂Entropy.iid,
    let e := entropy x s q
    e.before ω = (reserveBudgetQuery (cell x) charge q.cost (before x s q ω)).state ∧
      Entropy.Opens ω (e.before ω) (e.handle ω) (e.after ω) (e.atOffset ω)
  frame : ∀ x s (q : SerialRequest o (· d)) next, charge s.2 q.cost = some next → ∀ᵐ ω ∂Entropy.iid,
    let m : o.input.kind.Meas Value := q.key ▸ q.packed.value
    (mutex x).atState ⟨s.1+1,true,next⟩ (resultWorld (runRelease (m.eval x.val) ((entropy x s q).before ω)))

end OpenDP.Dynamic
