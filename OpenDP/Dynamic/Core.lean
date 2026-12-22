module

public import OpenDP.Dynamic.Definitions
public import OpenDP.ScalarFilterPrivacy
import all OpenDP.Dynamic.Definitions
import all OpenDP.Dynamic.Release
public import OpenDP.Measurements.PoissonFloatArray
import OpenDP.Measurements.PrivateCandidateConstructors
import Init.Internal.Order.MonadTail
import all Init.System.IO
import all Init.System.ST
import all Init.Control.State

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

open FloatLib.Floats.Formats.BinaryInterchange

private theorem eioAdapt_success (f : E → F) (r : EIO E A) (w u : Void IO.RealWorld)
    (a : A) (he : EIO.adapt f r w = .ok a u) : r w = .ok a u := by
  unfold EIO.adapt at he
  cases hr : r w with
  | error e v =>
    rw [hr] at he
    contradiction
  | ok b v =>
    rw [hr] at he
    change EST.Out.ok b v = EST.Out.ok a u at he
    cases he
    rfl

private theorem eioThrow_apply (e : E) (w : Void IO.RealWorld) :
    (throw e : EIO E A) w = .error e w := rfl

private theorem eioFinally_apply (r : EIO E A) (f : Option A → EIO E B)
    (w : Void IO.RealWorld) :
    (tryFinally' r f) w = (match r w with
      | .ok a v => match f (some a) v with
        | .ok b u => .ok (a,b) u
        | .error e u => .error e u
      | .error e v => match f none v with
        | .ok _ u => .error e u
        | .error e' u => .error e' u) := by
  change (@MonadFinally.tryFinally' (EST E IO.RealWorld) instMonadFinallyEST A B r f) w = _
  simp only [MonadFinally.tryFinally']
  cases h : r w with
  | ok a v => cases hf : f (some a) v <;> simp_all
  | error e v => cases hf : f none v <;> simp_all

private theorem baseIOBind_apply (r : BaseIO A) (f : A → BaseIO B) (w : Void IO.RealWorld) :
    (r >>= f) w = (match r w with | .mk a v => f a v) := by
  change ST.bind r f w = _
  unfold ST.bind
  cases r w
  rfl

/-- The actual native reservation first snapshots the slot, prepares its
    charge outside the mutex, and then conditionally commits it. A finalizer
    is tied to the committed generation. -/
theorem reserveBudgetQuery_apply (state : Std.Mutex (BudgetSlot R))
    (charge : R → C → Option R) (g : C) (w : Void IO.RealWorld) :
    reserveBudgetQuery state charge g w =
      (match mutexSnapshot state id w with
        | .mk snapshot v =>
          match snapshot.ready.bind (charge · g) with
          | none => .mk none v
          | some next =>
            match mutexTransition state (fun slot => commitBudgetSlot slot snapshot.generation next) v with
            | .mk token s => .mk (token.map fun ticket =>
                mutexTransition state (fun slot => (finishBudgetSlot slot ticket,()))) s) := by
  unfold reserveBudgetQuery reserveBudgetQueryWith
  rw [baseIOBind_apply]
  cases mutexSnapshot state id w with
  | mk snapshot v =>
    dsimp only
    cases hn : snapshot.ready.bind (charge · g) with
    | none => rfl
    | some next =>
      change ((mutexTransition state (fun slot => commitBudgetSlot slot snapshot.generation next)) >>=
        fun token => pure (token.map fun ticket =>
          mutexTransition state (fun slot => (finishBudgetSlot slot ticket,())))) v = _
      rw [baseIOBind_apply]
      cases hc : mutexTransition state (fun slot => commitBudgetSlot slot snapshot.generation next) v
      simp only [hc]
      rfl

/-- An authorized release identifies the actual snapshot, charge, commit
    and finalizer actions. The runtime must supply the mutex semantics of
    these actions; this equation does not postulate a model of RealWorld. -/
theorem reserveBudgetQuery_authorized (state : Std.Mutex (BudgetSlot R))
    (charge : R → C → Option R) (g : C) (w u : Void IO.RealWorld) (finish : BaseIO Unit)
    (he : reserveBudgetQuery state charge g w = .mk (some finish) u) :
    ∃ snapshot v next ticket,
      mutexSnapshot state id w = .mk snapshot v ∧
      snapshot.ready.bind (charge · g) = some next ∧
      mutexTransition state (fun slot => commitBudgetSlot slot snapshot.generation next) v =
        .mk (some ticket) u ∧
      finish = mutexTransition state (fun slot => (finishBudgetSlot slot ticket,())) := by
  rw [reserveBudgetQuery_apply] at he
  cases hs : mutexSnapshot state id w with
  | mk snapshot v =>
    simp only [hs] at he
    cases hn : snapshot.ready.bind (charge · g) with
    | none => simp [hn] at he
    | some next =>
      simp only [hn] at he
      cases hc : mutexTransition state (fun slot => commitBudgetSlot slot snapshot.generation next) v with
      | mk token s =>
        simp only [hc] at he
        cases token with
        | none => simp at he
        | some ticket =>
          injection he with hf hu
          cases hu
          cases hf
          exact ⟨snapshot,v,next,ticket,rfl,hn,hc,rfl⟩

/-- The native reservation driver skips the release on failed admission and
    finalizes an admitted reservation even when the release fails. A
    finalizer error takes precedence over a release error. -/
theorem runReservedQuery_apply (reserve : EIO E (Option F)) (finish : F → EIO E Unit)
    (release : Unit → EIO E A) (w : Void IO.RealWorld) :
    runReservedQuery reserve finish release w = (match reserve w with
      | .error e s => .error e s
      | .ok none s => .ok none s
      | .ok (some t) s => match release () s with
        | .ok a v => match finish t v with
          | .ok _ u => .ok (some a) u
          | .error e u => .error e u
        | .error e v => match finish t v with
          | .ok _ u => .error e u
          | .error e' u => .error e' u) := by
  unfold runReservedQuery
  rw [eioBind_apply]
  cases reserve w with
  | error e s => rfl
  | ok token s =>
    cases token with
    | none => rfl
    | some t =>
      change ((tryFinally' (release ()) (fun _ => finish t) >>= fun a => pure (some a.1)) :
        EIO E (Option A)) s = _
      rw [eioBind_apply,eioFinally_apply]
      cases he : release () s with
      | error e v => cases hf : finish t v <;> simp_all
      | ok a v =>
        cases hf : finish t v with
        | error e u => simp_all
        | ok b u => simp_all [eioPure_apply]

private theorem baseIOLift_apply (r : BaseIO A) (w : Void IO.RealWorld) :
    (monadLift r : EIO E A) w = (match r w with | .mk a s => .ok a s) := by
  change BaseIO.toEIO r w = _
  rfl

/-- Operational correspondence of the budget driver, independent of the
    reservation's state representation. The public cost selects the
    reservation and an accepted token is finalized on either release outcome. -/
theorem runBudgetQuery_apply
    (reserve : PrivacyGuarantee → BaseIO (Option (BaseIO Unit)))
    (cost : EIO E PrivacyGuarantee) (release : Unit → EIO E A) (w : Void IO.RealWorld) :
    runBudgetQuery reserve cost release w =
      (match cost w with
        | .error e v => .error e v
        | .ok g v => match reserve g v with
          | .mk none s => .ok none s
          | .mk (some finish) s => match release () s with
            | .ok a t => match finish t with
              | .mk _ u => .ok (some a) u
            | .error e t => match finish t with
              | .mk _ u => .error e u) := by
  unfold runBudgetQuery
  rw [runReservedQuery_apply,eioBind_apply]
  cases hc : cost w with
  | error e v => simp_all
  | ok g v =>
    simp only [baseIOLift_apply]
    cases hm : reserve g v with
    | mk token s =>
      cases token with
      | none => simp_all
      | some finish =>
        cases hr : release () s with
        | error e t =>
          cases hf : finish t
          simp_all
        | ok a t =>
          cases hf : finish t
          simp_all

/-- Successful execution contains a successful reservation, release and
    finalizer, in that order. The accounting transition is separate. -/
theorem runReservedQuery_success (reserve : EIO E (Option F)) (finish : F → EIO E Unit)
    (release : Unit → EIO E A) (w u : Void IO.RealWorld) (a : A)
    (h : runReservedQuery reserve finish release w = .ok (some a) u) :
    ∃ t s v, reserve w = .ok (some t) s ∧
      release () s = .ok a v ∧ finish t v = .ok () u := by
  rw [runReservedQuery_apply] at h
  cases hr : reserve w with
  | error e s =>
    rw [hr] at h
    contradiction
  | ok token s =>
    rw [hr] at h
    cases token with
    | none => cases h
    | some t =>
      cases he : release () s with
      | error e v =>
        simp only [he] at h
        cases hf : finish t v <;> simp only [hf] at h <;> cases h
      | ok b v =>
        simp only [he] at h
        cases hf : finish t v with
        | error e z =>
          simp only [hf] at h
          cases h
        | ok c z =>
          cases c
          simp only [hf] at h
          cases h
          exact ⟨t,s,v,rfl,he,hf⟩

/-- The type indices carry the selected instances, including when a
    concrete space key is only known at runtime. Keep this dispatch local. -/
local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- Logical input identity; this proposition does not expose the data
    through an executable projection. -/
@[no_expose] def PackedQueryable.Stores (q : PackedQueryable)
    (x : Domain.Carrier q.input.kind.D) : Prop :=
  q.data = x

theorem PackedQueryable.stored_member (q : PackedQueryable)
    (x : Domain.Carrier q.input.kind.D) (hx : q.Stores x) :
    Domain.member q.input.domain x := by
  change q.data = x at hx
  exact hx ▸ q.valid

theorem PackedQueryable.exists_stored (q : PackedQueryable) :
    ∃ x, q.Stores x ∧ Domain.member q.input.domain x :=
  ⟨q.data,rfl,q.valid⟩

def Value.read (v : Value) (c : Code) : Except Error c.denote :=
  match v.as c with
  | some x => .ok x
  | none => .error .type

/-- Successful decoding identifies the complete tagged value, not just its ABI tag. -/
theorem Value.read_sound (v : Value) (c : Code) (x : c.denote)
    (h : v.read c = .ok x) : v = .mk c x := by
  cases v with
  | mk k y =>
    by_cases hk : k = c
    · subst k
      have he : y = x := by simpa [Value.read, Value.as] using h
      subst x
      rfl
    · simp [Value.read, Value.as, hk] at h
  | _ => simp [Value.read, Value.as] at h

def Value.pair (a b : Value) : Value :=
  match a,b with
  | .mk ca x,.mk cb y => .mk (.pair ca cb) (x,y)
  | _,_ => .product a b

def Value.first : Value → Option Value
  | .mk (.pair a _) (x, _) => some (.mk a x)
  | .mk (.partition _) (n,_,_) => some (.mk .nat n)
  | .product a _ => some a
  | _ => none

def Value.second : Value → Option Value
  | .mk (.pair _ b) (_, y) => some (.mk b y)
  | .mk (.partition q) (_,x,y) => some (.mk (.pair q q) (x,y))
  | .product _ b => some b
  | _ => none

-- Non-Code values have their own stable interchange tags.
/-- Runtime-local opaque objects are never interpreted by Lean. The
    runtime discriminator prevents cross-language token interpretation. -/
@[no_expose, export odp_lean_host_object]
def ffiHostObject (runtime : UInt8) (reference : HostReference) : Value :=
  .mk .host (runtime,reference)

@[no_expose, export odp_lean_host_token]
def ffiHostToken (v : Value) (runtime : UInt8) : Option UInt64 := do
  let (owner,reference) ← v.as .host
  if owner = runtime then some (reference ()) else none

def Value.listTag : UInt64 := 14
def Value.queryableTag : UInt64 := 15
def Value.optionalTag : UInt64 := 23

def Value.tag : Value → UInt64
  | .mk c _ => c.tag
  | .product _ _ => (Code.pair .nat .nat).tag
  | .list _ => Value.listTag
  | .queryable _ => Value.queryableTag
  | .odometer _ => 16
  | .realizedLoss _ => 17
  | .optional _ => Value.optionalTag

/-- The canonical compatibility proposition determines whether a domain
    and metric may be combined. -/
def SpaceKey.compatibleDecidable (k : SpaceKey) (d : k.D) (m : k.M) :
    Decidable (MetricSpace.compatible d m) := by
  rcases k with ⟨dk,mk⟩
  cases dk <;> cases mk <;>
    first
    | exact isTrue True.intro
    | exact isFalse (fun h => h)
    | change Decidable (_ = false)
      infer_instance
    | change Decidable (0 < (_ : Nat))
      infer_instance
    | change Decidable (0 < (_ : Nat) ∧ _ = false)
      infer_instance

@[no_expose] def checkedSpace (k : SpaceKey) (d : k.D) (m : k.M) : Option PackedSpace :=
  letI := k.compatibleDecidable d m
  if h : @MetricSpace.compatible k.D k.M k.domainInst k.metricInst k.spaceInst d m then
    some ⟨k,d,m,h⟩
  else none

def makeSpace (dk : DomainKey) (d : dk.spec.D) (selector : UInt8) : Option PackedSpace := do
  let mk ← MetricKey.ofSelector selector
  let m ← mk.spec.value
  checkedSpace ⟨dk,mk⟩ d m

@[export odp_lean_space_new]
def ffiSpaceNew (d : PackedDomain) (metric : UInt8) : Option PackedSpace :=
  makeSpace d.kind d.domain metric

@[export odp_lean_domain_carrier_tag]
def ffiDomainCarrierTag (d : PackedDomain) : Option UInt64 := some d.kind.spec.code.tag

@[export odp_lean_domain_member]
def ffiDomainMember (d : PackedDomain) (v : Value) : Option UInt64 := do
  let raw ← v.as d.kind.spec.code
  return if d.kind.accepts d.domain (cast d.kind.spec.carrier_eq.symm raw) then 1 else 0

def PackedDomain.info (d : PackedDomain) : DomainInfo := d.kind.spec.info d.domain

@[export odp_lean_domain_lower]
def ffiDomainLower (d : PackedDomain) : Option Value := d.info.lower.map (fun x => .mk x.1 x.2)

@[export odp_lean_domain_upper]
def ffiDomainUpper (d : PackedDomain) : Option Value := d.info.upper.map (fun x => .mk x.1 x.2)

@[export odp_lean_domain_integer_width]
def ffiDomainIntegerWidth (d : PackedDomain) : Option UInt64 := some d.info.integerWidth

@[export odp_lean_domain_nan]
def ffiDomainNan (d : PackedDomain) : Option UInt64 := some (if d.info.nan then 1 else 0)

def PackedSpace.info (s : PackedSpace) : DomainInfo := s.kind.domain.spec.info s.domain

@[export odp_lean_space_domain]
def ffiSpaceDomain (s : PackedSpace) : PackedDomain := ⟨s.kind.domain,s.domain⟩

@[export odp_lean_space_member]
def ffiSpaceMember (s : PackedSpace) (v : Value) : Option UInt64 := do
  ffiDomainMember ⟨s.kind.domain,s.domain⟩ v

@[export odp_lean_space_carrier_tag]
def ffiSpaceCarrierTag (s : PackedSpace) : Option UInt64 := some s.kind.code.tag

@[export odp_lean_space_distance_tag]
def ffiSpaceDistanceTag (s : PackedSpace) : Option UInt64 := some s.kind.distance.tag

@[export odp_lean_space_metric_tag]
def ffiSpaceMetricTag (s : PackedSpace) : Option UInt64 := some s.kind.metric.spec.tag

@[export odp_lean_space_lower]
def ffiSpaceLower (s : PackedSpace) : Option Value := s.info.lower.map (fun x => .mk x.1 x.2)

@[export odp_lean_space_upper]
def ffiSpaceUpper (s : PackedSpace) : Option Value := s.info.upper.map (fun x => .mk x.1 x.2)

@[export odp_lean_space_size]
def ffiSpaceSize (s : PackedSpace) : Option Value :=
  s.info.size.map (fun n => (.mk .nat n))

@[export odp_lean_space_integer_width]
def ffiSpaceIntegerWidth (s : PackedSpace) : Option UInt64 := some s.info.integerWidth

@[export odp_lean_space_nan]
def ffiSpaceNan (s : PackedSpace) : Option UInt64 := some (if s.info.nan then 1 else 0)

def PackedSpace.identity (s : PackedSpace) : s.kind.PureTrans s.kind :=
  OpenDP.identity s.domain s.metric s.compatible

def PackedSpace.same (s t : PackedSpace) : Bool :=
  if h : s.kind = t.kind then
    t.kind.sameDomain (h ▸ s.domain) t.domain &&
      t.kind.sameMetric (h ▸ s.metric) t.metric
  else false

/-- Host descriptor checks compare identity, not mathematical equality. -/
private theorem lowerTransformation_rekey (i : SpaceKey) {k l : SpaceKey} (h : k = l)
    (t : i.PureTrans k) (p : Prop) : (show i.Trans l from h ▸ lowerTransformation i k t p) =
      lowerTransformation i l (h ▸ t) p := by cases h; rfl

@[no_expose] def packTransformation (i o : SpaceKey) (t : i.PureTrans o)
    (momentViews : Option Value := none)
    (rowMomentTerms : Option ((d : MomentFieldDomain) ×
    Array (MomentCoordinate (MomentFieldIndex d)) × Std.HashMap (List Nat) (List (Nat × Rat))) :=
      none) : Packed :=
  ⟨i,o,lowerTransformation i o t,momentViews,rowMomentTerms,i.Builtin ∧ o.Builtin,
    fun h => ⟨h.1,h.2,t,True,rfl⟩⟩

@[no_expose] def Packed.withMomentViews (p : Packed) (views : Value) : Packed :=
  { p with momentViews := some views }

@[no_expose] def Packed.withRowMomentTerms (p source : Packed) : Packed :=
  { p with rowMomentTerms := source.rowMomentTerms }

theorem packTransformation_certified (i o : SpaceKey) (t : i.PureTrans o)
    (hi : i.Builtin) (ho : o.Builtin) : (packTransformation i o t).certified := ⟨hi,ho⟩

def SpaceKey.mismatch (a b : SpaceKey) : Error :=
  if a.domain = b.domain then .metricMismatch else .domainMismatch

/-- After the type keys have matched, check the actual descriptors.
    Foreign descriptors are compared by identity, not by a proof of equality. -/
@[no_expose] def SpaceKey.checkDescriptors (k : SpaceKey) (d₁ d₂ : k.D) (m₁ m₂ : k.M) :
    Except Error Unit :=
  if !k.sameDomain d₁ d₂ then .error .domainMismatch
  else if !k.sameMetric m₁ m₂ then .error .metricMismatch
  else .ok ()

/-- The actual dynamic compatibility check establishes typed descriptor
    equality for built-ins, without adding a second executable check. -/
theorem SpaceKey.checkDescriptors_sound (k : SpaceKey)
    (hd : k.domain ≠ .host) (hm : k.metric ≠ .host)
    (d₁ d₂ : k.D) (m₁ m₂ : k.M)
    (h : k.checkDescriptors d₁ d₂ m₁ m₂ = .ok ()) :
    d₁ = d₂ ∧ m₁ = m₂ := by
  cases hD : k.sameDomain d₁ d₂ <;> cases hM : k.sameMetric m₁ m₂ <;>
    simp [SpaceKey.checkDescriptors,hD,hM] at h
  exact ⟨k.sameDomain_sound hd d₁ d₂ hD,k.sameMetric_sound hm m₁ m₂ hM⟩

/-- Built-in checks establish descriptor equality; host token identity does
    not by itself establish equality of the typed descriptor callbacks. -/
def SpaceKey.DescriptorAgreement (k : SpaceKey) (d e : k.D) (m n : k.M) : Prop :=
  ¬ k.Builtin → d = e ∧ m = n

theorem SpaceKey.DescriptorAgreement.ofBuiltin {k : SpaceKey} {d e : k.D} {m n : k.M}
    (h : k.Builtin) : k.DescriptorAgreement d e m n := fun hn => (hn h).elim

private theorem checkDescriptors_eq {k : SpaceKey} {d e : k.D} {m n : k.M}
    (h : k.checkDescriptors d e m n = .ok ()) (he : k.DescriptorAgreement d e m n) :
    d = e ∧ m = n := by
  classical
  by_cases hk : k.Builtin
  · exact k.checkDescriptors_sound hk.1 hk.2 _ _ _ _ h
  · exact he hk

private theorem transform_assumptions_rekey {i k l : SpaceKey} (h : k = l) (t : i.Trans k) :
    (show i.Trans l from h ▸ t).assumptions = t.assumptions := by cases h; rfl

@[no_expose] def Packed.chain (p q : Packed) : Except Error Packed :=
  if h : p.output = q.input then do
    let f : p.input.Trans q.input := h ▸ p.value
    match hc : q.input.checkDescriptors f.outputDomain q.value.inputDomain f.outputMetric q.value.inputMetric with
    | .error e => .error e
    | .ok () =>
      let premise := f.assumptions ∧ q.assumptions ∧ q.input.DescriptorAgreement
        f.outputDomain q.value.inputDomain f.outputMetric q.value.inputMetric
      let z := f.chainWith q.value premise (fun ⟨hp,hq,he⟩ =>
        ⟨hp,hq,checkDescriptors_eq hc he⟩)
      .ok ⟨p.input,q.output,z,none,none,p.certified ∧ q.certified,by
        intro ⟨hp,hq⟩
        obtain ⟨hi,_,t,pt,ht⟩ := p.sound hp
        obtain ⟨hk,ho,u,pu,hu⟩ := q.sound hq
        have ht' : f = lowerTransformation p.input q.input (h ▸ t) pt :=
          (congrArg (fun a : p.input.Trans p.output => (show p.input.Trans q.input from h ▸ a)) ht).trans
            (lowerTransformation_rekey p.input h t pt)
        rw [ht',hu] at hc
        obtain ⟨hd,hm⟩ := q.input.checkDescriptors_sound hk.1 hk.2 _ _ _ _ hc
        refine ⟨hi,ho,chainCompatible (h ▸ t) u hd hm,premise,?_⟩
        dsimp only [z, Transformation.chainWith, lowerTransformation, Transformation.ofChecked, chainCompatible]
        congr 1 <;> simp only [congrArg Transformation.inputDomain ht',
          congrArg Transformation.inputMetric ht', congrArg Transformation.outputDomain hu,
          congrArg Transformation.outputMetric hu, congrArg Transformation.eval ht',
          congrArg Transformation.map ht', congrArg Transformation.eval hu, congrArg Transformation.map hu] <;> rfl⟩
  else .error (p.output.mismatch q.input)

theorem Packed.chain_certified (p q r : Packed) (hr : p.chain q = .ok r) :
    r.certified ↔ p.certified ∧ q.certified := by
  unfold Packed.chain at hr
  split at hr <;> try contradiction
  dsimp only at hr
  split at hr <;> cases hr
  rfl

def PackedSpace.readMember (s : PackedSpace) (v : Value) : Except Error (Domain.Carrier s.kind.D) :=
  match v.read s.kind.code with
  | .error e => .error e
  | .ok raw =>
    let x := cast s.kind.carrier_eq.symm raw
    if s.kind.accepts s.domain x then .ok x else .error .failedFunction

/-- The actual boundary check establishes typed membership and the input representation. -/
theorem PackedSpace.readMember_sound (s : PackedSpace) (v : Value)
    (x : Domain.Carrier s.kind.D) (h : s.readMember v = .ok x) :
    (∃ raw : s.kind.code.denote, v = .mk s.kind.code raw ∧
      x = cast s.kind.carrier_eq.symm raw) ∧ Domain.member s.domain x := by
  cases hr : v.read s.kind.code with
  | error e => simp [PackedSpace.readMember, hr] at h
  | ok raw =>
    cases ha : s.kind.accepts s.domain (cast s.kind.carrier_eq.symm raw) with
    | false => simp [PackedSpace.readMember, hr, ha] at h
    | true =>
      have hx : cast s.kind.carrier_eq.symm raw = x := by
        simpa [PackedSpace.readMember, hr, ha] using h
      exact ⟨⟨raw, Value.read_sound v _ raw hr, hx.symm⟩,
        hx ▸ s.kind.accepts_sound s.domain _ ha⟩

/-- Encoding a member of the typed domain cannot introduce a native input
    rejection. The membership decision is the one used by the proof. -/
theorem PackedSpace.readMember_encoded (s : PackedSpace) (x : Domain.Carrier s.kind.D)
    (hx : Domain.member s.domain x) :
    s.readMember (.mk s.kind.code (cast s.kind.carrier_eq x)) = .ok x := by
  have ha : s.kind.accepts s.domain x = true :=
    @decide_eq_true _ (s.kind.domain.spec.memberDecidable s.domain x) hx
  have hr : (Value.mk s.kind.code (cast s.kind.carrier_eq x)).read s.kind.code =
      .ok (cast s.kind.carrier_eq x) := by
    simp [Value.read,Value.as]
  unfold PackedSpace.readMember
  rw [hr]
  change (if s.kind.accepts s.domain
      (cast s.kind.carrier_eq.symm (cast s.kind.carrier_eq x)) then
      Except.ok (cast s.kind.carrier_eq.symm (cast s.kind.carrier_eq x))
    else Except.error Error.failedFunction) = Except.ok x
  simp [ha]

theorem Packed.chain_assumptions (p q r : Packed) (hr : p.chain q = .ok r)
    (hk : q.input.Builtin) : r.assumptions ↔ p.assumptions ∧ q.assumptions := by
  unfold Packed.chain at hr
  split at hr <;> try contradiction
  rename_i key
  dsimp only at hr
  split at hr <;> cases hr
  have he := transform_assumptions_rekey key p.value
  exact ⟨fun ⟨hp,hq,_⟩ => ⟨Eq.mp he hp,hq⟩,
    fun ⟨hp,hq⟩ => ⟨Eq.mpr he hp,hq,SpaceKey.DescriptorAgreement.ofBuiltin hk⟩⟩

def Packed.inputSpace (p : Packed) : PackedSpace :=
  ⟨p.input,p.value.inputDomain,p.value.inputMetric,p.value.inputCompatible⟩

def Packed.outputSpace (p : Packed) : PackedSpace :=
  ⟨p.output,p.value.outputDomain,p.value.outputMetric,p.value.outputCompatible⟩

def Packed.invoke (p : Packed) (v : Value) : Except Error Value :=
  match p.inputSpace.readMember v with
  | .error e => .error e
  | .ok x =>
    match p.value.eval x with
    | .error e => .error e
    | .ok y => .ok (.mk p.output.code (cast p.output.carrier_eq y))

/-- A successful invocation of a verified leaf preserves the typed output domain
    and returns the exact tagged result of its typed evaluation. -/
theorem packTransformation_invoke_sound (i o : SpaceKey) (t : i.PureTrans o)
    (v result : Value) (h : (packTransformation i o t).invoke v = .ok result) :
    ∃ x : Domain.Carrier i.D,
      (∃ raw : i.code.denote, v = .mk i.code raw ∧ x = cast i.carrier_eq.symm raw) ∧
      Domain.member t.inputDomain x ∧ Domain.member t.outputDomain (t.eval x) ∧
      result = .mk o.code (cast o.carrier_eq (t.eval x)) := by
  cases hr : (packTransformation i o t).inputSpace.readMember v with
  | error e => simp [Packed.invoke, hr] at h
  | ok x =>
    obtain ⟨hrep, hm⟩ := PackedSpace.readMember_sound _ _ _ hr
    have he : Value.mk o.code (cast o.carrier_eq (t.eval x)) = result := by
      rw [Packed.invoke, hr] at h
      change Except.ok (Value.mk o.code (cast o.carrier_eq (t.eval x))) =
        Except.ok result at h
      exact Except.ok.inj h
    exact ⟨x, hrep, hm, t.valid x hm, he.symm⟩

/-- A valid, encoded input to a verified transformation produces the
    encoded typed output without an application error. The output remains
    in the domain required by subsequent typed computations. -/
theorem packTransformation_invoke (i o : SpaceKey) (t : i.PureTrans o)
    (x : Domain.Carrier i.D) (hx : Domain.member t.inputDomain x) :
    (packTransformation i o t).invoke (.mk i.code (cast i.carrier_eq x)) =
      .ok (.mk o.code (cast o.carrier_eq (t.eval x))) ∧
    Domain.member t.outputDomain (t.eval x) := by
  have hr := PackedSpace.readMember_encoded (packTransformation i o t).inputSpace x hx
  change (packTransformation i o t).inputSpace.readMember (.mk i.code (cast i.carrier_eq x)) = .ok x at hr
  refine ⟨?_,t.valid x hx⟩
  unfold Packed.invoke
  rw [hr]
  rfl

def Value.validScalarDistance (metric : MetricKey) : Value → Bool
  | .mk .nat x => (metric.upperExclusive.map (fun hi => decide (x < hi))).getD true
  | .mk .int x => decide (0 ≤ x) &&
      (metric.upperExclusive.map (fun hi => decide (x.toNat < hi))).getD true
  | .mk .float x => radiusCovers x x
  | .mk .float32 x => radiusCovers x x
  | .mk .radius x => radiusCovers x x
  | _ => true

def Value.validDistance (metric : MetricKey) : Value → Bool
  | .mk (.partition q) (_,x,y) =>
    (Value.mk q x).validScalarDistance metric && (Value.mk q y).validScalarDistance metric
  | v => v.validScalarDistance metric

/-- Self-coverage tests precisely the radius precondition in the metric
    semantics, independently of the coordinate cost. -/
theorem radiusCovers_self_iff_partitionRadius [ExactRatCast Q] (x : Q) :
    radiusCovers x x = true ↔ partitionRadius x (fun _ => True) := by
  cases h : ExactRatCast.toRat? x <;> simp [radiusCovers, partitionRadius, h]

theorem Value.validNatDistance_width (metric : MetricKey) (x hi : Nat)
    (hw : metric.upperExclusive = some hi)
    (h : (Value.mk .nat x).validScalarDistance metric = true) : x < hi := by
  simpa [Value.validScalarDistance, hw] using h

theorem Value.validIntDistance_sound (metric : MetricKey) (x : Int)
    (h : (Value.mk .int x).validScalarDistance metric = true) :
    0 ≤ x ∧ ∀ hi, metric.upperExclusive = some hi → x.toNat < hi := by
  change (decide (0 ≤ x) &&
    (metric.upperExclusive.map (fun hi => decide (x.toNat < hi))).getD true) = true at h
  have hh : decide (0 ≤ x) = true ∧
      (metric.upperExclusive.map (fun hi => decide (x.toNat < hi))).getD true = true := by
    simpa only [Bool.and_eq_true] using h
  obtain ⟨hn, hw⟩ := hh
  refine ⟨of_decide_eq_true hn, ?_⟩
  intro hi hhi
  simpa [hhi] using hw

/-- All registered numeric radii satisfy the typed radius precondition;
    integer interchange additionally enforces the width restriction above. -/
theorem Value.validNumericDistance_sound (metric : MetricKey) (q : NumericDType)
    (x : q.code.denote)
    (h : (Value.mk q.code x).validScalarDistance metric = true) :
    partitionRadius x (fun _ => True) := by
  cases q <;> first
  | exact (radiusCovers_self_iff_partitionRadius x).mp h
  | change 0 ≤ (x : Rat) ∧ True
    exact ⟨by positivity, True.intro⟩
  | have hx := (Value.validIntDistance_sound metric x h).1
    change 0 ≤ (x : Rat) ∧ True
    exact ⟨by exact_mod_cast hx, True.intro⟩

theorem Value.validPartitionDistance_sound (metric : MetricKey) (q : NumericDType)
    (d : Nat × q.code.denote × q.code.denote)
    (h : (Value.mk (.partition q.code) d).validDistance metric = true) :
    partitionRadius d.2.1 (fun _ => True) ∧ partitionRadius d.2.2 (fun _ => True) := by
  rcases d with ⟨n,x,y⟩
  change ((Value.mk q.code x).validScalarDistance metric &&
    (Value.mk q.code y).validScalarDistance metric) = true at h
  have hh : (Value.mk q.code x).validScalarDistance metric = true ∧
      (Value.mk q.code y).validScalarDistance metric = true := by
    simpa only [Bool.and_eq_true] using h
  obtain ⟨hx, hy⟩ := hh
  exact ⟨Value.validNumericDistance_sound metric q x hx,
    Value.validNumericDistance_sound metric q y hy⟩

def Value.readDistance (d : Value) (k : SpaceKey) : Except Error k.distance.denote :=
  match d.read k.distance with
  | .error e => .error e
  | .ok raw =>
    if d.validDistance k.metric then .ok raw else .error .invalidDistance

/-- Successful distance decoding preserves both the full code and the
    executable radius/width validation. -/
theorem Value.readDistance_sound (d : Value) (k : SpaceKey)
    (raw : k.distance.denote) (h : d.readDistance k = .ok raw) :
    d = .mk k.distance raw ∧ d.validDistance k.metric = true := by
  cases hr : d.read k.distance with
  | error e => simp [Value.readDistance, hr] at h
  | ok x =>
    cases hv : d.validDistance k.metric with
    | false => simp [Value.readDistance, hr, hv] at h
    | true =>
      have hx : x = raw := by simpa [Value.readDistance, hr, hv] using h
      subst raw
      exact ⟨Value.read_sound d _ x hr, rfl⟩

def Packed.map (p : Packed) (d : Value) : Except Error Value :=
  match d.readDistance p.input with
  | .error e => .error e
  | .ok raw =>
    match p.value.map (cast p.input.distance_eq.symm raw) with
    | .error e => .error e
    | .ok y =>
      let result := Value.mk p.output.distance (cast p.output.distance_eq y)
      if result.validDistance p.output.metric then .ok result else .error .numericError

/-- Successful native map evaluation of a verified leaf retains its exact
    typed map output. An invalid output radius remains an error. -/
theorem packTransformation_map_sound (i o : SpaceKey) (t : i.PureTrans o)
    (d result : Value) (h : (packTransformation i o t).map d = .ok result) :
    ∃ raw : i.distance.denote, d = .mk i.distance raw ∧
      d.validDistance i.metric = true ∧
      result = .mk o.distance (cast o.distance_eq (t.map (cast i.distance_eq.symm raw))) ∧
      result.validDistance o.metric = true := by
  cases hr : d.readDistance i with
  | error e => simp [Packed.map, packTransformation, hr] at h
  | ok raw =>
    obtain ⟨hd, hv⟩ := Value.readDistance_sound d i raw hr
    let out := Value.mk o.distance (cast o.distance_eq (t.map (cast i.distance_eq.symm raw)))
    simp only [Packed.map, packTransformation, hr] at h
    change (if out.validDistance o.metric then Except.ok out else
      Except.error Error.numericError) = Except.ok result at h
    cases ho : out.validDistance o.metric with
    | false => simp [ho] at h
    | true =>
      have he : out = result := by simpa [ho] using h
      exact ⟨raw, hd, hv, he.symm, he ▸ ho⟩

/-- A common witness relates the executable computation to the typed privacy
    map and sampler, without storing the typed computation in a handle. -/
theorem MeasurementRefines.postprocess [Domain D] [Metric M] [MetricSpace D M]
    {r : Internal.MeasurementProgram D M A (Except Error) Release} {m : Measurement D M A Id Compact.Sampler}
    (h : MeasurementRefines r m) (f : A → B) :
    MeasurementRefines (r.postprocess f) (m.postprocess f) :=
  ⟨h.domain,h.metric,h.map,fun x => (h.eval x).map f⟩

theorem MeasurementRefines.rekey {k l : SpaceKey} (h : k = l)
    {r : k.Meas A} {m : k.SamplerMeas A} (hr : k.MeasurementRefines r m) :
    l.MeasurementRefines (h ▸ r) (h ▸ m) := by cases h; exact hr

theorem MeasurementRefines.contextual {k : SpaceKey} {r : k.Meas A} {m : k.SamplerMeas A}
    (h : k.MeasurementRefines r m) (g : NativeSession.Guard) : Contextual.Sound g r :=
  Contextual.samplerSound m r h.domain h.metric h.map h.eval

private theorem contextual_rekey {k l : SpaceKey} (h : k = l) {r : k.Meas A}
    {g : NativeSession.Guard} (hr : Contextual.Sound g r) :
    Contextual.Sound g (show l.Meas A from h ▸ r) := by
  cases h
  exact hr

private abbrev PackedMeasurement.rekeyLive (p : PackedMeasurement) {k : SpaceKey} (h : p.input = k) :
    k.LiveMeasurement Value :=
  ⟨h ▸ p.value, p.assumptions, fun g hp => contextual_rekey h (p.valid g hp).2⟩

/-- Pack the resulting program once. The live proof is independent of any
    finite-tape witness; the replay proof separately transforms a child witness. -/
private def packDerivedMeasurement (k : SpaceKey) {old : k.Meas Value} {cert : Prop}
    (sound : cert → k.Builtin ∧ ∃ m, k.MeasurementRefines old m) (r : k.Meas Value)
    (preserves : ∀ m, k.MeasurementRefines old m → ∃ t, k.MeasurementRefines r t)
    (premise : NativeSession.Guard → Prop)
    (valid : ∀ g, premise g → Contextual.Sound g r) : PackedMeasurement :=
  .ofLive k ⟨r,premise,valid⟩ cert (fun hp => by
    obtain ⟨hk,m,hm⟩ := sound hp
    exact ⟨hk,preserves m hm⟩)

private abbrev PackedMeasurement.derive (p : PackedMeasurement) (r : p.input.Meas Value)
    (preserves : ∀ m, p.input.MeasurementRefines p.value m →
      ∃ t, p.input.MeasurementRefines r t)
    (valid : ∀ g, p.assumptions g → Contextual.Sound g r) : PackedMeasurement :=
  packDerivedMeasurement p.input (fun h => ⟨(p.sound h).1,(p.sound h).2.2⟩) r preserves p.assumptions valid

/-- The verified sampler path requires unconditional agreement of the
    executable map and release with the verified sampler. `Builtin` is
    still tracked by the legacy certificate for descriptor consumers; it
    is not a precondition of this construction proof. -/
@[no_expose] def PackedMeasurement.ofVerifiedSampler (k : SpaceKey) (r : k.Meas Value)
    (refines : ∃ m : k.SamplerMeas Value, k.MeasurementRefines r m) : PackedMeasurement :=
  .ofLive k ⟨r,fun _ => True,fun g _ => by
    obtain ⟨_,hr⟩ := refines
    exact hr.contextual g⟩ k.Builtin (fun hk => ⟨hk,refines⟩)

/-- Lower a verified leaf once. All subsequent composition uses the same
    executable computation type as a trusted foreign leaf. -/
@[no_expose] def packMeasurement (k : SpaceKey) (out : Code) (m : k.SamplerMeas out.denote) :
    PackedMeasurement :=
  let r : k.Meas out.denote :=
    { inputDomain := m.inputDomain, inputMetric := m.inputMetric,
      inputCompatible := m.inputCompatible, map := fun d => .ok (m.map d),
      eval := fun x => samplerRelease (m.eval x) }
  .ofVerifiedSampler k (r.postprocess (Value.mk out))
    ⟨m.postprocess (Value.mk out), (show k.MeasurementRefines r m from
      ⟨rfl,rfl,fun _ => rfl,fun x => samplerRelease_refines (m.eval x)⟩).postprocess _⟩

theorem packMeasurement_assumptions (k : SpaceKey) (out : Code) (m : k.SamplerMeas out.denote)
    (g : NativeSession.Guard) : (packMeasurement k out m).assumptions g := by
  unfold packMeasurement PackedMeasurement.ofVerifiedSampler
  exact trivial

theorem packMeasurement_certified (k : SpaceKey) (out : Code) (m : k.SamplerMeas out.denote)
    (hk : k.Builtin) : (packMeasurement k out m).certified := hk

/-- A packed verified leaf runs the certified buffered driver. The
    public Value encoding is deterministic and consumes no entropy. -/
theorem packMeasurement_eval_refines (k : SpaceKey) (out : Code)
    (m : k.SamplerMeas out.denote) (x : Domain.Carrier k.D) :
    ∃ hk : (packMeasurement k out m).input = k,
      Release.Refines ((show k.Meas Value from hk ▸ (packMeasurement k out m).value).eval x)
      (Compact.Sampler.map (Value.mk out) (m.eval x)) := by
  exact ⟨by unfold packMeasurement; rfl,(samplerRelease_refines (m.eval x)).map (Value.mk out)⟩

theorem packMeasurement_eval_followsWithin (k : SpaceKey) (out : Code)
    (m : k.SamplerMeas out.denote) (x : Domain.Carrier k.D) {cap : Nat}
    (bound : (m.eval x).RefillBound cap) :
    ∃ hk : (packMeasurement k out m).input = k,
      Entropy.FollowsWithin ((show k.Meas Value from hk ▸ (packMeasurement k out m).value).eval x)
        ((m.eval x).map (Value.mk out)).logical cap :=
  ⟨by unfold packMeasurement; rfl, Release.followsWithin_map (samplerRelease_followsWithin (m.eval x) bound) _⟩

@[no_expose] def Packed.thenMeasurement (p : Packed) (q : PackedMeasurement) : Except Error PackedMeasurement :=
  if h : p.output = q.input then do
    let f : p.input.Trans q.input := h ▸ p.value
    match hc : q.input.checkDescriptors f.outputDomain q.value.inputDomain f.outputMetric q.value.inputMetric with
    | .error e => .error e
    | .ok () =>
      let m := Contextual.preprocess f (q.rekeyLive rfl)
        (q.input.DescriptorAgreement f.outputDomain q.value.inputDomain f.outputMetric q.value.inputMetric)
        (checkDescriptors_eq hc)
      .ok (.ofChainMTProgram q f
        (q.input.DescriptorAgreement f.outputDomain q.value.inputDomain f.outputMetric q.value.inputMetric)
        (checkDescriptors_eq hc) (p.certified ∧ q.certified) (by
        intro ⟨hp,hq⟩
        obtain ⟨hi,_,t,pt,ht⟩ := p.sound hp
        obtain ⟨hk,hni,u,hu⟩ := q.sound hq
        have ht' : f = lowerTransformation p.input q.input (h ▸ t) pt :=
          (congrArg (fun a : p.input.Trans p.output => (show p.input.Trans q.input from h ▸ a)) ht).trans
            (lowerTransformation_rekey p.input h t pt)
        rw [ht',hu.domain,hu.metric] at hc
        obtain ⟨hd,hm⟩ := q.input.checkDescriptors_sound hk.1 hk.2 _ _ _ _ hc
        refine ⟨hi,hni,thenMeasurementCompatible (h ▸ t) u hd hm,?_⟩
        rw [ht']
        refine ⟨rfl,rfl,?_,?_⟩
        · intro d
          change q.value.map ((h ▸ t).map d) = .ok (u.map ((h ▸ t).map d))
          exact hu.map _
        · intro x
          change Release.Refines (q.value.eval ((h ▸ t).eval x)) (u.eval ((h ▸ t).eval x))
          exact hu.eval _)
        m.assumptions (fun g hp => ⟨(q.valid g hp.2.1).1,m.checked g hp⟩))
  else .error (p.output.mismatch q.input)

@[no_expose] def PackedMeasurement.pair (p q : PackedMeasurement) : Except Error PackedMeasurement :=
  if h : p.input = q.input then do
    let f : q.input.Meas Value := h ▸ p.value
    match hc : q.input.checkDescriptors f.inputDomain q.value.inputDomain f.inputMetric q.value.inputMetric with
    | .error e => .error e
    | .ok () =>
      let m := Contextual.postprocess
        (Contextual.pair (p.rekeyLive h) (q.rekeyLive rfl)
          (q.input.DescriptorAgreement f.inputDomain q.value.inputDomain f.inputMetric q.value.inputMetric)
          (checkDescriptors_eq hc)) (fun (a,b) => a.pair b)
      .ok (.ofProgram q.input m.toProgram (p.interactive || q.interactive) (p.certified ∧ q.certified) (by
        intro ⟨hp,hq⟩
        obtain ⟨_,hnp,t,ht⟩ := p.sound hp
        obtain ⟨hk,hnq,u,hu⟩ := q.sound hq
        have ht' : q.input.MeasurementRefines f (h ▸ t) := ht.rekey h
        rw [ht'.domain,ht'.metric,hu.domain,hu.metric] at hc
        obtain ⟨hd,hm⟩ := q.input.checkDescriptors_sound hk.1 hk.2 _ _ _ _ hc
        let w := pairMeasurementCompatible (h ▸ t) u hd hm
        refine ⟨hk,by simp [hnp,hnq],w.postprocess _,(?_ : q.input.MeasurementRefines _ w).postprocess _⟩
        refine ⟨ht'.domain,ht'.metric,?_,?_⟩
        · intro d
          change (do let a ← f.map d; let b ← q.value.map d; pure (a.product b)) = _
          rw [ht'.map d,hu.map d]; rfl
        · intro x
          exact (ht'.eval x).bind (fun a => (hu.eval x).bind (fun b => Release.Refines.pure (a,b))))
        m.assumptions (fun g hs => ⟨by simp [(p.valid g hs.1).1,(q.valid g hs.2.1).1],m.checked g hs⟩))
  else .error (p.input.mismatch q.input)

theorem Packed.thenMeasurement_certified (p : Packed) (q r : PackedMeasurement)
    (hr : p.thenMeasurement q = .ok r) : r.certified ↔ p.certified ∧ q.certified := by
  unfold Packed.thenMeasurement at hr
  split at hr <;> try contradiction
  dsimp only at hr
  split at hr <;> cases hr
  exact PackedMeasurement.ofChainMTProgram_certified ..

theorem PackedMeasurement.pair_certified (p q r : PackedMeasurement) (hr : p.pair q = .ok r) :
    r.certified ↔ p.certified ∧ q.certified := by
  unfold PackedMeasurement.pair at hr
  split at hr <;> try contradiction
  dsimp only at hr
  split at hr <;> cases hr
  exact PackedMeasurement.ofProgram_certified ..

theorem Packed.thenMeasurement_assumptions (p : Packed) (q r : PackedMeasurement)
    (hr : p.thenMeasurement q = .ok r) (hk : q.input.Builtin) (g : NativeSession.Guard) :
    r.assumptions g ↔ p.assumptions ∧ q.assumptions g := by
  unfold Packed.thenMeasurement at hr
  split at hr <;> try contradiction
  rename_i h
  dsimp only at hr
  split at hr <;> cases hr
  rw [PackedMeasurement.ofChainMTProgram_assumptions]
  have ht := transform_assumptions_rekey h p.value
  exact ⟨fun ⟨hp,hq,_⟩ => ⟨Eq.mp ht hp,hq⟩,
    fun ⟨hp,hq⟩ => ⟨Eq.mpr ht hp,hq,SpaceKey.DescriptorAgreement.ofBuiltin hk⟩⟩

theorem PackedMeasurement.pair_assumptions (p q r : PackedMeasurement)
    (hr : p.pair q = .ok r) (hk : q.input.Builtin) (g : NativeSession.Guard) :
    r.assumptions g ↔ p.assumptions g ∧ q.assumptions g := by
  unfold PackedMeasurement.pair at hr
  split at hr <;> try contradiction
  dsimp only at hr
  split at hr <;> cases hr
  rw [PackedMeasurement.ofProgram_assumptions]
  exact ⟨fun ⟨hp,hq,_⟩ => ⟨hp,hq⟩,
    fun ⟨hp,hq⟩ => ⟨hp,hq,SpaceKey.DescriptorAgreement.ofBuiltin hk⟩⟩

/-- Lean-defined deterministic postprocessing has a verified pure semantics.
    The exported host-callback operation below deliberately does not use it. -/
@[no_expose] def PackedMeasurement.postprocess (p : PackedMeasurement) (f : Value → Value) :
    Except Error PackedMeasurement :=
  if p.interactive then .error .type
  else .ok (p.derive (p.value.postprocess f) (fun m hm => ⟨m.postprocess f,hm.postprocess f⟩)
    (fun g h => Contextual.postprocessSound (p.valid g h).2 f))

theorem PackedMeasurement.postprocess_certified (p r : PackedMeasurement) (f : Value → Value)
    (hr : p.postprocess f = .ok r) : r.certified ↔ p.certified := by
  unfold PackedMeasurement.postprocess at hr
  split at hr <;> cases hr
  rfl

theorem PackedMeasurement.postprocess_assumptions (p r : PackedMeasurement) (f : Value → Value)
    (hr : p.postprocess f = .ok r) (g : NativeSession.Guard) :
    r.assumptions g ↔ p.assumptions g := by
  unfold PackedMeasurement.postprocess at hr
  split at hr <;> cases hr
  rfl

/-- A passing executable reporting check can supply the scalar certificate
    required by the fixed approximate-DP compositor. Retain the original
    representations and use the original map wherever the check fails. -/
private def recordApproxDP (b : ApproxDP) (g : PrivacyGuarantee) : PrivacyGuarantee :=
  if g.allows b then
    ⟨{ g.forward with approxDP := some b },{ g.reverse with approxDP := some b }⟩
  else g

private theorem recordApproxDP_sound (b : ApproxDP) (g : PrivacyGuarantee)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability) :
    (recordApproxDP b g).Holds p q := by
  unfold recordApproxDP
  split
  next h =>
    obtain ⟨hf,hr⟩ := g.allows_sound b p q hg hp hq h
    exact ⟨⟨fun _ he => Option.some.inj he ▸ hf,hg.1.2⟩,
      ⟨fun _ he => Option.some.inj he ▸ hr,hg.2.2⟩⟩
  next => exact hg

@[no_expose, export odp_lean_measure_record_approx_dp]
def ffiMeasureRecordApproxDP (p : PackedMeasurement) (epsilon delta : UInt64) :
    Option PackedMeasurement := do
  if p.interactive then none else
  let d ← decodeFloat (Float.ofBits delta)
  let e := Numerics.ofFloat (Float.ofBits epsilon)
  let _ ← Model.toRat? e
  let b : ApproxDP := ⟨e,d⟩
  return p.derive { p.value with map := fun r => recordApproxDP b <$> p.value.map r } (by
    intro m hm
    let t : p.input.SamplerMeas Value := { m with
      map := fun r => recordApproxDP b (m.map r)
      checked := fun _ _ => ⟨m.normalized, fun x y r hx hy hc =>
        recordApproxDP_sound b (m.map r) _ _ (m.private' x y r hx hy hc)
          (m.normalized x hx) (m.normalized y hy)⟩ }
    refine ⟨t,hm.domain,hm.metric,?_,hm.eval⟩
    intro r
    change recordApproxDP b <$> p.value.map r = _
    rw [hm.map r]
    rfl)
    (fun g hp => Contextual.transferSound (p.valid g hp).2 rfl rfl rfl (by
      intro r bound hb
      change recordApproxDP b <$> p.value.map r = .ok bound at hb
      cases he : p.value.map r with
      | error e => simp [he, Functor.map, Except.map] at hb
      | ok a =>
        have hba : recordApproxDP b a = bound := Except.ok.inj (he ▸ hb)
        exact ⟨a, rfl, fun lp lq h => hba ▸ recordApproxDP_sound b a lp lq h lp.tsum_coe lq.tsum_coe⟩))

theorem ffiMeasureRecordApproxDP_assumptions (p r : PackedMeasurement) (epsilon delta : UInt64)
    (hr : ffiMeasureRecordApproxDP p epsilon delta = some r) (g : NativeSession.Guard) :
    r.assumptions g ↔ p.assumptions g := by
  unfold ffiMeasureRecordApproxDP at hr
  split at hr
  · contradiction
  · cases hd : decodeFloat (Float.ofBits delta) <;> rw [hd] at hr
    · contradiction
    · cases he : Model.toRat? (Numerics.ofFloat (Float.ofBits epsilon)) <;>
        simp only [Option.bind_eq_bind, Option.bind, he, Option.pure_def, Option.some.injEq] at hr
      · contradiction
      subst r
      exact Iff.rfl

private def PackedMeasurement.rekey (k : SpaceKey) (p : PackedMeasurement) :
    Except Error (k.Meas Value) :=
  if h : p.input = k then .ok (h ▸ p.value) else .error (p.input.mismatch k)

private theorem PackedMeasurement.rekey_ok {k : SpaceKey} {p : PackedMeasurement} {r : k.Meas Value}
    (h : p.rekey k = .ok r) : ∃ key : p.input = k, r = key ▸ p.value := by
  unfold PackedMeasurement.rekey at h
  split at h
  next key => exact ⟨key,(Except.ok.inj h).symm⟩
  next => contradiction

private theorem mapError_ok {r : Except E A} {a : A} {f : E → F}
    (h : r.mapError f = .ok a) : r = .ok a := by
  cases r with
  | error e => contradiction
  | ok b => exact Except.ok.inj h ▸ rfl

private theorem mapM_ok_mem {f : A → Except E B} {xs : List A} {ys : List B}
    (h : xs.mapM f = .ok ys) {y : B} (hy : y ∈ ys) : ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases h; simp at hy
  | cons x xs ih =>
    cases hx : f x with
    | error e => simp [List.mapM_cons,hx,Bind.bind,Except.bind] at h
    | ok b =>
      cases ht : xs.mapM f with
      | error e => simp [List.mapM_cons,hx,ht,Bind.bind,Except.bind] at h
      | ok bs =>
        simp [List.mapM_cons,hx,ht,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
        subst ys
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact ⟨x,List.mem_cons_self,hx⟩
        · obtain ⟨a,ha,hfa⟩ := ih ht hmem
          exact ⟨a,List.mem_cons_of_mem _ ha,hfa⟩

private theorem PackedMeasurement.rekey_refines (k : SpaceKey) (p : PackedMeasurement)
    (hp : p.certified) {r : k.Meas Value} (hr : p.rekey k = .ok r) :
    ∃ t : k.SamplerMeas Value, k.MeasurementRefines r t := by
  obtain ⟨_,_,t,ht⟩ := p.sound hp
  obtain ⟨key,rfl⟩ := PackedMeasurement.rekey_ok hr
  exact ⟨key ▸ t,ht.rekey key⟩

private theorem PackedMeasurement.rekey_contextual (k : SpaceKey) (p : PackedMeasurement)
    {g : NativeSession.Guard} (hp : p.assumptions g) {r : k.Meas Value} (hr : p.rekey k = .ok r) :
    Contextual.Sound g r := by
  obtain ⟨key,rfl⟩ := PackedMeasurement.rekey_ok hr
  exact contextual_rekey key (p.valid g hp).2

private theorem composeMaps (k : SpaceKey) (d : Metric.Distance k.M)
    (rs : List (k.Meas Value)) (ts : List (k.SamplerMeas Value))
    (h : List.Forall₂ (fun r t => r.map d = .ok (t.map d)) rs ts) :
    compositionGuaranteeM (F := Except Error) (fun r => r.map d) rs =
      .ok (compositionGuarantee (fun t => t.map d) ts) := by
  induction h with
  | nil => rfl
  | @cons r t rs ts hm ht ih =>
    cases ht with
    | nil => exact hm
    | @cons u v rs ts _ _ =>
      change (do
        let a ← r.map d
        let b ← compositionGuaranteeM (F := Except Error) (fun (m : k.Meas Value) => m.map d) (u :: rs)
        pure (a.product b)) = .ok ((t.map d).product
          (compositionGuarantee (fun (m : k.SamplerMeas Value) => m.map d) (v :: ts)))
      rw [hm,ih]; rfl

private theorem composeRefines (k : SpaceKey) (first : k.Meas Value)
    (hk : k.Builtin) (ms : List (k.Meas Value))
    (hd : (ms.all fun m => k.sameDomain first.inputDomain m.inputDomain) = true)
    (hm : (ms.all fun m => k.sameMetric first.inputMetric m.inputMetric) = true)
    (hs : ∀ m ∈ ms, ∃ t : k.SamplerMeas Value, k.MeasurementRefines m t) :
    ∃ t : k.SamplerMeas (List Value),
      k.MeasurementRefines
        (Internal.MeasurementProgram.composeUnchecked first.inputDomain first.inputMetric first.inputCompatible ms id) t := by
  classical
  let witness (r : {r // r ∈ ms}) := (hs r.val r.property).choose
  have hw (r : {r // r ∈ ms}) : k.MeasurementRefines r.val (witness r) :=
    (hs r.val r.property).choose_spec
  have compat : ∀ t ∈ ms.attach.map witness,
      first.inputDomain = t.inputDomain ∧ first.inputMetric = t.inputMetric := by
    intro t ht
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨(k.sameDomain_sound hk.1 _ _ (List.all_eq_true.mp hd _ r.property)).trans (hw r).domain,
      (k.sameMetric_sound hk.2 _ _ (List.all_eq_true.mp hm _ r.property)).trans (hw r).metric⟩
  refine ⟨composeMeasurementsCompatible first.inputDomain first.inputMetric first.inputCompatible
    (ms.attach.map witness) compat, rfl,rfl,?_,?_⟩
  · intro d
    have ev : ms.attach.map Subtype.val = ms := List.attach_map_subtype_val ms
    apply composeMaps
    conv => lhs; rw [← ev]
    exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr (fun r _ => (hw r).map d)))
  · intro x
    have ht := Release.Refines.traverseMapped (fun (r : k.Meas Value) => r.eval x)
      Subtype.val (fun r => (witness r).eval x) ms.attach (fun r _ => (hw r).eval x)
    rw [List.attach_map_subtype_val] at ht
    exact ht.congr (by
      funext tape
      exact congrArg Compact.viewResult
        (Compact.Sampler.traverse_map_run (fun (t : k.SamplerMeas Value) => t.eval x)
          witness ms.attach (Compact.cursor tape)).symm)

/-- A flat composition uses the same executable list traversal for certified
    and external operands; the typed list and all proofs are erased. -/
@[no_expose] def PackedMeasurement.compose (ps : List PackedMeasurement) :
    Except Error PackedMeasurement :=
  match ps with
  | [] => .error .type
  | first :: rest =>
    let k := first.input
    match hu : (first :: rest).mapM (PackedMeasurement.rekey k) with
    | .error e => .error e
    | .ok ms =>
      if hd : (ms.all fun m => k.sameDomain first.value.inputDomain m.inputDomain) = true then
        if hm : (ms.all fun m => k.sameMetric first.value.inputMetric m.inputMetric) = true then
          .ok (.ofProgram k
            ((Internal.MeasurementProgram.composeUnchecked first.value.inputDomain first.value.inputMetric
              first.value.inputCompatible ms id).postprocess (fun xs => Value.list xs.toArray))
            ((first :: rest).any (·.interactive)) (∀ p ∈ first :: rest, p.certified) (by
            intro hps
            have hk := (first.sound (hps first List.mem_cons_self)).1
            have hni : (first :: rest).any (·.interactive) = false :=
              List.any_eq_false.mpr (fun p hp => by simp [(p.sound (hps p hp)).2.1])
            obtain ⟨t,ht⟩ := composeRefines k first.value hk ms hd hm (by
              intro r hr
              obtain ⟨p,hp,he⟩ := mapM_ok_mem hu hr
              exact p.rekey_refines k (hps p hp) he)
            exact ⟨hk,hni,t.postprocess _,ht.postprocess _⟩)
            (fun g => (∀ p ∈ first :: rest, p.assumptions g) ∧ ∀ r ∈ ms,
              k.DescriptorAgreement first.value.inputDomain r.inputDomain
                first.value.inputMetric r.inputMetric)
            (fun g ⟨hps,hdesc⟩ => by
              have hni : (first :: rest).any (·.interactive) = false :=
                List.any_eq_false.mpr (fun p hp => by simp [(p.valid g (hps p hp)).1])
              refine ⟨hni,Contextual.postprocessSound (Contextual.composeSound _ _ _ _ ?_) _⟩
              intro r hr
              have hc : k.checkDescriptors first.value.inputDomain r.inputDomain
                  first.value.inputMetric r.inputMetric = .ok () := by
                simp [SpaceKey.checkDescriptors,List.all_eq_true.mp hd r hr,List.all_eq_true.mp hm r hr]
              obtain ⟨hd',hm'⟩ := checkDescriptors_eq hc (hdesc r hr)
              obtain ⟨p,hp,he⟩ := mapM_ok_mem hu hr
              exact ⟨hd',hm',p.rekey_contextual k (hps p hp) he⟩))
        else .error .metricMismatch
      else .error .domainMismatch

theorem PackedMeasurement.compose_certified (ps : List PackedMeasurement) (r : PackedMeasurement)
    (hr : PackedMeasurement.compose ps = .ok r) : r.certified ↔ ∀ p ∈ ps, p.certified := by
  cases ps with
  | nil => contradiction
  | cons first rest =>
    unfold PackedMeasurement.compose at hr
    dsimp only at hr
    split at hr <;> try contradiction
    split at hr <;> try contradiction
    split at hr <;> cases hr
    exact PackedMeasurement.ofProgram_certified ..

theorem PackedMeasurement.compose_assumptions (ps : List PackedMeasurement) (r : PackedMeasurement)
    (hr : PackedMeasurement.compose ps = .ok r) (hk : r.input.Builtin) (g : NativeSession.Guard) :
    r.assumptions g ↔ ∀ p ∈ ps, p.assumptions g := by
  cases ps with
  | nil => contradiction
  | cons first rest =>
    unfold PackedMeasurement.compose at hr
    dsimp only at hr
    split at hr <;> try contradiction
    split at hr <;> try contradiction
    split at hr <;> cases hr
    rw [PackedMeasurement.ofProgram_assumptions]
    exact ⟨And.left, fun hp => ⟨hp, fun _ _ => SpaceKey.DescriptorAgreement.ofBuiltin hk⟩⟩

def PackedMeasurement.map (p : PackedMeasurement) (d : Value) : Except Error Value := do
  let raw ← d.readDistance p.input
  let g ← p.value.map (cast p.input.distance_eq.symm raw)
  return .mk .guarantee g

def PackedMeasurement.inputSpace (p : PackedMeasurement) : PackedSpace :=
  ⟨p.input,p.value.inputDomain,p.value.inputMetric,p.value.inputCompatible⟩

def PackedMeasurement.onSpace (p : PackedMeasurement) (s : PackedSpace) (space : p.inputSpace = s) :
    s.kind.Meas Value :=
  let key : p.input = s.kind := congrArg PackedSpace.kind space
  key ▸ p.value

theorem PackedMeasurement.inputSpace_eq (p : PackedMeasurement) (s : PackedSpace) (key : p.input = s.kind)
    (domain : (key ▸ p.value : s.kind.Meas Value).inputDomain = s.domain)
    (metric : (key ▸ p.value : s.kind.Meas Value).inputMetric = s.metric) : p.inputSpace = s := by
  rcases p with ⟨k,m,_⟩
  rcases s with ⟨l,d,m',_⟩
  change k = l at key
  cases key
  change m.inputDomain = d at domain
  change m.inputMetric = m' at metric
  subst d; subst m'
  rfl

/-- The checked preprocessing path evaluates the verified transformation
    once and passes its actual mapped distance to the original partial map. -/
theorem Packed.thenMeasurement_execution (p : Packed) (q r : PackedMeasurement)
    (builtIn : q.input.Builtin) (cert : p.certified) (h : p.thenMeasurement q = .ok r) :
    ∃ (t : p.input.PureTrans q.input) (space : r.inputSpace = p.inputSpace),
      t.inputDomain = p.value.inputDomain ∧ t.inputMetric = p.value.inputMetric ∧
      t.outputDomain = q.value.inputDomain ∧ t.outputMetric = q.value.inputMetric ∧
      let m := r.onSpace p.inputSpace space
      (∀ x, m.eval x = q.value.eval (t.eval x)) ∧ ∀ d, m.map d = q.value.map (t.map d) := by
  unfold Packed.thenMeasurement at h
  split at h
  next key =>
    dsimp only at h
    split at h
    next => contradiction
    next checked =>
      cases h
      obtain ⟨_,_,t,pt,ht⟩ := p.sound cert
      let f : p.input.PureTrans q.input := key ▸ t
      have lower : (key ▸ p.value : p.input.Trans q.input) = lowerTransformation p.input q.input f pt :=
        (congrArg (fun a : p.input.Trans p.output => (show p.input.Trans q.input from key ▸ a)) ht).trans
          (lowerTransformation_rekey p.input key t pt)
      rw [lower] at checked
      obtain ⟨hd,hm⟩ := q.input.checkDescriptors_sound builtIn.1 builtIn.2 _ _ _ _ checked
      have inDesc {k l : SpaceKey} (h : k = l) (v : p.input.PureTrans k) :
          (h ▸ v : p.input.PureTrans l).inputDomain = v.inputDomain ∧
          (h ▸ v : p.input.PureTrans l).inputMetric = v.inputMetric := by cases h; exact ⟨rfl,rfl⟩
      have nativeDesc {k l : SpaceKey} (h : k = l) (v : p.input.Trans k) :
          let u : p.input.Trans l := h ▸ v
          u.inputDomain = v.inputDomain ∧ u.inputMetric = v.inputMetric := by cases h; exact ⟨rfl,rfl⟩
      have sp : (⟨p.input, (key ▸ p.value : p.input.Trans q.input).inputDomain,
          (key ▸ p.value : p.input.Trans q.input).inputMetric,
          (key ▸ p.value : p.input.Trans q.input).inputCompatible⟩ : PackedSpace) = p.inputSpace := by
        rcases nativeDesc key p.value with ⟨domain,metric⟩
        unfold Packed.inputSpace
        congr
      refine ⟨f,sp,?_,?_,hd,hm,?_,?_⟩
      · rw [ht]; exact (inDesc key t).1
      · rw [ht]; exact (inDesc key t).2
      · intro x
        change (show p.input.Meas Value from (key ▸ p.value : p.input.Trans q.input).thenMeasurementUnchecked q.value
          Contextual.liftEval).eval x = _
        rw [lower]
        rfl
      · intro d
        change (show p.input.Meas Value from (key ▸ p.value : p.input.Trans q.input).thenMeasurementUnchecked q.value
          Contextual.liftEval).map d = _
        rw [lower]
        rfl
  next => contradiction

/-- A successful pair keeps both checked operands, in left-to-right release
    order, including when an operand returns a live handle. -/
theorem PackedMeasurement.pair_execution (p q r : PackedMeasurement) (h : p.pair q = .ok r) :
    ∃ (key : p.input = q.input) (out : r.input = q.input),
      let f : q.input.Meas Value := key ▸ p.value
      let m : q.input.Meas Value := out ▸ r.value
      (∀ x, m.eval x = (f.pairUnchecked q.value |>.postprocess (fun (a,b) => a.pair b)).eval x) ∧
      ∀ d, m.map d = (do let a ← f.map d; let b ← q.value.map d; pure (a.product b)) := by
  unfold PackedMeasurement.pair at h
  split at h <;> try contradiction
  next key =>
    dsimp only at h
    split at h <;> cases h
    exact ⟨key,rfl,fun _ => rfl,fun _ => rfl⟩

theorem PackedMeasurement.pair_inputSpace (p q r : PackedMeasurement) (h : p.pair q = .ok r) :
    r.inputSpace = p.inputSpace := by
  have pack {k l : SpaceKey} (key : k = l) (f : k.Meas Value) :
      let g : l.Meas Value := key ▸ f
      (⟨l,g.inputDomain,g.inputMetric,g.inputCompatible⟩ : PackedSpace) =
        ⟨k,f.inputDomain,f.inputMetric,f.inputCompatible⟩ := by cases key; rfl
  unfold PackedMeasurement.pair at h
  split at h <;> try contradiction
  next key =>
    dsimp only at h
    split at h <;> cases h
    exact pack key p.value

theorem PackedMeasurement.compose_inputSpace (p : PackedMeasurement) (ps : List PackedMeasurement)
    (r : PackedMeasurement) (h : PackedMeasurement.compose (p :: ps) = .ok r) : r.inputSpace = p.inputSpace := by
  unfold PackedMeasurement.compose at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> cases h
  rfl

/-- The executable list retains occurrences (not just membership). The
    same ordered list drives both the releases and the partial map fold. -/
theorem PackedMeasurement.compose_execution (p : PackedMeasurement) (ps : List PackedMeasurement)
    (r : PackedMeasurement) (h : PackedMeasurement.compose (p :: ps) = .ok r) :
    ∃ (ms : List (p.input.Meas Value)) (out : r.input = p.input),
      List.Forall₂ (fun operand m => ∃ key : operand.input = p.input, m = key ▸ operand.value) (p :: ps) ms ∧
      let m : p.input.Meas Value := out ▸ r.value
      (∀ x, m.eval x = (Internal.MeasurementProgram.composeUnchecked p.value.inputDomain p.value.inputMetric
        p.value.inputCompatible ms id |>.postprocess (fun xs => Value.list xs.toArray)).eval x) ∧
      ∀ d, m.map d = compositionGuaranteeM (fun (m : p.input.Meas Value) => m.map d) ms := by
  have ordered : ∀ qs (ms : List (p.input.Meas Value)), qs.mapM (PackedMeasurement.rekey p.input) = .ok ms →
      List.Forall₂ (fun operand m => ∃ key : operand.input = p.input, m = key ▸ operand.value) qs ms := by
    intro qs
    induction qs with
    | nil => intro ms e; cases e; exact .nil
    | cons q qs ih =>
      intro ms e
      simp only [List.mapM_cons] at e
      cases head : q.rekey p.input with
      | error err => simp [head,Bind.bind,Except.bind] at e
      | ok m =>
        cases tail : qs.mapM (PackedMeasurement.rekey p.input) with
        | error err => simp [head,tail,Bind.bind,Except.bind] at e
        | ok rest =>
          simp [head,tail,Bind.bind,Except.bind,Pure.pure,Except.pure] at e
          subst ms
          exact .cons (PackedMeasurement.rekey_ok head) (ih _ tail)
  unfold PackedMeasurement.compose at h
  dsimp only at h
  split at h <;> try contradiction
  next ms collected =>
    split at h <;> try contradiction
    split at h <;> cases h
    exact ⟨ms,rfl,ordered _ _ collected,fun _ => rfl,fun _ => rfl⟩

/-- Pure native postprocessing keeps the complete executable privacy map. -/
theorem PackedMeasurement.postprocess_map (p r : PackedMeasurement) (f : Value → Value)
    (h : p.postprocess f = .ok r) (d : Value) : r.map d = p.map d := by
  unfold PackedMeasurement.postprocess at h
  split at h <;> cases h
  rfl

def PackedSpace.packIdentity (s : PackedSpace) : Packed :=
  packTransformation s.kind s.kind s.identity

/-- Foreign code supplies an asserted function and map at construction. -/
abbrev ForeignCallback := Value → Option Value

/-- Foreign randomized execution must not be treated as a pure function. -/
abbrev ForeignIOCallback := Value → IO (Option Value)

/-- A trusted foreign transition is separate from an accounted queryable.
    It receives an opaque query and returns an opaque answer. -/
@[no_expose, export odp_lean_new_user_queryable]
def ffiNewUserQueryable (transition : ForeignIOCallback) : Value :=
  .mk .hostQueryable (fun x => do
    let answer ← transition (.mk .host x)
    return answer.bind (fun v => v.as .host))

@[no_expose, export odp_lean_user_queryable_eval]
def ffiUserQueryableEval (v q : Value) : EIO UInt64 Value :=
  EIO.adapt Error.code (do
    let transition ← EIO.ofExcept (v.read .hostQueryable)
    let query ← EIO.ofExcept (q.read .host)
    let answer ← IO.toEIO (fun _ => Error.callback) (transition query)
    let some result := answer | throw .callback
    return .mk .host result : EIO Error Value)

/-- Built-in runtime coverage is the existing proof-bearing weakening test.
    No claim is made about the foreign comparator. -/
theorem PackedSpace.covers_sound (s : PackedSpace)
    (hd : s.kind.domain ≠ .host) (hm : s.kind.metric ≠ .host) : s.CoverageSound := by
  intro a b h x y hc
  have h' : (s.kind.spaceInst.covers a b).val = true := by
    simpa [PackedSpace.covers, hd, hm] using h
  exact (s.kind.spaceInst.covers a b).property h' _ _ _ _ hc

/-- Native value comparison for built-ins uses the same typed weakening proof. -/
theorem PackedSpace.compareDistance_sound (s : PackedSpace)
    (hd : s.kind.domain ≠ .host) (hm : s.kind.metric ≠ .host)
    (a b : Value) (u v : s.kind.distance.denote)
    (ha : a.as s.kind.distance = some u) (hb : b.as s.kind.distance = some v)
    (h : s.compareDistance a b = some true)
    (x y : Domain.Carrier s.kind.D)
    (hc : MetricSpace.close s.domain s.metric x y (cast s.kind.distance_eq.symm u)) :
    MetricSpace.close s.domain s.metric x y (cast s.kind.distance_eq.symm v) := by
  have h' : (s.kind.spaceInst.covers (cast s.kind.distance_eq.symm u)
      (cast s.kind.distance_eq.symm v)).val = true := by
    simpa [PackedSpace.compareDistance, PackedSpace.hostMetric?, hd, hm, ha, hb] using h
  exact (s.kind.spaceInst.covers _ _).property h' _ _ _ _ hc

@[no_expose, export odp_lean_user_domain]
def ffiUserDomain (descriptor : Value) (member : ForeignCallback) : Option PackedDomain := do
  let d ← descriptor.as .host
  return ⟨.host,{
    descriptor := d
    accepts := fun x => ((member (.mk .host x)).bind (fun v => v.as .bool)).getD false
    adjacent := fun _ _ => True }⟩

@[export odp_lean_user_domain_descriptor]
def ffiUserDomainDescriptor (d : PackedDomain) : Option Value :=
  match d with
  | ⟨.host,x⟩ => some (.mk .host x.descriptor)
  | _ => none

@[export odp_lean_domain_equal]
def ffiDomainEqual (a b : PackedDomain) : Option UInt64 :=
  some (if h : a.kind = b.kind then
    if b.kind.spec.same (h ▸ a.domain) b.domain then 1 else 0
  else 0)

@[no_expose, export odp_lean_user_metric]
def ffiUserMetric (descriptor : Value) (le : ForeignCallback) : Option Value := do
  let d ← descriptor.as .host
  return .mk .hostMetric {
    descriptor := d
    le := fun a b => (le (Value.pair (.mk .host a) (.mk .host b))).bind (fun v => v.as .bool)
    adjacent := fun _ _ _ => True }

@[export odp_lean_user_metric_descriptor]
def ffiUserMetricDescriptor (v : Value) : Option Value := do
  let m ← v.as .hostMetric
  return .mk .host m.descriptor

@[export odp_lean_user_metric_equal]
def ffiUserMetricEqual (a b : Value) : Option UInt64 := do
  let x ← a.as .hostMetric
  let y ← b.as .hostMetric
  return if x.descriptor.same y.descriptor then 1 else 0

@[export odp_lean_user_space_new]
def ffiUserSpaceNew (d : PackedDomain) (v : Value) : Option PackedSpace := do
  let m ← v.as .hostMetric
  checkedSpace ⟨d.kind,.host⟩ d.domain m

@[export odp_lean_space_user_metric]
def ffiSpaceUserMetric (s : PackedSpace) : Option Value :=
  s.hostMetric?.map (.mk .hostMetric)

def Packed.check (p : Packed) (dIn dOut : Value) : Except Error UInt64 :=
  match dOut.readDistance p.output with
  | .error e => .error e
  | .ok _ =>
    match p.map dIn with
    | .error e => .error e
    | .ok actual =>
      match p.outputSpace.compareDistance actual dOut with
      | none => .error .type
      | some ok => .ok (if ok then 1 else 0)

/-- Successful checks use the actual map output and a decoded target. -/
private theorem Packed.check_success (p : Packed) (dIn dOut : Value)
    (h : p.check dIn dOut = .ok 1) :
    ∃ b : p.output.distance.denote, ∃ actual : Value,
      dOut.readDistance p.output = .ok b ∧
      p.map dIn = .ok actual ∧ p.outputSpace.compareDistance actual dOut = some true := by
  unfold Packed.check at h
  cases hr : dOut.readDistance p.output with
  | error e => simp [hr] at h
  | ok b =>
    cases ha : p.map dIn with
    | error e => simp [hr, ha] at h
    | ok actual =>
      cases hc : p.outputSpace.compareDistance actual dOut with
      | none => simp [hr, ha, hc] at h
      | some ok =>
        cases ok with
        | false => simp [hr, ha, hc] at h
        | true => exact ⟨b,actual,rfl,rfl,hc⟩

/-- A successful native check of a verified transformation certifies stability
    at the requested output distance, not merely at its computed map. -/
theorem packTransformation_check_sound (i o : SpaceKey) (t : i.PureTrans o)
    (hd : o.domain ≠ .host) (hm : o.metric ≠ .host)
    (dIn dOut : Value) (h : (packTransformation i o t).check dIn dOut = .ok 1) :
    ∃ a : i.distance.denote, ∃ b : o.distance.denote,
      dIn = .mk i.distance a ∧ dOut = .mk o.distance b ∧
      dIn.validDistance i.metric = true ∧ dOut.validDistance o.metric = true ∧
      ∀ x y : Domain.Carrier i.D, Domain.member t.inputDomain x →
        Domain.member t.inputDomain y →
        MetricSpace.close t.inputDomain t.inputMetric x y (cast i.distance_eq.symm a) →
        MetricSpace.close t.outputDomain t.outputMetric (t.eval x) (t.eval y)
          (cast o.distance_eq.symm b) := by
  obtain ⟨b,actual,hr,ha,hc⟩ := Packed.check_success (packTransformation i o t) dIn dOut h
  let s : PackedSpace := ⟨o,t.outputDomain,t.outputMetric,t.outputCompatible⟩
  change dOut.readDistance o = .ok b at hr
  change s.compareDistance actual dOut = some true at hc
  obtain ⟨a, hin, hv, hout, _⟩ := packTransformation_map_sound i o t dIn actual ha
  obtain ⟨hb, hw⟩ := Value.readDistance_sound dOut o b hr
  refine ⟨a,b,hin,hb,hv,hw,?_⟩
  intro x y hx hy hxy
  let u := cast o.distance_eq (t.map (cast i.distance_eq.symm a))
  have h₁ : actual.as s.kind.distance = some u := by
    change actual.as o.distance = some u
    rw [hout]
    simp [Value.as, u]
  have h₂ : dOut.as s.kind.distance = some b := by
    change dOut.as o.distance = some b
    rw [hb]
    simp [Value.as]
    rfl
  have hclose : MetricSpace.close s.domain s.metric (t.eval x) (t.eval y)
      (cast s.kind.distance_eq.symm u) := by
    change MetricSpace.close t.outputDomain t.outputMetric (t.eval x) (t.eval y)
      (cast o.distance_eq.symm u)
    simpa [u] using t.stable x y _ hx hy hxy
  exact PackedSpace.compareDistance_sound s hd hm actual dOut u b h₁ h₂ hc _ _ hclose

@[no_expose, export odp_lean_make_extrinsic_transformation]
def ffiMakeExtrinsicTransformation (input output : PackedSpace)
    (eval map : ForeignCallback) : Packed :=
  let t : input.kind.Trans output.kind := .callback input.domain input.metric output.domain output.metric
    (fun x => do
      let some y := eval (.mk input.kind.code (cast input.kind.carrier_eq x)) | throw .callback
      output.readMember y)
    (fun d => do
      let x : Value := .mk input.kind.distance (cast input.kind.distance_eq d)
      if !x.validDistance input.kind.metric then throw .invalidDistance
      let some r := map x | throw .callback
      let y ← r.readDistance output.kind
      return cast output.kind.distance_eq.symm y)
    input.compatible output.compatible
  ⟨input.kind,output.kind,t,none,none,False,False.elim⟩

theorem extrinsicTransformation_assumptions (i o : PackedSpace) (f g : ForeignCallback) :
    (ffiMakeExtrinsicTransformation i o f g).assumptions ↔
      (ffiMakeExtrinsicTransformation i o f g).value.IsSound := Iff.rfl

theorem extrinsicTransformation_not_certified (i o : PackedSpace) (f g : ForeignCallback) :
    ¬ (ffiMakeExtrinsicTransformation i o f g).certified := id

@[export odp_lean_dyn_input_space]
def ffiDynInputSpace (p : Packed) : PackedSpace := p.inputSpace

@[export odp_lean_dyn_output_space]
def ffiDynOutputSpace (p : Packed) : PackedSpace := p.outputSpace

@[export odp_lean_measure_input_space]
def ffiMeasureInputSpace (p : PackedMeasurement) : PackedSpace := p.inputSpace

@[export odp_lean_space_identity]
def ffiSpaceIdentity (s : PackedSpace) : Packed := s.packIdentity

theorem ffiSpaceIdentity_certified (s : PackedSpace) (hs : s.kind.Builtin) :
    (ffiSpaceIdentity s).certified := packTransformation_certified _ _ s.identity hs hs

@[export odp_lean_space_equal]
def ffiSpaceEqual (s t : PackedSpace) : Option UInt64 :=
  some (if s.same t then 1 else 0)

@[export odp_lean_dyn_chain]
def ffiChain (p q : Packed) : Except UInt64 Packed :=
  (p.chain q).mapError Error.code

theorem ffiChain_certified (p q r : Packed) (h : ffiChain p q = .ok r) :
    r.certified ↔ p.certified ∧ q.certified := p.chain_certified q r (mapError_ok h)

@[export odp_lean_dyn_invoke]
def ffiInvoke (p : Packed) (v : Value) : Except UInt64 Value := (p.invoke v).mapError Error.code

@[export odp_lean_dyn_map]
def ffiMap (p : Packed) (d : Value) : Except UInt64 Value := (p.map d).mapError Error.code

@[export odp_lean_dyn_check]
def ffiCheck (p : Packed) (dIn dOut : Value) : Except UInt64 UInt64 :=
  (p.check dIn dOut).mapError Error.code

/-- For a certified transformation, the actual exported evaluation and map
    operate on the same typed descriptors and satisfy the stability bound. -/
theorem Packed.native_stability (p : Packed) (cert : p.certified)
    (v w d mapped : Value) (x y : Domain.Carrier p.input.D) (raw : p.input.distance.denote)
    (hx : p.inputSpace.readMember v = .ok x) (hy : p.inputSpace.readMember w = .ok y)
    (hd : d.readDistance p.input = .ok raw) (hmap : ffiMap p d = .ok mapped)
    (close : MetricSpace.close p.value.inputDomain p.value.inputMetric x y
      (cast p.input.distance_eq.symm raw)) :
    ∃ a b : Domain.Carrier p.output.D, ∃ r : Metric.Distance p.output.M,
      ffiInvoke p v = .ok (.mk p.output.code (cast p.output.carrier_eq a)) ∧
      ffiInvoke p w = .ok (.mk p.output.code (cast p.output.carrier_eq b)) ∧
      mapped = .mk p.output.distance (cast p.output.distance_eq r) ∧
      Domain.member p.value.outputDomain a ∧ Domain.member p.value.outputDomain b ∧
      MetricSpace.close p.value.outputDomain p.value.outputMetric a b r := by
  obtain ⟨_,_,t,_,ht⟩ := p.sound cert
  have mx := (PackedSpace.readMember_sound p.inputSpace v x hx).2
  have my := (PackedSpace.readMember_sound p.inputSpace w y hy).2
  change Domain.member p.value.inputDomain x at mx
  change Domain.member p.value.inputDomain y at my
  rw [ht] at mx my close
  let r := t.map (cast p.input.distance_eq.symm raw)
  refine ⟨t.eval x,t.eval y,r,?_,?_,?_,?_,?_,?_⟩
  · unfold ffiInvoke Packed.invoke
    rw [hx]
    simp [ht,lowerTransformation,Transformation.ofChecked,Except.mapError]
  · unfold ffiInvoke Packed.invoke
    rw [hy]
    simp [ht,lowerTransformation,Transformation.ofChecked,Except.mapError]
  · unfold ffiMap Packed.map at hmap
    rw [hd,ht] at hmap
    let out := Value.mk p.output.distance (cast p.output.distance_eq r)
    change Except.mapError Error.code (if out.validDistance p.output.metric then .ok out
      else .error .numericError) = .ok mapped at hmap
    split at hmap
    · exact (Except.ok.inj hmap).symm
    · contradiction
  · rw [ht]; exact t.valid x mx
  · rw [ht]; exact t.valid y my
  · rw [ht]; exact t.stable x y _ mx my close

/-- Acceptance by the exported stability check certifies the requested
    bound for any certified native transformation, not just a packed leaf. -/
theorem Packed.native_check (p : Packed) (cert : p.certified) (dIn dOut v w : Value)
    (x y : Domain.Carrier p.input.D)
    (hx : p.inputSpace.readMember v = .ok x) (hy : p.inputSpace.readMember w = .ok y)
    (accepted : ffiCheck p dIn dOut = .ok 1) :
    ∃ a : p.input.distance.denote, ∃ b : p.output.distance.denote,
      dIn = .mk p.input.distance a ∧ dOut = .mk p.output.distance b ∧
      (MetricSpace.close p.value.inputDomain p.value.inputMetric x y (cast p.input.distance_eq.symm a) →
        ∃ z z' : Domain.Carrier p.output.D,
          ffiInvoke p v = .ok (.mk p.output.code (cast p.output.carrier_eq z)) ∧
          ffiInvoke p w = .ok (.mk p.output.code (cast p.output.carrier_eq z')) ∧
          MetricSpace.close p.value.outputDomain p.value.outputMetric z z' (cast p.output.distance_eq.symm b)) := by
  obtain ⟨_,hb,_,_⟩ := p.sound cert
  obtain ⟨b,mapped,hb',hm,hcompare⟩ := p.check_success dIn dOut (mapError_ok accepted)
  obtain ⟨a,ha⟩ : ∃ a, dIn.readDistance p.input = .ok a := by
    cases h : dIn.readDistance p.input with
    | error e => simp [Packed.map,h] at hm
    | ok a => exact ⟨a,rfl⟩
  obtain ⟨hIn,_⟩ := Value.readDistance_sound dIn p.input a ha
  obtain ⟨hOut,_⟩ := Value.readDistance_sound dOut p.output b hb'
  have hmap : ffiMap p dIn = .ok mapped := by simp [ffiMap,hm,Except.mapError]
  refine ⟨a,b,hIn,hOut,fun close => ?_⟩
  obtain ⟨z,z',r,hz,hz',hcode,_,_,hstable⟩ := p.native_stability cert v w dIn mapped x y a hx hy ha hmap close
  have h₁ : mapped.as p.output.distance = some (cast p.output.distance_eq r) := by
    rw [hcode]
    simp [Value.as]
  have h₂ : dOut.as p.output.distance = some b := by
    rw [hOut]
    simp [Value.as]
  refine ⟨z,z',hz,hz',?_⟩
  apply PackedSpace.compareDistance_sound p.outputSpace hb.1 hb.2 _ _ _ _ h₁ h₂ hcompare z z'
  change MetricSpace.close p.value.outputDomain p.value.outputMetric z z'
    (cast p.output.distance_eq.symm (cast p.output.distance_eq r))
  simpa only [cast_cast,cast_eq] using hstable

def PackedMeasurement.invoke (p : PackedMeasurement) (v : Value) : EIO Error Value :=
  match p.inputSpace.readMember v with
  | .ok x => runRelease (p.value.eval x)
  | .error e => throw e

/-- Successful invocation identifies the actual checked input and release,
    including when the result is an interactive handle rather than a
    finite-tape sampler output. -/
theorem PackedMeasurement.invoke_success (p : PackedMeasurement) (v : Value)
    (w u : Void IO.RealWorld) (a : Value) (he : p.invoke v w = .ok a u) :
    ∃ x, p.inputSpace.readMember v = .ok x ∧
      runRelease (p.value.eval x) w = .ok a u := by
  unfold PackedMeasurement.invoke at he
  cases hr : p.inputSpace.readMember v with
  | error e =>
    rw [hr] at he
    contradiction
  | ok x =>
    rw [hr] at he
    exact ⟨x,rfl,he⟩

/-- The same invocation correspondence applies to an already composed
    measurement; no assumption that it is a single packed leaf is needed. -/
theorem PackedMeasurement.invoke_refines (p : PackedMeasurement)
    (x : Domain.Carrier p.input.D) (hx : Domain.member p.value.inputDomain x)
    (sampler : Compact.Sampler Value) (hr : Release.Refines (p.value.eval x) sampler)
    (w : Void IO.RealWorld) (a : Value) (u : Void IO.RealWorld)
    (he : p.invoke (.mk p.input.code (cast p.input.carrier_eq x)) w = .ok a u) :
    ∃ tape rest, sampler.logical tape = some (a,rest) := by
  have hm := PackedSpace.readMember_encoded p.inputSpace x hx
  change p.inputSpace.readMember (.mk p.input.code (cast p.input.carrier_eq x)) = .ok x at hm
  unfold PackedMeasurement.invoke at he
  rw [hm] at he
  exact runRelease_refines hr w a u he

/-- Once a verified measurement's valid input has been encoded, native
    invocation introduces no additional application-level check. The only
    remaining effect is the buffered sampler and its entropy IO. Its law is
    normalized on this input; normalization is not a runtime or timing bound. -/
theorem packMeasurement_invoke (k : SpaceKey) (out : Code)
    (m : k.SamplerMeas out.denote) (x : Domain.Carrier k.D)
    (hx : Domain.member m.inputDomain x) :
    (packMeasurement k out m).invoke (.mk k.code (cast k.carrier_eq x)) =
      runRelease (do
        let a ← samplerRelease (m.eval x)
        return .mk out a) ∧ (m.eval x).Normalized := by
  have hr := PackedSpace.readMember_encoded (packMeasurement k out m).inputSpace x hx
  change (packMeasurement k out m).inputSpace.readMember (.mk k.code (cast k.carrier_eq x)) = .ok x at hr
  refine ⟨?_,m.normalized x hx⟩
  unfold PackedMeasurement.invoke
  rw [hr]
  rfl

/-- Both interactive constructors check membership and preserve the cursor
    in the same executable wrapper. The initializer only receives valid input. -/
private def packQueryable (s : PackedSpace)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee)
    (spawn : (x : Domain.Carrier s.kind.D) → Domain.member s.domain x → EIO Error PackedQueryable) : PackedMeasurement :=
  .ofInteractive s.kind (s.queryableProgram privacy spawn)

private theorem packQueryable_eval (s : PackedSpace) (privacy)
    (spawn : (x : Domain.Carrier s.kind.D) → Domain.member s.domain x → EIO Error PackedQueryable)
    (x : Domain.Carrier s.kind.D) (h : IO.FS.Handle) (cursor next : Compact.Cursor)
    (w u : Void IO.RealWorld) (q : PackedQueryable)
    (he : (show s.kind.Meas Value from (packQueryable s privacy spawn).value).eval x h cursor w =
      .ok (.queryable q,next) u) :
    next = cursor ∧ ∃ hx, spawn x hx w = .ok q u := by
  dsimp only [packQueryable,PackedSpace.queryableProgram] at he
  by_cases hx : s.kind.accepts s.domain x = true
  · rw [dite_eq_left hx,eioBind_apply] at he
    cases hs : spawn x (s.kind.accepts_sound s.domain x hx) w with
    | error e v => rw [hs] at he; contradiction
    | ok r v =>
      simp only [hs,eioPure_apply] at he
      cases he
      exact ⟨rfl,_,hs⟩
  · rw [dite_eq_right hx,eioThrow_apply] at he
    contradiction

/-- A fixed composition owns its budget without storing a report ledger. -/
@[no_expose] def packBudgetComposition (s : PackedSpace)
    (dIn : Metric.Distance s.kind.M) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee) : PackedMeasurement :=
  packQueryable s privacy (spawnBudgetQueryable s dIn initial charge)

/-- A fixed composition allocates exactly one slot and installs its
    reservation closure. This identifies the allocation even for nesting. -/
theorem packBudgetComposition_inputSpace (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee) :
    (packBudgetComposition s d initial charge privacy).inputSpace = s := by
  cases s
  rfl

theorem packBudgetComposition_map (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee)
    (key : (packBudgetComposition s d initial charge privacy).input = s.kind) (e : Metric.Distance s.kind.M) :
    (key ▸ (packBudgetComposition s d initial charge privacy).value : s.kind.Meas Value).map e =
      match privacy e with | some g => .ok g | none => .error .invalidDistance := by
  unfold packBudgetComposition packQueryable at *
  change (match privacy e with | some g => Except.ok g | none => Except.error Error.invalidDistance) = _
  rfl

theorem packBudgetComposition_eval_allocated (s : PackedSpace)
    (dIn : Metric.Distance s.kind.M) (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee)
    (x : Domain.Carrier s.kind.D) (valid : Domain.member s.domain x)
    (h : IO.FS.Handle) (cursor : Compact.Cursor) (w : Void IO.RealWorld) :
    ∃ hk : (packBudgetComposition s dIn initial charge privacy).input = s.kind,
      (show s.kind.Meas Value from hk ▸ (packBudgetComposition s dIn initial charge privacy).value).eval x h cursor w =
        (match Std.Mutex.new (BudgetSlot.initial initial) w with
        | .mk state u => .ok (.queryable (bindBudgetState s dIn charge x valid state),cursor) u) := by
  refine ⟨by unfold packBudgetComposition; rfl,?_⟩
  have hx : s.kind.accepts s.domain x = true :=
    @decide_eq_true _ (s.kind.domain.spec.memberDecidable s.domain x) valid
  dsimp only [packBudgetComposition,packQueryable,PackedSpace.queryableProgram]
  rw [dite_eq_left hx,eioBind_apply]
  unfold spawnBudgetQueryable
  rw [eioBind_apply]
  simp only [liftM,baseIOLift_apply]
  cases Std.Mutex.new (BudgetSlot.initial initial) w
  rfl

/-- Fixed-budget initialization opens the common release source and
    returns the handle bound to the new slot without consuming bytes. -/
theorem packBudgetComposition_runRelease (s : PackedSpace)
    (dIn : Metric.Distance s.kind.M) (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee)
    (x : Domain.Carrier s.kind.D) (valid : Domain.member s.domain x)
    (w v : Void IO.RealWorld) (h : IO.FS.Handle) (opened : Entropy.openSource w = .ok h v) :
    ∃ hk : (packBudgetComposition s dIn initial charge privacy).input = s.kind,
      runRelease ((show s.kind.Meas Value from hk ▸ (packBudgetComposition s dIn initial charge privacy).value).eval x) w =
        (match Std.Mutex.new (BudgetSlot.initial initial) v with
        | .mk state u => .ok (.queryable (bindBudgetState s dIn charge x valid state)) u) := by
  obtain ⟨hk,he⟩ := packBudgetComposition_eval_allocated s dIn initial charge privacy x valid h (Compact.cursor []) v
  refine ⟨hk,?_⟩
  rw [runRelease_open _ _ _ _ opened,he]

/-- Successful composition construction preserves the exact checked input,
    all descriptors, and the unused entropy cursor. -/
theorem packBudgetComposition_eval_stores (s : PackedSpace)
    (dIn : Metric.Distance s.kind.M) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee) :
    ∃ hk : (packBudgetComposition s dIn initial charge privacy).input = s.kind,
      ∀ (x : Domain.Carrier s.kind.D) (h : IO.FS.Handle) (cursor next : Compact.Cursor)
        (w u : Void IO.RealWorld) (q : PackedQueryable),
        (show s.kind.Meas Value from hk ▸ (packBudgetComposition s dIn initial charge privacy).value).eval x h cursor w =
          .ok (.queryable q,next) u →
        next = cursor ∧ ∃ hs : q.input = s, q.Stores (hs.symm ▸ x) := by
  refine ⟨by unfold packBudgetComposition; rfl,?_⟩
  intro x h cursor next w u q he
  obtain ⟨hc,hx,hs⟩ := packQueryable_eval s privacy _ x h cursor next w u q he
  unfold spawnBudgetQueryable at hs
  rw [eioBind_apply] at hs
  simp only [liftM,baseIOLift_apply] at hs
  cases hn : Std.Mutex.new (BudgetSlot.initial initial) w with
  | mk state v =>
    simp only [hn,eioPure_apply] at hs
    cases hs
    exact ⟨hc,rfl,rfl⟩

/-- The accountant used by a native fixed approximate-DP allocation. -/
def fixedDPCharge : List (Rat × Rat) → PrivacyGuarantee → Option (List (Rat × Rat)) :=
  fixedSlotCharge fun b g => fixedScalarSlotAllows b g.approxDPCost

def PackedSpace.FixedDPPolicy (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (slots : List (Rat × Rat)) : Prop :=
  (∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) → s.kind.Builtin →
    s.SerialPolicySound (fun e => match fixedApproxDPMap (fun e => s.covers e d) slots e with
      | some g => .ok g | none => .error .invalidDistance) d slots fixedDPCharge

theorem PackedSpace.fixedDPPolicy (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (slots : List (Rat × Rat)) : s.FixedDPPolicy d slots := by
  intro valid builtin e g x y mapped close Q reply normalized cost private' analyst n
  change (match fixedApproxDPMap (fun e => s.covers e d) slots e with
    | some g => Except.ok g | none => Except.error Error.invalidDistance) = .ok g at mapped
  by_cases cov : s.covers e d = true
  · have eq : PrivacyGuarantee.symmetric
        {approxDP := some ⟨Numerics.roundUp (scalarMixtureTotal slots).1,(scalarMixtureTotal slots).2⟩} = g :=
      by simpa [fixedApproxDPMap,approxDPBudgetMap,cov] using mapped
    subst g
    have close' := s.covers_sound builtin.1 builtin.2 e d cov x.val y.val close
    exact fixedScalarBudget_approxDP reply normalized cost slots valid x y (private' x y close') analyst n
  · simp [fixedApproxDPMap,approxDPBudgetMap,cov] at mapped

theorem packBudgetComposition_observation (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee)
    (policy : s.kind.Builtin → s.SerialPolicySound
      (fun e => match privacy e with | some g => .ok g | none => .error .invalidDistance) d initial charge) :
    let p := packBudgetComposition s d initial charge privacy
    FixedSerialObservation p.input p.value :=
  ⟨s,rfl,R,d,initial,charge,privacy,rfl,policy⟩

private abbrev packCheckedFixed (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee)
    (policy : s.kind.Builtin → s.SerialPolicySound
      (fun e => match privacy e with | some g => .ok g | none => .error .invalidDistance) d initial charge) : PackedMeasurement :=
  (packBudgetComposition s d initial charge privacy).withFixedObservation
    (packBudgetComposition_observation s d initial charge privacy policy)

@[no_expose] def packFixedDP (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) : PackedMeasurement :=
  packCheckedFixed s d slots fixedDPCharge (fixedApproxDPMap (fun e => s.covers e d) slots)
    (s.fixedDPPolicy d slots valid)

/-- Internal typed starts can still describe arbitrary initial slots.
    Only valid slots are tagged with the checked observation. -/
@[no_expose] def packFixedDPStart (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (slots : List (Rat × Rat)) : PackedMeasurement :=
  let p := packBudgetComposition s d slots fixedDPCharge (fixedApproxDPMap (fun e => s.covers e d) slots)
  {p with observation := if valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1 then
    (packFixedDP s d slots valid).observation else .uncheckedInteractive}

theorem packFixedDPStart_eq (s : PackedSpace) (d : Metric.Distance s.kind.M) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) :
    packFixedDPStart s d slots = packFixedDP s d slots valid := by
  unfold packFixedDPStart packFixedDP packCheckedFixed PackedMeasurement.withFixedObservation
    packBudgetComposition packQueryable
  dsimp only
  rw [dite_eq_left valid]

/-- The accountant used by a native fixed approximate-zCDP allocation. -/
def fixedZCDPCharge : List (Rat × Rat) → PrivacyGuarantee → Option (List (Rat × Rat)) :=
  fixedSlotCharge fun b g => fixedScalarSlotAllows b g.approxZCDPScalarCost

def PackedSpace.FixedZCDPPolicy (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (slots : List (Rat × Rat)) : Prop :=
  (∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) → s.kind.Builtin →
    s.SerialPolicySound (fun e => match fixedApproxZCDPMap (fun e => s.covers e d) slots e with
      | some g => .ok g | none => .error .invalidDistance) d slots fixedZCDPCharge

theorem PackedSpace.fixedZCDPPolicy (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (slots : List (Rat × Rat)) : s.FixedZCDPPolicy d slots := by
  intro valid builtin e g x y mapped close Q reply normalized cost private' analyst n
  change (match fixedApproxZCDPMap (fun e => s.covers e d) slots e with
    | some g => Except.ok g | none => Except.error Error.invalidDistance) = .ok g at mapped
  by_cases cov : s.covers e d = true
  · have eq : PrivacyGuarantee.symmetric
        {zcdp := some ⟨(scalarMixtureTotal slots).1,(scalarMixtureTotal slots).2⟩} = g :=
      by simpa [fixedApproxZCDPMap,approxZCDPBudgetMap,cov] using mapped
    subst g
    have close' := s.covers_sound builtin.1 builtin.2 e d cov x.val y.val close
    exact fixedScalarBudget_approxZCDP reply normalized cost slots valid x y (private' x y close') analyst n
  · simp [fixedApproxZCDPMap,approxZCDPBudgetMap,cov] at mapped

@[no_expose] def packFixedZCDP (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) : PackedMeasurement :=
  packCheckedFixed s d slots fixedZCDPCharge (fixedApproxZCDPMap (fun e => s.covers e d) slots)
    (s.fixedZCDPPolicy d slots valid)

theorem packFixedZCDP_eq (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) :
    let privacy := fixedApproxZCDPMap (fun e => s.covers e d) slots
    packFixedZCDP s d slots valid = (packBudgetComposition s d slots fixedZCDPCharge privacy).withFixedObservation
      (packBudgetComposition_observation s d slots fixedZCDPCharge privacy (s.fixedZCDPPolicy d slots valid)) := by
  unfold packFixedZCDP
  rfl

/-- Fixed approximate DP or zCDP allocations. -/
@[no_expose, export odp_lean_make_adaptive_composition]
def ffiMakeAdaptiveComposition (s : PackedSpace) (d budgets deltas : Value) (concentrated : UInt8) :
    Except UInt64 PackedMeasurement := (do
  let raw ← d.readDistance s.kind
  let xs ← budgets.read .f64Array
  let ys ← deltas.read .f64Array
  let some costs := xs.data.toList.mapM decodeFloat | throw .invalidDistance
  let some slacks := ys.data.toList.mapM decodeFloat | throw .invalidDistance
  if costs.length != slacks.length then throw .invalidDistance
  let dIn := cast s.kind.distance_eq.symm raw
  let slots := List.zip costs slacks
  if valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1 then
    if concentrated != 0 then return packFixedZCDP s dIn slots valid
    else return packFixedDP s dIn slots valid
  else throw .invalidDistance : Except Error PackedMeasurement).mapError Error.code

def PackedSpace.FixedRenyiPolicy (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (order : Numerics.Binary64) (slots : List (Rat × Rat)) : Prop :=
  ∀ alpha, Model.toRat? order = some alpha → 1 < alpha →
    (∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) → s.kind.Builtin →
    s.SerialPolicySound (fun e => match fixedApproxRenyiMap order (fun e => s.covers e d) slots e with
      | some g => .ok g | none => .error .invalidDistance)
      d slots (fixedSlotCharge (fixedApproxRenyiAllows order))

theorem PackedSpace.fixedRenyiPolicy (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (order : Numerics.Binary64) (slots : List (Rat × Rat)) : s.FixedRenyiPolicy d order slots := by
  intro alpha ha above valid builtin e g x y mapped close Q reply normalized cost private' analyst n
  change (match fixedApproxRenyiMap order (fun e => s.covers e d) slots e with
    | some g => Except.ok g | none => Except.error Error.invalidDistance) = .ok g at mapped
  let total := scalarMixtureTotal slots
  let table := { renyiCapTable #[order] ⟨#[total.1],rfl⟩ with delta := total.2 }
  by_cases cov : s.covers e d = true
  · have eq : PrivacyGuarantee.symmetric {renyi := some table.representation} = g :=
      by simpa [fixedApproxRenyiMap,cov,total,table] using mapped
    subst g
    have close' := s.covers_sound builtin.1 builtin.2 e d cov x.val y.val close
    have valid' : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1 :=
      fun b hb => ⟨(valid b hb).1,(valid b hb).2.1,(valid b hb).2.2.le⟩
    exact fixedApproxRenyi_view reply normalized cost order alpha ha above slots valid'
      x y (private' x y close') analyst n
  · simp [fixedApproxRenyiMap,cov] at mapped

@[no_expose] def packFixedRenyi (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (order : Numerics.Binary64) (slots : List (Rat × Rat)) {alpha : Rat}
    (decoded : Model.toRat? order = some alpha) (above : 1 < alpha)
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) : PackedMeasurement :=
  packCheckedFixed s d slots (fixedSlotCharge (fixedApproxRenyiAllows order))
    (fixedApproxRenyiMap order (fun e => s.covers e d) slots)
    (s.fixedRenyiPolicy d order slots alpha decoded above valid)

theorem packFixedRenyi_eq (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (order : Numerics.Binary64) (slots : List (Rat × Rat)) {alpha : Rat}
    (decoded : Model.toRat? order = some alpha) (above : 1 < alpha)
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) :
    let charge := fixedSlotCharge (fixedApproxRenyiAllows order)
    let privacy := fixedApproxRenyiMap order (fun e => s.covers e d) slots
    packFixedRenyi s d order slots decoded above valid =
      (packBudgetComposition s d slots charge privacy).withFixedObservation
        (packBudgetComposition_observation s d slots charge privacy
          (s.fixedRenyiPolicy d order slots alpha decoded above valid)) := by
  unfold packFixedRenyi
  rfl

/-- Fixed allocations at one public Rényi order. -/
@[no_expose, export odp_lean_make_adaptive_renyi]
def ffiMakeAdaptiveRenyi (s : PackedSpace) (d budgets deltas : Value) (orderBits : UInt64) :
    Except UInt64 PackedMeasurement := (do
  let raw ← d.readDistance s.kind
  let xs ← budgets.read .f64Array
  let ys ← deltas.read .f64Array
  let some costs := xs.data.toList.mapM decodeFloat | throw .invalidDistance
  let some slacks := ys.data.toList.mapM decodeFloat | throw .invalidDistance
  if costs.length != slacks.length then throw .invalidDistance
  let slots := costs.zip slacks
  let order := Numerics.ofFloat (Float.ofBits orderBits)
  match hOrder : Model.toRat? order with
  | none => throw .invalidDistance
  | some alpha =>
    if valid : 1 < alpha ∧ (∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) then
      let dIn := cast s.kind.distance_eq.symm raw
      return packFixedRenyi s dIn order slots hOrder valid.1 valid.2
    else throw .invalidDistance : Except Error PackedMeasurement).mapError Error.code

@[no_expose] def PackedQueryable.submit (q : PackedQueryable) (p : PackedMeasurement) :
    EIO Error Value := do
  -- Reserve the entire declared child guarantee before execution.
  -- Interactive releases own independent accounting state.
  if hk : p.input = q.input.kind then
    let m : q.input.kind.Meas Value := hk ▸ p.value
    EIO.ofExcept (q.input.kind.checkDescriptors m.inputDomain q.input.domain m.inputMetric q.input.metric)
    let a ← runReservedQuery (q.reserve m.map) (fun finish => monadLift finish)
      (fun _ => runRelease (m.eval q.data))
    match a with
    | some v => return v
    | none => throw .failedFunction
  else throw (p.input.mismatch q.input.kind)

/-- The native driver distinguishes a public preparation error, a denied
    reservation, and an authorized release with either outcome. Once
    authorized, both release outcomes execute the captured finalizer. -/
private theorem PackedQueryable.submit_apply (q : PackedQueryable) (p : PackedMeasurement)
    (hk : p.input = q.input.kind) (w : Void IO.RealWorld) :
    let m : q.input.kind.Meas Value := hk ▸ p.value
    q.submit p w = match q.input.kind.checkDescriptors m.inputDomain q.input.domain m.inputMetric q.input.metric with
      | .error e => .error e w
      | .ok () => match q.reserve m.map w with
        | .error e s => .error e s
        | .ok none s => .error .failedFunction s
        | .ok (some finish) s => match runRelease (m.eval q.data) s with
          | .ok a t => match finish t with | .mk _ u => .ok a u
          | .error e t => match finish t with | .mk _ u => .error e u := by
  dsimp only
  unfold PackedQueryable.submit
  rw [dite_eq_left hk,eioBind_apply]
  cases q.input.kind.checkDescriptors (hk ▸ p.value : q.input.kind.Meas Value).inputDomain
      q.input.domain (hk ▸ p.value : q.input.kind.Meas Value).inputMetric q.input.metric with
  | error e => rfl
  | ok v =>
    cases v
    simp only [EIO.ofExcept,eioPure_apply,eioBind_apply,runReservedQuery_apply]
    cases q.reserve (hk ▸ p.value : q.input.kind.Meas Value).map w with
    | error e s => rfl
    | ok token s =>
      cases token with
      | none => rfl
      | some f =>
        cases he : runRelease ((hk ▸ p.value : q.input.kind.Meas Value).eval q.data) s with
        | error e t => cases f t; simp [he,baseIOLift_apply]
        | ok a t => cases f t; simp [he,baseIOLift_apply,eioPure_apply]

/-- Transfer either declared outcome of the exact executable to the
    submitted result, after finalizing the actual reservation. The
    finalizer runs at the body trace's returned world, not its input world. -/
private theorem PackedQueryable.submit_declared (q : PackedQueryable) (p : PackedMeasurement)
    (hk : p.input = q.input.kind) (w : NativeSession.World)
    (body : Release (Except Error Value)) (finish : BaseIO Unit)
    (s t : NativeSession.Frame) (u : NativeSession.World) (a : Except Error Value)
    (invoke : NativeSession.World)
    (opened : Entropy.openSource invoke = .ok s.handle s.world)
    (fresh : s.cursor = Compact.cursor []) (step : NativeSession.goes body s a t)
    (finished : finish t.world = .mk () u)
    (checked : let m : q.input.kind.Meas Value := hk ▸ p.value
      q.input.kind.checkDescriptors m.inputDomain q.input.domain m.inputMetric q.input.metric = .ok () ∧
      m.eval q.data = body.raiseOutcome ∧ q.reserve m.map w = .ok (some finish) invoke) :
    q.submit p w = (match a with | .ok v => .ok v u | .error e => .error e u) := by
  obtain ⟨desc,eval,reserved⟩ := checked
  have released := NativeSession.outcome_of_goes opened fresh step
  rw [q.submit_apply p hk w]
  dsimp only
  rw [desc,reserved,eval,runRelease_raiseOutcome]
  change (match runReleaseOutcome body invoke with
    | .ok v z => EST.Out.ok v (finish z).state
    | .error e z => EST.Out.error e (finish z).state) = _
  cases a <;> rw [released] <;> simp only [finished]

#print axioms PackedQueryable.submit_declared

/-- The fixed-budget closure checks the public map and uses the shared
    reservation driver, but stores no report ledger. -/
private theorem bindBudgetState_reserve_apply (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (charge : R → PrivacyGuarantee → Option R)
    (x : Domain.Carrier s.kind.D) (hx : Domain.member s.domain x)
    (state : Std.Mutex (BudgetSlot R)) (m : Metric.Distance s.kind.M → Except Error PrivacyGuarantee)
    (w : Void IO.RealWorld) :
    (bindBudgetState s d charge x hx state).reserve m w = match m d with
      | .error e => .error e w
      | .ok g => match reserveBudgetQuery state charge g w with
        | .mk finish u => .ok finish u := by
  unfold bindBudgetState
  cases hd : m d <;> simp only [hd,eioBind_apply,EIO.ofExcept,eioPure_apply,eioThrow_apply,liftM,baseIOLift_apply]

/-- The actual checked fixed-budget submission. The release appears only
    after a successful reservation, with a finalizer in both branches. -/
theorem bindBudgetState_submit_apply (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (charge : R → PrivacyGuarantee → Option R)
    (x : Domain.Carrier s.kind.D) (hx : Domain.member s.domain x)
    (state : Std.Mutex (BudgetSlot R)) (p : PackedMeasurement)
    (hk : p.input = s.kind) (w : Void IO.RealWorld) :
    let m : s.kind.Meas Value := hk ▸ p.value
    (bindBudgetState s d charge x hx state).submit p w =
      match s.kind.checkDescriptors m.inputDomain s.domain m.inputMetric s.metric with
      | .error e => .error e w
      | .ok () => match m.map d with
        | .error e => .error e w
        | .ok g => match reserveBudgetQuery state charge g w with
          | .mk none u => .error .failedFunction u
          | .mk (some finish) u => match runRelease (m.eval x) u with
            | .ok a t => match finish t with | .mk _ v => .ok a v
            | .error e t => match finish t with | .mk _ v => .error e v := by
  rw [PackedQueryable.submit_apply (bindBudgetState s d charge x hx state) p hk w]
  dsimp only
  erw [bindBudgetState_reserve_apply s d charge x hx state (hk ▸ p.value : s.kind.Meas Value).map w]
  simp only [bindBudgetState]
  let m : s.kind.Meas Value := hk ▸ p.value
  cases s.kind.checkDescriptors m.inputDomain s.domain m.inputMetric s.metric with
  | error e => rfl
  | ok a =>
    cases a
    cases m.map d with
    | error e => rfl
    | ok g =>
      cases eq : reserveBudgetQuery state charge g w with
      | mk token u =>
        cases token with
        | none => simp [eq]
        | some finish => simp [eq]; rfl

/-- A successful submission identifies the measurement's input key. -/
theorem PackedQueryable.submit_key (q : PackedQueryable) (p : PackedMeasurement)
    (w u : Void IO.RealWorld) (a : Value) (he : q.submit p w = .ok a u) :
    p.input = q.input.kind := by
  by_cases hk : p.input = q.input.kind
  · exact hk
  · unfold PackedQueryable.submit at he
    rw [dite_eq_right hk,eioThrow_apply] at he
    contradiction

private theorem PackedQueryable.submit_success (q : PackedQueryable) (p : PackedMeasurement)
    (hk : p.input = q.input.kind) (w u : Void IO.RealWorld) (a : Value)
    (he : q.submit p w = .ok a u) :
    let m : q.input.kind.Meas Value := hk ▸ p.value
    q.input.kind.checkDescriptors m.inputDomain q.input.domain m.inputMetric q.input.metric = .ok () ∧
    ∃ finish s t, q.reserve m.map w = .ok (some finish) s ∧
      runRelease (m.eval q.data) s = .ok a t ∧ finish t = .mk () u := by
  rw [q.submit_apply p hk w] at he
  dsimp only at he
  split at he
  · contradiction
  · rename_i hc
    split at he
    · contradiction
    · contradiction
    · rename_i finish s hr
      split at he
      · rename_i b t hrelease
        cases hf : finish t with
        | mk val v =>
          cases val
          rw [hf] at he
          cases he
          exact ⟨hc,finish,s,t,hr,hrelease,hf⟩
      · contradiction

/-- A successful native submission passes the actual descriptor check and
    returns an observation of the packed release's sampler. This does not
    assert a probability law for the entropy source. -/
theorem PackedQueryable.submit_refines (q : PackedQueryable) (p : PackedMeasurement)
    (hk : p.input = q.input.kind) (x : Domain.Carrier q.input.kind.D) (hx : q.Stores x)
    (sampler : Compact.Sampler Value)
    (hr : Release.Refines ((show q.input.kind.Meas Value from hk ▸ p.value).eval x) sampler)
    (w u : Void IO.RealWorld) (a : Value)
    (he : q.submit p w = .ok a u) :
    (let m : q.input.kind.Meas Value := hk ▸ p.value
     q.input.kind.checkDescriptors m.inputDomain q.input.domain m.inputMetric q.input.metric = .ok ()) ∧
    ∃ tape rest, sampler.logical tape = some (a,rest) := by
  change q.data = x at hx
  subst x
  obtain ⟨hc,_,s,t,_,hrelease,_⟩ := q.submit_success p hk w u a he
  exact ⟨hc,runRelease_refines hr s a t hrelease⟩

/-- A verified leaf submitted to a built-in queryable runs on the same
    valid input as the typed measurement. The finite-tape observation and
    normalization follow from the leaf's existing certificates. -/
theorem PackedQueryable.submit_verified_refines (q : PackedQueryable) (out : Code)
    (m : q.input.kind.SamplerMeas out.denote) (x : Domain.Carrier q.input.kind.D)
    (hx : q.Stores x) (hd : q.input.kind.domain ≠ .host) (hm : q.input.kind.metric ≠ .host)
    (w u : Void IO.RealWorld) (a : Value)
    (he : q.submit (packMeasurement q.input.kind out m) w = .ok a u) :
    (∃ tape rest, (Compact.Sampler.map (Value.mk out) (m.eval x)).logical tape = some (a,rest)) ∧
      (m.eval x).Normalized := by
  obtain ⟨hk,hr⟩ := packMeasurement_eval_refines q.input.kind out m x
  obtain ⟨hc,hout⟩ := q.submit_refines _ hk x hx _ hr w u a he
  change q.input.kind.checkDescriptors m.inputDomain q.input.domain m.inputMetric q.input.metric = .ok () at hc
  obtain ⟨hd',_⟩ := q.input.kind.checkDescriptors_sound hd hm _ _ _ _ hc
  refine ⟨hout,m.normalized x ?_⟩
  rw [hd']
  exact q.stored_member x hx

/-- A successful submission of any certified one-shot computation has a
    normalized typed interpretation at the stored input. This is a local
    release fact, not a claim about the enclosing adaptive transcript. -/
theorem PackedQueryable.submit_certified_refines (q : PackedQueryable) (p : PackedMeasurement)
    (cert : p.certified) (hk : p.input = q.input.kind)
    (x : Domain.Carrier q.input.kind.D) (hx : q.Stores x)
    (w u : Void IO.RealWorld) (a : Value) (he : q.submit p w = .ok a u) :
    ∃ m : q.input.kind.SamplerMeas Value,
      q.input.kind.MeasurementRefines (hk ▸ p.value) m ∧ (m.eval x).Normalized ∧
      ∃ tape rest, (m.eval x).logical tape = some (a,rest) := by
  obtain ⟨hb,_,m,hm⟩ := p.sound cert
  let t : q.input.kind.SamplerMeas Value := hk ▸ m
  have ht : q.input.kind.MeasurementRefines (hk ▸ p.value) t := hm.rekey hk
  obtain ⟨hc,hout⟩ := q.submit_refines p hk x hx _ (ht.eval x) w u a he
  have hkey : q.input.kind.Builtin := hk ▸ hb
  obtain ⟨hd,_⟩ := q.input.kind.checkDescriptors_sound hkey.1 hkey.2 _ _ _ _ hc
  exact ⟨t,ht,t.normalized x (ht.domain ▸ hd.symm ▸ q.stored_member x hx),hout⟩

@[no_expose, export odp_lean_queryable_eval]
def ffiQueryableEval (v : Value) (p : PackedMeasurement) : EIO UInt64 Value :=
  EIO.adapt Error.code (match v with
    | .queryable q => q.submit p
    | _ => throw .type)


/-- Success at the exported entry point comes from a genuine queryable
    submission. Error-code conversion cannot introduce a successful value. -/
theorem ffiQueryableEval_bound (q : PackedQueryable) (p : PackedMeasurement) :
    ffiQueryableEval (.queryable q) p = EIO.adapt Error.code (q.submit p) := by
  unfold ffiQueryableEval
  rfl

theorem ffiQueryableEval_success (v : Value) (p : PackedMeasurement)
    (w u : Void IO.RealWorld) (a : Value) (he : ffiQueryableEval v p w = .ok a u) :
    ∃ q, v = .queryable q ∧ q.submit p w = .ok a u := by
  unfold ffiQueryableEval at he
  have hs := eioAdapt_success _ _ _ _ _ he
  cases v with
  | queryable q => exact ⟨q,rfl,hs⟩
  | _ =>
    change (throw Error.type : EIO Error Value) w = _ at hs
    rw [eioThrow_apply] at hs
    contradiction

/-- Construct an uncapped odometer. Its queryable records public maps before
    invoking any child, including children whose release fails. -/
@[no_expose, export odp_lean_make_odometer]
def ffiMakeOdometer (s : PackedSpace) : Value :=
  .odometer ⟨s,none⟩

@[no_expose, export odp_lean_make_odometer_at]
def ffiMakeOdometerAt (s : PackedSpace) (d : Value) : Except UInt64 Value := (do
  let raw ← d.readDistance s.kind
  return .odometer ⟨s,some (cast s.kind.distance_eq.symm raw)⟩ :
    Except Error Value).mapError Error.code

/-- Once the public radius check passes, the live snapshot is the only
    input to the accounting report, even while a release is in flight. -/
theorem PackedOdometer.report_apply (o : PackedOdometer)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (d : Metric.Distance o.input.kind.M)
    (hd : o.covers d = true)
    (w : Void IO.RealWorld) :
    o.report state d w = match mutexSnapshot state (fun slot => slot.budget.2) w with
      | .mk maps v => EIO.ofExcept (reportBudgetLedger maps (· d)) v := by
  unfold PackedOdometer.report
  simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    eioBind_apply, liftM, baseIOLift_apply]

/-- Preparation is public and successful preparation is pure at the Lean
    IO boundary. The same prepared map and cost go to the atomic commit. -/
theorem PackedOdometer.reserve_apply (o : PackedOdometer)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (m : o.ChildMap)
    (w : Void IO.RealWorld) :
    o.reserve prepare charge state m w = match prepare m with
      | .error e => .error e w
      | .ok c => match reserveBudgetQuery state (recordBudgetCharge charge) (c,m) w with
        | .mk finish v => .ok finish v := by
  unfold PackedOdometer.reserve
  cases prepare m <;>
    simp only [eioBind_apply,EIO.ofExcept,eioPure_apply,eioThrow_apply,liftM,baseIOLift_apply]

/-- The returned handle closes over the very allocation requested by spawn.
    Freshness and initialization of that allocation are runtime contracts. -/
theorem PackedOdometer.spawn_allocated (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x) (initial : R)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (w u : Void IO.RealWorld) (q : PackedQueryable)
    (he : o.spawn x hx initial prepare charge w = .ok q u) :
    ∃ state, Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap))) w = .mk state u ∧
      q = o.bindState x hx prepare charge state := by
  unfold PackedOdometer.spawn at he
  rw [eioBind_apply] at he
  simp only [liftM,baseIOLift_apply] at he
  cases hn : Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap))) w with
  | mk state v =>
    simp only [hn,eioPure_apply] at he
    cases he
    exact ⟨state,rfl,rfl⟩

/-- Spawning an odometer retains the exact checked input and public space. -/
theorem PackedOdometer.spawn_stores (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x) (initial : R)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (w u : Void IO.RealWorld) (q : PackedQueryable)
    (he : o.spawn x hx initial prepare charge w = .ok q u) :
    ∃ hs : q.input = o.input, q.Stores (hs.symm ▸ x) := by
  obtain ⟨_,_,rfl⟩ := o.spawn_allocated x hx initial prepare charge w u q he
  exact ⟨rfl,rfl⟩

@[no_expose] def PackedOdometer.invoke (o : PackedOdometer) (v : Value) : EIO Error Value := do
  match h : o.input.readMember v with
  | .error e => throw e
  | .ok x =>
    let hx := (PackedSpace.readMember_sound o.input v x h).2
    return .queryable (← o.spawn x hx () (fun _ => .ok ()) (fun _ _ => some ()))

/-- Direct odometer invocation binds the checked input to the exact
    allocation returned by the native initializer. -/
theorem PackedOdometer.invoke_allocated (o : PackedOdometer) (v : Value)
    (w u : Void IO.RealWorld) (q : PackedQueryable)
    (he : o.invoke v w = .ok (.queryable q) u) :
    ∃ x, ∃ checked : o.input.readMember v = .ok x,
      ∃ cell, Std.Mutex.new (BudgetSlot.initial ((),([] : List o.ChildMap))) w = .mk cell u ∧
        q = o.bindState x (PackedSpace.readMember_sound o.input v x checked).2
          (fun _ => .ok ()) (fun _ _ => some ()) cell := by
  generalize hi : o.invoke v = action at he
  unfold PackedOdometer.invoke at hi
  split at hi
  · subst action
    rw [eioThrow_apply] at he
    contradiction
  · rename_i x hx
    subst action
    rw [eioBind_apply] at he
    cases hs : o.spawn x (PackedSpace.readMember_sound o.input v x hx).2 ()
      (fun _ => .ok ()) (fun _ _ => some ()) w with
    | error e t =>
      rw [hs] at he
      contradiction
    | ok r t =>
      simp only [hs,eioPure_apply] at he
      cases he
      exact ⟨x,hx,o.spawn_allocated _ _ _ _ _ _ _ _ hs⟩

/-- Direct odometer invocation retains the value certified by the actual
    interchange and membership check. -/
theorem PackedOdometer.invoke_stores (o : PackedOdometer) (v : Value)
    (w u : Void IO.RealWorld) (q : PackedQueryable)
    (he : o.invoke v w = .ok (.queryable q) u) :
    ∃ x, o.input.readMember v = .ok x ∧
      ∃ hs : q.input = o.input, q.Stores (hs.symm ▸ x) := by
  obtain ⟨x,hx,_,_,rfl⟩ := o.invoke_allocated v w u q he
  exact ⟨x,hx,rfl,rfl⟩

@[no_expose, export odp_lean_odometer_invoke]
def ffiOdometerInvoke (o v : Value) : EIO UInt64 Value :=
  EIO.adapt Error.code (match o with
    | .odometer meter => meter.invoke v
    | _ => throw .type)

/-- The FFI entry decodes to the same odometer initializer; retaining
    an alias to the returned handle does not run this initializer again. -/
theorem ffiOdometerInvoke_bound (o : PackedOdometer) (v : Value) :
    ffiOdometerInvoke (.odometer o) v = EIO.adapt Error.code (o.invoke v) := by
  unfold ffiOdometerInvoke
  rfl

/-- A successful exported invocation identifies the live odometer cell.
    Its initial slot is empty and its bound admission is uncapped. -/
theorem ffiOdometerInvoke_allocated (o : PackedOdometer) (v : Value) (w u : Void IO.RealWorld)
    (q : PackedQueryable) (he : ffiOdometerInvoke (.odometer o) v w = .ok (.queryable q) u) :
    ∃ x, ∃ checked : o.input.readMember v = .ok x,
      ∃ cell, Std.Mutex.new (BudgetSlot.initial ((),([] : List o.ChildMap))) w = .mk cell u ∧
        q = o.bindState x (PackedSpace.readMember_sound o.input v x checked).2
          (fun _ => .ok ()) (fun _ _ => some ()) cell := by
  rw [ffiOdometerInvoke_bound] at he
  exact o.invoke_allocated v w u q (eioAdapt_success _ _ _ _ _ he)

/-- A successful native odometer entry point retains the input and
    descriptors from the checked decoding, without exposing that input. -/
theorem ffiOdometerInvoke_stores (o v : Value) (w u : Void IO.RealWorld)
    (q : PackedQueryable) (he : ffiOdometerInvoke o v w = .ok (.queryable q) u) :
    ∃ meter, o = .odometer meter ∧ ∃ x, meter.input.readMember v = .ok x ∧
      ∃ hs : q.input = meter.input, q.Stores (hs.symm ▸ x) := by
  unfold ffiOdometerInvoke at he
  have hs := eioAdapt_success _ _ _ _ _ he
  cases o with
  | odometer meter => exact ⟨meter,rfl,meter.invoke_stores v w u q hs⟩
  | _ =>
    change (throw Error.type : EIO Error Value) w = _ at hs
    rw [eioThrow_apply] at hs
    contradiction

/-- The returned parameters are realized accounting, not a uniform
    privacy guarantee for the adaptively selected transcript. -/
@[no_expose, export odp_lean_odometer_privacy_loss]
def ffiOdometerPrivacyLoss (v d : Value) : EIO UInt64 Value := EIO.adapt Error.code (do
  let .queryable q := v | throw .type
  let some report := q.privacyLoss | throw .type
  let raw ← EIO.ofExcept (d.readDistance q.input.kind)
  let g ← report (cast q.input.kind.distance_eq.symm raw)
  return .realizedLoss g)

/-- Once the distance has been decoded, the exported report uses the
    same mutex as the bound handle. The ABI adds only result tagging and
    error-code conversion to the accounting action. -/
theorem PackedOdometer.ffiReport_bound (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (d : Value)
    (raw : o.input.kind.distance.denote) (hd : d.readDistance o.input.kind = .ok raw) :
    ffiOdometerPrivacyLoss (.queryable (o.bindState x hx prepare charge state)) d =
      EIO.adapt Error.code (do
        let g ← o.report state (cast o.input.kind.distance_eq.symm raw)
        return .realizedLoss g) := by
  unfold ffiOdometerPrivacyLoss
  change EIO.adapt Error.code (do
    let r ← EIO.ofExcept (d.readDistance o.input.kind)
    let g ← o.report state (cast o.input.kind.distance_eq.symm r)
    return Value.realizedLoss g) = _
  rw [hd]
  rfl

/-- The FFI tagging and error conversion are applied to the public
    calculation from a single native ledger snapshot. -/
theorem PackedOdometer.ffiReport_snapshot (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (d : Value)
    (raw : o.input.kind.distance.denote) (hd : d.readDistance o.input.kind = .ok raw)
    (covered : o.covers (cast o.input.kind.distance_eq.symm raw) = true) (w : Void IO.RealWorld) :
    ffiOdometerPrivacyLoss (.queryable (o.bindState x hx prepare charge state)) d w =
      match mutexSnapshot state (fun slot => slot.budget.2) w with
      | .mk maps u => EIO.ofExcept
        (((reportBudgetLedger maps (· (cast o.input.kind.distance_eq.symm raw))).map Value.realizedLoss).mapError Error.code) u := by
  rw [o.ffiReport_bound x hx prepare charge state d raw hd]
  unfold EIO.adapt
  rw [eioBind_apply,o.report_apply state _ covered w]
  cases mutexSnapshot state (fun slot => slot.budget.2) w with
  | mk maps u =>
    dsimp only
    cases reportBudgetLedger maps (· (cast o.input.kind.distance_eq.symm raw)) <;> rfl

/-- A filter may only restrict the odometer's configured radius. -/
@[no_expose] def PackedOdometer.filterDistance (o : PackedOdometer) (d : Value) :
    Except Error (Metric.Distance o.input.kind.M) := do
  let raw ← d.readDistance o.input.kind
  let dIn := cast o.input.kind.distance_eq.symm raw
  if !o.covers dIn then throw .invalidDistance
  return dIn

/-- Routing a subsequent submission to the child uses the same slot,
    checked input and configured charge as `bindState`. The restriction
    changes only what can be reported, not which submit path runs. -/
theorem PackedOdometer.bindFilterState_submit (o : PackedOdometer)
    (d : Metric.Distance o.input.kind.M) (x : Domain.Carrier o.input.kind.D)
    (hx : Domain.member o.input.domain x) (charge : R → PrivacyGuarantee → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (p : PackedMeasurement) :
    (o.bindFilterState d x hx charge state).submit p = (o.bindState x hx (· d) charge state).submit p := by
  unfold PackedQueryable.submit PackedOdometer.bindFilterState PackedOdometer.bindState
    PackedOdometer.reserve PackedOdometer.restrict
  rfl

/-- An exported filter report uses its restricted public radius and
    reads the exact cell captured by the filter handle. -/
theorem PackedOdometer.ffiFilterReport_snapshot (o : PackedOdometer)
    (radius : Metric.Distance o.input.kind.M) (x : Domain.Carrier o.input.kind.D)
    (hx : Domain.member o.input.domain x) (charge : R → PrivacyGuarantee → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (d : Value)
    (raw : o.input.kind.distance.denote) (hd : d.readDistance o.input.kind = .ok raw)
    (covered : o.input.covers (cast o.input.kind.distance_eq.symm raw) radius = true)
    (w : Void IO.RealWorld) :
    ffiOdometerPrivacyLoss (.queryable (o.bindFilterState radius x hx charge state)) d w =
      match mutexSnapshot state (fun slot => slot.budget.2) w with
      | .mk maps u => EIO.ofExcept
        (((reportBudgetLedger maps (· (cast o.input.kind.distance_eq.symm raw))).map Value.realizedLoss).mapError Error.code) u := by
  exact (o.restrict radius).ffiReport_snapshot x hx (· radius) charge state d raw hd covered w

/-- The public argument check used by a bound filter report. The input is
    the raw ABI value, so both decoding and radius errors remain visible. -/
def PackedOdometer.filterReportDistance (o : PackedOdometer)
    (radius : Metric.Distance o.input.kind.M) (distance : Value) : Except Error (Metric.Distance o.input.kind.M) := do
  let raw ← distance.readDistance o.input.kind
  let d := cast o.input.kind.distance_eq.symm raw
  if o.input.covers d radius then .ok d else .error .invalidDistance

/-- The exact exported report on a bound filter, including both public
    rejection branches. An argument error does not take a mutex snapshot. -/
theorem PackedOdometer.ffiFilterReport_apply (o : PackedOdometer)
    (radius : Metric.Distance o.input.kind.M) (x : Domain.Carrier o.input.kind.D)
    (hx : Domain.member o.input.domain x) (charge : R → PrivacyGuarantee → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (distance : Value) (w : Void IO.RealWorld) :
    ffiOdometerPrivacyLoss (.queryable (o.bindFilterState radius x hx charge state)) distance w =
      match o.filterReportDistance radius distance with
      | .error e => EIO.ofExcept (.error (Error.code e)) w
      | .ok d => match mutexSnapshot state (fun slot => slot.budget.2) w with
        | .mk maps u => EIO.ofExcept (((reportBudgetLedger maps (· d)).map Value.realizedLoss).mapError Error.code) u := by
  cases decoded : distance.readDistance o.input.kind with
  | error e =>
    unfold ffiOdometerPrivacyLoss
    change EIO.adapt Error.code (do
      let raw ← EIO.ofExcept (distance.readDistance o.input.kind)
      let loss ← (o.restrict radius).report state (cast o.input.kind.distance_eq.symm raw)
      pure (Value.realizedLoss loss)) w = _
    rw [decoded]
    simp only [filterReportDistance,decoded]
    rfl
  | ok raw =>
    cases allowed : o.input.covers (cast o.input.kind.distance_eq.symm raw) radius with
    | false =>
      unfold PackedOdometer.bindFilterState
      rw [(o.restrict radius).ffiReport_bound x hx (· radius) charge state distance raw decoded]
      have notCovered : (o.restrict radius).covers (cast o.input.kind.distance_eq.symm raw) = false := allowed
      have stopped : (o.restrict radius).report state (cast o.input.kind.distance_eq.symm raw) =
          throw Error.invalidDistance := by
        unfold PackedOdometer.report
        rw [notCovered]
        rfl
      erw [stopped]
      simp only [filterReportDistance,decoded,Bind.bind,Except.bind,allowed]
      rfl
    | true =>
      rw [o.ffiFilterReport_snapshot radius x hx charge state distance raw decoded allowed w]
      simp only [filterReportDistance,decoded,Bind.bind,Except.bind,allowed,↓reduceIte]

/-- A malformed or out-of-radius argument returns at the original world,
    without obtaining a snapshot of the filter ledger. -/
theorem PackedOdometer.ffiFilterReport_error (o : PackedOdometer)
    (radius : Metric.Distance o.input.kind.M) (x : Domain.Carrier o.input.kind.D)
    (hx : Domain.member o.input.domain x) (charge : R → PrivacyGuarantee → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (distance : Value) (w : Void IO.RealWorld)
    (e : Error) (rejected : o.filterReportDistance radius distance = .error e) :
    ffiOdometerPrivacyLoss (.queryable (o.bindFilterState radius x hx charge state)) distance w =
      .error (Error.code e) w := by
  rw [o.ffiFilterReport_apply radius x hx charge state distance w,rejected]
  rfl

/-- A raw filter program for an arbitrary charge and map. Checked ABI
    constructors must attach a policy for this exact executable. -/
@[no_expose] def packOdometerFilter (o : PackedOdometer)
    (dIn : Metric.Distance o.input.kind.M) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee) : PackedMeasurement :=
  packQueryable o.input privacy (fun x hx =>
    (o.restrict dIn).spawn x hx initial (fun m => m dIn) charge)

private theorem packOdometerFilter_observation (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee)
    (policy : o.input.kind.Builtin → o.input.SerialPolicySound
      (fun e => match privacy e with | some g => .ok g | none => .error .invalidDistance)
      d initial charge) :
    FilterSerialObservation (packOdometerFilter o d initial charge privacy).input
      (packOdometerFilter o d initial charge privacy).value :=
  ⟨o,rfl,R,d,initial,charge,privacy,rfl,policy⟩

@[no_expose] private def packCheckedFilter (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee)
    (policy : o.input.kind.Builtin → o.input.SerialPolicySound
      (fun e => match privacy e with | some g => .ok g | none => .error .invalidDistance)
      d initial charge) : PackedMeasurement :=
  (packOdometerFilter o d initial charge privacy).withFilterObservation
    (packOdometerFilter_observation o d initial charge privacy policy)

theorem packOdometerFilter_inputSpace (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee) :
    (packOdometerFilter o d initial charge privacy).inputSpace = o.input := by
  cases o
  cases ‹PackedSpace›
  rfl

theorem packOdometerFilter_map (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee)
    (key : (packOdometerFilter o d initial charge privacy).input = o.input.kind)
    (e : Metric.Distance o.input.kind.M) :
    (key ▸ (packOdometerFilter o d initial charge privacy).value : o.input.kind.Meas Value).map e =
      match privacy e with | some g => .ok g | none => .error .invalidDistance := by
  unfold packOdometerFilter packQueryable at *
  change (match privacy e with | some g => Except.ok g | none => Except.error Error.invalidDistance) = _
  rfl

/-- The initializer allocates a fresh slot without advancing the shared
    cursor (which need not be empty inside a product release). -/
theorem packOdometerFilter_eval_allocated (o : PackedOdometer)
    (dIn : Metric.Distance o.input.kind.M) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee)
    (x : Domain.Carrier o.input.kind.D) (valid : Domain.member o.input.domain x)
    (h : IO.FS.Handle) (c : Compact.Cursor) (v : Void IO.RealWorld) :
    ∃ hk : (packOdometerFilter o dIn initial charge privacy).input = o.input.kind,
      (show o.input.kind.Meas Value from hk ▸ (packOdometerFilter o dIn initial charge privacy).value).eval x h c v =
        (match Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap))) v with
        | .mk state u => .ok (.queryable (o.bindFilterState dIn x valid charge state),c) u) := by
  refine ⟨by unfold packOdometerFilter; rfl,?_⟩
  have hx : o.input.kind.accepts o.input.domain x = true :=
    @decide_eq_true _ (o.input.kind.domain.spec.memberDecidable o.input.domain x) valid
  dsimp only [packOdometerFilter,packQueryable,PackedSpace.queryableProgram]
  rw [dite_eq_left hx,eioBind_apply]
  unfold PackedOdometer.spawn
  rw [eioBind_apply]
  simp only [liftM,baseIOLift_apply]
  cases hnew : Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap))) v
  simp only [eioPure_apply]
  unfold PackedOdometer.bindFilterState
  exact congrArg (fun out => EST.Out.ok (Value.queryable
    ((o.restrict dIn).bindState x valid (fun m => m dIn) charge out.val),c) out.state) hnew

/-- Forward initialization equation for a checked filter. A successful
    source opening is sufficient; the initializer consumes no bytes. -/
theorem packOdometerFilter_runRelease (o : PackedOdometer)
    (dIn : Metric.Distance o.input.kind.M) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee)
    (x : Domain.Carrier o.input.kind.D) (valid : Domain.member o.input.domain x)
    (w v : Void IO.RealWorld) (h : IO.FS.Handle) (opened : Entropy.openSource w = .ok h v) :
    ∃ hk : (packOdometerFilter o dIn initial charge privacy).input = o.input.kind,
      runRelease ((show o.input.kind.Meas Value from hk ▸ (packOdometerFilter o dIn initial charge privacy).value).eval x) w =
        (match Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap))) v with
        | .mk state u => .ok (.queryable (o.bindFilterState dIn x valid charge state)) u) := by
  obtain ⟨key,he⟩ := packOdometerFilter_eval_allocated o dIn initial charge privacy x valid h (Compact.cursor []) v
  refine ⟨key,?_⟩
  rw [runRelease_open _ _ _ _ opened,he]

/-- Filter construction preserves the checked input, its public space,
    and the unused entropy cursor. -/
theorem packOdometerFilter_eval_stores (o : PackedOdometer)
    (dIn : Metric.Distance o.input.kind.M) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee) :
    ∃ hk : (packOdometerFilter o dIn initial charge privacy).input = o.input.kind,
      ∀ (x : Domain.Carrier o.input.kind.D) (h : IO.FS.Handle) (cursor next : Compact.Cursor)
        (w u : Void IO.RealWorld) (q : PackedQueryable),
        (show o.input.kind.Meas Value from hk ▸ (packOdometerFilter o dIn initial charge privacy).value).eval x h cursor w =
          .ok (.queryable q,next) u →
        next = cursor ∧ ∃ hs : q.input = o.input, q.Stores (hs.symm ▸ x) := by
  refine ⟨by unfold packOdometerFilter; rfl,?_⟩
  intro x h cursor next w u q he
  obtain ⟨hc,_,hs⟩ := packQueryable_eval o.input privacy _ x h cursor next w u q he
  exact ⟨hc,(o.restrict dIn).spawn_stores _ _ _ _ _ _ _ _ hs⟩

/-- Submitting a built-in filter to a parent allocates a new child on the
    parent's exact stored input after the parent's reservation. The returned
    child closes over that allocation, not the parent's state. The allocation
    primitive's freshness is a runtime contract, not an equality of pointers
    established by Lean. -/
theorem PackedQueryable.submit_odometerFilter (parent : PackedQueryable) (o : PackedOdometer)
    (hd : parent.input.kind.domain ≠ .host) (hm : parent.input.kind.metric ≠ .host)
    (dIn : Metric.Distance o.input.kind.M) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee)
    (x : Domain.Carrier parent.input.kind.D) (hx : parent.Stores x)
    (w u : Void IO.RealWorld) (child : PackedQueryable)
    (he : parent.submit (packOdometerFilter o dIn initial charge privacy) w = .ok (.queryable child) u) :
    ∃ space : parent.input = o.input,
      ∃ (valid : Domain.member o.input.domain (space ▸ x)), ∃ state s t,
        Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap))) s = .mk state t ∧
        child = o.bindFilterState dIn (space ▸ x) valid charge state := by
  have hk := parent.submit_key (packOdometerFilter o dIn initial charge privacy) w u (.queryable child) he
  obtain ⟨hcheck,_,s,t,_,hr,_⟩ := parent.submit_success _ hk w u (.queryable child) he
  have space : parent.input = o.input := by
    rcases parent with ⟨⟨pk,pd,pm,pc⟩,_,_,_,_⟩
    rcases o with ⟨⟨ok,od,om,oc⟩,_⟩
    change ok = pk at hk
    cases hk
    obtain ⟨hD,hM⟩ := pk.checkDescriptors_sound hd hm od pd om pm hcheck
    cases hD
    cases hM
    rfl
  obtain ⟨h,v,c,_,hc⟩ := runRelease_success _ s _ t hr
  have hroute : (show o.input.kind.Meas Value from (packOdometerFilter o dIn initial charge privacy).value).eval
      (space ▸ x) h ⟨ByteArray.empty,0,Nat.zero_le _⟩ v = .ok (.queryable child,c) t := by
    change parent.data = x at hx
    subst x
    cases parent
    cases o
    cases space
    exact hc
  obtain ⟨_,hx',hs⟩ := packQueryable_eval o.input privacy _ _ h _ c v t child hroute
  obtain ⟨state,hnew,hq⟩ := (o.restrict dIn).spawn_allocated
    _ hx' initial (fun m => m dIn) charge v t child hs
  exact ⟨space,hx',state,v,t,hnew,hq⟩

/-- The actual call on an odometer-backed handle uses the bound state
    and the submitted map, including when rejection or release fails. -/
theorem PackedOdometer.submit_apply (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (p : PackedMeasurement)
    (hk : p.input = o.input.kind) (w : Void IO.RealWorld) :
    let m : o.input.kind.Meas Value := hk ▸ p.value
    (o.bindState x hx prepare charge state).submit p w =
      match o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric with
      | .error e => .error e w
      | .ok () => match o.reserve prepare charge state m.map w with
        | .error e s => .error e s
        | .ok none s => .error .failedFunction s
        | .ok (some finish) s => match runRelease (m.eval x) s with
          | .ok a t => match finish t with | .mk _ u => .ok a u
          | .error e t => match finish t with | .mk _ u => .error e u :=
  (o.bindState x hx prepare charge state).submit_apply p hk w

/-- For an odometer-backed parent the successful submission uses that
    handle's exact state and the submitted child's checked map. This is
    the reservation observation used by `PackedOdometer.reserve_replay`. -/
theorem PackedOdometer.submit_reserved (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (p : PackedMeasurement)
    (w u : Void IO.RealWorld) (a : Value)
    (he : (o.bindState x hx prepare charge state).submit p w = .ok a u) :
    ∃ hk : p.input = o.input.kind,
      let m : o.input.kind.Meas Value := hk ▸ p.value
      ∃ finish s t, o.reserve prepare charge state m.map w = .ok (some finish) s ∧
        runRelease (m.eval x) s = .ok a t ∧ finish t = .mk () u := by
  have hk : p.input = o.input.kind := PackedQueryable.submit_key _ p w u a he
  obtain ⟨_,hs⟩ := PackedQueryable.submit_success _ p hk w u a he
  exact ⟨hk,hs⟩

/-- The accountant used by a native scalar approximate-DP filter. -/
def scalarDPFilterCharge (delta : Rat) (r : Rat × Rat) (g : PrivacyGuarantee) : Option (Rat × Rat) :=
  g.approxDPCost.bind (scalarMassCharge (1-delta) r)

def PackedSpace.ScalarDPPolicy (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (budget : Rat × Rat) : Prop :=
  (0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) → s.kind.Builtin →
    s.SerialPolicySound (fun e => match approxDPBudgetMap (fun e => s.covers e d) budget e with
      | some g => .ok g | none => .error .invalidDistance)
      d (budget.1,1) (scalarDPFilterCharge budget.2)

/-- Foreign distance comparison is not justified by the built-in metric
    weakening proof. -/
theorem PackedSpace.scalarDPPolicy (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (budget : Rat × Rat) : s.ScalarDPPolicy d budget := by
  intro valid builtin e g x y mapped close Q reply normalized cost private' analyst n
  change (match approxDPBudgetMap (fun e => s.covers e d) budget e with
    | some g => Except.ok g | none => Except.error Error.invalidDistance) = .ok g at mapped
  by_cases cov : s.covers e d = true
  · have eq : PrivacyGuarantee.symmetric {approxDP := some ⟨Numerics.roundUp budget.1,budget.2⟩} = g :=
      by simpa [approxDPBudgetMap,cov] using mapped
    subst g
    have close' := s.covers_sound builtin.1 builtin.2 e d cov x.val y.val close
    exact serialScalarFilter_approxDP reply normalized cost budget valid x y
      (private' x y close') analyst n
  · simp [approxDPBudgetMap,cov] at mapped

/-- The scalar approximate-DP constructor attaches checked serial accounting
    to the same initializer and public map. -/
@[no_expose] def packScalarDPFilter (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (budget : Rat × Rat) (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) : PackedMeasurement :=
  packCheckedFilter o d (budget.1,1) (scalarDPFilterCharge budget.2)
    (approxDPBudgetMap (fun e => o.input.covers e d) budget) (o.input.scalarDPPolicy d budget valid)

def zCDPFilterCharge (delta : Rat) (r : Rat × Rat) (g : PrivacyGuarantee) : Option (Rat × Rat) :=
  g.approxZCDPScalarCost.bind (scalarMassCharge (1-delta) r)

def PackedSpace.ScalarZCDPPolicy (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (budget : Rat × Rat) : Prop :=
  (0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) → s.kind.Builtin →
    s.SerialPolicySound (fun e => match approxZCDPBudgetMap (fun e => s.covers e d) budget e with
      | some g => .ok g | none => .error .invalidDistance)
      d (budget.1,1) (zCDPFilterCharge budget.2)

theorem PackedSpace.scalarZCDPPolicy (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (budget : Rat × Rat) : s.ScalarZCDPPolicy d budget := by
  intro valid builtin e g x y mapped close Q reply normalized cost private' analyst n
  change (match approxZCDPBudgetMap (fun e => s.covers e d) budget e with
    | some g => Except.ok g | none => Except.error Error.invalidDistance) = .ok g at mapped
  by_cases cov : s.covers e d = true
  · have eq : PrivacyGuarantee.symmetric {zcdp := some ⟨budget.1,budget.2⟩} = g :=
      by simpa [approxZCDPBudgetMap,cov] using mapped
    subst g
    have close' := s.covers_sound builtin.1 builtin.2 e d cov x.val y.val close
    exact serialScalarFilter_approxZCDP reply normalized cost budget valid x y
      (private' x y close') analyst n
  · simp [approxZCDPBudgetMap,cov] at mapped

@[no_expose] def packScalarZCDPFilter (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (budget : Rat × Rat) (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) : PackedMeasurement :=
  packCheckedFilter o d (budget.1,1) (zCDPFilterCharge budget.2)
    (approxZCDPBudgetMap (fun e => o.input.covers e d) budget) (o.input.scalarZCDPPolicy d budget valid)

/-- Fixed total approximate DP or zCDP cap. Admission spends actual certified cost. -/
@[no_expose, export odp_lean_make_scalar_privacy_filter]
def ffiMakeScalarPrivacyFilter (v d : Value) (bits deltaBits : UInt64)
    (concentrated : UInt8) : Except UInt64 PackedMeasurement := (do
  let .odometer o := v | throw .type
  let dIn ← o.filterDistance d
  let some budget := decodeFloat (Float.ofBits bits) | throw .invalidDistance
  let some delta := decodeFloat (Float.ofBits deltaBits) | throw .invalidDistance
  if valid : 0 ≤ budget ∧ 0 ≤ delta ∧ delta < 1 then
    if concentrated != 0 then return packScalarZCDPFilter o dIn (budget,delta) valid
    else return packScalarDPFilter o dIn (budget,delta) valid
  else throw .invalidDistance : Except Error PackedMeasurement).mapError Error.code

def PackedSpace.ExactRDPPolicy (s : PackedSpace) (d : Metric.Distance s.kind.M)
    {orders : Array Numerics.Binary64} (caps : Vector Rat orders.size) (delta : Rat)
    (initial : RDPFilterState orders) : Prop :=
  exactRDPInitial orders caps delta = some initial → s.kind.Builtin →
    s.SerialPolicySound (fun e => match exactRDPFilterMap orders caps (fun e => s.covers e d) e delta with
      | some g => .ok g | none => .error .invalidDistance)
      d initial (fun state g => state.addRDPWithin g caps delta)

theorem PackedSpace.exactRDPPolicy (s : PackedSpace) (d : Metric.Distance s.kind.M)
    {orders : Array Numerics.Binary64} (caps : Vector Rat orders.size) (delta : Rat)
    (initial : RDPFilterState orders) : s.ExactRDPPolicy d caps delta initial := by
  intro valid builtin e g x y mapped close Q reply normalized cost private' analyst n
  obtain ⟨_,slack,fits,rfl⟩ := exactRDPInitial_sound valid
  change (match exactRDPFilterMap orders caps (fun e => s.covers e d) e delta with
    | some g => Except.ok g | none => Except.error Error.invalidDistance) = .ok g at mapped
  by_cases cov : s.covers e d = true
  · have eq : PrivacyGuarantee.symmetric
        {renyi := some ({renyiCapTable orders caps with delta := delta}).representation} = g :=
      by simpa [exactRDPFilterMap,cov] using mapped
    subst g
    have close' := s.covers_sound builtin.1 builtin.2 e d cov x.val y.val close
    exact serialRenyiFilter_view reply normalized cost orders caps delta slack fits x y
      (private' x y close') analyst n
  · simp [exactRDPFilterMap,cov] at mapped

@[no_expose] def packExactRDPFilter (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    {orders : Array Numerics.Binary64} (caps : Vector Rat orders.size) (delta : Rat)
    (initial : RDPFilterState orders) (valid : exactRDPInitial orders caps delta = some initial) : PackedMeasurement :=
  packCheckedFilter o d initial (fun state g => state.addRDPWithin g caps delta)
    (fun e => exactRDPFilterMap orders caps (fun e => o.input.covers e d) e delta)
    (o.input.exactRDPPolicy d caps delta initial valid)

/-- Native exact-RDP filter. Keep grid validation, admission and the
    declared-cap privacy map in the same verified accounting module. -/
@[no_expose, export odp_lean_make_exact_rdp_filter]
def ffiMakeExactRDPFilter (v d grid bounds : Value) (deltaBits : UInt64) :
    Except UInt64 PackedMeasurement := (do
  let .odometer o := v | throw .type
  let dIn ← o.filterDistance d
  let xs ← grid.read .f64Array
  let ys ← bounds.read .f64Array
  let orders := xs.data.map Numerics.ofFloat
  let some rs := ys.data.toList.mapM decodeFloat | throw .invalidDistance
  let values := rs.toArray
  if h : values.size = orders.size then
    let caps : Vector Rat orders.size := ⟨values,h⟩
    let some delta := decodeFloat (Float.ofBits deltaBits) | throw .invalidDistance
    match valid : exactRDPInitial orders caps delta with
    | none => throw .invalidDistance
    | some initial => return packExactRDPFilter o dIn caps delta initial valid
  else throw .invalidDistance : Except Error PackedMeasurement).mapError Error.code

/-- A foreign leaf shares the executable measurement and composition
    of a native leaf, without consuming the native entropy cursor. -/
@[no_expose] private def extrinsicMeasurementProgram (input : PackedSpace) (eval : ForeignIOCallback)
    (map : ForeignCallback) (interactive : Bool) : input.kind.Meas Value :=
  {
    inputDomain := input.domain, inputMetric := input.metric,
    inputCompatible := input.compatible,
    eval := fun x _ c => do
      let v ← IO.toEIO (fun _ => Error.callback) (eval (.mk input.kind.code (cast input.kind.carrier_eq x)))
      let some y := v | throw .callback
      if interactive != (y.as .hostQueryable).isSome then throw .type
      return (y,c),
    map := fun d => do
      let x : Value := .mk input.kind.distance (cast input.kind.distance_eq d)
      if !x.validDistance input.kind.metric then throw .invalidDistance
      let some v := map x | throw .callback
      let g : PrivacyGuarantee ← v.read .guarantee
      return if interactive then g.exactAccounting else g
    }

@[no_expose, export odp_lean_make_extrinsic_measurement]
def ffiMakeExtrinsicMeasurement (input : PackedSpace) (eval : ForeignIOCallback)
    (map : ForeignCallback) : PackedMeasurement :=
  .ofLive input.kind (Contextual.ofCallback (extrinsicMeasurementProgram input eval map false)) False False.elim

/-- The supplied map must cover the whole adaptive transcript. Native
    accounting retains only zero-slack claims from a foreign interactive
    map. A supplied claim is not evidence about the foreign transition. -/
@[no_expose, export odp_lean_make_extrinsic_queryable_measurement]
def ffiMakeExtrinsicQueryableMeasurement (input : PackedSpace) (eval : ForeignIOCallback)
    (map : ForeignCallback) : PackedMeasurement :=
  .ofInteractive input.kind (extrinsicMeasurementProgram input eval map true)

theorem ffiMakeExtrinsicQueryableMeasurement_unchecked (input : PackedSpace) (eval : ForeignIOCallback)
    (map : ForeignCallback) :
    (ffiMakeExtrinsicQueryableMeasurement input eval map).observation = .uncheckedInteractive := by
  unfold ffiMakeExtrinsicQueryableMeasurement
  rfl

/-- Keep the declared host outcome and the cursor together until the
    terminal exception conversion. The callback's external effects are
    not assumed to preserve an entropy session. -/
def hostPostprocessOutcome (f : ForeignIOCallback) (a : Value) : Release (Except Error Value) := fun _ c => do
  let out ← (f a).toBaseIO
  return ((match out with | .ok (some b) => .ok b | _ => .error .callback),c)

/-- The host continuation consumes no bytes through the release cursor. -/
def hostPostprocessStep (f : ForeignIOCallback) (a : Value) : Release Value :=
  (hostPostprocessOutcome f a).raiseOutcome

theorem hostPostprocessStep_apply (f : ForeignIOCallback) (a : Value) (h : IO.FS.Handle)
    (c : Compact.Cursor) (w : Void IO.RealWorld) :
    hostPostprocessStep f a h c w = (match f a w with
      | .ok (some b) u => .ok (b,c) u
      | .ok none u | .error _ u => .error .callback u) := by
  simp only [hostPostprocessStep,Release.raiseOutcome,hostPostprocessOutcome,
    eioBind_apply,baseIOLift_apply,eioPure_apply,EIO.toBaseIO]
  cases hf : f a w with
  | error e u => rfl
  | ok b u => cases b <;> rfl

theorem hostPostprocess_outcome (r : Release Value) (f : ForeignIOCallback) :
    runRelease (r >>= hostPostprocessStep f) = runReleaseOutcome (r >>= hostPostprocessOutcome f) := by
  rw [← runRelease_raiseOutcome,Release.raiseOutcome_bind]
  rfl

#print axioms hostPostprocessStep_apply
#print axioms hostPostprocess_outcome

theorem hostPostprocessStep_eq_pure (finish : Value → Value) (a : Value) :
    hostPostprocessStep (fun v => pure (some (finish v))) a = pure (finish a) := by
  funext h c w
  rw [hostPostprocessStep_apply,releasePure_apply]
  rfl

theorem hostPostprocessStep_pure (finish : Value → Value) (a : Value) :
    Release.Refines (hostPostprocessStep (fun v => pure (some (finish v))) a)
      (Compact.Sampler.pure (finish a)) := by
  rw [hostPostprocessStep_eq_pure]
  exact Release.Refines.pure _

/-- Running a terminal callback starts at the parent's actual return
    world, not at the input world of the release. -/
theorem runRelease_hostPostprocess (r : Release Value) (f : ForeignIOCallback) (w : Void IO.RealWorld) :
    runRelease (r >>= hostPostprocessStep f) w = (match runRelease r w with
      | .error e u => .error e u
      | .ok a u => match f a u with
        | .ok (some b) v => .ok b v
        | .ok none v | .error _ v => .error .callback v) := by
  cases opened : Entropy.openSource w with
  | error e u => simp [runRelease,eioBind_apply,ioAdapt_apply,opened]
  | ok h u =>
    rw [runRelease_open _ _ _ _ opened,runRelease_open _ _ _ _ opened,releaseBind_apply]
    cases result : r h (Compact.cursor []) u with
    | error e v => rfl
    | ok pair v =>
      obtain ⟨a,c⟩ := pair
      simp only [hostPostprocessStep_apply]
      cases f a v with
      | error e z => rfl
      | ok b z => cases b <;> rfl

/-- The same executable postprocessing is used with or without a
    sampler witness. The callback runs inside the parent's session. -/
@[no_expose] def PackedMeasurement.hostPostprocessValue (p : PackedMeasurement)
    (f : ForeignIOCallback) : p.input.Meas Value where
  inputDomain := p.value.inputDomain
  inputMetric := p.value.inputMetric
  inputCompatible := p.value.inputCompatible
  map := p.value.map
  eval := fun x => p.value.eval x >>= hostPostprocessStep f

/-- A callback checked against a pure continuation can be composed inside
    a certified sampler; terminal agreement only at the outer ABI does
    not suffice. -/
theorem PackedMeasurement.hostPostprocessValue_refines (p : PackedMeasurement) (f : ForeignIOCallback)
    {m : p.input.SamplerMeas Value} (parent : p.input.MeasurementRefines p.value m)
    (finish : Value → Value)
    (callback : ∀ a, Release.Refines (hostPostprocessStep f a) (Compact.Sampler.pure (finish a))) :
    p.input.MeasurementRefines (p.hostPostprocessValue f) (m.postprocess finish) :=
  ⟨parent.domain,parent.metric,parent.map,fun x => (parent.eval x).bind callback⟩

/-- Internal checked host postprocessing. It adds no new executable
    check or provenance bit; a caller must supply the live-session
    refinement of the callback. The foreign ABI does not supply it. -/
@[no_expose] def PackedMeasurement.postprocessVerifiedCallback (p : PackedMeasurement)
    (f : ForeignIOCallback) (finish : Value → Value)
    (parent : ∃ m, p.input.MeasurementRefines p.value m)
    (callback : ∀ a, Release.Refines (hostPostprocessStep f a) (Compact.Sampler.pure (finish a))) :
    PackedMeasurement :=
  .ofVerifiedSampler p.input (p.hostPostprocessValue f) (by
    obtain ⟨m,hm⟩ := parent
    exact ⟨m.postprocess finish,p.hostPostprocessValue_refines f hm finish callback⟩)

/-- A host renderer must realize a single deterministic function of its
    argument and restore the session invariant. Installing it proves neither. -/
abbrev HostPostprocessContract (g : NativeSession.Guard) (f : ForeignIOCallback) : Prop :=
  Contextual.PostprocessContract g (hostPostprocessStep f)

theorem HostPostprocessContract.pure (g : NativeSession.Guard) (finish : Value → Value) :
    HostPostprocessContract g (fun v => pure (some (finish v))) := by
  refine ⟨finish, fun a => ?_⟩
  rw [hostPostprocessStep_eq_pure]
  exact NativeSession.local_pure _

private def PackedMeasurement.withHostPostprocess (p : PackedMeasurement) (f : ForeignIOCallback) :
    PackedMeasurement :=
  .ofLive p.input (Contextual.postprocessWith (p.rekeyLive rfl) (hostPostprocessStep f)) False False.elim

/-- Materialize deterministic host postprocessing inside the release
    effect. Higher-order mechanisms must see the postprocessed value on
    every invocation; no extra privacy cost is charged. -/
@[no_expose, export odp_lean_measure_postprocess]
def ffiMeasurementPostprocess (p : PackedMeasurement) (f : ForeignIOCallback) :
    Except UInt64 PackedMeasurement := ((do
  if p.interactive then throw Error.type
  return p.withHostPostprocess f) : Except Error PackedMeasurement).mapError Error.code

theorem ffiMeasurementPostprocess_assumptions (p r : PackedMeasurement) (f : ForeignIOCallback)
    (h : ffiMeasurementPostprocess p f = .ok r) (g : NativeSession.Guard) :
    r.assumptions g ↔ p.assumptions g ∧ HostPostprocessContract g f := by
  unfold ffiMeasurementPostprocess at h
  cases hi : p.interactive <;> simp [hi,Bind.bind,Except.bind,throw,Pure.pure,Except.pure,Except.mapError] at h
  subst r
  rfl

/-- Certified packing does not change the foreign builder's executable
    result. This equality also covers unsuccessful invocations and maps. -/
theorem PackedMeasurement.postprocessVerifiedCallback_execution (p r : PackedMeasurement)
    (f : ForeignIOCallback) (made : ffiMeasurementPostprocess p f = .ok r)
    (finish : Value → Value) (parent : ∃ m, p.input.MeasurementRefines p.value m)
    (callback : ∀ a, Release.Refines (hostPostprocessStep f a) (Compact.Sampler.pure (finish a))) :
    let s := p.postprocessVerifiedCallback f finish parent callback
    r.invoke = s.invoke ∧ r.map = s.map := by
  unfold ffiMeasurementPostprocess at made
  cases hi : p.interactive <;> simp [hi,Bind.bind,Except.bind,throw,Pure.pure,Except.pure,Except.mapError] at made
  subst r
  refine ⟨?_,rfl⟩
  funext v
  unfold PackedMeasurement.invoke
  generalize he : p.inputSpace.readMember v = decoded
  have live : (p.withHostPostprocess f).inputSpace.readMember v = decoded := he
  have replay : (p.postprocessVerifiedCallback f finish parent callback).inputSpace.readMember v = decoded := he
  rw [live,replay]
  cases decoded <;> rfl

/-- Built-in descriptors also keep the existing fast-path certificate. -/
theorem PackedMeasurement.postprocessVerifiedCallback_certified (p : PackedMeasurement)
    (f : ForeignIOCallback) (finish : Value → Value)
    (parent : ∃ m, p.input.MeasurementRefines p.value m)
    (callback : ∀ a, Release.Refines (hostPostprocessStep f a) (Compact.Sampler.pure (finish a)))
    (builtin : p.input.Builtin) : (p.postprocessVerifiedCallback f finish parent callback).certified :=
  builtin

theorem extrinsicMeasurement_assumptions (s : PackedSpace) (f : ForeignIOCallback) (map : ForeignCallback)
    (g : NativeSession.Guard) : (ffiMakeExtrinsicMeasurement s f map).assumptions g ↔
      Contextual.CallbackContract g (ffiMakeExtrinsicMeasurement s f map).value := by
  rfl

theorem extrinsicMeasurement_not_certified (s : PackedSpace) (f : ForeignIOCallback) (g : ForeignCallback) :
    ¬ (ffiMakeExtrinsicMeasurement s f g).certified := id

theorem PackedMeasurement.interactive_not_certified (p : PackedMeasurement) (h : p.interactive = true) :
    ¬ p.certified := fun hp => Bool.noConfusion (h.symm.trans (p.sound hp).2.1)

theorem ffiMeasurementPostprocess_not_certified (p r : PackedMeasurement) (f : ForeignIOCallback)
    (h : ffiMeasurementPostprocess p f = .ok r) : ¬ r.certified := by
  unfold ffiMeasurementPostprocess at h
  cases hi : p.interactive <;> simp [hi,Bind.bind,Except.bind,throw,Pure.pure,Except.pure,Except.mapError] at h
  subst r
  exact id

/-- A host postprocessor is usable inside certified release composition
    only if its own continuation refines a pure sampler on the live
    entropy session. A deterministic answer alone does not imply this
    framing property. This premise is not asserted by the ABI. -/
theorem ffiMeasurementPostprocess_refines (p r : PackedMeasurement) (f : ForeignIOCallback)
    (made : ffiMeasurementPostprocess p f = .ok r)
    (m : p.input.SamplerMeas Value) (parent : p.input.MeasurementRefines p.value m)
    (finish : Value → Value)
    (callback : ∀ a, Release.Refines (hostPostprocessStep f a) (Compact.Sampler.pure (finish a))) :
    ∃ n : r.input.SamplerMeas Value, r.input.MeasurementRefines r.value n := by
  unfold ffiMeasurementPostprocess at made
  cases hi : p.interactive <;> simp [hi,Bind.bind,Except.bind,throw,Pure.pure,Except.pure,Except.mapError] at made
  subst r
  exact ⟨m.postprocess finish,p.hostPostprocessValue_refines f parent finish callback⟩

@[export odp_lean_then_measurement]
def ffiThenMeasurement (p : Packed) (q : PackedMeasurement) :
    Except UInt64 PackedMeasurement := (p.thenMeasurement q).mapError Error.code

/-- Interpret the shared sampling continuation using the existing buffered
    cursor. The child runs exactly once, on the sampled carrier, and receives
    the unused randomness. Entropy and child errors propagate unchanged. -/
private def poissonSampleThen (sample : Compact.Sampler (List A))
    (k : List A → Release B) : Release B := samplerRelease sample >>= k

/-- The live law of the shared Poisson executor is a mixture over the
    sampled population. The child only needs a contextual law on members of
    its input domain; the arbitrary extension off that domain is never used. -/
theorem poissonSampleThen_contextual [Domain D] (domain : VectorDomain D)
    (hsize : domain.size = none) (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (xs : List (Domain.Carrier D)) (hx : Domain.member domain xs)
    (draw : List (Domain.Carrier D) → Release B) (p : List (Domain.Carrier D) → PMF B)
    {g : NativeSession.Guard}
    (hp : ∀ ys, Domain.member domain ys → NativeSession.Realizes
      (NativeSession.observe NativeSession.coins g) (draw ys) (p ys)) :
    NativeSession.Realizes (NativeSession.observe NativeSession.coins g)
      (samplerRelease (poissonSample num den hd hn xs) >>= draw)
      ((NativeSession.normalized _ (poissonSample_normalized num den hd hn xs)).bind p) :=
  NativeSession.sampler_seq_on_support _ _ draw p fun ys hy =>
    hp ys (poissonSample_member domain hsize num den hd hn xs ys hx hy)

/-- The live PMF and the native sampler proof use the same mixture law. -/
theorem poissonSampleThen_law (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (xs : List A) (p : List A → PMF B) :
    ((NativeSession.normalized _ (poissonSample_normalized num den hd hn xs)).bind p : Law B) =
      poissonKernel num den hd hn xs (fun ys => p ys) := by
  funext z
  exact PMF.bind_apply _ _ _

/-- The native sampling continuation is sequential composition of the
    certified buffered driver and the child's release. -/
private theorem poissonSampleThen_refines (sample : Compact.Sampler (List A))
    (k : List A → Release B) (q : List A → Compact.Sampler B)
    (hk : ∀ xs, Release.Refines (k xs) (q xs)) :
    Release.Refines (poissonSampleThen sample k) (sample.bind q) :=
  (samplerRelease_refines sample).bind hk

/-- The executable counterpart of makePoissonExact. The child may itself
    be composed or trusted; its privacy contract is not established here. -/
private def poissonRuntime [Domain D] [MetricSpace D SymmetricDistance]
    (m : Internal.MeasurementProgram D SymmetricDistance Value (Except Error) Release)
    (size : Option Nat) (unpack : Domain.Carrier D → List A)
    (pack : List A → Domain.Carrier D) (rate : Rat) :
    Except Error (Internal.MeasurementProgram D SymmetricDistance Value (Except Error) Release) := do
  if size.isSome then throw .domainMismatch
  if hr : 0 ≤ rate ∧ rate ≤ 1 then
    let zero ← m.map (0 : Nat)
    if !zero.forward.zeroBound then throw .invalidDistance
    let num := rate.num.toNat
    let den := rate.den
    let unit ← if num = den ∨ num = 0 then pure zero else m.map (1 : Nat)
    return m.poissonUnchecked unpack pack num den rate.den_pos
      (poissonRate_le rate hr.1 hr.2) unit.forward poissonSampleThen
  else throw .invalidDistance

/-- The native map uses the same constructor and exact rational rate as
    its pure interpretation, conditional on agreement of the child maps.
    The sequential buffered execution contract is separate. -/
private theorem poissonRuntime_map [Domain D] [MetricSpace D SymmetricDistance]
    (m : Internal.MeasurementProgram D SymmetricDistance Value (Except Error) Release)
    (g : Internal.MeasurementProgram D SymmetricDistance B Id Compact.Sampler)
    (hzeroMap : m.map (0 : Nat) = .ok (g.map (0 : Nat)))
    (size : Option Nat) (hsize : size = none)
    (unpack : Domain.Carrier D → List A) (pack : List A → Domain.Carrier D)
    (rate : Rat) (hr : 0 ≤ rate ∧ rate ≤ 1)
    (hzero : (g.map (0 : Nat)).forward.zeroBound = true) (n : Nat)
    (hfull : rate.num.toNat = rate.den → m.map n = .ok (g.map n))
    (hunit : rate.num.toNat ≠ rate.den → rate.num.toNat ≠ 0 →
      m.map (1 : Nat) = .ok (g.map (1 : Nat))) :
    (do
      let out ← poissonRuntime m size unpack pack rate
      out.map n) =
      .ok ((g.poissonUnchecked unpack pack rate.num.toNat rate.den rate.den_pos
        (poissonRate_le rate hr.1 hr.2) (g.map (1 : Nat)).forward
        (fun s k => s.bind k)).map n) := by
  by_cases hf : rate.num.toNat = rate.den
  · simp_all [poissonRuntime,Internal.MeasurementProgram.poissonUnchecked,Bind.bind,Pure.pure,Except.bind,Except.pure]
  · by_cases hz : rate.num.toNat = 0
    · simp_all [poissonRuntime,Internal.MeasurementProgram.poissonUnchecked,Internal.MeasurementProgram.poissonZeroUnchecked,
        Bind.bind,Pure.pure,Except.bind,Except.pure,Ne.symm (Nat.ne_of_gt rate.den_pos)]
      have hnum : rate.num.toNat = 0 := by simpa using hz
      have hne : rate.num.toNat ≠ rate.den := by
        rw [hnum]
        exact Ne.symm (Nat.ne_of_gt rate.den_pos)
      simp only [hne,ite_false]
    · simp_all [poissonRuntime,Internal.MeasurementProgram.poissonUnchecked,Internal.MeasurementProgram.poissonInteriorUnchecked,
        Bind.bind,Pure.pure,Except.bind,Except.pure]
      simp only [not_le.mpr hz,ite_false]

/-- On successful native construction, release execution refines the same
    typed constructor, provided the child's release has that correspondence. -/
private theorem poissonRuntime_eval_refines [Domain D] [MetricSpace D SymmetricDistance]
    (m : Internal.MeasurementProgram D SymmetricDistance Value (Except Error) Release)
    (g : Internal.MeasurementProgram D SymmetricDistance Value Id Compact.Sampler)
    (size : Option Nat) (hsize : size = none)
    (unpack : Domain.Carrier D → List A) (pack : List A → Domain.Carrier D)
    (rate : Rat) (hr : 0 ≤ rate ∧ rate ≤ 1)
    (out : Internal.MeasurementProgram D SymmetricDistance Value (Except Error) Release)
    (h : poissonRuntime m size unpack pack rate = .ok out)
    (hg : ∀ x, Release.Refines (m.eval x) (g.eval x))
    (x : Domain.Carrier D) :
    Release.Refines (out.eval x)
      ((g.poissonUnchecked unpack pack rate.num.toNat rate.den rate.den_pos
        (poissonRate_le rate hr.1 hr.2) (g.map (1 : Nat)).forward
        (fun s k => s.bind k)).eval x) := by
  cases hzero : m.map (0 : Nat) with
  | error e =>
    simp [poissonRuntime,hsize,hr,hzero,Bind.bind,Except.bind] at h
  | ok zero =>
    by_cases hzcert : zero.forward.zeroBound = true
    · by_cases hf : rate.num.toNat = rate.den
      · simp_all [poissonRuntime,Internal.MeasurementProgram.poissonUnchecked,Bind.bind,Pure.pure,Except.bind,Except.pure]
      · by_cases hz : rate.num.toNat = 0
        · simp only [Internal.MeasurementProgram.poissonUnchecked,hz,Ne.symm (Nat.ne_of_gt rate.den_pos),
            ite_false,ite_true,Internal.MeasurementProgram.poissonZeroUnchecked]
          simp [poissonRuntime,hsize,hr,hzero,hzcert,Bind.bind,Pure.pure,Except.bind,
            Except.pure,hz,Ne.symm (Nat.ne_of_gt rate.den_pos),
            Internal.MeasurementProgram.poissonUnchecked,Internal.MeasurementProgram.poissonZeroUnchecked] at h
          subst out
          exact hg (pack [])
        · cases hu : m.map (1 : Nat) with
          | error e =>
            simp_all [poissonRuntime,Bind.bind,Except.bind]
          | ok unit =>
            simp only [Internal.MeasurementProgram.poissonUnchecked,hf,hz,ite_false,
              Internal.MeasurementProgram.poissonInteriorUnchecked]
            simp [poissonRuntime,hsize,hr,hzero,hzcert,Bind.bind,Pure.pure,Except.bind,
              Except.pure,hf,hz,hu,Internal.MeasurementProgram.poissonUnchecked,
              Internal.MeasurementProgram.poissonInteriorUnchecked] at h
            subst out
            exact poissonSampleThen_refines _ _ _ (fun ys => hg (pack ys))
    · have hzfalse : zero.forward.zeroBound = false := Bool.eq_false_of_not_eq_true hzcert
      simp [poissonRuntime,hsize,hr,hzero,hzfalse,Bind.bind,Pure.pure,Except.bind,Except.pure] at h

private theorem poissonRuntime_shape [Domain D] [MetricSpace D SymmetricDistance]
    {m out : Internal.MeasurementProgram D SymmetricDistance Value (Except Error) Release}
    {size : Option Nat} {unpack : Domain.Carrier D → List A} {pack : List A → Domain.Carrier D}
    {rate : Rat} (he : poissonRuntime m size unpack pack rate = .ok out) :
    size = none ∧ (0 ≤ rate ∧ rate ≤ 1) ∧
      (∃ zero, m.map (0 : Nat) = .ok zero ∧ zero.forward.zeroBound = true) ∧
      out.inputDomain = m.inputDomain ∧ out.inputMetric = m.inputMetric := by
  cases size with
  | some n => simp [poissonRuntime,Bind.bind,Except.bind,throw] at he
  | none =>
    by_cases hr : 0 ≤ rate ∧ rate ≤ 1
    · cases hz : m.map (0 : Nat) with
      | error e => simp [poissonRuntime,hr,hz,Bind.bind,Except.bind] at he
      | ok zero =>
        cases hc : zero.forward.zeroBound with
        | false => simp [poissonRuntime,hr,hz,hc,Bind.bind,Except.bind] at he
        | true =>
          refine ⟨rfl,hr,⟨zero,rfl,hc⟩,?_⟩
          have shape (u) :
              (m.poissonUnchecked unpack pack rate.num.toNat rate.den rate.den_pos
                (poissonRate_le rate hr.1 hr.2) u poissonSampleThen).inputDomain = m.inputDomain ∧
              (m.poissonUnchecked unpack pack rate.num.toNat rate.den rate.den_pos
                (poissonRate_le rate hr.1 hr.2) u poissonSampleThen).inputMetric = m.inputMetric := by
            unfold Internal.MeasurementProgram.poissonUnchecked
            split
            · exact ⟨rfl,rfl⟩
            · split <;> exact ⟨rfl,rfl⟩
          simp only [poissonRuntime,Option.isSome_none,Bool.false_eq_true,ite_false,dite_eq_left hr,
            hz,hc,Bool.not_true,Bind.bind,Except.bind,Pure.pure,Except.pure] at he
          split at he
          · cases he; exact shape _
          · cases h1 : m.map (1 : Nat) with
            | error e => simp [h1] at he
            | ok unit =>
              simp only [h1] at he
              cases he
              exact shape _
    · simp [poissonRuntime,hr,throw] at he

private theorem poissonRuntime_endpoint_sound [Domain D] [MetricSpace D SymmetricDistance]
    {m out : Internal.MeasurementProgram D SymmetricDistance Value (Except Error) Release}
    {size : Option Nat} {unpack : Domain.Carrier D → List A} {pack : List A → Domain.Carrier D}
    {rate : Rat} (he : poissonRuntime m size unpack pack rate = .ok out)
    (hempty : size = none → Domain.member m.inputDomain (pack []))
    (hend : rate.num.toNat = rate.den ∨ rate.num.toNat = 0)
    {g : NativeSession.Guard} (hm : Contextual.Sound g m) : Contextual.Sound g out := by
  obtain ⟨hs,hr,⟨zero,hz,hb⟩,_,_⟩ := poissonRuntime_shape he
  by_cases hf : rate.num.toNat = rate.den
  · have eq : m = out := by
      simpa [poissonRuntime,hs,hr,hz,hb,hf,Internal.MeasurementProgram.poissonUnchecked,
        Bind.bind,Except.bind,Pure.pure,Except.pure] using he
    exact eq ▸ hm
  · have h0 := hend.resolve_left hf
    have eq : m.poissonZeroUnchecked (pack []) = out := by
      simpa [poissonRuntime,hs,hr,hz,hb,h0,Ne.symm (Nat.ne_of_gt rate.den_pos),
        Internal.MeasurementProgram.poissonUnchecked,Bind.bind,Except.bind,Pure.pure,Except.pure] using he
    obtain ⟨p,hp,_⟩ := hm
    rw [← eq]
    refine ⟨fun _ _ => p _ (hempty hs),fun _ _ => hp _ (hempty hs),?_⟩
    intro x y d b hx hy hxy hb'
    change Except.ok (PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64)) = .ok b at hb'
    cases hb'
    exact PrivacyGuarantee.pureDP_sound _ _ _ (MaxDivergence.reflexive _) (MaxDivergence.reflexive _)

/-- Lossless population view for the list and packed-array carriers. -/
private structure PoissonPopulation (D E : Type) [Domain D] [Domain E]
    [MetricSpace D SymmetricDistance] where
  domain : D → VectorDomain E
  unpack : Domain.Carrier D → List (Domain.Carrier E)
  pack : List (Domain.Carrier E) → Domain.Carrier D
  unpack_pack : ∀ xs, unpack (pack xs) = xs
  member : ∀ d xs, Domain.member d xs ↔ Domain.member (domain d) (unpack xs)
  close : ∀ (d : D) (m : SymmetricDistance) xs ys (n : Nat),
    MetricSpace.close d m xs ys n ↔ SymmetricClose (unpack xs) (unpack ys) n

private def PoissonPopulation.vector [Domain E] : PoissonPopulation (VectorDomain E) E :=
  ⟨id,id,id,fun _ => rfl,fun _ _ => Iff.rfl,fun _ _ _ _ _ => Iff.rfl⟩

private def PoissonPopulation.floatArray : PoissonPopulation FloatArrayDomain (FloatDomain Float) :=
  ⟨FloatArrayDomain.asVector,(·.data.toList),packFloatPopulation,packFloatPopulation_toList,
    FloatArrayDomain.member_asVector,fun _ _ _ _ _ => Iff.rfl⟩

private theorem poissonRuntime_sound [Domain D] [Domain E] [MetricSpace D SymmetricDistance]
    (v : PoissonPopulation D E)
    {m out : Internal.MeasurementProgram D SymmetricDistance Value (Except Error) Release}
    {rate : Rat} (he : poissonRuntime m (v.domain m.inputDomain).size v.unpack v.pack rate = .ok out)
    {g : NativeSession.Guard} (hm : Contextual.Sound g m) : Contextual.Sound g out := by
  have mem (ys) : Domain.member m.inputDomain (v.pack ys) ↔ Domain.member (v.domain m.inputDomain) ys := by
    rw [v.member, v.unpack_pack]
  by_cases hend : rate.num.toNat = rate.den ∨ rate.num.toNat = 0
  · exact poissonRuntime_endpoint_sound he (fun hs => (mem []).mpr ⟨by simp [hs],by simp⟩) hend hm
  have hf : rate.num.toNat ≠ rate.den := fun h => hend (.inl h)
  have h0 : rate.num.toNat ≠ 0 := fun h => hend (.inr h)
  obtain ⟨hs,hr,⟨zero,hz,hzb⟩,_,_⟩ := poissonRuntime_shape he
  cases hu : m.map (1 : Nat) with
  | error e =>
    simp only [poissonRuntime,hs,Option.isSome_none,Bool.false_eq_true,ite_false,dite_eq_left hr,
      hz,hzb,Bool.not_true,Bind.bind,Except.bind,Pure.pure,Except.pure,ite_eq_right hend,hu] at he
    contradiction
  | ok unit =>
    let num := rate.num.toNat
    let den := rate.den
    let hn := poissonRate_le rate hr.1 hr.2
    have eq : m.poissonInteriorUnchecked v.unpack v.pack num den rate.den_pos hn unit.forward
        poissonSampleThen = out := by
      apply Except.ok.inj
      simpa only [poissonRuntime,hs,Option.isSome_none,Bool.false_eq_true,ite_false,dite_eq_left hr,
        hz,hzb,Bool.not_true,Bind.bind,Except.bind,Pure.pure,Except.pure,ite_eq_right hend,hu,
        Internal.MeasurementProgram.poissonUnchecked,ite_eq_right hf,ite_eq_right h0] using he
    rw [← eq]
    obtain ⟨p,hp,hpriv⟩ := hm
    classical
    let q (ys : List (Domain.Carrier E)) : PMF Value :=
      if hy : Domain.member (v.domain m.inputDomain) ys then p (v.pack ys) ((mem ys).mpr hy)
      else PMF.pure (.optional none)
    have qmem (ys) (hy : Domain.member (v.domain m.inputDomain) ys) :
        q ys = p (v.pack ys) ((mem ys).mpr hy) := dite_eq_left hy
    let account : PoissonAccountingInput E Value := {
      inputDomain := v.domain m.inputDomain
      eval := fun ys => q ys
      -- A rejected child map supplies no claim. Construction has already
      -- acquired the actual zero and unit certificates used by the accountant.
      map := fun n => (m.map n).toOption.getD (.symmetric {})
      normalized := fun ys _ => (q ys).tsum_coe
      private' := by
        intro xs ys n hx hy hc
        rw [qmem xs hx,qmem ys hy]
        have close := (v.close m.inputDomain m.inputMetric (v.pack xs) (v.pack ys) n).mpr
          (by simpa only [v.unpack_pack] using hc)
        cases hd : m.map n with
        | error e =>
          change (PrivacyGuarantee.symmetric {}).Holds _ _
          refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩⟩ <;> intro b hb <;> cases hb
        | ok b => exact hpriv _ _ _ _ ((mem xs).mpr hx) ((mem ys).mpr hy) close hd }
    have az : (account.map 0).forward.zeroBound = true := by
      change ((m.map (0 : Nat)).toOption.getD (.symmetric {})).forward.zeroBound = true
      rw [hz]
      exact hzb
    have au : account.map 1 = unit := by
      change (m.map (1 : Nat)).toOption.getD (.symmetric {}) = unit
      rw [hu]
      rfl
    refine ⟨fun x _ => (NativeSession.normalized _
      (poissonSample_normalized num den rate.den_pos hn (v.unpack x))).bind q, ?_, ?_⟩
    · intro x hx
      apply poissonSampleThen_contextual (v.domain m.inputDomain) hs num den rate.den_pos hn
        (v.unpack x) ((v.member _ _).mp hx)
      intro ys hy
      rw [qmem ys hy]
      exact hp _ _
    · intro x y n b hx hy hc hb
      change Except.ok (poissonMap unit.forward ((num : Rat)/den) n) = .ok b at hb
      cases hb
      rw [poissonSampleThen_law,poissonSampleThen_law,← au]
      exact poissonMap_sound account hs num den rate.den_pos hn az (v.unpack x) (v.unpack y) n
        ((v.member _ _).mp hx) ((v.member _ _).mp hy) ((v.close _ _ _ _ _).mp hc)

private theorem poissonRuntime_certifies [Domain D] [MetricSpace D SymmetricDistance]
    {m out : Internal.MeasurementProgram D SymmetricDistance Value (Except Error) Release}
    {g : Measurement D SymmetricDistance Value Id Compact.Sampler} (hg : MeasurementRefines m g)
    (size : D → Option Nat) (unpack : Domain.Carrier D → List A) (pack : List A → Domain.Carrier D)
    (rate : Rat) (he : poissonRuntime m (size m.inputDomain) unpack pack rate = .ok out)
    (typed : ∀ (_ : size g.inputDomain = none) (hr : 0 ≤ rate ∧ rate ≤ 1)
      (_ : (g.map (0 : Nat)).forward.zeroBound = true),
      ∃ t : Measurement D SymmetricDistance Value Id Compact.Sampler,
        t.toProgram = g.toProgram.poissonUnchecked unpack pack rate.num.toNat rate.den
          rate.den_pos (poissonRate_le rate hr.1 hr.2) (g.map (1 : Nat)).forward (fun s k => s.bind k)) :
    ∃ t, MeasurementRefines out t := by
  obtain ⟨hs,hr,⟨zero,hz,hz'⟩,hd,hm⟩ := poissonRuntime_shape he
  have hz'' : (g.map (0 : Nat)).forward.zeroBound = true := by
    rw [hg.map (0 : Nat)] at hz
    cases hz
    exact hz'
  obtain ⟨t,ht⟩ := typed (hg.domain ▸ hs) hr hz''
  have desc : t.inputDomain = g.inputDomain ∧ t.inputMetric = g.inputMetric := by
    rw [ht]
    unfold Internal.MeasurementProgram.poissonUnchecked
    split
    · exact ⟨rfl,rfl⟩
    · split <;> exact ⟨rfl,rfl⟩
  refine ⟨t,hd.trans (hg.domain.trans desc.1.symm),hm.trans (hg.metric.trans desc.2.symm),?_,?_⟩
  · intro d
    have map := poissonRuntime_map m g.toProgram (hg.map (0 : Nat)) _ hs unpack pack rate hr hz'' d
      (fun _ => hg.map d) (fun _ _ => hg.map (1 : Nat))
    rw [he,← ht] at map
    exact map
  · intro x
    have ev := poissonRuntime_eval_refines m g.toProgram _ hs unpack pack rate hr out he hg.eval x
    rw [← ht] at ev
    exact ev

private def PackedMeasurement.poisson (p : PackedMeasurement) (rate : Rat) :
    Except Error {r : PackedMeasurement // (r.certified ↔ p.certified) ∧
      ∀ g, r.assumptions g ↔ p.assumptions g} :=
  match p with
  | ⟨⟨.natList,.symmetric⟩,m,obs⟩ =>
    let p : PackedMeasurement := ⟨⟨.natList,.symmetric⟩,m,obs⟩
    match he : poissonRuntime m m.inputDomain.size id id rate with
    | .error e => throw e
    | .ok r =>
      let out := p.derive r
        (fun t ht => poissonRuntime_certifies ht (·.size) id id rate he (fun hs hr hz =>
          ⟨_,makePoissonExact_toProgram t hs _ _ _ (poissonRate_le rate hr.1 hr.2) hz⟩))
        (fun g h => poissonRuntime_sound PoissonPopulation.vector he (p.valid g h).2)
      return ⟨out,Iff.rfl,fun _ => Iff.rfl⟩
  | ⟨⟨.intList,.symmetric⟩,m,obs⟩ =>
    let p : PackedMeasurement := ⟨⟨.intList,.symmetric⟩,m,obs⟩
    match he : poissonRuntime m m.inputDomain.size id id rate with
    | .error e => throw e
    | .ok r =>
      let out := p.derive r
        (fun t ht => poissonRuntime_certifies ht (·.size) id id rate he (fun hs hr hz =>
          ⟨_,makePoissonExact_toProgram t hs _ _ _ (poissonRate_le rate hr.1 hr.2) hz⟩))
        (fun g h => poissonRuntime_sound PoissonPopulation.vector he (p.valid g h).2)
      return ⟨out,Iff.rfl,fun _ => Iff.rfl⟩
  | ⟨⟨.f32List,.symmetric⟩,m,obs⟩ =>
    let p : PackedMeasurement := ⟨⟨.f32List,.symmetric⟩,m,obs⟩
    match he : poissonRuntime m m.inputDomain.size id id rate with
    | .error e => throw e
    | .ok r =>
      let out := p.derive r
        (fun t ht => poissonRuntime_certifies ht (·.size) id id rate he (fun hs hr hz =>
          ⟨_,makePoissonExact_toProgram t hs _ _ _ (poissonRate_le rate hr.1 hr.2) hz⟩))
        (fun g h => poissonRuntime_sound PoissonPopulation.vector he (p.valid g h).2)
      return ⟨out,Iff.rfl,fun _ => Iff.rfl⟩
  | ⟨⟨.f64Array,.symmetric⟩,m,obs⟩ =>
    let p : PackedMeasurement := ⟨⟨.f64Array,.symmetric⟩,m,obs⟩
    match he : poissonRuntime m m.inputDomain.size (fun xs => xs.data.toList) packFloatPopulation rate with
    | .error e => throw e
    | .ok r =>
      let out := p.derive r
        (fun t ht => poissonRuntime_certifies ht (·.size) (fun xs => xs.data.toList) packFloatPopulation rate he
          (fun hs hr hz => ⟨_,makePoissonFloatArrayExact_toProgram t hs _ _ _ (poissonRate_le rate hr.1 hr.2) hz⟩))
        (fun g h => poissonRuntime_sound PoissonPopulation.floatArray he (p.valid g h).2)
      return ⟨out,Iff.rfl,fun _ => Iff.rfl⟩
  | _ => throw .type

@[no_expose, export odp_lean_make_poisson]
def ffiMakePoisson (p : PackedMeasurement) (bits : UInt64) : Except UInt64 PackedMeasurement := (do
  if p.interactive then throw .type
  let some rate := Model.toRat? (Numerics.ofFloat (Float.ofBits bits)) | throw .invalidDistance
  return (← p.poisson rate).val : Except Error PackedMeasurement).mapError Error.code

theorem ffiMakePoisson_certified (p r : PackedMeasurement) (bits : UInt64)
    (he : ffiMakePoisson p bits = .ok r) : r.certified ↔ p.certified := by
  unfold ffiMakePoisson at he
  cases hi : p.interactive <;> cases hb : Model.toRat? (Numerics.ofFloat (Float.ofBits bits)) <;>
    simp [hi,hb,Bind.bind,Except.bind,throw,Except.mapError] at he
  rename_i rate
  cases hp : p.poisson rate with
  | error e => simp [hp] at he
  | ok q =>
    simp [hp,Pure.pure,Except.pure] at he
    subst r
    exact q.property.1

theorem ffiMakePoisson_assumptions (p r : PackedMeasurement) (bits : UInt64)
    (he : ffiMakePoisson p bits = .ok r) (g : NativeSession.Guard) :
    r.assumptions g ↔ p.assumptions g := by
  unfold ffiMakePoisson at he
  cases hi : p.interactive <;> cases hb : Model.toRat? (Numerics.ofFloat (Float.ofBits bits)) <;>
    simp [hi,hb,Bind.bind,Except.bind,throw,Except.mapError] at he
  rename_i rate
  cases hp : p.poisson rate with
  | error e => simp [hp] at he
  | ok q =>
    simp [hp,Pure.pure,Except.pure] at he
    subst r
    exact q.property.2 g

@[export odp_lean_measure_compose]
def ffiMeasureCompose (ps : Array PackedMeasurement) : Except UInt64 PackedMeasurement :=
  (PackedMeasurement.compose ps.toList).mapError Error.code

@[export odp_lean_measure_pair]
def ffiMeasurePair (p q : PackedMeasurement) : Except UInt64 PackedMeasurement :=
  (p.pair q).mapError Error.code

/-- `make_chain_mt` does not change whether the child returns an interactive handle. -/
theorem ffiThenMeasurement_interactive (p : Packed) (q r : PackedMeasurement)
    (h : ffiThenMeasurement p q = .ok r) : r.interactive = q.interactive := by
  have hr := mapError_ok h
  unfold Packed.thenMeasurement at hr
  split at hr <;> try contradiction
  dsimp only at hr
  split at hr <;> cases hr
  exact PackedMeasurement.ofChainMTProgram_interactive ..

/-- `make_chain_mt` preserves an explicit unchecked interactive opt-in
    without discarding the observations of built-in interactive children. -/
theorem ffiThenMeasurement_unchecked (p : Packed) (q r : PackedMeasurement)
    (h : ffiThenMeasurement p q = .ok r) :
    r.observation = .uncheckedInteractive ↔ q.observation = .uncheckedInteractive := by
  have hr := mapError_ok h
  unfold Packed.thenMeasurement at hr
  split at hr <;> try contradiction
  dsimp only at hr
  split at hr <;> cases hr
  exact PackedMeasurement.ofChainMTProgram_unchecked ..

#print axioms ffiThenMeasurement_interactive
#print axioms ffiThenMeasurement_unchecked

/-- A successful generic pair does not inherit either child's interactive policy. -/
theorem ffiMeasurePair_unchecked (p q r : PackedMeasurement) (h : ffiMeasurePair p q = .ok r) :
    r.observation = .uncheckedInteractive ↔ (p.interactive || q.interactive) = true := by
  have hr := mapError_ok h
  unfold PackedMeasurement.pair at hr
  split at hr <;> try contradiction
  dsimp only at hr
  split at hr <;> cases hr
  exact PackedMeasurement.ofProgram_unchecked ..

/-- No interactive occurrence in a generic flat roster confers a policy on the roster. -/
theorem ffiMeasureCompose_unchecked (ps : Array PackedMeasurement) (r : PackedMeasurement)
    (h : ffiMeasureCompose ps = .ok r) :
    r.observation = .uncheckedInteractive ↔ ∃ p ∈ ps.toList, p.interactive = true := by
  have hr := mapError_ok h
  generalize eq : ps.toList = qs at hr ⊢
  cases qs with
  | nil => contradiction
  | cons first rest =>
    unfold PackedMeasurement.compose at hr
    dsimp only at hr
    split at hr <;> try contradiction
    split at hr <;> try contradiction
    split at hr <;> cases hr
    exact (PackedMeasurement.ofProgram_unchecked ..).trans List.any_eq_true

theorem ffiThenMeasurement_certified (p : Packed) (q r : PackedMeasurement)
    (h : ffiThenMeasurement p q = .ok r) : r.certified ↔ p.certified ∧ q.certified :=
  p.thenMeasurement_certified q r (mapError_ok h)

theorem ffiMeasurePair_certified (p q r : PackedMeasurement) (h : ffiMeasurePair p q = .ok r) :
    r.certified ↔ p.certified ∧ q.certified := p.pair_certified q r (mapError_ok h)

theorem ffiMeasureCompose_certified (ps : Array PackedMeasurement) (r : PackedMeasurement)
    (h : ffiMeasureCompose ps = .ok r) : r.certified ↔ ∀ p ∈ ps.toList, p.certified :=
  PackedMeasurement.compose_certified ps.toList r (mapError_ok h)

@[export odp_lean_measure_invoke]
def ffiMeasureInvoke (p : PackedMeasurement) (v : Value) : EIO UInt64 Value :=
  EIO.adapt Error.code (p.invoke v)

theorem ffiMeasureInvoke_ok (p : PackedMeasurement) (v : Value) (x : Domain.Carrier p.input.D)
    (hx : p.inputSpace.readMember v = .ok x) (w u : Void IO.RealWorld) (a : Value) :
    ffiMeasureInvoke p v w = .ok a u ↔ runRelease (p.value.eval x) w = .ok a u := by
  unfold ffiMeasureInvoke PackedMeasurement.invoke
  simp only [hx]
  constructor
  · exact eioAdapt_success _ _ _ _ _
  · intro he
    unfold EIO.adapt
    simp only [he]

/-- At the actual exported boundary, successful decoding selects the one-shot
    law proved by `valid`. The source and the callback premises are separate. -/
theorem ffiMeasureInvoke_contextual (p : PackedMeasurement) {g : NativeSession.Guard}
    (hp : p.assumptions g) :
    ∃ law : Contextual.InputLaw p.value, Contextual.Private p.value law ∧
      ∀ env, NativeSession.Opened g env → ∀ v x (hx : p.inputSpace.readMember v = .ok x) test,
        NativeSession.coins {z | ∃ a u, ffiMeasureInvoke p v ((env z.2).before z.1) = .ok a u ∧
          test a = true} = ((law x (PackedSpace.readMember_sound p.inputSpace v x hx).2).map test) true := by
  obtain ⟨law,hpriv,hobs⟩ := Contextual.observed (p.valid g hp).2
  refine ⟨law,hpriv,fun env he v x hx test => ?_⟩
  have heq : {z : NativeSession.Sources | ∃ a u,
        ffiMeasureInvoke p v ((env z.2).before z.1) = .ok a u ∧ test a = true} =
      NativeSession.event env (p.value.eval x) test := by
    ext z
    exact exists_congr (fun a => exists_congr (fun u =>
      and_congr_left' (ffiMeasureInvoke_ok p v x hx _ u a)))
  rw [heq]
  exact hobs env he x (PackedSpace.readMember_sound p.inputSpace v x hx).2 test

/-- Starting the exported fixed-budget invocation on valid encoded data
    yields the same bound handle and new cell as the initializer. -/
theorem ffiMeasureInvoke_budgetComposition (s : PackedSpace)
    (d : Metric.Distance s.kind.M) (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee)
    (x : Domain.Carrier s.kind.D) (valid : Domain.member s.domain x)
    (w v u : Void IO.RealWorld) (h : IO.FS.Handle) (opened : Entropy.openSource w = .ok h v)
    (cell : Std.Mutex (BudgetSlot R)) (allocated : Std.Mutex.new (BudgetSlot.initial initial) v = .mk cell u) :
    ffiMeasureInvoke (packBudgetComposition s d initial charge privacy)
      (.mk s.kind.code (cast s.kind.carrier_eq x)) w =
        .ok (.queryable (bindBudgetState s d charge x valid cell)) u := by
  let p := packBudgetComposition s d initial charge privacy
  have he := PackedSpace.readMember_encoded s x valid
  change p.inputSpace.readMember (.mk s.kind.code (cast s.kind.carrier_eq x)) = .ok x at he
  apply (ffiMeasureInvoke_ok p _ x he w u _).mpr
  obtain ⟨hk,hr⟩ := packBudgetComposition_runRelease s d initial charge privacy x valid w v h opened
  rw [allocated] at hr
  exact hr

/-- Successful measurement invocation at the exported boundary preserves
    the actual checked input and executed release. -/
theorem ffiMeasureInvoke_success (p : PackedMeasurement) (v : Value)
    (w u : Void IO.RealWorld) (a : Value) (he : ffiMeasureInvoke p v w = .ok a u) :
    ∃ x, p.inputSpace.readMember v = .ok x ∧
      runRelease (p.value.eval x) w = .ok a u :=
  p.invoke_success v w u a (eioAdapt_success _ _ _ _ _ he)

@[export odp_lean_measure_map]
def ffiMeasureMap (p : PackedMeasurement) (d : Value) : Except UInt64 Value := (p.map d).mapError Error.code

theorem ffiMeasureMap_ok (p : PackedMeasurement) (d : Value) (raw : p.input.distance.denote)
    (hd : d.readDistance p.input = .ok raw) (b : PrivacyGuarantee) :
    ffiMeasureMap p d = .ok (.mk .guarantee b) ↔
      p.value.map (cast p.input.distance_eq.symm raw) = .ok b := by
  unfold ffiMeasureMap PackedMeasurement.map
  cases hm : p.value.map (cast p.input.distance_eq.symm raw) <;>
    simp [Bind.bind,Except.bind,hd,hm,Pure.pure,Except.pure,Except.mapError]

/-- Unconditional mass of each successful return at the exported boundary.
    Errors are not counted as values or conditioned away. -/
noncomputable def contextualInvokeLaw (p : PackedMeasurement) (v : Value) (env : Entropy.Stream → Entropy.Session) :
    Law Value := fun a => NativeSession.coins
      {z | ∃ u, ffiMeasureInvoke p v ((env z.2).before z.1) = .ok a u}

/-- The PMF that justifies successful map results also gives the mass of
    every actual return after checked input decoding. -/
theorem ffiMeasureInvoke_contextual_law (p : PackedMeasurement) {g : NativeSession.Guard}
    (hp : p.assumptions g) :
    ∃ law : Contextual.InputLaw p.value, Contextual.Private p.value law ∧
      ∀ env, NativeSession.Opened g env → ∀ v x (hx : p.inputSpace.readMember v = .ok x),
        contextualInvokeLaw p v env = law x (PackedSpace.readMember_sound p.inputSpace v x hx).2 := by
  classical
  obtain ⟨law,hpriv,hobs⟩ := ffiMeasureInvoke_contextual p hp
  refine ⟨law,hpriv,fun env he v x hx => ?_⟩
  funext a
  have h := hobs env he v x hx (fun b => decide (b = a))
  have eventEq : {s : NativeSession.Sources | ∃ b t,
      ffiMeasureInvoke p v ((env s.2).before s.1) = .ok b t ∧ decide (b = a) = true} =
      {s | ∃ t, ffiMeasureInvoke p v ((env s.2).before s.1) = .ok a t} := by
    ext s
    exact ⟨fun ⟨b,t,hb,ha⟩ => ⟨t,of_decide_eq_true ha ▸ hb⟩,fun ⟨t,ht⟩ => ⟨a,t,ht,by simp⟩⟩
  rw [eventEq,PMF.map_apply,tsum_eq_single a] at h
  · simpa [contextualInvokeLaw] using h
  · intro i hi
    simp [hi]

/-- Successful ABI decoding and mapping give the advertised guarantee on
    the actual return laws, under explicit callback and source assumptions. -/
theorem ffiMeasureInvoke_contextual_privacy (p : PackedMeasurement) {g : NativeSession.Guard}
    (hp : p.assumptions g) (v w d : Value) (x y : Domain.Carrier p.input.D)
    (raw : p.input.distance.denote) (hx : p.inputSpace.readMember v = .ok x)
    (hy : p.inputSpace.readMember w = .ok y) (hd : d.readDistance p.input = .ok raw)
    (hc : MetricSpace.close p.value.inputDomain p.value.inputMetric x y
      (cast p.input.distance_eq.symm raw))
    (b : PrivacyGuarantee) (hb : ffiMeasureMap p d = .ok (.mk .guarantee b))
    (sx sy : Entropy.Stream → Entropy.Session) (hsx : NativeSession.Opened g sx) (hsy : NativeSession.Opened g sy) :
    b.Holds (contextualInvokeLaw p v sx) (contextualInvokeLaw p w sy) ∧
      (contextualInvokeLaw p v sx).IsProbability ∧ (contextualInvokeLaw p w sy).IsProbability := by
  obtain ⟨law,hpriv,hobs⟩ := ffiMeasureInvoke_contextual_law p hp
  rw [hobs sx hsx v x hx,hobs sy hsy w y hy]
  exact ⟨hpriv x y _ b _ _ hc ((ffiMeasureMap_ok p d raw hd b).1 hb), PMF.tsum_coe _, PMF.tsum_coe _⟩

/-- Integral scores are accepted only when exactly representable in binary64. -/
private def exactCandidateScore (q : Rat) : Option Float :=
  let x := Numerics.roundUp q
  if Model.toRat? x = some q then some (Numerics.toFloat x) else none

private def candidateScore : Value → Option Float
  | .mk .float x => some x
  | .mk .nat x => exactCandidateScore x
  | .mk .int x => exactCandidateScore x
  | _ => none

/-- Validation is total postprocessing of a child release. An invalid shape,
    inexact integer score or NaN is an ordinary rejected candidate, not an
    observable exception. -/
private def scoredCandidate (a : Value) : Option (Float × Value) := do
  let (score,candidate) ← match a with
    | .list xs => do
      if xs.size != 2 then none else
        pure (← xs[0]?, ← xs[1]?)
    | .mk (.pair _ _) _ | .product _ _ => do
      pure (← a.first, ← a.second)
    | _ => none
  let score ← candidateScore score
  if score.isNaN then none else some (score,Value.pair (.mk .float score) candidate)

private def scoredCandidateRank : Option (Float × Value) → Nat :=
  optionalCandidateRank (fun a => candidateFloatRank a.1)

private def scoredCandidatePasses (threshold : Float) (a : Option (Float × Value)) : Bool :=
  a.any (fun b => candidatePasses threshold b.1)

open Compact (Sampler) in
private theorem maximumFoldRelease_refines [LE S] [DecidableLE S]
    {r : Release A} {p : Sampler A} (hr : Release.Refines r p)
    (score : A → S) (n : Nat) (b : A) :
    Release.Refines (fun h => maximumFoldRun (r h) score n b)
      (Sampler.repeatCount (fun a => Sampler.map (latestMaximum score a) p) n b) := by
  induction n generalizing b with
  | zero =>
    apply (Release.Refines.pure b).congr
    funext xs
    unfold Sampler.logical
    rw [Sampler.run_pure,Sampler.repeatCount_run_zero]
  | succ n ih =>
    let step := fun b => Sampler.map (latestMaximum score b) p
    have he : (p.bind fun a => Sampler.repeatCount step n (latestMaximum score b a)).logical =
        (Sampler.repeatCount step (n+1) b).logical := by
      funext xs
      unfold Sampler.logical
      rw [Sampler.repeatCount_run_succ,Sampler.run_bind,Sampler.run_bind]
      unfold step Sampler.map
      rw [Sampler.run_bind]
      cases h : p.run (Compact.cursor xs) with
      | none => rfl
      | some z => obtain ⟨a,d⟩ := z; rfl
    have hbind := hr.bind (fun a => ih (latestMaximum score b a))
    exact hbind.congr he

open Compact (Sampler) in
private theorem maximumAtCountRelease_refines [LE S] [DecidableLE S]
    {r : Release A} {p : Sampler A} (hr : Release.Refines r p)
    (score : A → S) (n : Nat) :
    Release.Refines (fun h => maximumAtCountRun (r h) score n)
      (match n with
      | 0 => Sampler.pure none
      | k+1 => Sampler.map some (positiveMaximumFold p score k)) := by
  cases n with
  | zero => exact Release.Refines.pure none
  | succ n =>
    let step := fun b => Sampler.map (latestMaximum score b) p
    have he : (p.bind fun a => Sampler.map some (Sampler.repeatCount step n a)).logical =
        (Sampler.map some (positiveMaximumFold p score n)).logical := by
      simp only [Sampler.map,positiveMaximumFold,Sampler.logical_bind,bind_assoc]
      rfl
    have hbind := hr.bind (fun a => (maximumFoldRelease_refines hr score n a).map some)
    exact hbind.congr he

private theorem firstPassingRelease_succ (r : Release A) (keep : A → Bool) (n : Nat) :
    (fun h => firstPassingAtCountRun (r h) keep (n+1)) =
      (r >>= fun a => if keep a then pure (some a) else
        (fun h => firstPassingAtCountRun (r h) keep n)) := by
  funext h c
  rw [firstPassingAtCountRun]
  change (r h c >>= fun (a,d) =>
    if keep a then pure (some a,d) else firstPassingAtCountRun (r h) keep n d) =
    (r h c >>= fun (a,d) =>
      (if keep a then (pure (some a) : Release (Option A)) else
        (fun h => firstPassingAtCountRun (r h) keep n)) h d)
  congr 1
  funext z
  obtain ⟨a,d⟩ := z
  cases ha : keep a
  · simp [ha]
  · simp [ha]
    rfl

open Compact (Sampler) in
private theorem firstPassingRelease_refines
    {r : Release A} {p : Sampler A} (hr : Release.Refines r p)
    (keep : A → Bool) (n : Nat) :
    Release.Refines (fun h => firstPassingAtCountRun (r h) keep n)
      (firstPassingAtCount p keep n) := by
  induction n with
  | zero => exact Release.Refines.pure none
  | succ n ih =>
    rw [firstPassingAtCount]
    have hbind : Release.Refines
        (r >>= fun a => if keep a then pure (some a) else
          (fun h => firstPassingAtCountRun (r h) keep n))
        (p.bind fun a => if keep a then Sampler.pure (some a) else firstPassingAtCount p keep n) := by
      apply hr.bind
      intro a
      cases h : keep a
      · simpa only [h,Bool.false_eq_true,ite_false] using ih
      · simpa only [h,ite_true] using Release.Refines.pure (some a)
    rw [firstPassingRelease_succ]
    exact hbind

open Compact (Sampler) in
private theorem countedSelectionRelease_refines [LE S] [DecidableLE S]
    {r : Release A} {p : Sampler A} (hr : Release.Refines r p)
    (count : Sampler Nat) (score : A → S) (keep : Option (A → Bool)) :
    Release.Refines (fun h => countedSelectionRun ((samplerRelease count) h) (r h) score keep)
      (match keep with
      | none => randomMaximumFold count p score
      | some f => randomFirstPassing count p f) := by
  cases keep with
  | none =>
    exact (samplerRelease_refines count).bind (maximumAtCountRelease_refines hr score)
  | some f =>
    exact (samplerRelease_refines count).bind (firstPassingRelease_refines hr f)

private theorem maximumFoldRelease_realizes [LE S] [DecidableLE S]
    {O : NativeSession.Observer Release} {r : Release A} {p : PMF A}
    (hr : NativeSession.Realizes O r p) (score : A → S) (n : Nat) (b : A) :
    NativeSession.Realizes O (fun h => maximumFoldRun (r h) score n b)
      (maximumFoldKernel p score n b) := by
  induction n generalizing b with
  | zero => exact NativeSession.ret b
  | succ n ih => exact NativeSession.seq hr (fun a => ih (latestMaximum score b a))

private theorem maximumAtCountRelease_realizes [LE S] [DecidableLE S]
    {O : NativeSession.Observer Release} {r : Release A} {p : PMF A}
    (hr : NativeSession.Realizes O r p) (score : A → S) (n : Nat) :
    NativeSession.Realizes O (fun h => maximumAtCountRun (r h) score n)
      (maximumAtCountKernel p score n) := by
  cases n with
  | zero => exact NativeSession.ret none
  | succ n => exact NativeSession.seq hr (fun a =>
      NativeSession.Realizes.map (maximumFoldRelease_realizes hr score n a) some)

private theorem firstPassingRelease_realizes
    {O : NativeSession.Observer Release} {r : Release A} {p : PMF A}
    (hr : NativeSession.Realizes O r p) (keep : A → Bool) (n : Nat) :
    NativeSession.Realizes O (fun h => firstPassingAtCountRun (r h) keep n)
      (firstPassingAtCountKernel p keep n) := by
  induction n with
  | zero => exact NativeSession.ret none
  | succ n ih =>
    rw [firstPassingRelease_succ, firstPassingAtCountKernel]
    apply NativeSession.seq hr
    intro a
    cases keep a
    · simp only [Bool.false_eq_true,ite_false]
      exact ih
    · simp only [ite_true]
      exact NativeSession.ret (some a)

/-- The shared counted driver realizes its kernel when the child does, without a
    finite-tape representation for the child. The cursor is committed by the actual loop. -/
private theorem countedSelectionRelease_contextual [LE S] [DecidableLE S]
    {r : Release A} {p : PMF A} {g : NativeSession.Guard}
    (hr : NativeSession.Realizes (NativeSession.observe NativeSession.coins g) r p)
    (count : Compact.Sampler Nat) (hc : count.Normalized) (score : A → S) (keep : Option (A → Bool)) :
    NativeSession.Realizes (NativeSession.observe NativeSession.coins g)
      (fun h => countedSelectionRun (samplerRelease count h) (r h) score keep)
      (countedSelectionKernel (NativeSession.normalized count hc) p score keep) := by
  cases keep with
  | none =>
    exact NativeSession.seq (NativeSession.sampler_realizes count hc) (maximumAtCountRelease_realizes hr score)
  | some f =>
    exact NativeSession.seq (NativeSession.sampler_realizes count hc) (firstPassingRelease_realizes hr f)

/-- Total candidate decoding is applied to each completed child release. -/
private def scoredCandidateRelease (draw : Release Value) : Release (Option (Float × Value)) :=
  fun h c => do
    let (a,d) ← draw h c
    return (scoredCandidate a,d)

/-- The generic cursor-threading loops refine the typed counted samplers
    when each draw is interpreted as its finite-tape execution. -/
private def countedCandidateRelease (draw : Release Value) (count : Compact.Sampler Nat)
    (threshold : Option Float) : Release (Option Value) := fun h c => do
  let (result,c) ← countedSelectionRun
    (samplerRelease count h)
    (scoredCandidateRelease draw h) scoredCandidateRank (threshold.map scoredCandidatePasses) c
  return (result.join.map Prod.snd,c)

/-- Interpret the payload in a scored release without changing its score or
    rejected shape. `project` must be a fixed function of the packed payload. -/
@[no_expose] def projectScoredCandidate {B : Type} (project : Value → B) (a : Value) : Option (Float × B) :=
  (scoredCandidate a).map (fun (s,v) => (s,project v))

private theorem countedCandidateRelease_project {B : Type} (draw : Release Value)
    (count : Compact.Sampler Nat) (threshold : Option Float) (project : Value → B) :
    (fun a => a.map project) <$> countedCandidateRelease draw count threshold =
      (fun (a : Option (Option (Float × B))) => a.join.map Prod.snd) <$>
        (fun h => countedSelectionRun (samplerRelease count h)
          (((projectScoredCandidate project) <$> draw) h)
          (optionalCandidateRank (fun (a : Float × B) => candidateFloatRank a.1))
          (threshold.map (fun t a => a.any (fun b => candidatePasses t b.1)))) := by
  let : LawfulMonad (EIO Error) := .mk'
    (id_map := fun r => by
      funext w
      change EST.bind r (fun a => EST.pure a) w = _
      unfold EST.bind
      cases r w <;> rfl)
    (pure_bind := fun _ _ => rfl)
    (bind_assoc := fun r f g => by
      funext w
      change EST.bind (EST.bind r f) g w = EST.bind r (fun a => EST.bind (f a) g) w
      unfold EST.bind
      cases r w <;> rfl)
    (map_const := fun _ _ => rfl)
  let q := fun a : Option (Float × Value) => a.map (fun (s,v) => (s,project v))
  let score := optionalCandidateRank (fun (a : Float × B) => candidateFloatRank a.1)
  let keep := threshold.map (fun t (a : Option (Float × B)) => a.any (fun b => candidatePasses t b.1))
  have rank : scoredCandidateRank = score ∘ q := by
    funext a
    cases a <;> rfl
  have pass : threshold.map scoredCandidatePasses = keep.map (· ∘ q) := by
    cases threshold with
    | none => rfl
    | some t =>
      change some (scoredCandidatePasses t) = some _
      congr 1
      funext a
      cases a <;> rfl
  funext h c
  let run := countedSelectionRun (samplerRelease count h) (scoredCandidateRelease draw h)
    scoredCandidateRank (threshold.map scoredCandidatePasses) c
  let finish := fun (a : Option (Option (Float × B))) => a.join.map Prod.snd
  have step := countedSelectionRun_project (samplerRelease count h) (scoredCandidateRelease draw h) q score keep c
  rw [← rank,← pass] at step
  have projected : ((projectScoredCandidate project <$> draw) h) =
      fun c => scoredCandidateRelease draw h c >>= fun (a,d) => pure (q a,d) := by
    funext c w
    change EST.bind (draw h c) (fun (a,d) => EST.pure (projectScoredCandidate project a,d)) w =
      EST.bind (EST.bind (draw h c) (fun (a,d) => EST.pure (scoredCandidate a,d)))
        (fun (a,d) => EST.pure (q a,d)) w
    unfold EST.bind
    cases draw h c w <;> rfl
  change (countedCandidateRelease draw count threshold h c >>= fun (a,d) => pure (a.map project,d)) =
    (countedSelectionRun (samplerRelease count h) ((projectScoredCandidate project <$> draw) h)
      score keep c >>= fun (a,d) => pure (finish a,d))
  rw [projected]
  change ((run >>= fun (a,d) => pure (a.join.map Prod.snd,d)) >>= fun (a,d) => pure (a.map project,d)) =
    (countedSelectionRun (samplerRelease count h)
      (fun c => scoredCandidateRelease draw h c >>= fun (a,d) => pure (q a,d)) score keep c >>=
      fun (a,d) => pure (finish a,d))
  rw [← step]
  simp only [bind_assoc]
  congr 1
  funext ⟨a,d⟩
  simp only [pure_bind]
  cases a with
  | none => rfl
  | some a => cases a <;> rfl

/-- Scoring and payload decoding are deterministic maps around the live counted kernel. -/
private theorem countedCandidateRelease_contextual
    {draw : Release Value} {p : PMF Value} {g : NativeSession.Guard}
    (hr : NativeSession.Realizes (NativeSession.observe NativeSession.coins g) draw p)
    (count : Compact.Sampler Nat) (hc : count.Normalized) (threshold : Option Float) :
    NativeSession.Realizes (NativeSession.observe NativeSession.coins g)
      (countedCandidateRelease draw count threshold)
      ((countedSelectionKernel (NativeSession.normalized count hc) (p.map scoredCandidate)
        scoredCandidateRank (threshold.map scoredCandidatePasses)).map (fun a => a.join.map Prod.snd)) := by
  have hs : NativeSession.Realizes (NativeSession.observe NativeSession.coins g)
      (scoredCandidateRelease draw) (p.map scoredCandidate) := NativeSession.Realizes.map hr _
  let run : Release (Option (Option (Float × Value))) := fun h =>
    countedSelectionRun (samplerRelease count h) (scoredCandidateRelease draw h)
      scoredCandidateRank (threshold.map scoredCandidatePasses)
  have he : countedCandidateRelease draw count threshold = (fun a => a.join.map Prod.snd) <$> run := rfl
  rw [he]
  apply NativeSession.Realizes.map
  exact countedSelectionRelease_contextual hs count hc scoredCandidateRank
    (threshold.map scoredCandidatePasses)

open Compact (Sampler) in
/-- The actual counted IO release refines its typed sampler, conditional on
    the child release refining its sampler. The count comes from the
    certified driver; decoding and selecting the payload are pure maps. -/
private theorem countedCandidateRelease_refines
    {draw : Release Value} {p : Sampler Value} (hr : Release.Refines draw p)
    (count : Sampler Nat) (threshold : Option Float) :
    Release.Refines (countedCandidateRelease draw count threshold)
      (Sampler.map (fun a => a.join.map Prod.snd)
        (match threshold with
        | none => randomMaximumFold count (Sampler.map scoredCandidate p) scoredCandidateRank
        | some t => randomFirstPassing count (Sampler.map scoredCandidate p) (scoredCandidatePasses t))) := by
  have hd : Release.Refines (scoredCandidateRelease draw) (Sampler.map scoredCandidate p) :=
    hr.map scoredCandidate
  cases threshold with
  | none =>
    exact (countedSelectionRelease_refines hd count scoredCandidateRank none).map
      (fun a => a.join.map Prod.snd)
  | some t =>
    exact (countedSelectionRelease_refines hd count scoredCandidateRank
      (some (scoredCandidatePasses t))).map (fun a => a.join.map Prod.snd)

/-- A completed native action, with its evaluation witness erased at runtime. -/
private def observedRelease (r : Release A) (h : IO.FS.Handle) (c : Compact.Cursor) :
    EIO Error { z : A × Compact.Cursor //
      ∃ w u : Void IO.RealWorld, r h c w = .ok z u } :=
  fun w =>
    match he : r h c w with
    | .ok z u => .ok ⟨z,⟨w,u,he⟩⟩ u
    | .error e u => .error e u

/-- A successful retry consists of zero or more continuations followed by
    a completed release. Only the proposition records the history. -/
private inductive ReleaseRetryRun (r : Release (Sum A Unit)) (h : IO.FS.Handle) :
    Compact.Cursor → A → Compact.Cursor → Prop where
  | done {c a d}
      (he : ∃ w u : Void IO.RealWorld, r h c w = .ok (.inl a,d) u) :
      ReleaseRetryRun r h c a d
  | next {c d a e}
      (he : ∃ w u : Void IO.RealWorld, r h c w = .ok (.inr (),d) u)
      (rest : ReleaseRetryRun r h d a e) : ReleaseRetryRun r h c a e

private abbrev RetryCursor (r : Release (Sum A Unit)) (h : IO.FS.Handle)
    (initial : Compact.Cursor) :=
  { c : Compact.Cursor // ∀ a d, ReleaseRetryRun r h c a d → ReleaseRetryRun r h initial a d }

local instance : Nonempty Error := ⟨.failedFunction⟩

/-- Native retry uses the actual release with a proof-erased prefix invariant. -/
private def retryLoop (r : Release (Sum A Unit)) (h : IO.FS.Handle) (initial : Compact.Cursor)
    (cur : RetryCursor r h initial) :
    EIO Error { z : A × Compact.Cursor // ReleaseRetryRun r h initial z.1 z.2 } := do
  let z ← observedRelease r h cur.val
  match he : z.val with
  | (.inl a,d) =>
    return ⟨(a,d),by
      have hz := z.property
      rw [he] at hz
      exact cur.property a d (.done hz)⟩
  | (.inr (),d) =>
    retryLoop r h initial ⟨d,by
      have hz := z.property
      rw [he] at hz
      intro a e hrest
      exact cur.property a e (.next hz hrest)⟩
partial_fixpoint

private def retryReleaseCertified (r : Release (Sum A Unit)) (h : IO.FS.Handle)
    (initial : Compact.Cursor) :
    EIO Error { z : A × Compact.Cursor // ReleaseRetryRun r h initial z.1 z.2 } :=
  retryLoop r h initial ⟨initial,fun _ _ he => he⟩

private def retryRelease (r : Release (Sum A Unit)) : Release A :=
  fun h c => do
    return (← retryReleaseCertified r h c).val

/-- Diagnostic bounded stage: only acceptance after exactly n retries is a hit.
    It is used in the proof of the unbounded runner, not on the invocation path. -/
private def retryStage (r : Release (Sum A Unit)) : Nat → Release (Option A)
  | 0 => (Sum.elim some (fun _ => none)) <$> r
  | n+1 => r >>= Sum.elim (fun _ => pure none) (fun _ => retryStage r n)

private theorem retryStage_realizes {O : NativeSession.Observer Release}
    {r : Release (Sum A Unit)} {p : PMF (Sum A Unit)} (hr : NativeSession.Realizes O r p) (n : Nat) :
    NativeSession.Realizes O (retryStage r n) (NativeSession.retryStageLaw p n) := by
  induction n with
  | zero => exact NativeSession.Realizes.map hr _
  | succ n ih =>
    apply NativeSession.seq hr
    intro a
    cases a with
    | inl _ => exact NativeSession.ret none
    | inr _ => exact ih

private theorem retryStage_zero_ok {r : Release (Sum A Unit)} {h : IO.FS.Handle}
    {c d : Compact.Cursor} {w u : Void IO.RealWorld} {a : A}
    (he : retryStage r 0 h c w = .ok (some a,d) u) : r h c w = .ok (.inl a,d) u := by
  rw [retryStage] at he
  change ((r >>= fun b => pure (Sum.elim some (fun _ => none) b)) h c w) = _ at he
  rw [releaseBind_apply] at he
  cases hs : r h c w with
  | error e v => rw [hs] at he; contradiction
  | ok z v =>
    obtain ⟨b,e⟩ := z
    rw [hs] at he
    cases b with
    | inr b => change EST.Out.ok (none,e) v = _ at he; cases he
    | inl b => change EST.Out.ok (some b,e) v = _ at he; cases he; rfl

private theorem retryStage_succ_ok {r : Release (Sum A Unit)} {h : IO.FS.Handle}
    {c d : Compact.Cursor} {w u : Void IO.RealWorld} {a : A} {n : Nat}
    (he : retryStage r (n+1) h c w = .ok (some a,d) u) :
    ∃ b v, r h c w = .ok (.inr (),b) v ∧ retryStage r n h b v = .ok (some a,d) u := by
  rw [retryStage,releaseBind_apply] at he
  cases hs : r h c w with
  | error e v => rw [hs] at he; contradiction
  | ok z v =>
    obtain ⟨b,e⟩ := z
    rw [hs] at he
    cases b with
    | inl b => change EST.Out.ok (none,e) v = _ at he; cases he
    | inr b => cases b; exact ⟨e,v,rfl,he⟩

private theorem observedRelease_ok {r : Release A} {h : IO.FS.Handle}
    {c : Compact.Cursor} {w u : Void IO.RealWorld} {z : A × Compact.Cursor}
    (he : r h c w = .ok z u) : observedRelease r h c w = .ok ⟨z,⟨w,u,he⟩⟩ u := by
  unfold observedRelease
  split
  · rename_i a v ha
    rw [he] at ha
    cases ha
    rfl
  · rename_i e v ha
    rw [he] at ha
    contradiction

private theorem retryStage_success {r : Release (Sum A Unit)} {h : IO.FS.Handle}
    {initial : Compact.Cursor} (cur : RetryCursor r h initial) (n : Nat)
    {w u : Void IO.RealWorld} {a : A} {d : Compact.Cursor}
    (he : retryStage r n h cur.val w = .ok (some a,d) u) :
    ∃ z, retryLoop r h initial cur w = .ok z u ∧ z.val = (a,d) := by
  induction n generalizing cur w with
  | zero =>
    rw [retryLoop,eioBind_apply,observedRelease_ok (retryStage_zero_ok he)]
    exact ⟨_,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨e,v,hs,ht⟩ := retryStage_succ_ok he
    rw [retryLoop,eioBind_apply,observedRelease_ok hs]
    exact ih ⟨e,fun _ _ rest => cur.property _ _ (.next ⟨w,v,hs⟩ rest)⟩ ht

private theorem retryStage_exclusive {r : Release (Sum A Unit)} {h : IO.FS.Handle}
    {c d e : Compact.Cursor} {w u v : Void IO.RealWorld} {a b : A} {n m : Nat}
    (hn : retryStage r n h c w = .ok (some a,d) u)
    (hm : retryStage r m h c w = .ok (some b,e) v) : n = m := by
  induction n generalizing m c w with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      obtain ⟨f,t,hs,_⟩ := retryStage_succ_ok hm
      rw [retryStage_zero_ok hn] at hs
      cases hs
  | succ n ih =>
    obtain ⟨f,t,hs,ht⟩ := retryStage_succ_ok hn
    cases m with
    | zero => rw [retryStage_zero_ok hm] at hs; cases hs
    | succ m =>
      obtain ⟨f',t',hs',ht'⟩ := retryStage_succ_ok hm
      rw [hs] at hs'
      cases hs'
      exact congrArg Nat.succ (ih ht ht')

private theorem retryStage_project_hit {B : Type} {r : Release (Sum A Unit)} (f : A → B)
    {h : IO.FS.Handle} {c d : Compact.Cursor} {w u : Void IO.RealWorld} {b : B} (n : Nat)
    (hit : retryStage (Sum.map f id <$> r) n h c w = .ok (some b,d) u) :
    ∃ a, retryStage r n h c w = .ok (some a,d) u ∧ f a = b := by
  have mapped {s v z y} (eq : (Sum.map f id <$> r) h s v = .ok z y) :
      ∃ a, r h s v = .ok (a,z.2) y ∧ Sum.map f id a = z.1 := by
    change ((r >>= fun a => pure (Sum.map f id a)) h s v) = _ at eq
    rw [releaseBind_apply] at eq
    cases hr : r h s v with
    | error e t => rw [hr] at eq; cases eq
    | ok pair t =>
      obtain ⟨a,endCursor⟩ := pair
      obtain ⟨z,endCursor'⟩ := z
      rw [hr] at eq
      change EST.Out.ok (Sum.map f id a,endCursor) t = .ok (z,endCursor') y at eq
      cases eq
      exact ⟨a,rfl,rfl⟩
  induction n generalizing c w with
  | zero =>
    obtain ⟨a,step,eq⟩ := mapped (retryStage_zero_ok hit)
    cases a with
    | inl a =>
      refine ⟨a,?_,Sum.inl.inj eq⟩
      rw [retryStage]
      change ((r >>= fun t => pure (Sum.elim some (fun _ => none) t)) h c w) = _
      rw [releaseBind_apply,step]
      rfl
    | inr a => cases eq
  | succ n ih =>
    obtain ⟨e,v,step,rest⟩ := retryStage_succ_ok hit
    obtain ⟨a,raw,eq⟩ := mapped step
    cases a with
    | inl a => cases eq
    | inr a =>
      cases a
      obtain ⟨a,run,same⟩ := ih rest
      exact ⟨a,by rw [retryStage,releaseBind_apply,raw]; exact run,same⟩

private theorem retryRelease_projected_contextual {B : Type} {r : Release (Sum A Unit)}
    (f : A → B) {p : PMF (Sum B Unit)} {g : NativeSession.Guard}
    (hr : NativeSession.Realizes (NativeSession.observe NativeSession.coins g) (Sum.map f id <$> r) p)
    (hp : p (.inr ()) < 1) :
    NativeSession.Realizes (NativeSession.observe NativeSession.coins g) (f <$> retryRelease r)
      (NativeSession.retryLaw p hp) := by
  apply NativeSession.retry_realizes hp (retryStage (Sum.map f id <$> r)) (retryStage_realizes hr)
  · intro n m frame a b d e w u hn hm
    obtain ⟨_,hn,_⟩ := retryStage_project_hit f n hn
    obtain ⟨_,hm,_⟩ := retryStage_project_hit f m hm
    exact retryStage_exclusive hn hm
  · intro n frame b d u hit
    obtain ⟨a,run,rfl⟩ := retryStage_project_hit f n hit
    let start : RetryCursor r frame.handle frame.cursor := ⟨frame.cursor,fun _ _ h => h⟩
    obtain ⟨z,hz,heq⟩ := retryStage_success start n run
    change ((retryRelease r >>= fun a => pure (f a)) frame.handle frame.cursor frame.world) = _
    rw [releaseBind_apply]
    unfold retryRelease retryReleaseCertified
    change (match (retryLoop r frame.handle frame.cursor start >>= fun out => pure out.val) frame.world with
      | .ok (a,d) u => EST.Out.ok (f a,d) u
      | .error e u => EST.Out.error e u) = _
    simp only [eioBind_apply,hz,eioPure_apply,heq]

private theorem retryRelease_contextual {r : Release (Sum A Unit)} {p : PMF (Sum A Unit)}
    {g : NativeSession.Guard} (hr : NativeSession.Realizes (NativeSession.observe NativeSession.coins g) r p)
    (hp : p (.inr ()) < 1) :
    NativeSession.Realizes (NativeSession.observe NativeSession.coins g) (retryRelease r)
      (NativeSession.retryLaw p hp) := by
  apply NativeSession.retry_realizes hp (retryStage r) (retryStage_realizes hr)
  · intro n m f a b d e w u hn hm
    exact retryStage_exclusive hn hm
  · intro n f a d u he
    let start : RetryCursor r f.handle f.cursor := ⟨f.cursor,fun _ _ h => h⟩
    obtain ⟨z,hz,heq⟩ := retryStage_success start n he
    unfold retryRelease retryReleaseCertified
    change (retryLoop r f.handle f.cursor start >>= fun out => pure out.val) f.world = _
    simp only [eioBind_apply,hz,eioPure_apply,heq]

open Compact (Sampler) in
private theorem ReleaseRetryRun.sound {r : Release (Sum A Unit)} {h : IO.FS.Handle}
    {body : Sampler (Sum A Unit)} {p : Sampler A}
    (hr : Release.Refines r body)
    (step : ∀ xs, p.logical xs =
      match body.logical xs with
      | none => none
      | some (.inl a,rest) => some (a,rest)
      | some (.inr (),rest) => p.logical rest)
    {c d : Compact.Cursor} {a : A} (run : ReleaseRetryRun r h c a d) :
    ∃ more, p.logical (c.view ++ more) = some (a,d.view) := by
  induction run with
  | @done c a d he =>
    obtain ⟨w,u,he⟩ := he
    obtain ⟨xs,hx⟩ := hr.support h c w (.inl a) d u he
    exact ⟨xs,by rw [step,hx]⟩
  | @next c d a e he rest ih =>
    obtain ⟨w,u,he⟩ := he
    obtain ⟨xs,hx⟩ := hr.support h c w (.inr ()) d u he
    obtain ⟨ys,hy⟩ := ih
    refine ⟨xs ++ ys,?_⟩
    rw [← List.append_assoc,step,body.extend hx ys]
    exact hy

private theorem retryLoop_follows {r : Release (Sum A Unit)}
    {body : Compact.Sampler (Sum A Unit)} {p : Compact.Sampler A}
    (hr : Entropy.Follows r body.logical)
    (step : ∀ xs, p.logical xs = match body.logical xs with
      | none => none
      | some (.inl a,rest) => some (a,rest)
      | some (.inr (),rest) => p.logical rest)
    (progress : body.logical [] ≠ some (.inr (),[]))
    (reads : Entropy.Reads h ω offsets) (initial : Compact.Cursor) (cur : RetryCursor r h initial)
    (i j : Nat) (w : Void IO.RealWorld) (hc : Entropy.CursorAt ω i j cur.val) (hw : offsets j w)
    (a : A) (t : Sampling.Trace p.logical a) (ht : Entropy.slice ω i t.val.length = t.val) :
    ∃ z u k, retryLoop r h initial cur w = .ok z u ∧ z.val.1 = a ∧ j ≤ k ∧
      Entropy.CursorAt ω (i + t.val.length) k z.val.2 ∧ offsets k u := by
  generalize hn : t.val.length = n
  induction n using Nat.strong_induction_on generalizing cur i j w t with
  | ind n ih =>
    have htape := t.property
    rw [step] at htape
    cases hb : body.logical t.val with
    | none => rw [hb] at htape; contradiction
    | some z =>
      obtain ⟨b,rest⟩ := z
      obtain ⟨used,hs,hu⟩ := body.logical_causal _ _ _ hb
      let trace : Sampling.Trace body.logical b := ⟨used,by simpa using hu []⟩
      rw [hs,List.length_append,← Entropy.slice_append] at ht
      obtain ⟨hused,hrest⟩ := List.append_inj ht (by simp)
      obtain ⟨d,v,k,he,hjk,hd,hv⟩ := hr h ω offsets reads i j cur.val w hc hw b trace hused
      rw [retryLoop,eioBind_apply,observedRelease_ok he]
      rw [hb] at htape
      cases b with
      | inl b =>
        have heq := Option.some.inj htape
        have hab : b = a := congrArg Prod.fst heq
        have hn' : rest = [] := congrArg Prod.snd heq
        subst b
        subst rest
        refine ⟨_,v,k,rfl,rfl,hjk,?_,hv⟩
        simpa only [← hn,hs,List.append_nil,trace] using hd
      | inr cont =>
        cases cont
        have hpos : 0 < used.length := by
          by_contra! hzero
          have hnil : used = [] := List.length_eq_zero_iff.mp (by omega)
          exact progress (by simpa only [hnil,List.nil_append] using hu [])
        have hlt : rest.length < n := by rw [← hn,hs,List.length_append]; omega
        let nextTrace : Sampling.Trace p.logical a := ⟨rest,htape⟩
        let next : RetryCursor r h initial := ⟨d,fun b e ht => cur.property b e (.next ⟨w,v,he⟩ ht)⟩
        obtain ⟨z,u,l,hrun,ha,hkl,hz,hu⟩ := ih rest.length hlt next (i+used.length) k v hd hv
          nextTrace hrest rfl
        refine ⟨z,u,l,hrun,ha,hjk.trans hkl,?_,hu⟩
        simpa only [← hn,hs,List.length_append,Nat.add_assoc,nextTrace] using hz

open Compact (Sampler) in
private theorem retryRelease_refines {r : Release (Sum A Unit)}
    {body : Sampler (Sum A Unit)} {p : Sampler A}
    (hr : Release.Refines r body)
    (step : ∀ xs, p.logical xs =
      match body.logical xs with
      | none => none
      | some (.inl a,rest) => some (a,rest)
      | some (.inr (),rest) => p.logical rest)
    (progress : body.logical [] ≠ some (.inr (),[])) :
    Release.Refines (retryRelease r) p := by
  constructor
  · intro h c w a d u he
    unfold retryRelease at he
    simp only [eioBind_apply,eioPure_apply] at he
    cases hs : retryReleaseCertified r h c w with
    | error err t => rw [hs] at he; contradiction
    | ok z t =>
      obtain ⟨⟨b,e⟩,hz⟩ := z
      rw [hs] at he
      cases he
      exact hz.sound hr step
  · intro h ω offsets reads i j c w hc hw a t ht
    let start : RetryCursor r h c := ⟨c,fun _ _ he => he⟩
    obtain ⟨z,u,k,he,ha,hjk,hz,hu⟩ := retryLoop_follows hr.follows step progress reads c start
      i j w hc hw a t ht
    refine ⟨z.val.2,u,k,?_,hjk,hz,hu⟩
    unfold retryRelease retryReleaseCertified
    change ((retryLoop r h c start) >>= fun out => pure out.val) w = _
    simp only [eioBind_apply,eioPure_apply,he]
    exact congrArg (fun b => EST.Out.ok (b,z.val.2) u) ha

private def geometricCandidateTrialRelease (draw : Release Value) (stop : Compact.Sampler Bool)
    (threshold : Float) : Release (Sum (Option (Option (Float × Value))) Unit) :=
  fun h => geometricTrialRun (scoredCandidateRelease draw h) (samplerRelease stop h)
    (scoredCandidatePasses threshold)

private theorem geometricCandidateTrialRelease_eq (draw : Release Value) (coin : Compact.Sampler Bool)
    (threshold : Float) :
    geometricCandidateTrialRelease draw coin threshold =
      (samplerRelease coin >>= fun stop => candidateTrial (scoredCandidatePasses threshold) stop <$>
        scoredCandidateRelease draw) := by
  funext h c w
  unfold geometricCandidateTrialRelease geometricTrialRun
  rw [releaseBind_apply, eioBind_apply]
  cases samplerRelease coin h c w with
  | ok z _ => cases z; rfl
  | error _ _ => rfl

private theorem geometricCandidateTrialRelease_contextual
    {draw : Release Value} {p : PMF Value} {g : NativeSession.Guard}
    (hr : NativeSession.Realizes (NativeSession.observe NativeSession.coins g) draw p)
    (coin : Compact.Sampler Bool) (hc : coin.Normalized) (threshold : Float) :
    NativeSession.Realizes (NativeSession.observe NativeSession.coins g)
      (geometricCandidateTrialRelease draw coin threshold)
      (geometricTrialKernel (p.map scoredCandidate) (NativeSession.normalized coin hc)
        (scoredCandidatePasses threshold)) := by
  have hs : NativeSession.Realizes (NativeSession.observe NativeSession.coins g)
      (scoredCandidateRelease draw) (p.map scoredCandidate) := NativeSession.Realizes.map hr _
  rw [geometricCandidateTrialRelease_eq,geometricTrialKernel]
  apply NativeSession.seq (NativeSession.sampler_realizes coin hc)
  intro stop
  exact NativeSession.Realizes.map hs (candidateTrial (scoredCandidatePasses threshold) stop)

/-- Draw the stopping coin and the child once per trial, stopping immediately
    on the first passing candidate or a true stopping coin. -/
private def geometricCandidateRelease (draw : Release Value) (stop : Compact.Sampler Bool)
    (threshold : Float) : Release (Option Value) := do
  let result ← retryRelease (geometricCandidateTrialRelease draw stop threshold)
  return result.join.map Prod.snd

private theorem geometricCandidateTrialRelease_project {B : Type} (draw : Release Value)
    (coin : Compact.Sampler Bool) (threshold : Float) (project : Value → B) :
    Sum.map (Option.map (Option.map (fun a : Float × Value => (a.1,project a.2)))) id <$>
      geometricCandidateTrialRelease draw coin threshold =
    (samplerRelease coin >>= fun stop =>
      candidateTrial (fun (a : Option (Float × B)) => a.any (fun b => candidatePasses threshold b.1)) stop <$>
        (projectScoredCandidate project <$> draw)) := by
  rw [geometricCandidateTrialRelease_eq]
  let f := Option.map (Option.map (fun a : Float × Value => (a.1,project a.2)))
  let keep (a : Option (Float × B)) := a.any (fun b => candidatePasses threshold b.1)
  change ((samplerRelease coin >>= fun stop => (draw >>= fun a =>
    pure (scoredCandidate a)) >>= fun a => pure (candidateTrial (scoredCandidatePasses threshold) stop a)) >>= fun z =>
      pure (Sum.map f id z)) =
    (samplerRelease coin >>= fun stop => (draw >>= fun a => pure (projectScoredCandidate project a)) >>=
      fun a => pure (candidateTrial keep stop a))
  let : LawfulMonad Release := NativeSession.releaseLawfulMonad
  simp only [NativeSession.release_bind_assoc,pure_bind]
  congr 1
  funext stop
  congr 1
  funext a
  unfold projectScoredCandidate
  cases hs : scoredCandidate a with
  | none => cases stop <;> simp [candidateTrial,scoredCandidatePasses,keep,f]
  | some b =>
    cases stop <;> by_cases pass : candidatePasses threshold b.1 <;>
      simp [candidateTrial,scoredCandidatePasses,pass,keep,f]

private noncomputable def geometricCandidatePMF (p : PMF Value) (coin : Compact.Sampler Bool)
    (hc : coin.Normalized) (ht : coin.law false < 1) (threshold : Float) :=
  NativeSession.retryLaw (geometricTrialKernel (p.map scoredCandidate) (NativeSession.normalized coin hc)
    (scoredCandidatePasses threshold)) ((geometricTrialKernel_reject_le _ _ _).trans_lt ht)

private theorem geometricCandidatePMF_law (p : PMF Value) (coin : Compact.Sampler Bool)
    (hc : coin.Normalized) (ht : coin.law false < 1) (threshold : Float) :
    (geometricCandidatePMF p coin hc ht threshold : Law _) =
      geometricCandidateLaw (p.map scoredCandidate) coin.law (scoredCandidatePasses threshold) := by
  unfold geometricCandidatePMF geometricCandidateLaw
  let trial := geometricTrialKernel (p.map scoredCandidate) (NativeSession.normalized coin hc)
    (scoredCandidatePasses threshold)
  change conditionAccepted (trial : Law _) = _
  rw [geometricTrialKernel_eq_law]
  rfl

private theorem geometricCandidateRelease_contextual
    {draw : Release Value} {p : PMF Value} {g : NativeSession.Guard}
    (hr : NativeSession.Realizes (NativeSession.observe NativeSession.coins g) draw p)
    (coin : Compact.Sampler Bool) (hc : coin.Normalized) (ht : coin.law false < 1)
    (threshold : Float) :
    NativeSession.Realizes (NativeSession.observe NativeSession.coins g)
      (geometricCandidateRelease draw coin threshold)
      ((geometricCandidatePMF p coin hc ht threshold).map (fun a => a.join.map Prod.snd)) := by
  apply NativeSession.Realizes.map
  apply retryRelease_contextual
  exact geometricCandidateTrialRelease_contextual hr coin hc threshold

open Compact (Sampler) in
private theorem geometricCandidateRelease_refines
    {draw : Release Value} {p : Sampler Value} (hr : Release.Refines draw p)
    (stop : Sampler Bool) (threshold : Float)
    (hc : ∀ c b d, stop.run c = some (b,d) → d.view.length < c.view.length) :
    Release.Refines (geometricCandidateRelease draw stop threshold)
      (Sampler.map (fun a => a.join.map Prod.snd)
        (geometricCandidate (Sampler.map scoredCandidate p) (scoredCandidatePasses threshold)
          stop hc)) := by
  have hd : Release.Refines (scoredCandidateRelease draw) (Sampler.map scoredCandidate p) :=
    hr.map scoredCandidate
  have ht : Release.Refines (geometricCandidateTrialRelease draw stop threshold)
      (geometricCandidateBody (Sampler.map scoredCandidate p) (scoredCandidatePasses threshold) stop) :=
    (samplerRelease_refines stop).bind (fun b =>
      hd.map (candidateTrial (scoredCandidatePasses threshold) b))
  apply (retryRelease_refines ht ?_ ?_).map
  · intro xs
    have he := geometricCandidate_logical_step (Sampler.map scoredCandidate p)
      (scoredCandidatePasses threshold) stop hc xs
    cases hs : (geometricCandidateBody (Sampler.map scoredCandidate p)
        (scoredCandidatePasses threshold) stop).logical xs with
    | none => simpa only [hs] using he
    | some z =>
      obtain ⟨z,rest⟩ := z
      cases z with
      | inl a => simpa only [hs] using he
      | inr u =>
        cases u
        simpa only [hs] using he
  · let body := geometricCandidateBody (Sampler.map scoredCandidate p) (scoredCandidatePasses threshold) stop
    have hp := geometricCandidateProgress (Sampler.map scoredCandidate p) (scoredCandidatePasses threshold) stop hc
    intro he
    change body.logical [] = _ at he
    rw [Compact.Sampler.logical] at he
    cases hs : body.run (Compact.cursor []) with
    | none => simp [Compact.viewResult,hs] at he
    | some z =>
      obtain ⟨b,d⟩ := z
      have hb : b = .inr () := (by simpa [Compact.viewResult,hs] using he : b = .inr () ∧ d.view = []).1
      subst b
      have hlen := hp () (Compact.cursor []) () d hs
      simp at hlen

private def candidateProgram (p : PackedMeasurement)
    (select : Release Value → Release (Option Value)) (privacy : PrivacyGuarantee → PrivacyGuarantee) :
    p.input.Meas Value where
  inputDomain := p.value.inputDomain
  inputMetric := p.value.inputMetric
  inputCompatible := p.value.inputCompatible
  map d := privacy <$> p.value.map d
  eval x h c := do
    let (a,next) ← select (p.value.eval x) h c
    return (.optional a,next)

private theorem candidateProgram_eval (p : PackedMeasurement)
    (select : Release Value → Release (Option Value)) (privacy : PrivacyGuarantee → PrivacyGuarantee)
    (x : Domain.Carrier p.input.D) :
    (candidateProgram p select privacy).eval x = Value.optional <$> select (p.value.eval x) := by
  funext h c w
  change ((select (p.value.eval x) h c >>= fun (a,next) => pure (Value.optional a,next)) : EIO Error _) w =
    ((select (p.value.eval x) h c >>= fun z => pure (Value.optional z.1,z.2)) : EIO Error _) w
  rfl

/-- Each plan verifies live execution under the child contract, and separately
    preserves finite-tape replay evidence when the child provides it. -/
private structure CandidateSelectionPlan where
  select : Release Value → Release (Option Value)
  privacy : PrivacyGuarantee → PrivacyGuarantee
  certified : ∀ (k : SpaceKey) (m : k.SamplerMeas Value),
    ∃ v : k.SamplerMeas (Option Value),
      v.inputDomain = m.inputDomain ∧ v.inputMetric = m.inputMetric ∧
      (∀ d, v.map d = privacy (m.map d)) ∧
      ∀ x draw, Release.Refines draw (m.eval x) → Release.Refines (select draw) (v.eval x)
  contextual : ∀ p g, p.assumptions g → Contextual.Sound g (candidateProgram p select privacy)

private def countedSelectionPlan (plan : CandidateCountPlan) (threshold : Option Float) :
    CandidateSelectionPlan where
  select draw := countedCandidateRelease draw plan.count threshold
  privacy := plan.privacy
  contextual := by
    intro p g h
    let c := NativeSession.normalized plan.count plan.normalized
    let keep := threshold.map scoredCandidatePasses
    let finish := fun a : Option (Option (Float × Value)) => Value.optional (a.join.map Prod.snd)
    obtain ⟨law,exec,priv⟩ := (p.valid g h).2
    let select := fun q : PMF Value => countedSelectionKernel c (q.map scoredCandidate)
      scoredCandidateRank keep
    refine ⟨fun x hx => (select (law x hx)).map finish, ?_, ?_⟩
    · intro x hx
      rw [candidateProgram_eval]
      have hm : (select (law x hx)).map finish =
          ((select (law x hx)).map (fun a => a.join.map Prod.snd)).map Value.optional :=
        (PMF.map_comp ..).symm
      dsimp only
      rw [hm]
      apply NativeSession.Realizes.map
      exact countedCandidateRelease_contextual (exec x hx) plan.count plan.normalized threshold
    · intro x y d b hx hy hclose hb
      change plan.privacy <$> p.value.map d = .ok b at hb
      cases hd : p.value.map d with
      | error e => simp [hd,Functor.map,Except.map] at hb
      | ok base =>
        have eq := Except.ok.inj (hd ▸ hb)
        subst b
        have scored : base.Holds ((law x hx).map scoredCandidate) ((law y hy).map scoredCandidate) := by
          rw [Contextual.push_eq,Contextual.push_eq]
          exact base.push_sound _ _ scoredCandidate (priv _ _ _ _ hx hy hclose hd)
            (law x hx).tsum_coe (law y hy).tsum_coe
        let X := select (law x hx)
        let Y := select (law y hy)
        have amp : (plan.privacy base).Holds X Y := plan.kernel_sound rfl base _ _ _ _ scored
        change (plan.privacy base).Holds (X.map finish) (Y.map finish)
        rw [Contextual.push_eq,Contextual.push_eq]
        exact (plan.privacy base).push_sound _ _ finish amp X.tsum_coe Y.tsum_coe
  certified := by
    intro k m
    let scored := m.postprocess scoredCandidate
    cases threshold with
    | none =>
      let selected := makeCountedMaximum scored scoredCandidateRank plan.count plan.normalized
        plan.privacy (fun g p q hp hq hg => plan.sound g p q scoredCandidateRank hp hq hg)
      refine ⟨selected.postprocess (fun a => a.join.map Prod.snd),rfl,rfl,fun _ => rfl,?_⟩
      intro x draw hr
      exact countedCandidateRelease_refines hr plan.count none
    | some t =>
      let keep := scoredCandidatePasses t
      let selected := makeCountedFirst scored keep plan.count plan.normalized
        plan.privacy (fun g p q hp hq hg => plan.sound g p q (passScore keep) hp hq hg)
      refine ⟨selected.postprocess (fun a => a.join.map Prod.snd),rfl,rfl,fun _ => rfl,?_⟩
      intro x draw hr
      exact countedCandidateRelease_refines hr plan.count (some t)

/-- A single repetition is just deterministic postprocessing. -/
private def singleSelectionPlan (threshold : Option Float) : CandidateSelectionPlan :=
  let f := fun a : Value =>
    let candidate := scoredCandidate a
    if threshold.any (fun t => !scoredCandidatePasses t candidate) then none
    else candidate.map Prod.snd
  { select := fun draw => draw >>= fun a => pure (f a)
    privacy := id
    certified := fun _ m => ⟨m.postprocess f,rfl,rfl,fun _ => rfl,fun _ _ hr => hr.map f⟩
    contextual := by
      intro p g hp
      refine Contextual.transferSound
        (Contextual.postprocessSound (p.valid g hp).2 (fun a => .optional (f a))) rfl rfl ?_ ?_
      · funext x h c w
        change ((p.value.eval x h c >>= fun (a,s) => pure (f a,s)) >>= fun (b,s) =>
          pure (Value.optional b,s)) w =
          (p.value.eval x h c >>= fun (a,s) => pure (Value.optional (f a),s)) w
        simp only [eioBind_apply,eioPure_apply]
        cases p.value.eval x h c w <;> rfl
      · intro d b hb
        change id <$> p.value.map d = .ok b at hb
        cases he : p.value.map d with
        | error e => simp [he, Functor.map, Except.map] at hb
        | ok a => exact ⟨a,he,fun _ _ hl => Except.ok.inj (he ▸ hb) ▸ hl⟩ }

open Compact (Sampler) in
private def geometricSelectionPlan (num den : Nat) (hd : 0 < den)
    (hn : 0 < num ∧ num < den) (threshold : Float) : CandidateSelectionPlan where
  select draw := geometricCandidateRelease draw (Sampler.bernoulliConsuming num den hd) threshold
  privacy g := geometricCandidateFullGuarantee g ((den : Rat)/num)
  contextual := by
    intro p g h
    let coin := Sampler.bernoulliConsuming num den hd
    have hc : coin.Normalized := Sampler.bernoulliConsuming_normalized num den hd hn.2.le
    have ht : coin.law false < 1 := stoppingCoin_false_lt_one num den hd ⟨hn.1,hn.2.le⟩
    let finish := fun a : Option (Option (Float × Value)) => Value.optional (a.join.map Prod.snd)
    -- Use the very same child PMFs for scoring, execution, and accounting.
    obtain ⟨law,exec,priv⟩ := (p.valid g h).2
    refine ⟨fun x hx => (geometricCandidatePMF (law x hx) coin hc ht threshold).map finish, ?_,?_⟩
    · intro x hx
      rw [candidateProgram_eval]
      have hmap : (geometricCandidatePMF (law x hx) coin hc ht threshold).map finish =
          ((geometricCandidatePMF (law x hx) coin hc ht threshold).map
            (fun a => a.join.map Prod.snd)).map Value.optional := (PMF.map_comp ..).symm
      dsimp only
      rw [hmap]
      apply NativeSession.Realizes.map
      exact geometricCandidateRelease_contextual (exec x hx) coin hc ht threshold
    · intro x y d b hx hy hclose hb
      change (geometricCandidateFullGuarantee · ((den : Rat)/num)) <$> p.value.map d = .ok b at hb
      cases hd' : p.value.map d with
      | error e => simp [hd',Functor.map,Except.map] at hb
      | ok base =>
        have eq := Except.ok.inj (hd' ▸ hb)
        subst b
        let X := geometricCandidatePMF (law x hx) coin hc ht threshold
        let Y := geometricCandidatePMF (law y hy) coin hc ht threshold
        have scored : base.Holds ((law x hx).map scoredCandidate) ((law y hy).map scoredCandidate) := by
          rw [Contextual.push_eq,Contextual.push_eq]
          exact base.push_sound _ _ scoredCandidate (priv _ _ _ _ hx hy hclose hd')
            (law x hx).tsum_coe (law y hy).tsum_coe
        have amp : (geometricCandidateFullGuarantee base ((den : Rat)/num)).Holds X Y := by
          dsimp only [X,Y]
          rw [geometricCandidatePMF_law,geometricCandidatePMF_law]
          apply geometricCandidateFullGuarantee_law_sound _ _ _ _ _ _
            ((law x hx).map scoredCandidate).tsum_coe ((law y hy).map scoredCandidate).tsum_coe hc ht
          · exact div_pos (by exact_mod_cast hd) (by exact_mod_cast hn.1)
          · exact (stoppingCoin_mean num den hd ⟨hn.1,hn.2.le⟩).le
          · exact scored
        change (geometricCandidateFullGuarantee base ((den : Rat)/num)).Holds (X.map finish) (Y.map finish)
        rw [Contextual.push_eq,Contextual.push_eq]
        exact (geometricCandidateFullGuarantee base ((den : Rat)/num)).push_sound _ _ finish amp
          X.tsum_coe Y.tsum_coe
  certified := by
    intro k m
    let selected := makeGeometricCandidate (m.postprocess scoredCandidate)
      (scoredCandidatePasses threshold) num den hd ⟨hn.1,hn.2.le⟩
    let out := selected.postprocess (fun a => a.join.map Prod.snd)
    have hne := Nat.ne_of_lt hn.2
    refine ⟨out,?_,?_,?_,?_⟩
    · simp only [out,selected,makeGeometricCandidate,hne,ite_false]
      rfl
    · simp only [out,selected,makeGeometricCandidate,hne,ite_false]
      rfl
    · intro d
      simp only [out,selected,makeGeometricCandidate,hne,ite_false]
      rfl
    · intro x draw hr
      simp only [out,selected,makeGeometricCandidate,hne,ite_false]
      exact geometricCandidateRelease_refines hr (Sampler.bernoulliConsuming num den hd) threshold
        (Sampler.bernoulliConsuming_consumes num den hd)

private def packCandidate (p : PackedMeasurement) (plan : CandidateSelectionPlan) :
    PackedMeasurement :=
  p.derive (candidateProgram p plan.select plan.privacy) (by
    intro m hm
    obtain ⟨t,hd,hk,hmap,heval⟩ := plan.certified p.input m
    refine ⟨t.postprocess Value.optional,hm.domain.trans hd.symm,hm.metric.trans hk.symm,?_,?_⟩
    · intro d
      change plan.privacy <$> p.value.map d = .ok (t.map d)
      rw [hm.map d,hmap d]; rfl
    · intro x
      exact (heval x _ (hm.eval x)).map Value.optional)
    (fun g hp => plan.contextual p g hp)

private def candidateSelectionPlan (mean eta : Float) (threshold : Option Float)
    (distribution : UInt8) : Except Error CandidateSelectionPlan := do
  let some m := Model.toRat? (Numerics.ofFloat mean) | throw .numericError
  if m < 1 then throw .numericError
  if threshold.any (fun t => (Model.toRat? (Numerics.ofFloat t)).isNone) then
    throw .numericError
  if distribution = 1 then
    if hd : 0 < m.den then
      return countedSelectionPlan (poissonCandidateCount m.num.toNat m.den hd) threshold
    throw .numericError
  if distribution != 0 then throw .numericError
  let some e := Model.toRat? (Numerics.ofFloat eta) | throw .numericError
  if e ≤ -1 || 1 < e then throw .numericError
  if m = 1 then return singleSelectionPlan threshold
  if e = 1 then
    if let some t := threshold then
      let num := m.den
      let den := m.num.toNat
      if hd : 0 < den then
        if hn : 0 < num ∧ num < den then
          return geometricSelectionPlan num den hd hn t
      throw .numericError
  let some plan := negativeBinomialCandidateCount m e | throw .numericError
  return countedSelectionPlan plan threshold

@[no_expose] def PackedMeasurement.selectPrivateCandidate (p : PackedMeasurement)
    (mean eta : Float) (threshold : Option Float) (distribution : UInt8) :
    Except Error PackedMeasurement :=
  if p.interactive then .error .type
  else (candidateSelectionPlan mean eta threshold distribution).map (packCandidate p)

/-- Observe the payload of a packed candidate reply without exposing its
    representation. A rejected release is still observed as `none`. -/
def projectCandidateOutput {B : Type} (project : Value → B) : Value → Option B
  | .optional a => a.map project
  | _ => none

abbrev PackedMeasurement.ProjectedScoredSound {B : Type} (p : PackedMeasurement)
    (g : NativeSession.Guard) (project : Value → B) : Prop :=
  Contextual.Sound g ({p.value with eval := fun x => projectScoredCandidate project <$> p.value.eval x} :
    Contextual.EvalMeasurement p.input.D p.input.M (Option (Float × B)))

abbrev PackedMeasurement.ProjectedCandidateSound {B : Type} (r : PackedMeasurement)
    (g : NativeSession.Guard) (project : Value → B) : Prop :=
  Contextual.Sound g ({r.value with eval := fun x => projectCandidateOutput project <$> r.value.eval x} :
    Contextual.EvalMeasurement r.input.D r.input.M (Option B))

private theorem packedCandidate_projected_eval {B : Type} (p : PackedMeasurement) (plan : CandidateSelectionPlan)
    (project : Value → B) (x : Domain.Carrier p.input.D) :
    projectCandidateOutput project <$> (candidateProgram p plan.select plan.privacy).eval x =
      (fun a => a.map project) <$> plan.select (p.value.eval x) := by
  rw [candidateProgram_eval p plan.select plan.privacy x]
  let draw := plan.select (p.value.eval x)
  change ((draw >>= fun a => pure (Value.optional a)) >>= fun a => pure (projectCandidateOutput project a)) =
    (draw >>= fun a => pure (a.map project))
  rw [NativeSession.release_bind_assoc]
  rfl

private theorem countedCandidate_projected_sound {B : Type} (p : PackedMeasurement)
    (plan : CandidateCountPlan) (threshold : Option Float) (g : NativeSession.Guard)
    (project : Value → B) (child : p.ProjectedScoredSound g project) :
    (packCandidate p (countedSelectionPlan plan threshold)).ProjectedCandidateSound g project := by
    obtain ⟨law,exec,priv⟩ := child
    let count := NativeSession.normalized plan.count plan.normalized
    let score := optionalCandidateRank (fun (a : Float × B) => candidateFloatRank a.1)
    let keep := threshold.map (fun t (a : Option (Float × B)) => a.any (fun b => candidatePasses t b.1))
    let finish := fun (a : Option (Option (Float × B))) => a.join.map Prod.snd
    let select := fun q => countedSelectionKernel count q score keep
    refine ⟨fun x hx => (select (law x hx)).map finish, ?_, ?_⟩
    · intro x hx
      change NativeSession.Realizes (NativeSession.observe NativeSession.coins g)
        (projectCandidateOutput project <$> (candidateProgram p (countedSelectionPlan plan threshold).select
          (countedSelectionPlan plan threshold).privacy).eval x) _
      rw [packedCandidate_projected_eval p (countedSelectionPlan plan threshold) project x]
      change NativeSession.Realizes (NativeSession.observe NativeSession.coins g)
        (_ <$> countedCandidateRelease (p.value.eval x) plan.count threshold) _
      rw [countedCandidateRelease_project]
      apply NativeSession.Realizes.map
      exact countedSelectionRelease_contextual (exec x hx) plan.count plan.normalized score keep
    · intro x y d b hx hy close mapped
      change plan.privacy <$> p.value.map d = .ok b at mapped
      cases h : p.value.map d with
      | error e => simp [h,Functor.map,Except.map] at mapped
      | ok base =>
        have eq := Except.ok.inj (h ▸ mapped)
        subst b
        change (plan.privacy base).Holds ((select (law x hx)).map finish) ((select (law y hy)).map finish)
        rw [Contextual.push_eq,Contextual.push_eq]
        exact (plan.privacy base).push_sound _ _ finish
          (plan.kernel_sound rfl base _ _ score keep (priv _ _ _ _ hx hy close h))
          (select (law x hx)).tsum_coe (select (law y hy)).tsum_coe

private theorem geometricCandidate_projected_sound {B : Type} (p : PackedMeasurement)
    (num den : Nat) (hd : 0 < den) (hn : 0 < num ∧ num < den) (threshold : Float)
    (g : NativeSession.Guard) (project : Value → B) (child : p.ProjectedScoredSound g project) :
    (packCandidate p (geometricSelectionPlan num den hd hn threshold)).ProjectedCandidateSound g project := by
  obtain ⟨law,exec,priv⟩ := child
  let coin := Compact.Sampler.bernoulliConsuming num den hd
  have hc : coin.Normalized := Compact.Sampler.bernoulliConsuming_normalized num den hd hn.2.le
  have ht : coin.law false < 1 := stoppingCoin_false_lt_one num den hd ⟨hn.1,hn.2.le⟩
  let keep (a : Option (Float × B)) := a.any (fun b => candidatePasses threshold b.1)
  let trial (q : PMF (Option (Float × B))) := geometricTrialKernel q (NativeSession.normalized coin hc) keep
  have terminates q : trial q (.inr ()) < 1 := (geometricTrialKernel_reject_le _ _ _).trans_lt ht
  let select q := NativeSession.retryLaw (trial q) (terminates q)
  let finish (a : Option (Option (Float × B))) := a.join.map Prod.snd
  refine ⟨fun x hx => (select (law x hx)).map finish, ?_, ?_⟩
  · intro x hx
    let plan := geometricSelectionPlan num den hd hn threshold
    change NativeSession.Realizes (NativeSession.observe NativeSession.coins g)
      (projectCandidateOutput project <$> (candidateProgram p plan.select plan.privacy).eval x) _
    rw [packedCandidate_projected_eval p plan project x]
    let raw := geometricCandidateTrialRelease (p.value.eval x) coin threshold
    let f := Option.map (Option.map (fun a : Float × Value => (a.1,project a.2)))
    have step : NativeSession.Realizes (NativeSession.observe NativeSession.coins g)
        (Sum.map f id <$> raw) (trial (law x hx)) := by
      dsimp only [raw,f,trial]
      rw [geometricCandidateTrialRelease_project,geometricTrialKernel]
      apply NativeSession.seq (NativeSession.sampler_realizes coin hc)
      intro stop
      exact NativeSession.Realizes.map (exec x hx) (candidateTrial keep stop)
    have projected : NativeSession.Realizes (NativeSession.observe NativeSession.coins g)
        (finish <$> (f <$> retryRelease raw)) ((select (law x hx)).map finish) :=
      NativeSession.Realizes.map (retryRelease_projected_contextual f step (terminates (law x hx))) finish
    have commute : (fun a : Option Value => a.map project) <$> plan.select (p.value.eval x) =
        (finish <$> (f <$> retryRelease raw)) := by
      change ((retryRelease raw >>= fun a => pure (a.join.map Prod.snd)) >>= fun a => pure (a.map project)) =
        ((retryRelease raw >>= fun a => pure (f a)) >>= fun a => pure (finish a))
      let : LawfulMonad Release := NativeSession.releaseLawfulMonad
      simp only [NativeSession.release_bind_assoc,pure_bind]
      congr 1
      funext a
      cases a with
      | none => rfl
      | some a => cases a <;> rfl
    rw [commute]
    intro T k q hk
    exact projected (T := T) k q hk
  · intro x y d b hx hy close mapped
    change (geometricCandidateFullGuarantee · ((den : Rat)/num)) <$> p.value.map d = .ok b at mapped
    cases h : p.value.map d with
    | error e => simp [h,Functor.map,Except.map] at mapped
    | ok base =>
      have eq := Except.ok.inj (h ▸ mapped)
      subst b
      have amp : (geometricCandidateFullGuarantee base ((den : Rat)/num)).Holds
          (select (law x hx)) (select (law y hy)) := by
        change (geometricCandidateFullGuarantee base ((den : Rat)/num)).Holds
          (conditionAccepted (trial (law x hx))) (conditionAccepted (trial (law y hy)))
        simp only [trial,geometricTrialKernel_eq_law]
        apply geometricCandidateFullGuarantee_law_sound _ _ _ _ _ _
          (law x hx).tsum_coe (law y hy).tsum_coe hc ht
        · exact div_pos (by exact_mod_cast hd) (by exact_mod_cast hn.1)
        · exact (stoppingCoin_mean num den hd ⟨hn.1,hn.2.le⟩).le
        · exact priv _ _ _ _ hx hy close h
      change (geometricCandidateFullGuarantee base ((den : Rat)/num)).Holds
        ((select (law x hx)).map finish) ((select (law y hy)).map finish)
      rw [Contextual.push_eq,Contextual.push_eq]
      exact (geometricCandidateFullGuarantee base ((den : Rat)/num)).push_sound _ _ finish amp
        (select (law x hx)).tsum_coe (select (law y hy)).tsum_coe

/-- The Poisson selector needs a checked scored-payload law, not a law for
    opaque tokens. The fixed pure projection preserves scores. -/
theorem PackedMeasurement.selectPoissonCandidate_projected_sound {B : Type} (p r : PackedMeasurement)
    (mean eta : Float) (threshold : Option Float) (m : Rat)
    (decoded : Model.toRat? (Numerics.ofFloat mean) = some m) (valid : 1 ≤ m)
    (finite : threshold.any (fun t => (Model.toRat? (Numerics.ofFloat t)).isNone) = false)
    (made : p.selectPrivateCandidate mean eta threshold 1 = .ok r)
    (g : NativeSession.Guard) (project : Value → B) (child : p.ProjectedScoredSound g project) :
    r.ProjectedCandidateSound g project := by
  let plan := poissonCandidateCount m.num.toNat m.den m.den_pos
  have built : p.selectPrivateCandidate mean eta threshold 1 =
      if p.interactive then .error .type else .ok (packCandidate p (countedSelectionPlan plan threshold)) := by
    simp [PackedMeasurement.selectPrivateCandidate,candidateSelectionPlan,decoded,not_lt.mpr valid,
      finite,plan,m.den_pos,Pure.pure,Except.pure,Except.map]
  rw [built] at made
  split at made
  · contradiction
  · cases made
    exact countedCandidate_projected_sound p plan threshold g project child

/-- Same counted-driver theorem for the negative-binomial branch. At eta = 1
    with a threshold, startup uses the separate geometric retry path instead. -/
theorem PackedMeasurement.selectNegativeBinomialCandidate_projected_sound {B : Type}
    (p r : PackedMeasurement) (mean eta : Float) (threshold : Option Float) (m e : Rat)
    (decoded : Model.toRat? (Numerics.ofFloat mean) = some m) (valid : 1 < m)
    (decodedEta : Model.toRat? (Numerics.ofFloat eta) = some e) (etaRange : -1 < e ∧ e ≤ 1)
    (finite : threshold.any (fun t => (Model.toRat? (Numerics.ofFloat t)).isNone) = false)
    (counted : e ≠ 1 ∨ threshold = none)
    (made : p.selectPrivateCandidate mean eta threshold 0 = .ok r)
    (g : NativeSession.Guard) (project : Value → B) (child : p.ProjectedScoredSound g project) :
    r.ProjectedCandidateSound g project := by
  have built : p.selectPrivateCandidate mean eta threshold 0 =
      if p.interactive then .error .type else
        match negativeBinomialCandidateCount m e with
        | none => .error .numericError
        | some plan => .ok (packCandidate p (countedSelectionPlan plan threshold)) := by
    rcases counted with he | rfl
    · simp [PackedMeasurement.selectPrivateCandidate,candidateSelectionPlan,decoded,not_lt.mpr valid.le,
        decodedEta,not_le.mpr etaRange.1,not_lt.mpr etaRange.2,ne_of_gt valid,finite,he,
        Pure.pure,Except.pure,Except.map]
      cases negativeBinomialCandidateCount m e <;> rfl
    · simp [PackedMeasurement.selectPrivateCandidate,candidateSelectionPlan,decoded,not_lt.mpr valid.le,
        decodedEta,not_le.mpr etaRange.1,not_lt.mpr etaRange.2,ne_of_gt valid,
        Pure.pure,Except.pure,Except.map]
      cases negativeBinomialCandidateCount m e <;> rfl
  rw [built] at made
  split at made
  · contradiction
  · cases planned : negativeBinomialCandidateCount m e with
    | none => rw [planned] at made; contradiction
    | some plan =>
      rw [planned] at made
      cases made
      exact countedCandidate_projected_sound p plan threshold g project child

/-- The thresholded `eta = 1`, mean greater than one branch executes the
    unbounded retry runner. Its observed payload needs only the scored-payload
    contract of one child call, not a private law on its raw tokens. -/
theorem PackedMeasurement.selectGeometricCandidate_projected_sound {B : Type} (p r : PackedMeasurement)
    (mean eta threshold : Float) (m : Rat)
    (decoded : Model.toRat? (Numerics.ofFloat mean) = some m) (valid : 1 < m)
    (decodedEta : Model.toRat? (Numerics.ofFloat eta) = some 1)
    (finite : (Model.toRat? (Numerics.ofFloat threshold)).isNone = false)
    (made : p.selectPrivateCandidate mean eta (some threshold) 0 = .ok r)
    (g : NativeSession.Guard) (project : Value → B) (child : p.ProjectedScoredSound g project) :
    r.ProjectedCandidateSound g project := by
  have notInteractive : ¬ p.interactive = true := by
    intro hi
    simp [PackedMeasurement.selectPrivateCandidate,hi] at made
  by_cases hd : 0 < m.num.toNat
  · by_cases hn : 0 < m.den ∧ m.den < m.num.toNat
    · have built : p.selectPrivateCandidate mean eta (some threshold) 0 =
          .ok (packCandidate p (geometricSelectionPlan m.den m.num.toNat hd hn threshold)) := by
        simp [PackedMeasurement.selectPrivateCandidate,candidateSelectionPlan,notInteractive,decoded,
          not_lt.mpr valid.le,decodedEta,ne_of_gt valid,finite,hd,hn,
          show ¬ (1 : Rat) ≤ -1 by decide,Pure.pure,Except.pure,Except.map]
      have eq := Except.ok.inj (made.symm.trans built)
      subst r
      exact geometricCandidate_projected_sound p _ _ hd hn threshold g project child
    · have hn' : ¬ (0 < m.den ∧ (m.den : Int) < m.num) := by simpa using hn
      simp [PackedMeasurement.selectPrivateCandidate,candidateSelectionPlan,notInteractive,decoded,
        not_lt.mpr valid.le,decodedEta,ne_of_gt valid,finite,hd,hn',
        show ¬ (1 : Rat) ≤ -1 by decide,Pure.pure,Except.pure,Except.map,
        Bind.bind,Except.bind,throw] at made
  · simp [PackedMeasurement.selectPrivateCandidate,candidateSelectionPlan,notInteractive,decoded,
      not_lt.mpr valid.le,decodedEta,ne_of_gt valid,finite,hd,
      show ¬ (1 : Rat) ≤ -1 by decide,Pure.pure,Except.pure,Except.map,
      Bind.bind,Except.bind,throw] at made

private theorem singleCandidate_projected_sound {B : Type} (p : PackedMeasurement)
    (threshold : Option Float) (g : NativeSession.Guard) (project : Value → B)
    (child : p.ProjectedScoredSound g project) :
    (packCandidate p (singleSelectionPlan threshold)).ProjectedCandidateSound g project := by
  let finish := fun a : Option (Float × B) =>
    if threshold.any (fun t => !a.any (fun b => candidatePasses t b.1)) then none else a.map Prod.snd
  have sound := Contextual.postprocessSound child finish
  change Contextual.Sound g ({(candidateProgram p (singleSelectionPlan threshold).select
    (singleSelectionPlan threshold).privacy) with eval := fun x => projectCandidateOutput project <$>
      (candidateProgram p (singleSelectionPlan threshold).select (singleSelectionPlan threshold).privacy).eval x} :
    Contextual.EvalMeasurement p.input.D p.input.M (Option B))
  refine Contextual.transferSound sound rfl rfl ?_ ?_
  · funext x
    change (projectCandidateOutput project <$> (candidateProgram p (singleSelectionPlan threshold).select
      (singleSelectionPlan threshold).privacy).eval x) =
      (finish <$> (projectScoredCandidate project <$> p.value.eval x))
    rw [packedCandidate_projected_eval p (singleSelectionPlan threshold) project x]
    let unpack := fun a : Value =>
      if threshold.any (fun t => !scoredCandidatePasses t (scoredCandidate a)) then none else
        (scoredCandidate a).map Prod.snd
    change ((p.value.eval x >>= fun a => pure (unpack a)) >>= fun a => pure (a.map project)) =
      ((p.value.eval x >>= fun a => pure (projectScoredCandidate project a)) >>= fun a => pure (finish a))
    let : LawfulMonad Release := NativeSession.releaseLawfulMonad
    simp only [NativeSession.release_bind_assoc,pure_bind]
    congr 1
    funext a
    cases ha : scoredCandidate a <;> cases threshold <;>
      simp [unpack,finish,projectScoredCandidate,ha,scoredCandidatePasses]
    split <;> rfl
  · intro d b mapped
    change id <$> p.value.map d = .ok b at mapped
    cases h : p.value.map d with
    | error e => simp [h,Functor.map,Except.map] at mapped
    | ok base =>
      have eq := Except.ok.inj (h ▸ mapped)
      subst b
      exact ⟨base,h,fun _ _ h => h⟩

/-- When startup chooses the single-draw plan, the projected selection is
    just deterministic thresholding and payload extraction. -/
theorem PackedMeasurement.selectSingleCandidate_projected_sound {B : Type} (p r : PackedMeasurement)
    (mean eta : Float) (threshold : Option Float) (e : Rat)
    (decoded : Model.toRat? (Numerics.ofFloat mean) = some 1)
    (decodedEta : Model.toRat? (Numerics.ofFloat eta) = some e) (etaRange : -1 < e ∧ e ≤ 1)
    (finite : threshold.any (fun t => (Model.toRat? (Numerics.ofFloat t)).isNone) = false)
    (made : p.selectPrivateCandidate mean eta threshold 0 = .ok r)
    (g : NativeSession.Guard) (project : Value → B) (child : p.ProjectedScoredSound g project) :
    r.ProjectedCandidateSound g project := by
  have built : p.selectPrivateCandidate mean eta threshold 0 =
      if p.interactive then .error .type else .ok (packCandidate p (singleSelectionPlan threshold)) := by
    simp [PackedMeasurement.selectPrivateCandidate,candidateSelectionPlan,decoded,decodedEta,
      not_le.mpr etaRange.1,not_lt.mpr etaRange.2,finite,Pure.pure,Except.pure,Except.map]
  rw [built] at made
  split at made
  · contradiction
  · cases made
    exact singleCandidate_projected_sound p threshold g project child

theorem PackedMeasurement.selectPrivateCandidate_certified (p r : PackedMeasurement)
    (mean eta : Float) (threshold : Option Float) (distribution : UInt8)
    (hr : p.selectPrivateCandidate mean eta threshold distribution = .ok r) :
    r.certified ↔ p.certified := by
  unfold PackedMeasurement.selectPrivateCandidate at hr
  split at hr <;> try contradiction
  cases he : candidateSelectionPlan mean eta threshold distribution <;>
    rw [he] at hr <;> cases hr
  rfl

theorem PackedMeasurement.selectPrivateCandidate_assumptions (p r : PackedMeasurement)
    (mean eta : Float) (threshold : Option Float) (distribution : UInt8)
    (hr : p.selectPrivateCandidate mean eta threshold distribution = .ok r) (g : NativeSession.Guard) :
    r.assumptions g ↔ p.assumptions g := by
  unfold PackedMeasurement.selectPrivateCandidate at hr
  split at hr <;> try contradiction
  cases he : candidateSelectionPlan mean eta threshold distribution <;>
    rw [he] at hr <;> cases hr
  rfl

@[export odp_lean_make_select_private_candidate_best]
def ffiSelectPrivateCandidateBest (p : PackedMeasurement) (mean eta : UInt64)
    (distribution : UInt8) : Except UInt64 PackedMeasurement :=
  (p.selectPrivateCandidate (Float.ofBits mean) (Float.ofBits eta) none distribution).mapError Error.code

@[export odp_lean_make_select_private_candidate_at_least]
def ffiSelectPrivateCandidateAtLeast (p : PackedMeasurement) (mean threshold eta : UInt64)
    (distribution : UInt8) : Except UInt64 PackedMeasurement :=
  (p.selectPrivateCandidate (Float.ofBits mean) (Float.ofBits eta)
    (some (Float.ofBits threshold)) distribution).mapError Error.code

theorem ffiSelectPrivateCandidateBest_ok (p r : PackedMeasurement) (mean eta : UInt64)
    (distribution : UInt8) (made : ffiSelectPrivateCandidateBest p mean eta distribution = .ok r) :
    p.selectPrivateCandidate (Float.ofBits mean) (Float.ofBits eta) none distribution = .ok r :=
  mapError_ok made

theorem ffiSelectPrivateCandidateAtLeast_ok (p r : PackedMeasurement) (mean threshold eta : UInt64)
    (distribution : UInt8) (made : ffiSelectPrivateCandidateAtLeast p mean threshold eta distribution = .ok r) :
    p.selectPrivateCandidate (Float.ofBits mean) (Float.ofBits eta) (some (Float.ofBits threshold)) distribution = .ok r :=
  mapError_ok made

theorem ffiSelectPrivateCandidateBest_poisson_projected_sound {B : Type} (p r : PackedMeasurement)
    (mean eta : UInt64) (m : Rat)
    (decoded : Model.toRat? (Numerics.ofFloat (Float.ofBits mean)) = some m) (valid : 1 ≤ m)
    (made : ffiSelectPrivateCandidateBest p mean eta 1 = .ok r)
    (g : NativeSession.Guard) (project : Value → B)
    (child : Contextual.Sound g ({p.value with eval := fun x => projectScoredCandidate project <$> p.value.eval x} :
      Contextual.EvalMeasurement p.input.D p.input.M (Option (Float × B)))) :
    Contextual.Sound g ({r.value with eval := fun x => projectCandidateOutput project <$> r.value.eval x} :
      Contextual.EvalMeasurement r.input.D r.input.M (Option B)) :=
  p.selectPoissonCandidate_projected_sound r _ _ none m decoded valid rfl (mapError_ok made) g project child

theorem ffiSelectPrivateCandidateAtLeast_poisson_projected_sound {B : Type} (p r : PackedMeasurement)
    (mean threshold eta : UInt64) (m t : Rat)
    (decoded : Model.toRat? (Numerics.ofFloat (Float.ofBits mean)) = some m) (valid : 1 ≤ m)
    (finite : Model.toRat? (Numerics.ofFloat (Float.ofBits threshold)) = some t)
    (made : ffiSelectPrivateCandidateAtLeast p mean threshold eta 1 = .ok r)
    (g : NativeSession.Guard) (project : Value → B)
    (child : Contextual.Sound g ({p.value with eval := fun x => projectScoredCandidate project <$> p.value.eval x} :
      Contextual.EvalMeasurement p.input.D p.input.M (Option (Float × B)))) :
    Contextual.Sound g ({r.value with eval := fun x => projectCandidateOutput project <$> r.value.eval x} :
      Contextual.EvalMeasurement r.input.D r.input.M (Option B)) :=
  p.selectPoissonCandidate_projected_sound r _ _ (some (Float.ofBits threshold)) m decoded valid
    (by simp [finite]) (mapError_ok made) g project child

/-- ABI entry point for projected payloads from unbounded geometric retries. -/
theorem ffiSelectPrivateCandidateAtLeast_geometric_projected_sound {B : Type} (p r : PackedMeasurement)
    (mean threshold eta : UInt64) (m t : Rat)
    (decoded : Model.toRat? (Numerics.ofFloat (Float.ofBits mean)) = some m) (valid : 1 < m)
    (decodedEta : Model.toRat? (Numerics.ofFloat (Float.ofBits eta)) = some 1)
    (finite : Model.toRat? (Numerics.ofFloat (Float.ofBits threshold)) = some t)
    (made : ffiSelectPrivateCandidateAtLeast p mean threshold eta 0 = .ok r)
    (g : NativeSession.Guard) (project : Value → B) (child : p.ProjectedScoredSound g project) :
    r.ProjectedCandidateSound g project :=
  p.selectGeometricCandidate_projected_sound r _ _ _ m decoded valid decodedEta
    (by simp [finite]) (mapError_ok made) g project child

theorem ffiSelectPrivateCandidateBest_certified (p r : PackedMeasurement) (mean eta : UInt64)
    (distribution : UInt8) (h : ffiSelectPrivateCandidateBest p mean eta distribution = .ok r) :
    r.certified ↔ p.certified := p.selectPrivateCandidate_certified r _ _ _ _ (mapError_ok h)

theorem ffiSelectPrivateCandidateAtLeast_certified (p r : PackedMeasurement)
    (mean threshold eta : UInt64) (distribution : UInt8)
    (h : ffiSelectPrivateCandidateAtLeast p mean threshold eta distribution = .ok r) :
    r.certified ↔ p.certified := p.selectPrivateCandidate_certified r _ _ _ _ (mapError_ok h)

theorem ffiSelectPrivateCandidateBest_assumptions (p r : PackedMeasurement) (mean eta : UInt64)
    (distribution : UInt8) (h : ffiSelectPrivateCandidateBest p mean eta distribution = .ok r)
    (g : NativeSession.Guard) : r.assumptions g ↔ p.assumptions g :=
  p.selectPrivateCandidate_assumptions r _ _ _ _ (mapError_ok h) g

theorem ffiSelectPrivateCandidateAtLeast_assumptions (p r : PackedMeasurement) (mean threshold eta : UInt64)
    (distribution : UInt8) (h : ffiSelectPrivateCandidateAtLeast p mean threshold eta distribution = .ok r)
    (g : NativeSession.Guard) : r.assumptions g ↔ p.assumptions g :=
  p.selectPrivateCandidate_assumptions r _ _ _ _ (mapError_ok h) g

end OpenDP.Dynamic
