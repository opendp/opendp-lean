module

public import OpenDP.Dynamic.ReferenceStartupLayout
import all OpenDP.Dynamic.Core
import all OpenDP.Dynamic.Release
import all Init.System.IO

@[expose] public section

namespace OpenDP.Dynamic.ReferenceModel

set_option warningAsError true

variable {I A H : Type} {Slot : I → Type} [DecidableEq I]

local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- Once a receipt is live, its lock is idle at every subsequent
    serialized boundary, even if the slot contents or alias count change. -/
theorem Boundary.preservesIdle {w u : World Slot} (step : Boundary w u)
    {name : Nat} (idle : heapView.locked name w = some false) : heapView.locked name u = some false := by
  have bound : name < w.locks.size := (Array.getElem?_eq_some_iff.mp idle).choose
  have update (l : Nat) : (w.locks.setIfInBounds l false)[name]? = some false := by
    by_cases eq : l = name
    · subst l
      exact Array.getElem?_setIfInBounds_self_of_lt bound
    · exact (Array.getElem?_setIfInBounds_ne eq).trans idle
  cases step with
  | allocate i s =>
    change (w.locks.push false)[name]? = some false
    simpa [Array.getElem?_push,bound,Nat.ne_of_lt bound,heapView] using idle
  | @snapshot i c s live =>
    simpa only [heapView,setLock,Array.setIfInBounds_setIfInBounds] using update c.2
  | @write i c s live _ =>
    simpa only [heapView,setLock,setRef,Array.setIfInBounds_setIfInBounds] using update c.2
  | retain call =>
    change u.locks[name]? = _
    rw [(referenceFrame (Or.inl call)).2.1]
    exact idle
  | release call =>
    change u.locks[name]? = _
    rw [(referenceFrame (Or.inr call)).2.1]
    exact idle
  | openSource call => exact call.2.symm ▸ idle
  | read call => exact call.2.2.symm ▸ idle

theorem reachableIdle {w u : World Slot} (steps : Relation.ReflTransGen Boundary w u)
    {name : Nat} (idle : heapView.locked name w = some false) : heapView.locked name u = some false := by
  induction steps with
  | refl => exact idle
  | tail _ step ih => exact step.preservesIdle ih

/-- The startup correlation is immutable proof data; the live heap and
    native world are allowed to evolve. In particular, `StartupLive` is
    asserted only at entry, not reasserted with stale slot values. -/
structure ReachedRoster
    (named : ∀ i, Std.Mutex (Slot i) → CellName → Prop)
    (render : ∀ i, A → Option (Std.Mutex (Slot i)) → Value)
    (ids : List I) (vs : StartupValues Slot A ids) (cs : List (Option CellName)) (raws : List Value)
    (related : Void IO.RealWorld → World Slot → Prop) (nw : Void IO.RealWorld) (w : World Slot) : Prop where
  roster : NativeStartupRoster named render ids vs cs raws
  origin : ∃ initial, StartupLive initial ids vs cs ∧ WellNamed initial ∧ Relation.ReflTransGen Boundary initial w
  native : related nw w

namespace ReachedRoster

variable {named : ∀ i, Std.Mutex (Slot i) → CellName → Prop}
  {render : ∀ i, A → Option (Std.Mutex (Slot i)) → Value} {ids vs cs raws related nw w}

theorem startup (roster : NativeStartupRoster named render ids vs cs raws)
    (live : StartupLive w ids vs cs) (well : WellNamed w) (native : related nw w) :
    ReachedRoster named render ids vs cs raws related nw w := ⟨roster,⟨w,live,well,.refl⟩,native⟩

theorem advance (reached : ReachedRoster named render ids vs cs raws related nw w)
    {nu u} (steps : Relation.ReflTransGen Boundary w u) (native : related nu u) :
    ReachedRoster named render ids vs cs raws related nu u := by
  obtain ⟨initial,live,well,path⟩ := reached.origin
  exact ⟨reached.roster,⟨initial,live,well,path.trans steps⟩,native⟩

theorem wellNamed (reached : ReachedRoster named render ids vs cs raws related nw w) : WellNamed w := by
  obtain ⟨_,_,good,steps⟩ := reached.origin
  clear reached
  induction steps with
  | refl => exact good
  | tail _ step ih => exact step.preserves ih

/-- A retained receipt resolves without any idle or old-slot premise at
    the new boundary. The observed ABI value is still the one from startup. -/
theorem resolve (reached : ReachedRoster named render ids vs cs raws related nw w)
    {k : Nat} {i name raw} (tag : ids[k]? = some i) (receipt : cs[k]? = some (some name))
    (value : raws[k]? = some raw) (held : w.aliases name.2 ≠ 0) :
    ∃ a slot cell, named i cell name ∧ raw = render i a (some cell) ∧ atCell i name slot w ∧
      route w name.2 = some (i,name.1) := by
  obtain ⟨_,live,good,steps⟩ := reached.origin
  obtain ⟨_,_,_,_,_,here,_⟩ := reached.roster.lookup live tag receipt value
  exact reached.roster.resolve_alias live good steps tag receipt value held (reachableIdle steps here.2.1)

/-- Re-express a live occurrence at its caller's payload type. Both the
    exact ABI value and primitive simulation use the same mutex, so this
    works for different accountant types in one startup roster. -/
theorem resolveAt (reached : ReachedRoster named render ids vs cs raws related nw w)
    {k : Nat} {i name raw} (tag : ids[k]? = some i) (receipt : cs[k]? = some (some name))
    (value : raws[k]? = some raw) (held : w.aliases name.2 ≠ 0)
    {S : Type} (typed : S = Slot i)
    (transport : ∀ cell, named i cell name → NativeCell i name cell related) :
    ∃ (a : A) (slot : S) (cell : Std.Mutex S), NativeCellAt i typed name cell related ∧
      raw = render i a (some (cast (congrArg Std.Mutex typed) cell)) ∧
      atCell i name (cast typed slot) w := by
  cases typed
  obtain ⟨a,slot,cell,bound,output,live,_⟩ := reached.resolve tag receipt value held
  exact ⟨a,slot,cell,transport cell bound,output,live⟩

end ReachedRoster

/-- Seed the reachable-session invariant with the real nested invocation,
    using the same ordered allocation receipts as the startup path. -/
theorem StartupPath.ffi_reached {init : ∀ i, Compact.Sampler (A × Option (Slot i))}
    {named : ∀ i, Std.Mutex (Slot i) → CellName → Prop}
    {render : ∀ i, A → Option (Std.Mutex (Slot i)) → Value} {eval : I → Release Value}
    (p : PackedMeasurement) (v : Value) (x : Domain.Carrier p.input.D)
    (accepted : p.inputSpace.readMember v = .ok x) (layout : StartupLayout (p.value.eval x))
    {related : Void IO.RealWorld → World Slot → Prop} (opens : NativeOpen related)
    {ids w vs cs d u} (run : StartupPath init (w.head false) ids (Compact.cursor []) w vs cs d u)
    (leaf : ∀ i ∈ ids, NativeStartupLeaf related named init render eval i)
    (occurrences : layout.actions = ids.map eval) {nw} (start : related nw w) (good : WellNamed w) :
    ∃ raws nu, ffiMeasureInvoke p v nw = .ok (layout.result raws) nu ∧
      ReachedRoster named render ids vs cs raws related nu u := by
  obtain ⟨raws,nu,call,finish,roster,live,well⟩ := run.ffi_layout p v x accepted layout opens leaf occurrences start good
  exact ⟨raws,nu,call,ReachedRoster.startup roster live well finish⟩

open MeasureTheory in
/-- Compose exported startup with a continuation on each reachable
    physical prefix. The continuation sees the actual ABI return and
    its reached roster, not a reconstruction from the public result. -/
theorem ffi_reachedContinue {init : ∀ i, Compact.Sampler (A × Option (Slot i))}
    {named : ∀ i, Std.Mutex (Slot i) → CellName → Prop}
    {render : ∀ i, A → Option (Std.Mutex (Slot i)) → Value} {eval : I → Release Value}
    (p : PackedMeasurement) (v : Value) (x : Domain.Carrier p.input.D)
    (accepted : p.inputSpace.readMember v = .ok x) (layout : StartupLayout (p.value.eval x))
    {related : Void IO.RealWorld → World Slot → Prop} (opens : NativeOpen related)
    (ids : List I) (normal : ∀ i, (init i).Normalized)
    (leaf : ∀ i ∈ ids, NativeStartupLeaf related named init render eval i) (occurrences : layout.actions = ids.map eval)
    (xs ys : List Sampling.Byte) (w : (Entropy.Stream × Entropy.Stream) → World Slot)
    (nw : (Entropy.Stream × Entropy.Stream) → Void IO.RealWorld)
    (ready : ∀ z ∈ history xs ys, (w z).stream false = z.1 ∧ (w z).head false = xs.length ∧
      related (nw z) (w z) ∧ WellNamed (w z)) (vs : StartupValues Slot A ids)
    (cont : (Entropy.Stream × Entropy.Stream) → List (Option CellName) → List Value →
      Void IO.RealWorld → World Slot → Prop) (laterMass : ENNReal)
    (after : ∀ bs, StartupFetches init ids vs bs →
      let u := fun z => installStartup (advance (w z) false bs.length) ids vs
      (∀ z ∈ FetchPart xs ys bs, (u z).2.stream false = z.1 ∧ (u z).2.head false = (xs ++ bs).length ∧
        ∃ raws nu, ffiMeasureInvoke p v (nw z) = .ok (layout.result raws) nu ∧
          ReachedRoster named render ids vs (u z).1 raws related nu (u z).2) →
      let event := FetchPart xs ys bs ∩ {z | ∃ raws nu, ffiMeasureInvoke p v (nw z) = .ok (layout.result raws) nu ∧
        ReachedRoster named render ids vs (u z).1 raws related nu (u z).2 ∧ cont z (u z).1 raws nu (u z).2}
      MeasurableSet event ∧ coins event = coins (FetchPart xs ys bs) * laterMass) :
    let event := history xs ys ∩ {z | ∃ cs d u,
      StartupPath init 0 ids (Compact.cursor []) (w z) vs cs d u ∧
      ∃ raws nu, ffiMeasureInvoke p v (nw z) = .ok (layout.result raws) nu ∧
      ReachedRoster named render ids vs cs raws related nu u ∧ cont z cs raws nu u}
    MeasurableSet event ∧ coins event = (coins (history xs ys) * (startupSampler init ids).law vs) * laterMass := by
  let test z cs u := ∃ raws nu, ffiMeasureInvoke p v (nw z) = .ok (layout.result raws) nu ∧
    ReachedRoster named render ids vs cs raws related nu u ∧ cont z cs raws nu u
  exact startup_continue init ids normal xs ys w (fun z past => ⟨(ready z past).1,(ready z past).2.1⟩) vs test laterMass
    (fun bs fetched entropyReady => after bs fetched (fun z here => by
      obtain ⟨st,hd,start,good⟩ := ready z (mem_fetchPart.mp here).1
      obtain ⟨_,path⟩ := fetched.atWorld (w z) (by rw [st,hd]; exact (mem_fetchPart.mp here).2)
      exact ⟨(entropyReady z here).1,(entropyReady z here).2,
        (path.reanchor _ le_rfl).ffi_reached p v x accepted layout opens leaf occurrences start good⟩))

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

/-- A successful client reference operation extends the same reached
    roster even when its selected route becomes unavailable. -/
theorem ReachedRoster.alias {named : ∀ i, Std.Mutex (Slot i) → CellName → Prop}
    {render : ∀ i, A → Option (Std.Mutex (Slot i)) → Value} {ids vs cs raws related nw w}
    (reached : ReachedRoster named render ids vs cs raws related nw w)
    {k : Nat} {i name raw} (tag : ids[k]? = some i) (receipt : cs[k]? = some (some name))
    (value : raws[k]? = some raw) {refs : NativeReferences H} {h : H}
    (bind : ∀ a cell, named i cell name → raw = render i a (some cell) → NativeAliases refs h name.2 related)
    (op : AliasAction) {nu n} (owned : w.aliases name.2 = n+1) (call : op.call refs h nw nu) :
    let u := setAliases w name.2 (op.count n)
    ReachedRoster named render ids vs cs raws related nu u ∧
      route u name.2 = (if op.count n = 0 then none else some (i,name.1)) := by
  obtain ⟨a,_,cell,bound,encoded,_,routed⟩ := reached.resolve tag receipt value (by simp [owned])
  obtain ⟨next,step,_,_,_,_,_,_,_,_,routeEq⟩ :=
    (bind a cell bound encoded).turn op reached.native owned reached.wellNamed call
  exact ⟨reached.advance (.single step) next,routeEq.trans (by rw [routed])⟩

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

/-- Recover the exact filter closure and its *current* ledger from the
    same retained receipt used for routing. `transport` names the primitive
    correspondence, not a simulation of an entire filter turn. -/
theorem ReachedRoster.resolveFilter {named : ∀ i, Std.Mutex (Slot i) → CellName → Prop}
    {render : ∀ i, A → Option (Std.Mutex (Slot i)) → Value} {ids vs cs raws related nw w}
    (reached : ReachedRoster named render ids vs cs raws related nw w)
    {k : Nat} {i name raw} (tag : ids[k]? = some i) (receipt : cs[k]? = some (some name))
    (value : raws[k]? = some raw) (held : w.aliases name.2 ≠ 0)
    (o : PackedOdometer) (radius : Metric.Distance o.input.kind.M) (x : Domain.Carrier o.input.kind.D)
    (hx : Domain.member o.input.domain x) {R : Type} (charge : R → PrivacyGuarantee → Option R)
    (typed : BudgetSlot (R × List o.ChildMap) = Slot i)
    (output : ∀ a cell, render i a (some (cast (congrArg Std.Mutex typed) cell)) =
      .queryable (o.bindFilterState radius x hx charge cell))
    (transport : ∀ cell, named i cell name → NativeCell i name cell related) :
    ∃ (slot : BudgetSlot (R × List o.ChildMap)) (cell : Std.Mutex (BudgetSlot (R × List o.ChildMap))),
      NativeCellAt i typed name cell related ∧ raw = .queryable (o.bindFilterState radius x hx charge cell) ∧
      atCell i name (cast typed slot) w := by
  obtain ⟨a,slot,cell,heap,encode,live⟩ := reached.resolveAt tag receipt value held typed transport
  exact ⟨slot,cell,heap,encode.trans (output a cell),live⟩

/-- A checked sampler-backed admission lands back in the same reached
    roster. Updating one selected ledger after an error cannot retire a
    sibling or lose the identity of an earlier allocation. -/
theorem ReachedRoster.admit {named : ∀ i, Std.Mutex (Slot i) → CellName → Prop}
    {render : ∀ i, A → Option (Std.Mutex (Slot i)) → Value} {ids vs cs raws related nw w}
    (reached : ReachedRoster named render ids vs cs raws related nw w)
    (o : PackedOdometer) (radius : Metric.Distance o.input.kind.M) (x : Domain.Carrier o.input.kind.D)
    (hx : Domain.member o.input.domain x) {R : Type} (charge : R → PrivacyGuarantee → Option R)
    {i : I} (typed : BudgetSlot (R × List o.ChildMap) = Slot i) (name : CellName)
    (cell : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (heap : NativeCellAt i typed name cell related)
    (opens : NativeOpen related) (slot : BudgetSlot (R × List o.ChildMap))
    (live : atCell i name (cast typed slot) w) (idle : slot.busy = false)
    (p : PackedMeasurement) (hk : p.input = o.input.kind)
    (compatible : let m : o.input.kind.Meas Value := hk ▸ p.value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (cost : PrivacyGuarantee) (next : R)
    (prepared : (show o.input.kind.Meas Value from hk ▸ p.value).map radius = .ok cost)
    (admitted : charge slot.budget.1 cost = some next)
    (sampler : Compact.Sampler (Except Error Value))
    (eval : (show o.input.kind.Meas Value from hk ▸ p.value).eval x = (samplerRelease sampler).raiseOutcome)
    {h chunks a d drawn} (path : SamplerPath sampler false h sampler.initial (Compact.cursor []) w chunks a d drawn) :
    let out := ffiQueryableEval (.queryable (o.bindFilterState radius x hx charge cell)) p nw
    let closed : BudgetSlot (R × List o.ChildMap) := ⟨slot.generation+1,false,
      (next,(show o.input.kind.Meas Value from hk ▸ p.value).map::slot.budget.2)⟩
    let final := writeCell drawn i name (cast typed closed)
    ReachedRoster named render ids vs cs raws related (resultWorld out) final ∧ resultTag out = a.mapError Error.code ∧
      atCell i name (cast typed closed) final := by
  dsimp only
  rw [ffi_filterSubmit o radius x hx charge cell p]
  obtain ⟨returned,tag,closed,_,steps,_⟩ := ffi_admittedPath o x hx (· radius) charge cell name p hk
    compatible slot idle cost next prepared admitted sampler eval typed heap opens reached.native reached.wellNamed live path
  exact ⟨reached.advance steps returned,tag,closed⟩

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
theorem FilterRead.native {o : PackedOdometer}
    {radius : Metric.Distance o.input.kind.M} (x : Domain.Carrier o.input.kind.D)
    (hx : Domain.member o.input.domain x) {R : Type} {charge : R → PrivacyGuarantee → Option R}
    {slot : BudgetSlot (R × List o.ChildMap)} {op tag} (checked : FilterRead o radius charge slot op tag)
    (cell : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (name : CellName)
    {i : I} (typed : BudgetSlot (R × List o.ChildMap) = Slot i)
    {related : Void IO.RealWorld → World Slot → Prop}
    (heap : NativeCellAt i typed name cell related) {nw w} (start : related nw w)
    (live : atCell i name (cast typed slot) w) :
    let result := op (o.bindFilterState radius x hx charge cell) nw
    related (resultWorld result) w ∧ resultTag result = tag := by
  cases checked with
  | deny p hk compatible cost prepared denied =>
    obtain ⟨nu,returned,finish⟩ := ffi_denied o x hx (· radius) charge cell name p hk compatible
      slot cost prepared denied typed heap start live
    have actual := congrFun (ffi_filterSubmit o radius x hx charge cell p) nw
    dsimp only
    rw [actual,returned]
    exact ⟨finish,rfl⟩
  | report distance raw decoded covered =>
    obtain ⟨nu,returned,finish⟩ := ffi_report o radius x hx charge cell name slot distance raw decoded covered typed heap start live
    dsimp only
    rw [returned]
    generalize ((reportBudgetLedger slot.budget.2 (· (cast o.input.kind.distance_eq.symm raw))).map
      Value.realizedLoss).mapError Error.code = ans
    cases ans <;> simp only [EIO.ofExcept,eioPure_apply,eioThrow_apply,resultWorld,resultTag,finish,and_self]

/-- Denial and covered reporting keep the reached reference heap and
    advance only to the actual native return world. -/
theorem FilterRead.reached {named : ∀ i, Std.Mutex (Slot i) → CellName → Prop}
    {render : ∀ i, A → Option (Std.Mutex (Slot i)) → Value} {ids vs cs raws related nw w}
    (entry : ReachedRoster named render ids vs cs raws related nw w)
    {o : PackedOdometer} {radius : Metric.Distance o.input.kind.M} (x : Domain.Carrier o.input.kind.D)
    (hx : Domain.member o.input.domain x) {R : Type} {charge : R → PrivacyGuarantee → Option R}
    {slot : BudgetSlot (R × List o.ChildMap)} {op tag} (checked : FilterRead o radius charge slot op tag)
    {i : I} (typed : BudgetSlot (R × List o.ChildMap) = Slot i)
    (cell : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (name : CellName)
    (heap : NativeCellAt i typed name cell related) (live : atCell i name (cast typed slot) w) :
    let result := op (o.bindFilterState radius x hx charge cell) nw
    ReachedRoster named render ids vs cs raws related (resultWorld result) w ∧ resultTag result = tag := by
  obtain ⟨returned,tagged⟩ := checked.native x hx cell name typed heap entry.native live
  exact ⟨entry.advance .refl returned,tagged⟩

open MeasureTheory in
/-- A covered repricing or denial contributes its exact deterministic
    observation, then resumes on the original physical stopping prefix. -/
theorem FilterRead.continue {o : PackedOdometer}
    {radius : Metric.Distance o.input.kind.M} (x : Domain.Carrier o.input.kind.D)
    (hx : Domain.member o.input.domain x) {R : Type} {charge : R → PrivacyGuarantee → Option R}
    {slot : BudgetSlot (R × List o.ChildMap)} {op tag} (checked : FilterRead o radius charge slot op tag)
    (cell : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (name : CellName)
    {i : I} (typed : BudgetSlot (R × List o.ChildMap) = Slot i)
    {related : Void IO.RealWorld → World Slot → Prop}
    (heap : NativeCellAt i typed name cell related) (xs ys : List Sampling.Byte)
    (w : (Entropy.Stream × Entropy.Stream) → World Slot)
    (nw : (Entropy.Stream × Entropy.Stream) → Void IO.RealWorld)
    (ready : ∀ z ∈ history xs ys, related (nw z) (w z) ∧ atCell i name (cast typed slot) (w z))
    (cont : (Entropy.Stream × Entropy.Stream) → Void IO.RealWorld → World Slot → Prop)
    (mass : ENNReal)
    (after : let next := history xs ys ∩ {z | cont z (resultWorld (op (o.bindFilterState radius x hx charge cell) (nw z))) (w z)}
      MeasurableSet next ∧ coins next = coins (history xs ys) * mass) :
    let call := fun z => op (o.bindFilterState radius x hx charge cell) (nw z)
    let event := history xs ys ∩ {z | related (resultWorld (call z)) (w z) ∧
      resultTag (call z) = tag ∧ cont z (resultWorld (call z)) (w z)}
    MeasurableSet event ∧ coins event = coins (history xs ys) * mass :=
  deterministicContinue xs ys _ w related tag
    (fun z past => checked.native x hx cell name typed heap (ready z past).1 (ready z past).2) cont mass after

#print axioms ReachedRoster.admit
#print axioms ReachedRoster.resolveFilter
#print axioms ReachedRoster.alias
#print axioms StartupPath.ffi_reached
#print axioms ffi_reachedContinue
#print axioms FilterRead.continue
#print axioms deterministicContinue
#print axioms ffi_filterSubmit
#print axioms NativeAliases.turn
#print axioms NativeStartupRoster.alias_turn

end OpenDP.Dynamic.ReferenceModel
