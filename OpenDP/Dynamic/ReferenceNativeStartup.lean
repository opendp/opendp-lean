module

public import OpenDP.Dynamic.ReferenceNative
public import OpenDP.Dynamic.ReferenceStartup
import OpenDP.Dynamic.PackedMixed
import all OpenDP.Dynamic.Core
import all OpenDP.Samplers

@[expose] public section

namespace OpenDP.Dynamic.ReferenceModel

set_option warningAsError true

variable {I A : Type} {Slot : I → Type} [DecidableEq I]

/-- A binding records the exact mutex used by the emitted closure. Native
    handle identity is not guessed from the public component. -/
def StartupBinding (named : ∀ i, Std.Mutex (Slot i) → CellName → Prop)
    (render : ∀ i, A → Option (Std.Mutex (Slot i)) → Value)
    (i : I) (v : A × Option (Slot i)) (receipt : Option CellName) (raw : Value) : Prop :=
  match v.2, receipt with
  | none, none => raw = render i v.1 none
  | some _, some c => ∃ cell, named i cell c ∧ raw = render i v.1 (some cell)
  | _, _ => False

inductive NativeStartupRoster (named : ∀ i, Std.Mutex (Slot i) → CellName → Prop)
    (render : ∀ i, A → Option (Std.Mutex (Slot i)) → Value) :
    (ids : List I) → StartupValues Slot A ids → List (Option CellName) → List Value → Prop where
  | nil : NativeStartupRoster named render [] () [] []
  | cons {i ids v vs c cs raw raws} (bind : StartupBinding named render i v c raw)
      (later : NativeStartupRoster named render ids vs cs raws) :
      NativeStartupRoster named render (i::ids) (v,vs) (c::cs) (raw::raws)

omit [DecidableEq I] in
/-- At each position the actual returned value and the corresponding
    live reference slot use the same allocation receipt. -/
theorem NativeStartupRoster.lookup {named : ∀ i, Std.Mutex (Slot i) → CellName → Prop}
    {render : ∀ i, A → Option (Std.Mutex (Slot i)) → Value} {ids vs cs raws}
    (roster : NativeStartupRoster named render ids vs cs raws) {w : World Slot} (live : StartupLive w ids vs cs)
    {k : Nat} {i name raw} (tag : ids[k]? = some i) (receipt : cs[k]? = some (some name))
    (value : raws[k]? = some raw) :
    ∃ a s cell, named i cell name ∧ raw = render i a (some cell) ∧
      atCell i name s w ∧ route w name.2 = some (i,name.1) := by
  induction roster generalizing k with
  | nil => simp at tag
  | @cons j ids v vs c cs first raws bind tail ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at tag receipt value
      subst i c raw
      obtain ⟨⟨s,eq,atW,count⟩,_⟩ := live
      have binding := bind
      simp only [StartupBinding,eq] at binding
      obtain ⟨cell,namedCell,returned⟩ := binding
      exact ⟨v.1,s,cell,namedCell,returned,atW,route_of_live atW (by omega)⟩
    | succ k =>
      cases c with
      | none => exact ih live.2 tag receipt value
      | some _ => exact ih live.2 tag receipt value

/-- Constructor-level obligation: the existing executable transports a
    single reference draw and its publication. The surrounding traversal,
    source open and association of receipts to occurrences are derived. -/
def NativeStartupLeaf (related : Void IO.RealWorld → World Slot → Prop)
    (named : ∀ i, Std.Mutex (Slot i) → CellName → Prop)
    (init : ∀ i, Compact.Sampler (A × Option (Slot i)))
    (render : ∀ i, A → Option (Std.Mutex (Slot i)) → Value)
    (eval : I → Release Value) (i : I) : Prop :=
  ∀ {h handle c w chunks v d u nw}, NativeReads false h handle related → related nw w →
    SamplerPath (init i) false h (init i).initial c w chunks v d u →
    ∃ raw nu, eval i handle c nw = .ok (raw,d) nu ∧
      related nu (publish u i v.2).2 ∧ StartupBinding named render i v (publish u i v.2).1 raw

/-- Publish an ordinary observation or bind a freshly allocated cell.
    This step preserves the cursor actually returned by the driver. -/
def publishRelease (render : A → Option (Std.Mutex (Slot i)) → Value)
    (v : A × Option (Slot i)) : Release Value :=
  fun _ cursor => match v.2 with
  | none => pure (render v.1 none,cursor)
  | some s => do
    let cell ← Std.Mutex.new s
    return (render v.1 (some cell),cursor)

variable {named : ∀ i, Std.Mutex (Slot i) → CellName → Prop}
  {init : ∀ i, Compact.Sampler (A × Option (Slot i))}
  {render : ∀ i, A → Option (Std.Mutex (Slot i)) → Value} {eval : I → Release Value}

theorem nativeStartupLeaf_sampler {related : Void IO.RealWorld → World Slot → Prop}
    (alloc : NativeAllocation related named) (i : I)
    (eq : eval i = (samplerRelease (init i) >>= publishRelease (render i))) :
    NativeStartupLeaf related named init render eval i := by
  intro h handle c w chunks v d u nw reads start run
  obtain ⟨nv,draw,last⟩ := run.nativeRelease reads start
  rw [eq,releaseBind_apply,draw]
  cases v with
  | mk a opt =>
    cases opt with
    | none => exact ⟨render i a none,nv,rfl,last,rfl⟩
    | some s =>
      obtain ⟨cell,nu,call,name,finish⟩ := alloc.startup i s last
      refine ⟨render i a (some cell),nu,?_,finish,cell,name,rfl⟩
      simp only [publishRelease,eioBind_apply,liftM,baseIOLift_apply,call,eioPure_apply]

/-- The actual list `mapM` execution retains the exact association between
    the observed value, the typed sampler result and its fresh receipt. -/
theorem StartupPath.native {related : Void IO.RealWorld → World Slot → Prop} {h handle}
    (reads : NativeReads false h handle related)
    {ids c w vs cs d u} (run : StartupPath init h ids c w vs cs d u)
    (leaf : ∀ i ∈ ids, NativeStartupLeaf related named init render eval i)
    {nw} (start : related nw w) :
    ∃ raws nu, (ids.mapM eval : Release (List Value)) handle c nw = .ok (raws,d) nu ∧
      related nu u ∧ NativeStartupRoster named render ids vs cs raws := by
  induction run generalizing nw with
  | nil => exact ⟨[],nw,rfl,start,.nil⟩
  | @cons i is c w v vs d u receipts e t chunks draw next ih =>
    obtain ⟨raw,nv,call,ready,bound⟩ := leaf i (List.mem_cons_self ..) reads start draw
    obtain ⟨raws,nu,tail,finish,roster⟩ := ih (fun j hj => leaf j (List.mem_cons_of_mem _ hj)) ready
    refine ⟨raw::raws,nu,?_,finish,.cons bound roster⟩
    apply (Release.traverses_iff handle eval (i::is) _ _ _ _ _).mp
    exact .cons call ((Release.traverses_iff handle eval is _ _ _ _ _).mpr tail)

/-- Open once for the whole startup traversal, exactly as `runRelease`
    does. After startup returns, `ReferenceReopen` starts the next release
    at the physical head, not at the returned cursor. -/
theorem StartupPath.native_open {related : Void IO.RealWorld → World Slot → Prop}
    (opens : NativeOpen related) {ids w vs cs d u}
    (run : StartupPath init (w.head false) ids (Compact.cursor []) w vs cs d u)
    (leaf : ∀ i ∈ ids, NativeStartupLeaf related named init render eval i)
    {nw} (start : related nw w) :
    ∃ raws nu, runRelease (ids.mapM eval) nw = .ok raws nu ∧ related nu u ∧
      NativeStartupRoster named render ids vs cs raws := by
  obtain ⟨handle,nv,call,ready,reads⟩ := opens nw w start
  obtain ⟨raws,nu,evaled,finish,roster⟩ := run.native reads leaf ready
  exact ⟨raws,nu,by rw [runRelease_open _ _ _ _ call,evaled],finish,roster⟩

/-- The native return point has both the occurrence-indexed bindings and
    the live, well-named typed heap needed to begin servicing those handles. -/
theorem StartupPath.native_open_live {related : Void IO.RealWorld → World Slot → Prop}
    (opens : NativeOpen related) {ids w vs cs d u}
    (run : StartupPath init (w.head false) ids (Compact.cursor []) w vs cs d u)
    (leaf : ∀ i ∈ ids, NativeStartupLeaf related named init render eval i)
    {nw} (start : related nw w) (good : WellNamed w) :
    ∃ raws nu, runRelease (ids.mapM eval) nw = .ok raws nu ∧ related nu u ∧
      NativeStartupRoster named render ids vs cs raws ∧ StartupLive u ids vs cs ∧ WellNamed u := by
  obtain ⟨raws,nu,call,finish,roster⟩ := run.native_open opens leaf start
  exact ⟨raws,nu,call,finish,roster,run.live,run.wellNamed good⟩

open MeasureTheory in
open scoped ENNReal in
/-- The joint startup mass is unchanged when the event also records the
    actual native traversal and its exact returned value-to-cell bindings.
    This is a law for witnessed startup, not a claim about deployments that
    fail the primitive correspondence premises. -/
theorem nativeStartup_history {related : Void IO.RealWorld → World Slot → Prop}
    (opens : NativeOpen related) (ids : List I) (normal : ∀ i, (init i).Normalized)
    (leaf : ∀ i ∈ ids, NativeStartupLeaf related named init render eval i)
    (xs ys : List Sampling.Byte) (w : (Entropy.Stream × Entropy.Stream) → World Slot)
    (nw : (Entropy.Stream × Entropy.Stream) → Void IO.RealWorld)
    (ready : ∀ z ∈ history xs ys, (w z).stream false = z.1 ∧ (w z).head false = xs.length ∧ related (nw z) (w z))
    (vs : StartupValues Slot A ids) :
    coins (history xs ys ∩ {z | ∃ cs d u raws nu,
      StartupPath init xs.length ids (Compact.cursor []) (w z) vs cs d u ∧
      runRelease (ids.mapM eval) (nw z) = .ok raws nu ∧ related nu u ∧ NativeStartupRoster named render ids vs cs raws}) =
    coins (history xs ys) * (startupSampler init ids).law vs := by
  have eq : history xs ys ∩ {z | ∃ cs d u raws nu,
      StartupPath init xs.length ids (Compact.cursor []) (w z) vs cs d u ∧
      runRelease (ids.mapM eval) (nw z) = .ok raws nu ∧ related nu u ∧ NativeStartupRoster named render ids vs cs raws} =
      history xs ys ∩ {z | ∃ cs d u, StartupPath init xs.length ids (Compact.cursor []) (w z) vs cs d u} := by
    ext z
    constructor
    · rintro ⟨hist,cs,d,u,_,_,path,_⟩
      exact ⟨hist,cs,d,u,path⟩
    · rintro ⟨hist,cs,d,u,path⟩
      obtain ⟨_,head,start⟩ := ready z hist
      have atHead : StartupPath init ((w z).head false) ids (Compact.cursor []) (w z) vs cs d u := head.symm ▸ path
      obtain ⟨raws,nu,call,last,roster⟩ := atHead.native_open opens leaf start
      exact ⟨hist,cs,d,u,raws,nu,path,call,last,roster⟩
  rw [eq]
  refine startupPath_history init ids normal xs ys w (fun _ => Compact.cursor []) xs.length ?_ vs
  exact Filter.Eventually.of_forall fun z hist => by
    obtain ⟨stream,head,_⟩ := ready z hist
    refine ⟨stream,head.ge,?_⟩
    rw [head]
    refine ⟨le_rfl,?_⟩
    rw [Nat.sub_self,Entropy.slice_zero,Compact.view_cursor]

local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

omit [DecidableEq I] in
private theorem unmap_path {B C : Type} (p : Compact.Sampler B) (f : B → C)
    {h c w a d u state} (chunks : List ByteArray)
    (run : SamplerPath (p.map f) false h state c (w : World Slot) chunks a d u) :
    ∀ s, state = .inl s → ∃ b, f b = a ∧ SamplerPath p false h s c w chunks b d u := by
  have mapStep : (p.map f).step = Compact.Sampler.mapStep f p := (Compact.Sampler.mapStep_eq f p).symm
  induction run with
  | @done state c w a d step =>
    intro s eq
    rw [eq,mapStep] at step
    cases hp : p.step s c with
    | inl z =>
      obtain ⟨b,d'⟩ := z
      simp only [Compact.Sampler.mapStep,hp] at step
      obtain ⟨rfl,rfl⟩ := step
      exact ⟨b,rfl,.done hp⟩
    | inr z => simp [Compact.Sampler.mapStep,hp] at step
  | @resume state c w t k mid more rest a d u step read next ih =>
    intro s eq
    rw [eq,mapStep] at step
    cases hp : p.step s c with
    | inl z => simp [Compact.Sampler.mapStep,hp] at step
    | inr z =>
      obtain ⟨t',k'⟩ := z
      simp only [Compact.Sampler.mapStep,hp] at step
      obtain ⟨rfl,rfl⟩ := step
      obtain ⟨b,eq,tail⟩ := ih _ rfl
      exact ⟨b,eq,.resume hp read tail⟩

/-- The existing packed ordinary constructor emits its exact encoded value,
    without allocation. The reference result carries `none` at this tag. -/
theorem nativeStartupLeaf_ordinary {related : Void IO.RealWorld → World Slot → Prop}
    (i : I) (k : SpaceKey) (out : Code) (m : k.SamplerMeas out.denote) (x : Domain.Carrier k.D)
    (observe : out.denote → A)
    (sample : init i = (m.eval x).map (fun b => (observe b,none)))
    (output : ∀ b, render i (observe b) none = .mk out b)
    (exactEval : ∀ hk : (packMeasurement k out m).input = k,
      eval i = (show k.Meas Value from hk ▸ (packMeasurement k out m).value).eval x) :
    NativeStartupLeaf related named init render eval i := by
  intro h handle c w chunks v d u nw reads start run
  revert run
  rw [sample]
  intro run
  obtain ⟨b,rfl,path⟩ := unmap_path (m.eval x) (fun b => (observe b,none)) chunks run _ rfl
  obtain ⟨nu,call,finish⟩ := path.nativeRelease reads start
  have key : (packMeasurement k out m).input = k := rfl
  refine ⟨.mk out b,nu,?_,finish,(output b).symm⟩
  rw [exactEval key]
  change ((samplerRelease (m.eval x) >>= fun b => (pure (.mk out b) : Release Value)) handle c nw) = _
  rw [releaseBind_apply,call]
  rfl

private theorem nativeStartupLeaf_allocated {related : Void IO.RealWorld → World Slot → Prop}
    (alloc : NativeAllocation related named) (i : I) (s : Slot i) (a : A)
    (sample : init i = Compact.Sampler.pure (a,some s))
    (exactEval : ∀ handle c (nw : Void IO.RealWorld), eval i handle c nw =
      match Std.Mutex.new s nw with
      | .mk cell nu => .ok (render i a (some cell),c) nu) :
    NativeStartupLeaf related named init render eval i := by
  intro h handle c w chunks v d u nw _ start run
  revert run
  rw [sample]
  intro run
  have base : SamplerPath (Compact.Sampler.pure (a,some s)) false h
      (Compact.Sampler.pure (a,some s)).initial c w [] (a,some s) c w := .done rfl
  obtain ⟨result,cursor,_,world⟩ := run.unique base
  subst v d u
  obtain ⟨cell,nu,call,name,finish⟩ := alloc.startup i s start
  exact ⟨render i a (some cell),nu,by rw [exactEval,call],finish,cell,name,rfl⟩

/-- The checked filter initializer is an entropy-free leaf. Its native
    output is the filter closure bound to the very allocated ledger cell. -/
theorem nativeStartupLeaf_filter {R : Type} (other : I → Type) (o : PackedOdometer)
    (radius : Metric.Distance o.input.kind.M) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee)
    (x : Domain.Carrier o.input.kind.D) (valid : Domain.member o.input.domain x)
    {related : Void IO.RealWorld → World (AdmissionSlots other (BudgetSlot (R × List o.ChildMap))) → Prop}
    {named : ∀ i, Std.Mutex (AdmissionSlots other (BudgetSlot (R × List o.ChildMap)) i) → CellName → Prop}
    (alloc : NativeAllocation related named)
    (init : ∀ i, Compact.Sampler (Unit × Option (AdmissionSlots other (BudgetSlot (R × List o.ChildMap)) i)))
    (render : ∀ i, Unit → Option (Std.Mutex (AdmissionSlots other (BudgetSlot (R × List o.ChildMap)) i)) → Value)
    (eval : Option I → Release Value)
    (sample : init none = Compact.Sampler.pure ((),some (BudgetSlot.initial (initial,[]))))
    (output : ∀ cell, render none () (some cell) = .queryable (o.bindFilterState radius x valid charge cell))
    (exactEval : ∀ hk : (packOdometerFilter o radius initial charge privacy).input = o.input.kind,
      eval none = (show o.input.kind.Meas Value from hk ▸ (packOdometerFilter o radius initial charge privacy).value).eval x) :
    NativeStartupLeaf related named init render eval none := by
  apply nativeStartupLeaf_allocated alloc none _ () sample
  intro handle c nw
  obtain ⟨key,eq⟩ := packOdometerFilter_eval_allocated o radius initial charge privacy x valid handle c nw
  rw [exactEval key,eq]
  cases Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap))) nw with
  | mk cell nu => exact congrArg (fun a => EST.Out.ok (a,c) nu) (output cell).symm

/-- Fixed-budget composition publishes its reservation closure over the
    fresh slot, with no report ledger and no startup entropy draw. -/
theorem nativeStartupLeaf_budget {R : Type} (other : I → Type) (s : PackedSpace)
    (radius : Metric.Distance s.kind.M) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee)
    (x : Domain.Carrier s.kind.D) (valid : Domain.member s.domain x)
    {related : Void IO.RealWorld → World (AdmissionSlots other (BudgetSlot R)) → Prop}
    {named : ∀ i, Std.Mutex (AdmissionSlots other (BudgetSlot R) i) → CellName → Prop}
    (alloc : NativeAllocation related named)
    (init : ∀ i, Compact.Sampler (Unit × Option (AdmissionSlots other (BudgetSlot R) i)))
    (render : ∀ i, Unit → Option (Std.Mutex (AdmissionSlots other (BudgetSlot R) i)) → Value)
    (eval : Option I → Release Value)
    (sample : init none = Compact.Sampler.pure ((),some (BudgetSlot.initial initial)))
    (output : ∀ cell, render none () (some cell) = .queryable (bindBudgetState s radius charge x valid cell))
    (exactEval : ∀ hk : (packBudgetComposition s radius initial charge privacy).input = s.kind,
      eval none = (show s.kind.Meas Value from hk ▸ (packBudgetComposition s radius initial charge privacy).value).eval x) :
    NativeStartupLeaf related named init render eval none := by
  apply nativeStartupLeaf_allocated alloc none _ () sample
  intro handle c nw
  obtain ⟨key,eq⟩ := packBudgetComposition_eval_allocated s radius initial charge privacy x valid handle c nw
  rw [exactEval key,eq]
  cases Std.Mutex.new (BudgetSlot.initial initial) nw with
  | mk cell nu => exact congrArg (fun a => EST.Out.ok (a,c) nu) (output cell).symm

/-- Startup of a successful checked list constructor follows the original
    ordered operands. The same witness identifies its exact privacy map.
    The leaf proof is indexed by the preserved occurrence list, so repeated
    operands need not share receipts or runtime mutexes. -/
theorem StartupPath.native_compose {related : Void IO.RealWorld → World Slot → Prop}
    (opens : NativeOpen related) (p : PackedMeasurement) (ps : List PackedMeasurement)
    (r : PackedMeasurement) (checked : PackedMeasurement.compose (p::ps) = .ok r)
    (x : Domain.Carrier p.input.D) {ids w vs cs d u}
    (run : StartupPath init (w.head false) ids (Compact.cursor []) w vs cs d u)
    (leaf : ∀ i ∈ ids, NativeStartupLeaf related named init render eval i)
    (ordered : ∀ (ms : List (p.input.Meas Value)),
      List.Forall₂ (fun (operand : PackedMeasurement) m => ∃ key : operand.input = p.input, m = key ▸ operand.value)
        (p::ps) ms → ids.map eval = ms.map (fun m => m.eval x))
    {nw} (start : related nw w) :
    ∃ (ms : List (p.input.Meas Value)) (key : r.input = p.input) (raws : List Value) (nu : Void IO.RealWorld),
      let m : p.input.Meas Value := key ▸ r.value
      runRelease (m.eval x) nw = .ok (.list raws.toArray) nu ∧ related nu u ∧
      NativeStartupRoster named render ids vs cs raws ∧
      List.Forall₂ (fun (operand : PackedMeasurement) child => ∃ hk : operand.input = p.input, child = hk ▸ operand.value)
        (p::ps) ms ∧
      ∀ dist, m.map dist = compositionGuaranteeM (fun (m : p.input.Meas Value) => m.map dist) ms := by
  obtain ⟨ms,key,aligned,eq,map⟩ := PackedMeasurement.compose_execution p ps r checked
  obtain ⟨handle,nv,openCall,ready,reads⟩ := opens nw w start
  obtain ⟨raws,nu,call,finish,roster⟩ := run.native reads leaf ready
  have evals := (Release.traverses_iff handle eval ids _ _ _ _ _).mpr call
  rw [ordered ms aligned] at evals
  have exec := (Release.traverses_iff handle (fun (m : p.input.Meas Value) => m.eval x) ms _ _ _ _ _).mp evals
  refine ⟨ms,key,raws,nu,?_,finish,roster,aligned,map⟩
  rw [runRelease_open _ _ _ _ openCall,eq]
  simp only [Internal.MeasurementProgram.postprocess,Internal.MeasurementProgram.composeUnchecked,id_eq]
  rw [releaseBind_apply,exec]
  rfl

/-- The native pair executes exactly the two matched releases, preserving
    their nesting in the returned `Value` rather than flattening the ABI. -/
theorem StartupPath.native_pair {related : Void IO.RealWorld → World Slot → Prop}
    (opens : NativeOpen related) (p q r : PackedMeasurement) (checked : p.pair q = .ok r)
    (x : Domain.Carrier q.input.D) {i j w vs cs d u}
    (run : StartupPath init (w.head false) [i,j] (Compact.cursor []) w vs cs d u)
    (left : NativeStartupLeaf related named init render eval i)
    (right : NativeStartupLeaf related named init render eval j)
    (first : ∀ key : p.input = q.input, eval i = (show q.input.Meas Value from key ▸ p.value).eval x)
    (second : eval j = q.value.eval x) {nw} (start : related nw w) :
    ∃ (key : p.input = q.input) (out : r.input = q.input) (a b : Value) (nu : Void IO.RealWorld),
      let f : q.input.Meas Value := key ▸ p.value
      let m : q.input.Meas Value := out ▸ r.value
      runRelease (m.eval x) nw = .ok (a.pair b) nu ∧ related nu u ∧
      NativeStartupRoster named render [i,j] vs cs [a,b] ∧
      ∀ dist, m.map dist = (do let a ← f.map dist; let b ← q.value.map dist; pure (a.product b)) := by
  obtain ⟨key,out,eq,map⟩ := PackedMeasurement.pair_execution p q r checked
  obtain ⟨handle,nv,openCall,ready,reads⟩ := opens nw w start
  have leaf : ∀ k ∈ [i,j], NativeStartupLeaf related named init render eval k := by
    intro k seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl
    · exact left
    · exact right
  obtain ⟨raws,nu,call,finish,roster⟩ := run.native reads leaf ready
  have exec := (Release.traverses_iff handle eval [i,j] _ _ _ _ _).mpr call
  cases exec with
  | cons fst later =>
    cases later with
    | cons snd done =>
      cases done
      refine ⟨key,out,_,_,_,?_,finish,roster,map⟩
      rw [runRelease_open _ _ _ _ openCall,eq]
      simp only [Internal.MeasurementProgram.postprocess,Internal.MeasurementProgram.pairUnchecked]
      rw [← first key,← second]
      simp only [releaseBind_apply,fst,snd,releasePure_apply]

/-- Convert a rekeyed checked startup into the exact exported invoke on
    the corresponding accepted ABI input; no second release is run. -/
theorem ffiInvoke_of_keyedStartup (r : PackedMeasurement) {k : SpaceKey} (key : r.input = k)
    (v : Value) (x : Domain.Carrier k.D) (accepted : r.inputSpace.readMember v = .ok (show Domain.Carrier r.input.D from key.symm ▸ x))
    {nw nu raw} (run : runRelease ((show k.Meas Value from key ▸ r.value).eval x) nw = .ok raw nu) :
    ffiMeasureInvoke r v nw = .ok raw nu := by
  subst k
  exact (ffiMeasureInvoke_ok r v x accepted nw nu raw).mpr run

#print axioms nativeStartup_history
#print axioms ffiInvoke_of_keyedStartup
#print axioms NativeStartupRoster.lookup
#print axioms StartupPath.native_pair
#print axioms StartupPath.native_compose
#print axioms nativeStartupLeaf_ordinary
#print axioms nativeStartupLeaf_filter
#print axioms nativeStartupLeaf_budget
#print axioms StartupPath.native_open

end OpenDP.Dynamic.ReferenceModel
