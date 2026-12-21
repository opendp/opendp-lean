module

public import OpenDP.Dynamic.ReferenceNativeStartup
public import OpenDP.Dynamic.ReferenceStartupContinuation
public import OpenDP.Dynamic.PackedMixed

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

/-- Split an ordered native execution at a constructor boundary. Both
    pieces retain the actual cursor and world at the split. -/
theorem Release.Traverses.append_cases {A : Type} {h : IO.FS.Handle} {ls rs : List (Release A)} {as c nw d nu}
    (run : Release.Traverses h (ls ++ rs) as c nw d nu) :
    ∃ bs cs e nv, as = bs ++ cs ∧ Release.Traverses h ls bs c nw e nv ∧ Release.Traverses h rs cs e nv d nu := by
  induction ls generalizing as c nw with
  | nil => exact ⟨[],as,c,nw,rfl,.nil,run⟩
  | cons l ls ih =>
    cases run with
    | cons call rest =>
      obtain ⟨bs,cs,e,nv,rfl,first,last⟩ := ih rest
      exact ⟨_::bs,cs,e,nv,rfl,.cons call first,last⟩

/-- Proof-side description of the observation shape of an existing release.
    The flat action list is used to index allocation receipts. It is not an
    alternative implementation of the measurement. -/
structure StartupLayout {A : Type} (r : Release A) where
  actions : List (Release Value)
  result : List Value → A
  sound : ∀ {h vs c nw d nu}, Release.Traverses h actions vs c nw d nu → r h c nw = .ok (result vs,d) nu

namespace StartupLayout

variable {A B C : Type}

def leaf (r : Release Value) : StartupLayout r where
  actions := [r]
  result := fun vs => vs.headD (.list #[])
  sound run := by
    cases run with
    | cons head tail => cases tail; exact head

def pureLayout (a : A) : StartupLayout (pure a : Release A) where
  actions := []
  result := fun _ => a
  sound run := by cases run; exact releasePure_apply ..

def map {r : Release A} (l : StartupLayout r) (f : A → B) :
    StartupLayout (r >>= fun a => pure (f a)) where
  actions := l.actions
  result := f ∘ l.result
  sound run := by simp only [releaseBind_apply,l.sound run,releasePure_apply,Function.comp_apply]

/-- The right release starts at the left release's exact return point.
    Only the deterministic observation assembly is separate from execution. -/
def seq {r : Release A} {s : Release B} (l : StartupLayout r) (m : StartupLayout s) (f : A → B → C) :
    StartupLayout (r >>= fun a => s >>= fun b => pure (f a b)) where
  actions := l.actions ++ m.actions
  result := fun vs => f (l.result (vs.take l.actions.length)) (m.result (vs.drop l.actions.length))
  sound run := by
    obtain ⟨left,right,_,_,rfl,first,last⟩ := run.append_cases
    have len := first.length_eq
    rw [← len, List.take_left, List.drop_left,releaseBind_apply,l.sound first]
    change (s >>= fun b => (pure (f (l.result left) b) : Release C)) _ _ _ = _
    simp only [releaseBind_apply,m.sound last,releasePure_apply]

def rekey {r s : Release A} (eq : r = s) (l : StartupLayout s) : StartupLayout r := eq ▸ l

/-- Layouts are indexed by occurrence, even if two executable operands are
    definitionally equal. -/
inductive Roster (eval : A → Release Value) : List A → Type where
  | nil : Roster eval []
  | cons {m ms} : StartupLayout (eval m) → Roster eval ms → Roster eval (m::ms)

def Roster.actions {eval : A → Release Value} {ms : List A} : Roster eval ms → List (Release Value)
  | .nil => []
  | .cons head tail => head.actions ++ tail.actions

def Roster.result {eval : A → Release Value} {ms : List A} : Roster eval ms → List Value → List Value
  | .nil, _ => []
  | .cons head tail, vs => head.result (vs.take head.actions.length) :: tail.result (vs.drop head.actions.length)

theorem Roster.loop_sound {eval : A → Release Value} {ms : List A} (layouts : Roster eval ms)
    {h vs c nw d nu} (run : Release.Traverses h layouts.actions vs c nw d nu) (acc : List Value) :
    List.mapM.loop eval ms acc h c nw = .ok (acc.reverse ++ layouts.result vs,d) nu := by
  induction layouts generalizing vs c nw acc with
  | nil =>
    cases run
    simp only [List.mapM.loop,Roster.result,List.append_nil,releasePure_apply]
  | cons head tail ih =>
    obtain ⟨left,right,e,nv,rfl,first,last⟩ := run.append_cases
    simp only [Roster.result,← first.length_eq,List.take_left,List.drop_left,List.mapM.loop,releaseBind_apply,head.sound first]
    rw [ih last]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

/-- Prove the shape of Lean's actual list traversal without assuming a
    `LawfulMonad` instance for native `Release`. -/
def Roster.collect {eval : A → Release Value} {ms : List A} (layouts : Roster eval ms) : StartupLayout (ms.mapM eval) where
  actions := layouts.actions
  result := layouts.result
  sound run := layouts.loop_sound run []

/-- Start a roster whose operands are individual leaves. A caller may
    replace any of these positions with an already-composed layout. -/
def Roster.atoms (eval : A → Release Value) : (ms : List A) → Roster eval ms
  | [] => .nil
  | m :: ms => .cons (leaf (eval m)) (atoms eval ms)

@[simp] theorem Roster.atoms_actions (eval : A → Release Value) (ms : List A) :
    (atoms eval ms).actions = ms.map eval := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [atoms,actions,leaf,List.singleton_append,List.map_cons,ih]

theorem Roster.atoms_result (eval : A → Release Value) (ms : List A) (vs : List Value)
    (len : vs.length = ms.length) : (atoms eval ms).result vs = vs := by
  induction ms generalizing vs with
  | nil => have eq := List.length_eq_zero_iff.mp len; subst vs; rfl
  | cons m ms ih =>
    cases vs with
    | nil => simp at len
    | cons a vs =>
      change a :: (atoms eval ms).result vs = a :: vs
      exact congrArg (List.cons a) (ih vs (Nat.succ.inj len))

@[simp] theorem actions_rekey {r s : Release A} (eq : r = s) (l : StartupLayout s) :
    (rekey eq l).actions = l.actions := by cases eq; rfl

@[simp] theorem result_rekey {r s : Release A} (eq : r = s) (l : StartupLayout s) :
    (rekey eq l).result = l.result := by cases eq; rfl

local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- Inductive checked pair step. Each operand may already be a checked
    product. Only the proof-side occurrence list is flattened, not the
    actual release or its nested return value. -/
theorem checkedPair (p q r : PackedMeasurement) (checked : p.pair q = .ok r)
    (x : Domain.Carrier q.input.D) (left : ∀ key : p.input = q.input,
      StartupLayout ((show q.input.Meas Value from key ▸ p.value).eval x))
    (right : StartupLayout (q.value.eval x)) :
    ∃ (key : p.input = q.input) (out : r.input = q.input),
      let f : q.input.Meas Value := key ▸ p.value
      let m : q.input.Meas Value := out ▸ r.value
      ∃ l : StartupLayout (m.eval x), l.actions = (left key).actions ++ right.actions ∧
        l.result = (fun vs => ((left key).result (vs.take (left key).actions.length)).pair
          (right.result (vs.drop (left key).actions.length))) ∧
      ∀ d, m.map d = (do let a ← f.map d; let b ← q.value.map d; pure (a.product b)) := by
  obtain ⟨key,out,eq,mapEq⟩ := PackedMeasurement.pair_execution p q r checked
  have exec := eq x
  simp only [Internal.MeasurementProgram.postprocess,Internal.MeasurementProgram.pairUnchecked] at exec
  refine ⟨key,out,rekey exec (((left key).seq right Prod.mk).map (fun z : Value × Value => z.1.pair z.2)),?_,?_,mapEq⟩
  · rw [actions_rekey]; rfl
  · rw [result_rekey]; rfl

/-- Inductive checked list step. The roster certifies each rekeyed
    executable at its own position. In particular an operand of the list
    can itself use `checkedPair` or `checkedCompose`. -/
theorem checkedCompose (p : PackedMeasurement) (ps : List PackedMeasurement) (r : PackedMeasurement)
    (checked : PackedMeasurement.compose (p::ps) = .ok r) (x : Domain.Carrier p.input.D)
    (good : ∀ ms : List (p.input.Meas Value), Roster (fun m => m.eval x) ms → Prop)
    (children : ∀ ms : List (p.input.Meas Value),
      List.Forall₂ (fun (operand : PackedMeasurement) m => ∃ key : operand.input = p.input, m = key ▸ operand.value)
        (p::ps) ms → ∃ ls, good ms ls) :
    ∃ (ms : List (p.input.Meas Value)) (out : r.input = p.input),
      let m : p.input.Meas Value := out ▸ r.value
      ∃ (ls : Roster (fun m => m.eval x) ms) (l : StartupLayout (m.eval x)),
        List.Forall₂ (fun (operand : PackedMeasurement) child => ∃ hk : operand.input = p.input, child = hk ▸ operand.value)
          (p::ps) ms ∧ good ms ls ∧ l.actions = ls.actions ∧ l.result = (fun vs => .list (ls.result vs).toArray) ∧
        ∀ d, m.map d = compositionGuaranteeM (fun (child : p.input.Meas Value) => child.map d) ms := by
  obtain ⟨ms,out,aligned,eq,mapEq⟩ := PackedMeasurement.compose_execution p ps r checked
  obtain ⟨ls,ok⟩ := children ms aligned
  have exec := eq x
  simp only [Internal.MeasurementProgram.postprocess,Internal.MeasurementProgram.composeUnchecked,id_eq] at exec
  refine ⟨ms,out,ls,rekey exec (ls.collect.map fun vs => Value.list vs.toArray),aligned,ok,?_,?_,mapEq⟩
  · rw [actions_rekey]; rfl
  · rw [result_rekey]; rfl

/-- A layout at the checked common key can be presented at the packed
    input without changing either the observation or occurrence order. -/
def ofKeyAt {p : PackedMeasurement} {k : SpaceKey} (key : p.input = k) (x : Domain.Carrier p.input.D)
    (l : StartupLayout ((show k.Meas Value from key ▸ p.value).eval (show Domain.Carrier k.D from key ▸ x))) :
    StartupLayout (p.value.eval x) := by cases key; exact l

@[simp] theorem ofKeyAt_actions {p : PackedMeasurement} {k : SpaceKey} (key : p.input = k) (x : Domain.Carrier p.input.D)
    (l : StartupLayout ((show k.Meas Value from key ▸ p.value).eval (show Domain.Carrier k.D from key ▸ x))) :
    (ofKeyAt key x l).actions = l.actions := by cases key; rfl

@[simp] theorem ofKeyAt_result {p : PackedMeasurement} {k : SpaceKey} (key : p.input = k) (x : Domain.Carrier p.input.D)
    (l : StartupLayout ((show k.Meas Value from key ▸ p.value).eval (show Domain.Carrier k.D from key ▸ x))) :
    (ofKeyAt key x l).result = l.result := by cases key; rfl

end StartupLayout

namespace ReferenceModel

local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

variable {I A : Type} {Slot : I → Type} [DecidableEq I]
  {named : ∀ i, Std.Mutex (Slot i) → CellName → Prop}
  {init : ∀ i, Compact.Sampler (A × Option (Slot i))}
  {render : ∀ i, A → Option (Std.Mutex (Slot i)) → Value} {eval : I → Release Value}

/-- Apply a layout of any nesting depth to the existing native execution.
    There is still only one entropy open, and one ordered occurrence path
    supplies all allocation receipts, including inside nested products. -/
theorem StartupPath.native_layout {B : Type} {r : Release B} (layout : StartupLayout r)
    {related : Void IO.RealWorld → World Slot → Prop} (opens : NativeOpen related)
    {ids w vs cs d u} (run : StartupPath init (w.head false) ids (Compact.cursor []) w vs cs d u)
    (leaf : ∀ i ∈ ids, NativeStartupLeaf related named init render eval i)
    (occurrences : layout.actions = ids.map eval) {nw} (start : related nw w) (good : WellNamed w) :
    ∃ raws nu, runRelease r nw = .ok (layout.result raws) nu ∧ related nu u ∧
      NativeStartupRoster named render ids vs cs raws ∧ StartupLive u ids vs cs ∧ WellNamed u := by
  obtain ⟨handle,nv,openCall,ready,reads⟩ := opens nw w start
  obtain ⟨raws,nu,call,finish,roster⟩ := run.native reads leaf ready
  have exec := (Release.traverses_iff handle eval ids _ _ _ _ _).mpr call
  rw [← occurrences] at exec
  exact ⟨raws,nu,by rw [runRelease_open _ _ _ _ openCall,layout.sound exec],finish,roster,run.live,run.wellNamed good⟩

/-- The composed shape is the exact ABI result. The acceptance equation
    belongs to the original packed input and is checked only once. -/
theorem StartupPath.ffi_layout (p : PackedMeasurement) (v : Value) (x : Domain.Carrier p.input.D)
    (accepted : p.inputSpace.readMember v = .ok x) (layout : StartupLayout (p.value.eval x))
    {related : Void IO.RealWorld → World Slot → Prop} (opens : NativeOpen related)
    {ids w vs cs d u} (run : StartupPath init (w.head false) ids (Compact.cursor []) w vs cs d u)
    (leaf : ∀ i ∈ ids, NativeStartupLeaf related named init render eval i)
    (occurrences : layout.actions = ids.map eval) {nw} (start : related nw w) (good : WellNamed w) :
    ∃ raws nu, ffiMeasureInvoke p v nw = .ok (layout.result raws) nu ∧ related nu u ∧
      NativeStartupRoster named render ids vs cs raws ∧ StartupLive u ids vs cs ∧ WellNamed u := by
  obtain ⟨raws,nu,call,finish,roster,live,well⟩ := run.native_layout layout opens leaf occurrences start good
  exact ⟨raws,nu,(ffiMeasureInvoke_ok p v x accepted nw nu _).mpr call,finish,roster,live,well⟩

/-- The raw closure from a nested startup still names its original mutex
    after any reachable serialized interleaving. A surviving alias resolves
    to the current slot; the initialized slot is not used to replay queries. -/
theorem NativeStartupRoster.resolve_alias {ids vs cs raws} {initial current : World Slot}
    (roster : NativeStartupRoster named render ids vs cs raws) (live : StartupLive initial ids vs cs)
    (good : WellNamed initial) (steps : Relation.ReflTransGen Boundary initial current)
    {k : Nat} {i name raw} (tag : ids[k]? = some i) (receipt : cs[k]? = some (some name))
    (value : raws[k]? = some raw) (held : current.aliases name.2 ≠ 0)
    (idle : heapView.locked name.2 current = some false) :
    ∃ a s cell, named i cell name ∧ raw = render i a (some cell) ∧ atCell i name s current ∧
      route current name.2 = some (i,name.1) := by
  obtain ⟨a,s,cell,bound,encoded,atEntry,_⟩ := roster.lookup live tag receipt value
  obtain ⟨currentGood,owner⟩ := reachableOwner steps good atEntry.2.2
  have routed : route current name.2 = some (i,name.1) := by simp [route,held,owner]
  obtain ⟨latest,atNow⟩ := currentGood.resolve_idle (c := name) routed idle
  exact ⟨a,latest,cell,bound,encoded,atNow,routed⟩

open MeasureTheory
open scoped ENNReal

/-- The joint physical-history law can record the exact exported nested
    startup alongside a subsequent finite reference experiment. The
    continuation uses the installed typed heap and reopens at its physical
    head; this theorem does not assert native correspondence for the turns. -/
theorem ffi_layout_then_fresh {B : Type} {n : Nat} (p : PackedMeasurement) (v : Value)
    (x : Domain.Carrier p.input.D) (accepted : p.inputSpace.readMember v = .ok x)
    (layout : StartupLayout (p.value.eval x)) {related : Void IO.RealWorld → World Slot → Prop}
    (opens : NativeOpen related) (ids : List I) (normal : ∀ i, (init i).Normalized)
    (leaf : ∀ i ∈ ids, NativeStartupLeaf related named init render eval i) (occurrences : layout.actions = ids.map eval)
    (xs ys : List Sampling.Byte) (w : (Entropy.Stream × Entropy.Stream) → World Slot)
    (nw : (Entropy.Stream × Entropy.Stream) → Void IO.RealWorld)
    (ready : ∀ z ∈ history xs ys, (w z).stream false = z.1 ∧ (w z).head false = xs.length ∧
      related (nw z) (w z) ∧ WellNamed (w z))
    (next : List A → FreshProgram Slot B n) (vs : StartupValues Slot A ids) (log : List B) :
    let later := next (startupPublic ids vs)
    let event := history xs ys ∩ {z | ∃ cs d u raws nu,
      StartupPath init 0 ids (Compact.cursor []) (w z) vs cs d u ∧
      ffiMeasureInvoke p v (nw z) = .ok (layout.result raws) nu ∧ related nu u ∧
      NativeStartupRoster named render ids vs cs raws ∧ later.exec u log}
    MeasurableSet event ∧
      coins event = coins (history xs ys) * ((startupSampler init ids).law vs * later.law log) := by
  let later := next (startupPublic ids vs)
  have eq : (history xs ys ∩ {z | ∃ cs d u raws nu,
      StartupPath init 0 ids (Compact.cursor []) (w z) vs cs d u ∧
      ffiMeasureInvoke p v (nw z) = .ok (layout.result raws) nu ∧ related nu u ∧
      NativeStartupRoster named render ids vs cs raws ∧ later.exec u log}) =
      history xs ys ∩ {z | ∃ cs d u, StartupPath init 0 ids (Compact.cursor []) (w z) vs cs d u ∧ later.exec u log} := by
    ext z
    constructor
    · rintro ⟨hist,cs,d,u,raws,nu,path,call,live,roster,cont⟩
      exact ⟨hist,cs,d,u,path,cont⟩
    · rintro ⟨hist,cs,d,u,path,cont⟩
      obtain ⟨_,_,start,good⟩ := ready z hist
      obtain ⟨raws,nu,call,finish,roster,_,_⟩ :=
        (path.reanchor _ le_rfl).ffi_layout p v x accepted layout opens leaf occurrences start good
      exact ⟨hist,cs,d,u,raws,nu,path,call,finish,roster,cont⟩
  dsimp only
  rw [eq]
  exact startup_then_fresh init ids normal xs ys w (fun z hist => ⟨(ready z hist).1,(ready z hist).2.1⟩) next vs log

end ReferenceModel

#print axioms ReferenceModel.NativeStartupRoster.resolve_alias
#print axioms ReferenceModel.ffi_layout_then_fresh
#print axioms ReferenceModel.StartupPath.ffi_layout
#print axioms StartupLayout.checkedPair
#print axioms StartupLayout.checkedCompose
#print axioms ReferenceModel.StartupPath.native_layout

end OpenDP.Dynamic
