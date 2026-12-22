module

public import OpenDP.Dynamic.ReferenceModel
public import OpenDP.Dynamic.Release
public import OpenDP.Dynamic.ObservationDefinitions
public import OpenDP.Dynamic.Core
public import OpenDP.Dynamic.ReferenceReopen
import all OpenDP.Samplers
import all OpenDP.Dynamic.Release
import all OpenDP.Dynamic.NativeMutex
import all Std.Sync.Mutex
import all Init.System.IO

@[expose] public section

namespace OpenDP.Dynamic.ReferenceModel

set_option warningAsError true

variable {I A : Type} {Slot : I → Type}

/-- The per-read deployment premise. A successful primitive read updates
    the same reference bank and preserves the relation to the whole heap.
    This does not assert a sampler, refill loop, or session-level law. -/
def NativeReads (bank : Bool) (h : Nat) (handle : IO.FS.Handle)
    (related : Void IO.RealWorld → World Slot → Prop) : Prop :=
  ∀ nw w, related nw w → ∀ req : USize, 0 < req.toNat →
    ∃ bytes nu, Entropy.nativeSourceSteps.read handle req nw bytes nu ∧ 0 < bytes.size ∧
      (source bank).read h req w bytes (advance w bank bytes.size) ∧
      related nu (advance w bank bytes.size)

/-- Lift the deployment premise to the exact native refill path. The
    reference refill it realizes can have a different fragmentation than
    the canonical witness used in `refill`. -/
theorem NativeReads.refill {bank h handle} {related : Void IO.RealWorld → World Slot → Prop}
    (reads : NativeReads bank h handle related) (n : Nat) {nw w} (start : related nw w) :
    ∃ bytes nu u, Entropy.RefillPath handle n nw bytes nu ∧
      (source bank).RefillPath h n w bytes u ∧ related nu u := by
  induction n using Nat.strong_induction_on generalizing nw w with
  | ind n ih =>
    by_cases zero : n = 0
    · subst n
      exact ⟨[],nw,w,.done _,.done _,start⟩
    let req := USize.ofNat (min n 1048576)
    have sz : req.toNat = min n 1048576 := Entropy.refillRequest_toNat _
    have pos : 0 < req.toNat := by rw [sz]; exact Nat.lt_min.mpr ⟨Nat.pos_of_ne_zero zero,by decide⟩
    obtain ⟨bytes,v,call,positive,ref,next⟩ := reads nw w start req pos
    have fit : bytes.size ≤ min n 1048576 := by rw [← sz]; exact ref.2.1.1
    obtain ⟨tail,nu,u,native,reference,done⟩ := ih (n-bytes.size) (by omega) next
    exact ⟨_,nu,u,.read call positive fit native,.read ref positive fit reference,done⟩

private theorem fullView_injective : Function.Injective Compact.Sampler.arrayView := by
  intro more other eq
  apply ByteArray.ext
  apply Array.toList_inj.mp
  have map := congrArg (List.map fun b : Sampling.Byte => UInt8.ofNat b.val) eq
  have round : ((fun b : Fin 256 => UInt8.ofFin b) ∘ fun b : UInt8 => b.toFin) = id := by
    funext b
    exact UInt8.toNat_inj.mp rfl
  simpa [Compact.Sampler.arrayView,Compact.Cursor.view,round] using map

open Compact.Sampler in
private theorem SamplerPath.nativeLoop {p : Compact.Sampler A} {bank h handle}
    {related : Void IO.RealWorld → World Slot → Prop} (reads : NativeReads bank h handle related)
    {s c w chunks a d u} (run : SamplerPath p bank h s c w chunks a d u)
    (initial : Compact.Cursor) (cur : p.BufferedState initial)
    (same : cur.val = (s,c)) {nw} (start : related nw w) :
    ∃ r nu, p.bufferedLoop handle initial cur nw = .ok r nu ∧ r.val = (a,d) ∧ related nu u := by
  induction run generalizing cur nw with
  | @done s c w a d step =>
    have hit : p.step cur.val.1 cur.val.2 = .inl (a,d) := by simpa only [same] using step
    rw [bufferedLoop,bufferedStep]
    split
    next r he =>
      cases Sum.inl.inj (he.symm.trans hit)
      exact ⟨_,nw,rfl,rfl,start⟩
    next z he => rw [hit] at he; contradiction
  | @resume s c w t k v more chunks a d u step ref next ih =>
    have hit : p.step cur.val.1 cur.val.2 = .inr (t,k) := by simpa only [same] using step
    let len := max 4096 (k.bytes.extract k.pos k.bytes.size).size
    obtain ⟨bytes,nv,v',native,ref',nextRel⟩ := reads.refill len start
    obtain ⟨eq,world⟩ := refillExact ref
    obtain ⟨eq',world'⟩ := refillExact ref'
    have sameBytes : bytes = arrayView more := eq'.trans eq.symm
    have sameWorld : v' = v := world'.trans world.symm
    rw [sameBytes] at native
    obtain ⟨out,read,view⟩ := refillBytes_ofPath k native
    have sameOut : out.val = k.bytes.extract k.pos k.bytes.size ++ more := by
      apply fullView_injective
      rw [view,arrayView_append]
      simp only [arrayView,Compact.Cursor.view,List.drop_zero,Compact.Cursor.unread_data]
    let after := bufferedNext p initial cur (t,k) hit out
    have sameAfter : after.val = (t,⟨k.bytes.extract k.pos k.bytes.size ++ more,0,Nat.zero_le _⟩) := by
      change (t, (⟨out.val,0,Nat.zero_le _⟩ : Compact.Cursor)) = _
      rw [sameOut]
    obtain ⟨r,nu,call,result,last⟩ := ih after sameAfter (sameWorld ▸ nextRel)
    refine ⟨r,nu,?_,result,last⟩
    rw [bufferedLoop,bufferedStep]
    split
    next r he => rw [hit] at he; contradiction
    next z he =>
      cases Sum.inr.inj (he.symm.trans hit)
      simpa only [ioBind_apply,ioPure_apply,read] using call

/-- A reference path selects the exact result and returned cursor of the
    reviewed native driver, under the per-read deployment premise. -/
theorem SamplerPath.native {p : Compact.Sampler A} {bank h handle}
    {related : Void IO.RealWorld → World Slot → Prop} (reads : NativeReads bank h handle related)
    {c w chunks a d u} (run : SamplerPath p bank h p.initial c w chunks a d u)
    {nw} (start : related nw w) : ∃ nu, p.runBuffered handle c nw = .ok (a,d) nu ∧ related nu u := by
  open Compact.Sampler in
  let cur : p.BufferedState c := ⟨(p.initial,c),⟨[],fun next => next⟩⟩
  obtain ⟨r,nu,call,result,last⟩ := run.nativeLoop reads c cur rfl start
  refine ⟨nu,?_,last⟩
  change ((p.bufferedLoop handle c cur) >>= fun z => pure z.val) nw = _
  simp only [Compact.Sampler.ioBind_apply,call,Compact.Sampler.ioPure_apply,result]

/-- The same correspondence for the `Release` constructor that calls the
    native buffered driver. It preserves the exact returned cursor. -/
theorem SamplerPath.nativeRelease {p : Compact.Sampler A} {bank h handle}
    {related : Void IO.RealWorld → World Slot → Prop} (reads : NativeReads bank h handle related)
    {c w chunks a d u} (run : SamplerPath p bank h p.initial c w chunks a d u)
    {nw} (start : related nw w) :
    ∃ nu, samplerRelease p handle c nw = .ok (a,d) nu ∧ related nu u := by
  obtain ⟨nu,call,last⟩ := run.native reads start
  exact ⟨nu,by simp only [samplerRelease,ioAdapt_apply,call],last⟩

/-- Opening and terminal exception conversion wrap the exact native
    sampler path. The caller can finalize at `nu` for either declared tag. -/
theorem SamplerPath.nativeOutcome {p : Compact.Sampler (Except Error A)} {bank h handle}
    {related : Void IO.RealWorld → World Slot → Prop} (reads : NativeReads bank h handle related)
    {w chunks a d u} (run : SamplerPath p bank h p.initial (Compact.cursor []) w chunks a d u)
    {nw opened} (openCall : Entropy.openSource nw = .ok handle opened) (start : related opened w) :
    ∃ nu, runRelease (samplerRelease p).raiseOutcome nw =
      (match a with | .ok y => .ok y nu | .error e => .error e nu) ∧ related nu u := by
  obtain ⟨nu,call,last⟩ := run.nativeRelease reads start
  refine ⟨nu,?_,last⟩
  rw [runRelease_raiseOutcome,runReleaseOutcome_apply,runRelease_open _ _ _ _ openCall,call]
  cases a <;> rfl

variable [DecidableEq I]

local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- Per-operation deployment correspondence for a particular typed mutex.
    The reference steps record the intermediate held-lock worlds. Neither
    a whole serialized mutation nor a finalizer is a premise. -/
structure NativeCell (i : I) (c : Nat × Nat) (cell : Std.Mutex (Slot i))
    (related : Void IO.RealWorld → World Slot → Prop) : Prop where
  lock : ∀ {nw nu w u}, related nw w → heapSteps.lock c.2 w u →
    nativeHeapSteps.lock cell.mutex nw nu → related nu u
  read : ∀ {nw nu w s got}, related nw w →
    heapSteps.get (⟨(i,c.1),rfl⟩ : Ref Slot (Slot i)) w s w →
    nativeMutexRead cell got nw nu → got = s ∧ related nu w
  write : ∀ {nw nu w u t}, related nw w →
    heapSteps.set (⟨(i,c.1),rfl⟩ : Ref Slot (Slot i)) t w u →
    nativeMutexWrite cell t nw nu → related nu u
  unlock : ∀ {nw nu w u}, related nw w → heapSteps.unlock c.2 w u →
    nativeHeapSteps.unlock cell.mutex nw nu → related nu u

/-- An executable mutex mutation matches the reference's lock/read/write/
    unlock path, including the precise returned world. -/
theorem NativeCell.transition {i c cell related} (sim : NativeCell (Slot := Slot) i c cell related)
    {nw w s} (start : related nw w) (good : WellNamed w) (live : atCell i c s w)
    (f : Slot i → Slot i × A) :
    ∃ nu, mutexTransition cell f nw = .mk (f s).2 nu ∧ related nu (writeCell w i c (f s).1) := by
  obtain ⟨l,r,wr,ul,_⟩ := transitionPath w i c s (f s).1 live (good.disjoint live)
  cases lock : cell.mutex.lock nw with
  | mk tok v =>
    cases tok
    have lv := sim.lock start l lock
    cases read : ST.Ref.get (m := BaseIO) (Std.Mutex.ref cell) v with
    | mk got u =>
      obtain ⟨rval,rv⟩ := sim.read lv r read
      subst got
      cases write : ST.Ref.set (m := BaseIO) (Std.Mutex.ref cell) (f s).1 u with
      | mk tok x =>
        cases tok
        have wv := sim.write rv wr write
        cases unlock : cell.mutex.unlock x with
        | mk tok nu =>
          cases tok
          exact ⟨nu,nativeTransition_eq cell f lock read write unlock,sim.unlock wv ul unlock⟩

/-- A native snapshot observes the exact selected slot without changing
    the reference world. Its native return world is still retained. -/
theorem NativeCell.snapshot {i c cell related} (sim : NativeCell (Slot := Slot) i c cell related)
    {nw w s} (start : related nw w) (live : atCell i c s w) (f : Slot i → A) :
    ∃ nu, mutexSnapshot cell f nw = .mk (f s) nu ∧ related nu w := by
  obtain ⟨l,r,ul,_⟩ := snapshotPath w i c s live
  have restore : setLock (setLock w c.2 true) c.2 false = w := by
    have idle : w.locks[c.2]? = some false := live.2.1
    obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp idle
    have eq : w.locks.setIfInBounds c.2 false = w.locks := by
      apply Array.ext (by simp)
      intro j hj hk
      have hit : (w.locks.setIfInBounds c.2 false)[j]? = w.locks[j]? := by
        by_cases same : c.2 = j
        · subst j; rw [Array.getElem?_setIfInBounds_self_of_lt bound,idle]
        · exact Array.getElem?_setIfInBounds_ne same
      simpa only [Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem hk,Option.some.injEq] using hit
    cases w
    simp only [setLock,Array.setIfInBounds_setIfInBounds] at *
    rw [eq]
  cases lock : cell.mutex.lock nw with
  | mk tok v =>
    cases tok
    have lv := sim.lock start l lock
    cases read : ST.Ref.get (m := BaseIO) (Std.Mutex.ref cell) v with
    | mk got u =>
      obtain ⟨rval,rv⟩ := sim.read lv r read
      subst got
      cases unlock : cell.mutex.unlock u with
      | mk tok nu =>
        cases tok
        exact ⟨nu,nativeSnapshot_eq cell f lock read unlock,restore ▸ sim.unlock rv ul unlock⟩

/-- Present a mutex at the caller's payload type in a heterogeneous heap. -/
abbrev NativeCellAt {S : Type} (i : I) (typed : S = Slot i) (c : Nat × Nat)
    (cell : Std.Mutex S) (related : Void IO.RealWorld → World Slot → Prop) : Prop :=
  NativeCell i c (cast (congrArg Std.Mutex typed) cell) related

theorem NativeCellAt.transition {S : Type} {i : I} {typed : S = Slot i} {c cell related}
    (sim : NativeCellAt i typed c cell related) {nw w s} (start : related nw w)
    (good : WellNamed w) (live : atCell i c (cast typed s) w) (f : S → S × A) :
    ∃ nu, mutexTransition cell f nw = .mk (f s).2 nu ∧ related nu (writeCell w i c (cast typed (f s).1)) := by
  cases typed
  exact NativeCell.transition sim start good live f

theorem NativeCellAt.snapshot {S : Type} {i : I} {typed : S = Slot i} {c cell related}
    (sim : NativeCellAt i typed c cell related) {nw w s} (start : related nw w)
    (live : atCell i c (cast typed s) w) (f : S → A) :
    ∃ nu, mutexSnapshot cell f nw = .mk (f s) nu ∧ related nu w := by
  cases typed
  exact NativeCell.snapshot sim start live f

/-- Deployment correspondence for the two allocations made by a typed
    startup. The lock allocation also publishes the initial logical owner
    name; this does not model physical lifetime or client-side retain. -/
structure NativeAllocation (related : Void IO.RealWorld → World Slot → Prop)
    (named : ∀ i, Std.Mutex (Slot i) → Nat × Nat → Prop) : Prop where
  ref : ∀ (i : I) (s : Slot i) {nw nu w r}, related nw w →
    nativeHeapSteps.mkRef s nw r nu → related nu (allocRef w i s)
  lock : ∀ (i : I) (s : Slot i) {nw nv nu w cell}, related nw w →
    related nv (allocRef w i s) → NativeMutexAllocation s cell nw nv nu →
    named i cell (newCell w i s).1 ∧ related nu (newCell w i s).2

/-- Bind the very mutex returned by `Std.Mutex.new` to the fresh reference
    receipt and initialized slot; no unrelated native cell can substitute. -/
theorem NativeAllocation.startup {related : Void IO.RealWorld → World Slot → Prop} {named}
    (sim : NativeAllocation related named) (i : I) (s : Slot i) {nw w} (start : related nw w) :
    ∃ cell nu, Std.Mutex.new s nw = .mk cell nu ∧ named i cell (newCell w i s).1 ∧
      related nu (newCell w i s).2 := by
  cases call : Std.Mutex.new s nw with
  | mk cell nu =>
    obtain ⟨nv,path⟩ := nativeMutexNew_path s call
    exact ⟨cell,nu,rfl,sim.lock i s start (sim.ref i s start path.1) path⟩

/-- Opening the native bank returns a handle for its current head and
    relates the actual open world to the unchanged reference world. -/
def NativeOpen (related : Void IO.RealWorld → World Slot → Prop) : Prop :=
  ∀ nw w, related nw w → ∃ handle nu, Entropy.openSource nw = .ok handle nu ∧ related nu w ∧
    NativeReads false (w.head false) handle related

/-- A reference buffered path refines the exact exported submission for
    a sampler-backed declared-outcome evaluator. The privacy map charged is
    the one on the actual submitted value, even when the ABI result is an
    error. Native correspondence uses only the named primitive premises. -/
theorem ffi_admittedPath (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    {R C : Type} (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (name : Nat × Nat)
    (p : PackedMeasurement) (hk : p.input = o.input.kind)
    (compatible : let m : o.input.kind.Meas Value := hk ▸ p.value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (slot : BudgetSlot (R × List o.ChildMap)) (idle : slot.busy = false)
    (cost : C) (next : R)
    (prepared : prepare (show o.input.kind.Meas Value from hk ▸ p.value).map = .ok cost)
    (admitted : charge slot.budget.1 cost = some next)
    (sampler : Compact.Sampler (Except Error Value))
    (eval : (show o.input.kind.Meas Value from hk ▸ p.value).eval x = (samplerRelease sampler).raiseOutcome)
    {i : I} (typed : BudgetSlot (R × List o.ChildMap) = Slot i)
    {related : Void IO.RealWorld → World Slot → Prop}
    (heap : NativeCellAt i typed name state related) (opens : NativeOpen related)
    {nw w} (start : related nw w) (good : WellNamed w) (live : atCell i name (cast typed slot) w)
    {h chunks a d drawn} (path : SamplerPath sampler false h sampler.initial (Compact.cursor []) w chunks a d drawn) :
    let m : o.input.kind.Meas Value := hk ▸ p.value
    let out := ffiQueryableEval (.queryable (o.bindState x hx prepare charge state)) p nw
    let closed : BudgetSlot (R × List o.ChildMap) := ⟨slot.generation+1,false,(next,m.map::slot.budget.2)⟩
    let final := writeCell drawn i name (cast typed closed)
    related (resultWorld out) final ∧ resultTag out = a.mapError Error.code ∧
      atCell i name (cast typed closed) final ∧
      WellNamed final ∧ Relation.ReflTransGen Boundary w final ∧ final.aliases = w.aliases ∧
      final.owner = w.owner ∧ final.stream = w.stream ∧
      final.head = drawn.head ∧
      ∀ j cell value, cell.2 ≠ name.2 → atCell j cell value w → atCell j cell value final := by
  let m : o.input.kind.Meas Value := hk ▸ p.value
  let budget := (next,m.map::slot.budget.2)
  let charged : BudgetSlot (R × List o.ChildMap) := ⟨slot.generation+1,true,budget⟩
  let reserved := writeCell w i name (cast typed charged)
  have chargeEq : recordBudgetCharge charge slot.budget (cost,m.map) = some budget := by
    simp [recordBudgetCharge,admitted,budget]
  have commit : commitBudgetSlot slot slot.generation budget = (charged,some (slot.generation+1)) := by
    simp [commitBudgetSlot,idle,charged]
  obtain ⟨snap,snapshot,atSnap⟩ := NativeCellAt.snapshot heap start live id
  obtain ⟨nw',write,atReserve⟩ := NativeCellAt.transition heap atSnap good live (fun s => commitBudgetSlot s slot.generation budget)
  rw [commit] at write atReserve
  have reserve : o.reserve prepare charge state m.map nw = .ok
      (some (mutexTransition state (fun s => (finishBudgetSlot s (slot.generation+1),())))) nw' := by
    rw [o.reserve_apply,prepared]
    simp only
    rw [reserveBudgetQuery_apply,snapshot]
    simp [BudgetSlot.ready,idle,chargeEq,write]
  obtain ⟨handle,opened,openCall,atOpen,reads⟩ := opens nw' reserved atReserve
  let n := drawn.head false - w.head false
  let returnedWorld := advance reserved false n
  have original : drawn = advance w false n := path.end_eq
  have replayed : SamplerPath sampler false (w.head false) sampler.initial (Compact.cursor [])
      reserved chunks a d returnedWorld := ((path.reanchor (w.head false) le_rfl).replay (Other := Slot)).2
        reserved le_rfl rfl
  obtain ⟨returned,call,atDrawn⟩ := replayed.nativeOutcome reads openCall atOpen
  have goodDrawn : WellNamed returnedWorld := (Boundary.write live (cast typed charged)).preserves good
  have reserveFrame := transitionPath w i name _ (cast typed charged) live (good.disjoint live)
  have liveDrawn : atCell i name (cast typed charged) returnedWorld := reserveFrame.2.2.2.2.1
  obtain ⟨last,finish,atLast⟩ := NativeCellAt.transition heap atDrawn goodDrawn liveDrawn
    (fun s => (finishBudgetSlot s (slot.generation+1),()))
  let closed : BudgetSlot (R × List o.ChildMap) := ⟨slot.generation+1,false,budget⟩
  have finishEq : finishBudgetSlot charged (slot.generation+1) = closed := by simp [finishBudgetSlot,charged,closed]
  rw [finishEq] at atLast
  have finalEq : writeCell returnedWorld i name (cast typed closed) = writeCell drawn i name (cast typed closed) := by
    rw [original]
    simp [returnedWorld,reserved,writeCell,setLock,setRef,advance,Function.update_self,
      Array.setIfInBounds_setIfInBounds]
  rw [finalEq] at atLast
  have finalFrame := transitionPath returnedWorld i name _ (cast typed closed) liveDrawn (goodDrawn.disjoint liveDrawn)
  have steps := ((Relation.ReflTransGen.single (.write live (cast typed charged))).trans replayed.boundaries).tail
    (Boundary.write liveDrawn (cast typed closed))
  have sub : (o.bindState x hx prepare charge state).submit p nw =
      (match a with | .ok y => .ok y last | .error e => .error e last) := by
    rw [o.submit_apply x hx prepare charge state p hk nw,compatible]
    rw [reserve]
    have run : runRelease (m.eval x) nw' =
        (match a with | .ok y => .ok y returned | .error e => .error e returned) := by
      rw [show m.eval x = _ from eval]
      cases a <;> exact call
    cases a <;> simp_all
  have adapt := observeAdapt Error.code ((o.bindState x hx prepare charge state).submit p) nw
  rw [sub] at adapt
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,rfl,?_⟩
  · rw [ffiQueryableEval_bound]
    have eq := congrArg Prod.fst adapt
    dsimp only at eq
    rw [eq]
    cases a <;> exact atLast
  · rw [ffiQueryableEval_bound]
    refine (congrArg Prod.snd adapt).trans ?_
    cases a <;> rfl
  · rw [← finalEq]; exact finalFrame.2.2.2.2.1
  · rw [← finalEq]; exact (Boundary.write liveDrawn (cast typed closed)).preserves goodDrawn
  · rw [← finalEq]; exact steps
  · rw [original]; rfl
  · rw [original]; rfl
  · rw [original]; rfl
  · intro j cell value apart prior
    rw [← finalEq]
    exact finalFrame.2.2.2.2.2.2.2.2 j cell value apart (reserveFrame.2.2.2.2.2.2.2.2 j cell value apart prior)

open MeasureTheory in
/-- An admitted observation and its exact post-finalization world occur
    with the sampler's point mass on any ready physical history. Glue a
    continuation using the actual native return world and the exact
    finalized reference slot, even on declared errors. -/
theorem ffi_admittedContinue (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    {R C : Type} (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (name : Nat × Nat)
    (p : PackedMeasurement) (hk : p.input = o.input.kind)
    (compatible : let m : o.input.kind.Meas Value := hk ▸ p.value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (slot : BudgetSlot (R × List o.ChildMap)) (idle : slot.busy = false) (cost : C) (next : R)
    (prepared : prepare (show o.input.kind.Meas Value from hk ▸ p.value).map = .ok cost)
    (admitted : charge slot.budget.1 cost = some next)
    (sampler : Compact.Sampler (Except Error Value)) (normal : sampler.Normalized)
    (eval : (show o.input.kind.Meas Value from hk ▸ p.value).eval x = (samplerRelease sampler).raiseOutcome)
    {i : I} (typed : BudgetSlot (R × List o.ChildMap) = Slot i)
    {related : Void IO.RealWorld → World Slot → Prop}
    (heap : NativeCellAt i typed name state related) (opens : NativeOpen related)
    (xs ys : List Sampling.Byte) (w : (Entropy.Stream × Entropy.Stream) → World Slot)
    (nw : (Entropy.Stream × Entropy.Stream) → Void IO.RealWorld)
    (ready : ∀ z ∈ history xs ys, (w z).stream false = z.1 ∧ (w z).head false = xs.length ∧
      related (nw z) (w z) ∧ WellNamed (w z) ∧ atCell i name (cast typed slot) (w z))
    (a : Except Error Value)
    (cont : (Entropy.Stream × Entropy.Stream) → Void IO.RealWorld → World Slot → Prop)
    (laterMass : ENNReal)
    (after : ∀ bs, Fetches sampler bs a →
      let closed : BudgetSlot (R × List o.ChildMap) := ⟨slot.generation+1,false,(next,(show o.input.kind.Meas Value from hk ▸ p.value).map::slot.budget.2)⟩
      let u := fun z => writeCell (advance (w z) false bs.length) i name (cast typed closed)
      let abi := fun z => ffiQueryableEval (.queryable (o.bindState x hx prepare charge state)) p (nw z)
      (∀ z ∈ FetchPart xs ys bs, (u z).stream false = z.1 ∧ (u z).head false = (xs ++ bs).length ∧
        related (resultWorld (abi z)) (u z) ∧ resultTag (abi z) = a.mapError Error.code ∧
        atCell i name (cast typed closed) (u z) ∧ WellNamed (u z) ∧
        Relation.ReflTransGen Boundary (w z) (u z)) →
      let event := FetchPart xs ys bs ∩ {z | cont z (resultWorld (abi z)) (u z)}
      MeasurableSet event ∧ coins event = coins (FetchPart xs ys bs) * laterMass) :
    let m : o.input.kind.Meas Value := hk ▸ p.value
    let closed : BudgetSlot (R × List o.ChildMap) := ⟨slot.generation+1,false,(next,m.map::slot.budget.2)⟩
    let out z := ffiQueryableEval (.queryable (o.bindState x hx prepare charge state)) p (nw z)
    let event := history xs ys ∩ {z | ∃ chunks d u,
      SamplerPath sampler false 0 sampler.initial (Compact.cursor []) (w z) chunks a d u ∧
      related (resultWorld (out z)) (writeCell u i name (cast typed closed)) ∧ resultTag (out z) = a.mapError Error.code ∧
      cont z (resultWorld (out z)) (writeCell u i name (cast typed closed))}
    MeasurableSet event ∧ coins event = (coins (history xs ys) * sampler.law a) * laterMass := by
  dsimp only
  have readyEntropy : ∀ z ∈ history xs ys, (w z).stream false = z.1 ∧ (w z).head false = xs.length :=
    fun z h => ⟨(ready z h).1,(ready z h).2.1⟩
  let closed : BudgetSlot (R × List o.ChildMap) := ⟨slot.generation+1,false,(next,(show o.input.kind.Meas Value from hk ▸ p.value).map::slot.budget.2)⟩
  let carry := fun (_ : Except Error Value) (u : World Slot) => writeCell u i name (cast typed closed)
  let resumeAt := fun z u => cont z (resultWorld (ffiQueryableEval (.queryable (o.bindState x hx prepare charge state)) p (nw z))) u
  rw [show history xs ys ∩ {z | ∃ chunks d u,
      SamplerPath sampler false 0 sampler.initial (Compact.cursor []) (w z) chunks a d u ∧ _} =
      history xs ys ∩ {z | ∃ chunks d u, SamplerPath sampler false 0 sampler.initial (Compact.cursor []) (w z) chunks a d u ∧
        resumeAt z (carry a u)} by
    ext z
    constructor
    · rintro ⟨past,chunks,d,u,path,_,_,resume⟩; exact ⟨past,chunks,d,u,path,resume⟩
    · rintro ⟨past,chunks,d,u,path,resume⟩
      obtain ⟨_,_,start,good,live⟩ := ready z past
      have hit := ffi_admittedPath o x hx prepare charge state name p hk compatible slot idle cost next
        prepared admitted sampler eval typed heap opens start good live path
      exact ⟨past,chunks,d,u,path,hit.1,hit.2.1,resume⟩]
  exact fresh_continue sampler normal xs ys w readyEntropy carry (fun _ _ => rfl) (fun _ _ => rfl)
    a resumeAt laterMass (fun bs fetch entropyReady => after bs fetch (fun z here => by
      obtain ⟨st,hd,start,good,live⟩ := ready z (mem_fetchPart.mp here).1
      obtain ⟨_,_,path⟩ := fetch.replay (w z) (by rw [st,hd]; exact (mem_fetchPart.mp here).2)
      have hit := ffi_admittedPath o x hx prepare charge state name p hk compatible slot idle cost next
        prepared admitted sampler eval typed heap opens start good live path
      obtain ⟨related,tag,live,well,steps,_⟩ := hit
      exact ⟨(entropyReady z here).1,(entropyReady z here).2,related,tag,live,well,steps⟩))

/-- An unaffordable checked request returns its actual ABI denial without
    opening either source or changing the reference world. -/
theorem ffi_denied (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    {R C : Type} (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (name : Nat × Nat)
    (p : PackedMeasurement) (hk : p.input = o.input.kind)
    (compatible : let m : o.input.kind.Meas Value := hk ▸ p.value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (slot : BudgetSlot (R × List o.ChildMap)) (cost : C)
    (prepared : prepare (show o.input.kind.Meas Value from hk ▸ p.value).map = .ok cost)
    (denied : charge slot.budget.1 cost = none)
    {i : I} (typed : BudgetSlot (R × List o.ChildMap) = Slot i)
    {related : Void IO.RealWorld → World Slot → Prop}
    (heap : NativeCellAt i typed name state related) {nw w} (start : related nw w) (live : atCell i name (cast typed slot) w) :
    ∃ nu, ffiQueryableEval (.queryable (o.bindState x hx prepare charge state)) p nw =
      .error Error.failedFunction.code nu ∧ related nu w := by
  let m : o.input.kind.Meas Value := hk ▸ p.value
  obtain ⟨nu,snapshot,atSnap⟩ := NativeCellAt.snapshot heap start live id
  have reserve : o.reserve prepare charge state m.map nw = .ok none nu := by
    rw [o.reserve_apply,prepared]
    simp only
    rw [reserveBudgetQuery_apply,snapshot]
    cases h : slot.busy <;> simp [BudgetSlot.ready,h,recordBudgetCharge,denied]
  have call : (o.bindState x hx prepare charge state).submit p nw = .error .failedFunction nu := by
    rw [o.submit_apply x hx prepare charge state p hk,compatible,reserve]
  refine ⟨nu,?_,atSnap⟩
  rw [ffiQueryableEval_bound]
  exact (adapt_submission_iff _ _ _ none).mpr call

/-- Covered reporting uses the same retained ledger without advancing
    either source or changing reference alias state. -/
theorem ffi_report (o : PackedOdometer)
    (radius : Metric.Distance o.input.kind.M) (x : Domain.Carrier o.input.kind.D)
    (hx : Domain.member o.input.domain x) {R : Type} (charge : R → PrivacyGuarantee → Option R)
    (cell : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (name : Nat × Nat)
    (slot : BudgetSlot (R × List o.ChildMap))
    (distance : Value) (raw : o.input.kind.distance.denote) (hd : distance.readDistance o.input.kind = .ok raw)
    (covered : o.input.covers (cast o.input.kind.distance_eq.symm raw) radius = true)
    {i : I} (typed : BudgetSlot (R × List o.ChildMap) = Slot i)
    {related : Void IO.RealWorld → World Slot → Prop}
    (heap : NativeCellAt i typed name cell related) {nw w} (start : related nw w) (live : atCell i name (cast typed slot) w) :
    ∃ nu, ffiOdometerPrivacyLoss (.queryable (o.bindFilterState radius x hx charge cell)) distance nw =
      EIO.ofExcept (((reportBudgetLedger slot.budget.2 (· (cast o.input.kind.distance_eq.symm raw))).map
        Value.realizedLoss).mapError Error.code) nu ∧ related nu w := by
  obtain ⟨nu,snapshot,atSnap⟩ := NativeCellAt.snapshot heap start live (fun s => s.budget.2)
  exact ⟨nu,by rw [o.ffiFilterReport_snapshot radius x hx charge cell distance raw hd covered nw,snapshot],atSnap⟩

#print axioms NativeAllocation.startup
#print axioms ffi_report
#print axioms ffi_denied
#print axioms ffi_admittedContinue
#print axioms ffi_admittedPath
#print axioms NativeCell.snapshot
#print axioms NativeCell.transition
#print axioms SamplerPath.nativeOutcome
#print axioms NativeReads.refill
#print axioms SamplerPath.native

end OpenDP.Dynamic.ReferenceModel
