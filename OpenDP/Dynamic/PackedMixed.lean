module

public import OpenDP.Dynamic.PackedInteraction
public import OpenDP.Dynamic.FilterRosterCaps
public meta import Mathlib.Tactic.Ring
import all Init.System.IO
import all OpenDP.Dynamic.FixedTranscript

@[expose] public section

open MeasureTheory

namespace OpenDP.Dynamic

set_option warningAsError true

local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- Here the list observation is the two-position flat list, not a pair
    alias. The proof uses the same binary release and budget product. -/
def binaryResult (list : Bool) (a b : Value) : Value :=
  if list then .list #[a,b] else a.pair b

private theorem release_binary (p q : Release Value) (f : Value → Value → T) (out : T → Value) :
    (do let a ← (do let a ← p; let b ← q; pure (f a b) : Release T); pure (out a) : Release Value) =
      (do let a ← p; let b ← q; pure (out (f a b))) := by
  funext h c w
  simp only [releaseBind_apply]
  cases p h c w with
  | error => rfl
  | ok a v =>
    obtain ⟨a,c'⟩ := a
    dsimp only
    cases q h c' v with
    | error => rfl
    | ok b u =>
      obtain ⟨b,c''⟩ := b
      dsimp only
      rw [releasePure_apply]

private theorem cast_eval {k j l : SpaceKey} (a : k = j) (b : j = l)
    (p : k.Meas Value) (x : Domain.Carrier l.D) : (a.trans b ▸ p : l.Meas Value).eval x =
      (a ▸ p : j.Meas Value).eval (b.symm ▸ x) := by
  cases a; cases b; rfl

private theorem cast_map {k j l : SpaceKey} (a : k = j) (b : j = l)
    (p : k.Meas Value) (d : Metric.Distance l.M) : (a.trans b ▸ p : l.Meas Value).map d =
      (a ▸ p : j.Meas Value).map (b.symm ▸ d) := by
  cases a; cases b; rfl

/-- Specialize the ordered traversal to two operands, but select the
    same input space and same positional observation for both layouts. -/
private theorem binary_execution (p q r : PackedMeasurement) (s : SpaceKey)
    (hp : p.input = s) (hq : q.input = s) (list : Bool)
    (made : (if list then PackedMeasurement.compose [p,q] else p.pair q) = .ok r) :
    ∃ key : r.input = s,
      let f : s.Meas Value := hp ▸ p.value
      let g : s.Meas Value := hq ▸ q.value
      let m : s.Meas Value := key ▸ r.value
      (∀ x, m.eval x = (do
        let a ← f.eval x
        let b ← g.eval x
        pure (binaryResult list a b))) ∧
      ∀ d, m.map d = (do let a ← f.map d; let b ← g.map d; pure (a.product b)) := by
  cases list
  · simp only [Bool.false_eq_true,ite_false] at made
    obtain ⟨pq,key,eval,map⟩ := p.pair_execution q r made
    refine ⟨key.trans hq,?_,?_⟩
    · intro x
      rw [cast_eval key hq,eval]
      change (do
        let z ← (do
          let a ← (pq ▸ p.value : q.input.Meas Value).eval (hq.symm ▸ x)
          let b ← q.value.eval (hq.symm ▸ x)
          pure (a,b) : Release (Value × Value))
        pure (z.1.pair z.2)) = _
      rw [← cast_eval pq hq,← eval_rekey hq]
      exact release_binary ((hp ▸ p.value : s.Meas Value).eval x) ((hq ▸ q.value : s.Meas Value).eval x)
        Prod.mk (fun z => z.1.pair z.2)
    · intro d
      rw [cast_map key hq,map]
      rw [← cast_map pq hq,← cast_map (Eq.refl q.input) hq]
  · simp only [ite_true] at made
    obtain ⟨ms,key,ordered,eval,map⟩ := p.compose_execution [q] r made
    cases ordered with
    | cons first more =>
      cases more with
      | cons second tail =>
        cases tail
        obtain ⟨pp,rfl⟩ := first
        obtain ⟨qp,rfl⟩ := second
        refine ⟨key.trans hp,?_,?_⟩
        · intro x
          rw [cast_eval key hp,eval]
          change (do
            let z ← (do
              let a ← (pp ▸ p.value : p.input.Meas Value).eval (hp.symm ▸ x)
              let b ← (qp ▸ q.value : p.input.Meas Value).eval (hp.symm ▸ x)
              pure [a,b] : Release (List Value))
            pure (.list z.toArray) : Release Value) = _
          rw [← cast_eval pp hp,← cast_eval qp hp]
          exact release_binary ((hp ▸ p.value : s.Meas Value).eval x) ((hq ▸ q.value : s.Meas Value).eval x)
            (fun a b => [a,b]) (fun z => .list z.toArray)
        · intro d
          rw [cast_map key hp,map]
          change (do
            let a ← (pp ▸ p.value : p.input.Meas Value).map (hp.symm ▸ d)
            let b ← (qp ▸ q.value : p.input.Meas Value).map (hp.symm ▸ d)
            pure (a.product b) : Except Error PrivacyGuarantee) = _
          rw [← cast_map pp hp,← cast_map qp hp]

/-- Actual shared-cursor initialization of a mixed binary result. This
    is a single native invocation, not two calls to `ffiMeasureInvoke`.
    The ordinary result occupies the first position. The second position
    captures the newly allocated fixed-budget cell on the same input. -/
theorem PackedMeasurement.mixed_fixed_init {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (p r : PackedMeasurement) (pk : p.input = o.input.kind) (slots : List (Rat × Rat)) (checked)
    (list : Bool) (made : (if list then PackedMeasurement.compose [p,(fixedDPStart o d slots checked).packed]
      else p.pair (fixedDPStart o d slots checked).packed) = .ok r) :
    ∃ key : r.input = o.input.kind,
      let first : o.input.kind.Meas Value := pk ▸ p.value
      let m : o.input.kind.Meas Value := key ▸ r.value
      (∀ (x : ValidInput o.input.domain) h c w, m.eval x.val h c w =
        match first.eval x.val h c w with
        | .error e u => .error e u
        | .ok (a,c') u => match Std.Mutex.new (BudgetSlot.initial slots) u with
          | .mk cell z => .ok (binaryResult list a (.queryable (bindBudgetState o.input d fixedDPCharge x.val x.property cell)),c') z) ∧
      ∀ e, m.map e = (do
        let a ← first.map e
        let b ← (fixedDPStart o d slots checked).publicMap e
        pure (a.product b)) := by
  let start := fixedDPStart o d slots checked
  obtain ⟨key,eval,map⟩ := binary_execution p start.packed r o.input.kind pk start.key list made
  refine ⟨key,?_,map⟩
  intro x h c w
  rw [eval,releaseBind_apply]
  cases he : (pk ▸ p.value : o.input.kind.Meas Value).eval x.val h c w with
  | error e u => rfl
  | ok ac u =>
    obtain ⟨a,c'⟩ := ac
    dsimp only
    rw [releaseBind_apply]
    obtain ⟨_,allocated⟩ := packBudgetComposition_eval_allocated o.input d slots fixedDPCharge
      (fixedApproxDPMap (fun e => o.input.covers e d) slots) x.val x.property h c' u
    change (start.key ▸ start.packed.value : o.input.kind.Meas Value).eval x.val h c' u = _ at allocated
    rw [allocated]
    cases Std.Mutex.new (BudgetSlot.initial slots) u
    exact releasePure_apply _ _ _ _

private theorem binaryResult_first {a a' : Value} {q q' : PackedQueryable} {list : Bool}
    (eq : binaryResult list a (.queryable q) = binaryResult list a' (.queryable q')) : a = a' := by
  cases list
  · have left (b : Value) (c : PackedQueryable) : (binaryResult false b (.queryable c)).first = some b := by
      cases b <;> rfl
    simpa only [left,Option.some.injEq] using congrArg Value.first eq
  · injection eq with arr
    have h := congrArg (fun xs : Array Value => xs[0]?) arr
    change some a = some a' at h
    exact Option.some.inj h

/-- In this observation the ordinary answer is seen at initialization,
    not only if the client makes a subsequent query. The child is
    identified by its registered position, not its raw object identity. -/
noncomputable def mixedFixedReleaseLaw (r : PackedMeasurement) (v : Value) (s : Entropy.Session)
    (list : Bool) : Law Value := fun a =>
  Entropy.iid {ω | ∃ u q, ffiMeasureInvoke r v (s.before ω) = .ok (binaryResult list a (.queryable q)) u}

/-- The raw startup kernel is exactly a draw of the ordinary operand,
    followed by deterministic initialization of a fresh binding. The
    allocation comes after the draw in the *same* entropy session. -/
theorem mixedFixedReleaseLaw_eq {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (release : SerialRequest o (· d)) (r : PackedMeasurement) (slots : List (Rat × Rat)) (checked) (list : Bool)
    (made : (if list then PackedMeasurement.compose [release.packed,(fixedDPStart o d slots checked).packed]
      else release.packed.pair (fixedDPStart o d slots checked).packed) = .ok r) :
    ∃ key : r.input = o.input.kind,
    ∀ (x : ValidInput o.input.domain) v (s : Entropy.Session),
      r.inputSpace.readMember v = .ok (show Domain.Carrier r.input.D from key.symm ▸ x.val) →
      (∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω)) →
      mixedFixedReleaseLaw r v s list = (release.sampler x).law ∧
      (∀ᵐ ω ∂Entropy.iid, ∃ a u cell,
        ffiMeasureInvoke r v (s.before ω) =
          .ok (binaryResult list a (.queryable (bindBudgetState o.input d fixedDPCharge x.val x.property cell))) u ∧
        ∃ c z, (release.key ▸ release.packed.value : o.input.kind.Meas Value).eval
            x.val (s.handle ω) (Compact.cursor []) (s.after ω) = .ok (a,c) z ∧
          Std.Mutex.new (BudgetSlot.initial slots) z = .mk cell u) := by
  obtain ⟨key,initialized,_⟩ := release.packed.mixed_fixed_init r release.key slots checked list made
  refine ⟨key,?_⟩
  intro x v s decoded source
  let action := (release.key ▸ release.packed.value : o.input.kind.Meas Value).eval x.val
  obtain ⟨terminates,law⟩ := runRelease_law (release.refines.eval x.val) (release.normalized x) s source
  have completed : ∀ᵐ ω ∂Entropy.iid, ∃ a u cell,
      ffiMeasureInvoke r v (s.before ω) =
        .ok (binaryResult list a (.queryable (bindBudgetState o.input d fixedDPCharge x.val x.property cell))) u ∧
      ∃ c z, action (s.handle ω) (Compact.cursor []) (s.after ω) = .ok (a,c) z ∧
        Std.Mutex.new (BudgetSlot.initial slots) z = .mk cell u := by
    filter_upwards [source,terminates] with ω hs ⟨a,z,draw⟩
    change runRelease action (s.before ω) = .ok a z at draw
    rw [runRelease_open _ _ _ _ hs.1] at draw
    cases he : action (s.handle ω) (Compact.cursor []) (s.after ω) with
    | error e u => rw [he] at draw; contradiction
    | ok out u =>
      obtain ⟨b,c⟩ := out
      rw [he] at draw
      change EST.Out.ok b u = .ok a z at draw
      cases draw
      cases ha : Std.Mutex.new (BudgetSlot.initial slots) z with
      | mk cell t =>
        refine ⟨a,t,cell,?_,c,z,rfl,ha⟩
        apply (ffiMeasureInvoke_ok r v _ decoded _ _ _).mpr
        rw [← eval_rekey key,runRelease_open _ _ _ _ hs.1,initialized]
        dsimp only [action] at he
        rw [he]
        dsimp only
        rw [ha]
  refine ⟨?_,completed⟩
  funext a
  change Entropy.iid _ = _
  refine (measure_congr ?_).trans (law a)
  filter_upwards [source,completed] with ω hs ⟨b,u,cell,result,c,z,draw,_⟩
  change (∃ w q, ffiMeasureInvoke r v (s.before ω) = .ok (binaryResult list a (.queryable q)) w) ↔
    ∃ t, runRelease action (s.before ω) = .ok a t
  rw [result,runRelease_open _ _ _ _ hs.1,draw]
  constructor
  · rintro ⟨w,q,eq⟩
    have same := binaryResult_first (congrArg (fun t : EST.Out UInt64 IO.RealWorld Value => match t with
      | .ok v _ => v | .error _ _ => a) eq)
    subst a
    exact ⟨z,rfl⟩
  · rintro ⟨t,eq⟩
    change EST.Out.ok b z = .ok a t at eq
    cases eq
    exact ⟨u,_,rfl⟩

/-- Conditional serial experiments following the mixed release. The
    allocation field connects calls to the actual returned cell and world;
    it does not assert independence of answers or any kernel equality. -/
structure MixedFixedRuntime {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (release : SerialRequest o (· d)) (slots : List (Rat × Rat)) where
  entropy : ValidInput o.input.domain → Entropy.Session
  source : ∀ x, ∀ᵐ ω ∂Entropy.iid, let s := entropy x
    Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω)
  child : Value → FixedBudgetRuntime o d fixedDPCharge
  allocated : ∀ x ω a c z,
    let s := entropy x
    (release.key ▸ release.packed.value : o.input.kind.Meas Value).eval x.val (s.handle ω)
      (Compact.cursor []) (s.after ω) = .ok (a,c) z →
    ∃ u, Std.Mutex.new (BudgetSlot.initial slots) z = .mk ((child a).cell x) u ∧
      ((child a).mutex x).atState (BudgetSlot.initial slots) u

noncomputable def MixedFixedRuntime.view {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {release : SerialRequest o (· d)} {slots : List (Rat × Rat)} (run : MixedFixedRuntime release slots)
    (r : PackedMeasurement) (list : Bool) (x : ValidInput o.input.domain) (v : Value)
    (analyst : Value → Analyst (SerialRequest o (· d)) (Option Value)) (n : Nat) :
    Law (Value × History (SerialRequest o (· d)) (Option Value)) :=
  (mixedFixedReleaseLaw r v (run.entropy x) list).bind fun a =>
    ((run.child a).protocol slots |>.view x (analyst a) n).push (a, ·)

/-- The mixed view starts with the ordinary draw, not with a query to
    a synthetic handle. The remainder is the fixed allocation protocol,
    run on the same input with an analyst selected by that first answer. -/
theorem MixedFixedRuntime.view_eq {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {release : SerialRequest o (· d)} {slots : List (Rat × Rat)} (run : MixedFixedRuntime release slots)
    (r : PackedMeasurement) (checked) (list : Bool)
    (made : (if list then PackedMeasurement.compose [release.packed,(fixedDPStart o d slots checked).packed]
      else release.packed.pair (fixedDPStart o d slots checked).packed) = .ok r) :
    ∃ key : r.input = o.input.kind,
    ∀ (x : ValidInput o.input.domain) v (analyst : Value → Analyst (SerialRequest o (· d)) (Option Value)) (n : Nat),
      r.inputSpace.readMember v = .ok (show Domain.Carrier r.input.D from key.symm ▸ x.val) →
      run.view r list x v analyst n = Law.bind (release.sampler x).law (fun a =>
        (((BudgetChildMode.fixed slots fixedDPCharge).protocol id).view x (analyst a) n).push (a, ·)) := by
  obtain ⟨key,startup⟩ := mixedFixedReleaseLaw_eq release r slots checked list made
  refine ⟨key,?_⟩
  intro x v analyst n decoded
  unfold view
  rw [(startup x v (run.entropy x) decoded (run.source x)).1]
  congr 1
  funext a
  exact congrArg (fun law => Law.push law (a, ·)) ((run.child a).view_eq slots x (analyst a) n)

/-- Startup answers are visible even at a zero-query horizon. -/
theorem MixedFixedRuntime.view_zero {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {release : SerialRequest o (· d)} {slots : List (Rat × Rat)} (run : MixedFixedRuntime release slots)
    (r : PackedMeasurement) (list : Bool) (x : ValidInput o.input.domain) (v : Value)
    (analyst : Value → Analyst (SerialRequest o (· d)) (Option Value)) :
    run.view r list x v analyst 0 = (mixedFixedReleaseLaw r v (run.entropy x) list).push (·, []) := by
  unfold view
  rw [← Law.bind_dirac]
  congr 1
  funext a
  change ((Law.dirac (0,slots)).bind fun _ => Law.dirac ([] : History (SerialRequest o (· d)) (Option Value))).push
    (a, ·) = Law.dirac (a,[])
  rw [Law.dirac_bind,Law.dirac_push]

private theorem product_approxDP (g h : PrivacyGuarantee) :
    (g.product h).forward.approxDP = (g.forward.product h.forward).approxDP ∧
    (g.product h).reverse.approxDP = (g.reverse.product h.reverse).approxDP := by
  unfold PrivacyGuarantee.product PrivacyGuarantee.withPureZCDP
  split <;> split <;> exact ⟨rfl,rfl⟩

/-- Directional approximate-DP projections of the actual product map.
    Covers a pair or a flat list of two positions, with a certified one-shot
    answer and a fixed approximate-DP handle. Later child requests can adapt
    to the ordinary answer. No claim is made about any other representation
    that the product map might return. -/
theorem MixedFixedRuntime.approxDP {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {release : SerialRequest o (· d)} {slots : List (Rat × Rat)} (run : MixedFixedRuntime release slots)
    (r : PackedMeasurement) (checked) (list : Bool)
    (made : (if list then PackedMeasurement.compose [release.packed,(fixedDPStart o d slots checked).packed]
      else release.packed.pair (fixedDPStart o d slots checked).packed) = .ok r)
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) (builtin : o.input.kind.Builtin)
    (e : Metric.Distance o.input.kind.M) (covered : o.input.covers e d = true)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e)
    (v w : Value) (analyst : Value → Analyst (SerialRequest o (· d)) (Option Value)) (n : Nat) :
    ∃ space : r.inputSpace = o.input,
    let key : r.input = o.input.kind := congrArg PackedSpace.kind space
    r.inputSpace.readMember v = .ok (show Domain.Carrier r.input.D from key.symm ▸ x.val) →
    r.inputSpace.readMember w = .ok (show Domain.Carrier r.input.D from key.symm ▸ y.val) →
    let m : o.input.kind.Meas Value := key ▸ r.value
    (∀ (z : ValidInput o.input.domain) input,
      r.inputSpace.readMember input = .ok (show Domain.Carrier r.input.D from key.symm ▸ z.val) →
      ∀ᵐ ω ∂Entropy.iid, ∃ a u,
        ffiMeasureInvoke r input ((run.entropy z).before ω) =
          .ok (binaryResult list a (.queryable ((run.child a).handle z))) u ∧
        ((run.child a).mutex z).atState (BudgetSlot.initial slots) u) ∧
    ∀ g, m.map e = .ok g →
      OptionalHolds g.forward.approxDP (fun b => b.Holds (run.view r list x v analyst n) (run.view r list y w analyst n)) ∧
      OptionalHolds g.reverse.approxDP (fun b => b.Holds (run.view r list y w analyst n) (run.view r list x v analyst n)) := by
  obtain ⟨key,_,map⟩ := release.packed.mixed_fixed_init r release.key slots checked list made
  obtain ⟨_,startup⟩ := mixedFixedReleaseLaw_eq release r slots checked list made
  have inputSpace : release.packed.inputSpace = o.input := release.packed.inputSpace_eq o.input release.key
    (release.refines.domain.trans release.domain) (release.refines.metric.trans release.metric)
  have space : r.inputSpace = o.input := by
    apply Eq.trans _ inputSpace
    cases list
    · exact release.packed.pair_inputSpace _ r made
    · exact release.packed.compose_inputSpace _ r made
  refine ⟨space,?_⟩
  dsimp only
  intro dx dy
  constructor
  · intro z value decoded
    filter_upwards [(startup z value (run.entropy z) decoded (run.source z)).2] with ω ⟨a,u,cell,actual,c,z',draw,new⟩
    obtain ⟨t,allocated,live⟩ := run.allocated z ω a c z' draw
    rw [new] at allocated
    cases allocated
    exact ⟨a,u,by unfold FixedBudgetRuntime.handle; exact actual,live⟩
  intro g mapped
  let b : ApproxDP := ⟨Numerics.roundUp (scalarMixtureTotal slots).1,(scalarMixtureTotal slots).2⟩
  let cap : PrivacyGuarantee := .symmetric {approxDP := some b}
  rw [map,release.refines.map e,fixedDPStart_map,ite_eq_left covered] at mapped
  have eq : (release.typed.map e).product cap = g := Except.ok.inj mapped
  subst g
  have lawX := (startup x v (run.entropy x) dx (run.source x)).1
  have lawY := (startup y w (run.entropy y) dy (run.source y)).1
  have xy := o.input.covers_sound builtin.1 builtin.2 e d covered x.val y.val close
  have ordinary := release.typed.private' x.val y.val e (release.domain.symm ▸ x.property)
    (release.domain.symm ▸ y.property) (release.domain.symm ▸ release.metric.symm ▸ close)
  let continuation (z : ValidInput o.input.domain) (a : Value) :=
    ((run.child a).protocol slots |>.view z (analyst a) n).push (a, ·)
  have norm z a : (continuation z a).IsProbability := Law.push_probability _ (Protocol.view_probability _ _ _ _) _
  have fixed (a : Value) : cap.Holds (continuation x a) (continuation y a) :=
    cap.push_sound _ _ _ ((run.child a).approxDP slots valid x y xy (analyst a) n)
      (Protocol.view_probability _ _ _ _) (Protocol.view_probability _ _ _ _)
  have project (g : DirectionalGuarantee) {p q : Law Value}
      {u v : Value → Law (Value × History (SerialRequest o (· d)) (Option Value))}
      (hp : p.IsProbability) (hq : q.IsProbability) (hu : ∀ a, (u a).IsProbability)
      (h : ∀ c, g.approxDP = some c → c.Holds p q) (hnext : ∀ a, b.Holds (u a) (v a)) :
      OptionalHolds (g.product cap.forward).approxDP (fun c => c.Holds (p.bind u) (q.bind v)) := by
    intro c hc
    cases hb : g.approxDP with
    | none => simp [DirectionalGuarantee.product,hb] at hc
    | some a =>
      exact ApproxDP.bind_sound a b c p q u v hp hq hu (h a hb) hnext
        (by simpa [DirectionalGuarantee.product,hb,cap,PrivacyGuarantee.symmetric] using hc)
  dsimp only [view]
  rw [lawX,lawY,(product_approxDP _ _).1,(product_approxDP _ _).2]
  exact ⟨project _ (release.normalized x) (release.normalized y) (norm x) ordinary.1.1
      (fun a => (fixed a).1.1 b rfl),
    project _ (release.normalized y) (release.normalized x) (norm y) ordinary.2.1
      (fun a => (fixed a).2.1 b rfl)⟩

def zCDPFilterCharge (delta : Rat) (r : Rat × Rat) (g : PrivacyGuarantee) : Option (Rat × Rat) :=
  g.approxZCDPScalarCost.bind (scalarMassCharge (1-delta) r)

/-- The already-live roster arises from two allocations in one packed
    call, in output order. Distinctness does not stand in for call frames:
    those are still supplied by `FilterRosterRuntime`. -/
structure PairedFiltersLaunch {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {budget : Rat × Rat} (run : FilterRosterRuntime Bool o d (zCDPFilterCharge budget.2)) where
  before : ValidInput o.input.domain → Void IO.RealWorld
  open_allocate : ∀ x, ∃ h s t u,
    Entropy.openSource (before x) = .ok h s ∧
    Std.Mutex.new (BudgetSlot.initial ((budget.1,1),([] : List o.ChildMap))) s = .mk (run.cell x false) t ∧
    Std.Mutex.new (BudgetSlot.initial ((budget.1,1),([] : List o.ChildMap))) t = .mk (run.cell x true) u ∧
    run.cell x false ≠ run.cell x true ∧
    ∀ i, ((run.runs [] (fun _ => (0,(budget.1,1),[])) i).mutex x).atState
      (BudgetSlot.initial ((budget.1,1),[])) u

/-- Both invocations of the same constructor allocate distinct positions.
    The registry routes by position, so calls through aliases of one
    output address one slot instead of adding another component. All
    representations of this particular product map (zCDP only) are
    covered, including under adaptive interleaving. -/
theorem FilterRosterRuntime.packed_zCDPPair {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (budget : Rat × Rat) (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (run : FilterRosterRuntime Bool o d (zCDPFilterCharge budget.2))
    (init : PairedFiltersLaunch run) (builtin : o.input.kind.Builtin)
    (r : PackedMeasurement) (list : Bool)
    (made :
      let p := packOdometerFilter o d (budget.1,1) (zCDPFilterCharge budget.2)
        (approxZCDPBudgetMap (fun e => o.input.covers e d) budget)
      (if list then PackedMeasurement.compose [p,p] else p.pair p) = .ok r) :
    r.ViewRefines o.input (filterRosterProtocol (d := d) (zCDPFilterCharge budget.2) (fun _ : Bool => (budget.1,1)))
      ((run.protocol (fun _ => (budget.1,1))).view) ∧
    ∀ (x : ValidInput o.input.domain) v, o.input.readMember v = .ok x.val →
      ∃ u, ffiMeasureInvoke r v (init.before x) = .ok (binaryResult list
        (.queryable (o.bindFilterState d x.val x.property (zCDPFilterCharge budget.2) (run.cell x false)))
        (.queryable (o.bindFilterState d x.val x.property (zCDPFilterCharge budget.2) (run.cell x true)))) u ∧
        run.cell x false ≠ run.cell x true ∧
        ∀ i, ((run.runs [] (fun _ => (0,(budget.1,1),[])) i).mutex x).atState
          (BudgetSlot.initial ((budget.1,1),[])) u := by
  let privacy := approxZCDPBudgetMap (fun e => o.input.covers e d) budget
  let p := packOdometerFilter o d (budget.1,1) (zCDPFilterCharge budget.2) privacy
  have ps : p.inputSpace = o.input := packOdometerFilter_inputSpace _ _ _ _ _
  let pk : p.input = o.input.kind := congrArg PackedSpace.kind ps
  obtain ⟨key,eval,map⟩ := binary_execution p p r o.input.kind pk pk list made
  have space : r.inputSpace = o.input := by
    apply Eq.trans _ ps
    cases list
    · exact p.pair_inputSpace p r made
    · exact p.compose_inputSpace [p] r made
  let cap : PrivacyGuarantee := .symmetric {zcdp := some ⟨budget.1,budget.2⟩}
  refine ⟨⟨space,builtin,?_,run.view_eq _⟩,?_⟩
  · intro e g x y claimed close
    change (show o.input.kind.Meas Value from key ▸ r.value).map e = .ok g at claimed
    rw [map,show (pk ▸ p.value : o.input.kind.Meas Value).map e =
      (match privacy e with | some g => Except.ok g | none => Except.error Error.invalidDistance) from
        packOdometerFilter_map o d _ _ privacy pk e] at claimed
    by_cases covered : o.input.covers e d = true
    · have eq : cap.product cap = g := by
        simpa [privacy,approxZCDPBudgetMap,covered,cap,Bind.bind,Except.bind,Pure.pure,Except.pure] using claimed
      subst g
      have xy := o.input.covers_sound builtin.1 builtin.2 e d covered x.val y.val close
      intro analyst n
      have h := run.approxZCDP budget.2 valid.2 (fun _ => budget.1) (fun _ => valid.1) x y xy analyst n
      have hz : cap.product cap = .symmetric {zcdp := some ⟨∑ _ : Bool, budget.1,1-∏ _ : Bool, (1-budget.2)⟩} := by
        have slackEq : productSlack budget.2 budget.2 = 1 - (1-budget.2)*(1-budget.2) := by
          unfold productSlack
          ring
        simp [cap,PrivacyGuarantee.product,DirectionalGuarantee.product,PrivacyGuarantee.symmetric,
          PrivacyGuarantee.withPureZCDP,DirectionalGuarantee.pureBound,slackEq]
        constructor <;> ring
      rw [hz,← run.view_eq _ x analyst n,← run.view_eq _ y analyst n]
      exact h
    · simp [privacy,approxZCDPBudgetMap,covered,Bind.bind,Except.bind] at claimed
  · intro x v decoded
    obtain ⟨h,s,t,u,opened,left,right,distinct,live⟩ := init.open_allocate x
    refine ⟨u,?_,distinct,live⟩
    apply (ffiMeasureInvoke_ok r v _ (readMember_rekey _ _ space key v x.val decoded) _ _ _).mpr
    rw [← eval_rekey key,runRelease_open _ _ _ _ opened,eval,releaseBind_apply]
    have allocated w : (pk ▸ p.value : o.input.kind.Meas Value).eval x.val h (Compact.cursor []) w =
        match Std.Mutex.new (BudgetSlot.initial ((budget.1,1),([] : List o.ChildMap))) w with
        | .mk cell u => .ok (.queryable (o.bindFilterState d x.val x.property (zCDPFilterCharge budget.2) cell),
          Compact.cursor []) u := by
      obtain ⟨_,eq⟩ := packOdometerFilter_eval_allocated o d (budget.1,1) (zCDPFilterCharge budget.2)
        privacy x.val x.property h (Compact.cursor []) w
      exact eq
    rw [allocated,left]
    dsimp only
    rw [releaseBind_apply,allocated,right]
    dsimp only
    rw [releasePure_apply]

end OpenDP.Dynamic
