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

private theorem cast_measurement {k j l : SpaceKey} (a : k = j) (b : j = l)
    (p : k.Meas Value) : (b ▸ (a ▸ p : j.Meas Value) : l.Meas Value) = (a.trans b ▸ p) := by
  cases a; cases b; rfl

private theorem cast_traversal {k l : SpaceKey} (key : k = l) (ms : List (k.Meas Value))
    (x : Domain.Carrier l.D) :
    (ms.mapM (fun m => m.eval (key.symm ▸ x)) : Release (List Value)) =
      (ms.map (fun m => (key ▸ m : l.Meas Value))).mapM (fun m => m.eval x) := by
  subst l
  simp

private theorem cast_compositionMap {k l : SpaceKey} (key : k = l) (ms : List (k.Meas Value))
    (d : Metric.Distance l.M) :
    compositionGuaranteeM (fun m => m.map (key.symm ▸ d)) ms =
      compositionGuaranteeM (fun m => m.map d) (ms.map (fun m => (key ▸ m : l.Meas Value))) := by
  subst l
  simp

/-- A chosen common key reindexes every occurrence in the native flat
    composition, without traversing by value identity or regrouping the map. -/
theorem PackedMeasurement.ordered_execution (s : SpaceKey)
    (p : {p : PackedMeasurement // p.input = s})
    (ps : List {p : PackedMeasurement // p.input = s}) (r : PackedMeasurement)
    (made : PackedMeasurement.compose ((p :: ps).map Subtype.val) = .ok r) :
    ∃ key : r.input = s,
      let ms : List (s.Meas Value) := (p :: ps).map
        (fun (q : {p : PackedMeasurement // p.input = s}) => q.property ▸ q.val.value)
      let m : s.Meas Value := key ▸ r.value
      (∀ x, m.eval x = (do
        let xs ← ms.mapM (fun u => u.eval x)
        pure (.list xs.toArray))) ∧
      (∀ d, m.map d = compositionGuaranteeM (fun u => u.map d) ms) := by
  obtain ⟨ms,key,ordered,eval,map⟩ := p.val.compose_execution (ps.map Subtype.val) r made
  let transport (q : p.val.input.Meas Value) : s.Meas Value := p.property ▸ q
  let lift (q : {p : PackedMeasurement // p.input = s}) : s.Meas Value := q.property ▸ q.val.value
  have same : ms.map transport = (p :: ps).map lift := by
    rw [← List.forall₂_eq_eq_eq]
    apply List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ?_)
    have lifted := List.forall₂_map_right_iff (f := Subtype.val) (u := p :: ps) |>.mp ordered.flip
    apply lifted.imp
    intro m q h
    obtain ⟨key,rfl⟩ := h
    unfold transport lift
    exact cast_measurement key p.property q.val.value
  refine ⟨key.trans p.property,?_,?_⟩
  · intro x
    rw [cast_eval key p.property,eval]
    change (do
      let xs ← ms.mapM (fun (u : p.val.input.Meas Value) => u.eval (p.property.symm ▸ x))
      pure (Value.list xs.toArray)) = _
    rw [cast_traversal p.property]
    rw [show ms.map (fun m => (p.property ▸ m : s.Meas Value)) = _ from same]
  · intro d
    rw [cast_map key p.property,map,cast_compositionMap p.property]
    exact congrArg (compositionGuaranteeM (fun (u : s.Meas Value) => u.map d)) same

/-- Successful ordered startup, indexed by the action and result at each
    occurrence. The next occurrence receives both the actual cursor and
    world from the previous one. This relation does not assert freshness
    or frame properties of individual actions. -/
inductive Release.Traverses (h : IO.FS.Handle) :
    List (Release A) → List A → Compact.Cursor → Void IO.RealWorld → Compact.Cursor → Void IO.RealWorld → Prop where
  | nil : Traverses h [] [] c w c w
  | cons : r h c w = .ok (a,d) v → Traverses h rs as d v e u → Traverses h (r :: rs) (a :: as) c w e u

theorem Release.traverses_iff (h : IO.FS.Handle) (f : X → Release A) (rs : List X)
    (as : List A) (c e : Compact.Cursor) (w u : Void IO.RealWorld) :
    Release.Traverses h (rs.map f) as c w e u ↔ rs.mapM f h c w = .ok (as,e) u := by
  suffices loop : ∀ (rs : List X) (acc out : List A) (c e : Compact.Cursor) (w u : Void IO.RealWorld),
      List.mapM.loop f rs acc h c w = .ok (out,e) u ↔
        ∃ as, Release.Traverses h (rs.map f) as c w e u ∧ out = acc.reverse ++ as by
    change _ ↔ List.mapM.loop f rs [] h c w = _
    rw [loop rs [] as c e w u]
    constructor
    · intro ht; exact ⟨as,ht,rfl⟩
    · rintro ⟨bs,ht,rfl⟩; exact ht
  clear rs as c e w u
  intro rs
  induction rs with
  | nil =>
    intro acc out c e w u
    rw [List.mapM.loop,releasePure_apply]
    constructor
    · intro eq; cases eq; exact ⟨[],.nil,(List.append_nil _).symm⟩
    · rintro ⟨_,ht,rfl⟩; cases ht; rw [List.append_nil]
  | cons r rs ih =>
    intro acc out c e w u
    rw [List.mapM.loop,releaseBind_apply]
    constructor
    · intro hr
      cases first : f r h c w with
      | error err v => rw [first] at hr; contradiction
      | ok ad v =>
        obtain ⟨a,d⟩ := ad
        rw [first] at hr
        obtain ⟨tail,ht,eq⟩ := (ih _ _ _ _ _ _).mp hr
        exact ⟨a :: tail,.cons first ht,by simpa only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using eq⟩
    · rintro ⟨_,ht,eq⟩
      cases ht with
      | cons first rest =>
        rw [first]
        apply (ih _ _ _ _ _ _).mpr
        exact ⟨_,rest,by simpa only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using eq⟩

/-- A successful ordered traversal returns one result per occurrence. -/
theorem Release.Traverses.length_eq {rs : List (Release A)} {as : List A}
    (run : Release.Traverses h rs as c w e u) : as.length = rs.length := by
  induction run with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- A frame proved for every single startup action is preserved by their
    actual ordered execution. The relation can describe an earlier live
    cell, or a whole registry of earlier cells. -/
theorem Release.Traverses.frame {rs : List (Release A)} {as : List A}
    (run : Release.Traverses h rs as c w e u) (frame : Compact.Cursor → Void IO.RealWorld → Prop)
    (step : ∀ r ∈ rs, ∀ c w a d v, r h c w = .ok (a,d) v → frame c w → frame d v)
    (initial : frame c w) : frame e u := by
  induction run with
  | nil => exact initial
  | cons first rest ih =>
    exact ih (fun r hr => step r (List.mem_cons_of_mem _ hr))
      (step _ List.mem_cons_self _ _ _ _ _ first initial)

/-- Reuse a successful startup when each occurrence's local execution
    establishes the corresponding encoded result. No equality of outputs
    or heap handles across occurrences is needed. -/
theorem Release.Traverses.mapOccurrences {ids : List I} {f : I → Release A} {a : I → A}
    (run : Release.Traverses h (ids.map f) (ids.map a) c w e u)
    (g : I → Release B) (b : I → B)
    (step : ∀ i ∈ ids, ∀ c w d v, f i h c w = .ok (a i,d) v → g i h c w = .ok (b i,d) v) :
    Release.Traverses h (ids.map g) (ids.map b) c w e u := by
  induction ids generalizing c w with
  | nil => cases run; exact .nil
  | cons i ids ih =>
    cases run with
    | cons first rest =>
      exact .cons (step i List.mem_cons_self _ _ _ _ first)
        (ih rest (fun j hj => step j (List.mem_cons_of_mem _ hj)))

/-- Split the *same* native execution immediately before and after a
    logical position. In particular, a repeated constructor is associated
    with the cursor and world at that occurrence, not with the first run
    of an equal action. The suffix can use `frame` to preserve allocations
    made at the selected position. -/
theorem Release.Traverses.splitAt {rs : List (Release A)} {as : List A}
    (run : Release.Traverses h rs as c w e u) (i : Nat) (hi : i < rs.length) :
    ∃ d v d' v',
      Release.Traverses h (rs.take i) (as.take i) c w d v ∧
      rs[i] h d v = .ok (as[i]'(by rw [run.length_eq]; exact hi),d') v' ∧
      Release.Traverses h (rs.drop (i+1)) (as.drop (i+1)) d' v' e u := by
  induction run generalizing i with
  | nil => simp at hi
  | cons first rest ih =>
    cases i with
    | zero => exact ⟨_,_,_,_,.nil,first,rest⟩
    | succ i =>
      obtain ⟨d,v,d',v',before,atPos,after⟩ := ih i (Nat.lt_of_succ_lt_succ hi)
      exact ⟨d,v,d',v',.cons first before,atPos,after⟩

def rosterVisible : Value → Option Value
  | .queryable _ => none
  | a => some a

/-- Interpret a proof-only list of startup results: the initial values
    are visible even when there are no subsequent calls. A live child is
    named by its occurrence, never by a host handle identity. -/
def rosterInitial (xs : List Value) : List (Nat × Value) :=
  xs.zipIdx.filterMap fun (a,i) => (rosterVisible a).map (i, ·)

theorem rosterInitial_at {xs : List Value} {i : Nat} (hi : i < xs.length)
    (visible : rosterVisible xs[i] = some a) : (i,a) ∈ rosterInitial xs := by
  have hz : i < xs.zipIdx.length := by simpa using hi
  have hm := List.getElem_mem (l := xs.zipIdx) hz
  rw [List.getElem_zipIdx] at hm
  exact List.mem_filterMap.mpr ⟨_,hm,by simp [visible]⟩

/-- A logical slot addresses the exact native queryable returned there.
    Reading the slot does not start a new measurement or copy its ledger. -/
def rosterChild (xs : List Value) (i : Nat) : Option PackedQueryable :=
  match xs[i]? with
  | some (.queryable q) => some q
  | _ => none

theorem rosterChild_at {xs : List Value} {i : Nat} (hi : i < xs.length)
    {q : PackedQueryable} (returned : xs[i] = .queryable q) : rosterChild xs i = some q := by
  simp [rosterChild,List.getElem?_eq_getElem hi,returned]

/-- When a caller selects a live position, its plan is the existing
    exported call on that very returned object. There is no scheduler or
    replacement implementation of submission in the observation. -/
def rosterCall (xs : List Value) (i : Nat) (request : PackedMeasurement) : Option (EIO UInt64 Value) :=
  (rosterChild xs i).map fun q => ffiQueryableEval (.queryable q) request

theorem rosterCall_at {xs : List Value} {i : Nat} (hi : i < xs.length)
    {q : PackedQueryable} (returned : xs[i] = .queryable q) (request : PackedMeasurement) :
    rosterCall xs i request = some (EIO.adapt Error.code (q.submit request)) := by
  rw [rosterCall,rosterChild_at hi returned]
  exact congrArg some (ffiQueryableEval_bound q request)

private theorem invoke_traversal (r : PackedMeasurement) (x : Domain.Carrier r.input.D) (v : Value)
    (decoded : r.inputSpace.readMember v = .ok x) (f : X → Release Value) (rs : List X)
    (encode : List Value → Value)
    (eval : r.value.eval x = (do let xs ← rs.mapM f; pure (encode xs)))
    (opened : Entropy.openSource w = .ok h z) :
    ffiMeasureInvoke r v w = .ok a u ↔ ∃ xs c,
      Release.Traverses h (rs.map f) xs (Compact.cursor []) z c u ∧ a = encode xs := by
  rw [ffiMeasureInvoke_ok r v x decoded,runRelease_open _ _ _ _ opened,eval,releaseBind_apply]
  have trace xs c := Release.traverses_iff h f rs xs (Compact.cursor []) c z u
  cases done : rs.mapM f h (Compact.cursor []) z with
  | error _ _ =>
    constructor
    · intro he; contradiction
    · rintro ⟨xs,c,steps,_⟩
      have he := (trace xs c).mp steps
      rw [done] at he
      contradiction
  | ok bc t =>
    obtain ⟨b,d⟩ := bc
    dsimp only
    rw [releasePure_apply]
    constructor
    · intro he
      cases he
      exact ⟨b,d,(trace b d).mpr done,rfl⟩
    · rintro ⟨xs,c,steps,rfl⟩
      have he := (trace xs c).mp steps
      rw [done] at he
      cases he
      rfl

/-- Identify every successful native flat-list startup with its ordered
    leaf evaluations, including their exact output positions. -/
theorem PackedMeasurement.ordered_invoke (s : SpaceKey)
    (p : {p : PackedMeasurement // p.input = s})
    (ps : List {p : PackedMeasurement // p.input = s}) (r : PackedMeasurement)
    (made : PackedMeasurement.compose ((p :: ps).map Subtype.val) = .ok r) :
    ∃ key : r.input = s,
      ∀ (x : Domain.Carrier s.D) v h w z u a,
      r.inputSpace.readMember v = .ok (show Domain.Carrier r.input.D from key.symm ▸ x) →
      Entropy.openSource w = .ok h z →
      (ffiMeasureInvoke r v w = .ok a u ↔ ∃ xs c,
        let rs := (p :: ps).map (fun (q : {p : PackedMeasurement // p.input = s}) =>
          (q.property ▸ q.val.value : s.Meas Value).eval x)
        Release.Traverses h rs xs (Compact.cursor []) z c u ∧ a = .list xs.toArray) := by
  obtain ⟨key,eval,_⟩ := PackedMeasurement.ordered_execution s p ps r made
  refine ⟨key,?_⟩
  intro x v h w z u a decoded opened
  let ms : List (s.Meas Value) := (p :: ps).map
    (fun (q : {p : PackedMeasurement // p.input = s}) => q.property ▸ q.val.value)
  have run := invoke_traversal (a := a) (u := u) r _ v decoded (fun (m : s.Meas Value) => m.eval x) ms
    (fun xs => .list xs.toArray) ((eval_rekey key _ _).symm.trans (eval x)) opened
  simpa only [ms,List.map_map,Function.comp_def] using run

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
    obtain ⟨key,eval,map⟩ := PackedMeasurement.ordered_execution s ⟨p,hp⟩ [⟨q,hq⟩] r made
    refine ⟨key,?_,map⟩
    intro x
    rw [eval]
    change (do
      let z ← (do
        let a ← (hp ▸ p.value : s.Meas Value).eval x
        let b ← (hq ▸ q.value : s.Meas Value).eval x
        pure [a,b] : Release (List Value))
      pure (Value.list z.toArray)) = _
    exact release_binary ((hp ▸ p.value : s.Meas Value).eval x) ((hq ▸ q.value : s.Meas Value).eval x)
      (fun a b => [a,b]) (fun z => .list z.toArray)

/-- Binary products use the same positional traversal as flat rosters.
    Only the final output encoding is different for `pair`. -/
theorem PackedMeasurement.binary_invoke (p q r : PackedMeasurement) (s : SpaceKey)
    (hp : p.input = s) (hq : q.input = s) (list : Bool)
    (made : (if list then PackedMeasurement.compose [p,q] else p.pair q) = .ok r) :
    ∃ key : r.input = s,
      ∀ (x : Domain.Carrier s.D) v h w z u a,
      r.inputSpace.readMember v = .ok (show Domain.Carrier r.input.D from key.symm ▸ x) →
      Entropy.openSource w = .ok h z →
      (ffiMeasureInvoke r v w = .ok a u ↔ ∃ left right c,
        Release.Traverses h [(hp ▸ p.value : s.Meas Value).eval x,
          (hq ▸ q.value : s.Meas Value).eval x] [left,right] (Compact.cursor []) z c u ∧
        a = binaryResult list left right) := by
  obtain ⟨key,eval,_⟩ := binary_execution p q r s hp hq list made
  refine ⟨key,fun x v h w z u a decoded opened => ?_⟩
  let rs := [(hp ▸ p.value : s.Meas Value).eval x,(hq ▸ q.value : s.Meas Value).eval x]
  let encode : List Value → Value
    | [left,right] => binaryResult list left right
    | xs => .list xs.toArray
  have eq : r.value.eval (key.symm ▸ x) = (do let xs ← rs.mapM id; pure (encode xs)) := by
    rw [← eval_rekey key,eval]
    exact (release_binary _ _ (fun a b => [a,b]) encode).symm
  rw [invoke_traversal r _ v decoded id rs encode eq opened]
  constructor
  · rintro ⟨xs,c,run,rfl⟩
    obtain ⟨l,r,rfl⟩ := List.length_eq_two.mp run.length_eq
    exact ⟨l,r,c,run,rfl⟩
  · rintro ⟨l,r,c,run,rfl⟩
    exact ⟨[l,r],c,run,rfl⟩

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
    have allocated := start.eval_allocated x h c' u
    change _ = (match Std.Mutex.new (BudgetSlot.initial slots) u with
      | .mk cell t => EST.Out.ok (Value.queryable (bindBudgetState o.input d fixedDPCharge x.val x.property cell),c') t)
      at allocated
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

/-- Full privacy of the actual map for a certified one-shot answer and
    a fixed approximate-DP handle. The conditional continuation can
    adapt to the ordinary answer, including stopping immediately. -/
theorem MixedFixedRuntime.privacy {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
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
    (∀ (z : ValidInput o.input.domain) input,
      r.inputSpace.readMember input = .ok (show Domain.Carrier r.input.D from key.symm ▸ z.val) →
      ∀ᵐ ω ∂Entropy.iid, ∃ a u,
        ffiMeasureInvoke r input ((run.entropy z).before ω) =
          .ok (binaryResult list a (.queryable ((run.child a).handle z))) u ∧
        ((run.child a).mutex z).atState (BudgetSlot.initial slots) u) ∧
    ∀ (dist : Value) (raw : r.input.distance.denote), dist.readDistance r.input = .ok raw →
      cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) space)
        (cast r.input.distance_eq.symm raw) = e →
      ∀ g, ffiMeasureMap r dist = .ok (.mk .guarantee g) →
        g.Holds (run.view r list x v analyst n) (run.view r list y w analyst n) := by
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
  intro dist raw decoded he g native
  have mapped := (r.nativeMap_iff o.input space dist raw decoded g).mp native
  rw [he] at mapped
  change (show o.input.kind.Meas Value from key ▸ r.value).map e = .ok g at mapped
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
  dsimp only [view]
  rw [lawX,lawY]
  exact PrivacyGuarantee.bind_product_sound _ _ _ _ _ _
    (release.normalized x) (release.normalized y) (norm x) (norm y) ordinary fixed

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
  obtain ⟨key,_,map⟩ := binary_execution p p r o.input.kind pk pk list made
  obtain ⟨_,invoke⟩ := PackedMeasurement.binary_invoke p p r o.input.kind pk pk list made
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
    apply (invoke x.val v h (init.before x) s u _ (readMember_rekey _ _ space key v x.val decoded) opened).mpr
    have allocated w : (pk ▸ p.value : o.input.kind.Meas Value).eval x.val h (Compact.cursor []) w =
        match Std.Mutex.new (BudgetSlot.initial ((budget.1,1),([] : List o.ChildMap))) w with
        | .mk cell u => .ok (.queryable (o.bindFilterState d x.val x.property (zCDPFilterCharge budget.2) cell),
          Compact.cursor []) u := by
      obtain ⟨_,eq⟩ := packOdometerFilter_eval_allocated o d (budget.1,1) (zCDPFilterCharge budget.2)
        privacy x.val x.property h (Compact.cursor []) w
      exact eq
    exact ⟨_,_,Compact.cursor [],.cons ((allocated s).trans (by rw [left]))
      (.cons ((allocated t).trans (by rw [right])) .nil),rfl⟩

/-- Invert the actual checked map of a native list, without identifying
    repeated occurrences or changing the order of the privacy fold. -/
theorem PackedMeasurement.listRoster_checkedMap (s : PackedSpace)
    (p : I → {p : PackedMeasurement // p.input = s.kind}) (i : I) (ids : List I)
    (r : PackedMeasurement) (made : PackedMeasurement.compose ((i::ids).map fun k => (p k).val) = .ok r)
    (space : r.inputSpace = s) (d : Metric.Distance s.kind.M) (g : PrivacyGuarantee)
    (mapped : (r.onSpace s space).map d = .ok g) :
    ∃ costs : I → PrivacyGuarantee,
      (∀ k ∈ i::ids, (show s.kind.Meas Value from (p k).property ▸ (p k).val.value).map d = .ok (costs k)) ∧
      compositionGuarantee costs (i::ids) = g := by
  obtain ⟨key,_,fold⟩ := ordered_execution s.kind (p i) (ids.map p) r (by
    simpa only [List.map_cons,List.map_map,Function.comp_def] using made)
  change (show s.kind.Meas Value from key ▸ r.value).map d = .ok g at mapped
  rw [fold] at mapped
  let f k := (show s.kind.Meas Value from (p k).property ▸ (p k).val.value).map d
  rw [show p i :: ids.map p = (i::ids).map p from rfl,List.map_map,compositionGuaranteeM_map] at mapped
  exact ⟨_,(compositionGuaranteeM_ok_iff f (i::ids) g).mp mapped⟩

/-- A checked non-singleton `compose` retains a reusable witness at its
    exact emitted map, even when the roster repeats an operand. The tags
    index protocol positions only; the constructor's list is unchanged. -/
theorem PackedMeasurement.compose_rosterMap [DecidableEq I] (s : PackedSpace)
    (p : I → {p : PackedMeasurement // p.input = s.kind}) (i j : I) (ids : List I)
    (r : PackedMeasurement) (made : PackedMeasurement.compose ((i::j::ids).map fun k => (p k).val) = .ok r)
    (space : r.inputSpace = s) (child : I → Protocol (ValidInput s.domain) Q A)
    (leaves : ∀ k ∈ i::j::ids, ∀ d g (x y : ValidInput s.domain),
      (show s.kind.Meas Value from (p k).property ▸ (p k).val.value).map d = .ok g →
      MetricSpace.close s.domain s.metric x.val y.val d → RosterLeafPrivacy (child k) x y g) :
    r.RosterMapSound s space (concurrentProtocol (child ∘ Prod.fst) fixedRosterCharge (i::j::ids).zipIdx) := by
  intro d g x y mapped close
  obtain ⟨costs,maps,eq⟩ := listRoster_checkedMap s p i (j::ids) r made space d g mapped
  rw [← eq]
  exact concurrent_composition_occurrences_privacy child x y costs i j ids
    (fun k hk => leaves k hk d _ x y (maps k hk) close)

/-- The same emitted `compose` map also bounds the pure startup and
    continuation view, including when the analyst chooses zero turns. -/
theorem PackedMeasurement.compose_rosterStartup [DecidableEq I] (s : PackedSpace)
    (p : I → {p : PackedMeasurement // p.input = s.kind}) (i j : I) (ids : List I)
    (r : PackedMeasurement) (made : PackedMeasurement.compose ((i::j::ids).map fun k => (p k).val) = .ok r)
    (space : r.inputSpace = s) (child : I → Protocol (ValidInput s.domain) Q A)
    (leaves : ∀ k ∈ i::j::ids, ∀ d g (x y : ValidInput s.domain),
      (show s.kind.Meas Value from (p k).property ▸ (p k).val.value).map d = .ok g →
      MetricSpace.close s.domain s.metric x.val y.val d → RosterLeafPrivacy (child k) x y g)
    (d : Metric.Distance s.kind.M) (g : PrivacyGuarantee) (x y : ValidInput s.domain)
    (mapped : (r.onSpace s space).map d = .ok g) (close : MetricSpace.close s.domain s.metric x.val y.val d)
    (read : I → Option Q) (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    let cfg := concurrentProtocol child fixedRosterCharge (i::j::ids)
    let view z := cfg.startupView z (rosterStartupRequests read 0 (i::j::ids))
      (rosterStartupVisible read (i::j::ids)) later n
    g.Holds (view x) (view y) := by
  obtain ⟨costs,maps,eq⟩ := listRoster_checkedMap s p i (j::ids) r made space d g mapped
  rw [← eq]
  exact concurrent_composition_occurrences_startup_holds child x y costs i j ids
    (fun k hk => leaves k hk d _ x y (maps k hk) close) read later n

#print axioms PackedMeasurement.compose_rosterMap
#print axioms PackedMeasurement.compose_rosterStartup

/-- Complete the map/accounting half of the native roster bridge.
    Successful native decoding yields the actual checked leaf maps at
    their logical positions; the pure right fold is then a theorem, not
    an extra premise. `observe` still requires a native execution proof. -/
theorem PackedMeasurement.listRoster_viewRefines [DecidableEq I] (s : PackedSpace)
    (p : I → {p : PackedMeasurement // p.input = s.kind}) (i j : I) (ids : List I)
    (distinct : (i::j::ids).Nodup) (r : PackedMeasurement)
    (made : PackedMeasurement.compose ((i::j::ids).map fun k => (p k).val) = .ok r)
    (space : r.inputSpace = s) (builtin : s.kind.Builtin)
    (child : I → Protocol (ValidInput s.domain) Q A)
    (observe : ValidInput s.domain → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A) → Nat →
      Law (History (ConcurrentQuery I Q) (ConcurrentAnswer A)))
    (view_eq : ∀ x h n, observe x h n = (concurrentProtocol child fixedRosterCharge (i::j::ids)).view x h n)
    (leaves : ∀ k ∈ i::j::ids, ∀ d g (x y : ValidInput s.domain),
      (show s.kind.Meas Value from (p k).property ▸ (p k).val.value).map d = .ok g →
      MetricSpace.close s.domain s.metric x.val y.val d → RosterLeafPrivacy (child k) x y g) :
    r.ViewRefines s (concurrentProtocol child fixedRosterCharge (i::j::ids)) observe := by
  refine ⟨space,builtin,?_,view_eq⟩
  intro d g x y good close
  obtain ⟨costs,maps,eq⟩ := listRoster_checkedMap s p i (j::ids) r made space d g good
  rw [← eq]
  exact concurrent_composition_holds child x y _ i j ids distinct
    (fun k hk => leaves k hk _ _ x y (maps k hk) close)

/-- Pair and two-element list return the same checked product, with
    both leaf maps evaluated in the original order. -/
theorem PackedMeasurement.binary_checkedMap (s : PackedSpace) (p q r : PackedMeasurement)
    (hp : p.input = s.kind) (hq : q.input = s.kind) (list : Bool)
    (made : (if list then PackedMeasurement.compose [p,q] else p.pair q) = .ok r)
    (space : r.inputSpace = s) (d : Metric.Distance s.kind.M) (g : PrivacyGuarantee)
    (mapped : (r.onSpace s space).map d = .ok g) :
    ∃ a b, (show s.kind.Meas Value from hp ▸ p.value).map d = .ok a ∧
      (show s.kind.Meas Value from hq ▸ q.value).map d = .ok b ∧ a.product b = g := by
  obtain ⟨key,_,fold⟩ := binary_execution p q r s.kind hp hq list made
  change (show s.kind.Meas Value from key ▸ r.value).map d = .ok g at mapped
  rw [fold] at mapped
  cases hl : (show s.kind.Meas Value from hp ▸ p.value).map d with
  | error e => simp [hl,Bind.bind,Except.bind] at mapped
  | ok a =>
    cases hr : (show s.kind.Meas Value from hq ▸ q.value).map d with
    | error e => simp [hl,hr,Bind.bind,Except.bind] at mapped
    | ok b => exact ⟨a,b,rfl,rfl,by simpa [hl,hr,Bind.bind,Except.bind,Pure.pure,Except.pure] using mapped⟩

/-- The checked `pair` and its two-element list counterpart retain the
    same reusable accountant evidence while using their own ABI encodings. -/
theorem PackedMeasurement.binary_rosterMap (s : PackedSpace) (p q r : PackedMeasurement)
    (hp : p.input = s.kind) (hq : q.input = s.kind) (list : Bool)
    (made : (if list then PackedMeasurement.compose [p,q] else p.pair q) = .ok r)
    (space : r.inputSpace = s) (child : Bool → Protocol (ValidInput s.domain) Q A)
    (left : ∀ d g (x y : ValidInput s.domain), (show s.kind.Meas Value from hp ▸ p.value).map d = .ok g →
      MetricSpace.close s.domain s.metric x.val y.val d → RosterLeafPrivacy (child false) x y g)
    (right : ∀ d g (x y : ValidInput s.domain), (show s.kind.Meas Value from hq ▸ q.value).map d = .ok g →
      MetricSpace.close s.domain s.metric x.val y.val d → RosterLeafPrivacy (child true) x y g) :
    r.RosterMapSound s space (concurrentProtocol child fixedRosterCharge [false,true]) := by
  intro d g x y mapped close
  obtain ⟨a,b,ha,hb,rfl⟩ := binary_checkedMap s p q r hp hq list made space d g mapped
  let costs : Bool → PrivacyGuarantee | false => a | true => b
  exact concurrent_composition_privacy child x y costs false true [] (by decide) fun k _ => by
    cases k
    · exact left d a x y ha close
    · exact right d b x y hb close

#print axioms PackedMeasurement.binary_rosterMap

/-- A successful singleton list map returns its leaf's actual map,
    with no promotion, summation, or rounding. -/
theorem PackedMeasurement.singletonList_nativeMap_iff (s : PackedSpace)
    (p r : PackedMeasurement) (key : p.input = s.kind) (made : PackedMeasurement.compose [p] = .ok r)
    (space : r.inputSpace = s) (d : Value) (raw : r.input.distance.denote)
    (decoded : d.readDistance r.input = .ok raw) (g : PrivacyGuarantee) :
    ffiMeasureMap r d = .ok (.mk .guarantee g) ↔
      (show s.kind.Meas Value from key ▸ p.value).map
        (cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) space)
          (cast r.input.distance_eq.symm raw)) = .ok g := by
  obtain ⟨_,_,fold⟩ := ordered_execution s.kind ⟨p,key⟩ [] r made
  rw [r.nativeMap_iff s space d raw decoded g]
  dsimp only [PackedMeasurement.onSpace]
  rw [fold]
  rfl

/-- A singleton's exact emitted map is the child's map; no accounting
    promotion or mixture witness is lost in this case. -/
theorem PackedMeasurement.singletonList_rosterMap (s : PackedSpace) (p r : PackedMeasurement)
    (key : p.input = s.kind) (made : PackedMeasurement.compose [p] = .ok r)
    (ps : p.inputSpace = s) (rs : r.inputSpace = s) {child : Protocol (ValidInput s.domain) Q A}
    (sound : p.RosterMapSound s ps child) : r.RosterMapSound s rs child := by
  intro d g x y claim close
  obtain ⟨_,_,fold⟩ := ordered_execution s.kind ⟨p,key⟩ [] r made
  dsimp only [PackedMeasurement.onSpace] at claim
  rw [fold] at claim
  exact sound d g x y claim close

#print axioms PackedMeasurement.singletonList_rosterMap

end OpenDP.Dynamic
