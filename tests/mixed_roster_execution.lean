
import OpenDP.Dynamic.PackedNested
import OpenDP.Dynamic.PackedMixed
import OpenDP.Dynamic.PackedStartupLaw
import OpenDP.Dynamic.PackedBudgetLeaves
import OpenDP.InteractiveLeaves
import OpenDP.Measurements.Laplace
import OpenDP.Dynamic.FixedTranscript
import OpenDP.Dynamic.NativeMutex

open OpenDP OpenDP.Dynamic
open MeasureTheory
open scoped ENNReal

set_option warningAsError true

namespace MixedRosterExecution

local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

private abbrev key : SpaceKey := ⟨.int,.absolute .nat⟩
private abbrev space : PackedSpace := ⟨key,{},.unit,trivial⟩
private def readOdometer (v : Value) :
    (match v with | .odometer _ => True | _ => False) → PackedOdometer := by
  cases v <;> intro tagged
  case odometer o => exact o
  all_goals exact False.elim tagged

private abbrev odometer := readOdometer (ffiMakeOdometer space) trivial
private def radius : Metric.Distance odometer.input.kind.M := (1 : Nat)
private abbrev Input := ValidInput odometer.input.domain
private theorem checked : key.checkDescriptors space.domain space.domain space.metric space.metric = .ok () := rfl
private def fixedStart := fixedDPStart odometer radius [(1,0)] checked
private def filterStart := scalarDPFilterStart odometer radius (3,1/4) checked

private inductive Request where
  | answer
  | declaredError
  deriving DecidableEq

private def render (q : Request) (a : Int) : Value :=
  match q with
  | .answer => .mk .int a
  | .declaredError => .mk .bool false

private def laplace : key.SamplerMeas Int :=
  makeDiscreteLaplace space.domain space.metric 1 1 (by decide) (by decide)

private def ordinary := packMeasurement key .int laplace
private abbrev RosterLeaf := {m : PackedMeasurement // m.input = key}
private def firstLeaf : RosterLeaf := ⟨fixedStart.packed,fixedStart.key⟩
private def laterLeaves : List RosterLeaf :=
  [⟨ordinary,rfl⟩,firstLeaf,⟨filterStart.packed,filterStart.key⟩]
private def roster := (firstLeaf :: laterLeaves).map Subtype.val

#guard (PackedMeasurement.compose roster).isOk

private def typed (q : Request) := laplace.postprocess (render q)

private def lowered (q : Request) : key.Meas Value where
  inputDomain := (typed q).inputDomain
  inputMetric := (typed q).inputMetric
  inputCompatible := (typed q).inputCompatible
  map d := .ok ((typed q).map d)
  eval x := samplerRelease ((typed q).eval x)

private theorem refines (q : Request) : key.MeasurementRefines (lowered q) (typed q) :=
  ⟨rfl,rfl,fun _ => rfl,fun x => samplerRelease_refines ((typed q).eval x)⟩

private def request (q : Request) : SerialRequest odometer (· radius) where
  packed := .ofVerifiedSampler key (lowered q) ⟨typed q,refines q⟩
  key := rfl
  typed := typed q
  refines := refines q
  domain := rfl
  metric := rfl
  checked := rfl
  cost := (typed q).map radius
  prepared := rfl

-- Positions 0 and 2 run the same constructor and get distinct owners.
-- The second position publishes a value and has no accounting cell.
private inductive Owner where
  | first | second | filter
  deriving DecidableEq

private def Budget : Owner → Type
  | .first | .second => List (Rat × Rat)
  | .filter => (Rat × Rat) × List odometer.ChildMap

private structure Owners where
  first : BudgetSlot (Budget .first)
  second : BudgetSlot (Budget .second)
  filter : BudgetSlot (Budget .filter)

private def Owners.get (s : Owners) : (i : Owner) → BudgetSlot (Budget i)
  | .first => s.first
  | .second => s.second
  | .filter => s.filter

private def Owners.set (s : Owners) : (i : Owner) → BudgetSlot (Budget i) → Owners
  | .first, slot => {s with first := slot}
  | .second, slot => {s with second := slot}
  | .filter, slot => {s with filter := slot}

private theorem Owners.get_set_other (s : Owners) (i j : Owner) (hne : j ≠ i)
    (slot : BudgetSlot (Budget i)) : (s.set i slot).get j = s.get j := by
  cases i <;> cases j <;> simp_all [Owners.get,Owners.set]

private structure State where
  owners : Owners
  tokens : List (Option Owner)

private def State.resolve (s : State) (token : Nat) : Option Owner := s.tokens[token]?.join
private def State.retain (s : State) (i : Owner) : State :=
  {s with tokens := s.tokens ++ [some i]}
private def State.drop (s : State) (token : Nat) : State :=
  {s with tokens := s.tokens.set token none}

private theorem State.resolve_retain (s : State) (i : Owner) :
    (s.retain i).resolve s.tokens.length = some i := by
  simp [State.resolve,State.retain]

private theorem State.retain_frames (s : State) (i : Owner) (token : Nat) (h : token < s.tokens.length) :
    (s.retain i).resolve token = s.resolve token := by
  simp [State.resolve,State.retain,List.getElem?_append_left,h]

private theorem State.resolve_drop (s : State) (token : Nat) :
    (s.drop token).resolve token = none := by
  by_cases h : token < s.tokens.length <;> simp [State.resolve,State.drop,h]

private theorem State.drop_frames (s : State) (token other : Nat) (h : token ≠ other) :
    (s.drop token).resolve other = s.resolve other := by
  simp [State.resolve,State.drop,h]

private inductive Start where
  | handle (token : Nat)
  | ordinary (answer : Value)

private def started (a : Int) : List Start × State :=
  ([.handle 0,.ordinary (.mk .int a),.handle 1,.handle 2],
    ⟨⟨fixedStart.initial,fixedStart.initial,filterStart.initial⟩,
      [some .first,some .second,some .filter]⟩)

private def startup (x : Input) : Compact.Sampler (List Start × State) :=
  (laplace.eval x.val).map started

private def charge : (i : Owner) → Budget i → Request → Option (Budget i)
  | .first | .second => fun rest q => fixedDPCharge rest (request q).cost
  | .filter => fun rest q => recordBudgetCharge (scalarDPFilterCharge (1/4)) rest
      ((request q).cost,(request q).publicMap)

private inductive Call where
  | submit (token : Nat) (q : Request)
  | retain (token : Nat)
  | drop (token : Nat)
  | report (token : Nat)

private inductive Reply where
  | submitted (result : Option Value)
  | retained (token : Nat)
  | dropped
  | reported (loss : Except Error RealizedPrivacyLoss)
  | invalidToken
  | unsupported

private def slotStep (charge : R → Request → Option R) (s : BudgetSlot R)
    (q : Request) (p : Compact.Sampler Value) : Compact.Sampler (BudgetSlot R × Reply) :=
  let (current,ticket) := reserveBudgetSlot charge s q
  match ticket with
  | none => .pure (current,.submitted none)
  | some t => p.map fun a => (finishBudgetSlot current t,.submitted (some a))

private def report (s : State) : Owner → Reply
  | .filter => .reported (reportBudgetLedger s.owners.filter.budget.2 (· radius))
  | _ => .unsupported

private def turn {M : Type → Type u} [Monad M] (submit : (i : Owner) → Request → M (BudgetSlot (Budget i) × Reply))
    (s : State) (call : Call) : M (State × Reply) :=
  let route token := s.resolve token
  match call with
  | .submit token q => match route token with
    | none => pure (s,.invalidToken)
    | some i => (fun (slot,a) => ({s with owners := s.owners.set i slot},a)) <$> submit i q
  | .retain token => match route token with
    | none => pure (s,.invalidToken)
    | some i => pure (s.retain i,.retained s.tokens.length)
  | .drop token => match route token with
    | none => pure (s,.invalidToken)
    | some _ => pure (s.drop token,.dropped)
  | .report token => match route token with
    | none => pure (s,.invalidToken)
    | some i => pure (s,report s i)

private def step (x : Input) (s : State) (call : Call) : Compact.Sampler (State × Reply) :=
  turn (fun i q => slotStep (charge i) (s.owners.get i) q ((request q).sampler x)) s call

-- Exercise the driver's exceptional finalizer for a completed declared
-- failure. The public observer encodes it as a value, distinct from denial
-- and from exhausting the input buffer before a release completes.
private def completed (q : Request) (a : Value) : Except Value Value :=
  match q with
  | .answer => .ok a
  | .declaredError => .error a

private def slotDrive (charge : R → Request → Option R) (s : BudgetSlot R) (q : Request)
    (p : Compact.Sampler Value) (c : Compact.Cursor) : Option ((BudgetSlot R × Reply) × Compact.Cursor) :=
  (runBudgetCursor charge q (p.map (completed q)) s c).map
    fun ((result,slot),next) =>
      let a := match result with
        | .ok a => a
        | .error e => some e
      ((slot,.submitted a),next)

private theorem slotDrive_eq (charge : R → Request → Option R) (s : BudgetSlot R) (q : Request)
    (p : Compact.Sampler Value) (c : Compact.Cursor) :
    slotDrive charge s q p c = (slotStep charge s q p).run c := by
  unfold slotDrive slotStep
  rw [runBudgetCursor_eq]
  obtain ⟨current,_ | ticket⟩ := reserveBudgetSlot charge s q
  · rfl
  · simp only [Compact.Sampler.map,Compact.Sampler.run_bind,Compact.Sampler.run_pure]
    cases h : p.run c with
    | none => rfl
    | some pair =>
      obtain ⟨a,d⟩ := pair
      cases q <;> rfl

private abbrev Buffered := StateT Compact.Cursor Option

private def drive (x : Input) (s : State) (call : Call) : Buffered (State × Reply) :=
  turn (fun i q => slotDrive (charge i) (s.owners.get i) q ((request q).sampler x)) s call

private theorem drive_eq (x : Input) (s : State) (call : Call) (c : Compact.Cursor) :
    drive x s call c = (step x s call).run c := by
  cases call with
  | submit token q =>
    cases h : s.resolve token with
    | none => simp [drive,step,turn,h]; rfl
    | some i =>
      simp only [drive,step,turn,h]
      change (slotDrive (charge i) (s.owners.get i) q ((request q).sampler x) c >>= _) =
        ((slotStep (charge i) (s.owners.get i) q ((request q).sampler x)).map _).run c
      rw [slotDrive_eq,Compact.Sampler.map,Compact.Sampler.run_bind]
      rfl
  | retain token =>
    cases h : s.resolve token <;> simp [drive,step,turn,h] <;> rfl
  | drop token =>
    cases h : s.resolve token <;> simp [drive,step,turn,h] <;> rfl
  | report token =>
    cases h : s.resolve token <;> simp [drive,step,turn,h] <;> rfl

private abbrev Log := History Call Reply
private abbrev AnalystWithStartup := List Start → Analyst Call Reply

open Entropy (runTurns)

private def experiment (x : Input) (analyst : AnalystWithStartup) (n : Nat) :
    Compact.Sampler (List Start × State × Log) :=
  (startup x).bind fun (initial,s) =>
    (runTurns (step x) (analyst initial) n s []).map fun (t,h) => (initial,t,h)

private theorem continue_eq (x : Input) (analyst : Analyst Call Reply) (n : Nat) (s : State)
    (h : Log) (c : Compact.Cursor) :
    runTurns (drive x) analyst n s h c = (runTurns (step x) analyst n s h).run c := by
  induction n generalizing s h c with
  | zero => rfl
  | succ n ih =>
    cases hc : analyst h with
    | none => simp only [runTurns,hc]; rfl
    | some call =>
      simp only [runTurns,hc]
      change (drive x s call c >>= fun ((t,a),d) =>
        runTurns (drive x) analyst n t ((call,a)::h) d) = _
      change _ = ((step x s call).bind fun (t,a) => runTurns (step x) analyst n t ((call,a)::h)).run c
      rw [Compact.Sampler.run_bind,drive_eq]
      congr 1
      funext result
      obtain ⟨⟨t,a⟩,d⟩ := result
      exact ih t _ d

/-- Partial logical heap used only during startup. An owner is distinct
    from a client token; allocation installs a cell and appends a token. -/
private structure StartupHeap where
  cell : (i : Owner) → Option (BudgetSlot (Budget i))
  tokens : List (Option Owner)

private def StartupHeap.empty : StartupHeap := ⟨fun _ => none,[]⟩

private def StartupHeap.install (h : StartupHeap) (i : Owner) (slot : BudgetSlot (Budget i)) : StartupHeap :=
  ⟨fun j => if same : i = j then some (same ▸ slot) else h.cell j, h.tokens ++ [some i]⟩

private def StartupHeap.allocate (h : StartupHeap) (i : Owner) (slot : BudgetSlot (Budget i)) :
    Option (Start × StartupHeap) :=
  match h.cell i with
  | none => some (.handle h.tokens.length,h.install i slot)
  | some _ => none

private theorem StartupHeap.install_self (h : StartupHeap) (i : Owner) (slot : BudgetSlot (Budget i)) :
    (h.install i slot).cell i = some slot := by simp [install]

private theorem StartupHeap.install_other (h : StartupHeap) (i j : Owner) (slot : BudgetSlot (Budget i))
    (ne : i ≠ j) : (h.install i slot).cell j = h.cell j := by simp [install,ne]

private theorem StartupHeap.allocation (h h' : StartupHeap) (i : Owner) (slot : BudgetSlot (Budget i))
    (a : Start) (run : h.allocate i slot = some (a,h')) :
    h.cell i = none ∧ a = .handle h.tokens.length ∧ h'.cell i = some slot ∧
    (∀ j, i ≠ j → h'.cell j = h.cell j) ∧
    h'.tokens[h.tokens.length]?.join = some i ∧
    ∀ n, n < h.tokens.length → h'.tokens[n]? = h.tokens[n]? := by
  cases hc : h.cell i with
  | some old => simp [allocate,hc] at run
  | none =>
    simp only [allocate,hc,Option.some.injEq,Prod.mk.injEq] at run
    rcases run with ⟨rfl,rfl⟩
    refine ⟨rfl,rfl,h.install_self i slot,fun j ne => h.install_other i j slot ne,?_,?_⟩
    · simp [install]
    · intro n hn
      simp [install,List.getElem?_append_left,hn]

private def StartupHeap.Live (h : StartupHeap) : Prop :=
  ∀ i, some i ∈ h.tokens → ∃ slot, h.cell i = some slot

private theorem StartupHeap.empty_live : StartupHeap.empty.Live := by simp [Live,empty]

private theorem StartupHeap.allocation_live (h h' : StartupHeap) (i : Owner) (slot : BudgetSlot (Budget i))
    (a : Start) (live : h.Live) (run : h.allocate i slot = some (a,h')) : h'.Live := by
  obtain ⟨free,_,_,frame,_,_⟩ := h.allocation h' i slot a run
  have same : h' = h.install i slot := by
    simp only [allocate,free,Option.some.injEq,Prod.mk.injEq] at run
    exact run.2.symm
  intro j hj
  by_cases eq : i = j
  · subst j
    exact ⟨slot,same ▸ h.install_self i slot⟩
  · rw [same] at hj
    simp only [install,List.mem_append,List.mem_singleton,Option.some.injEq] at hj
    rw [frame j eq]
    exact live j (hj.resolve_right (Ne.symm eq))

private def StartupHeap.seal (h : StartupHeap) : Option State := do
  let first ← h.cell .first
  let second ← h.cell .second
  let filter ← h.cell .filter
  pure ⟨⟨first,second,filter⟩,h.tokens⟩

private theorem startupHeap_reachable :
    ∃ h₁ h₂ h₃,
      StartupHeap.empty.allocate .first fixedStart.initial = some (.handle 0,h₁) ∧
      h₁.allocate .second fixedStart.initial = some (.handle 1,h₂) ∧
      h₂.allocate .filter filterStart.initial = some (.handle 2,h₃) ∧
      h₁.Live ∧ h₂.Live ∧ h₃.Live ∧ h₃.seal = some (started 0).2 := by
  let h₁ := StartupHeap.empty.install .first fixedStart.initial
  let h₂ := h₁.install .second fixedStart.initial
  let h₃ := h₂.install .filter filterStart.initial
  have first : StartupHeap.empty.allocate .first fixedStart.initial = some (.handle 0,h₁) := rfl
  have second : h₁.allocate .second fixedStart.initial = some (.handle 1,h₂) := rfl
  have filter : h₂.allocate .filter filterStart.initial = some (.handle 2,h₃) := rfl
  have live₁ := StartupHeap.empty.allocation_live _ _ _ _ StartupHeap.empty_live first
  have live₂ := h₁.allocation_live _ _ _ _ live₁ second
  have live₃ := h₂.allocation_live _ _ _ _ live₂ filter
  exact ⟨_,_,_,first,second,filter,live₁,live₂,live₃,rfl⟩

/-- Run allocation in occurrence order. The ordinary draw runs between
    the two fixed allocations; it neither allocates nor binds a token. -/
private def referenceStartup (x : Input) : Buffered (List Start × State) := fun c => do
  let (a,h) ← StartupHeap.empty.allocate .first fixedStart.initial
  let (draw,d) ← (laplace.eval x.val).run c
  let (b,h) ← h.allocate .second fixedStart.initial
  let (f,h) ← h.allocate .filter filterStart.initial
  let s ← h.seal
  pure (([a,.ordinary (.mk .int draw),b,f],s),d)

private theorem referenceStartup_eq (x : Input) (c : Compact.Cursor) :
    referenceStartup x c = (startup x).run c := by
  obtain ⟨h₁,h₂,h₃,first,second,filter,_,_,_,sealed⟩ := startupHeap_reachable
  simp only [referenceStartup,first,startup,Compact.Sampler.map,Compact.Sampler.run_bind,Compact.Sampler.run_pure,
    Bind.bind,Option.bind]
  cases (laplace.eval x.val).run c with
  | none => rfl
  | some pair =>
    rcases pair with ⟨a,d⟩
    simp only [second,filter,sealed]
    rfl

private def runExperiment (x : Input) (analyst : AnalystWithStartup) (n : Nat) :
    Buffered (List Start × State × Log) := do
  let (initial,s) ← referenceStartup x
  let (t,h) ← runTurns (drive x) (analyst initial) n s []
  pure (initial,t,h)

private theorem runExperiment_eq (x : Input) (analyst : AnalystWithStartup) (n : Nat) (c : Compact.Cursor) :
    runExperiment x analyst n c = (experiment x analyst n).run c := by
  change (do
    let ((initial,s),d) ← referenceStartup x c
    let ((t,h),e) ← runTurns (drive x) (analyst initial) n s [] d
    pure ((initial,t,h),e)) = _
  rw [referenceStartup_eq]
  unfold experiment
  simp only [Compact.Sampler.map,Bind.bind,Compact.Sampler.run_bind,continue_eq]
  rfl

private def State.idle (s : State) : Prop := ∀ i, (s.owners.get i).busy = false

private theorem Owners.get_set (s : Owners) (i : Owner) (slot : BudgetSlot (Budget i)) :
    (s.set i slot).get i = slot := by
  cases i <;> rfl

private theorem slotStep_idle (charge : R → Request → Option R) (s : BudgetSlot R) (q : Request)
    (p : Compact.Sampler Value) (idle : s.busy = false) (c d : Compact.Cursor)
    (t : BudgetSlot R) (a : Reply) (h : (slotStep charge s q p).run c = some ((t,a),d)) :
    t.busy = false := by
  obtain ⟨n,busy,r⟩ := s
  change busy = false at idle
  subst busy
  unfold slotStep at h
  cases grant : charge r q with
  | none =>
    rw [reserveBudgetSlot_reject charge n r q grant] at h
    cases h
    rfl
  | some next =>
    rw [reserveBudgetSlot_accept charge n r next q grant] at h
    simp only [Compact.Sampler.map,Compact.Sampler.run_bind,Compact.Sampler.run_pure] at h
    cases hp : p.run c with
    | none => simp [hp,Bind.bind,Option.bind] at h
    | some pair =>
      obtain ⟨_,_⟩ := pair
      simp only [hp,Bind.bind,Option.bind,Option.some.injEq,Prod.mk.injEq] at h
      rw [← h.1.1]
      simp [finishBudgetSlot]

private theorem step_idle (x : Input) (s : State) (call : Call) (idle : s.idle)
    (c d : Compact.Cursor) (t : State) (a : Reply) (h : (step x s call).run c = some ((t,a),d)) :
    t.idle := by
  have run := (drive_eq x s call c).trans h
  cases call with
  | submit token q =>
    cases route : s.resolve token with
    | none =>
      simp only [drive,turn,route] at run
      cases run
      exact idle
    | some i =>
      simp only [drive,turn,route] at run
      change (slotDrive (charge i) (s.owners.get i) q ((request q).sampler x) c >>= _) = _ at run
      rw [slotDrive_eq] at run
      cases localRun : (slotStep (charge i) (s.owners.get i) q ((request q).sampler x)).run c with
      | none => simp [localRun,Bind.bind,Option.bind] at run
      | some out =>
        obtain ⟨⟨slot,reply⟩,rest⟩ := out
        have hslot := slotStep_idle _ _ _ _ (idle i) _ _ _ _ localRun
        rw [localRun] at run
        cases run
        intro j
        by_cases same : j = i
        · subst j
          rwa [Owners.get_set]
        · rw [Owners.get_set_other _ _ _ same]
          exact idle j
  | retain token =>
    cases route : s.resolve token <;> simp only [drive,turn,route] at run <;> cases run <;> exact idle
  | drop token =>
    cases route : s.resolve token <;> simp only [drive,turn,route] at run <;> cases run <;> exact idle
  | report token =>
    cases route : s.resolve token <;> simp only [drive,turn,route] at run <;> cases run <;> exact idle

private theorem runTurns_idle (x : Input) (analyst : Analyst Call Reply) (n : Nat)
    (s t : State) (h j : Log) (c d : Compact.Cursor) (idle : s.idle)
    (run : runTurns (drive x) analyst n s h c = some ((t,j),d)) : t.idle := by
  induction n generalizing s h c with
  | zero => cases run; exact idle
  | succ n ih =>
    cases decision : analyst h with
    | none => simp only [runTurns,decision] at run; cases run; exact idle
    | some call =>
      simp only [runTurns,decision] at run
      change (drive x s call c >>= _) = _ at run
      rw [drive_eq] at run
      cases hs : (step x s call).run c with
      | none => simp [hs,Bind.bind,Option.bind] at run
      | some out =>
        obtain ⟨⟨next,reply⟩,rest⟩ := out
        rw [hs] at run
        exact ih next _ rest (step_idle x s call idle _ _ _ _ hs) run

private theorem runExperiment_idle (x : Input) (analyst : AnalystWithStartup) (n : Nat)
    (initial : List Start) (t : State) (h : Log) (c d : Compact.Cursor)
    (run : runExperiment x analyst n c = some ((initial,t,h),d)) : t.idle := by
  change (do
    let ((initial,s),rest) ← referenceStartup x c
    let ((t,h),d) ← runTurns (drive x) (analyst initial) n s [] rest
    pure ((initial,t,h),d)) = _ at run
  rw [referenceStartup_eq] at run
  simp only [startup,Compact.Sampler.map,Compact.Sampler.run_bind,Compact.Sampler.run_pure] at run
  cases draw : (laplace.eval x.val).run c with
  | none => simp [draw,Bind.bind,Option.bind] at run
  | some out =>
    obtain ⟨a,rest⟩ := out
    simp only [draw,Bind.bind,Option.bind] at run
    cases ht : runTurns (drive x) (analyst (started a).1) n (started a).2 [] rest with
    | none => simp [ht] at run
    | some out =>
      obtain ⟨⟨next,log⟩,endCursor⟩ := out
      rw [ht] at run
      cases run
      exact runTurns_idle x _ n _ _ [] log rest endCursor (fun i => by cases i <;> rfl) ht

private theorem slotStep_normalized (charge : R → Request → Option R) (s : BudgetSlot R)
    (q : Request) (p : Compact.Sampler Value) (hp : p.Normalized) :
    (slotStep charge s q p).Normalized := by
  unfold slotStep
  obtain ⟨current,_ | ticket⟩ := reserveBudgetSlot charge s q
  · exact Compact.Sampler.pure_normalized _
  · exact Compact.Sampler.map_normalized _ _ hp

private theorem step_normalized (x : Input) (s : State) (call : Call) :
    (step x s call).Normalized := by
  cases call with
  | submit token q =>
    cases h : s.resolve token with
    | none => simp only [step,turn,h]; exact Compact.Sampler.pure_normalized _
    | some i =>
      simp only [step,turn,h]
      exact Compact.Sampler.map_normalized _ _
        (slotStep_normalized _ _ _ _ ((request q).normalized x))
  | retain token =>
    cases h : s.resolve token <;>
      simp only [step,turn,h] <;> exact Compact.Sampler.pure_normalized _
  | drop token =>
    cases h : s.resolve token <;>
      simp only [step,turn,h] <;> exact Compact.Sampler.pure_normalized _
  | report token =>
    cases h : s.resolve token <;>
      simp only [step,turn,h] <;> exact Compact.Sampler.pure_normalized _

private theorem runTurns_normalized (x : Input) (analyst : Analyst Call Reply) (n : Nat) (s : State) (h : Log) :
    (runTurns (step x) analyst n s h).Normalized := by
  induction n generalizing s h with
  | zero => exact Compact.Sampler.pure_normalized _
  | succ n ih =>
    cases hc : analyst h with
    | none => simp only [runTurns,hc]; exact Compact.Sampler.pure_normalized _
    | some call =>
      simp only [runTurns,hc]
      exact Compact.Sampler.normalized_bind _ _ (step_normalized x s call) fun (t,a) => ih t _

private theorem experiment_normalized (x : Input) (analyst : AnalystWithStartup) (n : Nat) :
    (experiment x analyst n).Normalized := by
  apply Compact.Sampler.normalized_bind
  · exact Compact.Sampler.map_normalized _ _ (laplace.normalized x.val x.property)
  · rintro ⟨initial,s⟩
    exact Compact.Sampler.map_normalized _ _ (runTurns_normalized x (analyst initial) n s [])

private theorem driverTrace (x : Input) (analyst : AnalystWithStartup) (n : Nat)
    (out : List Start × State × Log) (t : Sampling.Trace (experiment x analyst n).logical out)
    (tail : List Sampling.Byte) :
    Compact.viewResult (runExperiment x analyst n (Compact.cursor (t.val ++ tail))) = some (out,tail) := by
  rw [runExperiment_eq,(experiment x analyst n).refines,Compact.view_cursor]
  simpa only [List.nil_append] using (experiment x analyst n).extend t.property tail

/-- Resume from the exact state, history, and cursor returned by a prefix
    run. In particular the resumed driver does not repeat startup. -/
private theorem resumeExperiment (x : Input) (analyst : AnalystWithStartup) (n m : Nat)
    {c d : Compact.Cursor} {initial : List Start} {s : State} {h : Log}
    (prefixRun : runExperiment x analyst n c = some ((initial,s,h),d)) :
    runExperiment x analyst (n + m) c =
      (runTurns (drive x) (analyst initial) m s h d).map (fun ((t,j),e) => ((initial,t,j),e)) := by
  have split : runExperiment x analyst (n + m) = (do
    let (initial,s,h) ← runExperiment x analyst n
    let (t,j) ← runTurns (drive x) (analyst initial) m s h
    pure (initial,t,j)) := by
    simp only [runExperiment,Entropy.runTurns_add,bind_assoc,pure_bind]
  rw [split]
  change (runExperiment x analyst n c >>= _) = _
  rw [prefixRun]
  change (runTurns (drive x) (analyst initial) m s h d >>= _) = _
  cases runTurns (drive x) (analyst initial) m s h d <;> rfl

/-- Every finite cursor representation of the same logical prefix and
    suffix produces the same boundary observation, with that suffix still
    available for the next call. No equality of cursor representations is
    needed. -/
private theorem referenceBoundary (x : Input) (analyst : AnalystWithStartup) (n : Nat)
    (out : List Start × State × Log) (t : Sampling.Trace (experiment x analyst n).logical out)
    (tail : List Sampling.Byte) (c : Compact.Cursor) (linked : c.view = t.val ++ tail) :
    ∃ d, runExperiment x analyst n c = some (out,d) ∧ d.view = tail := by
  have observed : Compact.viewResult (runExperiment x analyst n c) = some (out,tail) := by
    rw [runExperiment_eq,(experiment x analyst n).refines,linked]
    simpa only [List.nil_append] using (experiment x analyst n).extend t.property tail
  cases run : runExperiment x analyst n c with
  | none => simp [run,Compact.viewResult] at observed
  | some ret =>
    obtain ⟨z,d⟩ := ret
    simp only [run,Compact.viewResult,Option.map_some,Option.some.injEq,Prod.mk.injEq] at observed
    exact ⟨d,by rw [observed.1],observed.2⟩

/-- Observe the executable driver on an IID stream. `used` is the exact
    consumed prefix: running on just that prefix leaves an empty cursor.
    `tail` constrains the still unused stream, not a second source. -/
private def driverEvent (x : Input) (analyst : AnalystWithStartup) (n : Nat)
    (out : List Start × State × Log) (tail : List Sampling.Byte) : Set Entropy.Stream :=
  {ω | ∃ used, ω ∈ Entropy.cylinder (used ++ tail) ∧
    Compact.viewResult (runExperiment x analyst n (Compact.cursor used)) = some (out,[])}

private theorem driverEvent_eq (x : Input) (analyst : AnalystWithStartup) (n : Nat)
    (out : List Start × State × Log) (tail : List Sampling.Byte) :
    driverEvent x analyst n out tail =
      ⋃ t : Sampling.Trace (experiment x analyst n).logical out, Entropy.cylinder (t.val ++ tail) := by
  ext ω
  constructor
  · rintro ⟨used,hω,ran⟩
    rw [runExperiment_eq] at ran
    exact Set.mem_iUnion.mpr ⟨⟨used,ran⟩,hω⟩
  · intro hω
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hω
    refine ⟨t.val,ht,?_⟩
    simpa only [List.append_nil] using driverTrace x analyst n out t []

private theorem driverEvent_measurable (x : Input) (analyst : AnalystWithStartup) (n : Nat)
    (out : List Start × State × Log) (tail : List Sampling.Byte) :
    MeasurableSet (driverEvent x analyst n out tail) := by
  let _ : Countable (Sampling.Trace (experiment x analyst n).logical out) :=
    Subtype.val_injective.countable
  rw [driverEvent_eq]
  exact MeasurableSet.iUnion fun t => Entropy.measurableSet_prefix (t.val ++ tail)

private theorem driverEvent_mass (x : Input) (analyst : AnalystWithStartup) (n : Nat)
    (out : List Start × State × Log) (tail : List Sampling.Byte) :
    Entropy.iid (driverEvent x analyst n out tail) =
      (experiment x analyst n).law out * Sampling.weight tail := by
  rw [driverEvent_eq]
  exact Entropy.trace_suffix _ (experiment x analyst n).logical_causal out tail

private noncomputable def driverLaw (x : Input) (analyst : AnalystWithStartup) (n : Nat) :
    Law (List Start × State × Log) :=
  fun out => Entropy.iid (driverEvent x analyst n out [])

private theorem driverLaw_eq (x : Input) (analyst : AnalystWithStartup) (n : Nat) :
    driverLaw x analyst n = (experiment x analyst n).law := by
  funext out
  simpa [driverLaw,Sampling.weight] using driverEvent_mass x analyst n out []

/-- One concrete interpreter, started without tokens or installed cells,
    gives a normalized joint observation at every finite horizon. Every
    completed run is idle, and conditioning on its joint observation does
    not change the unused source's cylinder masses. -/
private theorem driverReference (x : Input) (analyst : AnalystWithStartup) (n : Nat) :
    (driverLaw x analyst n).IsProbability ∧
    (∀ᵐ ω ∂Entropy.iid, ∃ out used, ω ∈ Entropy.cylinder used ∧
      (∀ tail (c : Compact.Cursor), c.view = used ++ tail → ∃ d,
        runExperiment x analyst n c = some (out,d) ∧ d.view = tail ∧
          ∀ m, runExperiment x analyst (n + m) c =
            (runTurns (drive x) (analyst out.1) m out.2.1 out.2.2 d).map
              (fun ((t,j),e) => ((out.1,t,j),e)))) ∧
    (∀ ω out, ω ∈ driverEvent x analyst n out [] → out.2.1.idle) ∧
    (∀ out tail, Entropy.iid (driverEvent x analyst n out tail) =
      driverLaw x analyst n out * Sampling.weight tail) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [driverLaw_eq]
    exact experiment_normalized x analyst n
  · filter_upwards [Entropy.ae_trace _ (experiment x analyst n).logical_causal
      (experiment_normalized x analyst n)] with ω hω
    obtain ⟨⟨initial,s,h⟩,t,ht⟩ := hω
    refine ⟨(initial,s,h),t.val,ht,?_⟩
    intro tail c linked
    obtain ⟨d,run,rest⟩ := referenceBoundary x analyst n _ t tail c linked
    exact ⟨d,run,rest,fun m => resumeExperiment x analyst n m run⟩
  · rintro ω ⟨initial,s,h⟩ ⟨used,_,ran⟩
    cases run : runExperiment x analyst n (Compact.cursor used) with
    | none => simp [run,Compact.viewResult] at ran
    | some result =>
      obtain ⟨⟨b,t,j⟩,d⟩ := result
      simp only [run,Compact.viewResult,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ran
      rcases ran with ⟨⟨rfl,rfl,rfl⟩,_⟩
      exact runExperiment_idle x analyst n b t j _ d run
  · rw [driverLaw_eq]
    exact driverEvent_mass x analyst n

/-- The observation of a second segment retains the entire history,
    including the part visible at the prefix boundary. -/
private def continuation (x : Input) (analyst : AnalystWithStartup) (m : Nat)
    (out : List Start × State × Log) : Compact.Sampler (State × Log) :=
  runTurns (step x) (analyst out.1) m out.2.1 out.2.2

/-- Observe the real reference driver, first on the exact prefix and then
    on a buffer containing both segments. The continuation receives the
    cursor returned by the first segment, not a separately sampled one. -/
private def resumedEvent (x : Input) (analyst : AnalystWithStartup) (n m : Nat)
    (out : List Start × State × Log) (next : State × Log) (tail : List Sampling.Byte) : Set Entropy.Stream :=
  {ω | ∃ used more d, ω ∈ Entropy.cylinder (used ++ (more ++ tail)) ∧
    Compact.viewResult (runExperiment x analyst n (Compact.cursor used)) = some (out,[]) ∧
    runExperiment x analyst n (Compact.cursor (used ++ more)) = some (out,d) ∧ d.view = more ∧
    Compact.viewResult (runTurns (drive x) (analyst out.1) m out.2.1 out.2.2 d) = some (next,[])}

private theorem resumedEvent_eq (x : Input) (analyst : AnalystWithStartup) (n m : Nat)
    (out : List Start × State × Log) (next : State × Log) (tail : List Sampling.Byte) :
    resumedEvent x analyst n m out next tail =
      ⋃ t : Sampling.Trace (experiment x analyst n).logical out,
        ⋃ u : Sampling.Trace (continuation x analyst m out).logical next,
          Entropy.cylinder (t.val ++ (u.val ++ tail)) := by
  ext ω
  constructor
  · rintro ⟨used,more,d,hω,prefixRun,_,remains,nextRun⟩
    rw [runExperiment_eq] at prefixRun
    rw [continue_eq,← continuation,(continuation x analyst m out).refines,remains] at nextRun
    exact Set.mem_iUnion.mpr ⟨⟨used,prefixRun⟩,Set.mem_iUnion.mpr ⟨⟨more,nextRun⟩,hω⟩⟩
  · intro hω
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hω
    obtain ⟨u,hu⟩ := Set.mem_iUnion.mp ht
    obtain ⟨d,actual,remains⟩ := referenceBoundary x analyst n out t u.val
      (Compact.cursor (t.val ++ u.val)) (Compact.view_cursor _)
    have prefixRun := driverTrace x analyst n out t []
    rw [List.append_nil] at prefixRun
    refine ⟨t.val,u.val,d,hu,prefixRun,actual,remains,?_⟩
    rw [continue_eq,← continuation,(continuation x analyst m out).refines,remains]
    exact u.property

/-- The very same traces also replay the longer executable run on every
    buffer with the consumed prefix and the specified unused suffix. -/
private theorem resumedEvent_replay (x : Input) (analyst : AnalystWithStartup) (n m : Nat)
    (out : List Start × State × Log) (next : State × Log) (tail : List Sampling.Byte)
    {ω : Entropy.Stream} (event : ω ∈ resumedEvent x analyst n m out next tail) :
    ∃ used, ω ∈ Entropy.cylinder (used ++ tail) ∧ ∀ c : Compact.Cursor,
      c.view = used ++ tail →
        Compact.viewResult (runExperiment x analyst (n + m) c) = some ((out.1,next.1,next.2),tail) := by
  rw [resumedEvent_eq] at event
  obtain ⟨t,ht⟩ := Set.mem_iUnion.mp event
  obtain ⟨u,hu⟩ := Set.mem_iUnion.mp ht
  refine ⟨t.val ++ u.val,by rwa [List.append_assoc],?_⟩
  intro c linked
  obtain ⟨d,first,rest⟩ := referenceBoundary x analyst n out t (u.val ++ tail) c
    (by simpa only [List.append_assoc] using linked)
  obtain ⟨initial,s,h⟩ := out
  have during : Compact.viewResult (runTurns (drive x) (analyst initial) m s h d) = some (next,tail) := by
    rw [continue_eq]
    change Compact.viewResult ((continuation x analyst m (initial,s,h)).run d) = _
    rw [Compact.Sampler.refines,rest]
    simpa only [List.nil_append] using (continuation x analyst m (initial,s,h)).extend u.property tail
  rw [resumeExperiment x analyst n m first]
  cases run : runTurns (drive x) (analyst initial) m s h d with
  | none => simp [run,Compact.viewResult] at during
  | some ret =>
    obtain ⟨⟨t,j⟩,e⟩ := ret
    simp only [run,Compact.viewResult,Option.map_some,Option.some.injEq,Prod.mk.injEq] at during
    simp only [Compact.viewResult,Option.map_some,during.1,during.2]

/-- On each positive-mass prefix observation, the conditional law of the
    resumed observation is the normalized continuation kernel. The last
    factor also leaves an IID source for a further resumption. -/
private theorem resumedEvent_mass (x : Input) (analyst : AnalystWithStartup) (n m : Nat)
    (out : List Start × State × Log) (next : State × Log) (tail : List Sampling.Byte) :
    Entropy.iid (resumedEvent x analyst n m out next tail) =
      driverLaw x analyst n out * ((continuation x analyst m out).law next * Sampling.weight tail) := by
  rw [resumedEvent_eq,driverLaw_eq]
  exact Entropy.trace_resume _ (experiment x analyst n).logical_causal out _
    (continuation x analyst m out).logical_causal next tail

private theorem continuation_normalized (x : Input) (analyst : AnalystWithStartup) (m : Nat)
    (out : List Start × State × Log) : (continuation x analyst m out).Normalized :=
  runTurns_normalized x (analyst out.1) m out.2.1 out.2.2

-- Match the four occurrences in the checked native map. Each live leaf uses
-- the repository's budget protocol. The ordinary leaf only reveals its startup draw.
private inductive Position where
  | first | ordinary | second | filter
  deriving DecidableEq

private def positions : List Position := [.first,.ordinary,.second,.filter]

private def Position.leaf : Position → RosterLeaf
  | .first | .second => firstLeaf
  | .ordinary => ⟨MixedRosterExecution.ordinary,rfl⟩
  | .filter => ⟨filterStart.packed,filterStart.key⟩

private noncomputable def child : Position → Protocol Input Request (Option Value)
  | .first | .second => (BudgetChildMode.fixed [(1,0)] fixedDPCharge).protocol request
  | .ordinary => ((laplace.postprocess fun a => some (Value.mk .int a)).reveal Request).protocol
  | .filter => (BudgetChildMode.filter odometer ((3 : Rat),(1 : Rat))
      (scalarDPFilterCharge (1/4))).protocol request

private theorem childPrivacy (i : Position) (dist : Metric.Distance key.M) (g : PrivacyGuarantee)
    (x y : Input)
    (mapped : (show key.Meas Value from i.leaf.property ▸ i.leaf.val.value).map dist = .ok g)
    (close : @MetricSpace.close key.D key.M key.domainInst key.metricInst key.spaceInst space.domain space.metric x.val y.val dist) :
    RosterLeafPrivacy (child i) x y g := by
  let builtin : key.Builtin := ⟨by decide,by decide⟩
  have fixedLeaf :=
    fixedDPStart_rosterLeaf (e := dist) request [(1,0)] (by intro b h; rw [List.mem_singleton.mp h]; decide)
  cases i with
  | first => exact fixedLeaf checked builtin g mapped x y close
  | second => exact fixedLeaf checked builtin g mapped x y close
  | ordinary =>
    have refines : key.MeasurementRefines (ordinary.value : key.Meas Value)
        (laplace.postprocess (Value.mk .int)) :=
      ⟨rfl,rfl,fun _ => rfl,fun z => (packMeasurement_eval_refines key .int laplace z).2⟩
    exact refines.encoded_rosterLeafPrivacy (fun a => some (Value.mk .int a)) x y dist g mapped close
  | filter =>
    exact scalarDPFilterStart_rosterLeaf request (3,1/4) (by decide +kernel) checked builtin g mapped x y close

private abbrev RoutedQuery := ConcurrentQuery Position Request
private abbrev RoutedReply := ConcurrentAnswer (Option Value)
private abbrev RoutedLog := History RoutedQuery RoutedReply

private noncomputable def routed := concurrentProtocol child fixedRosterCharge positions

private def read : Position → Option Request
  | .ordinary => some .answer
  | _ => none

private def initialView (ans : List (Option (Option Value))) : List Start :=
  [.handle 0,.ordinary ((ans[1]?.join.join).getD (.mk .int 0)),.handle 1,.handle 2]

private noncomputable def registry (ordinary : Value) (s : State) : routed.State :=
  ([],[⟨.first,s.owners.first.budget⟩,⟨.ordinary,some ordinary⟩,
    ⟨.second,s.owners.second.budget⟩,⟨.filter,s.owners.filter.budget.1⟩])

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem startup_routed (x : Input) :
    routed.startupStateLaw x (rosterStartupRequests read 0 positions) (rosterStartupVisible read positions) =
    Law.push (laplace.eval x.val).law fun a =>
      ([none,some (some (.mk .int a)),none,none],registry (.mk .int a) (started a).2) := by
  unfold routed
  rw [rosterStartupStateLaw_visible]
  have revealLaw : rosterStartupLeaf child x read .ordinary =
      Law.push (laplace.eval x.val).law (fun a =>
        (some (.mk .int a),some (some (.mk .int a)))) := by
    let showInt a := some (Value.mk .int a)
    have eq := revealProtocol_rosterStartupLeaf Request (fun z : Input => (laplace.eval z.val).map showInt)
      (laplace.postprocess showInt).reveal_probability child .ordinary rfl x read .answer rfl none
    rw [eq,Compact.Sampler.map_law_push,Compact.Sampler.map_law_push,Law.push_comp,Law.push_comp]
    rfl
  simp only [positions,rosterStartupLaw,revealLaw]
  rw [show rosterStartupLeaf child x read .first = Law.dirac ([(1,0)],none) from
      Law.dirac_push _ _,
    show rosterStartupLeaf child x read .second = Law.dirac ([(1,0)],none) from
      Law.dirac_push _ _,
    show rosterStartupLeaf child x read .filter = Law.dirac ((3,1),none) from
      Law.dirac_push _ _]
  simp only [Law.dirac_bind,Law.dirac_push,Law.push_comp,Law.bind_dirac,Function.comp_def]
  rfl

private def Owner.position : Owner → Nat
  | .first => 0
  | .second => 2
  | .filter => 3

private def State.spend (s : State) (i : Owner) (next : Budget i) : State :=
  {s with owners := s.owners.set i ⟨(s.owners.get i).generation + 1,false,next⟩}

private theorem State.spend_idle (s : State) (i : Owner) (next : Budget i) (idle : s.idle) :
    (s.spend i next).idle := by
  intro j
  by_cases same : j = i
  · subst j
    simp only [State.spend,Owners.get_set]
  · rw [State.spend,Owners.get_set_other _ _ _ same]
    exact idle j

-- Only an admitted submit needs a fresh answer from the private roster.
-- The full accounting successor of that submit is public before the draw.
private inductive Plan where
  | draw (owner : Owner) (q : Request) (next : State)
  | answer (next : State) (a : Reply)

private def plan (s : State) (call : Call) : Plan :=
  let publicTurn := fun () =>
    let (next,a) := turn (M := Id) (fun i _ => (s.owners.get i,.submitted none)) s call
    Plan.answer next a
  match call with
  | .submit token q => match s.resolve token with
    | none => publicTurn ()
    | some i => match charge i (s.owners.get i).budget q with
      | none => .answer s (.submitted none)
      | some next => .draw i q (s.spend i next)
  | _ => publicTurn ()

set_option maxHeartbeats 1600000 in
private theorem resolve_plan (s : State) (call : Call) (idle : s.idle) (x : Input)
    (ordinary : Value) :
    match plan s call with
    | .answer next a =>
        next.idle ∧ (step x s call).law = Law.dirac (next,a) ∧ registry ordinary next = registry ordinary s
    | .draw i q next =>
        next.idle ∧
        (step x s call).law = Law.push ((request q).sampler x).law (fun a => (next,.submitted (some a))) ∧
        routed.step x (registry ordinary s) (.inr (i.position,q)) =
          Law.push ((request q).sampler x).law (fun a => (registry ordinary next,some (.inr (some a)))) := by
  cases call with
  | retain token =>
    cases h : s.resolve token <;>
      simp only [plan,turn,step,h,State.retain] <;>
      exact ⟨idle,Compact.Sampler.pure_law_dirac _,rfl⟩
  | drop token =>
    cases h : s.resolve token <;>
      simp only [plan,turn,step,h,State.drop] <;>
      exact ⟨idle,Compact.Sampler.pure_law_dirac _,rfl⟩
  | report token =>
    cases h : s.resolve token <;>
      simp only [plan,turn,step,h] <;>
      exact ⟨idle,Compact.Sampler.pure_law_dirac _,rfl⟩
  | submit token q =>
    cases route : s.resolve token with
    | none =>
      simp only [plan,turn,step,route]
      exact ⟨idle,Compact.Sampler.pure_law_dirac _,rfl⟩
    | some i =>
      cases hs : s.owners.get i
      rename_i gen busy b
      have isIdle := idle i
      rw [hs] at isIdle
      change busy = false at isIdle
      subst busy
      cases cost : charge i b q with
      | none =>
        simp only [plan,route,hs,cost]
        refine ⟨idle,?_,trivial⟩
        simp only [step,turn,route,slotStep,hs,reserveBudgetSlot_reject _ _ _ _ cost]
        change (Compact.Sampler.map _ (Compact.Sampler.pure _)).law = _
        rw [Compact.Sampler.map_law_push,Compact.Sampler.pure_law_dirac,Law.dirac_push,← hs]
        have same : s.owners.set i (s.owners.get i) = s.owners := by
          cases i <;> cases s.owners <;> rfl
        simp only [same]
      | some next =>
        simp only [plan,route,hs,cost]
        refine ⟨s.spend_idle i next idle,?_,?_⟩
        · simp only [step,turn,route,slotStep,hs,reserveBudgetSlot_accept _ _ _ _ _ cost]
          change (Compact.Sampler.map _ (Compact.Sampler.map _ ((request q).sampler x))).law = _
          rw [Compact.Sampler.map_law_push,Compact.Sampler.map_law_push,Law.push_comp]
          simp only [Function.comp_def,State.spend,hs,finishBudgetSlot,ite_true]
        · cases i with
          | first =>
            change s.owners.first = _ at hs
            change fixedDPCharge b (request q).cost = some next at cost
            have hb : s.owners.first.budget = b := congrArg BudgetSlot.budget hs
            change Law.push ((child .first).step x s.owners.first.budget q) (fun (u,a) =>
              (registry ordinary (s.spend .first u),(some (.inr a) : RoutedReply))) = _
            rw [hb]
            simp only [child,BudgetChildMode.protocol,budgetProtocol,BudgetChildMode.fixed,cost,Law.push_comp]
            rfl
          | second =>
            change s.owners.second = _ at hs
            change fixedDPCharge b (request q).cost = some next at cost
            have hb : s.owners.second.budget = b := congrArg BudgetSlot.budget hs
            change Law.push ((child .second).step x s.owners.second.budget q) (fun (u,a) =>
              (registry ordinary (s.spend .second u),(some (.inr a) : RoutedReply))) = _
            rw [hb]
            simp only [child,BudgetChildMode.protocol,budgetProtocol,BudgetChildMode.fixed,cost,Law.push_comp]
            rfl
          | filter =>
            change s.owners.filter = _ at hs
            have hb : s.owners.filter.budget = b := congrArg BudgetSlot.budget hs
            change (scalarDPFilterCharge (1/4) b.1 (request q).cost).map
              (fun c => (c,(request q).publicMap :: b.2)) = some next at cost
            have hc := congrArg (Option.map Prod.fst) cost
            rw [Option.map_map] at hc
            change (scalarDPFilterCharge (1/4) b.1 (request q).cost).map id = some next.1 at hc
            rw [Option.map_id] at hc
            change scalarDPFilterCharge (1/4) b.1 (request q).cost = some next.1 at hc
            change Law.push ((child .filter).step x s.owners.filter.budget.1 q) (fun (u,a) =>
              (registry ordinary (s.spend .filter (u,[])),(some (.inr a) : RoutedReply))) = _
            rw [hb]
            simp only [child,BudgetChildMode.protocol,budgetProtocol,BudgetChildMode.filter,hc,Law.push_comp]
            rfl

private def routedReply : RoutedReply → Reply
  | some (.inr a) => .submitted a
  | _ => .submitted none

-- Replay is shared by the translated analyst and the final observation.
-- It uses public map replay to handle denials, token operations and reports.
private def replay (analyst : Analyst Call Reply) :
    Nat → State → Log → List RoutedReply → Option RoutedQuery × (State × Log)
  | 0, s, log, _ => (none,(s,log))
  | n+1, s, log, answers =>
    match analyst log with
    | none => (none,(s,log))
    | some call => match plan s call with
      | .answer next a => replay analyst n next ((call,a)::log) answers
      | .draw i q next => match answers with
        | [] => (some (.inr (i.position,q)),(s,log))
        | a::rest => replay analyst n next ((call,routedReply a)::log) rest

private theorem replayLaw (x : Input) (ordinary : Value) (analyst : Analyst Call Reply)
    (drive : Analyst RoutedQuery RoutedReply) (render : RoutedLog → State × Log)
    (n m : Nat) (room : n ≤ m) (s : State) (log : Log) (seen : RoutedLog) (idle : s.idle)
    (follows : ∀ tail : RoutedLog, (drive (tail ++ seen),render (tail ++ seen)) =
      replay analyst n s log (tail.reverse.map Prod.snd)) :
    (runTurns (step x) analyst n s log).law =
      (routed.run x drive m (registry ordinary s) seen).push render := by
  induction n generalizing m s log seen with
  | zero =>
    have stop : drive seen = none ∧ render seen = (s,log) := by
      simpa [replay] using follows []
    cases m <;> simp [runTurns,Protocol.run,stop.1,stop.2,Law.dirac_push,
      show (pure (s,log) : Compact.Sampler (State × Log)).law = Law.dirac (s,log) from
        Compact.Sampler.pure_law_dirac _]
  | succ n ih =>
    cases decision : analyst log with
    | none =>
      have stop : drive seen = none ∧ render seen = (s,log) := by
        simpa [replay,decision] using follows []
      cases m <;> simp [runTurns,decision,Protocol.run,stop.1,stop.2,Law.dirac_push,
        show (pure (s,log) : Compact.Sampler (State × Log)).law = Law.dirac (s,log) from
          Compact.Sampler.pure_law_dirac _]
    | some call =>
      have localStep := resolve_plan s call idle x ordinary
      simp only [runTurns,decision]
      change ((step x s call).bind (fun (t,a) =>
        runTurns (step x) analyst n t ((call,a)::log))).law = _
      rw [Compact.Sampler.bind_law]
      cases planned : plan s call with
      | answer next a =>
        rw [planned] at localStep
        obtain ⟨hIdle,law,eq⟩ := localStep
        rw [law,Law.dirac_bind,← eq]
        apply ih m (Nat.le_trans (Nat.le_succ _) room) next _ seen hIdle
        intro tail
        simpa only [replay,decision,planned] using follows tail
      | draw i q next =>
        rw [planned] at localStep
        obtain ⟨hIdle,law,routedLaw⟩ := localStep
        have pick : drive seen = some (.inr (i.position,q)) := by
          simpa only [List.nil_append,List.reverse_nil,List.map_nil,replay,decision,planned,Prod.mk.injEq] using
            (congrArg Prod.fst (follows []))
        cases m with
        | zero => omega
        | succ m =>
          rw [law,Protocol.run,pick]
          dsimp only
          rw [routedLaw,Law.push_bind_right,Law.push_bind,Law.push_bind]
          apply congrArg (Law.bind ((request q).sampler x).law)
          funext a
          let answer : RoutedReply := some (.inr (some a))
          let query : RoutedQuery := .inr (i.position,q)
          change (runTurns (step x) analyst n next ((call,routedReply answer)::log)).law =
            (routed.run x drive m (registry ordinary next) ((query,answer)::seen)).push render
          apply ih m (Nat.le_of_succ_le_succ room) next _ _ hIdle
          intro tail
          simpa only [List.append_assoc,List.singleton_append,List.reverse_append,List.reverse_singleton,
            List.map_cons,List.nil_append,replay,decision,planned] using follows (tail ++ [(query,answer)])

private def replayStartup (analyst : AnalystWithStartup) (n : Nat)
    (initial : List (Option (Option Value))) (h : RoutedLog) :=
  replay (analyst (initialView initial)) n (started 0).2 [] (h.reverse.map Prod.snd)

private noncomputable def routedView (x : Input) (analyst : AnalystWithStartup) (n : Nat) :=
  routed.startupView x (rosterStartupRequests read 0 positions) (rosterStartupVisible read positions)
    (fun b h => (replayStartup analyst n b h).1) n

private def recoverView (analyst : AnalystWithStartup) (n : Nat)
    (out : List (Option (Option Value)) × RoutedLog) : List Start × State × Log :=
  (initialView out.1,(replayStartup analyst n out.1 out.2).2)

set_option maxHeartbeats 1600000 in
private theorem experiment_replay (x : Input) (analyst : AnalystWithStartup) (n : Nat) :
    (experiment x analyst n).law = (routedView x analyst n).push (recoverView analyst n) := by
  unfold routedView
  rw [routed.startupView_bind,Law.push_bind_right,startup_routed,Law.push_bind]
  rw [experiment,Compact.Sampler.bind_law,startup,Compact.Sampler.map_law_push,Law.push_bind]
  simp only [Compact.Sampler.map_law_push]
  apply congrArg (Law.bind (laplace.eval x.val).law)
  funext a
  simp only [Function.comp_def,Law.push_comp]
  let initial := [none,some (some (Value.mk .int a)),none,none]
  have replayed :=
    replayLaw x (.mk .int a) (analyst (started a).1)
      (fun h => (replayStartup analyst n initial h).1) (fun h => (replayStartup analyst n initial h).2)
      n n le_rfl (started a).2 [] [] (fun i => by cases i <;> rfl)
      (fun tail => by simp only [List.append_nil]; rfl)
  rw [replayed,Law.push_comp]
  rfl

private theorem routedView_probability (x : Input) (analyst : AnalystWithStartup) (n : Nat) :
    (routedView x analyst n).IsProbability := by
  unfold routedView Protocol.startupView
  exact Law.push_probability _ (routed.view_probability x _ _) _

private theorem mapOnSpace (r : PackedMeasurement) (s : PackedSpace) (same : r.inputSpace = s)
    (distance : Metric.Distance r.input.M) :
    (r.onSpace s same).map (cast (congrArg (fun p : PackedSpace => Metric.Distance p.kind.M) same) distance) =
      r.value.map distance := by
  subst s
  rfl

/-- Apply every field of the exported successful map to the law of the
    experiment, including the startup view, transcript and accounting state.
    The translation uses the existing common-good proofs for the leaves. -/
private theorem exportedMap_privacy (r : PackedMeasurement) (same : r.inputSpace = space)
    (made : PackedMeasurement.compose roster = .ok r) (dist : Value) (raw : r.input.distance.denote)
    (decoded : dist.readDistance r.input = .ok raw) (g : PrivacyGuarantee)
    (mapped : ffiMeasureMap r dist = .ok (.mk .guarantee g))
    (x y : Input)
    (close : @MetricSpace.close key.D key.M key.domainInst key.metricInst key.spaceInst
      space.domain space.metric x.val y.val
      (cast (congrArg (fun p : PackedSpace => Metric.Distance p.kind.M) same)
        (cast r.input.distance_eq.symm raw)))
    (analyst : AnalystWithStartup) (n : Nat) :
    g.Holds (experiment x analyst n).law (experiment y analyst n).law := by
  let d := cast (congrArg (fun p : PackedSpace => Metric.Distance p.kind.M) same)
    (cast r.input.distance_eq.symm raw)
  have map : (r.onSpace space same).map d = .ok g :=
    (mapOnSpace r space same _).trans ((ffiMeasureMap_ok r dist raw decoded g).mp mapped)
  obtain ⟨costs,leafMap,mapEq⟩ := PackedMeasurement.listRoster_checkedMap space Position.leaf
    .first [.ordinary,.second,.filter] r made same d g map
  have bound : g.Holds (routedView x analyst n) (routedView y analyst n) := by
    rw [← mapEq]
    exact concurrent_composition_occurrences_startup_holds child x y costs .first .ordinary [.second,.filter]
      (fun i hi => childPrivacy i d (costs i) x y (leafMap i hi) close) read
      (fun b h => (replayStartup analyst n b h).1) n
  rw [experiment_replay,experiment_replay]
  exact g.push_sound _ _ _ bound (routedView_probability x analyst n) (routedView_probability y analyst n)

/-- The same successful ABI map bounds the reference driver's joint IID
    observation, for every supported analyst and finite horizon (including
    zero). No heap, ownership or source assumptions about native IO are
    used to construct this law. -/
private theorem driverMap_privacy (r : PackedMeasurement) (same : r.inputSpace = space)
    (made : PackedMeasurement.compose roster = .ok r) (dist : Value) (raw : r.input.distance.denote)
    (decoded : dist.readDistance r.input = .ok raw) (g : PrivacyGuarantee)
    (mapped : ffiMeasureMap r dist = .ok (.mk .guarantee g))
    (x y : Input)
    (close : @MetricSpace.close key.D key.M key.domainInst key.metricInst key.spaceInst
      space.domain space.metric x.val y.val
      (cast (congrArg (fun p : PackedSpace => Metric.Distance p.kind.M) same)
        (cast r.input.distance_eq.symm raw)))
    (analyst : AnalystWithStartup) (n : Nat) :
    g.Holds (driverLaw x analyst n) (driverLaw y analyst n) := by
  rw [driverLaw_eq,driverLaw_eq]
  exact exportedMap_privacy r same made dist raw decoded g mapped x y close analyst n

/-- The existing pure experiment, fed by bounded replay chunks rather
    than one contiguous buffer. The number of chunks is not capped. -/
private def chunkedDriverEvent (x : Input) (analyst : AnalystWithStartup) (n : Nat)
    (out : List Start × State × Log) (tail : List Sampling.Byte) : Set Entropy.Stream :=
  {ω | ∃ chunks : List (List Sampling.Byte),
    (∀ chunk ∈ chunks, chunk.length ≤ 4096) ∧
    ω ∈ Entropy.cylinder (chunks.flatten ++ tail) ∧
    (experiment x analyst n).replay [] chunks = some (out,[])}

/-- Replaying across another chunk segment resumes from the returned
    roster state, history and unused bytes, without drawing startup again. -/
private theorem chunkedDriver_resume (x : Input) (analyst : AnalystWithStartup) (n m : Nat)
    (chunks more : List (List Sampling.Byte)) (out : List Start × State × Log)
    (rest : List Sampling.Byte) (replayed : (experiment x analyst n).replay [] chunks = some (out,rest)) :
    (experiment x analyst (n+m)).replay [] (chunks ++ more) =
      ((continuation x analyst m out).replay rest more).map
        (fun ((s,h),tail) => ((out.1,s,h),tail)) := by
  rw [Compact.Sampler.replay_eq,List.nil_append] at replayed
  have extended := (experiment x analyst n).extend replayed more.flatten
  obtain ⟨initial,s,h⟩ := out
  let c := Compact.cursor (chunks.flatten ++ more.flatten)
  have observed : Compact.viewResult (runExperiment x analyst n c) = some ((initial,s,h),rest ++ more.flatten) := by
    rw [runExperiment_eq,(experiment x analyst n).refines,Compact.view_cursor]
    exact extended
  rw [Compact.Sampler.replay_eq,List.nil_append,List.flatten_append,
    Compact.Sampler.replay_eq,← Compact.view_cursor (chunks.flatten ++ more.flatten),
    ← (experiment x analyst (n+m)).refines,← runExperiment_eq]
  change Compact.viewResult (runExperiment x analyst (n+m) c) = _
  cases ran : runExperiment x analyst n c with
  | none => simp [ran,Compact.viewResult] at observed
  | some result =>
    obtain ⟨⟨b,t,j⟩,d⟩ := result
    simp only [ran,Compact.viewResult,Option.map_some,Option.some.injEq,Prod.mk.injEq] at observed
    rcases observed with ⟨⟨rfl,rfl,rfl⟩,tail⟩
    rw [resumeExperiment x analyst n m ran,continue_eq,← tail,← Compact.Sampler.refines]
    change Compact.viewResult (((continuation x analyst m (b,t,j)).run d).map _) = _
    cases (continuation x analyst m (b,t,j)).run d with
    | none => rfl
    | some result => obtain ⟨⟨v,l⟩,e⟩ := result; rfl

/-- info: '_private.tests.mixed_roster_execution.0.MixedRosterExecution.chunkedDriver_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chunkedDriver_resume

private theorem chunkedDriverEvent_eq (x : Input) (analyst : AnalystWithStartup) (n : Nat)
    (out : List Start × State × Log) (tail : List Sampling.Byte) :
    chunkedDriverEvent x analyst n out tail = driverEvent x analyst n out tail := by
  ext ω
  constructor
  · rintro ⟨chunks,_,mem,ran⟩
    rw [Compact.Sampler.replay_eq,List.nil_append] at ran
    refine ⟨chunks.flatten,mem,?_⟩
    rw [runExperiment_eq]
    exact ran
  · rintro ⟨used,mem,ran⟩
    let chunks := used.map fun b => [b]
    have flat : chunks.flatten = used := List.flatMap_singleton' used
    refine ⟨chunks,?_,by rwa [flat],?_⟩
    · intro chunk member
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp member
      simp
    · rw [runExperiment_eq] at ran
      rw [Compact.Sampler.replay_eq,List.nil_append,flat]
      exact ran

#print axioms chunkedDriverEvent_eq

/-- Reuse the existing ABI-map bound for the joint observation of the
    chunked pure driver. This is not an adapter for opaque runtime worlds. -/
private theorem chunkedDriverMap_privacy (r : PackedMeasurement) (same : r.inputSpace = space)
    (made : PackedMeasurement.compose roster = .ok r) (dist : Value) (raw : r.input.distance.denote)
    (decoded : dist.readDistance r.input = .ok raw) (g : PrivacyGuarantee)
    (mapped : ffiMeasureMap r dist = .ok (.mk .guarantee g))
    (x y : Input)
    (close : @MetricSpace.close key.D key.M key.domainInst key.metricInst key.spaceInst
      space.domain space.metric x.val y.val
      (cast (congrArg (fun p : PackedSpace => Metric.Distance p.kind.M) same)
        (cast r.input.distance_eq.symm raw)))
    (analyst : AnalystWithStartup) (n : Nat) :
    g.Holds (fun out => Entropy.iid (chunkedDriverEvent x analyst n out []))
      (fun out => Entropy.iid (chunkedDriverEvent y analyst n out [])) := by
  have eq (z : Input) : (fun out => Entropy.iid (chunkedDriverEvent z analyst n out [])) =
      driverLaw z analyst n := by
    funext out
    unfold driverLaw
    rw [chunkedDriverEvent_eq]
  rw [eq x,eq y]
  exact driverMap_privacy r same made dist raw decoded g mapped x y close analyst n

/-- info: '_private.tests.mixed_roster_execution.0.MixedRosterExecution.chunkedDriverMap_privacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chunkedDriverMap_privacy

private def witnessCalls : List Call :=
  [.retain 0,.submit 3 .declaredError,.submit 0 .answer,.drop 0,.submit 3 .answer,
    .submit 1 .answer,.submit 2 .answer,.submit 2 .answer,.submit 2 .answer,
    .submit 2 .answer,.report 2]

private def witnessAnalyst : AnalystWithStartup := fun _ h => witnessCalls[h.length]?
private def input : Input := ⟨(0 : Int),⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩⟩
private def requestTrace (q : Request) (x : Input) (a : Int)
    (trace : Sampling.Trace (laplace.eval x.val).logical a) :
    Sampling.Trace ((request q).sampler x).logical (render q a) :=
  ⟨trace.val, by
    change ((laplace.eval x.val).map (render q)).logical trace.val = _
    rw [Compact.Sampler.map,Compact.Sampler.logical_bind]
    change ((laplace.eval x.val).logical trace.val >>= fun (y,tail) =>
      (Compact.Sampler.pure (render q y)).logical tail) = _
    rw [trace.property]
    rfl⟩

private def shortTape : List Sampling.Byte := [255,128,255,128]

section ShortTrace
open Compact Compact.Sampler
open Sampling (Byte)

private theorem proposalTwo (b : Byte) (c d : Cursor) (h : c.read = some (b,d)) :
    (uniformProposal 2).run c = some (.inl ⟨b.val % 2,Nat.mod_lt _ (by decide)⟩,d) := by
  change (map (acceptBelow 2) (uniformBlock 1)).run c = _
  simp only [uniformBlock,map,pair,run_bind,run_pure,Option.bind_eq_bind,Option.bind_some,run_byte,h]
  change (some (acceptBelow 2 (appendByte ((0 : Fin 1),b)),d) : Option (Sum (Fin 2) Unit × Cursor)) = _
  unfold acceptBelow
  have accepted : 0 < 2 ∧ (appendByte ((0 : Fin 1),b)).val / 2 < 256 / 2 := by
    change 0 < 2 ∧ (b.val + 256 * 0) / 2 < 256 / 2
    have := b.isLt
    omega
  rw [dite_eq_left accepted]
  rfl

private theorem belowTwo (b : Byte) (c d : Cursor) (h : c.read = some (b,d)) :
    (uniformBelowRetry 2 (by decide)).run c = some (⟨b.val % 2,Nat.mod_lt _ (by decide)⟩,d) := by
  change loopRun (fun _ : Unit => uniformProposal 2) (uniformProposal_progress 2) () c = _
  rw [loopRun_eq (fun _ : Unit => uniformProposal 2) (uniformProposal_progress 2) () c, proposalTwo b c d h]

private theorem expUnitStops (c d : Cursor) (h : c.read = some (255,d)) :
    (expUnit 1 1 (by decide) (by decide)).run c = some (false,d) := by
  change loopRun (expUnitBody 1 1 (by decide)) (expUnitProgress 1 1 (by decide)) 1 c = _
  rw [loopRun_eq]
  have trial : (expTrial 1 1 (by decide) 1).run c = some (false,d) := by
    change (threshold 1 (uniformBelowRetry 2 (by decide))).run c = _
    simp only [threshold,map,run_bind,belowTwo _ _ _ h,Option.bind_eq_bind,Option.bind_some,run_pure]
    rfl
  simp only [expUnitBody,map,run_bind,trial,Option.bind_eq_bind,Option.bind_some,run_pure]
  rfl

private theorem geomStops (c d : Cursor) (h : c.read = some (255,d)) :
    (geometricExp 2 1 (by decide) (by decide)).run c = some (0,d) := by
  unfold geometricExp geometric geometricFrom
  change loopRun _ _ 0 c = _
  rw [loopRun_eq]
  have coin : (expCoin 2 1 (by decide)).run c = some (false,d) := by
    change ((expUnit 1 1 (by decide) (by decide)).bind _).run c = _
    simp only [run_bind,expUnitStops _ _ h,Option.bind_eq_bind,Option.bind_some]
    rfl
  simp only [geometricBody,map,run_bind,coin,Option.bind_eq_bind,Option.bind_some,run_pure]
  rfl

private theorem zeroResidue (c d : Cursor) (h : c.read = some (128,d)) :
    (laplaceResidue 2 1 1 (by decide) (by decide)).run c = some (0,d) := by
  change loopRun (fun _ : Unit => residueProposal 2 1 1 (by decide) (by decide))
    (residueProposal_progress 2 1 1 (by decide) (by decide)) () c = _
  rw [loopRun_eq]
  simp only [residueProposal,gate,map,run_bind,belowTwo _ _ _ h,Option.bind_eq_bind,Option.bind_some]
  rfl

private theorem zeroMagnitude (c d e : Cursor) (h : c.read = some (255,d)) (j : d.read = some (128,e)) :
    (laplaceMagnitude 1 1 (by decide) (by decide)).run c = some (0,e) := by
  change (map (fun ((k,u) : Nat × Fin 2) => k*2+u.val)
    (pair (geometricExp 2 1 (by decide) (by decide)) (laplaceResidue 2 1 1 (by decide) (by decide)))).run c = _
  simp only [map,pair,run_bind,geomStops _ _ h,zeroResidue _ _ j,Option.bind_eq_bind,Option.bind_some,run_pure]
  rfl

-- Each 255 stops the geometric block at zero; each 128 selects residue zero.
-- Replay the actual sampler's step equations, not a native_decide computation.
private theorem shortNoise : (discreteLaplace 1 1 (by decide) (by decide)).logical shortTape = some (0,[]) := by
  let c := cursor shortTape
  let d : Cursor := { c with pos := 1, valid := by decide }
  let e : Cursor := { c with pos := 2, valid := by decide }
  let f : Cursor := { c with pos := 3, valid := by decide }
  let g : Cursor := { c with pos := 4, valid := by decide }
  have h := zeroMagnitude c d e rfl rfl
  have j := zeroMagnitude e f g rfl rfl
  change viewResult ((discreteLaplace 1 1 (by decide) (by decide)).run c) = _
  simp only [discreteLaplace,pair,map,run_bind,h,j,Option.bind_eq_bind,Option.bind_some,run_pure]
  rfl

private def shortLaplaceTrace (x : Input) : Sampling.Trace (laplace.eval x.val).logical x.val :=
  ⟨shortTape,by
    let a : Int := x.val
    have shifted : (laplaceAt 1 1 (by decide) (by decide) a).logical shortTape = some (a,[]) := by
      change (map (fun z => a+z) (discreteLaplace 1 1 (by decide) (by decide))).logical shortTape = _
      rw [map,logical_bind]
      change ((discreteLaplace 1 1 (by decide) (by decide)).logical shortTape >>= fun (z,tail) =>
        (Sampler.pure (a+z)).logical tail) = _
      rw [shortNoise]
      change some (a+0,[]) = _
      rw [Int.add_zero]
    change (map (IntegerCarrier.release space.domain.carrierBounds)
      (laplaceAt 1 1 (by decide) (by decide) a)).logical shortTape = _
    rw [map,logical_bind]
    change ((laplaceAt 1 1 (by decide) (by decide) a).logical shortTape >>= fun (z,tail) =>
      (Sampler.pure (IntegerCarrier.release space.domain.carrierBounds z)).logical tail) = _
    rw [shifted]
    rfl⟩

end ShortTrace

private def tape := Compact.cursor (List.replicate 6 shortTape).flatten
private def witnessTape := Compact.cursor (tape.view ++ [3,5])

private def showStartup : Start → Option Nat × Option Int
  | .handle token => (some token,none)
  | .ordinary a => (none,a.as .int)

private def showReply : Reply → Nat
  | .retained 3 => 0
  | .submitted (some (.mk .bool false)) => 1
  | .submitted none => 2
  | .dropped => 3
  | .submitted (some (.mk .int 0)) => 4
  | .reported (.ok r) => if r.pureDP = some 3 then 5 else 6
  | _ => 6

private def startupWitness := do
  let ((initial,s,h),c) ← runExperiment input witnessAnalyst 0 witnessTape
  return (initial.map showStartup,s.tokens.length,h.length,c.pos)

private def expectedStartup : List (Option Nat × Option Int) :=
  [(some 0,none),(none,some 0),(some 1,none),(some 2,none)]

#guard startupWitness == some (expectedStartup,3,0,4)

private def witnessSummary (out : List Start × State × Log) (used : Nat) (rest : List Sampling.Byte) :=
  let (initial,s,h) := out
  (initial.map showStartup,h.reverse.map (showReply ∘ Prod.snd),
    (s.resolve 0).isNone,decide (s.resolve 3 = some Owner.first),
    s.owners.first.generation,s.owners.first.busy,s.owners.first.budget.length,
    s.owners.second.generation,s.owners.second.busy,s.owners.second.budget.length,
    s.owners.filter.generation,s.owners.filter.busy,s.owners.filter.budget.1,
    s.owners.filter.budget.2.length,used,rest)

private def witness := do
  let (out,c) ← runExperiment input witnessAnalyst witnessCalls.length witnessTape
  return witnessSummary out c.pos c.view

-- The failed result uses one draw and the first fixed slot. Its original
-- token and its retained token see the same exhausted slot. The other
-- fixed slot is independent. Exactly three filter calls are admitted.
#guard witness == some (expectedStartup,[0,1,2,3,2,4,4,4,4,2,5],
  true,true,1,false,0,1,false,0,3,false,(0,1),3,24,[3,5])

-- Split every draw across one-byte chunks. After two turns the retained
-- alias's declared error has completed, with one byte already prefetched
-- for the next admitted draw. The continuation must reuse that byte.
private def chunkedResumeWitness := do
  let bytes := witnessTape.view
  let p := experiment input witnessAnalyst 2
  let (out,rest) ← p.replay [] ((bytes.take 9).map fun b => [b])
  if rest != [255] then none else do
    let ((s,h),tail) ← (continuation input witnessAnalyst (witnessCalls.length - 2) out).replay
      rest ((bytes.drop 9).map fun b => [b])
    return witnessSummary (out.1,s,h) (bytes.length - tail.length) tail

#guard ((experiment input witnessAnalyst 0).replay [] [[255]]).isNone
#guard chunkedResumeWitness == witness

private abbrev FixedSlot := BudgetSlot (List (Rat × Rat))
private def spent : FixedSlot := ⟨1,false,[]⟩
private def reserved : FixedSlot := ⟨1,true,[]⟩
private abbrev World := Void IO.RealWorld

-- The real composed startup traverses all four leaves in occurrence order.
-- Its returned values and cursor are the ones produced by that traversal.
private theorem nativeStartup (r : PackedMeasurement) (made : PackedMeasurement.compose roster = .ok r) :
    ∃ inputKey : r.input = key, ∀ (x : Domain.Carrier key.D) v h w z u a,
      r.inputSpace.readMember v = .ok (show Domain.Carrier r.input.D from inputKey.symm ▸ x) →
      Entropy.openSource w = .ok h z →
      (ffiMeasureInvoke r v w = .ok a u ↔ ∃ xs c,
        let releases := (firstLeaf :: laterLeaves).map fun (leaf : RosterLeaf) =>
          (leaf.property ▸ leaf.val.value : key.Meas Value).eval x
        Release.Traverses h releases xs (Compact.cursor []) z c u ∧ a = .list xs.toArray) :=
  PackedMeasurement.ordered_invoke key firstLeaf laterLeaves r made

private theorem allocation_of_release {S : Type} (start : SerialChildRequest odometer S)
    (x : Input) (h : IO.FS.Handle) (c d : Compact.Cursor) (w u : World) (a : Value)
    (ret : (start.key ▸ start.packed.value : odometer.input.kind.Meas Value).eval x.val h c w =
      .ok (a,d) u) :
    ∃ cell, Std.Mutex.new start.initial w = .mk cell u ∧ a = .queryable (start.bind x cell) ∧ d = c := by
  rw [start.eval_allocated] at ret
  cases allocated : Std.Mutex.new start.initial w with
  | mk cell next =>
    rw [allocated] at ret
    cases ret
    exact ⟨cell,rfl,rfl,rfl⟩

private abbrev Slot (i : Owner) := BudgetSlot (Budget i)

-- Only the two checked requests in this experiment can authorize a write.
-- In particular a filter commit can append only a map from this catalogue.
private def allowedWrite (i : Owner) (s t : Slot i) : Prop :=
  ∃ q : Request, BudgetWrite (fun b (_ : Unit) => charge i b q) s t

private theorem commitAllowed (i : Owner) (s : Slot i) (idle : s.busy = false)
    (q : Request) (next : Budget i) (grant : charge i s.budget q = some next) :
    allowedWrite i s ⟨s.generation+1,true,next⟩ :=
  ⟨q,BudgetWrite.commit idle () grant⟩

private theorem finishAllowed (i : Owner) (generation : Nat) (budget : Budget i) :
    allowedWrite i ⟨generation,true,budget⟩ ⟨generation,false,budget⟩ :=
  ⟨.answer,BudgetWrite.finish generation budget⟩

-- For one observed old slot the contract permits only these three
-- possible successors, even though a filter ledger stores Lean functions.
private theorem allowedWrite_candidates (i : Owner) (s t : Slot i) (h : allowedWrite i s t) :
    t ∈ finishBudgetSlot s s.generation ::
      ([Request.answer,.declaredError].filterMap fun q =>
        (charge i s.budget q).map fun next => ⟨s.generation+1,true,next⟩) := by
  obtain ⟨q,write⟩ := h
  cases write with
  | commit idle cost grant =>
    apply List.mem_cons_of_mem
    exact List.mem_filterMap.mpr ⟨q,by cases q <;> simp,by rw [grant]; rfl⟩
  | finish generation budget =>
    simp [finishBudgetSlot]

private def heapScope : NativeHeapScope where
  tracks S := ∃ i : Owner, S = Slot i
  initial s := ∃ i : Owner, HEq s ((started 0).2.owners.get i)
  writes s t := ∃ (i : Owner) (old new : Slot i), HEq s old ∧ HEq t new ∧ allowedWrite i old new

private theorem heapTracks (i : Owner) : heapScope.tracks (Slot i) := ⟨i,rfl⟩

private theorem heapInitial (i : Owner) : heapScope.initial ((started 0).2.owners.get i) := ⟨i,HEq.rfl⟩

private structure NativeCells where
  cell : (i : Owner) → Std.Mutex (BudgetSlot (Budget i))
  distinct : ∀ i j, i ≠ j → ¬ NativeMutexSameRef (cell i) (cell j)
  distinctLocks : ∀ i j, i ≠ j → (cell i).mutex ≠ (cell j).mutex

private def NativeCells.handle (cells : NativeCells) (x : Input) : Owner → Value
  | .first => .queryable (fixedStart.bind x (cells.cell .first))
  | .second => .queryable (fixedStart.bind x (cells.cell .second))
  | .filter => .queryable (filterStart.bind x (cells.cell .filter))

private def NativeCells.Live (cells : NativeCells) (view : NativeHeapView) (s : State) (w : World) : Prop :=
  ∀ i, some i ∈ s.tokens → view.atMutex (cells.cell i) false (s.owners.get i) w

private def NativeCells.mutex (cells : NativeCells) (heap : NativeHeapStepsWithin view heapScope)
    (s : State) (i : Owner) : SerialMutexWithWrites (cells.cell i) (allowedWrite i) :=
  heap.mutex (heapTracks i) (fun old new h => ⟨i,old,new,HEq.rfl,HEq.rfl,h⟩)
    Slot cells.cell s.owners.get (fun j => j ≠ i ∧ some j ∈ s.tokens)
    (fun j _ => heapTracks j) (fun j h => cells.distinct i j (Ne.symm h.1))
    (fun j h => cells.distinctLocks i j (Ne.symm h.1))

private theorem State.live_of_resolve (s : State) (r : s.resolve token = some i) : some i ∈ s.tokens := by
  unfold State.resolve at r
  cases h : s.tokens[token]? with
  | none => simp [h] at r
  | some own =>
    have eq : own = some i := by simpa [h] using r
    exact List.mem_of_getElem? (h.trans (congrArg some eq))

private theorem NativeCells.entry (cells : NativeCells) (heap : NativeHeapStepsWithin view heapScope)
    (s : State) (i : Owner) (w : World) (live : some i ∈ s.tokens) (prior : cells.Live view s w) :
    (cells.mutex heap s i).atState (s.owners.get i) w := by
  change view.atMutex (cells.cell i) false (s.owners.get i) w ∧
    (∀ j, j ≠ i ∧ some j ∈ s.tokens → view.atMutex (cells.cell j) false (s.owners.get j) w)
  exact ⟨prior i live,fun j hj => prior j hj.2⟩

private theorem NativeCells.updated (cells : NativeCells) (heap : NativeHeapStepsWithin view heapScope)
    (s : State) (i : Owner) (w : World) (slot : BudgetSlot (Budget i))
    (after : (cells.mutex heap s i).atState slot w) :
    cells.Live view {s with owners := s.owners.set i slot} w := by
  change view.atMutex (cells.cell i) false slot w ∧
    (∀ j, j ≠ i ∧ some j ∈ s.tokens → view.atMutex (cells.cell j) false (s.owners.get j) w) at after
  intro j live
  by_cases eq : j = i
  · subst j
    rw [Owners.get_set]
    exact after.1
  · rw [Owners.get_set_other _ _ _ eq]
    exact after.2 j ⟨eq,live⟩

-- A finite prefix of the opened source. The first read may start after
-- a deterministic startup allocation, but is still at offset zero.
private structure SourceAt (w : World) (ω : Entropy.Stream) (used : Nat) (beforeRead : World → World := id) where
  handle : IO.FS.Handle
  after : World
  offset : Nat → World → Prop
  opened : Entropy.openSource w = .ok handle after
  zero : offset 0 (beforeRead after)
  reads : Entropy.RefillsWithin handle ω offset 4096 (Entropy.roundedRefill4096 used)

-- Primitive deployment evidence need only give one finite linear path;
-- the offset relation used by the buffered-driver theorem is derived.
private abbrev OpenReadChain (w : World) (ω : Entropy.Stream) (used : Nat)
    (beforeRead : World → World := id) := Entropy.nativeSourceSteps.OpenReadChain w ω used beforeRead

private theorem OpenReadChain.sourceAt {w : World} {ω : Entropy.Stream} {used : Nat}
    {beforeRead : World → World} (chain : OpenReadChain w ω used beforeRead) :
    Nonempty (SourceAt w ω used beforeRead) := by
  obtain ⟨h,after,opened,reads⟩ := chain
  obtain ⟨offset,zero,paths⟩ := Entropy.RefillChain4096.refillsWithin reads
  exact ⟨⟨h,after,offset,opened,zero,by simpa only [Nat.zero_add,Entropy.roundedRefill4096] using paths⟩⟩

private theorem SourceAt.openReadChain {w : World} {ω : Entropy.Stream} {used : Nat}
    {beforeRead : World → World} (src : SourceAt w ω used beforeRead) :
    OpenReadChain w ω used beforeRead := by
  refine ⟨src.handle,src.after,src.opened,?_⟩
  have fromOffset (n k : Nat) (u : World) (atK : src.offset k u)
      (fits : k+n*4096 ≤ Entropy.roundedRefill4096 used) :
      Entropy.RefillChain4096 src.handle ω n k u := by
    induction n generalizing k u with
    | zero => exact .done k u
    | succ n ih =>
      obtain ⟨v,path,atNext⟩ := Entropy.refillsWithin_4096_iff.mp src.reads k u atK (by omega)
      exact .next path (ih (k+4096) v atNext (by omega))
  exact fromOffset _ 0 _ src.zero (by simp [Entropy.roundedRefill4096])

private theorem openReadChain_iff {w : World} {ω : Entropy.Stream} {used : Nat} {beforeRead : World → World} :
    OpenReadChain w ω used beforeRead ↔ Nonempty (SourceAt w ω used beforeRead) :=
  ⟨OpenReadChain.sourceAt,fun ⟨src⟩ => src.openReadChain⟩

private theorem SourceAt.refillFrom {w : World} {ω : Entropy.Stream} {used : Nat}
    {beforeRead : World → World} (src : SourceAt w ω used beforeRead)
    (positive : 0 < used) : Entropy.RefillFrom beforeRead 4096 w ω := by
  have fits : 0 + 4096 ≤ Entropy.roundedRefill4096 used := by
    unfold Entropy.roundedRefill4096
    omega
  obtain ⟨u,path,_⟩ := src.reads 4096 0 (beforeRead src.after) src.zero le_rfl le_rfl fits
  exact ⟨src.handle,src.after,u,src.opened,path⟩

private theorem bytePower_lt {n m : Nat} (h : n < m) :
    (1 / 256 : ℝ≥0∞) ^ m < (1 / 256 : ℝ≥0∞) ^ n := by
  have a : 0 < (1 / 256 : NNReal) := by norm_num
  have b : (1 / 256 : NNReal) < 1 := by norm_num
  have gap := pow_lt_pow_right_of_lt_one₀ a b h
  simpa only [ENNReal.coe_pow, ENNReal.coe_div (by norm_num : (256 : NNReal) ≠ 0),
    ENNReal.coe_one, ENNReal.coe_ofNat] using (ENNReal.coe_lt_coe.mpr gap)

-- A short successful trace does not fix the unused bytes in its first
-- physical refill. Even on this one trace, a fixed full entry world cannot
-- realize the finite source premise almost surely.
private theorem SourceAt.not_ae_fixedWorld {w : World} {beforeRead : World → World}
    (bytes : List Sampling.Byte) (positive : 0 < bytes.length) (short : bytes.length < 4096) :
    ¬ (∀ᵐ ω ∂Entropy.iid, ω ∈ Entropy.cylinder bytes →
      Nonempty (SourceAt w ω bytes.length beforeRead)) := by
  intro h
  let ok := {ω | Entropy.RefillFrom beforeRead 4096 w ω}
  have same : Entropy.cylinder bytes ∩ ok =ᵐ[Entropy.iid] Entropy.cylinder bytes := by
    filter_upwards [h] with ω src
    exact ⟨fun m => m.1, fun m => ⟨m,(src m).some.refillFrom positive⟩⟩
  have bound := (measure_mono (μ := Entropy.iid) (Set.inter_subset_right (s := Entropy.cylinder bytes)
    (t := ok))).trans (Entropy.iid_refillFrom_le beforeRead 4096 w)
  rw [measure_congr same,Entropy.iid_prefix] at bound
  exact (not_le_of_gt (bytePower_lt short)) bound

private def EntropyFrame (P : World → Prop) : Prop :=
  (∀ w h u, Entropy.openSource w = .ok h u → P w → P u) ∧
  (∀ h req w bytes u, IO.FS.Handle.read h req w = .ok bytes u → P w → P u)

private theorem NativeCells.entropyFrame (cells : NativeCells) (heap : NativeHeapStepsWithin view heapScope)
    (io : NativeEntropyHeap (fun i => BudgetSlot (Budget i)) view) (s : State) (i : Owner)
    (slot : BudgetSlot (Budget i)) : EntropyFrame ((cells.mutex heap s i).atState slot) := by
  constructor
  · intro w h u opened prior
    exact ⟨io.openMutex i _ _ w h u opened prior.1,
      fun j named => io.openMutex j _ _ w h u opened (prior.2 j named)⟩
  · intro h req w bytes u read prior
    exact ⟨io.readMutex i _ _ h req w bytes u read prior.1,
      fun j named => io.readMutex j _ _ h req w bytes u read (prior.2 j named)⟩

private theorem SourceAt.release {r : Release A} {p : Compact.Sampler A} {w : World}
    {ω : Entropy.Stream} {keep : World → Prop} (a : A) (t : Sampling.Trace p.logical a)
    (src : SourceAt w ω t.val.length) (entry : keep w) (preserve : EntropyFrame keep)
    (follows : Entropy.FollowsWithin r p.logical 4096) (onTrace : ω ∈ Entropy.cylinder t.val) :
    ∃ u, runRelease r w = .ok a u ∧ keep u := by
  have finite := (src.reads.frame keep (preserve.2 src.handle)).ofRounded4096
  obtain ⟨d,u,k,run,_,_,_,atK⟩ := follows src.handle ω _ _ finite 0 0 (Compact.cursor []) src.after
    ⟨le_rfl,by simp⟩ ⟨⟨src.zero,preserve.1 w _ _ src.opened entry⟩,rfl⟩ a t onTrace (by simp)
  exact ⟨u,by rw [runRelease_open _ _ _ _ src.opened,run],atK.1.2⟩

private theorem laplaceBound (x : Input) : (laplace.eval x.val).RefillBound 4096 :=
  makeDiscreteLaplace_eval_refillBound space.domain space.metric 1 1 (by decide) (by decide) x.val

private theorem requestFollows (x : Input) (q : Request) :
    Entropy.FollowsWithin (((request q).key ▸ (request q).packed.value :
      odometer.input.kind.Meas Value).eval x.val) ((request q).sampler x).logical 4096 := by
  exact samplerRelease_followsWithin _ ((laplaceBound x).map (render q))

private def admitWorld (cells : NativeCells) (i : Owner) (q : Request) (w : World) : World :=
  match i with
  | .first => (reserveBudgetQuery (cells.cell .first) fixedDPCharge (request q).cost w).state
  | .second => (reserveBudgetQuery (cells.cell .second) fixedDPCharge (request q).cost w).state
  | .filter => resultWorld (odometer.reserve (· radius) (scalarDPFilterCharge (1/4))
      (cells.cell .filter) (request q).publicMap w)

private def submittedResult (val : Option Value) (w : World) : EST.Out UInt64 IO.RealWorld Value :=
  match val with
  | some a => .ok a w
  | none => .error (Error.code .failedFunction) w

private theorem fixedDenied (x : Input) (cell : Std.Mutex FixedSlot) (rt : SerialMutexWithWrites cell (allowedWrite .first))
    (q : Request) (slot : FixedSlot) (idle : slot.busy = false)
    (denied : fixedDPCharge slot.budget (request q).cost = none) (w : World) (entry : rt.atState slot w) :
    ∃ u, ffiQueryableEval (.queryable (fixedStart.bind x cell)) (request q).packed w =
      submittedResult none u ∧ rt.atState slot u := by
  let p := request q
  obtain ⟨u,hr⟩ := rt.reserve fixedDPCharge p.cost slot idle w entry
    (fun next grant => commitAllowed .first slot idle q next grant)
  rw [denied] at hr
  refine ⟨u,?_,hr.2⟩
  rw [ffiQueryableEval_bound]
  unfold EIO.adapt
  simp only [fixedStart,fixedDPStart,SerialChildRequest.fixed]
  rw [bindBudgetState_submit_apply _ _ _ _ _ _ _ (request q).key w]
  dsimp only
  rw [p.checked, p.prepared]
  simp only [hr.1]
  rfl

private theorem fixedAdmitted (x : Input) (cell : Std.Mutex FixedSlot) (rt : SerialMutexWithWrites cell (allowedWrite .first))
    (q : Request) (slot : FixedSlot) (idle : slot.busy = false)
    (next : List (Rat × Rat)) (accepted : fixedDPCharge slot.budget (request q).cost = some next)
    (w : World) (entry : rt.atState slot w) (ω : Entropy.Stream)
    (a : Value) (t : Sampling.Trace ((request q).sampler x).logical a) (onTrace : ω ∈ Entropy.cylinder t.val)
    (src : SourceAt (reserveBudgetQuery cell fixedDPCharge (request q).cost w).state ω t.val.length)
    (preserve : EntropyFrame (rt.atState ⟨slot.generation+1,true,next⟩)) :
    ∃ u, ffiQueryableEval (.queryable (fixedStart.bind x cell)) (request q).packed w =
      submittedResult (some a) u ∧ rt.atState ⟨slot.generation+1,false,next⟩ u := by
  let p := request q
  obtain ⟨v,hr⟩ := rt.reserve fixedDPCharge p.cost slot idle w entry
    (fun next grant => commitAllowed .first slot idle q next grant)
  rw [accepted] at hr
  obtain ⟨res,pending⟩ := hr
  have atReserve : (reserveBudgetQuery cell fixedDPCharge p.cost w).state = v := congrArg ST.Out.state res
  obtain ⟨z,draw,after⟩ := SourceAt.release a t (atReserve ▸ src) pending preserve (requestFollows x q) onTrace
  obtain ⟨u,finish,done⟩ := rt.finish (slot.generation+1) next z after (finishAllowed .first _ _)
  refine ⟨u,?_,done⟩
  rw [ffiQueryableEval_bound]
  unfold EIO.adapt
  simp only [fixedStart,fixedDPStart,SerialChildRequest.fixed]
  rw [bindBudgetState_submit_apply _ _ _ _ _ _ _ (request q).key w]
  dsimp only
  rw [p.checked, p.prepared]
  simp only [res]
  rw [draw]
  dsimp only
  rw [finish]
  rfl

private abbrev FilterBudget := (Rat × Rat) × List odometer.ChildMap

private theorem filterDenied (x : Input) (cell : Std.Mutex (BudgetSlot FilterBudget))
    (rt : SerialMutexWithWrites cell (allowedWrite .filter)) (q : Request) (slot : BudgetSlot FilterBudget) (idle : slot.busy = false)
    (denied : charge .filter slot.budget q = none) (w : World) (entry : rt.atState slot w) :
    ∃ u, ffiQueryableEval (.queryable (filterStart.bind x cell)) (request q).packed w =
      submittedResult none u ∧ rt.atState slot u := by
  let p := request q
  let pay := scalarDPFilterCharge (1/4)
  change (pay slot.budget.1 p.cost).map (fun next => (next,p.publicMap :: slot.budget.2)) = none at denied
  have hd := Option.map_eq_none_iff.mp denied
  obtain ⟨u,denied,done⟩ := odometer.serial_denyWithWrites x.val x.property (· radius) pay cell rt p.packed p.key
    p.checked slot idle p.cost p.prepared hd w entry
  refine ⟨u,?_,done⟩
  rw [ffiQueryableEval_bound]
  simp only [filterStart,scalarDPFilterStart,SerialChildRequest.filter,PackedOdometer.bindFilterState_submit]
  unfold EIO.adapt
  rw [denied]
  rfl

private theorem filterAdmitted (x : Input) (cell : Std.Mutex (BudgetSlot FilterBudget))
    (rt : SerialMutexWithWrites cell (allowedWrite .filter)) (q : Request) (slot : BudgetSlot FilterBudget) (idle : slot.busy = false)
    (next : FilterBudget) (accepted : charge .filter slot.budget q = some next)
    (w : World) (entry : rt.atState slot w) (ω : Entropy.Stream)
    (a : Value) (t : Sampling.Trace ((request q).sampler x).logical a) (onTrace : ω ∈ Entropy.cylinder t.val)
    (src : SourceAt (resultWorld (odometer.reserve (· radius) (scalarDPFilterCharge (1/4))
      cell (request q).publicMap w)) ω t.val.length)
    (preserve : EntropyFrame (rt.atState ⟨slot.generation+1,true,next⟩)) :
    ∃ u, ffiQueryableEval (.queryable (filterStart.bind x cell)) (request q).packed w =
      submittedResult (some a) u ∧ rt.atState ⟨slot.generation+1,false,next⟩ u := by
  let p := request q
  let pay := scalarDPFilterCharge (1/4)
  change (pay slot.budget.1 p.cost).map (fun rem => (rem,p.publicMap :: slot.budget.2)) = some next at accepted
  cases granted : pay slot.budget.1 p.cost with
  | none => rw [granted] at accepted; contradiction
  | some rem =>
    rw [granted] at accepted
    have eq : (rem,p.publicMap :: slot.budget.2) = next := Option.some.inj accepted
    subst next
    have acceptedRequest : charge .filter slot.budget q = some (rem,p.publicMap :: slot.budget.2) := by
      change (pay slot.budget.1 p.cost).map (fun n => (n,p.publicMap :: slot.budget.2)) = _
      rw [granted]
      rfl
    obtain ⟨v,res,pending,finish⟩ := odometer.serial_admitWithWrites x.val x.property (· radius) pay cell rt p.packed p.key
      p.checked slot idle p.cost rem p.prepared granted w entry
      (commitAllowed .filter slot idle q _ acceptedRequest) (finishAllowed .filter _ _)
    have atReserve : resultWorld (odometer.reserve (· radius) pay cell p.publicMap w) = v :=
      congrArg resultWorld res
    obtain ⟨z,draw,after⟩ := SourceAt.release a t (atReserve ▸ src) pending preserve (requestFollows x q) onTrace
    have framed : rt.atState ⟨slot.generation+1,true,(rem,p.publicMap :: slot.budget.2)⟩
        (resultWorld (runRelease ((p.key ▸ p.packed.value : odometer.input.kind.Meas Value).eval x.val) v)) := by
      rw [draw]
      exact after
    obtain ⟨u,ret,done,_⟩ := finish framed
    refine ⟨u,?_,done⟩
    rw [ffiQueryableEval_bound]
    simp only [filterStart,scalarDPFilterStart,SerialChildRequest.filter,PackedOdometer.bindFilterState_submit]
    unfold EIO.adapt
    rw [ret,draw]
    rfl

private theorem nativeDenied (cells : NativeCells) (heap : NativeHeapStepsWithin view heapScope)
    (x : Input) (s : State) (q : Request) (i : Owner) (live : some i ∈ s.tokens)
    (idle : s.idle) (denied : charge i (s.owners.get i).budget q = none)
    (w : World) (entry : cells.Live view s w) :
    ∃ u, ffiQueryableEval (cells.handle x i) (request q).packed w = submittedResult none u ∧
      cells.Live view s u := by
  have rtEntry := cells.entry heap s i w live entry
  have unchanged : {s with owners := s.owners.set i (s.owners.get i)} = s := by
    cases s with
    | mk owners tokens => cases i <;> cases owners <;> rfl
  obtain ⟨u,ret,done⟩ : ∃ u, ffiQueryableEval (cells.handle x i) (request q).packed w =
      submittedResult none u ∧ (cells.mutex heap s i).atState (s.owners.get i) u := by
    cases i
    · exact fixedDenied x _ _ q _ (idle _) denied w rtEntry
    · exact fixedDenied x _ _ q _ (idle _) denied w rtEntry
    · exact filterDenied x _ _ q _ (idle _) denied w rtEntry
  exact ⟨u,ret,unchanged ▸ cells.updated heap s i u (s.owners.get i) done⟩

private theorem nativeAdmitted (cells : NativeCells) (heap : NativeHeapStepsWithin view heapScope)
    (io : NativeEntropyHeap (fun i => BudgetSlot (Budget i)) view) (x : Input) (s : State) (q : Request) (i : Owner) (live : some i ∈ s.tokens)
    (idle : s.idle) (next : Budget i) (accepted : charge i (s.owners.get i).budget q = some next)
    (w : World) (entry : cells.Live view s w) (ω : Entropy.Stream)
    (a : Value) (t : Sampling.Trace ((request q).sampler x).logical a) (onTrace : ω ∈ Entropy.cylinder t.val)
    (src : SourceAt (admitWorld cells i q w) ω t.val.length) :
    ∃ u, ffiQueryableEval (cells.handle x i) (request q).packed w = submittedResult (some a) u ∧
      cells.Live view (s.spend i next) u := by
  have rtEntry := cells.entry heap s i w live entry
  obtain ⟨u,ret,done⟩ : ∃ u, ffiQueryableEval (cells.handle x i) (request q).packed w =
      submittedResult (some a) u ∧
      (cells.mutex heap s i).atState ⟨(s.owners.get i).generation+1,false,next⟩ u := by
    have preserve := cells.entropyFrame heap io s i ⟨(s.owners.get i).generation+1,true,next⟩
    cases i
    · exact fixedAdmitted x _ _ q _ (idle _) next accepted w rtEntry ω a t onTrace src preserve
    · exact fixedAdmitted x _ _ q _ (idle _) next accepted w rtEntry ω a t onTrace src preserve
    · exact filterAdmitted x _ _ q _ (idle _) next accepted w rtEntry ω a t onTrace src preserve
  exact ⟨u,ret,cells.updated heap s i u _ done⟩

private theorem nativeReport (cells : NativeCells) (heap : NativeHeapStepsWithin view heapScope)
    (x : Input) (s : State) (i : Owner) (live : some i ∈ s.tokens)
    (w : World) (entry : cells.Live view s w) :
    ∃ u, (match report s i with
      | .reported loss => ffiOdometerPrivacyLoss (cells.handle x i) (.mk .nat 1) w =
          EIO.ofExcept ((loss.map Value.realizedLoss).mapError Error.code) u
      | _ => ffiOdometerPrivacyLoss (cells.handle x i) (.mk .nat 1) w = .error (Error.code .type) u) ∧
      cells.Live view s u := by
  cases i with
  | first => exact ⟨w,rfl,entry⟩
  | second => exact ⟨w,rfl,entry⟩
  | filter =>
    let rt := cells.mutex heap s .filter
    obtain ⟨u,result,_,done⟩ := odometer.ffiFilterReport_at radius x.val x.property
      (scalarDPFilterCharge (1/4)) (cells.cell .filter) rt (s.owners.get .filter) (.mk .nat 1)
      (1 : Nat) rfl rfl w (cells.entry heap s .filter w live entry)
    refine ⟨u,result,?_⟩
    intro j hj
    change view.atMutex (cells.cell .filter) false (s.owners.get .filter) u ∧
      (∀ j, j ≠ .filter ∧ some j ∈ s.tokens → view.atMutex (cells.cell j) false (s.owners.get j) u) at done
    by_cases same : j = .filter
    · subst j
      exact done.1
    · exact done.2 j ⟨same,hj⟩

private def State.count (s : State) (i : Owner) : Nat :=
  s.tokens.countP fun o => decide (o = some i)

private theorem State.count_pos (s : State) (r : s.resolve token = some i) : 0 < s.count i :=
  List.countP_pos_iff.mpr ⟨some i,s.live_of_resolve r,by simp⟩

private theorem State.count_retain (s : State) (i j : Owner) :
    (s.retain i).count j = s.count j + if i = j then 1 else 0 := by
  simp [State.count,State.retain]

private theorem State.count_drop (s : State) (r : s.resolve token = some i) (j : Owner) :
    (s.drop token).count j = s.count j - if i = j then 1 else 0 := by
  have found : s.tokens[token]? = some (some i) := by
    unfold State.resolve at r
    cases h : s.tokens[token]? <;> simp_all
  obtain ⟨inBounds,equal⟩ := List.getElem?_eq_some_iff.mp found
  simp [State.count,State.drop,List.countP_set inBounds,equal]

private def NativeCells.Owns (cells : NativeCells) (x : Input) (refs : NativeReferences (Owner × Value))
    (s : State) (w : World) : Prop :=
  ∀ i, refs.references (i,cells.handle x i) (s.count i) w

-- Retain and release are the host's reference-counting primitives. Only
-- still-live cells are observed after dropping a token. Logical history
-- may retain its last accounting state even if the host reclaims the cell.
private def RefFrame (cells : NativeCells) (view : NativeHeapView) (x : Input)
    (refs : NativeReferences (Owner × Value)) (s t : State) (i : Owner) (w u : World) : Prop :=
  cells.Live view t u ∧
    ∀ j, j ≠ i → refs.references (j,cells.handle x j) (s.count j) w →
      refs.references (j,cells.handle x j) (s.count j) u

private theorem nativeRetain (cells : NativeCells) (view : NativeHeapView) (x : Input)
    (refs : NativeReferences (Owner × Value)) (s : State) (token : Nat) (i : Owner) (r : s.resolve token = some i)
    (w u : World) (own : cells.Owns x refs s w)
    (call : refs.retain (i,cells.handle x i) w u) (frame : RefFrame cells view x refs s (s.retain i) i w u) :
    (s.retain i).resolve s.tokens.length = some i ∧ cells.Live view (s.retain i) u ∧
      cells.Owns x refs (s.retain i) u := by
  refine ⟨s.resolve_retain i,frame.1,?_⟩
  intro j
  rw [s.count_retain]
  by_cases same : j = i
  · subst j
    have positive := s.count_pos r
    cases n : s.count i with
    | zero => omega
    | succ k =>
      simp only [ite_true]
      exact refs.retained _ k w u (n ▸ own i) call
  · simpa only [ite_eq_right (Ne.symm same),Nat.add_zero] using frame.2 j same (own j)

private theorem nativeDrop (cells : NativeCells) (view : NativeHeapView) (x : Input)
    (refs : NativeReferences (Owner × Value)) (s : State) (token : Nat) (i : Owner) (r : s.resolve token = some i)
    (w u : World) (own : cells.Owns x refs s w)
    (call : refs.release (i,cells.handle x i) w u) (frame : RefFrame cells view x refs s (s.drop token) i w u) :
    (s.drop token).resolve token = none ∧ cells.Live view (s.drop token) u ∧ cells.Owns x refs (s.drop token) u := by
  refine ⟨s.resolve_drop token,frame.1,?_⟩
  intro j
  rw [s.count_drop r]
  by_cases same : j = i
  · subst j
    have positive := s.count_pos r
    cases n : s.count i with
    | zero => omega
    | succ k =>
      simp only [ite_true,Nat.add_sub_cancel]
      exact refs.released _ k w u (n ▸ own i) call
  · simpa only [ite_eq_right (Ne.symm same),Nat.sub_zero] using frame.2 j same (own j)

private def reportResult (loss : Except Error RealizedPrivacyLoss) (w : World) :
    EST.Out UInt64 IO.RealWorld Value :=
  EIO.ofExcept ((loss.map Value.realizedLoss).mapError Error.code) w

private theorem reportResult_world (loss : Except Error RealizedPrivacyLoss) (w : World) :
    resultWorld (reportResult loss w) = w := by cases loss <;> rfl

-- Invalid logical tokens are rejected by the client before crossing the ABI.
-- Retention has an abstract host event. The token and closure mapping is fixed
-- by startup and the logical token list.
private def NativeCall (cells : NativeCells) (x : Input) (refs : NativeReferences (Owner × Value))
    (s : State) (call : Call) (a : Reply) (w u : World) : Prop :=
  let token := match call with
    | .submit token _ | .retain token | .drop token | .report token => token
  match s.resolve token with
  | none => a = .invalidToken ∧ u = w
  | some i => match call with
    | .submit _ q => ∃ v, a = .submitted v ∧
        ffiQueryableEval (cells.handle x i) (request q).packed w = submittedResult v u
    | .retain _ => a = .retained s.tokens.length ∧ refs.retain (i,cells.handle x i) w u
    | .drop _ => a = .dropped ∧ refs.release (i,cells.handle x i) w u
    | .report _ =>
      a = report s i ∧ (match report s i with
        | .reported loss => ffiOdometerPrivacyLoss (cells.handle x i) (.mk .nat 1) w = reportResult loss u
        | _ => ffiOdometerPrivacyLoss (cells.handle x i) (.mk .nat 1) w = .error (Error.code .type) u)

private structure NativePort (cells : NativeCells) (view : NativeHeapView) (x : Input)
    (refs : NativeReferences (Owner × Value)) (reachable : State → World → Prop) : Prop where
  retain : ∀ s w token i, reachable s w → s.resolve token = some i →
    ∃ u, refs.retain (i,cells.handle x i) w u
  drop : ∀ s w token i, reachable s w → s.resolve token = some i →
    ∃ u, refs.release (i,cells.handle x i) w u
  retainFrame : ∀ s w u token i, reachable s w → s.resolve token = some i →
    refs.retain (i,cells.handle x i) w u → RefFrame cells view x refs s (s.retain i) i w u
  dropFrame : ∀ s w u token i, reachable s w → s.resolve token = some i →
    refs.release (i,cells.handle x i) w u → RefFrame cells view x refs s (s.drop token) i w u
  submitTokens : ∀ s q i a w u, reachable s w → some i ∈ s.tokens →
    ffiQueryableEval (cells.handle x i) (request q).packed w = submittedResult a u →
    cells.Owns x refs s w → cells.Owns x refs s u
  reportTokens : ∀ s token w u a, reachable s w → s.resolve token ≠ none →
    NativeCall cells x refs s (.report token) a w u →
    cells.Owns x refs s w → cells.Owns x refs s u

private inductive Pick (x : Input) (ω : Entropy.Stream) : Plan → State → Reply → Prop where
  | answer (s : State) (a : Reply) : Pick x ω (.answer s a) s a
  | draw (i : Owner) (q : Request) (s : State) (a : Value)
      (t : Sampling.Trace ((request q).sampler x).logical a) (onTrace : ω ∈ Entropy.cylinder t.val) :
      Pick x ω (.draw i q s) s (.submitted (some a))

-- Each source obligation is limited to one reached admitted turn and its
-- rounded refill horizon. The supplied stream is associated with this
-- session, including bytes fetched and then discarded by runRelease.
private def TurnSource (cells : NativeCells) (x : Input)
    (s : State) (call : Call) (w : World) (ω : Entropy.Stream) : Prop :=
  match call with
  | .submit token q => ∀ i, s.resolve token = some i → ∀ next,
      charge i (s.owners.get i).budget q = some next →
      ∀ a (t : Sampling.Trace ((request q).sampler x).logical a), ω ∈ Entropy.cylinder t.val →
      Nonempty (SourceAt (admitWorld cells i q w) ω t.val.length)
  | _ => True

set_option maxHeartbeats 1100000 in
private theorem nativeTurn (cells : NativeCells) (heap : NativeHeapStepsWithin view heapScope)
    (io : NativeEntropyHeap (fun i => BudgetSlot (Budget i)) view) (x : Input) (refs : NativeReferences (Owner × Value)) (port : NativePort cells view x refs reachable)
    (s t : State) (call : Call) (a : Reply) (w : World)
    (atEntry : reachable s w) (entry : cells.Live view s w) (own : cells.Owns x refs s w)
    (idle : s.idle) (ω : Entropy.Stream) (picked : Pick x ω (plan s call) t a)
    (source : TurnSource cells x s call w ω) :
    ∃ u, NativeCall cells x refs s call a w u ∧ cells.Live view t u ∧ cells.Owns x refs t u := by
  cases call with
  | submit token q =>
    cases route : s.resolve token with
    | none =>
      simp only [plan,turn,route] at picked
      cases picked
      exact ⟨w,by simp [NativeCall,route],entry,own⟩
    | some i =>
      have live := s.live_of_resolve route
      cases grant : charge i (s.owners.get i).budget q with
      | none =>
        simp only [plan,route,grant] at picked
        cases picked
        obtain ⟨u,done,after⟩ := nativeDenied cells heap x s q i live idle grant w entry
        exact ⟨u,by simpa only [NativeCall,route] using ⟨none,rfl,done⟩,
          after,port.submitTokens s q i none w u atEntry live done own⟩
      | some next =>
        simp only [plan,route,grant] at picked
        cases picked with
        | draw _ _ _ v t onTrace =>
          obtain ⟨src⟩ := source i route next grant v t onTrace
          obtain ⟨u,done,after⟩ := nativeAdmitted cells heap io x s q i live idle next grant w entry ω v t onTrace src
          exact ⟨u,by simpa only [NativeCall,route] using ⟨some v,rfl,done⟩,
            after,port.submitTokens s q i (some v) w u atEntry live done own⟩
  | retain token =>
    cases route : s.resolve token with
    | none =>
      simp only [plan,turn,route] at picked
      cases picked
      exact ⟨w,by simp [NativeCall,route],entry,own⟩
    | some i =>
      simp only [plan,turn,route] at picked
      cases picked
      obtain ⟨u,event⟩ := port.retain s w token i atEntry route
      obtain ⟨_,after,counts⟩ := nativeRetain cells view x refs s token i route w u own event
        (port.retainFrame s w u token i atEntry route event)
      exact ⟨u,by simpa [NativeCall,route] using event,after,counts⟩
  | drop token =>
    cases route : s.resolve token with
    | none =>
      simp only [plan,turn,route] at picked
      cases picked
      exact ⟨w,by simp [NativeCall,route],entry,own⟩
    | some i =>
      simp only [plan,turn,route] at picked
      cases picked
      obtain ⟨u,event⟩ := port.drop s w token i atEntry route
      obtain ⟨_,after,counts⟩ := nativeDrop cells view x refs s token i route w u own event
        (port.dropFrame s w u token i atEntry route event)
      exact ⟨u,by simpa [NativeCall,route] using event,after,counts⟩
  | report token =>
    cases route : s.resolve token with
    | none =>
      simp only [plan,turn,route] at picked
      cases picked
      exact ⟨w,by simp [NativeCall,route],entry,own⟩
    | some i =>
      simp only [plan,turn,route] at picked
      cases picked
      obtain ⟨u,done,after⟩ := nativeReport cells heap x s i (s.live_of_resolve route) w entry
      have event : NativeCall cells x refs s (.report token) (report s i) w u := by
        simpa [NativeCall,route,reportResult] using done
      refine ⟨u,event,after,port.reportTokens s token w u (report s i) atEntry (by simp [route]) event own⟩

/-- A completed call at this entry cannot escape the planned observation.
    Actual submission/report returns are deterministic at a fixed world;
    client reference operations instead have to frame every permitted return. -/
private theorem nativeTurn_sound (cells : NativeCells) (x : Input)
    (refs : NativeReferences (Owner × Value)) (port : NativePort cells view x refs reachable)
    (s t : State) (call : Call) (a b : Reply) (w u v : World)
    (atEntry : reachable s w) (own : cells.Owns x refs s w)
    (ω : Entropy.Stream) (picked : Pick x ω (plan s call) t a)
    (expected : NativeCall cells x refs s call a w u)
    (after : cells.Live view t u) (owned : cells.Owns x refs t u)
    (actual : NativeCall cells x refs s call b w v) :
    b = a ∧ cells.Live view t v ∧ cells.Owns x refs t v := by
  cases call with
  | submit token q =>
    cases route : s.resolve token with
    | none =>
      simp only [NativeCall,route] at expected actual
      cases actual.2.trans expected.2.symm
      exact ⟨actual.1.trans expected.1.symm,after,owned⟩
    | some i =>
      simp only [NativeCall,route] at expected actual
      obtain ⟨p,rfl,first⟩ := expected
      obtain ⟨q,rfl,second⟩ := actual
      have eq := first.symm.trans second
      cases p <;> cases q <;> cases eq <;> exact ⟨rfl,after,owned⟩
  | retain token =>
    cases route : s.resolve token with
    | none =>
      simp only [NativeCall,route] at expected actual
      cases actual.2.trans expected.2.symm
      exact ⟨actual.1.trans expected.1.symm,after,owned⟩
    | some i =>
      simp only [plan,turn,route] at picked
      cases picked
      simp only [NativeCall,route] at actual
      obtain ⟨_,frame,counts⟩ := nativeRetain cells view x refs s token i route w v own actual.2
        (port.retainFrame s w v token i atEntry route actual.2)
      exact ⟨actual.1,frame,counts⟩
  | drop token =>
    cases route : s.resolve token with
    | none =>
      simp only [NativeCall,route] at expected actual
      cases actual.2.trans expected.2.symm
      exact ⟨actual.1.trans expected.1.symm,after,owned⟩
    | some i =>
      simp only [plan,turn,route] at picked
      cases picked
      simp only [NativeCall,route] at actual
      obtain ⟨_,frame,counts⟩ := nativeDrop cells view x refs s token i route w v own actual.2
        (port.dropFrame s w v token i atEntry route actual.2)
      exact ⟨actual.1,frame,counts⟩
  | report token =>
    cases route : s.resolve token with
    | none =>
      simp only [NativeCall,route] at expected actual
      cases actual.2.trans expected.2.symm
      exact ⟨actual.1.trans expected.1.symm,after,owned⟩
    | some i =>
      simp only [NativeCall,route] at expected actual
      cases returned : report s i <;>
        simp only [returned] at expected actual <;>
        have eq := congrArg resultWorld (expected.2.symm.trans actual.2)
      all_goals
        have same : u = v := by first | exact eq | simpa only [reportResult_world] using eq
        subst v
        exact ⟨actual.1.trans expected.1.symm,after,owned⟩

private theorem Pick.idle (x : Input) (ω : Entropy.Stream) (s : State) (call : Call)
    (t : State) (a : Reply) (h : Pick x ω (plan s call) t a) (idle : s.idle) : t.idle := by
  have law := resolve_plan s call idle x (.mk .int 0)
  generalize plan s call = p at h law
  cases h <;> exact law.1

private theorem pickLaw (x : Input) (s : State) (call : Call) (idle : s.idle) (t : State) (a : Reply) :
    Entropy.iid {ω | Pick x ω (plan s call) t a} = (step x s call).law (t,a) := by
  classical
  have stepLaw := resolve_plan s call idle x (.mk .int 0)
  cases h : plan s call with
  | answer next reply =>
    rw [h] at stepLaw
    rw [stepLaw.2.1]
    by_cases same : (t,a) = (next,reply)
    · cases Prod.mk.inj same with
      | intro eq₁ eq₂ =>
        subst t
        subst a
        have event : {ω | Pick x ω (.answer next reply) next reply} = Set.univ := by
          ext ω
          exact iff_true_intro (.answer next reply)
        simp [event,Law.dirac]
    · have event : {ω | Pick x ω (.answer next reply) t a} = ∅ := by
        ext ω
        constructor
        · intro h
          cases h
          exact False.elim (same rfl)
        · exact False.elim
      simp [event,Law.dirac,same]
  | draw i q next =>
    rw [h] at stepLaw
    rw [stepLaw.2.1]
    let p := (request q).sampler x
    let encode : Value → State × Reply := fun v => (next,.submitted (some v))
    by_cases has : ∃ v, encode v = (t,a)
    · obtain ⟨v,eq⟩ := has
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have event : {ω | Pick x ω (.draw i q next) next (.submitted (some v))} =
          ⋃ b : Sampling.Trace p.logical v, Entropy.cylinder b.val := by
        ext ω
        rw [Set.mem_iUnion]
        constructor
        · intro src
          cases src with
          | draw _ _ _ _ trace good => exact ⟨trace,good⟩
        · rintro ⟨trace,good⟩
          exact .draw i q next v trace good
      have mass : Entropy.iid (⋃ b : Sampling.Trace p.logical v, Entropy.cylinder b.val) = p.law v := by
        simpa [Sampling.weight,Compact.Sampler.law] using Entropy.trace_suffix _ p.logical_causal v []
      change _ = Law.push p.law encode (encode v)
      rw [event,mass,Law.push,tsum_eq_single v]
      · simp
      · intro y ne
        have different : encode y ≠ encode v := by
          intro eq
          exact ne (Option.some.inj (Reply.submitted.inj (congrArg Prod.snd eq)))
        simp [different]
    · have event : {ω | Pick x ω (.draw i q next) t a} = ∅ := by
        ext ω
        constructor
        · intro h
          cases h with
          | draw _ _ _ v _ _ => exact False.elim (has ⟨v,rfl⟩)
        · exact False.elim
      change _ = Law.push p.law encode (t,a)
      rw [event,measure_empty,Law.push]
      have different (v : Value) : encode v ≠ (t,a) := fun eq => has ⟨v,eq⟩
      simp only [ite_eq_right (different _),tsum_zero]

private def traceOutput (p : Compact.Sampler A) (ω : Entropy.Stream) (a : A) : Prop :=
  ∃ t : Sampling.Trace p.logical a, ω ∈ Entropy.cylinder t.val

private theorem traceOutput_unique (p : Compact.Sampler A) (ω : Entropy.Stream) (a b : A)
    (first : traceOutput p ω a) (second : traceOutput p ω b) : a = b := by
  obtain ⟨t,ht⟩ := first
  obtain ⟨u,hu⟩ := second
  exact congrArg Sigma.fst (Entropy.trace_unique p.logical_causal ht hu)

private theorem traceOutput_discrete (p : Compact.Sampler A) (normal : p.Normalized) :
    Entropy.DiscreteObservation (traceOutput p) :=
  Entropy.discreteObservation_of_realizes p.logical p.logical_causal normal (traceOutput p)
    (traceOutput_unique p) (Filter.Eventually.of_forall fun _ _ t ht => ⟨t,ht⟩)

private theorem pickDiscrete (x : Input) (p : Plan) :
    Entropy.DiscreteObservation (fun ω (z : State × Reply) => Pick x ω p z.1 z.2) := by
  cases p with
  | answer s a =>
    have iffPick (ω : Entropy.Stream) (z : State × Reply) : Pick x ω (.answer s a) z.1 z.2 ↔ z = (s,a) := by
      obtain ⟨t,b⟩ := z
      constructor
      · intro h
        cases h
        rfl
      · rintro ⟨⟩
        exact .answer s a
    refine ⟨fun ω z t hz ht => ((iffPick ω z).mp hz).trans ((iffPick ω t).mp ht).symm,?_,?_⟩
    · intro z
      by_cases equal : z = (s,a)
      · have fibers : {ω | Pick x ω (.answer s a) z.1 z.2} = Set.univ := by
          ext ω
          exact iff_true_intro ((iffPick ω z).mpr equal)
        rw [fibers]
        exact MeasurableSet.univ.nullMeasurableSet
      · have fibers : {ω | Pick x ω (.answer s a) z.1 z.2} = ∅ := by
          ext ω
          exact iff_false_intro (equal ∘ (iffPick ω z).mp)
        rw [fibers]
        exact MeasurableSet.empty.nullMeasurableSet
    · exact ⟨{(s,a)},Set.countable_singleton _,Filter.Eventually.of_forall fun _ =>
        ⟨(s,a),rfl,.answer s a⟩⟩
  | draw i q s =>
    let encode (a : Value) : State × Reply := (s,.submitted (some a))
    have inj : Function.Injective encode :=
      fun _ _ h => Option.some.inj (Reply.submitted.inj (congrArg Prod.snd h))
    have tracks (ω : Entropy.Stream) (z : State × Reply) :
        Pick x ω (.draw i q s) z.1 z.2 ↔ ∃ a, traceOutput ((request q).sampler x) ω a ∧ encode a = z := by
      obtain ⟨t,b⟩ := z
      constructor
      · intro h
        cases h with
        | draw _ _ _ a t ht => exact ⟨a,⟨t,ht⟩,rfl⟩
      · rintro ⟨a,⟨t,ht⟩,eq⟩
        cases eq
        exact .draw i q s a t ht
    apply (traceOutput_discrete ((request q).sampler x) ((request q).normalized x)).encode _ encode inj
    · intro ω z t hz ht
      obtain ⟨a,ha,rfl⟩ := (tracks ω z).mp hz
      obtain ⟨b,hb,rfl⟩ := (tracks ω t).mp ht
      exact congrArg encode (traceOutput_unique _ _ _ _ ha hb)
    · exact Filter.Eventually.of_forall tracks

private abbrev TurnLink := World → Entropy.Stream → World → Prop

-- Only an admitted draw can move to a coupled entry world.
private def turnEntry (link : TurnLink) (p : Plan) (w : World) (ω : Entropy.Stream) (u : World) : Prop :=
  match p with
  | .answer .. => u = w
  | .draw .. => link w ω u

-- The predecessor of a turn is startup or a prior ABI return.
private inductive NativeReached (cells : NativeCells) (x : Input) (refs : NativeReferences (Owner × Value))
    (analyst : Analyst Call Reply) (link : TurnLink) (initial : State) (start : World) :
    State → Log → World → Prop where
  | started : NativeReached cells x refs analyst link initial start initial [] start
  | returned : NativeReached cells x refs analyst link initial start s h w →
      analyst h = some call → turnEntry link (plan s call) w ω entry →
      Pick x ω (plan s call) t a → NativeCall cells x refs s call a entry u →
      NativeReached cells x refs analyst link initial start t ((call,a)::h) u

private abbrev NativeReached.callEntry (cells : NativeCells) (view : NativeHeapView) (x : Input)
    (refs : NativeReferences (Owner × Value)) (analyst : Analyst Call Reply) (link : TurnLink)
    (initial : State) (start : World) (s : State) (entry : World) :=
  ∃ h w call ω, NativeReached cells x refs analyst link initial start s h w ∧
    analyst h = some call ∧ turnEntry link (plan s call) w ω entry ∧
    cells.Live view s entry ∧ cells.Owns x refs s entry

private structure TurnBackend (cells : NativeCells) (view : NativeHeapView) (x : Input)
    (refs : NativeReferences (Owner × Value)) (analyst : Analyst Call Reply) (link : TurnLink)
    (initial : State) (start : World) : Prop where
  port : NativePort cells view x refs (NativeReached.callEntry cells view x refs analyst link initial start)
  source : ∀ s h w call i q t, NativeReached cells x refs analyst link initial start s h w →
    analyst h = some call → plan s call = .draw i q t →
    cells.Live view s w → cells.Owns x refs s w →
    ∀ᵐ ω ∂Entropy.iid, (∃ entry, link w ω entry) ∧ ∀ entry, link w ω entry →
      cells.Live view s entry ∧ cells.Owns x refs s entry ∧ TurnSource cells x s call entry ω

/-- Each possible unused tail of the first refill requires a distinct
    reservation world, even for one fixed admitted request and short trace. -/
private theorem TurnBackend.reservation_refillWorlds (cells : NativeCells) (view : NativeHeapView) (x : Input)
    (refs : NativeReferences (Owner × Value)) (analyst : Analyst Call Reply) (link : TurnLink)
    (initial : State) (start : World) (backend : TurnBackend cells view x refs analyst link initial start)
    (s : State) (h : Log) (w : World) (token : Nat) (q : Request) (i : Owner) (next : Budget i)
    (reached : NativeReached cells x refs analyst link initial start s h w)
    (decision : analyst h = some (.submit token q)) (route : s.resolve token = some i)
    (grant : charge i (s.owners.get i).budget q = some next)
    (live : cells.Live view s w) (owns : cells.Owns x refs s w) :
    ∃ worlds : {tail : List Sampling.Byte // tail.length = 4092} → World,
      Function.Injective worlds ∧ ∀ tail, ∃ ω ∈ Entropy.cylinder (shortTape ++ tail.val),
        (∃ entry, link w ω entry ∧ admitWorld cells i q entry = worlds tail) ∧
        Entropy.RefillFrom id 4096 (worlds tail) ω := by
  refine Entropy.exists_injective_refillWorlds shortTape 4096 (by decide)
    (fun ω reserved => ∃ entry, link w ω entry ∧ admitWorld cells i q entry = reserved) ?_
  have planned : plan s (.submit token q) = .draw i q (s.spend i next) := by
    simp [plan,route,grant]
  filter_upwards [backend.source s h w (.submit token q) i q (s.spend i next) reached decision planned live owns]
    with ω ⟨⟨entry,linked⟩,valid⟩ onTrace
  let trace := requestTrace q x x.val (shortLaplaceTrace x)
  have source := (valid entry linked).2.2 i route next grant (render q x.val) trace onTrace
  exact ⟨admitWorld cells i q entry,⟨entry,linked,rfl⟩,source.some.refillFrom (by change 0 < 4; decide)⟩

/-- At a reached admitted turn, linked entries cannot all lead to the
    same full reservation world. In particular the link cannot be identity.
    The same short trace works for both possible request renderers. -/
private theorem TurnBackend.not_constant_reservation (cells : NativeCells) (view : NativeHeapView) (x : Input)
    (refs : NativeReferences (Owner × Value)) (analyst : Analyst Call Reply) (link : TurnLink)
    (initial : State) (start : World) (backend : TurnBackend cells view x refs analyst link initial start)
    (s : State) (h : Log) (w : World) (token : Nat) (q : Request) (i : Owner) (next : Budget i)
    (reached : NativeReached cells x refs analyst link initial start s h w)
    (decision : analyst h = some (.submit token q)) (route : s.resolve token = some i)
    (grant : charge i (s.owners.get i).budget q = some next)
    (live : cells.Live view s w) (owns : cells.Owns x refs s w) (reservedWorld : World) :
    ¬ (∀ᵐ ω ∂Entropy.iid, ∀ u, link w ω u → admitWorld cells i q u = reservedWorld) := by
  intro constant
  have planned : plan s (.submit token q) = .draw i q (s.spend i next) := by
    simp [plan,route,grant]
  let trace := requestTrace q x x.val (shortLaplaceTrace x)
  apply SourceAt.not_ae_fixedWorld (w := reservedWorld) (beforeRead := id)
    trace.val (by change 0 < 4; decide) (by change 4 < 4096; decide)
  filter_upwards [backend.source s h w (.submit token q) i q (s.spend i next) reached decision planned live owns,
    constant] with ω ⟨⟨entry,linked⟩,valid⟩ same onTrace
  have source := (valid entry linked).2.2 i route next grant (render q x.val) trace onTrace
  exact same entry linked ▸ source

private abbrev TurnReturn := Entropy.TurnReturn State Reply World

private def turnReturns (cells : NativeCells) (view : NativeHeapView) (x : Input)
    (refs : NativeReferences (Owner × Value)) (link : TurnLink)
    (s : State) (call : Call) (w : World) (ω : Entropy.Stream) (ret : TurnReturn) : Prop :=
  ∃ entry, turnEntry link (plan s call) w ω entry ∧ Pick x ω (plan s call) ret.observed.1 ret.observed.2 ∧
    NativeCall cells x refs s call ret.observed.2 entry ret.world ∧
    cells.Live view ret.observed.1 ret.world ∧ cells.Owns x refs ret.observed.1 ret.world

private theorem turnEntries (cells : NativeCells) (view : NativeHeapView) (x : Input)
    (refs : NativeReferences (Owner × Value)) (analyst : Analyst Call Reply) (link : TurnLink)
    (initial : State) (start : World) (backend : TurnBackend cells view x refs analyst link initial start)
    (s : State) (h : Log) (w : World) (call : Call)
    (reached : NativeReached cells x refs analyst link initial start s h w) (decision : analyst h = some call)
    (live : cells.Live view s w) (owns : cells.Owns x refs s w) :
    ∀ᵐ ω ∂Entropy.iid, (∃ entry, turnEntry link (plan s call) w ω entry) ∧
      ∀ entry, turnEntry link (plan s call) w ω entry →
        cells.Live view s entry ∧ cells.Owns x refs s entry ∧ TurnSource cells x s call entry ω := by
  cases planned : plan s call with
  | answer t a =>
    have noDraw (ω : Entropy.Stream) : TurnSource cells x s call w ω := by
      cases call with
      | submit token q =>
        intro i route next grant
        simp [plan,route,grant] at planned
      | retain | drop | report => trivial
    exact Filter.Eventually.of_forall fun ω => ⟨⟨w,rfl⟩,fun _ eq => eq ▸ ⟨live,owns,noDraw ω⟩⟩
  | draw i q t =>
    simpa only [turnEntry,planned] using backend.source s h w call i q t reached decision planned live owns

private theorem turnReturns_total (cells : NativeCells) (heap : NativeHeapStepsWithin view heapScope)
    (io : NativeEntropyHeap (fun i => BudgetSlot (Budget i)) view) (x : Input)
    (refs : NativeReferences (Owner × Value)) (analyst : Analyst Call Reply) (link : TurnLink)
    (initial : State) (start : World) (backend : TurnBackend cells view x refs analyst link initial start)
    (s : State) (h : Log) (w : World) (call : Call)
    (reached : NativeReached cells x refs analyst link initial start s h w) (decision : analyst h = some call)
    (live : cells.Live view s w) (owns : cells.Owns x refs s w) (idle : s.idle) :
    ∀ᵐ ω ∂Entropy.iid, ∃ ret, turnReturns cells view x refs link s call w ω ret := by
  obtain ⟨_,_,total⟩ := (pickDiscrete x (plan s call)).countablyTotal
  filter_upwards [turnEntries cells view x refs analyst link initial start backend s h w call reached decision live owns,
    total] with ω ⟨⟨entry,anchor⟩,valid⟩ ⟨z,_,picked⟩
  obtain ⟨liveEntry,ownEntry,source⟩ := valid entry anchor
  obtain ⟨u,event,after,owned⟩ := nativeTurn cells heap io x refs backend.port s z.1 call z.2 entry
    ⟨h,w,call,ω,reached,decision,anchor,liveEntry,ownEntry⟩ liveEntry ownEntry idle ω picked source
  exact ⟨⟨z,u⟩,entry,anchor,picked,event,after,owned⟩

private def plannedState : Plan → State
  | .answer t _ | .draw _ _ t => t

private theorem Pick.state_eq {x : Input} {ω : Entropy.Stream} {p : Plan} {s : State} {a : Reply}
    (picked : Pick x ω p s a) : s = plannedState p := by cases picked <;> rfl

-- The environment supplies an entry allowed by the link and a completed ABI
-- or client operation there. Do not filter on the ideal reply or on framing.
-- The state label keeps only the planned public ledger/slot update.
private def actualTurnReturns (cells : NativeCells) (x : Input)
    (refs : NativeReferences (Owner × Value)) (link : TurnLink)
    (s : State) (call : Call) (w : World) (ω : Entropy.Stream) (ret : TurnReturn) : Prop :=
  ∃ entry, turnEntry link (plan s call) w ω entry ∧ ret.observed.1 = plannedState (plan s call) ∧
    NativeCall cells x refs s call ret.observed.2 entry ret.world

private theorem turnReturns_ae_eq (cells : NativeCells) (heap : NativeHeapStepsWithin view heapScope)
    (io : NativeEntropyHeap (fun i => BudgetSlot (Budget i)) view) (x : Input)
    (refs : NativeReferences (Owner × Value)) (analyst : Analyst Call Reply) (link : TurnLink)
    (initial : State) (start : World) (backend : TurnBackend cells view x refs analyst link initial start)
    (s : State) (h : Log) (w : World) (call : Call)
    (reached : NativeReached cells x refs analyst link initial start s h w) (decision : analyst h = some call)
    (live : cells.Live view s w) (owns : cells.Owns x refs s w) (idle : s.idle) :
    ∀ᵐ ω ∂Entropy.iid, ∀ ret, actualTurnReturns cells x refs link s call w ω ret ↔
      turnReturns cells view x refs link s call w ω ret := by
  obtain ⟨_,_,total⟩ := (pickDiscrete x (plan s call)).countablyTotal
  filter_upwards [turnEntries cells view x refs analyst link initial start backend s h w call reached decision live owns,
    total] with ω ⟨_,valid⟩ ⟨z,_,picked⟩
  intro ret
  constructor
  · rintro ⟨entry,anchor,next,actual⟩
    obtain ⟨liveEntry,ownEntry,source⟩ := valid entry anchor
    have atEntry : NativeReached.callEntry cells view x refs analyst link initial start s entry :=
      ⟨h,w,call,ω,reached,decision,anchor,liveEntry,ownEntry⟩
    obtain ⟨u,event,after,owned⟩ := nativeTurn cells heap io x refs backend.port s z.1 call z.2 entry
      atEntry liveEntry ownEntry idle ω picked source
    obtain ⟨reply,frame,counts⟩ := nativeTurn_sound cells x refs backend.port s z.1 call z.2 ret.observed.2 entry u
      ret.world atEntry ownEntry ω picked event after owned actual
    have state := next.trans picked.state_eq.symm
    exact ⟨entry,anchor,state.symm ▸ reply.symm ▸ picked,actual,state.symm ▸ frame,state.symm ▸ counts⟩
  · rintro ⟨entry,anchor,picked,event,_⟩
    exact ⟨entry,anchor,picked.state_eq,event⟩

private noncomputable abbrev nativeTurns (cells : NativeCells) (x : Input)
    (refs : NativeReferences (Owner × Value)) (analyst : Analyst Call Reply) (link : TurnLink) :=
  Entropy.runWorldTurns (actualTurnReturns cells x refs link) analyst

private theorem nativeTurns_eq (cells : NativeCells) (heap : NativeHeapStepsWithin view heapScope)
    (io : NativeEntropyHeap (fun i => BudgetSlot (Budget i)) view) (x : Input)
    (refs : NativeReferences (Owner × Value)) (analyst : Analyst Call Reply) (link : TurnLink)
    (initial : State) (start : World) (backend : TurnBackend cells view x refs analyst link initial start)
    (n : Nat) (s : State) (h : Log) (w : World)
    (reached : NativeReached cells x refs analyst link initial start s h w)
    (live : cells.Live view s w) (owns : cells.Owns x refs s w) (idle : s.idle) :
    nativeTurns cells x refs analyst link n s h w = (runTurns (step x) analyst n s h).law := by
  refine Entropy.runWorldTurns_eq _ _ _ (fun s h w => NativeReached cells x refs analyst link initial start s h w ∧
    cells.Live view s w ∧ cells.Owns x refs s w ∧ s.idle) ?_ n s h w ⟨reached,live,owns,idle⟩
  rintro s h w call ⟨reached,live,owns,idle⟩ decision
  refine ⟨fun ω (z : State × Reply) => Pick x ω (plan s call) z.1 z.2,
    turnReturns cells view x refs link s call w, pickDiscrete x (plan s call),
    turnReturns_ae_eq cells heap io x refs analyst link initial start backend s h w call
      reached decision live owns idle,
    turnReturns_total cells heap io x refs analyst link initial start backend s h w call
      reached decision live owns idle, ?_, ?_⟩
  · rintro ⟨t,a⟩
    exact pickLaw x s call idle t a
  · rintro ω ret ⟨entry,anchor,picked,event,after,owned⟩
    exact ⟨picked,.returned reached decision anchor picked event,after,owned,Pick.idle _ _ _ _ _ _ picked idle⟩

private abbrev StartupSource (w : World) (ω : Entropy.Stream) (used : Nat) :=
  SourceAt w ω used (fun after => (Std.Mutex.new fixedStart.initial after).state)

private theorem startupOnTrace (r : PackedMeasurement) (made : PackedMeasurement.compose roster = .ok r)
    (heap : NativeHeapStepsWithin view heapScope) (io : NativeEntropyHeap (fun i => BudgetSlot (Budget i)) view)
    (x : Input) (v : Value) (w : World)
    (decoded : ∀ inputKey : r.input = key, r.inputSpace.readMember v =
      .ok (show Domain.Carrier r.input.D from inputKey.symm ▸ x.val))
    (ω : Entropy.Stream) (a : Int) (t : Sampling.Trace (laplace.eval x.val).logical a)
    (onTrace : ω ∈ Entropy.cylinder t.val) (source : StartupSource w ω t.val.length) :
    ∃ (cells : NativeCells) (u : World),
      ffiMeasureInvoke r v w =
        .ok (.list #[cells.handle x .first,.mk .int a,cells.handle x .second,cells.handle x .filter]) u ∧
      cells.Live view (started a).2 u := by
  let h := source.handle
  let c := Compact.cursor []
  let l := (Std.Mutex.new fixedStart.initial source.after).val
  let v₀ := (Std.Mutex.new fixedStart.initial source.after).state
  have leftRun : (fixedStart.key ▸ fixedStart.packed.value : odometer.input.kind.Meas Value).eval x.val h c source.after =
      .ok (.queryable (fixedStart.bind x l),c) v₀ := by
    rw [fixedStart.eval_allocated]
  obtain ⟨hk,follows⟩ := packMeasurement_eval_followsWithin key .int laplace x.val (laplaceBound x)
  have leftAllocated : Std.Mutex.new fixedStart.initial source.after = .mk l v₀ := rfl
  have leftAtZero := (heap.allocation (heapTracks .first) (heapInitial .first) leftAllocated).1
  have finite := (source.reads.frame (view.atMutex l false fixedStart.initial)
    (io.readMutex .first l fixedStart.initial h)).ofRounded4096
  have zero : (fun k u => (source.offset k u ∧ view.atMutex l false fixedStart.initial u) ∧
      k % 4096 = 0) 0 v₀ := ⟨⟨source.zero,leftAtZero⟩,rfl⟩
  let mapped : Sampling.Trace ((laplace.eval x.val).map (Value.mk .int)).logical (.mk .int a) :=
    ⟨t.val,by
      rw [Compact.Sampler.map,Compact.Sampler.logical_bind]
      change ((laplace.eval x.val).logical t.val >>= fun (y,tail) =>
        (Compact.Sampler.pure (Value.mk .int y)).logical tail) = _
      rw [t.property]
      change (Compact.Sampler.pure (Value.mk .int a)).logical [] = _
      simp [Compact.Sampler.logical,Compact.Sampler.run_pure,Compact.viewResult]⟩
  obtain ⟨d,v₁,k,draw,_,_,_,atK⟩ := follows h ω _ _ finite 0 0 c v₀
    ⟨le_rfl,by simp [c]⟩ zero (.mk .int a) mapped onTrace (by simp [mapped])
  have drawRun : ordinary.value.eval x.val h c v₀ = .ok (.mk .int a,d) v₁ := by
    simpa only [ordinary,show hk = (rfl : (packMeasurement key .int laplace).input = key) from
      Subsingleton.elim _ _] using draw
  cases rightAlloc : Std.Mutex.new fixedStart.initial v₁ with
  | mk right v₂ =>
    cases filterAlloc : Std.Mutex.new filterStart.initial v₂ with
    | mk filt u =>
      have rightRun : (fixedStart.key ▸ fixedStart.packed.value : odometer.input.kind.Meas Value).eval x.val h d v₁ =
          .ok (.queryable (fixedStart.bind x right),d) v₂ := by
        rw [fixedStart.eval_allocated,rightAlloc]
      have filterRun : (filterStart.key ▸ filterStart.packed.value : odometer.input.kind.Meas Value).eval x.val h d v₂ =
          .ok (.queryable (filterStart.bind x filt),d) u := by
        rw [filterStart.eval_allocated,filterAlloc]
      obtain ⟨keyEq,equation⟩ := nativeStartup r made
      let out := Value.list #[.queryable (fixedStart.bind x l),.mk .int a,
        .queryable (fixedStart.bind x right),.queryable (filterStart.bind x filt)]
      have ret : ffiMeasureInvoke r v w = .ok out u :=
        (equation x.val v h w source.after u out (decoded keyEq) source.opened).mpr
          ⟨_,d,.cons leftRun (.cons drawRun (.cons rightRun (.cons filterRun .nil))),rfl⟩
      have leftAtDraw := atK.1.2
      have rNew := heap.allocation (heapTracks .second) (heapInitial .second) rightAlloc
      have fNew := heap.allocation (heapTracks .filter) (heapInitial .filter) filterAlloc
      have lr := rNew.2 (heapTracks .first) leftAtDraw
      have lf := fNew.2 (heapTracks .first) lr.2.2
      have rf := fNew.2 (heapTracks .second) rNew.1
      let cell : (i : Owner) → Std.Mutex (BudgetSlot (Budget i))
        | .first => l
        | .second => right
        | .filter => filt
      let cells : NativeCells := ⟨cell,by
        intro i j different
        cases i <;> cases j <;>
          first | exact False.elim (different rfl) | exact lr.1 | exact lf.1 | exact rf.1 |
            exact Ne.symm lr.1 | exact Ne.symm lf.1 | exact Ne.symm rf.1,by
        intro i j different
        cases i <;> cases j <;>
          first | exact False.elim (different rfl) | exact lr.2.1 | exact lf.2.1 | exact rf.2.1 |
            exact Ne.symm lr.2.1 | exact Ne.symm lf.2.1 | exact Ne.symm rf.2.1⟩
      refine ⟨cells,u,ret,?_⟩
      intro i _
      cases i
      · exact lf.2.2
      · exact rf.2.2
      · exact fNew.1

private def startupValue (cells : NativeCells) (x : Input) (a : Int) : Value :=
  .list #[cells.handle x .first,.mk .int a,cells.handle x .second,cells.handle x .filter]

private structure StartupReturn where
  ordinary : Int
  cells : NativeCells
  world : World

private def rawStartupReturns (r : PackedMeasurement) (v : Value) (before : Entropy.Stream → World)
    (ω : Entropy.Stream) (ret : EST.Out UInt64 IO.RealWorld Value) : Prop :=
  ffiMeasureInvoke r v (before ω) = ret

private def StartupReturn.returned (x : Input) (ret : StartupReturn) : EST.Out UInt64 IO.RealWorld Value :=
  .ok (startupValue ret.cells x ret.ordinary) ret.world

private def startupReturns (r : PackedMeasurement) (view : NativeHeapView) (x : Input) (v : Value)
    (before : Entropy.Stream → World) (refs : NativeReferences (Owner × Value))
    (ω : Entropy.Stream) (ret : StartupReturn) : Prop :=
  traceOutput (laplace.eval x.val) ω ret.ordinary ∧
  ffiMeasureInvoke r v (before ω) = .ok (startupValue ret.cells x ret.ordinary) ret.world ∧
  ret.cells.Live view (started ret.ordinary).2 ret.world ∧
  ret.cells.Owns x refs (started ret.ordinary).2 ret.world

private structure ExperimentBackend (r : PackedMeasurement) (view : NativeHeapView)
    (x : Input) (v : Value) (before : Entropy.Stream → World) (refs : NativeReferences (Owner × Value))
    (analyst : AnalystWithStartup) (link : TurnLink) : Prop where
  entropyHeap : NativeEntropyHeap (fun i => BudgetSlot (Budget i)) view
  source : ∀ᵐ ω ∂Entropy.iid, ∀ a (t : Sampling.Trace (laplace.eval x.val).logical a),
    ω ∈ Entropy.cylinder t.val → Nonempty (StartupSource (before ω) ω t.val.length)
  owns : ∀ ω a cells w, traceOutput (laplace.eval x.val) ω a →
    ffiMeasureInvoke r v (before ω) = .ok (startupValue cells x a) w →
    cells.Live view (started a).2 w → cells.Owns x refs (started a).2 w
  turns : ∀ ω ret, startupReturns r view x v before refs ω ret →
    TurnBackend ret.cells view x refs (analyst (started ret.ordinary).1) link (started ret.ordinary).2 ret.world

-- A single deployment operation can be used for both startup and resumption.
-- It is a coupling of full worlds, not an ABI call or a mutation Lean inserts.
private def seedLink (seed : World → Entropy.Stream → World) : TurnLink :=
  fun prior ω entry => entry = seed prior ω

/-- A joint, scoped deployment interface over the actual ABI primitives.
    The same heap/ref model and seed operation serve startup and every
    reached admission. Source fields ask only for linear primitive paths,
    not sampler outcomes, continuations or arbitrary offset predicates. -/
private structure SeededDeployment (r : PackedMeasurement) (view : NativeHeapView)
    (x : Input) (v : Value) (root : World) (refs : NativeReferences (Owner × Value))
    (analyst : AnalystWithStartup) (seed : World → Entropy.Stream → World) : Prop where
  heap : NativeHeapStepsWithin view heapScope
  entropyHeap : NativeEntropyHeap (fun i => BudgetSlot (Budget i)) view
  startup : ∀ᵐ ω ∂Entropy.iid, ∀ a (t : Sampling.Trace (laplace.eval x.val).logical a),
    ω ∈ Entropy.cylinder t.val → OpenReadChain (seed root ω) ω t.val.length
      (fun z => (Std.Mutex.new fixedStart.initial z).state)
  owns : ∀ ω a cells w, traceOutput (laplace.eval x.val) ω a →
    ffiMeasureInvoke r v (seed root ω) = .ok (startupValue cells x a) w →
    cells.Live view (started a).2 w → cells.Owns x refs (started a).2 w
  port : ∀ ω ret, startupReturns r view x v (seed root) refs ω ret →
    let init := started ret.ordinary
    NativePort ret.cells view x refs
      (NativeReached.callEntry ret.cells view x refs (analyst init.1) (seedLink seed) init.2 ret.world)
  resume : ∀ startupStream ret, startupReturns r view x v (seed root) refs startupStream ret →
    let init := started ret.ordinary
    ∀ s h w token q i next,
      NativeReached ret.cells x refs (analyst init.1) (seedLink seed) init.2 ret.world s h w →
      analyst init.1 h = some (.submit token q) → s.resolve token = some i →
      charge i (s.owners.get i).budget q = some next →
      ret.cells.Live view s w → ret.cells.Owns x refs s w →
      ∀ᵐ ω ∂Entropy.iid, ret.cells.Live view s (seed w ω) ∧ ret.cells.Owns x refs s (seed w ω) ∧
        ∀ a (t : Sampling.Trace ((request q).sampler x).logical a), ω ∈ Entropy.cylinder t.val →
          OpenReadChain (admitWorld ret.cells i q (seed w ω)) ω t.val.length

private theorem SeededDeployment.backend {r view x v root refs analyst seed}
    (deployment : SeededDeployment r view x v root refs analyst seed) :
    ExperimentBackend r view x v (seed root) refs analyst (seedLink seed) := by
  refine ⟨deployment.entropyHeap,?_,deployment.owns,?_⟩
  · filter_upwards [deployment.startup] with ω paths a t ht
    exact openReadChain_iff.mp (paths a t ht)
  · intro startupStream ret returned
    refine ⟨deployment.port startupStream ret returned,?_⟩
    intro s h w call i q t reached decision planned live owns
    -- Only the actual admitted submission uses the seeding operation.
    have notDraw (call' : Call) :
        (match turn (M := Id) (fun j _ => (s.owners.get j,.submitted none)) s call' with
         | (next,a) => Plan.answer next a) ≠ Plan.draw i q t := by
      cases turn (M := Id) (fun j _ => (s.owners.get j,.submitted none)) s call'
      intro impossible
      cases impossible
    cases call with
    | submit token req =>
      cases route : s.resolve token with
      | none => exact (notDraw (.submit token req) (by simpa only [plan,route] using planned)).elim
      | some owner =>
        cases grant : charge owner (s.owners.get owner).budget req with
        | none => simp [plan,route,grant] at planned
        | some next =>
          filter_upwards [deployment.resume startupStream ret returned s h w token req owner next
            reached decision route grant live owns] with ω ⟨atEntry,atRefs,paths⟩
          refine ⟨⟨seed w ω,rfl⟩,fun entry linked => ?_⟩
          change entry = seed w ω at linked
          subst entry
          refine ⟨atEntry,atRefs,?_⟩
          intro j other _ _ a trace ht
          have same : j = owner := Option.some.inj (other.symm.trans route)
          subst j
          exact openReadChain_iff.mp (paths a trace ht)
    | retain token => exact (notDraw (.retain token) (by simpa only [plan] using planned)).elim
    | drop token => exact (notDraw (.drop token) (by simpa only [plan] using planned)).elim
    | report token => exact (notDraw (.report token) (by simpa only [plan] using planned)).elim

/-- Every completion of the four-byte startup trace to a full first
    refill needs a distinct startup world. The path includes allocation of
    the first slot between open and read. -/
private theorem ExperimentBackend.startup_refillWorlds (r : PackedMeasurement) (view : NativeHeapView)
    (x : Input) (v : Value) (before : Entropy.Stream → World) (refs : NativeReferences (Owner × Value))
    (analyst : AnalystWithStartup) (link : TurnLink) (backend : ExperimentBackend r view x v before refs analyst link) :
    ∃ worlds : {tail : List Sampling.Byte // tail.length = 4092} → World,
      Function.Injective worlds ∧ ∀ tail, ∃ ω ∈ Entropy.cylinder (shortTape ++ tail.val),
        before ω = worlds tail ∧ Entropy.RefillFrom
          (fun z => (Std.Mutex.new fixedStart.initial z).state) 4096 (worlds tail) ω := by
  apply Entropy.exists_injective_refillWorlds shortTape 4096 (by decide)
  filter_upwards [backend.source] with ω source ht
  exact ⟨before ω,rfl,(source x.val (shortLaplaceTrace x) ht).some.refillFrom (by change 0 < 4; decide)⟩

/-- Even the startup coupling cannot reuse a fixed full world. The
    deterministic allocation before the first read does not change the
    prefix bound. -/
private theorem ExperimentBackend.not_constant_startup (r : PackedMeasurement) (view : NativeHeapView)
    (x : Input) (v : Value) (before : Entropy.Stream → World) (refs : NativeReferences (Owner × Value))
    (analyst : AnalystWithStartup) (link : TurnLink) (backend : ExperimentBackend r view x v before refs analyst link)
    (w : World) : ¬ (∀ᵐ ω ∂Entropy.iid, before ω = w) := by
  intro constant
  apply SourceAt.not_ae_fixedWorld (w := w)
    (beforeRead := fun z => (Std.Mutex.new fixedStart.initial z).state)
    (shortLaplaceTrace x).val (by change 0 < 4; decide) (by change 4 < 4096; decide)
  filter_upwards [backend.source,constant] with ω source same ht
  exact same ▸ source x.val (shortLaplaceTrace x) ht

/-- An actual deployment seed must vary the full startup world with the
    stream; heap framing alone cannot supply the source coupling. -/
private theorem SeededDeployment.not_constant_root {r view x v root refs analyst seed}
    (deployment : SeededDeployment r view x v root refs analyst seed) (w : World) :
    ¬ (∀ᵐ ω ∂Entropy.iid, seed root ω = w) :=
  deployment.backend.not_constant_startup r view x v (seed root) refs analyst (seedLink seed) w

private noncomputable def nativeExperiment (r : PackedMeasurement) (view : NativeHeapView)
    (x : Input) (v : Value) (before : Entropy.Stream → World) (refs : NativeReferences (Owner × Value))
    (analyst : AnalystWithStartup) (link : TurnLink) (n : Nat) : Law (List Start × State × Log) :=
  fun out => Entropy.integrateLiftedReturns (rawStartupReturns r v before)
    (startupReturns r view x v before refs) (StartupReturn.returned x) fun ret =>
    let initial := started ret.ordinary
    (nativeTurns ret.cells x refs (analyst initial.1) link n initial.2 [] ret.world).push
      (fun z => (initial.1,z)) out

private theorem nativeExperiment_eq (r : PackedMeasurement) (made : PackedMeasurement.compose roster = .ok r)
    (heap : NativeHeapStepsWithin view heapScope) (x : Input) (v : Value) (before : Entropy.Stream → World)
    (decoded : ∀ inputKey : r.input = key, r.inputSpace.readMember v =
      .ok (show Domain.Carrier r.input.D from inputKey.symm ▸ x.val))
    (refs : NativeReferences (Owner × Value)) (analyst : AnalystWithStartup) (link : TurnLink)
    (backend : ExperimentBackend r view x v before refs analyst link) (n : Nat) :
    nativeExperiment r view x v before refs analyst link n = (experiment x analyst n).law := by
  let p := laplace.eval x.val
  have normal : p.Normalized := laplace.normalized x.val x.property
  have total : ∀ᵐ ω ∂Entropy.iid, ∃ ret, startupReturns r view x v before refs ω ret := by
    filter_upwards [backend.source,Entropy.ae_trace p.logical p.logical_causal normal] with ω source ⟨a,t,onTrace⟩
    obtain ⟨src⟩ := source a t onTrace
    obtain ⟨cells,w,ran,live⟩ := startupOnTrace r made heap backend.entropyHeap x v (before ω) decoded ω a t onTrace src
    exact ⟨⟨a,cells,w⟩,⟨t,onTrace⟩,ran,live,backend.owns ω a cells w ⟨t,onTrace⟩ ran live⟩
  have covered : ∀ᵐ ω ∂Entropy.iid, (∃ raw, rawStartupReturns r v before ω raw) ∧
      ∀ raw, rawStartupReturns r v before ω raw → ∃ ret, startupReturns r view x v before refs ω ret ∧
        StartupReturn.returned x ret = raw := by
    filter_upwards [total] with ω ⟨ret,certified⟩
    have actual : rawStartupReturns r v before ω (ret.returned x) := certified.2.1
    exact ⟨⟨_,actual⟩,fun _ ran => ⟨ret,certified,actual.symm.trans ran⟩⟩
  have startupLaw (a : Int) : Entropy.iid {ω | traceOutput p ω a} = p.law a := by
    exact (Entropy.law_of_realizes p.logical p.logical_causal normal (traceOutput p)
      (traceOutput_unique p) (Filter.Eventually.of_forall fun _ _ t ht => ⟨t,ht⟩)).2 a
  rw [experiment,Compact.Sampler.bind_law,startup,Compact.Sampler.map_law_push,Law.push_bind]
  funext out
  unfold nativeExperiment
  rw [(traceOutput_discrete p normal).integrateLiftedReturns_eq _ _ _ (StartupReturn.returned x)
    StartupReturn.ordinary covered (fun _ _ ret => ret.1) _
    (fun a => Law.push (runTurns (step x) (analyst (started a).1) n (started a).2 []).law
      (fun z => ((started a).1,z)) out) (Filter.Eventually.of_forall (by
        intro ω ret returned
        have law := nativeTurns_eq ret.cells heap backend.entropyHeap x refs _ link _ ret.world (backend.turns ω ret returned)
          n _ [] ret.world .started returned.2.2.1 returned.2.2.2 (by intro i; cases i <;> rfl)
        dsimp only
        rw [law]))]
  simp only [startupLaw,Law.bind,Function.comp_apply,Compact.Sampler.map_law_push,p]

/-- Compare both executions at the same joint observation. The native
    side may use a fresh coupling per admitted call; the reference side
    threads one unused cursor. Neither comparison observes raw identity
    or the native source's prefetch buffer. -/
private theorem nativeExperiment_eq_driver (r : PackedMeasurement)
    (made : PackedMeasurement.compose roster = .ok r)
    (heap : NativeHeapStepsWithin view heapScope) (x : Input) (v : Value) (before : Entropy.Stream → World)
    (decoded : ∀ inputKey : r.input = key, r.inputSpace.readMember v =
      .ok (show Domain.Carrier r.input.D from inputKey.symm ▸ x.val))
    (refs : NativeReferences (Owner × Value)) (analyst : AnalystWithStartup) (link : TurnLink)
    (backend : ExperimentBackend r view x v before refs analyst link) (n : Nat) :
    nativeExperiment r view x v before refs analyst link n = driverLaw x analyst n := by
  rw [nativeExperiment_eq r made heap x v before decoded refs analyst link backend n,driverLaw_eq]

/-- The successful ABI map bounds the joint startup view, adaptive transcript,
    and accounting state obtained by integrating the scoped exported calls. -/
private theorem nativeExportedMap_privacy (r : PackedMeasurement) (same : r.inputSpace = space)
    (made : PackedMeasurement.compose roster = .ok r) (heap : NativeHeapStepsWithin view heapScope)
    (dist : Value) (raw : r.input.distance.denote) (decoded : dist.readDistance r.input = .ok raw)
    (g : PrivacyGuarantee) (mapped : ffiMeasureMap r dist = .ok (.mk .guarantee g))
    (x y : Input)
    (close : @MetricSpace.close key.D key.M key.domainInst key.metricInst key.spaceInst
      space.domain space.metric x.val y.val
      (cast (congrArg (fun p : PackedSpace => Metric.Distance p.kind.M) same)
        (cast r.input.distance_eq.symm raw)))
    (input : Input → Value) (before : Input → Entropy.Stream → World)
    (decodeInput : ∀ z (inputKey : r.input = key), r.inputSpace.readMember (input z) =
      .ok (show Domain.Carrier r.input.D from inputKey.symm ▸ z.val))
    (refs : NativeReferences (Owner × Value)) (analyst : AnalystWithStartup) (link : TurnLink)
    (left : ExperimentBackend r view x (input x) (before x) refs analyst link)
    (right : ExperimentBackend r view y (input y) (before y) refs analyst link) (n : Nat) :
    g.Holds (nativeExperiment r view x (input x) (before x) refs analyst link n)
      (nativeExperiment r view y (input y) (before y) refs analyst link n) := by
  rw [nativeExperiment_eq_driver r made heap x _ _ (decodeInput x) refs analyst link left n,
    nativeExperiment_eq_driver r made heap y _ _ (decodeInput y) refs analyst link right n]
  exact driverMap_privacy r same made dist raw decoded g mapped x y close analyst n

-- One joint model suffices on both neighboring inputs. Its seed (and not
-- a family of per-call backend choices) defines the two raw experiments.
private theorem seededExportedMap_privacy (r : PackedMeasurement) (same : r.inputSpace = space)
    (made : PackedMeasurement.compose roster = .ok r) (dist : Value) (raw : r.input.distance.denote)
    (decoded : dist.readDistance r.input = .ok raw) (g : PrivacyGuarantee)
    (mapped : ffiMeasureMap r dist = .ok (.mk .guarantee g)) (x y : Input)
    (close : @MetricSpace.close key.D key.M key.domainInst key.metricInst key.spaceInst
      space.domain space.metric x.val y.val
      (cast (congrArg (fun p : PackedSpace => Metric.Distance p.kind.M) same)
        (cast r.input.distance_eq.symm raw)))
    (input : Input → Value) (root : World)
    (decodeInput : ∀ z (inputKey : r.input = key), r.inputSpace.readMember (input z) =
      .ok (show Domain.Carrier r.input.D from inputKey.symm ▸ z.val))
    (refs : NativeReferences (Owner × Value)) (analyst : AnalystWithStartup)
    (seed : World → Entropy.Stream → World)
    (left : SeededDeployment r view x (input x) root refs analyst seed)
    (right : SeededDeployment r view y (input y) root refs analyst seed) (n : Nat) :
    g.Holds (nativeExperiment r view x (input x) (seed root) refs analyst (seedLink seed) n)
      (nativeExperiment r view y (input y) (seed root) refs analyst (seedLink seed) n) :=
  nativeExportedMap_privacy r same made left.heap dist raw decoded g mapped x y close input
    (fun _ => seed root) decodeInput refs analyst (seedLink seed) left.backend right.backend n

-- Check the two actual exported calls at the worlds returned by startup and
-- by the first call. Both tokens designate the very same returned closure.
-- Native retention must keep that closure and its represented cell live.
private theorem fixedAliasCalls (x : Input)
    (v : Value) (decoded : fixedStart.packed.inputSpace.readMember v =
      .ok (show Domain.Carrier fixedStart.packed.input.D from fixedStart.key.symm ▸ x.val))
    (w wOpen wStart wRelease wDone : World) (h : IO.FS.Handle)
    (cell : Std.Mutex FixedSlot) (native : NativeMutexPrimitives cell)
    (opened : Entropy.openSource w = .ok h wOpen)
    (allocated : Std.Mutex.new fixedStart.initial wOpen = .mk cell wStart)
    (entry : native.idle fixedStart.initial wStart)
    (releaseWorld : wRelease =
      (reserveBudgetQuery cell fixedDPCharge (request .declaredError).cost wStart).state)
    (released : runRelease ((lowered .declaredError).eval x.val) wRelease =
        .ok (.mk .bool false) wDone)
    (charged : native.idle reserved wDone) :
    let handle := Value.queryable (fixedStart.bind x cell)
    ffiMeasureInvoke fixedStart.packed v w = .ok handle wStart ∧
    ∃ u t,
      ffiQueryableEval handle (request .declaredError).packed wStart = .ok (.mk .bool false) u ∧
      native.idle spent u ∧
      ffiQueryableEval handle (request .answer).packed u = .error (Error.code .failedFunction) t ∧
      native.idle spent t := by
  refine ⟨fixedStart.invoke_allocated x v decoded w wOpen wStart h opened cell allocated,?_⟩
  let μ : Measure Unit := Measure.dirac ()
  let rt := native.serial
  let failed := request .declaredError
  let next := request .answer
  have admit : fixedDPCharge [(1,0)] failed.cost = some [] := by decide +kernel
  have frame := fixed_submission_frameOn μ fixedDPCharge x (0,[(1,0)]) failed.packed failed.key
    failed.checked failed.cost failed.prepared cell rt (fun _ => wStart) (fun _ => wRelease)
    (Filter.Eventually.of_forall fun _ => entry)
    (fun _ _ => Filter.Eventually.of_forall fun _ => releaseWorld)
    (by
      intro b hb
      change fixedDPCharge [(1,0)] failed.cost = some b at hb
      have : b = [] := Option.some.inj (hb.symm.trans admit)
      subst b
      exact Filter.Eventually.of_forall fun _ => by
        change native.idle reserved (resultWorld (runRelease ((lowered .declaredError).eval x.val) wRelease))
        rw [released]
        exact charged)
  have first : ∀ᵐ _ ∂μ, ∃ u,
      (fixedStart.bind x cell).submit failed.packed wStart = .ok (.mk .bool false) u ∧ native.idle spent u := by
    unfold SubmissionFrameOn at frame
    simp only [admit] at frame
    change ∀ᵐ _ ∂μ, ∃ u,
      (fixedStart.bind x cell).submit failed.packed wStart =
        submissionResult (runRelease ((lowered .declaredError).eval x.val) wRelease) u ∧
        native.idle spent u at frame
    simpa only [released,submissionResult] using frame
  obtain ⟨_,u,first,after⟩ := Filter.Eventually.exists first
  have denial := fixed_submission_frameOn μ fixedDPCharge x (1,[]) next.packed next.key
    next.checked next.cost next.prepared cell rt (fun _ => u) (fun _ => u)
    (Filter.Eventually.of_forall fun _ => after)
    (fun _ h => by change none = some _ at h; contradiction)
    (fun _ h => by change none = some _ at h; contradiction)
  have second : ∀ᵐ _ ∂μ, ∃ t,
      (fixedStart.bind x cell).submit next.packed u = .error .failedFunction t ∧ native.idle spent t := denial
  obtain ⟨_,t,second,last⟩ := Filter.Eventually.exists second
  refine ⟨u,t,?_,after,?_,last⟩
  · rw [ffiQueryableEval_bound]
    unfold EIO.adapt
    rw [first]
  · rw [ffiQueryableEval_bound]
    unfold EIO.adapt
    rw [second]

/-- info: '_private.tests.mixed_roster_execution.0.MixedRosterExecution.driverReference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms driverReference

/-- info: '_private.tests.mixed_roster_execution.0.MixedRosterExecution.resumedEvent_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms resumedEvent_mass

/-- info: '_private.tests.mixed_roster_execution.0.MixedRosterExecution.driverMap_privacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms driverMap_privacy

/-- info: '_private.tests.mixed_roster_execution.0.MixedRosterExecution.nativeExportedMap_privacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeExportedMap_privacy

/-- info: '_private.tests.mixed_roster_execution.0.MixedRosterExecution.seededExportedMap_privacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seededExportedMap_privacy

/-- info: '_private.tests.mixed_roster_execution.0.MixedRosterExecution.ExperimentBackend.not_constant_startup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExperimentBackend.not_constant_startup

/-- info: '_private.tests.mixed_roster_execution.0.MixedRosterExecution.TurnBackend.not_constant_reservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TurnBackend.not_constant_reservation

/-- info: '_private.tests.mixed_roster_execution.0.MixedRosterExecution.ExperimentBackend.startup_refillWorlds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExperimentBackend.startup_refillWorlds

/-- info: '_private.tests.mixed_roster_execution.0.MixedRosterExecution.TurnBackend.reservation_refillWorlds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TurnBackend.reservation_refillWorlds

end MixedRosterExecution
