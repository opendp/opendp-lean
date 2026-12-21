import OpenDP.Dynamic.PackedInteraction
import OpenDP.Dynamic.InteractiveRefinement
import OpenDP.Measurements.Laplace
import OpenDP.Protocols.PublicTurns

open OpenDP OpenDP.Dynamic
open MeasureTheory
open scoped ENNReal

set_option warningAsError true

local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

-- A completed declared failure can share the public denial code. The
-- exact tagged law still records the charged state in the admitted case.
private theorem equal_code_distinct_state {Slot : Type} {cell : Std.Mutex Slot}
    (rt : SerialMutex cell) (handle : PackedQueryable) (p : PackedMeasurement)
    (before : NativeSession.Sources → NativeSession.World) (old charged : Slot)
    (env : Entropy.Stream → Entropy.Session) (g : NativeSession.Guard) (opened : NativeSession.Opened g env)
    (denied : SubmissionFrameOn NativeSession.coins rt (handle.submit p) before old (none : Option Unit)
      (fun _ => charged) ((pure (.error .failedFunction) : Release (Except Error Value)).raiseOutcome)
      (fun z => (env z.2).before z.1))
    (admitted : SubmissionFrameOn NativeSession.coins rt (handle.submit p) before old (some ())
      (fun _ => charged) ((pure (.error .failedFunction) : Release (Except Error Value)).raiseOutcome)
      (fun z => (env z.2).before z.1)) (different : old ≠ charged) : False := by
  have deniedLaw := SubmissionFrameOn.ffiOutcomeLaw rt handle p before old (none : Option Unit)
    (fun _ => charged) (pure (.error .failedFunction)) (PMF.pure (.error .failedFunction)) env g
    (fun _ _ => opened) (fun _ _ => NativeSession.ret _) denied
  have admittedLaw := SubmissionFrameOn.ffiOutcomeLaw rt handle p before old (some ())
    (fun _ => charged) (pure (.error .failedFunction)) (PMF.pure (.error .failedFunction)) env g
    (fun _ _ => opened) (fun _ _ => NativeSession.ret _) admitted
  have same := congrFun (deniedLaw.symm.trans admittedLaw) (old,Except.error Error.failedFunction.code)
  simp [PMF.pure_map,PMF.pure_apply,Law.dirac,different] at same

#print axioms equal_code_distinct_state

private abbrev key : SpaceKey := ⟨.int,.absolute .nat⟩
private abbrev space : PackedSpace := ⟨key,{},.unit,trivial⟩
private def readOdometer (v : Value) :
    (match v with | .odometer _ => True | _ => False) → PackedOdometer := by
  cases v <;> intro tagged
  case odometer o => exact o
  all_goals exact False.elim tagged

private abbrev odometer := readOdometer (ffiMakeOdometer space) trivial
private def radius : Metric.Distance odometer.input.kind.M := (2 : Nat)
private def reportRadius : Metric.Distance odometer.input.kind.M := (1 : Nat)
private def cap : Rat × Rat := (6,0)
private def charge := scalarDPFilterCharge cap.2

private inductive Request where
  | taggedFailure
  | answer

private def render : Request → Int → Value
  | .taggedFailure, _ => .optional none
  | .answer, a => .mk .int a

private def laplace : key.SamplerMeas Int :=
  makeDiscreteLaplace space.domain space.metric 1 1 (by decide) (by decide)

private def answerLaplace : key.SamplerMeas Int :=
  makeDiscreteLaplace space.domain space.metric 1 2 (by decide) (by decide)

private def typed (q : Request) : key.SamplerMeas Value :=
  (match q with | .taggedFailure => laplace | .answer => answerLaplace).postprocess (render q)

private def lowered (q : Request) : key.Meas Value where
  inputDomain := (typed q).inputDomain
  inputMetric := (typed q).inputMetric
  inputCompatible := (typed q).inputCompatible
  map d := .ok ((typed q).map d)
  eval x := samplerRelease ((typed q).eval x)

private theorem lowered_refines (q : Request) : key.MeasurementRefines (lowered q) (typed q) :=
  ⟨rfl,rfl,fun _ => rfl,fun x => samplerRelease_refines ((typed q).eval x)⟩

private def request (q : Request) : SerialRequest odometer (· radius) where
  packed := .ofVerifiedSampler key (lowered q) ⟨typed q,lowered_refines q⟩
  key := rfl
  typed := typed q
  refines := lowered_refines q
  domain := by cases q <;> rfl
  metric := by cases q <;> rfl
  checked := by cases q <;> rfl
  cost := (typed q).map radius
  prepared := rfl

private abbrev Input := ValidInput odometer.input.domain
private abbrev State := SerialBudgetState odometer (Rat × Rat)
private def start : State := (0,(cap.1,1),[])

private def chargeLedger (s : (Rat × Rat) × List odometer.ChildMap) (q : Request) :
    Option ((Rat × Rat) × List odometer.ChildMap) :=
  recordBudgetCharge charge s ((request q).cost,(request q).publicMap)

private def admit (s : State) (q : Request) : Option State :=
  (chargeLedger s.2 q).map fun next => (s.1+1,next)

private noncomputable def reference : Protocol Input Request (Option Value) :=
  budgetProtocol (fun x q => ((request q).sampler x).law)
    (fun x q => (request q).normalized x) admit start

private def report (h : History Request (Option Value)) (_ : Unit) : Except Error RealizedPrivacyLoss :=
  reportBudgetLedger (h.filterMap fun (q,a) => a.map fun _ => (request q).publicMap) (· reportRadius)

private noncomputable def remaining : Protocol Input Request (Option Value) :=
  budgetProtocol (fun x q => ((request q).sampler x).law) (fun x q => (request q).normalized x)
    (fun r q => charge r (request q).cost) (cap.1,1)

private noncomputable def projectRemaining (x : Input) : reference.StateRefinement remaining x x where
  project := fun s => s.2.1
  init_eq := Law.dirac_push _ _
  step_eq xstate q := by
    change State at xstate
    cases h : charge xstate.2.1 (request q).cost <;>
      simp [reference,remaining,budgetProtocol,admit,chargeLedger,recordBudgetCharge,h,
        Law.dirac_push,Law.push_comp,Function.comp_def]

-- The analyst can choose any finite schedule of calls and reports. Admission
-- reads the real map at distance 2. Reports replay it at distance 1.
example (x y : Input)
    (close : MetricSpace.close odometer.input.domain odometer.input.metric x.val y.val radius) :
    (reference.withPublicTurns report).TranscriptPrivate x y
      (.symmetric {approxDP := some ⟨Numerics.roundUp cap.1,cap.2⟩}) := by
  apply Protocol.withPublicTurns_private
  intro analyst n
  rw [(projectRemaining x).view_eq analyst n,(projectRemaining y).view_eq analyst n]
  exact serialScalarFilter_approxDP (fun x q => ((request q).sampler x).law)
    (fun x q => (request q).normalized x) (fun q => (request q).cost) cap (by decide) x y
    (fun q => @SerialRequest.map_holds odometer radius (request q) x y close) analyst n

-- Compare the actual filter submission's return-world observation before
-- erasing the generation or ledger. Only the entropy offsets have to frame
-- the charged slot. The sampler proof supplies the frame at its return.
example (x : Input) (s : State) (q : Request)
    (cell : Std.Mutex (BudgetSlot ((Rat × Rat) × List odometer.ChildMap)))
    (rt : SerialMutex cell) (before : Entropy.Stream → Void IO.RealWorld) (entropy : Entropy.Session)
    (entry : ∀ᵐ ω ∂Entropy.iid, rt.atState (serialSlot s) (before ω))
    (source : ∀ next, charge s.2.1 (request q).cost = some next → ∀ᵐ ω ∂Entropy.iid,
      entropy.before ω = resultWorld (odometer.reserve (· radius) charge cell (request q).publicMap (before ω)) ∧
      Entropy.Opens ω (entropy.before ω) (entropy.handle ω) (entropy.after ω) (entropy.atOffset ω))
    (offsets : ∀ next, charge s.2.1 (request q).cost = some next → ∀ᵐ ω ∂Entropy.iid,
      ∀ k u, entropy.atOffset ω k u → rt.atState ⟨s.1+1,true,(next,(request q).publicMap::s.2.2)⟩ u) :
    let handle := odometer.bindFilterState radius x.val x.property charge cell
    ffiQueryableEvalStepLaw Entropy.iid rt.atState handle (request q).packed before =
      (reference.step x s q).push (fun (t,a) => (serialSlot t,a)) := by
  have frame next (admitted : charge s.2.1 (request q).cost = some next) :=
    runRelease_frame_of_offsets ((request q).refines.eval x.val) ((request q).normalized x) entropy
      ((source next admitted).mono fun _ h => h.2)
      (fun _ w => rt.atState ⟨s.1+1,true,(next,(request q).publicMap::s.2.2)⟩ w) (offsets next admitted)
  dsimp only
  rw [ffiQueryableEvalStepLaw_eq,
    odometer.bindFilterState_submit radius x.val x.property charge cell (request q).packed]
  change submissionStepLaw rt _ before = _
  rw [serial_submission_step_eq (· radius) charge x s (request q) cell rt before entropy entry source frame]
  cases h : charge s.2.1 (request q).cost <;>
    simp [reference,budgetProtocol,admit,chargeLedger,recordBudgetCharge,h,
      Law.dirac_push,Law.push_comp,Function.comp_def]

private def stepSampler (x : Input) (s : State) (q : Request) : Compact.Sampler (State × Option Value) :=
  match admit s q with
  | none => .pure (s,none)
  | some next => ((request q).sampler x).map fun a => (next,some a)

private theorem stepSampler_law (x : Input) (s : State) (q : Request) :
    (stepSampler x s q).law = reference.step x s q := by
  cases h : admit s q <;> simp [stepSampler,reference,budgetProtocol,h,
    Compact.Sampler.pure_law_dirac,Compact.Sampler.map_law_push]

private def runCall (x : Input) (s : State) (q : Request) (c : Compact.Cursor) :=
  runBudgetCursor chargeLedger q (((request q).sampler x).map (Except.ok (ε := Empty))) (serialSlot s) c

private def observeCall
    (r : Option ((Except Empty (Option Value) × BudgetSlot ((Rat × Rat) × List odometer.ChildMap)) ×
      Compact.Cursor)) : Option ((State × Option Value) × Compact.Cursor) :=
  r.map fun ((result,slot),d) =>
    let a := match result with
      | .ok a => a
      | .error e => nomatch e
    (((slot.generation,slot.budget),a),d)

private theorem runCall_eq (x : Input) (s : State) (q : Request) (c : Compact.Cursor) :
    observeCall (runCall x s q c) = (stepSampler x s q).run c := by
  unfold runCall observeCall stepSampler admit
  rw [runBudgetCursor_eq]
  cases h : chargeLedger s.2 q with
  | none =>
    rw [show serialSlot s = ⟨s.1,false,s.2⟩ from rfl,
      reserveBudgetSlot_reject chargeLedger s.1 s.2 q h]
    rfl
  | some next =>
    rw [show serialSlot s = ⟨s.1,false,s.2⟩ from rfl,
      reserveBudgetSlot_accept chargeLedger s.1 s.2 next q h]
    simp only [Option.map_some,Compact.Sampler.map,Compact.Sampler.run_bind,Compact.Sampler.run_pure]
    cases ((request q).sampler x).run c with
    | none => rfl
    | some result =>
      obtain ⟨a,d⟩ := result
      simp [Bind.bind,Option.bind,Except.map,finishBudgetSlot]

private def zeroInput : Input := ⟨(0 : Int),⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩⟩
private def tape := Compact.cursor [255,128,255,128,255,255,3,5]
private def failedState : State := (1,(4,1),[(request .taggedFailure).publicMap])
private def failedHistory : History Request (Option Value) := [(.taggedFailure,some (.optional none))]

private theorem failedCharge : charge start.2.1 (request .taggedFailure).cost = some (4,1) := by
  decide +kernel

private theorem failedAdmission : admit start .taggedFailure = some failedState := by
  simp only [admit,chargeLedger,recordBudgetCharge,failedCharge,Option.map_some]
  rfl

private def observedRun := do
  let ((s,a),c) ← observeCall (runCall zeroInput start .taggedFailure tape)
  let tagged := match a with | some (.optional none) => true | _ => false
  let loss := (reportBudgetLedger s.2.2 (· reportRadius)).toOption.bind RealizedPrivacyLoss.pureDP
  let ((t,b),d) ← observeCall (runCall zeroInput s .answer c)
  let finalLoss := (reportBudgetLedger t.2.2 (· reportRadius)).toOption.bind RealizedPrivacyLoss.pureDP
  return (tagged,s.2.1,loss,c.pos,b.bind (·.as .int),t.2.1,t.2.2.length,finalLoss,d.pos,d.view)

-- A tagged failure is an admitted result. Both Laplace draws advance the
-- same cursor, and the intervening report uses precisely the first map.
#guard observedRun == some (true,(4,1),some 1,4,some 0,(0,1),2,some 3,6,[3,5])

example : (report failedHistory ()).map RealizedPrivacyLoss.pureDP = .ok (some 1) := by
  change Except.ok ((realizedCosts [laplace.map reportRadius]).pureDP) = _
  congr 1
  decide +kernel

-- A rejected submission adds nothing to the replay; a completed declared
-- failure still charges its map, evaluated here at the smaller distance.
example : (serialReportReply request ((.answer,none)::failedHistory) (.mk .nat 1)).map
    RealizedPrivacyLoss.pureDP = .ok (some 1) := by
  change Except.ok ((realizedCosts [laplace.map reportRadius]).pureDP) = _
  congr 1
  decide +kernel

-- The prefix has full mass because the first request is admitted and its
-- public renderer returns the same tag on every completed Laplace draw.
example : reference.prefixState zeroInput failedHistory failedState = 1 := by
  classical
  unfold failedHistory
  rw [Protocol.prefixState]
  change (∑' t, Law.dirac start t *
    reference.step zeroInput t .taggedFailure (failedState,some (.optional none))) = 1
  rw [tsum_eq_single start]
  · rw [show Law.dirac start start = 1 by simp [Law.dirac],one_mul]
    rw [← stepSampler_law]
    simp only [stepSampler,failedAdmission,Compact.Sampler.map_law_push]
    change Law.push (((laplace.eval zeroInput.val).map (render .taggedFailure)).law)
      (fun a => (failedState,some a)) (failedState,some (.optional none)) = 1
    rw [Compact.Sampler.map_law_push,Law.push_comp]
    simpa [Law.push,Function.comp_apply,render,Compact.Sampler.Normalized] using
      (laplace.normalized zeroInput.val zeroInput.property)
  · intro t ht
    simp [Law.dirac,ht]

-- At a represented idle boundary the exported report uses the same ledger
-- replay as the adaptive reference protocol and leaves that state intact.
example (run : SerialOdometerRuntime odometer (· radius) charge) (w : Void IO.RealWorld)
    (entry : (run.mutex zeroInput).atState (serialSlot failedState) w) :
    let bound := odometer.bindFilterState radius zeroInput.val zeroInput.property charge (run.cell zeroInput)
    ∃ u, ffiOdometerPrivacyLoss (.queryable bound) (.mk .nat 1) w =
      EIO.ofExcept (((report failedHistory ()).map Value.realizedLoss).mapError Error.code) u ∧
      (run.mutex zeroInput).atState (serialSlot failedState) u := by
  obtain ⟨u,result,_,hu⟩ := odometer.ffiFilterReport_at radius zeroInput.val zeroInput.property charge
    (run.cell zeroInput) ((run.mutex zeroInput).restrictWrites (fun _ _ => False))
    (serialSlot failedState) (.mk .nat 1) (1 : Nat) rfl rfl w entry
  exact ⟨u,result,hu⟩

-- Reports need no prior submission. The checked filter's own installed
-- binding reads the empty ledger at the supported startup prefix.
example (run : SerialOdometerRuntime odometer (· radius) charge) (w : Void IO.RealWorld)
    (entry : (run.mutex zeroInput).atState (serialSlot start) w) :
    ∃ u, ffiOdometerPrivacyLoss (.queryable (odometer.bindFilterState radius zeroInput.val zeroInput.property
        charge (run.cell zeroInput))) (.mk .nat 1) w =
      EIO.ofExcept (((report [] ()).map Value.realizedLoss).mapError Error.code) u ∧
      (run.mutex zeroInput).atState (serialSlot start) u := by
  let init := scalarDPFilterStart odometer radius cap rfl
  have nz : ((run.protocolFor (cap.1,1) request).withPublicTurns (serialReportReply request)).prefixState
      zeroInput [] ([],start) ≠ 0 := by
    simp [Protocol.prefixState,Protocol.withPublicTurns,SerialOdometerRuntime.protocolFor,Law.dirac_push,Law.dirac,start]
  obtain ⟨u,result,after,_⟩ := init.ffiFilterReport_after_prefix (cap.1,1) rfl run request zeroInput
    [] [] start nz (.mk .nat 1) w entry (fun _ => True) (by intro A f w u a h read; trivial) trivial
  exact ⟨u,result,after⟩

-- Both input failures are observable public replies even with a nonempty
-- ledger. Neither failure takes a snapshot, so the full world is unchanged.
example (cell : Std.Mutex (BudgetSlot ((Rat × Rat) × List odometer.ChildMap))) (w : Void IO.RealWorld) :
    ffiOdometerPrivacyLoss (.queryable (odometer.bindFilterState radius zeroInput.val zeroInput.property charge cell))
      (.mk .nat 3) w = .error (Error.code .invalidDistance) w :=
  odometer.ffiFilterReport_error radius zeroInput.val zeroInput.property charge cell (.mk .nat 3) w _ rfl

example (cell : Std.Mutex (BudgetSlot ((Rat × Rat) × List odometer.ChildMap))) (w : Void IO.RealWorld) :
    ffiOdometerPrivacyLoss (.queryable (odometer.bindFilterState radius zeroInput.val zeroInput.property charge cell))
      (.optional none) w = .error (Error.code .type) w :=
  odometer.ffiFilterReport_error radius zeroInput.val zeroInput.property charge cell (.optional none) w _ rfl

example : serialReportReply request failedHistory (.mk .nat 3) = .error .invalidDistance := rfl
example : serialReportReply request failedHistory (.optional none) = .error .type := rfl

-- A malformed report is visible in the prefix but leaves the underlying
-- submission history and slot unchanged.
example (run : SerialOdometerRuntime odometer (· radius) charge) :
    ((run.protocolFor (cap.1,1) request).withPublicTurns (serialReportReply request)).prefixState zeroInput
      [(.inr (.optional none),.inr (.error .type))] ([],start) = 1 := by
  classical
  simp only [Protocol.prefixState,Protocol.withPublicTurns,SerialOdometerRuntime.protocolFor,Law.dirac_push]
  rw [tsum_eq_single (([],start) : History Request (Option Value) × State)]
  · simp [Law.dirac,start,show serialReportReply request [] (.optional none) = .error .type from rfl]
  · intro s hs
    have eq : Law.dirac (([],start) : History Request (Option Value) × State) s = 0 := by
      simp [Law.dirac,hs]
    exact mul_eq_zero.mpr (.inl eq)
