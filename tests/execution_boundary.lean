import OpenDP.ExecutionDefinitions
import OpenDP.Dynamic.EntropyLaw
import OpenDP.Dynamic.PackedStartupLaw
import OpenDP.QueryableRefinement
import OpenDP.Measurements.Laplace
import Mathlib.Data.Set.Finite.List

open OpenDP OpenDP.Dynamic
open scoped ENNReal
open MeasureTheory

-- One exhausting prefix rules out the a.s.-complete return relation
-- needed to instantiate `runWorldTurns_eq`. A normalized reference
-- sampler does not make a backend with a bounded buffer total.
private theorem turnRefines_not_of_exhausted_prefix {S B W : Type}
    (actual : Entropy.Stream → Entropy.TurnReturn S B W → Prop)
    (step : Compact.Sampler (S × B)) (next : Entropy.TurnReturn S B W → Prop)
    (xs : List Sampling.Byte) (exhausted : ∀ ω ∈ Entropy.cylinder xs, ∀ ret, ¬ actual ω ret) :
    ¬ Entropy.TurnRefines actual step next := by
  rintro ⟨_,_,_,same,total,_,_⟩
  have completed : ∀ᵐ ω ∂Entropy.iid, ∃ ret, actual ω ret := by
    filter_upwards [same,total] with ω eq ⟨ret,h⟩
    exact ⟨ret,(eq ret).mpr h⟩
  have null : Entropy.iid {ω | ¬ ∃ ret, actual ω ret} = 0 := ae_iff.mp completed
  have subset : Entropy.cylinder xs ⊆ {ω | ¬ ∃ ret, actual ω ret} := by
    intro ω h
    change ¬ ∃ ret, actual ω ret
    rintro ⟨ret,run⟩
    exact exhausted ω h ret run
  have zeroMass : Entropy.iid (Entropy.cylinder xs) = 0 := measure_mono_null subset null
  rw [Entropy.iid_prefix] at zeroMass
  have nonzero : Sampling.weight xs ≠ 0 := by
    unfold Sampling.weight
    exact pow_ne_zero _ (by norm_num)
  exact nonzero zeroMass

/-- info: '_private.tests.execution_boundary.0.turnRefines_not_of_exhausted_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms turnRefines_not_of_exhausted_prefix

-- A fixed-size buffer has finitely many possible outputs. A successful
-- trace for a missing output cannot finish on that buffer: extension
-- would preserve whatever output the buffer produced.
private theorem finiteTapeExhaustion {A : Type} [Infinite A] (p : Compact.Sampler A)
    (positive : ∀ a, p.law a ≠ 0) (n : Nat) :
    ∃ xs : List Sampling.Byte, xs.length = n ∧ p.logical xs = none := by
  let outputs := (fun xs => (p.logical xs).map Prod.fst) '' {xs : List Sampling.Byte | xs.length = n}
  have finite := (List.finite_length_eq Sampling.Byte n).image
    (fun xs => (p.logical xs).map Prod.fst)
  have missing : ∃ a : A, some a ∉ outputs := by
    by_contra! all
    have incl : Set.range (some : A → Option A) ⊆ outputs := by
      rintro _ ⟨a,rfl⟩
      exact all a
    exact (Set.infinite_range_of_injective (Option.some_injective A)) (finite.subset incl)
  obtain ⟨a,missing⟩ := missing
  have trace : Nonempty (Sampling.Trace p.logical a) := by
    by_contra no
    let : IsEmpty (Sampling.Trace p.logical a) := not_nonempty_iff.mp no
    apply positive a
    change Sampling.denote p.logical a = 0
    simp [Sampling.denote]
  obtain ⟨⟨xs,hrun⟩⟩ := trace
  have long : n < xs.length := by
    by_contra! short
    let tail := List.replicate (n-xs.length) (0 : Sampling.Byte)
    apply missing
    refine ⟨xs ++ tail, ?_, ?_⟩
    · change (xs ++ tail).length = n
      simp [tail,Nat.add_sub_of_le short]
    · change (p.logical (xs ++ tail)).map Prod.fst = some a
      simpa only [List.nil_append,Option.map_some] using
        congrArg (Option.map Prod.fst) (p.extend hrun tail)
  have size : (xs.take n).length = n := by simp [Nat.min_eq_left long.le]
  refine ⟨xs.take n,size,?_⟩
  cases ran : p.logical (xs.take n) with
  | none => rfl
  | some out =>
    obtain ⟨b,rest⟩ := out
    have ext := p.extend ran (xs.drop n)
    rw [List.take_append_drop,hrun] at ext
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj ext)
    apply (missing ⟨xs.take n,size,?_⟩).elim
    change (p.logical (xs.take n)).map Prod.fst = some a
    rw [ran]
    rfl

private theorem laplaceAt_exhaustion (x : Int) (n : Nat) :
    ∃ xs : List Sampling.Byte, xs.length = n ∧ (laplaceAt 1 1 (by decide) (by decide) x).logical xs = none := by
  apply finiteTapeExhaustion
  intro a
  rw [laplaceAt_law,Compact.Sampler.discreteLaplace_law_pow]
  apply mul_ne_zero
  · intro zero
    have h := Compact.Sampler.discreteLaplace_zero_mul 1 1 (by decide) (by decide)
    dsimp only at h
    rw [zero,zero_mul] at h
    have lt : Real.exp (-(1 : ℝ) / 1) < 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_lt_exp.mpr
      norm_num
    have elt : ENNReal.ofReal (Real.exp (-(1 : ℝ) / 1)) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr lt
    exact (tsub_pos_of_lt elt).ne' (by simpa using h.symm)
  · exact pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))

private theorem boundedLaplace_not_turnRefines {S B W : Type}
    (actual : Entropy.Stream → Entropy.TurnReturn S B W → Prop)
    (step : Compact.Sampler (S × B)) (next : Entropy.TurnReturn S B W → Prop)
    (x : Int) (n : Nat) (completes : ∀ ω ret, actual ω ret →
      ((laplaceAt 1 1 (by decide) (by decide) x).run (Compact.cursor (Entropy.slice ω 0 n))).isSome) :
    ¬ Entropy.TurnRefines actual step next := by
  obtain ⟨xs,size,exhausted⟩ := laplaceAt_exhaustion x n
  apply turnRefines_not_of_exhausted_prefix actual step next xs
  intro ω h ret returned
  change Entropy.slice ω 0 xs.length = xs at h
  rw [size] at h
  have run := completes ω ret returned
  rw [h] at run
  have view := (laplaceAt 1 1 (by decide) (by decide) x).refines (Compact.cursor xs)
  rw [Compact.view_cursor,exhausted] at view
  cases (laplaceAt 1 1 (by decide) (by decide) x).run (Compact.cursor xs) <;>
    simp_all [Compact.viewResult]

#print axioms finiteTapeExhaustion
#print axioms laplaceAt_exhaustion

/-- info: '_private.tests.execution_boundary.0.boundedLaplace_not_turnRefines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundedLaplace_not_turnRefines

namespace ReplayWorld

-- This is an operational replay relation, not a roster. It admits any
-- number of bounded chunks from the turn's stream. Its only world state
-- is the cumulative consumed length, excluding prefetched unused bytes.
private def returns (step : S → Q → Compact.Sampler (S × B))
    (s : S) (q : Q) (w : Nat) (ω : Entropy.Stream) (ret : Entropy.TurnReturn S B Nat) : Prop :=
  ∃ chunks : List (List Sampling.Byte), ∃ rest,
    (∀ chunk ∈ chunks, chunk.length ≤ 4096) ∧
    chunks.flatten = Entropy.slice ω 0 chunks.flatten.length ∧
    (step s q).replay [] chunks = some (ret.observed,rest) ∧
    ret.world = w + (chunks.flatten.length - rest.length)

private theorem returns_onTrace {step : S → Q → Compact.Sampler (S × B)}
    {s : S} {q : Q} {w : Nat} {ω : Entropy.Stream} {z : S × B}
    (t : Sampling.Trace (step s q).logical z) (mem : ω ∈ Entropy.cylinder t.val) :
    returns step s q w ω ⟨z,w+t.val.length⟩ := by
  let chunks := t.val.map fun b => [b]
  have flat : chunks.flatten = t.val := List.flatMap_singleton' _
  refine ⟨chunks,[],?_,?_,?_,?_⟩
  · intro chunk hc
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc
    simp
  · rw [flat]
    exact mem.symm
  · rw [Compact.Sampler.replay_eq,List.nil_append,flat]
    exact t.property
  · simp [flat]

private theorem returns_trace {step : S → Q → Compact.Sampler (S × B)}
    {s : S} {q : Q} {w : Nat} {ω : Entropy.Stream} {ret : Entropy.TurnReturn S B Nat}
    (h : returns step s q w ω ret) :
    ∃ t : Sampling.Trace (step s q).logical ret.observed,
      ω ∈ Entropy.cylinder t.val ∧ ret.world = w + t.val.length := by
  obtain ⟨chunks,rest,_,flat,run,world⟩ := h
  rw [Compact.Sampler.replay_eq,List.nil_append] at run
  obtain ⟨used,joined,extend⟩ := (step s q).logical_causal _ _ _ run
  have tape : used ++ rest = Entropy.slice ω 0 (used.length + rest.length) := by
    rw [← List.length_append, ← joined]
    exact flat
  rw [← Entropy.slice_append ω 0 used.length rest.length] at tape
  have bytes : used = Entropy.slice ω 0 used.length := List.append_inj_left tape (by simp)
  refine ⟨⟨used,by simpa using extend []⟩,bytes.symm,?_⟩
  rw [world,joined,List.length_append,Nat.add_sub_cancel]

private theorem replayTurn_refines (step : S → Q → Compact.Sampler (S × B))
    (normalized : ∀ s q, (step s q).Normalized) (s : S) (q : Q) (w : Nat) :
    Entropy.TurnRefines (returns step s q w) (step s q) (fun ret => w ≤ ret.world) := by
  let p := step s q
  let obs := fun ω z => ∃ t : Sampling.Trace p.logical z, ω ∈ Entropy.cylinder t.val
  have total := Entropy.ae_trace p.logical p.logical_causal (normalized s q)
  refine ⟨obs,returns step s q w,?_,Filter.Eventually.of_forall fun _ _ => Iff.rfl,?_,?_,?_⟩
  · apply Entropy.discreteObservation_of_realizes p.logical p.logical_causal (normalized s q)
    · rintro ω a b ⟨t,ht⟩ ⟨u,hu⟩
      exact congrArg Sigma.fst (Entropy.trace_unique p.logical_causal ht hu)
    · exact Filter.Eventually.of_forall fun _ _ t ht => ⟨t,ht⟩
  · filter_upwards [total] with ω ⟨z,t,h⟩
    exact ⟨_,returns_onTrace t h⟩
  · intro z
    convert Entropy.trace_suffix p.logical p.logical_causal z [] using 2
    · ext ω
      simp [obs,Set.mem_iUnion]
    · simp [Compact.Sampler.law,p,Sampling.weight]
  · intro ω ret h
    obtain ⟨t,mem,world⟩ := returns_trace h
    refine ⟨⟨t,mem⟩,?_⟩
    change w ≤ ret.world
    rw [world]
    exact Nat.le_add_right _ _

private theorem replayWorld_eq (step : S → Q → Compact.Sampler (S × B))
    (normalized : ∀ s q, (step s q).Normalized) (analyst : Analyst Q B)
    (n : Nat) (s : S) (h : History Q B) (w : Nat) :
    Entropy.runWorldTurns (returns step) analyst n s h w = (Entropy.runTurns step analyst n s h).law := by
  refine Entropy.runWorldTurns_eq _ _ _ (fun _ _ v => w ≤ v) ?_ n s h w (Nat.le_refl _)
  intro s h v q hv _
  obtain ⟨obs,cert,discrete,same,total,mass,next⟩ := replayTurn_refines step normalized s q v
  exact ⟨obs,cert,discrete,same,total,mass,fun ω ret hr =>
    ⟨(next ω ret hr).1,hv.trans (next ω ret hr).2⟩⟩

#print axioms returns_onTrace
#print axioms returns_trace
#print axioms replayTurn_refines

/-- info: '_private.tests.execution_boundary.0.ReplayWorld.replayWorld_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms replayWorld_eq

end ReplayWorld

private def chargeOne (remaining : Nat) (_ : Unit) : Option Nat :=
  if 0 < remaining then some (remaining - 1) else none

private def throwAfterByte : Compact.Sampler (Except Unit Unit) :=
  Compact.Sampler.byte.map fun _ => .error ()

private def observeCursorRun
    (r : Option ((Except Unit (Option Unit) × BudgetSlot Nat) × Compact.Cursor)) :
    Option (Except Unit (Option Unit) × Nat × Bool × Nat × List Sampling.Byte) :=
  r.map fun ((outcome,slot),cursor) =>
    (outcome,slot.generation,slot.busy,slot.budget,cursor.view)

-- Both releases throw the same exception and charge once. Only the release
-- that actually samples leaves [5] for the next request.
example :
    observeCursorRun (runBudgetCursor chargeOne () throwAfterByte
      (BudgetSlot.initial 1) (Compact.cursor [3,5])) = some (.error (),1,false,0,[5]) := by
  rw [runBudgetCursor_eq]
  rfl

example :
    observeCursorRun (runBudgetCursor chargeOne () (Compact.Sampler.pure (.error ()))
      (BudgetSlot.initial 1) (Compact.cursor [3,5])) = some (.error (),1,false,0,[3,5]) := by
  rw [runBudgetCursor_eq]
  rfl

-- Denial leaves the entire cursor unused. Buffer exhaustion is distinct
-- from a completed exception and produces no finite-buffer result.
example :
    observeCursorRun (runBudgetCursor chargeOne () throwAfterByte
      (BudgetSlot.initial 0) (Compact.cursor [3,5])) = some (.ok none,0,false,0,[3,5]) := by
  rw [runBudgetCursor_eq]
  rfl

example : runBudgetCursor chargeOne () throwAfterByte (BudgetSlot.initial 1)
    (Compact.cursor []) = none := by
  rw [runBudgetCursor_eq]
  rfl

-- The review entry point exposes the same contracts consumed by the proofs.
-- No output law or mechanism-specific execution assumption is supplied for
-- this mixed deterministic/randomized native composition.
private def pairedRelease : Release (Nat × Sampling.Byte) := do
  let a ← samplerRelease Compact.Sampler.byte
  let n ← pure (a.val + 1)
  let b ← samplerRelease Compact.Sampler.byte
  return (n,b)

private def pairedSampler : Compact.Sampler (Nat × Sampling.Byte) :=
  Compact.Sampler.byte.bind fun a =>
    (Compact.Sampler.pure (a.val + 1)).bind fun n =>
      Compact.Sampler.byte.bind fun b => Compact.Sampler.pure (n,b)

example : Release.Refines pairedRelease pairedSampler :=
  (samplerRelease_refines _).bind fun a =>
    (Release.Refines.pure (a.val + 1)).bind fun n =>
      (samplerRelease_refines _).bind fun b => Release.Refines.pure (n,b)

private theorem pairedSampler_refillBound : pairedSampler.RefillBound 4096 := by
  unfold pairedSampler
  apply Compact.Sampler.byte_refillBound.bind
  intro a
  apply (Compact.Sampler.pure_refillBound _ _).bind
  intro n
  apply Compact.Sampler.byte_refillBound.bind
  intro b
  exact Compact.Sampler.pure_refillBound _ _

-- Two logical bytes need one native-size refill, not two. The general
-- horizon is 4097, so a second 4096-byte refill would be outside it.
example : Entropy.readHorizon 4096 2 0 = 4097 := rfl
example : Entropy.roundedRefill4096 2 = 4096 := rfl
example : ¬ (4096 + 4096 ≤ Entropy.readHorizon 4096 2 0) := by decide

-- If the logical endpoint is already buffered, the release reaches it
-- without any permitted refill, and the physical head stays put.
example (h : IO.FS.Handle) (ω : Entropy.Stream) (offset : Nat → Void IO.RealWorld → Prop)
    (i j : Nat) (c : Compact.Cursor) (w : Void IO.RealWorld) (hc : Entropy.CursorAt ω i j c)
    (hw : offset j w) (a : Nat × Sampling.Byte) (t : Sampling.Trace pairedSampler.logical a)
    (ht : Entropy.slice ω i t.val.length = t.val) (buffered : i + t.val.length ≤ j) :
    ∃ d u, pairedSampler.runBuffered h c w = .ok (a,d) u ∧
      Entropy.CursorAt ω (i + t.val.length) j d ∧ offset j u := by
  have noRefills : Entropy.RefillsWithin h ω (fun k v => k = j ∧ offset k v) 4096 j := by
    intro n k _ hw minSize _ fits
    omega
  obtain ⟨d,u,k,call,_,_,cursor,rfl,atEnd⟩ := pairedSampler.runBuffered_followsHorizon
    pairedSampler_refillBound noRefills i j c w hc ⟨rfl,hw⟩ a t ht
    (by rw [Entropy.readHorizon_buffered buffered])
  exact ⟨d,u,call,cursor,atEnd⟩

-- The finite-prefix hypothesis is conditioned on the successful trace;
-- no source contract beyond that trace's physical budget is needed.
example (session : Entropy.Session) (hn : pairedSampler.Normalized)
    (source : ∀ᵐ ω ∂Entropy.iid, session.atOffset ω 0 (session.after ω) ∧
      ∀ a (t : Sampling.Trace pairedSampler.logical a), ω ∈ Entropy.cylinder t.val →
        ∀ k w, session.atOffset ω k w → k + 4096 ≤ Entropy.readHorizon 4096 t.val.length 0 →
          ∃ u, Entropy.RefillPath (session.handle ω) 4096 w (Entropy.slice ω k 4096) u ∧
            session.atOffset ω (k+4096) u) :
    ∀ a, Entropy.iid {ω | ∃ d u, pairedSampler.runBuffered (session.handle ω) (Compact.cursor [])
      (session.after ω) = .ok (a,d) u} = pairedSampler.law a :=
  (pairedSampler.runBuffered_lawRefillsWithin hn pairedSampler_refillBound session
    (source.mono fun _ h => ⟨h.1,fun a t ht => Entropy.refillsWithin_4096_iff.mpr (h.2 a t ht)⟩)).2

/-- info: 'OpenDP.Compact.Sampler.runBuffered_lawWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Compact.Sampler.runBuffered_lawWithin

/-- info: 'OpenDP.Compact.Sampler.runBuffered_lawRefillsWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Compact.Sampler.runBuffered_lawRefillsWithin

/-- info: 'OpenDP.Entropy.Session.opensForAt_ofRounded4096' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Entropy.Session.opensForAt_ofRounded4096

/-- info: 'OpenDP.Entropy.Session.rounded4096_worlds_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Entropy.Session.rounded4096_worlds_bound

private theorem pairedRelease_followsWithin : Entropy.FollowsWithin pairedRelease pairedSampler.logical 4096 := by
  unfold pairedRelease pairedSampler
  apply Release.followsWithin_bind (samplerRelease_followsWithin _ Compact.Sampler.byte_refillBound)
  intro a
  apply Release.followsWithin_bind (Release.followsWithin_pure _ _)
  intro n
  apply Release.followsWithin_bind (samplerRelease_followsWithin _ Compact.Sampler.byte_refillBound)
  intro b
  exact Release.followsWithin_pure _ _

example (session : Entropy.Session) (hn : pairedSampler.Normalized)
    (source : session.OpensFor pairedSampler.logical 4096) :
    ∀ᵐ ω ∂Entropy.iid, ∃ a u, runRelease pairedRelease (session.before ω) = .ok a u :=
  (runRelease_lawWithin pairedRelease_followsWithin hn session source).1

-- The exact 4096-byte refill grid also suffices for the law of the
-- actual paired release, without changing the session's native open.
example (session : Entropy.Session) (hn : pairedSampler.Normalized)
    (source : ∀ᵐ ω ∂Entropy.iid,
      Entropy.openSource (session.before ω) = .ok (session.handle ω) (session.after ω) ∧
      session.atOffset ω 0 (session.after ω) ∧
      ∀ a (t : Sampling.Trace pairedSampler.logical a), ω ∈ Entropy.cylinder t.val →
        Entropy.RefillsWithin (session.handle ω) ω (session.atOffset ω) 4096
          (Entropy.roundedRefill4096 t.val.length)) :
    ∀ a, Entropy.iid {ω | ∃ u, runRelease pairedRelease (session.before ω) = .ok a u} = pairedSampler.law a :=
  (runRelease_lawWithin pairedRelease_followsWithin hn session.aligned4096
    (source.mono fun ω ⟨opened,zero,reads⟩ => session.opensForAt_ofRounded4096 _ ω opened zero reads)).2

-- A positive finite budget (not an infinite read contract) already
-- prevents an ideal session from reusing a fixed full entry world.
example (session : Entropy.Session) (hn : pairedSampler.Normalized)
    (w : Void IO.RealWorld) (same : ∀ᵐ ω ∂Entropy.iid, session.before ω = w) :
    ¬ session.OpensFor pairedSampler.logical 4096 := by
  apply session.not_opensFor_fixedWorld _ _ pairedSampler.logical_causal hn le_rfl _ w same
  intro a t
  have reads : 0 < t.val.length := by
    cases h : t.val with
    | nil =>
      have ok := t.property
      rw [h] at ok
      have emptyRead : (Compact.cursor []).read = none := rfl
      simp [pairedSampler,Compact.Sampler.logical,Compact.Sampler.run_bind,Compact.Sampler.run_byte,
        emptyRead,Compact.viewResult] at ok
    | cons b bs => simp
  exact reads

/-- info: 'OpenDP.Entropy.Session.not_opensFor_fixedWorld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Entropy.Session.not_opensFor_fixedWorld

/-- info: 'OpenDP.Entropy.Session.iid_prefixAt_worlds_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Entropy.Session.iid_prefixAt_worlds_le

/-- info: 'OpenDP.Entropy.Session.not_opensFor_identityResume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Entropy.Session.not_opensFor_identityResume

-- Exercise the actual EIO release composition with a preexisting cursor
-- and a file-backed refill, then reuse its suffix in a subsequent release.
-- The file is deterministic; this tests transport, not entropy quality.
#eval IO.FS.withTempFile fun _ path => do
  let bytes := (List.range 4096).map fun i => UInt8.ofNat (29 + i)
  IO.FS.writeBinFile path ⟨bytes.toArray⟩
  let h ← IO.FS.Handle.mk path .read
  let initial := Compact.cursor [11]
  let (answer,c) ← EIO.toIO (fun _ => IO.userError "paired release failed") (pairedRelease h initial)
  unless answer.1 == 12 && answer.2.val == 29 do
    throw (IO.userError "native release composition changed a value")
  let tape := initial.view ++ (Compact.cursor (bytes.map fun (b : UInt8) => ⟨b.toNat,b.toNat_lt⟩)).view
  unless pairedSampler.logical tape == some (answer,c.view) do
    throw (IO.userError "native release composition lost the unused interval")
  let (next,d) ← EIO.toIO (fun _ => IO.userError "suffix release failed")
    (samplerRelease Compact.Sampler.byte h c)
  unless next.val == 30 && d.view.length == 4094 do
    throw (IO.userError "subsequent release failed to reuse prefetched entropy")
  let h' ← IO.FS.Handle.mk path .read
  let (both,tail) ← pairedSampler.runBuffered h' (Compact.cursor [])
  unless both.1 == 30 && both.2.val == 30 && tail.view.length == 4094 do
    throw (IO.userError "buffered sampler failed on one finite bulk refill")
  unless (← h'.read 1).size == 0 do
    throw (IO.userError "finite test source did not reach EOF after one refill")

-- Observation semantics must not silently identify unrelated errors with
-- public admission denial, even though neither is a successful value.
example (e : Error) (u : Void IO.RealWorld) :
    (EST.Out.error e u : EST.Out Error IO.RealWorld Value) = submissionResponse none u ↔
      e = .failedFunction := by
  simp [submissionResponse]
