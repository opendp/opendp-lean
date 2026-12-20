import OpenDP.ExecutionDefinitions
import OpenDP.Dynamic.EntropyLaw
import OpenDP.QueryableRefinement

open OpenDP OpenDP.Dynamic
open scoped ENNReal
open MeasureTheory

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
