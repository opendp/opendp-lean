import OpenDP.Dynamic.ReportTranscript
import OpenDP.Dynamic.ReportTurns

open OpenDP

private noncomputable def echo : Protocol Unit Bool Bool where
  State := Unit
  init _ := Law.dirac ()
  step _ s q := Law.dirac (s,q)
  init_probability _ := Law.dirac_probability _
  step_probability _ _ _ := Law.dirac_probability _

private def report (h : History Bool Bool) : Bool := h.length == 1

private def ask : Analyst Bool (Bool × Bool)
  | [] => some false
  | [(_,false,true)] => some true
  | _ => none

-- The second request occurs only after receiving the first annotation.
-- The stop condition and augmented replies belong to the same transcript.
example : (echo.annotateReplies report).view () ask 4 =
    Law.dirac [(true,true,false),(false,false,true)] := by
  simp [Protocol.view,Protocol.run,Protocol.annotateReplies,echo,ask,report,Law.dirac_push,Law.dirac_bind]

private def counts (h : History Bool Bool) (_ : Unit) : Nat := h.length

private def mixed : Analyst (Bool ⊕ Unit) (Bool ⊕ Nat)
  | [] | [(.inr (),.inr 0)] => some (.inr ())
  | [(.inr (),.inr 0),(.inr (),.inr 0)] => some (.inl true)
  | [(.inl true,.inl true),_,_] => some (.inr ())
  | [(.inr (),.inr 1),_,_,_] => some (.inl false)
  | [(.inl false,.inl false),_,_,_,_] => some (.inr ())
  | _ => none

private def echoTrace (drive : Analyst Bool Bool) : Nat → History Bool Bool → History Bool Bool
  | 0,h => h
  | n+1,h => match drive h with
    | none => h
    | some q => echoTrace drive n ((q,q)::h)

private theorem echo_view (drive : Analyst Bool Bool) (n : Nat) :
    echo.view () drive n = Law.dirac (echoTrace drive n []) := by
  have run (h : History Bool Bool) : echo.run () drive n () h = Law.dirac (echoTrace drive n h) := by
    induction n generalizing h with
    | zero => rfl
    | succ n ih =>
      simp only [Protocol.run,echoTrace]
      cases drive h with
      | none => rfl
      | some q => simpa only [echo,Law.dirac_bind] using ih ((q,q)::h)
  simpa only [Protocol.view,echo,Law.dirac_bind] using run []

-- Two reads before the first call, another read between calls, and a
-- final read even when the underlying analyst has no more queries.
example : (echo.withPublicTurns counts).view () mixed 9 = Law.dirac
    [(.inr (),.inr 2),(.inl false,.inl false),(.inr (),.inr 1),(.inl true,.inl true),(.inr (),.inr 0),(.inr (),.inr 0)] := by
  rw [Protocol.withPublicTurns_view,echo_view,Law.dirac_push]
  rfl

/-- info: 'OpenDP.Dynamic.RecursiveRegistryRuntime.rawReportTurn_after_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Dynamic.RecursiveRegistryRuntime.rawReportTurn_after_prefix

/-- info: 'OpenDP.Dynamic.RecursiveRegistryRuntime.rawReportTurns_private' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Dynamic.RecursiveRegistryRuntime.rawReportTurns_private

/-- info: 'OpenDP.Dynamic.RecursiveRegistryRuntime.rawReportTurns_strongMixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Dynamic.RecursiveRegistryRuntime.rawReportTurns_strongMixture

-- A report-only horizon stops without using or consuming a call.
example : (echo.withPublicTurns counts).view () mixed 2 = Law.dirac [(.inr (),.inr 0),(.inr (),.inr 0)] := by
  rw [Protocol.withPublicTurns_view,echo_view,Law.dirac_push]
  rfl
