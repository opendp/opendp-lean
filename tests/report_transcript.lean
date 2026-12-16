import OpenDP.Dynamic.ReportTranscript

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
