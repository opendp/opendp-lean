import OpenDP.Dynamic.RegistryRetirement

open OpenDP OpenDP.Dynamic

private noncomputable def child : Protocol Unit Unit Bool where
  State := Unit
  init _ := Law.dirac ()
  step _ s _ := Law.dirac (s,true)
  init_probability _ := Law.dirac_probability _
  step_probability _ _ _ := Law.dirac_probability _

private abbrev Requests := ConcurrentQuery Unit Unit
private abbrev Replies := ConcurrentAnswer Bool

private def roster : History Requests Replies → List (Option Unit)
  | (_, some (.inr true)) :: _ => [none]
  | _ => [some ()]

private def ask : Analyst Requests Replies
  | [] => some (.inl ())
  | _ => some (.inr (0,()))

-- The first query reaches the live child. Its true reply retires the
-- client binding before the next query to the same original index.
-- The log retains that index and records a denial, not a new reply.
example : ((concurrentProtocol (fun (_ : Unit) => child) (fun _ _ => some ()) ()).rewriteQueries
      (retirementPolicy roster)).view () ask 3 =
    Law.dirac [(.inr (0,()),none),(.inr (0,()),some (.inr true)),(.inl (),some (.inl 0))] := by
  simp [Protocol.view,Protocol.rewriteQueries,Protocol.run,concurrentProtocol,concurrentStep,
    retirementPolicy,clientIndex,roster,ask,child,Law.dirac_push,Law.dirac_bind]

private noncomputable def base := concurrentProtocol (fun (_ : Unit) => child) (fun _ _ => some ()) ()

private def logged : History Requests Replies :=
  [(.inr (0,()),none),(.inr (0,()),some (.inr true)),(.inl (),some (.inl 0))]

-- The underlying state weights use the out-of-range request, and not
-- a second query to the child's frozen slot. The visible log is intact.
example (s : base.State) : ((base.rewriteQueries (retirementPolicy roster)).prefixState () logged) (logged,s) =
    base.prefixState () [(.inr (1,()),none),(.inr (0,()),some (.inr true)),(.inl (),some (.inl 0))] s := by
  rw [Protocol.rewriteQueries_prefixState]
  simp only [ite_true]
  rfl
