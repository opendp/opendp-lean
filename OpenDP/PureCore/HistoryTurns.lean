module

public import OpenDP.PureCore.Sum

@[expose] public section

open scoped ENNReal

namespace OpenDP.PureCore

set_option warningAsError true

/-! # Turns answered from the history

A protocol may answer some queries itself, without consulting its private
part, when the answer is a function of the public history alone. Which
queries those are may also depend on the history: a privacy filter answers
every invocation after it halts with a refusal. Both preserve the roster
contract (`RosterLeafPrivacy.withHistoryTurns`). The proof is a simulation:
an analyst of the new protocol is replayed against the old one, and its
transcript is a deterministic rendering of the old transcript. -/

/-! ## Routing queries by history -/

section Route

variable {X A A' : Type} {Q : Type uq} {Q' : Type uq'}

/-- The protocol with each query translated by `σ`, which may read the
    history so far, and each answer by `ρ`. -/
noncomputable def _root_.OpenDP.Protocol.route.{vq, vq', vs} {X A A' : Type} {Q : Type vq}
    {Q' : Type vq'} (p : Protocol.{vq, vs} X Q A) (σ : History Q' A' → Q' → Q) (ρ : A → A') :
    Protocol.{vq', max vq' vs} X Q' A' where
  State := History Q' A' × p.State
  init x := (p.init x).push fun s => ([], s)
  step x s q := (p.step x s.2 (σ s.1 q)).push fun z => (((q, ρ z.2) :: s.1, z.1), ρ z.2)
  init_probability x := (p.init x).push_probability (p.init_probability x) _
  step_probability x s q := (p.step x s.2 (σ s.1 q)).push_probability (p.step_probability x s.2 _) _

/-- A state of the routed protocol. -/
def _root_.OpenDP.Protocol.routeState {X A A' : Type} {Q : Type vq} {Q' : Type vq'}
    (p : Protocol.{vq, vs} X Q A) (σ : History Q' A' → Q' → Q) (ρ : A → A') (h : History Q' A')
    (s : p.State) : (p.route σ ρ).State := (h, s)

/-- The routed transcript, recovered from the original one. -/
def routeHistory (back : Q → Q') (ρ : A → A') : History Q A → History Q' A' :=
  List.map fun z => (back z.1, ρ z.2)

/-- The analyst of the original protocol that asks what `analyst` asks,
    translated. -/
def routeAnalyst (σ : History Q' A' → Q' → Q) (back : Q → Q') (ρ : A → A')
    (analyst : Analyst Q' A') : Analyst Q A :=
  fun h => (analyst (routeHistory back ρ h)).map (σ (routeHistory back ρ h))

theorem _root_.OpenDP.Protocol.route_run (p : Protocol.{uq, us} X Q A) (σ : History Q' A' → Q' → Q)
    (ρ : A → A') (back : Q → Q') (hσ : ∀ h q, back (σ h q) = q) (x : X) (analyst : Analyst Q' A') :
    ∀ n (s : p.State) (h : History Q A),
      (p.route σ ρ).run x analyst n (p.routeState σ ρ (routeHistory back ρ h) s) (routeHistory back ρ h) =
        (p.run x (routeAnalyst σ back ρ analyst) n s h).push (routeHistory back ρ)
  | 0, s, h => by
    rw [Protocol.run.eq_1, Protocol.run.eq_1, Law.dirac_push]
  | n+1, s, h => by
    rw [Protocol.run.eq_2 (p.route σ ρ) x analyst _ _ n, Protocol.run.eq_2 p x _ s h n]
    simp only [routeAnalyst]
    cases ha : analyst (routeHistory back ρ h) with
    | none => exact (Law.dirac_push _ _).symm
    | some q =>
      simp only [Option.map_some]
      refine (Law.push_bind (p.step x s (σ (routeHistory back ρ h) q))
        (fun z => (p.routeState σ ρ ((q, ρ z.2) :: routeHistory back ρ h) z.1, ρ z.2))
        (fun z : (p.route σ ρ).State × A' => (p.route σ ρ).run x analyst n z.1
          ((q, z.2) :: routeHistory back ρ h))).trans ?_
      rw [Law.push_bind_right]
      congr 1
      funext z
      obtain ⟨t, a⟩ := z
      have hq : (q, ρ a) :: routeHistory back ρ h =
          routeHistory back ρ ((σ (routeHistory back ρ h) q, a) :: h) := by
        simp [routeHistory, hσ]
      simp only [Function.comp_apply]
      rw [hq]
      exact p.route_run σ ρ back hσ x analyst n t _

/-- A routed view is a rendering of a view of the original protocol. -/
theorem _root_.OpenDP.Protocol.route_view (p : Protocol.{uq, us} X Q A) (σ : History Q' A' → Q' → Q)
    (ρ : A → A') (back : Q → Q') (hσ : ∀ h q, back (σ h q) = q) (x : X) (analyst : Analyst Q' A')
    (n : Nat) : (p.route σ ρ).view x analyst n =
      (p.view x (routeAnalyst σ back ρ analyst) n).push (routeHistory back ρ) := by
  rw [Protocol.view, Protocol.view, Law.push_bind_right]
  change ((p.init x).push (fun s => p.routeState σ ρ [] s)).bind _ = _
  rw [Law.push_bind]
  congr 1
  funext s
  exact p.route_run σ ρ back hσ x analyst n s []

theorem RosterLeafPrivacy.route.{vq, vq', vs} {X A A' : Type} {Q : Type vq} {Q' : Type vq'}
    {p : Protocol.{vq, vs} X Q A} (σ : History Q' A' → Q' → Q) (ρ : A → A') (back : Q → Q')
    (hσ : ∀ h q, back (σ h q) = q) {x y : X} {g : PrivacyGuarantee}
    (h : RosterLeafPrivacy p x y g) : RosterLeafPrivacy (p.route σ ρ) x y g :=
  RosterLeafPrivacy.of_simulation (fun p => p.route σ ρ) (fun a _ => routeAnalyst σ back ρ a)
    (fun _ _ => routeHistory back ρ) (fun p z a n => p.route_view σ ρ back hσ z a n) h

end Route

/-! ## Public turns -/

/-- Queries of a second kind answered from the history preserve the roster
    contract. -/
theorem RosterLeafPrivacy.withPublicTurns {X A B : Type} {Q : Type uq} {R : Type ur}
    {p : Protocol.{uq, us} X Q A} (answer : History Q A → R → B) {x y : X} {g : PrivacyGuarantee}
    (h : RosterLeafPrivacy p x y g) : RosterLeafPrivacy (p.withPublicTurns answer) x y g :=
  RosterLeafPrivacy.of_simulation (fun p => p.withPublicTurns answer)
    (fun a n h => (publicTurnReplay answer a n [] [] (h.reverse.map Prod.snd)).1)
    (fun a n h => (publicTurnReplay answer a n [] [] (h.reverse.map Prod.snd)).2)
    (fun p z a n => p.withPublicTurns_view answer z a n) h

/-! ## Turns chosen by history -/

section HistoryTurns

variable {X A : Type} {Q : Type uq}

/-- Route a query to the public side when `stop` answers it. -/
def historyTurn (stop : History Q A → Q → Option A) (h : History Q A) (q : Q) : Q ⊕ (Q × A) :=
  match stop h q with
  | some a => .inr (q, a)
  | none => .inl q

theorem historyTurn_back (stop : History Q A → Q → Option A) (h : History Q A) (q : Q) :
    Sum.elim id Prod.fst (historyTurn stop h q) = q := by
  unfold historyTurn
  cases stop h q <;> rfl

/-- The protocol in which every query that `stop` answers, given the
    history so far, gets that answer without a step of `p`. -/
noncomputable def _root_.OpenDP.Protocol.withHistoryTurns (p : Protocol.{uq, us} X Q A)
    (stop : History Q A → Q → Option A) : Protocol X Q A :=
  (p.withPublicTurns (fun _ (r : Q × A) => r.2)).route (historyTurn stop) (Sum.elim id id)

/-- The analyst of `p` that a history-turn analyst is replayed as. -/
def historyPull (stop : History Q A → Q → Option A) (analyst : Analyst Q A) (n : Nat) :
    Analyst Q A := fun h =>
  (publicTurnReplay (fun _ (r : Q × A) => r.2)
    (routeAnalyst (historyTurn stop) (Sum.elim id Prod.fst) (Sum.elim id id) analyst) n [] []
    (h.reverse.map Prod.snd)).1

/-- The history-turn transcript, rendered from a transcript of `p`. -/
def historyRender (stop : History Q A → Q → Option A) (analyst : Analyst Q A) (n : Nat) :
    History Q A → History Q A := fun h =>
  routeHistory (Sum.elim id Prod.fst) (Sum.elim id id)
    (publicTurnReplay (fun _ (r : Q × A) => r.2)
      (routeAnalyst (historyTurn stop) (Sum.elim id Prod.fst) (Sum.elim id id) analyst) n [] []
      (h.reverse.map Prod.snd)).2

theorem _root_.OpenDP.Protocol.withHistoryTurns_view (p : Protocol.{uq, us} X Q A)
    (stop : History Q A → Q → Option A) (x : X) (analyst : Analyst Q A) (n : Nat) :
    (p.withHistoryTurns stop).view x analyst n =
      (p.view x (historyPull stop analyst n) n).push (historyRender stop analyst n) := by
  rw [Protocol.withHistoryTurns, Protocol.route_view _ _ _ _ (historyTurn_back stop),
    Protocol.withPublicTurns_view, Law.push_comp]
  rfl

/-- Turns answered from the history preserve the roster contract, whatever
    the answers and whichever turns they are. -/
theorem RosterLeafPrivacy.withHistoryTurns {p : Protocol.{uq, us} X Q A}
    (stop : History Q A → Q → Option A) {x y : X} {g : PrivacyGuarantee}
    (h : RosterLeafPrivacy p x y g) : RosterLeafPrivacy (p.withHistoryTurns stop) x y g :=
  RosterLeafPrivacy.of_simulation (fun p => p.withHistoryTurns stop) (historyPull stop)
    (historyRender stop) (fun p z a n => p.withHistoryTurns_view stop z a n) h

end HistoryTurns

/-! ## Turns chosen by a summary of the history

A state that holds the history lives in the universe of the queries. When
the decision needs only a running summary of the history, the summary can
be held instead, and the protocol keeps the state universe of `p`. -/

section SummaryTurns

variable {X A : Type} {Q : Type uq} {S : Type ut}

/-- The summary of a history, newest exchange first, from `s0`. -/
def summarize (s0 : S) (update : S → Q → A → S) : History Q A → S :=
  List.foldr (fun z s => update s z.1 z.2) s0

/-- The protocol in which every query that `stop` answers, given the
    summary so far, gets that answer without a step of `p`. -/
noncomputable def _root_.OpenDP.Protocol.withSummaryTurns.{vq, vs, vt} {X A : Type} {Q : Type vq}
    {S : Type vt} (p : Protocol.{vq, vs} X Q A) (s0 : S) (update : S → Q → A → S)
    (stop : S → Q → Option A) : Protocol.{vq, max vt vs} X Q A where
  State := S × p.State
  init x := (p.init x).push fun s => (s0, s)
  step x s q := match stop s.1 q with
    | some a => Law.dirac ((update s.1 q a, s.2), a)
    | none => (p.step x s.2 q).push fun z => ((update s.1 q z.2, z.1), z.2)
  init_probability x := (p.init x).push_probability (p.init_probability x) _
  step_probability x s q := by
    split
    · exact Law.dirac_probability _
    · exact (p.step x s.2 q).push_probability (p.step_probability x s.2 q) _

/-- Holding the history refines holding its summary. -/
noncomputable def _root_.OpenDP.Protocol.withSummaryTurns_refinement (p : Protocol.{uq, us} X Q A)
    (s0 : S) (update : S → Q → A → S) (stop : S → Q → Option A) (x : X) :
    (p.withHistoryTurns fun h q => stop (summarize s0 update h) q).StateRefinement
      (p.withSummaryTurns s0 update stop) x x where
  project s := (summarize s0 update s.1, s.2.2)
  init_eq := by
    simp only [Protocol.withHistoryTurns, Protocol.route, Protocol.withPublicTurns,
      Protocol.withSummaryTurns, Law.push_comp]
    rfl
  step_eq s q := by
    simp only [Protocol.withHistoryTurns, Protocol.route, Protocol.withPublicTurns,
      Protocol.withSummaryTurns, historyTurn]
    cases stop (summarize s0 update s.1) q with
    | some a =>
      simp only [Law.dirac_push]
      rfl
    | none =>
      simp only [Law.push_comp]
      rfl

/-- Turns answered from a summary of the history preserve the roster
    contract. -/
theorem RosterLeafPrivacy.withSummaryTurns.{vq, vs, vt} {X A : Type} {Q : Type vq} {S : Type vt}
    {p : Protocol.{vq, vs} X Q A} (s0 : S) (update : S → Q → A → S) (stop : S → Q → Option A)
    {x y : X} {g : PrivacyGuarantee} (h : RosterLeafPrivacy p x y g) :
    RosterLeafPrivacy (p.withSummaryTurns s0 update stop) x y g :=
  RosterLeafPrivacy.of_simulation (fun p => p.withSummaryTurns s0 update stop)
    (historyPull fun h q => stop (summarize s0 update h) q)
    (historyRender fun h q => stop (summarize s0 update h) q)
    (fun p z a n => ((p.withSummaryTurns_refinement s0 update stop z).view_eq a n).symm.trans
      (p.withHistoryTurns_view _ z a n)) h

end SummaryTurns

end OpenDP.PureCore
