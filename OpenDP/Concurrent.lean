module

public import OpenDP.Protocols

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- The registry is heterogeneous in the hidden state of each mechanism.
    Handles are stable indices in append order. -/
abbrev ConcurrentState (child : I → Protocol X Q A) (R : Type) :=
  R × List ((i : I) × (child i).State)

/-- The shared admission and routing algorithm. Only the private child
    operations and the interpretation of pure and map depend on the
    sampling effect. -/
def concurrentStep {F : Type → Type v} (child : I → Protocol X Q A)
    (pure : {B : Type} → B → F B)
    (map : {B C : Type} → F B → (B → C) → F C)
    (init : (i : I) → X → F (child i).State)
    (step : (i : I) → X → (child i).State → Q → F ((child i).State × A))
    (admit : R → I → Option R) (x : X)
    (s : ConcurrentState child R) (query : ConcurrentQuery I Q) :
    F (ConcurrentState child R × ConcurrentAnswer A) :=
  match query with
  | .inl i =>
    match admit s.1 i with
    | none => pure (s,none)
    | some next => map (init i x) fun t =>
      ((next,s.2 ++ [⟨i,t⟩]),some (.inl s.2.length))
  | .inr (k,q) =>
    match s.2[k]? with
    | none => pure (s,none)
    | some ⟨i,t⟩ => map (step i x t q) fun (u,a) =>
      ((s.1,s.2.set k ⟨i,u⟩),some (.inr a))

/-- Reserve the entire declared cost at start, independently initialize
    the selected child, and route subsequent queries to its state.
    No child must terminate before another child is started or queried. -/
noncomputable def concurrentProtocol (child : I → Protocol X Q A)
    (admit : R → I → Option R) (initial : R) :
    Protocol X (ConcurrentQuery I Q) (ConcurrentAnswer A) where
  State := ConcurrentState child R
  init _ := Law.dirac (initial,[])
  step := concurrentStep (F := Law) child (fun a => Law.dirac a) (fun p f => p.push f)
    (fun i => (child i).init) (fun i => (child i).step) admit
  init_probability _ := Law.dirac_probability _
  step_probability x s query := by
    cases query with
    | inl i =>
      change (match admit s.1 i with
        | none => Law.dirac (s,none)
        | some next => ((child i).init x).push fun t =>
          ((next,s.2 ++ [⟨i,t⟩]),some (.inl s.2.length)) :
        Law (ConcurrentState child R × ConcurrentAnswer A)).IsProbability
      split
      · exact Law.dirac_probability _
      · exact Law.push_probability _ ((child i).init_probability x) _
    | inr kq =>
      obtain ⟨k,q⟩ := kq
      change (match s.2[k]? with
        | none => Law.dirac (s,none)
        | some ⟨i,t⟩ => ((child i).step x t q).push fun (u,a) =>
          ((s.1,s.2.set k ⟨i,u⟩),some (.inr a)) :
        Law (ConcurrentState child R × ConcurrentAnswer A)).IsProbability
      cases he : s.2[k]? with
      | none => exact Law.dirac_probability _
      | some entry =>
        obtain ⟨i,t⟩ := entry
        exact Law.push_probability _ ((child i).step_probability x t q) _

/-- Local joint kernel refinements compose through the existing
    concurrent dispatcher. Child projections preserve the slot selector;
    no equality of native addresses or order of child queries is needed.
    The root projection can also erase public ledger bookkeeping. -/
noncomputable def concurrentProtocol_refinement (concrete : I → Protocol X Q A) (verified : I → Protocol Y Q A)
    (nativeCharge : T → I → Option T) (charge : R → I → Option R) (initial : T)
    (root : T → R) (hcharge : ∀ r i, (nativeCharge r i).map root = charge (root r) i)
    (x : X) (y : Y) (child : ∀ i, (concrete i).StateRefinement (verified i) x y) :
    (concurrentProtocol concrete nativeCharge initial).StateRefinement
      (concurrentProtocol verified charge (root initial)) x y := by
  let entry : ((i : I) × (concrete i).State) → ((i : I) × (verified i).State) :=
    fun e => ⟨e.1,(child e.1).project e.2⟩
  let erase : ConcurrentState concrete T → ConcurrentState verified R :=
    fun s => (root s.1,s.2.map entry)
  refine ⟨erase,Law.dirac_push _ _,?_⟩
  rintro ⟨r,cs⟩ (i | ⟨k,q⟩)
  · have h := hcharge r i
    cases hn : nativeCharge r i with
    | none =>
      have hv : charge (root r) i = none := by simpa [hn] using h.symm
      simp only [concurrentProtocol,concurrentStep,erase,hn,hv]
      exact Law.dirac_push _ _
    | some next =>
      have hv : charge (root r) i = some (root next) := by simpa [hn] using h.symm
      simp only [concurrentProtocol,concurrentStep,erase,hn,hv]
      rw [Law.push_comp,← (child i).init_eq,Law.push_comp]
      simp only [Function.comp_def,List.map_append,List.map_cons,List.map_nil,List.length_map,entry]
  · cases hk : cs[k]? with
    | none =>
      simp only [concurrentProtocol,concurrentStep,erase,hk,List.getElem?_map,Option.map_none]
      exact Law.dirac_push _ _
    | some e =>
      obtain ⟨i,t⟩ := e
      simp only [concurrentProtocol,concurrentStep,erase,hk,List.getElem?_map,Option.map_some,entry]
      rw [Law.push_comp,← (child i).step_eq t q,Law.push_comp]
      simp only [Function.comp_def,List.map_set]

/-- Replay contains only public information: the admission state and
    each allocated child's local history, indexed by its public handle. -/
abbrev ConcurrentReplayState (I Q A R : Type) :=
  R × List (I × History Q A)

/-- Check a prescribed answer against public routing and admission.
    Private answers are not validated here; their probability belongs
    to the corresponding child prefix. -/
def concurrentReplayStep (admit : R → I → Option R)
    (s : ConcurrentReplayState I Q A R) (query : ConcurrentQuery I Q)
    (answer : ConcurrentAnswer A) : Option (ConcurrentReplayState I Q A R) :=
  match query with
  | .inl i =>
    match admit s.1 i, answer with
    | none, none => some s
    | some next, some (.inl k) =>
      if k = s.2.length then some (next,s.2 ++ [(i,[])]) else none
    | _, _ => none
  | .inr (k,q) =>
    match s.2[k]?, answer with
    | none, none => some s
    | some (i,h), some (.inr a) =>
      some (s.1,s.2.set k (i,(q,a)::h))
    | _, _ => none

/-- An admitted spawn has exactly one possible public response. -/
theorem concurrentReplayStep_spawn (admit : R → I → Option R)
    (r next : R) (hs : List (I × History Q A)) (i : I)
    (ha : admit r i = some next) (a : ConcurrentAnswer A) :
    concurrentReplayStep admit (r,hs) (.inl i) a =
      (by classical exact if a = some (.inl hs.length) then some (next,hs ++ [(i,[])]) else none) := by
  classical
  cases a with
  | none => simp [concurrentReplayStep,ha]
  | some a => cases a <;> simp [concurrentReplayStep,ha]

/-- Both kinds of rejected request have the same public response. -/
theorem concurrentReplayStep_reject (admit : R → I → Option R)
    (r : R) (hs : List (I × History Q A)) (q : ConcurrentQuery I Q)
    (h : (match q with | .inl i => (admit r i).isNone | .inr (k,_) => (hs[k]?).isNone) = true)
    (a : ConcurrentAnswer A) :
    concurrentReplayStep admit (r,hs) q a = if a = none then some (r,hs) else none := by
  cases q with
  | inl i =>
    cases ha : admit r i with
    | none => cases a <;> simp [concurrentReplayStep,ha]
    | some next => simp [ha] at h
  | inr kq =>
    obtain ⟨k,q⟩ := kq
    cases hk : hs[k]? with
    | none => cases a <;> simp [concurrentReplayStep,hk]
    | some e => simp [hk] at h

/-- Replay oldest to newest. Impossible public routing histories carry
    no probability, even when all child prefixes are individually possible. -/
def concurrentReplay (admit : R → I → Option R) (initial : R) :
    History (ConcurrentQuery I Q) (ConcurrentAnswer A) →
      Option (ConcurrentReplayState I Q A R)
  | [] => some (initial,[])
  | (q,a)::h => (concurrentReplay admit initial h).bind fun s =>
      concurrentReplayStep admit s q a

/-- Unnormalized joint law of the independent hidden child states after
    their prescribed local histories. The product construction includes
    the child identities, so a registry cannot have the wrong shape. -/
noncomputable def registryPrefixLaw (child : I → Protocol X Q A) (x : X) :
    List (I × History Q A) → Law (List ((i : I) × (child i).State))
  | [] => Law.dirac []
  | (i,h)::rest =>
    ((child i).prefixState x h |>.product (registryPrefixLaw child x rest)).push
      fun (s,ss) => ⟨i,s⟩::ss

theorem registryPrefixLaw_mass (child : I → Protocol X Q A) (x : X)
    (histories : List (I × History Q A)) :
    (∑' ss, registryPrefixLaw child x histories ss) =
      (histories.map fun e => (child e.1).prefixWeight x e.2).prod := by
  induction histories with
  | nil => exact Law.dirac_probability []
  | cons e rest ih =>
    obtain ⟨i,h⟩ := e
    let p := (child i).prefixState x h
    let q := registryPrefixLaw child x rest
    let f : (child i).State × List ((j : I) × (child j).State) →
        List ((j : I) × (child j).State) := fun (s,ss) => ⟨i,s⟩::ss
    change (∑' ss, (p.product q).push f ss) =
      (child i).prefixWeight x h * (rest.map fun e => (child e.1).prefixWeight x e.2).prod
    calc
      _ = ∑' v, p.product q v := by
        simpa only [mul_one] using (p.product q).push_expectation f (fun _ => 1)
      _ = (∑' s, p s) * (∑' ss, q ss) := by
        rw [tsum_prod']
        simp only [Law.product,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
      _ = _ := by
        rw [show (∑' ss, q ss) = _ from ih]
        rfl

/-- Integrate a function of the registry by integrating the first
    child and the remaining independent registry separately. -/
theorem registryPrefixLaw_expectation_cons (child : I → Protocol X Q A) (x : X)
    (i : I) (h : History Q A) (rest : List (I × History Q A))
    (f : List ((j : I) × (child j).State) → ℝ≥0∞) :
    (∑' ss, registryPrefixLaw child x ((i,h)::rest) ss * f ss) =
      ∑' s : (child i).State, ∑' ss,
        (child i).prefixState x h s * registryPrefixLaw child x rest ss *
          f (⟨i,s⟩::ss) := by
  change (∑' ss, (((child i).prefixState x h).product
    (registryPrefixLaw child x rest)).push (fun (s,ts) => ⟨i,s⟩::ts) ss * f ss) = _
  rw [Law.push_expectation]
  exact tsum_prod' (f := fun v : (child i).State × List ((j : I) × (child j).State) =>
    (child i).prefixState x h v.1 * registryPrefixLaw child x rest v.2 *
      f (⟨i,v.1⟩::v.2))

private theorem dirac_expectation (a : B) (f : B → ℝ≥0∞) :
    (∑' b, Law.dirac a b * f b) = f a := by
  classical
  rw [tsum_eq_single a]
  · simp [Law.dirac]
  · intro b hb
    simp [Law.dirac,hb]

/-- Adding an independently initialized child preserves the joint
    registry law, even when the existing prefix has zero mass. -/
theorem registryPrefixLaw_expectation_append (child : I → Protocol X Q A) (x : X)
    (histories : List (I × History Q A)) (i : I) (h : History Q A)
    (f : List ((j : I) × (child j).State) → ℝ≥0∞) :
    (∑' ss, registryPrefixLaw child x (histories ++ [(i,h)]) ss * f ss) =
      ∑' ss, registryPrefixLaw child x histories ss *
        ∑' s : (child i).State, (child i).prefixState x h s * f (ss ++ [⟨i,s⟩]) := by
  induction histories generalizing f with
  | nil =>
    simp only [List.nil_append]
    rw [registryPrefixLaw_expectation_cons]
    change (∑' s : (child i).State, ∑' ss,
      (child i).prefixState x h s * Law.dirac [] ss * f (⟨i,s⟩::ss)) =
      ∑' ss, Law.dirac [] ss *
        ∑' s : (child i).State, (child i).prefixState x h s * f (ss ++ [⟨i,s⟩])
    rw [dirac_expectation]
    apply tsum_congr
    intro s
    simp only [mul_assoc,ENNReal.tsum_mul_left]
    rw [dirac_expectation]
    rfl
  | cons e rest ih =>
    obtain ⟨j,g⟩ := e
    simp only [List.cons_append]
    rw [registryPrefixLaw_expectation_cons,registryPrefixLaw_expectation_cons]
    apply tsum_congr
    intro t
    simp only [mul_assoc,ENNReal.tsum_mul_left]
    rw [ih (fun ss => f (⟨j,t⟩::ss))]
    rfl

/-- Integrate a routed transition with its response fixed to a.
    Missing handles contribute zero mass to a successful response. -/
noncomputable def registryQueryExpectation (child : I → Protocol X Q A) (x : X)
    (ss : List ((i : I) × (child i).State)) (k : Nat) (q : Q) (a : A)
    (f : List ((i : I) × (child i).State) → ℝ≥0∞) : ℝ≥0∞ :=
  match ss[k]? with
  | none => 0
  | some ⟨i,s⟩ => ∑' t, (child i).step x s q (t,a) * f (ss.set k ⟨i,t⟩)

/-- Updating a child prefix changes just its factor in the registry law.
    The routed query uses the same index in the hidden registry. -/
theorem registryPrefixLaw_expectation_set (child : I → Protocol X Q A) (x : X)
    (histories : List (I × History Q A)) (k : Nat) (i : I) (h : History Q A)
    (hk : histories[k]? = some (i,h)) (q : Q) (a : A)
    (f : List ((j : I) × (child j).State) → ℝ≥0∞) :
    (∑' ss, registryPrefixLaw child x (histories.set k (i,(q,a)::h)) ss * f ss) =
      ∑' ss, registryPrefixLaw child x histories ss *
        registryQueryExpectation child x ss k q a f := by
  induction histories generalizing k f with
  | nil => simp at hk
  | cons e rest ih =>
    obtain ⟨j,g⟩ := e
    cases k with
    | zero =>
      have he : (j,g) = (i,h) := Option.some.inj hk
      have hi : j = i := congrArg Prod.fst he
      have hh : g = h := congrArg Prod.snd he
      subst i
      subst h
      simp only [List.set_cons_zero,registryPrefixLaw_expectation_cons]
      simp only [mul_assoc,ENNReal.tsum_mul_left]
      rw [(child j).prefixState_expectation_cons x g q a]
      apply tsum_congr
      intro s
      congr 1
      simp only [← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      apply tsum_congr
      intro ss
      simp only [registryQueryExpectation,List.getElem?_cons_zero,List.set_cons_zero,
        ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro t
      ac_rfl
    | succ k =>
      have hk' : rest[k]? = some (i,h) := hk
      simp only [List.set_cons_succ,registryPrefixLaw_expectation_cons]
      apply tsum_congr
      intro s
      simp only [mul_assoc,ENNReal.tsum_mul_left]
      rw [ih k hk' (fun ss => f (⟨j,s⟩::ss))]
      congr 1

/-- Only registries with the public sequence of child identities contribute
    to an expectation. This also fixes their length and valid handles. -/
theorem registryPrefixLaw_expectation_congr (child : I → Protocol X Q A) (x : X)
    (histories : List (I × History Q A))
    (f g : List ((j : I) × (child j).State) → ℝ≥0∞)
    (he : ∀ ss, ss.map Sigma.fst = histories.map Prod.fst → f ss = g ss) :
    (∑' ss, registryPrefixLaw child x histories ss * f ss) =
      ∑' ss, registryPrefixLaw child x histories ss * g ss := by
  induction histories generalizing f g with
  | nil =>
    change (∑' ss, Law.dirac [] ss * f ss) = ∑' ss, Law.dirac [] ss * g ss
    rw [dirac_expectation,dirac_expectation]
    exact he [] rfl
  | cons e rest ih =>
    obtain ⟨i,h⟩ := e
    rw [registryPrefixLaw_expectation_cons,registryPrefixLaw_expectation_cons]
    apply tsum_congr
    intro s
    simp only [mul_assoc,ENNReal.tsum_mul_left]
    rw [ih (fun ss => f (⟨i,s⟩::ss)) (fun ss => g (⟨i,s⟩::ss))
      (fun ss hs => he _ (by simp only [List.map_cons,hs]))]

/-- A fixed-response expectation of a pushed joint law can be computed
    before the push. This is valid also for subprobability laws. -/
theorem Law.push_response_expectation (p : Law B) (g : B → S × A)
    (a : A) (f : S → ℝ≥0∞) :
    (∑' s, p.push g (s,a) * f s) =
      ∑' b, p b * (by classical exact if (g b).2 = a then f (g b).1 else 0) := by
  classical
  let w : S × A → ℝ≥0∞ := fun v => if v.2 = a then f v.1 else 0
  calc
    _ = ∑' v : S × A, p.push g v * w v := by
      rw [tsum_prod']
      apply tsum_congr
      intro s
      rw [tsum_eq_single a]
      · simp [w]
      · intro b hb
        simp [w,hb]
    _ = _ := p.push_expectation g w

private theorem dirac_response_expectation (s : S) (b a : A) (f : S → ℝ≥0∞) :
    (∑' t, Law.dirac (s,b) (t,a) * f t) =
      (by classical exact if a = b then f s else 0) := by
  classical
  by_cases he : a = b
  · subst a
    simp [Law.dirac]
  · simp [Law.dirac,he]

/-- Integrate the independent registry associated with a valid replay,
    or the zero law for an impossible public transcript. -/
noncomputable def replayExpectation (child : I → Protocol X Q A) (x : X)
    (s : Option (ConcurrentReplayState I Q A R))
    (f : ConcurrentState child R → ℝ≥0∞) : ℝ≥0∞ :=
  match s with
  | none => 0
  | some (r,hs) => ∑' ss, registryPrefixLaw child x hs ss * f (r,ss)

private theorem registry_length_of_shape (child : I → Protocol X Q A)
    (ss : List ((i : I) × (child i).State)) (hs : List (I × History Q A))
    (he : ss.map Sigma.fst = hs.map Prod.fst) : ss.length = hs.length := by
  simpa only [List.length_map] using congrArg List.length he

private theorem registry_handle_of_shape (child : I → Protocol X Q A)
    (ss : List ((i : I) × (child i).State)) (hs : List (I × History Q A))
    (he : ss.map Sigma.fst = hs.map Prod.fst) (k : Nat) :
    (ss[k]?).isSome = (hs[k]?).isSome := by
  have h := congrArg (fun l : List I => l[k]?) he
  simp only [List.getElem?_map] at h
  cases hss : ss[k]? <;> cases hhs : hs[k]? <;> simp_all

/-- Rejected spawns and invalid handles have the same deterministic
    response and preserve the hidden registry. -/
private theorem rejectedStep_expectation (child : I → Protocol X Q A)
    (admit : R → I → Option R) (initial : R) (x : X)
    (r : R) (hs : List (I × History Q A))
    (q : ConcurrentQuery I Q) (a : ConcurrentAnswer A)
    (f : ConcurrentState child R → ℝ≥0∞)
    (hreplay : concurrentReplayStep admit (r,hs) q a =
      if a = none then some (r,hs) else none)
    (hstep : ∀ ss, ss.map Sigma.fst = hs.map Prod.fst →
      (concurrentProtocol child admit initial).step x (r,ss) q = Law.dirac ((r,ss),none)) :
    replayExpectation child x (concurrentReplayStep admit (r,hs) q a) f =
      replayExpectation child x (some (r,hs)) (fun t =>
        ∑' u, (concurrentProtocol child admit initial).step x t q (u,a) * f u) := by
  classical
  rw [hreplay]
  have hr :
      replayExpectation child x (some (r,hs)) (fun t =>
        ∑' u, (concurrentProtocol child admit initial).step x t q (u,a) * f u) =
      ∑' ss, registryPrefixLaw child x hs ss * (if a = none then f (r,ss) else 0) := by
    change (∑' ss, registryPrefixLaw child x hs ss *
      ∑' u, (concurrentProtocol child admit initial).step x (r,ss) q (u,a) * f u) = _
    apply registryPrefixLaw_expectation_congr
    intro ss hshape
    rw [hstep ss hshape]
    change (∑' u : ConcurrentState child R,
      Law.dirac ((r,ss),(none : ConcurrentAnswer A)) (u,a) * f u) = _
    rw [dirac_response_expectation]
    by_cases he : a = none <;> simp [he]
  rw [hr]
  by_cases he : a = none <;> simp [he,replayExpectation]

/-- A response-conditioned transition acts on the independent registry
    exactly as public replay does. Invalid routing contributes zero. -/
theorem concurrentReplayStep_expectation (child : I → Protocol X Q A)
    (admit : R → I → Option R) (initial : R) (x : X)
    (s : ConcurrentReplayState I Q A R)
    (q : ConcurrentQuery I Q) (a : ConcurrentAnswer A)
    (f : ConcurrentState child R → ℝ≥0∞) :
    replayExpectation child x (concurrentReplayStep admit s q a) f =
      replayExpectation child x (some s) (fun t =>
        ∑' u, (concurrentProtocol child admit initial).step x t q (u,a) * f u) := by
  classical
  obtain ⟨r,hs⟩ := s
  cases q with
  | inl i =>
    cases he : admit r i with
    | none =>
      apply rejectedStep_expectation
      · exact concurrentReplayStep_reject admit r hs (.inl i) (by simp [he]) a
      · intro ss _
        simp [concurrentProtocol,concurrentStep,he]
    | some next =>
      have step (ss : List ((j : I) × (child j).State)) :
          (concurrentProtocol child admit initial).step x (r,ss) (.inl i) =
            ((child i).init x).push (fun t =>
              ((next,ss ++ [⟨i,t⟩]),some (.inl ss.length))) := by
        simp [concurrentProtocol,concurrentStep,he]
      have hr :
          replayExpectation child x (some (r,hs)) (fun t =>
            ∑' u, (concurrentProtocol child admit initial).step x t (.inl i) (u,a) * f u) =
          ∑' ss, registryPrefixLaw child x hs ss *
            (if some (Sum.inl hs.length) = a then
              ∑' t : (child i).State, (child i).init x t * f (next,ss ++ [⟨i,t⟩])
            else 0) := by
        change (∑' ss, registryPrefixLaw child x hs ss *
          ∑' u, (concurrentProtocol child admit initial).step x (r,ss) (.inl i) (u,a) * f u) = _
        apply registryPrefixLaw_expectation_congr
        intro ss hshape
        rw [step ss]
        change (∑' u : ConcurrentState child R, ((child i).init x).push
          (fun t => ((next,ss ++ [⟨i,t⟩]),some (.inl ss.length))) (u,a) * f u) = _
        rw [Law.push_response_expectation]
        have hl := registry_length_of_shape child ss hs hshape
        rw [hl]
        split <;> simp_all
      rw [hr,concurrentReplayStep_spawn admit r next hs i he a]
      by_cases ha : a = some (.inl hs.length)
      · subst a
        simp only [ite_true,replayExpectation]
        exact registryPrefixLaw_expectation_append child x hs i [] (fun ss => f (next,ss))
      · simp [ha,Ne.symm ha,replayExpectation]
  | inr kq =>
    obtain ⟨k,q⟩ := kq
    cases hk : hs[k]? with
    | none =>
      apply rejectedStep_expectation
      · exact concurrentReplayStep_reject admit r hs (.inr (k,q)) (by simp [hk]) a
      · intro ss hshape
        have hvalid := registry_handle_of_shape child ss hs hshape k
        have hnone : ss[k]? = none := by
          cases he : ss[k]? <;> simp_all
        simp [concurrentProtocol,concurrentStep,hnone]
    | some entry =>
      obtain ⟨i,h⟩ := entry
      have hr :
          replayExpectation child x (some (r,hs)) (fun t =>
            ∑' u, (concurrentProtocol child admit initial).step x t (.inr (k,q)) (u,a) * f u) =
          ∑' ss, registryPrefixLaw child x hs ss *
            (match a with
             | some (.inr b) => registryQueryExpectation child x ss k q b (fun us => f (r,us))
             | _ => 0) := by
        change (∑' ss, registryPrefixLaw child x hs ss *
          ∑' u, (concurrentProtocol child admit initial).step x (r,ss) (.inr (k,q)) (u,a) * f u) = _
        apply registryPrefixLaw_expectation_congr
        intro ss hshape
        have hvalid := registry_handle_of_shape child ss hs hshape k
        cases hss : ss[k]? with
        | none => simp [hss,hk] at hvalid
        | some entry =>
          obtain ⟨j,t⟩ := entry
          rw [show (concurrentProtocol child admit initial).step x (r,ss) (.inr (k,q)) =
            ((child j).step x t q).push (fun (u,b) =>
              ((r,ss.set k ⟨j,u⟩),some (.inr b))) by simp [concurrentProtocol,concurrentStep,hss]]
          change (∑' u : ConcurrentState child R, ((child j).step x t q).push
            (fun (v,b) => ((r,ss.set k ⟨j,v⟩),some (.inr b))) (u,a) * f u) = _
          rw [Law.push_response_expectation]
          cases a with
          | none => simp
          | some a =>
            cases a with
            | inl k => simp
            | inr b =>
              rw [tsum_prod']
              simp only [registryQueryExpectation,hss]
              apply tsum_congr
              intro u
              rw [tsum_eq_single b]
              · simp
              · intro c hc
                simp [hc]
      rw [hr]
      cases a with
      | none => simp [concurrentReplayStep,hk,replayExpectation]
      | some a =>
        cases a with
        | inl k => simp [concurrentReplayStep,hk,replayExpectation]
        | inr b =>
          simp only [concurrentReplayStep,hk,replayExpectation]
          exact registryPrefixLaw_expectation_set child x hs k i h hk q b (fun ss => f (r,ss))

/-- Every prefix of the actual hidden-state execution has the independent
    registry law obtained by public replay. -/
theorem concurrent_prefix_expectation (child : I → Protocol X Q A)
    (admit : R → I → Option R) (initial : R) (x : X)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (f : ConcurrentState child R → ℝ≥0∞) :
    (∑' s, (concurrentProtocol child admit initial).prefixState x h s * f s) =
      replayExpectation child x (concurrentReplay admit initial h) f := by
  induction h generalizing f with
  | nil =>
    change (∑' s, Law.dirac (initial,[]) s * f s) =
      ∑' ss, Law.dirac [] ss * f (initial,ss)
    rw [dirac_expectation,dirac_expectation]
  | cons qa h ih =>
    obtain ⟨q,a⟩ := qa
    rw [Protocol.prefixState_expectation_cons (concurrentProtocol child admit initial) x h q a f]
    rw [ih (fun s => ∑' t, (concurrentProtocol child admit initial).step x s q (t,a) * f t)]
    rw [concurrentReplay]
    cases concurrentReplay admit initial h with
    | none => rfl
    | some s =>
      exact (concurrentReplayStep_expectation child admit initial x s q a f).symm

/-- Candidate marginal prefix probability. The factorization theorem
    must identify this with the independently initialized hidden-state
    protocol's prefixWeight, not merely assume their equality. -/
noncomputable def concurrentPrefixProduct (child : I → Protocol X Q A)
    (admit : R → I → Option R) (initial : R) (x : X)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) : ℝ≥0∞ :=
  match concurrentReplay admit initial h with
  | none => 0
  | some s => (s.2.map fun e => (child e.1).prefixWeight x e.2).prod

/-- Factorization for the actual concurrent protocol, including zero
    mass for impossible public routing histories. -/
theorem concurrent_prefixWeight_eq (child : I → Protocol X Q A)
    (admit : R → I → Option R) (initial : R) (x : X)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) :
    (concurrentProtocol child admit initial).prefixWeight x h =
      concurrentPrefixProduct child admit initial x h := by
  have he := concurrent_prefix_expectation child admit initial x h (fun _ => 1)
  simp only [mul_one] at he
  rw [show (concurrentProtocol child admit initial).prefixWeight x h =
    replayExpectation child x (concurrentReplay admit initial h) (fun _ => 1) from he]
  cases hr : concurrentReplay admit initial h with
  | none => simp [replayExpectation,concurrentPrefixProduct,hr]
  | some s =>
    obtain ⟨r,hs⟩ := s
    simpa only [replayExpectation,concurrentPrefixProduct,hr,mul_one] using
      registryPrefixLaw_mass child x hs

theorem registry_prod_mul (l : List B) (f g : B → ℝ≥0∞) :
    (l.map f).prod * (l.map g).prod = (l.map fun a => f a*g a).prod := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons,List.prod_cons]
    calc
      _ = (f a*g a)*((rest.map f).prod*(rest.map g).prod) := by ac_rfl
      _ = _ := by rw [ih]

theorem registry_prod_mono (l : List B) (f g : B → ℝ≥0∞)
    (h : ∀ b ∈ l, f b ≤ g b) : (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih =>
    exact mul_le_mul' (h b (by simp)) (ih (fun a ha => h a (by simp [ha])))

/-- The contribution of a fixed public routing history is a product of
    its individual child-prefix weights. This inequality is the all-good
    comparison once that factorization has been established. -/
theorem concurrent_childPrefix_product_bound
    (child : I → Protocol X Q A) (good : I → Protocol Bool Q A)
    (x : X) (b : Bool) (delta : I → Rat)
    (histories : List (I × History Q A))
    (hdom : ∀ e ∈ histories, (1-slack (delta e.1))*(good e.1).prefixWeight b e.2 ≤
      (child e.1).prefixWeight x e.2) :
    (histories.map (fun e => 1-slack (delta e.1))).prod *
      (histories.map (fun e => (good e.1).prefixWeight b e.2)).prod ≤
      (histories.map (fun e => (child e.1).prefixWeight x e.2)).prod := by
  rw [registry_prod_mul]
  exact registry_prod_mono histories _ _ hdom

private theorem map_set_same_of_lookup (f : B → C) (l : List B) (k : Nat)
    (old new : B) (hk : l[k]? = some old) (he : f new = f old) :
    (l.set k new).map f = l.map f := by
  induction l generalizing k with
  | nil => simp at hk
  | cons b rest ih =>
    cases k with
    | zero =>
      have hb : b = old := Option.some.inj hk
      simp [hb,he]
    | succ k =>
      simp only [List.set_cons_succ,List.map_cons]
      rw [ih k hk]

/-- Public admission invariants depend only on the sequence of spawned
    identities, not their local transcripts. -/
theorem concurrentReplay_invariant (admit : R → I → Option R) (initial : R)
    (P : R → List I → Prop) (hinit : P initial [])
    (hcharge : ∀ r ids i next, P r ids → admit r i = some next → P next (ids ++ [i]))
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (r : R) (hs : List (I × History Q A))
    (hr : concurrentReplay admit initial h = some (r,hs)) :
    P r (hs.map Prod.fst) := by
  induction h generalizing r hs with
  | nil =>
    change some (initial,[]) = some (r,hs) at hr
    cases hr
    exact hinit
  | cons qa h ih =>
    obtain ⟨q,a⟩ := qa
    rw [concurrentReplay] at hr
    cases he : concurrentReplay admit initial h with
    | none => simp [he] at hr
    | some s =>
      obtain ⟨prev,localHistories⟩ := s
      have hp := ih prev localHistories he
      rw [he] at hr
      change concurrentReplayStep admit (prev,localHistories) q a = some (r,hs) at hr
      cases q with
      | inl i =>
        cases hadmit : admit prev i with
        | none =>
          rw [concurrentReplayStep_reject admit prev localHistories (.inl i) (by simp [hadmit]) a] at hr
          split at hr
          · cases hr
            exact hp
          · contradiction
        | some next =>
          classical
          rw [concurrentReplayStep_spawn admit prev next localHistories i hadmit a] at hr
          split at hr
          · have hn := hcharge prev (localHistories.map Prod.fst) i next hp hadmit
            cases hr
            simpa only [List.map_append,List.map_cons,List.map_nil] using hn
          · contradiction
      | inr kq =>
        obtain ⟨k,q⟩ := kq
        cases hk : localHistories[k]? with
        | none =>
          rw [concurrentReplayStep_reject admit prev localHistories (.inr (k,q)) (by simp [hk]) a] at hr
          split at hr
          · cases hr
            exact hp
          · contradiction
        | some e =>
          obtain ⟨i,g⟩ := e
          cases a with
          | none => simp [concurrentReplayStep,hk] at hr
          | some a =>
            cases a with
            | inl a => simp [concurrentReplayStep,hk] at hr
            | inr a =>
              simp only [concurrentReplayStep,hk] at hr
              cases hr
              rw [map_set_same_of_lookup Prod.fst localHistories k (i,g) (i,(q,a)::g) hk rfl]
              exact hp

/-- A child needs a certificate only if some public admission succeeds. -/
def CanAdmit (admit : R → I → Option R) (i : I) : Prop :=
  ∃ r next, admit r i = some next

theorem concurrentReplay_canAdmit (admit : R → I → Option R) (initial : R)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) (r : R)
    (hs : List (I × History Q A)) (hr : concurrentReplay admit initial h = some (r,hs))
    (e : I × History Q A) (he : e ∈ hs) : CanAdmit admit e.1 := by
  have hall := concurrentReplay_invariant admit initial
    (fun _ ids => ∀ i ∈ ids, CanAdmit admit i) (by simp) (by
      intro r ids i next hprev ha j hj
      simp only [List.mem_append,List.mem_singleton] at hj
      rcases hj with hj | rfl
      · exact hprev j hj
      · exact ⟨r,next,ha⟩) h r hs hr
  exact hall e.1 (List.mem_map.mpr ⟨e,he,rfl⟩)

/-- Choose good protocols only for children that can be admitted. The
    arbitrary protocol at an inadmissible identity requires no certificate. -/
theorem concurrent_goodFamily (child : I → Protocol X Q A) (x y : X)
    (admit : R → I → Option R) (delta : I → Rat)
    (core : I → Law (History Q A) → Law (History Q A) → Prop)
    (hcost : ∀ i, CanAdmit admit i → (child i).StrongMixture x y (delta i) (core i)) :
    ∃ good : I → Protocol Bool Q A, ∀ i, CanAdmit admit i →
      (∀ h, (1-slack (delta i))*(good i).prefixWeight false h ≤ (child i).prefixWeight x h) ∧
      (∀ h, (1-slack (delta i))*(good i).prefixWeight true h ≤ (child i).prefixWeight y h) ∧
      (∀ analyst n, core i ((good i).view false analyst n) ((good i).view true analyst n)) := by
  classical
  have hex (i : I) : ∃ v : Protocol Bool Q A, CanAdmit admit i →
      (∀ h, (1-slack (delta i))*v.prefixWeight false h ≤ (child i).prefixWeight x h) ∧
      (∀ h, (1-slack (delta i))*v.prefixWeight true h ≤ (child i).prefixWeight y h) ∧
      (∀ analyst n, core i (v.view false analyst n) (v.view true analyst n)) := by
    by_cases hi : CanAdmit admit i
    · obtain ⟨v,hv⟩ := Protocol.StrongMixture.prefixDomination (child i) x y (delta i)
        (core i) (hcost i hi)
      exact ⟨v,fun _ => hv⟩
    · let v : Protocol Bool Q A := {
        State := (child i).State
        init := fun _ => (child i).init x
        step := fun _ => (child i).step x
        init_probability := fun _ => (child i).init_probability x
        step_probability := fun _ => (child i).step_probability x }
      exact ⟨v,fun h => (hi h).elim⟩
  choose good hg using hex
  exact ⟨good,hg⟩

/-- Admission preserves a pathwise lower bound on the product of the
    accepted children's good probabilities. Repeated queries do not
    charge the budget again. -/
theorem concurrentReplay_slack_invariant (admit : R → I → Option R) (initial : R)
    (delta : I → Rat) (remaining : R → ℝ≥0∞) (valid : R → Prop)
    (hinit : valid initial)
    (hcharge : ∀ r i next, valid r → admit r i = some next →
      valid next ∧ remaining r ≤ (1-slack (delta i))*remaining next)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (r : R) (hs : List (I × History Q A))
    (hr : concurrentReplay admit initial h = some (r,hs)) :
    valid r ∧ remaining initial ≤
      (hs.map (fun e => 1-slack (delta e.1))).prod * remaining r := by
  have hbound := concurrentReplay_invariant admit initial
    (fun r ids => valid r ∧ remaining initial ≤
      (ids.map fun i => 1-slack (delta i)).prod * remaining r)
    ⟨hinit,by simp⟩ (by
      intro r ids i next hv ha
      obtain ⟨hn,hc⟩ := hcharge r i next hv.1 ha
      refine ⟨hn,hv.2.trans ?_⟩
      simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one,mul_assoc]
      exact mul_le_mul' le_rfl hc) h r hs hr
  simpa only [List.map_map,Function.comp_def] using hbound

/-- The all-good concurrent filter dominates the declared fraction of
    every prefix of the original filter, even with adaptive admission. -/
theorem concurrent_prefix_domination (child : I → Protocol X Q A)
    (good : I → Protocol Bool Q A) (x : X) (b : Bool)
    (admit : R → I → Option R) (initial : R)
    (delta : I → Rat) (remaining : R → ℝ≥0∞) (valid : R → Prop)
    (D : Rat) (hinit : valid initial) (hD : 1-slack D ≤ remaining initial)
    (hrange : ∀ r, valid r → remaining r ≤ 1)
    (hcharge : ∀ r i next, valid r → admit r i = some next →
      valid next ∧ remaining r ≤ (1-slack (delta i))*remaining next)
    (hdom : ∀ i, CanAdmit admit i → ∀ h,
      (1-slack (delta i))*(good i).prefixWeight b h ≤ (child i).prefixWeight x h)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) :
    (1-slack D)*(concurrentProtocol good admit initial).prefixWeight b h ≤
      (concurrentProtocol child admit initial).prefixWeight x h := by
  rw [concurrent_prefixWeight_eq good admit initial b h,
    concurrent_prefixWeight_eq child admit initial x h]
  cases hr : concurrentReplay admit initial h with
  | none => simp [concurrentPrefixProduct,hr]
  | some s =>
    obtain ⟨r,hs⟩ := s
    obtain ⟨hv,hbound⟩ := concurrentReplay_slack_invariant admit initial delta remaining valid
      hinit hcharge h r hs hr
    have hw : 1-slack D ≤ (hs.map (fun e => 1-slack (delta e.1))).prod :=
      hD.trans (hbound.trans (by
        calc
          _ ≤ (hs.map (fun e => 1-slack (delta e.1))).prod * 1 :=
            mul_le_mul' le_rfl (hrange r hv)
          _ = _ := mul_one _))
    simp only [concurrentPrefixProduct,hr]
    exact (mul_le_mul' hw le_rfl).trans
      (concurrent_childPrefix_product_bound child good x b delta hs
        (fun e he => hdom e.1 (concurrentReplay_canAdmit admit initial h r hs hr e he) e.2))

/-- Approximate concurrent closure reduces to exact privacy of the
    all-good filter. The same good protocol witnesses every analyst and
    every finite horizon. No exact composition theorem is assumed as
    an axiom: its bound is an explicit hypothesis here. -/
theorem concurrent_strongMixture_of_exact (child : I → Protocol X Q A)
    (good : I → Protocol Bool Q A) (x y : X)
    (admit : R → I → Option R) (initial : R)
    (delta : I → Rat) (remaining : R → ℝ≥0∞) (valid : R → Prop)
    (D : Rat) (hD0 : 0 ≤ D) (hD1 : D < 1)
    (hinit : valid initial) (hD : 1-slack D ≤ remaining initial)
    (hrange : ∀ r, valid r → remaining r ≤ 1)
    (hcharge : ∀ r i next, valid r → admit r i = some next →
      valid next ∧ remaining r ≤ (1-slack (delta i))*remaining next)
    (hx : ∀ i, CanAdmit admit i → ∀ h,
      (1-slack (delta i))*(good i).prefixWeight false h ≤ (child i).prefixWeight x h)
    (hy : ∀ i, CanAdmit admit i → ∀ h,
      (1-slack (delta i))*(good i).prefixWeight true h ≤ (child i).prefixWeight y h)
    (core : Law (History (ConcurrentQuery I Q) (ConcurrentAnswer A)) →
      Law (History (ConcurrentQuery I Q) (ConcurrentAnswer A)) → Prop)
    (hc : ∀ analyst n, core ((concurrentProtocol good admit initial).view false analyst n)
      ((concurrentProtocol good admit initial).view true analyst n)) :
    (concurrentProtocol child admit initial).StrongMixture x y D core :=
  Protocol.strongMixture_of_prefixDomination (concurrentProtocol child admit initial)
    x y (concurrentProtocol good admit initial) D core hD0 hD1
    (concurrent_prefix_domination child good x false admit initial delta remaining valid D
      hinit hD hrange hcharge hx)
    (concurrent_prefix_domination child good y true admit initial delta remaining valid D
      hinit hD hrange hcharge hy) hc


/-- Ghost names of live native child allocations. A freed allocation leaves
    a vacant slot; a later allocation may reuse its native name but is
    assigned a new logical index. Copying a handle does not add a slot. -/
def DistinctLiveHandles (names : List (Option H)) : Prop :=
  ∀ (i j : Nat) (name : H), names[i]? = some (some name) →
    names[j]? = some (some name) → i = j

/-- Interpret a valid native handle as the protocol's stable public index.
    This is a proof adapter, not an additional native registry. -/
def resolveLogicalHandle [DecidableEq H] (names : List (Option H)) (name : H) :
    Option Nat :=
  names.findIdx? fun a => decide (a = some name)

theorem resolveLogicalHandle_eq [DecidableEq H] (names : List (Option H))
    (hv : DistinctLiveHandles names) (name : H) (k : Nat) :
    resolveLogicalHandle names name = some k ↔
      names[k]? = some (some name) := by
  unfold resolveLogicalHandle
  rw [List.findIdx?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hk,he,_⟩
    rw [List.getElem?_eq_getElem hk]
    exact congrArg some (of_decide_eq_true he)
  · intro he
    have hk : k < names.length := by
      by_contra hn
      rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)] at he
      contradiction
    refine ⟨hk,?_,?_⟩
    · rw [List.getElem?_eq_getElem hk] at he
      exact decide_eq_true (Option.some.inj he)
    · intro j hj hjhit
      have hget : names[j]? = some (some name) := by
        rw [List.getElem?_eq_getElem (Nat.lt_trans hj hk)]
        exact congrArg some (of_decide_eq_true hjhit)
      exact (Nat.ne_of_lt hj) (hv j k name hget he)

private theorem appendedLiveHandle (names : List (Option H)) (fresh name : H)
    (k : Nat) (hk : (names ++ [some fresh])[k]? = some (some name)) :
    (k < names.length ∧ names[k]? = some (some name)) ∨
      (k = names.length ∧ name = fresh) := by
  by_cases hl : k < names.length
  · rw [List.getElem?_append_left hl] at hk
    exact Or.inl ⟨hl,hk⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_gt hl)] at hk
    have hz : k - names.length = 0 := by
      cases hsub : k - names.length with
      | zero => rfl
      | succ j => simp [hsub] at hk
    have he : k = names.length := by omega
    subst k
    have hn : fresh = name := by simpa using hk
    exact Or.inr ⟨rfl,hn.symm⟩

theorem distinctLiveHandles_append (names : List (Option H))
    (hv : DistinctLiveHandles names) (fresh : H)
    (hf : ∀ k : Nat, names[k]? ≠ some (some fresh)) :
    DistinctLiveHandles (names ++ [some fresh]) := by
  intro i j name hi hj
  rcases appendedLiveHandle names fresh name i hi with ⟨_,hi⟩ | ⟨hi,hn⟩
  · rcases appendedLiveHandle names fresh name j hj with ⟨_,hj⟩ | ⟨_,hn⟩
    · exact hv i j name hi hj
    · subst name
      exact False.elim (hf i hi)
  · rcases appendedLiveHandle names fresh name j hj with ⟨_,hj⟩ | ⟨hj,_⟩
    · subst name
      exact False.elim (hf j hj)
    · exact hi.trans hj.symm

theorem distinctLiveHandles_drop (names : List (Option H))
    (hv : DistinctLiveHandles names) (k : Nat) :
    DistinctLiveHandles (names.set k none) := by
  have hold (j : Nat) (name : H)
      (hj : (names.set k none)[j]? = some (some name)) :
      names[j]? = some (some name) := by
    by_cases he : k = j
    · subst j
      rw [List.getElem?_set_self'] at hj
      cases names[k]? <;> simp [Function.const] at hj
    · simpa only [List.getElem?_set_ne he] using hj
  intro i j name hi hj
  exact hv i j name (hold i name hi) (hold j name hj)

/-- Fresh allocation introduces precisely the next logical handle, without
    renumbering any existing allocation. -/
theorem resolveLogicalHandle_append [DecidableEq H] (names : List (Option H))
    (hv : DistinctLiveHandles names) (fresh : H)
    (hf : ∀ k : Nat, names[k]? ≠ some (some fresh)) :
    resolveLogicalHandle (names ++ [some fresh]) fresh = some names.length := by
  apply (resolveLogicalHandle_eq _ (distinctLiveHandles_append names hv fresh hf)
    fresh names.length).2
  rw [List.getElem?_append_right (Nat.le_refl names.length)]
  simp

theorem resolveLogicalHandle_drop_other [DecidableEq H] (names : List (Option H))
    (hv : DistinctLiveHandles names) (name : H) (i k : Nat)
    (hi : names[i]? = some (some name)) (hne : k ≠ i) :
    resolveLogicalHandle (names.set k none) name = some i := by
  exact (resolveLogicalHandle_eq _ (distinctLiveHandles_drop names hv k) name i).2
    (by rwa [List.getElem?_set_ne hne])

/-- Routing through any retained copy of a live native allocation selects
    the same child state as the mathematical protocol. The native ownership
    contract supplies the live-name hypothesis. -/
theorem resolveLogicalHandle_route [DecidableEq H] (names : List (Option H))
    (hv : DistinctLiveHandles names) (name : H) (k : Nat)
    (hk : names[k]? = some (some name)) (children : List S) :
    (resolveLogicalHandle names name).bind (fun i => children[i]?) = children[k]? := by
  rw [(resolveLogicalHandle_eq names hv name k).2 hk]
  rfl


/-- A failed admitted initializer consumes a logical slot without exposing
    a native handle. All previously live names remain distinct. -/
theorem distinctLiveHandles_append_none (names : List (Option H))
    (hv : DistinctLiveHandles names) : DistinctLiveHandles (names ++ [none]) := by
  have hold (k : Nat) (name : H)
      (hk : (names ++ [none])[k]? = some (some name)) :
      names[k]? = some (some name) := by
    by_cases hl : k < names.length
    · simpa only [List.getElem?_append_left hl] using hk
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hl)] at hk
      cases hsub : k - names.length <;> simp [hsub] at hk
  intro i j name hi hj
  exact hv i j name (hold i name hi) (hold j name hj)

/-- Record an admitted initialization. An error leaves a ghost slot;
    a successful fresh native handle occupies that slot. -/
def recordChildHandle (names : List (Option H)) (outcome : Except E H) :
    List (Option H) :=
  names ++ [match outcome with | .ok h => some h | .error _ => none]

theorem recordChildHandle_valid (names : List (Option H))
    (hv : DistinctLiveHandles names) (outcome : Except E H)
    (hf : ∀ h, outcome = .ok h → ∀ k : Nat, names[k]? ≠ some (some h)) :
    DistinctLiveHandles (recordChildHandle names outcome) := by
  cases outcome with
  | error e => exact distinctLiveHandles_append_none names hv
  | ok h => exact distinctLiveHandles_append names hv h (hf h rfl)

theorem recordChildHandle_length (names : List (Option H)) (outcome : Except E H) :
    (recordChildHandle names outcome).length = names.length+1 := by
  simp [recordChildHandle]

/-- The native initialization response decodes to the next logical
    handle on success and preserves the exact error on failure. -/
theorem recordChildHandle_decode [DecidableEq H] (names : List (Option H))
    (hv : DistinctLiveHandles names) (outcome : Except E H)
    (hf : ∀ h, outcome = .ok h → ∀ k : Nat, names[k]? ≠ some (some h)) :
    outcome.map (resolveLogicalHandle (recordChildHandle names outcome)) =
      outcome.map (fun _ => some names.length) := by
  cases outcome with
  | error e => rfl
  | ok h =>
    change Except.ok (resolveLogicalHandle (names ++ [some h]) h) =
      Except.ok (some names.length)
    rw [resolveLogicalHandle_append names hv h (hf h rfl)]

/-- Existing handles remain aligned even after failed initialization. -/
theorem recordChildHandle_existing [DecidableEq H] (names : List (Option H))
    (hv : DistinctLiveHandles names) (outcome : Except E H)
    (hf : ∀ h, outcome = .ok h → ∀ k : Nat, names[k]? ≠ some (some h))
    (name : H) (k : Nat) (hk : names[k]? = some (some name)) :
    resolveLogicalHandle (recordChildHandle names outcome) name = some k := by
  have hl : k < names.length := by
    by_contra hn
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)] at hk
    contradiction
  apply (resolveLogicalHandle_eq _ (recordChildHandle_valid names hv outcome hf) name k).2
  unfold recordChildHandle
  rwa [List.getElem?_append_left hl]

end OpenDP
