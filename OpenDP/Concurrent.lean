module

public import OpenDP.Protocols

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- A request either starts a new mechanism or addresses a previously
    allocated public handle. Rejection is represented by none. -/
abbrev ConcurrentQuery (I Q : Type) := I ⊕ (Nat × Q)
abbrev ConcurrentAnswer (A : Type) := Option (Nat ⊕ A)

/-- The registry is heterogeneous in the hidden state of each mechanism.
    Handles are stable indices in append order. -/
abbrev ConcurrentState (child : I → Protocol X Q A) (R : Type) :=
  R × List ((i : I) × (child i).State)

/-- Reserve the entire declared cost at start, independently initialize
    the selected child, and route subsequent queries to its state.
    No child must terminate before another child is started or queried. -/
noncomputable def concurrentProtocol (child : I → Protocol X Q A)
    (admit : R → I → Option R) (initial : R) :
    Protocol X (ConcurrentQuery I Q) (ConcurrentAnswer A) where
  State := ConcurrentState child R
  init _ := Law.dirac (initial,[])
  step x s query :=
    match query with
    | .inl i =>
      match admit s.1 i with
      | none => Law.dirac (s,none)
      | some next => (child i).init x |>.push fun t =>
        ((next,s.2 ++ [⟨i,t⟩]),some (.inl s.2.length))
    | .inr (k,q) =>
      match s.2[k]? with
      | none => Law.dirac (s,none)
      | some ⟨i,t⟩ => ((child i).step x t q).push fun (u,a) =>
        ((s.1,s.2.set k ⟨i,u⟩),some (.inr a))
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
      change (∑' t : (child j).State, ∑' ss,
        (∑' s : (child j).State, (child j).prefixState x g s *
          (child j).step x s q (t,a)) * registryPrefixLaw child x rest ss *
          f (⟨j,t⟩::ss)) = _
      calc
        _ = ∑' t : (child j).State, ∑' ss, ∑' s : (child j).State,
            ((child j).prefixState x g s * (child j).step x s q (t,a)) *
              registryPrefixLaw child x rest ss * f (⟨j,t⟩::ss) := by
          apply tsum_congr
          intro t
          apply tsum_congr
          intro ss
          rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_right]
        _ = ∑' s : (child j).State, ∑' t : (child j).State, ∑' ss,
            ((child j).prefixState x g s * (child j).step x s q (t,a)) *
              registryPrefixLaw child x rest ss * f (⟨j,t⟩::ss) := by
          calc
            _ = ∑' t : (child j).State, ∑' s : (child j).State, ∑' ss,
                ((child j).prefixState x g s * (child j).step x s q (t,a)) *
                  registryPrefixLaw child x rest ss * f (⟨j,t⟩::ss) := by
              apply tsum_congr
              intro t
              exact tsum_comm
            _ = _ := tsum_comm
        _ = _ := by
          apply tsum_congr
          intro s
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

/-- Candidate marginal prefix probability. The factorization theorem
    must identify this with the independently initialized hidden-state
    protocol's prefixWeight, not merely assume their equality. -/
noncomputable def concurrentPrefixProduct (child : I → Protocol X Q A)
    (admit : R → I → Option R) (initial : R) (x : X)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) : ℝ≥0∞ :=
  match concurrentReplay admit initial h with
  | none => 0
  | some s => (s.2.map fun e => (child e.1).prefixWeight x e.2).prod

/-- The contribution of a fixed public routing history is a product of
    its individual child-prefix weights. This inequality is the all-good
    comparison once that factorization has been established. -/
theorem concurrent_childPrefix_product_bound
    (child : I → Protocol X Q A) (good : I → Protocol Bool Q A)
    (x : X) (b : Bool) (delta : I → Rat)
    (hdom : ∀ i h, (1-slack (delta i))*(good i).prefixWeight b h ≤
      (child i).prefixWeight x h)
    (histories : List (I × History Q A)) :
    (histories.map (fun e => 1-slack (delta e.1))).prod *
      (histories.map (fun e => (good e.1).prefixWeight b e.2)).prod ≤
      (histories.map (fun e => (child e.1).prefixWeight x e.2)).prod := by
  induction histories with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons,List.prod_cons]
    calc
      _ = ((1-slack (delta e.1))*(good e.1).prefixWeight b e.2) *
          ((rest.map (fun j => 1-slack (delta j.1))).prod *
            (rest.map (fun j => (good j.1).prefixWeight b j.2)).prod) := by ac_rfl
      _ ≤ _ := mul_le_mul' (hdom e.1 e.2) ih

end OpenDP
