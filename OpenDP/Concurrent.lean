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
