module

public import OpenDP.Concurrent
public import OpenDP.InteractivePotentials

@[expose] public section

open scoped ENNReal BigOperators

namespace OpenDP

set_option warningAsError true

/-- The contribution of one prefix to the directional Rényi power. -/
noncomputable def Protocol.renyiPrefixScore (p : Protocol X Q A) (x y : X)
    (alpha : ℝ) (h : History Q A) : ℝ≥0∞ :=
  p.prefixWeight x h^alpha * p.prefixWeight y h^(1-alpha)

theorem Protocol.weightedRenyiView_leafSum (p : Protocol X Q A) (x y : X)
    (alpha : ℝ) (ha : 1 < alpha) (weight : History Q A → ℝ≥0∞)
    (analyst : Analyst Q A) (n : Nat) :
    (∑' h, weight h * (p.view x analyst n h^alpha * p.view y analyst n h^(1-alpha))) =
      leafSum (fun h => weight h * p.renyiPrefixScore x y alpha h) analyst n [] := by
  classical
  unfold leafSum
  apply tsum_congr
  intro out
  change weight out * (p.prefixRun x analyst n [] out^alpha *
    p.prefixRun y analyst n [] out^(1-alpha)) = _
  rw [p.prefixRun_leaf,p.prefixRun_leaf]
  by_cases he : transcriptLeaf analyst n [] out
  · simp [he,Protocol.renyiPrefixScore]
  · simp [he,ENNReal.zero_rpow_of_pos (by linarith : 0 < alpha)]

theorem Protocol.renyiView_leafSum (p : Protocol X Q A) (x y : X)
    (alpha : ℝ) (ha : 1 < alpha) (analyst : Analyst Q A) (n : Nat) :
    (∑' h, p.view x analyst n h^alpha * p.view y analyst n h^(1-alpha)) =
      leafSum (p.renyiPrefixScore x y alpha) analyst n [] := by
  simpa only [one_mul] using p.weightedRenyiView_leafSum x y alpha ha (fun _ => 1) analyst n

/-- A child's exact transcript guarantee bounds its initial worst-case
    potential, for the same order and direction. -/
theorem Protocol.renyiPrefixPotential_initial (p : Protocol X Q A) (x y : X)
    (alpha : ℝ) (ha : 1 < alpha) (m : ℝ≥0∞)
    (h : ∀ analyst n, (∑' out,
      p.view x analyst n out^alpha * p.view y analyst n out^(1-alpha)) ≤ m) :
    prefixPotential (p.renyiPrefixScore x y alpha) [] ≤ m := by
  unfold prefixPotential prefixPotentialAt
  apply iSup_le
  intro n
  apply iSup_le
  intro analyst
  rw [← p.renyiView_leafSum x y alpha ha analyst n]
  exact h analyst n

theorem registry_prod_mono (l : List B) (f g : B → ℝ≥0∞)
    (h : ∀ b, f b ≤ g b) : (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih => exact mul_le_mul' (h b) ih

theorem registry_prod_mul (l : List B) (f g : B → ℝ≥0∞) :
    (l.map f).prod * (l.map g).prod = (l.map fun a => f a*g a).prod := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons,List.prod_cons]
    calc
      _ = (f a*g a)*((rest.map f).prod*(rest.map g).prod) := by ac_rfl
      _ = _ := by rw [ih]

private theorem registry_prod_ne_top (l : List B) (f : B → ℝ≥0∞)
    (h : ∀ b, f b ≠ ∞) : (l.map f).prod ≠ ∞ := by
  induction l with
  | nil => simp
  | cons b l ih => exact ENNReal.mul_ne_top (h b) ih

/-- Factor the pointwise Rényi power over all independently spawned
    children. Prefix probabilities are finite, including zero. -/
theorem concurrent_renyiPrefixProduct (child : I → Protocol X Q A) (x y : X)
    (alpha : ℝ) (hs : List (I × History Q A)) :
    (hs.map (fun e => (child e.1).prefixWeight x e.2)).prod^alpha *
      (hs.map (fun e => (child e.1).prefixWeight y e.2)).prod^(1-alpha) =
      (hs.map (fun e => (child e.1).renyiPrefixScore x y alpha e.2)).prod := by
  induction hs with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons,List.prod_cons]
    have hx : (child e.1).prefixWeight x e.2 ≠ ∞ :=
      ne_top_of_le_ne_top (by simp) ((child e.1).prefixWeight_le_one x e.2)
    have hy : (child e.1).prefixWeight y e.2 ≠ ∞ :=
      ne_top_of_le_ne_top (by simp) ((child e.1).prefixWeight_le_one y e.2)
    have hxs := registry_prod_ne_top rest (fun j => (child j.1).prefixWeight x j.2)
      (fun j => ne_top_of_le_ne_top (by simp) ((child j.1).prefixWeight_le_one x j.2))
    have hys := registry_prod_ne_top rest (fun j => (child j.1).prefixWeight y j.2)
      (fun j => ne_top_of_le_ne_top (by simp) ((child j.1).prefixWeight_le_one y j.2))
    rw [ENNReal.mul_rpow_of_ne_top hx hxs,ENNReal.mul_rpow_of_ne_top hy hys]
    unfold Protocol.renyiPrefixScore
    calc
      _ = ((child e.1).prefixWeight x e.2^alpha *
          (child e.1).prefixWeight y e.2^(1-alpha)) *
        ((rest.map (fun j => (child j.1).prefixWeight x j.2)).prod^alpha *
          (rest.map (fun j => (child j.1).prefixWeight y j.2)).prod^(1-alpha)) := by ac_rfl
      _ = _ := by rw [ih]; rfl

/-- The product of local superharmonic potentials is superharmonic
    under a query to any one child. -/
theorem registryPotential_step (V : I → History Q A → ℝ≥0∞)
    (hstep : ∀ i h q, (∑' a, V i ((q,a)::h)) ≤ V i h)
    (hs : List (I × History Q A)) (k : Nat) (i : I) (h : History Q A)
    (hk : hs[k]? = some (i,h)) (q : Q) :
    (∑' a, ((hs.set k (i,(q,a)::h)).map (fun e => V e.1 e.2)).prod) ≤
      (hs.map (fun e => V e.1 e.2)).prod := by
  induction hs generalizing k with
  | nil => simp at hk
  | cons e rest ih =>
    cases k with
    | zero =>
      have he : e = (i,h) := Option.some.inj hk
      subst e
      simp only [List.set_cons_zero,List.map_cons,List.prod_cons,ENNReal.tsum_mul_right]
      exact mul_le_mul' (hstep i h q) le_rfl
    | succ k =>
      simp only [List.set_cons_succ,List.map_cons,List.prod_cons,ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (ih k hk)

/-- The remaining public exact budget multiplied by the product of all
    child potentials. Invalid routing prefixes have zero potential. -/
noncomputable def concurrentReplayPotential (V : I → History Q A → ℝ≥0∞)
    (remaining : R → ℝ≥0∞) (s : Option (ConcurrentReplayState I Q A R)) : ℝ≥0∞ :=
  match s with
  | none => 0
  | some (r,hs) => remaining r * (hs.map (fun e => V e.1 e.2)).prod

private theorem concurrentReplay_valid (admit : R → I → Option R) (initial : R)
    (valid : R → Prop) (hinit : valid initial)
    (hcharge : ∀ r i next, valid r → admit r i = some next → valid next)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) (r : R)
    (hs : List (I × History Q A)) (hr : concurrentReplay admit initial h = some (r,hs)) :
    valid r :=
  (concurrentReplay_slack_invariant admit initial (fun _ => 0) (fun _ => 1) valid
    hinit (fun r i next hv ha => ⟨hcharge r i next hv ha,by simp [slack]⟩) h r hs hr).1

/-- Public admission and routed transitions preserve the global
    potential inequality. The child cost is charged only at spawn. -/
theorem concurrentReplayPotential_step (V : I → History Q A → ℝ≥0∞)
    (remaining : R → ℝ≥0∞) (admit : R → I → Option R) (valid : R → Prop)
    (hstep : ∀ i h q, (∑' a, V i ((q,a)::h)) ≤ V i h)
    (hcharge : ∀ r i next, valid r → admit r i = some next →
      V i [] * remaining next ≤ remaining r)
    (r : R) (hs : List (I × History Q A)) (hv : valid r) (q : ConcurrentQuery I Q) :
    (∑' a, concurrentReplayPotential V remaining (concurrentReplayStep admit (r,hs) q a)) ≤
      concurrentReplayPotential V remaining (some (r,hs)) := by
  classical
  cases q with
  | inl i =>
    cases ha : admit r i with
    | none =>
      rw [tsum_eq_single (none : ConcurrentAnswer A)]
      · simp [concurrentReplayStep,ha,concurrentReplayPotential]
      · intro a ha'
        cases a with
        | none => exact (ha' rfl).elim
        | some a => simp [concurrentReplayStep,ha,concurrentReplayPotential]
    | some next =>
      rw [tsum_eq_single (some (.inl hs.length) : ConcurrentAnswer A)]
      · simp [concurrentReplayStep,ha,concurrentReplayPotential,List.map_append,List.prod_append]
        calc
          _ = (V i [] * remaining next) * (hs.map (fun e => V e.1 e.2)).prod := by ac_rfl
          _ ≤ _ := mul_le_mul' (hcharge r i next hv ha) le_rfl
      · intro a hne
        cases a with
        | none => simp [concurrentReplayStep,ha,concurrentReplayPotential]
        | some a =>
          cases a with
          | inr a => simp [concurrentReplayStep,ha,concurrentReplayPotential]
          | inl k =>
            have hn : k ≠ hs.length := by
              intro he
              subst k
              exact hne rfl
            simp [concurrentReplayStep,ha,hn,concurrentReplayPotential]
  | inr kq =>
    obtain ⟨k,q⟩ := kq
    cases hk : hs[k]? with
    | none =>
      rw [tsum_eq_single (none : ConcurrentAnswer A)]
      · simp [concurrentReplayStep,hk,concurrentReplayPotential]
      · intro a ha
        cases a with
        | none => exact (ha rfl).elim
        | some a => simp [concurrentReplayStep,hk,concurrentReplayPotential]
    | some e =>
      obtain ⟨i,h⟩ := e
      let f : ConcurrentAnswer A → ℝ≥0∞ := fun a =>
        concurrentReplayPotential V remaining (concurrentReplayStep admit (r,hs) (.inr (k,q)) a)
      let g : A → ConcurrentAnswer A := fun a => some (.inr a)
      have hg : Function.Injective g := by
        intro a b he
        exact Sum.inr.inj (Option.some.inj he)
      have hsupport : Function.support f ⊆ Set.range g := by
        intro a ha
        change f a ≠ 0 at ha
        cases a with
        | none => exact (ha (by simp [f,concurrentReplayStep,hk,concurrentReplayPotential])).elim
        | some a =>
          cases a with
          | inl a => exact (ha (by simp [f,concurrentReplayStep,hk,concurrentReplayPotential])).elim
          | inr a => exact ⟨a,rfl⟩
      change (∑' a, f a) ≤ _
      rw [← hg.tsum_eq hsupport]
      simp only [f,g,concurrentReplayStep,hk,concurrentReplayPotential,ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (registryPotential_step V hstep hs k i h hk q)

/-- Every prefix of the concurrent transcript admits a global
    superharmonic potential, even when spawns are adaptive. -/
theorem concurrentPotential_step (V : I → History Q A → ℝ≥0∞)
    (remaining : R → ℝ≥0∞) (admit : R → I → Option R) (initial : R) (valid : R → Prop)
    (hinit : valid initial)
    (hstep : ∀ i h q, (∑' a, V i ((q,a)::h)) ≤ V i h)
    (hcharge : ∀ r i next, valid r → admit r i = some next →
      valid next ∧ V i [] * remaining next ≤ remaining r)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) (q : ConcurrentQuery I Q) :
    (∑' a, concurrentReplayPotential V remaining (concurrentReplay admit initial ((q,a)::h))) ≤
      concurrentReplayPotential V remaining (concurrentReplay admit initial h) := by
  cases hr : concurrentReplay admit initial h with
  | none => simp [concurrentReplay,hr,concurrentReplayPotential]
  | some s =>
    obtain ⟨r,hs⟩ := s
    have hv := concurrentReplay_valid admit initial valid hinit
      (fun r i next hv ha => (hcharge r i next hv ha).1) h r hs hr
    simpa only [concurrentReplay,hr,Option.bind_some] using
      concurrentReplayPotential_step V remaining admit valid hstep
        (fun r i next hv ha => (hcharge r i next hv ha).2) r hs hv q

/-- The same product of child prefix potentials proves filters and weighted
    odometers. A public weight is charged once per admitted child. Invalid
    routing prefixes contribute zero, independently of their weight. -/
theorem concurrent_weightedRenyi_of_charge (child : I → Protocol X Q A) (x y : X)
    (alpha : ℝ) (ha : 1 < alpha) (cost weight : I → ℝ≥0∞)
    (remaining : R → ℝ≥0∞) (admit : R → I → Option R) (initial : R) (valid : R → Prop)
    (hinit : valid initial)
    (hrem : ∀ r, valid r → 1 ≤ remaining r)
    (hcharge : ∀ r i next, valid r → admit r i = some next →
      valid next ∧ weight i * cost i * remaining next ≤ remaining r)
    (hcost : ∀ i analyst n, (∑' h,
      (child i).view x analyst n h^alpha * (child i).view y analyst n h^(1-alpha)) ≤ cost i)
    (transcriptWeight : History (ConcurrentQuery I Q) (ConcurrentAnswer A) → ℝ≥0∞)
    (hweight : ∀ h r hs, concurrentReplay admit initial h = some (r,hs) →
      transcriptWeight h = (hs.map fun e => weight e.1).prod)
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    (∑' h, transcriptWeight h *
      ((concurrentProtocol child admit initial).view x analyst n h^alpha *
        (concurrentProtocol child admit initial).view y analyst n h^(1-alpha))) ≤
      remaining initial := by
  let V : I → History Q A → ℝ≥0∞ := fun i h =>
    weight i * prefixPotential ((child i).renyiPrefixScore x y alpha) h
  have hV0 (i : I) : V i [] ≤ weight i * cost i :=
    mul_le_mul' le_rfl ((child i).renyiPrefixPotential_initial x y alpha ha (cost i) (hcost i))
  have hVstep (i : I) (h : History Q A) (q : Q) : (∑' a, V i ((q,a)::h)) ≤ V i h := by
    change (∑' a, weight i * prefixPotential ((child i).renyiPrefixScore x y alpha) ((q,a)::h)) ≤ _
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl (prefixPotential_step _ h q)
  let P := concurrentProtocol child admit initial
  let W : History (ConcurrentQuery I Q) (ConcurrentAnswer A) → ℝ≥0∞ :=
    fun h => concurrentReplayPotential V remaining (concurrentReplay admit initial h)
  let w := fun h => transcriptWeight h * P.renyiPrefixScore x y alpha h
  have hscore (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) : w h ≤ W h := by
    change transcriptWeight h * ((concurrentProtocol child admit initial).prefixWeight x h^alpha *
      (concurrentProtocol child admit initial).prefixWeight y h^(1-alpha)) ≤ W h
    rw [concurrent_prefixWeight_eq child admit initial x h,concurrent_prefixWeight_eq child admit initial y h]
    cases hr : concurrentReplay admit initial h with
    | none => simp [concurrentPrefixProduct,W,hr,concurrentReplayPotential,
        ENNReal.zero_rpow_of_pos (by linarith : 0 < alpha)]
    | some s =>
      obtain ⟨r,hs⟩ := s
      have hv := concurrentReplay_valid admit initial valid hinit
        (fun r i next hv ha => (hcharge r i next hv ha).1) h r hs hr
      simp only [concurrentPrefixProduct,W,hr,concurrentReplayPotential]
      rw [hweight h r hs hr,concurrent_renyiPrefixProduct child x y alpha hs,registry_prod_mul]
      calc
        _ ≤ (hs.map (fun e => V e.1 e.2)).prod :=
          registry_prod_mono hs _ _ (fun e => mul_le_mul' le_rfl
            (prefixPotential_score ((child e.1).renyiPrefixScore x y alpha) e.2))
        _ = 1 * (hs.map (fun e => V e.1 e.2)).prod := by rw [one_mul]
        _ ≤ _ := mul_le_mul' (hrem r hv) le_rfl
  have hWstep : ∀ h q, (∑' a, W ((q,a)::h)) ≤ W h := by
    intro h q
    exact concurrentPotential_step V remaining admit initial valid hinit hVstep
      (fun r i next hv ha => ⟨(hcharge r i next hv ha).1,
        (mul_le_mul' (hV0 i) le_rfl).trans (hcharge r i next hv ha).2⟩) h q
  change (∑' h, transcriptWeight h * (P.view x analyst n h^alpha *
    P.view y analyst n h^(1-alpha))) ≤ _
  rw [P.weightedRenyiView_leafSum x y alpha ha transcriptWeight analyst n]
  exact (leafSum_le_potential w W hscore hWstep analyst n []).trans
    (by simp [W,concurrentReplay,concurrentReplayPotential])

/-- Directional exact adaptive concurrent Rényi filter. Every accepted
    child has a transcript-level Rényi-power bound for the entire
    interaction. The multiplicative remaining budget is a public state;
    no per-query privacy cost, termination requirement or finite history
    space is needed. -/
theorem concurrent_exactRenyiMoment (child : I → Protocol X Q A) (x y : X)
    (alpha : ℝ) (ha : 1 < alpha) (cost : I → ℝ≥0∞)
    (remaining : R → ℝ≥0∞) (admit : R → I → Option R) (initial : R) (valid : R → Prop)
    (hinit : valid initial)
    (hrem : ∀ r, valid r → 1 ≤ remaining r)
    (hcharge : ∀ r i next, valid r → admit r i = some next →
      valid next ∧ cost i * remaining next ≤ remaining r)
    (hcost : ∀ i analyst n, (∑' h,
      (child i).view x analyst n h^alpha * (child i).view y analyst n h^(1-alpha)) ≤ cost i)
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    (∑' h, (concurrentProtocol child admit initial).view x analyst n h^alpha *
      (concurrentProtocol child admit initial).view y analyst n h^(1-alpha)) ≤ remaining initial := by
  have h := concurrent_weightedRenyi_of_charge child x y alpha ha cost (fun _ => 1)
    remaining admit initial valid hinit hrem
    (fun r i next hv ha => by simpa only [one_mul] using hcharge r i next hv ha)
    hcost (fun _ => 1) (fun _ _ hs _ => by simp) analyst n
  simpa only [one_mul] using h

end OpenDP
