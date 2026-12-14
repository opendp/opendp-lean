module

public import OpenDP.ConcurrentRenyi
public import OpenDP.AdaptiveRenyi

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- A family of directional Rényi-power bounds, all on the same pair
    of laws. A symmetric certificate includes both directions. -/
def IndexedRenyiBound (order : J → ℝ) (reverse : J → Bool)
    (bound : J → ℝ≥0∞) (p q : Law A) : Prop :=
  ∀ j, (∑' a, (if reverse j then q a else p a)^(order j) *
    (if reverse j then p a else q a)^(1-order j)) ≤ bound j

/-- Strong approximate concurrent composition for any common family of
    exact Rényi moment constraints. Good protocols are chosen once,
    before selecting either the analyst, the direction or the order. -/
theorem concurrent_strongRenyi (child : I → Protocol X Q A) (x y : X)
    (order : J → ℝ) (reverse : J → Bool) (ha : ∀ j, 1 < order j)
    (cost : I → J → ℝ≥0∞) (remaining : R → J → ℝ≥0∞)
    (delta : I → Rat) (slackRemaining : R → ℝ≥0∞)
    (admit : R → I → Option R) (initial : R) (valid : R → Prop)
    (D : Rat) (hD0 : 0 ≤ D) (hD1 : D < 1)
    (hinit : valid initial) (hD : 1-slack D ≤ slackRemaining initial)
    (hrange : ∀ r, valid r → slackRemaining r ≤ 1)
    (hrem : ∀ r, valid r → ∀ j, 1 ≤ remaining r j)
    (hcharge : ∀ r i next, valid r → admit r i = some next →
      valid next ∧ slackRemaining r ≤ (1-slack (delta i))*slackRemaining next ∧
      ∀ j, cost i j * remaining next j ≤ remaining r j)
    (hcost : ∀ i, (child i).StrongMixture x y (delta i)
      (IndexedRenyiBound order reverse (cost i))) :
    (concurrentProtocol child admit initial).StrongMixture x y D
      (IndexedRenyiBound order reverse (remaining initial)) := by
  classical
  choose good hx hy hc using fun i =>
    Protocol.StrongMixture.prefixDomination (child i) x y (delta i)
      (IndexedRenyiBound order reverse (cost i)) (hcost i)
  apply concurrent_strongMixture_of_exact child good x y admit initial delta
    slackRemaining valid D hD0 hD1 hinit hD hrange
    (fun r i next hv h => ⟨(hcharge r i next hv h).1,(hcharge r i next hv h).2.1⟩) hx hy
  intro analyst n j
  cases he : reverse j with
  | false =>
    simpa [he] using
      concurrent_exactRenyiMoment good false true (order j) (ha j)
        (fun i => cost i j) (fun r => remaining r j) admit initial valid hinit
        (fun r hv => hrem r hv j)
        (fun r i next hv h => ⟨(hcharge r i next hv h).1,(hcharge r i next hv h).2.2 j⟩)
        (fun i a n => by simpa [he] using hc i a n j)
        analyst n
  | true =>
    simpa [he] using
      concurrent_exactRenyiMoment good true false (order j) (ha j)
        (fun i => cost i j) (fun r => remaining r j) admit initial valid hinit
        (fun r hv => hrem r hv j)
        (fun r i next hv h => ⟨(hcharge r i next hv h).1,(hcharge r i next hv h).2.2 j⟩)
        (fun i a n => by simpa [he] using hc i a n j)
        analyst n

/-- The additive scalar coordinate can be a single RDP parameter or a
    zCDP parameter. Nonnegative weights select the corresponding
    exponent for every order, with one common mixture decomposition. -/
theorem concurrent_scalarRenyiFilter (child : I → Protocol X Q A) (x y : X)
    (order : J → ℝ) (reverse : J → Bool) (weight : J → ℝ)
    (ha : ∀ j, 1 < order j) (hw : ∀ j, 0 ≤ weight j)
    (cost : I → Rat × Rat) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ i, (child i).StrongMixture x y (cost i).2
      (IndexedRenyiBound order reverse
        (fun j => ENNReal.ofReal (Real.exp (((cost i).1 : ℝ)*weight j))))) :
    (concurrentProtocol child (fun r i => scalarBudgetCharge r (cost i)) budget).StrongMixture
      x y budget.2 (IndexedRenyiBound order reverse
        (fun j => ENNReal.ofReal (Real.exp ((budget.1 : ℝ)*weight j)))) := by
  let valid : Rat × Rat → Prop := fun r => 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.2 ≤ 1
  apply concurrent_strongRenyi child x y order reverse ha
    (fun i j => ENNReal.ofReal (Real.exp (((cost i).1 : ℝ)*weight j)))
    (fun r j => ENNReal.ofReal (Real.exp ((r.1 : ℝ)*weight j)))
    (fun i => (cost i).2) (fun r => 1-slack r.2)
    (fun r i => scalarBudgetCharge r (cost i)) budget valid budget.2 hb.2.1 hb.2.2
    ⟨hb.1,hb.2.1,hb.2.2.le⟩ le_rfl (fun _ _ => tsub_le_self) ?_ ?_ hcost
  · intro r hr j
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
      (mul_nonneg (by exact_mod_cast hr.1) (hw j)))
  · intro r i next hr h
    have hn := scalarBudgetCharge_sound r (cost i) next h
    refine ⟨hn.1,?_,?_⟩
    · have hd := hcost i
      rw [← hn.2.2,productSlack_weight _ _ hd.1 hd.2.1.le hn.1.2.1 hn.1.2.2]
    · intro j
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have he : ((cost i).1 : ℝ)+(next.1 : ℝ) = (r.1 : ℝ) := by exact_mod_cast hn.2.1
      rw [← add_mul,he]

/-- Fixed scalar allocations pay the declared slot, not the actual
    child cost. The public admission predicate may reject a request
    without consuming the slot. -/
theorem concurrent_fixedScalarRenyi (child : I → Protocol X Q A) (x y : X)
    (order : J → ℝ) (reverse : J → Bool) (weight : J → ℝ)
    (ha : ∀ j, 1 < order j) (hw : ∀ j, 0 ≤ weight j)
    (cost : I → Rat × Rat) (slots : List (Rat × Rat))
    (admit : (Rat × Rat) → I → Bool)
    (hv : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1)
    (hD : (scalarMixtureTotal slots).2 < 1)
    (hfit : ∀ b i, admit b i = true → (cost i).1 ≤ b.1 ∧ (cost i).2 ≤ b.2)
    (hcost : ∀ i, (child i).StrongMixture x y (cost i).2
      (IndexedRenyiBound order reverse
        (fun j => ENNReal.ofReal (Real.exp (((cost i).1 : ℝ)*weight j))))) :
    (concurrentProtocol child (fixedSlotCharge admit) slots).StrongMixture x y
      (scalarMixtureTotal slots).2 (IndexedRenyiBound order reverse
        (fun j => ENNReal.ofReal (Real.exp (((scalarMixtureTotal slots).1 : ℝ)*weight j)))) := by
  let valid : List (Rat × Rat) → Prop := fun r => ∀ b ∈ r, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1
  apply concurrent_strongRenyi child x y order reverse ha
    (fun i j => ENNReal.ofReal (Real.exp (((cost i).1 : ℝ)*weight j)))
    (fun r j => ENNReal.ofReal (Real.exp (((scalarMixtureTotal r).1 : ℝ)*weight j)))
    (fun i => (cost i).2) (fun r => 1-slack (scalarMixtureTotal r).2)
    (fixedSlotCharge admit) slots valid _ (scalarMixtureTotal_valid slots hv).2.1 hD
    hv le_rfl (fun _ _ => tsub_le_self) ?_ ?_ hcost
  · intro r hr j
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
      (mul_nonneg (by exact_mod_cast (scalarMixtureTotal_valid r hr).1) (hw j)))
  · intro r i next hr h
    cases r with
    | nil => simp [fixedSlotCharge] at h
    | cons b rest =>
      by_cases hb : admit b i = true
      · have hn : rest = next := by simpa [fixedSlotCharge,hb] using h
        subst next
        have hbv := hr b (by simp)
        have hrest : valid rest := fun c hc => hr c (by simp [hc])
        have ht := scalarMixtureTotal_valid rest hrest
        have hf := hfit b i hb
        refine ⟨hrest,?_,?_⟩
        · change 1-slack (productSlack b.2 (scalarMixtureTotal rest).2) ≤ _
          rw [productSlack_weight _ _ hbv.2.1 hbv.2.2 ht.2.1 ht.2.2]
          exact mul_le_mul' (tsub_le_tsub_left
            (ENNReal.ofReal_le_ofReal (by exact_mod_cast hf.2)) _) le_rfl
        · intro j
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          change ((cost i).1 : ℝ)*weight j + ((scalarMixtureTotal rest).1 : ℝ)*weight j ≤
            ((b.1+(scalarMixtureTotal rest).1 : Rat) : ℝ)*weight j
          rw [Rat.cast_add,add_mul]
          have hf' : ((cost i).1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast hf.1
          exact add_le_add (mul_le_mul_of_nonneg_right hf' (hw j)) le_rfl
      · simp [fixedSlotCharge,hb] at h

/-- Full zCDP order family. The same witness must satisfy every
    directional moment in the requested family. -/
theorem concurrent_zCDPFilter (child : I → Protocol X Q A) (x y : X)
    (reverse : Bool) (cost : I → Rat × Rat) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ i, (child i).StrongMixture x y (cost i).2
      (IndexedRenyiBound (fun a : {a : ℝ // 1 < a} => a.val) (fun _ => reverse)
        (fun a => ENNReal.ofReal (Real.exp (((cost i).1 : ℝ)*a.val*(a.val-1)))))) :
    (concurrentProtocol child (fun r i => scalarBudgetCharge r (cost i)) budget).StrongMixture
      x y budget.2 (IndexedRenyiBound (fun a : {a : ℝ // 1 < a} => a.val) (fun _ => reverse)
        (fun a => ENNReal.ofReal (Real.exp ((budget.1 : ℝ)*a.val*(a.val-1))))) := by
  simpa only [mul_assoc] using concurrent_scalarRenyiFilter child x y
    (fun a : {a : ℝ // 1 < a} => a.val) (fun _ => reverse)
    (fun a => a.val*(a.val-1)) (fun a => a.property)
    (fun a => mul_nonneg (by linarith [a.property]) (by linarith [a.property]))
    cost budget hb (fun i => by simpa only [mul_assoc] using hcost i)

/-- A one-shot release can be represented as an interactive protocol
    that samples once and only repeats that sample. -/
noncomputable def revealProtocol (Q : Type) (reply : X → Law A)
    (hreply : ∀ x, (reply x).IsProbability) : Protocol X Q A where
  State := A
  init := reply
  step _ a _ := Law.dirac (a,a)
  init_probability := hreply
  step_probability _ _ _ := Law.dirac_probability _

def revealTrace (a : A) (analyst : Analyst Q A) :
    Nat → History Q A → History Q A
  | 0,h => h
  | n+1,h =>
    match analyst h with
    | none => h
    | some q => revealTrace a analyst n ((q,a)::h)

theorem revealProtocol_run (Q : Type) (reply : X → Law A)
    (hreply : ∀ x, (reply x).IsProbability) (x : X)
    (a : A) (analyst : Analyst Q A) (n : Nat) (h : History Q A) :
    (revealProtocol Q reply hreply).run x analyst n a h =
      Law.dirac (revealTrace a analyst n h) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    change (match analyst h with
      | none => Law.dirac h
      | some q => (Law.dirac (a,a)).bind (fun v =>
        (revealProtocol Q reply hreply).run x analyst n v.1 ((q,v.2)::h))) =
      Law.dirac (revealTrace a analyst (n+1) h)
    rw [revealTrace]
    cases analyst h with
    | none => rfl
    | some q =>
      change (Law.dirac (a,a)).bind (fun v =>
        (revealProtocol Q reply hreply).run x analyst n v.1 ((q,v.2)::h)) =
        Law.dirac (revealTrace a analyst n ((q,a)::h))
      rw [Law.dirac_bind]
      exact ih ((q,a)::h)

theorem revealProtocol_view (Q : Type) (reply : X → Law A)
    (hreply : ∀ x, (reply x).IsProbability) (x : X)
    (analyst : Analyst Q A) (n : Nat) :
    (revealProtocol Q reply hreply).view x analyst n =
      (reply x).push (fun a => revealTrace a analyst n []) := by
  classical
  funext out
  change (∑' a, reply x a * (revealProtocol Q reply hreply).run x analyst n a [] out) =
    (reply x).push (fun a => revealTrace a analyst n []) out
  unfold Law.push
  apply tsum_congr
  intro a
  rw [revealProtocol_run]
  by_cases he : revealTrace a analyst n [] = out
  · subst out
    simp [Law.dirac]
  · have hn : out ≠ revealTrace a analyst n [] := Ne.symm he
    simp [Law.dirac,he,hn]

private theorem revealProtocol_mixture (Q : Type) (reply : X → Law A)
    (hreply : ∀ x, (reply x).IsProbability) (x y : X) (delta : Rat)
    (g b : Bool → Law A) (hg : ∀ j, (g j).IsProbability)
    (hb : ∀ j, (b j).IsProbability)
    (hx : reply x = Law.mixture delta (g false) (b false))
    (hy : reply y = Law.mixture delta (g true) (b true))
    (core : Law (History Q A) → Law (History Q A) → Prop)
    (hd : 0 ≤ delta) (hd1 : delta < 1)
    (hcore : ∀ f : A → History Q A, core ((g false).push f) ((g true).push f)) :
    (revealProtocol Q reply hreply).StrongMixture x y delta core := by
  refine ⟨hd,hd1,revealProtocol Q g hg,revealProtocol Q b hb,?_⟩
  intro analyst n
  simp only [revealProtocol_view]
  exact ⟨by rw [hx,Law.push_mixture],by rw [hy,Law.push_mixture],hcore _⟩

/-- Lift a noninteractive approximate certificate to a common
    mechanism-level mixture. This is the noninteractive converse in the
    strong definition, with the same slack. -/
theorem revealProtocol_strongMixture (Q : Type) (reply : X → Law A)
    (hreply : ∀ x, (reply x).IsProbability) (x y : X) (delta : Rat)
    (H : Law A → Law A → Prop)
    (core : Law (History Q A) → Law (History Q A) → Prop)
    (h : WithMixture delta (reply x) (reply y) H) (hd1 : delta < 1)
    (hpost : ∀ p q, p.IsProbability → q.IsProbability → H p q →
      ∀ f : A → History Q A, core (p.push f) (q.push f)) :
    (revealProtocol Q reply hreply).StrongMixture x y delta core := by
  have hd := h.1
  by_cases hz : delta = 0
  · have hcore : H (reply x) (reply y) := by simpa [hz] using h.2.2
    let g : Bool → Law A := fun b => if b then reply y else reply x
    have hg : ∀ b, (g b).IsProbability := by
      intro b
      cases b
      · exact hreply x
      · exact hreply y
    refine revealProtocol_mixture Q reply hreply x y delta g g hg hg ?_ ?_ core hd hd1 ?_
    · funext a
      simp [g,Law.mixture,hz,slack]
    · funext a
      simp [g,Law.mixture,hz,slack]
    · exact hpost (reply x) (reply y) (hreply x) (hreply y) hcore
  obtain ⟨pg,qg,pb,qb,hpg,hqg,hpb,hqb,hx,hy,hH⟩ :
    ∃ (pg qg pb qb : Law A),
      pg.IsProbability ∧ qg.IsProbability ∧ pb.IsProbability ∧ qb.IsProbability ∧
      reply x = Law.mixture delta pg pb ∧ reply y = Law.mixture delta qg qb ∧ H pg qg := by
    simpa [hz,ne_of_lt hd1] using h.2.2
  let g : Bool → Law A := fun b => if b then qg else pg
  let b : Bool → Law A := fun b => if b then qb else pb
  have hg : ∀ b, (g b).IsProbability := by
    intro j
    cases j
    · exact hpg
    · exact hqg
  have hb : ∀ j, (b j).IsProbability := by
    intro j
    cases j
    · exact hpb
    · exact hqb
  exact revealProtocol_mixture Q reply hreply x y delta g b hg hb hx hy core hd hd1
    (hpost pg qg hpg hqg hH)

theorem IndexedRenyiBound.push (order : J → ℝ) (reverse : J → Bool)
    (bound : J → ℝ≥0∞) (ha : ∀ j, 1 < order j) (p q : Law A)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (h : IndexedRenyiBound order reverse bound p q) (f : A → B) :
    IndexedRenyiBound order reverse bound (p.push f) (q.push f) := by
  intro j
  have hj := h j
  cases he : reverse j with
  | false =>
    simpa [he] using (renyiMoment_push p q hp hq f (order j) (ha j)).trans
      (by simpa [he] using hj)
  | true =>
    simpa [he] using (renyiMoment_push q p hq hp f (order j) (ha j)).trans
      (by simpa [he] using hj)

/-- All existing one-shot approximate Rényi mixture certificates can
    enter the concurrent filter without spending additional slack. -/
theorem revealProtocol_strongRenyi (Q : Type) (reply : X → Law A)
    (hreply : ∀ x, (reply x).IsProbability) (x y : X) (delta : Rat)
    (order : J → ℝ) (reverse : J → Bool) (bound : J → ℝ≥0∞) (ha : ∀ j, 1 < order j)
    (h : WithMixture delta (reply x) (reply y) (IndexedRenyiBound order reverse bound))
    (hd1 : delta < 1) :
    (revealProtocol Q reply hreply).StrongMixture x y delta
      (IndexedRenyiBound order reverse bound) :=
  revealProtocol_strongMixture Q reply hreply x y delta _ _ h hd1
    (fun p q hp hq h f => IndexedRenyiBound.push order reverse bound ha p q hp hq h f)

end OpenDP
