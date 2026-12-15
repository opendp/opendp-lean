module

public import OpenDP.ConcurrentRenyi
public import OpenDP.AdaptiveRenyi

@[expose] public section

open scoped ENNReal

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Changing a core relation uses the same witness protocols, including
    when the new relation uses normalization of their transcript laws. -/
theorem Protocol.StrongMixture.imp (p : Protocol X Q A) (x y : X) (d : Rat)
    (H K : Law (History Q A) → Law (History Q A) → Prop)
    (h : p.StrongMixture x y d H)
    (hk : ∀ u v, u.IsProbability → v.IsProbability → H u v → K u v) :
    p.StrongMixture x y d K := by
  obtain ⟨hd,hd1,v,w,hv⟩ := h
  refine ⟨hd,hd1,v,w,fun analyst n => ?_⟩
  obtain ⟨hx,hy,hH⟩ := hv analyst n
  exact ⟨hx,hy,hk _ _ (v.view_probability false analyst n)
    (v.view_probability true analyst n) hH⟩

/-- Increasing slack never requires choosing a new good protocol.
    This is needed when a symmetric admission cost takes the maximum
    of two directional slack coordinates. -/
theorem Protocol.StrongMixture.weakenSlack {Q : Type} (p : Protocol X Q A) (x y : X)
    (d e : Rat) (fallback : A)
    (H : Law (History Q A) → Law (History Q A) → Prop)
    (h : p.StrongMixture x y d H) (hle : d ≤ e) (he : e < 1) :
    p.StrongMixture x y e H := by
  obtain ⟨v,hx,hy,hc⟩ := Protocol.StrongMixture.prefixDomination p x y d H h
  have hw : 1-slack e ≤ 1-slack d := by
    apply tsub_le_tsub_left
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hle)
  exact p.strongMixture_of_prefixDomination x y v e fallback H
    (h.1.trans hle) he
    (fun h => (mul_le_mul' hw le_rfl).trans (hx h))
    (fun h => (mul_le_mul' hw le_rfl).trans (hy h)) hc

/-- A family of directional Rényi-power bounds, all on the same pair
    of laws. A symmetric certificate includes both directions. -/
def IndexedRenyiBound (order : J → ℝ) (reverse : J → Bool)
    (bound : J → ℝ≥0∞) (p q : Law A) : Prop :=
  ∀ j, (∑' a, (if reverse j then q a else p a)^(order j) *
    (if reverse j then p a else q a)^(1-order j)) ≤ bound j

/-- A common moment predicate for the public finite grid. -/
def GridRenyiBound (orders : Array Numerics.Binary64)
    (cost : Fin orders.size → ℝ) (p q : Law A) : Prop :=
  IndexedRenyiBound (fun j : RenyiGridIndex orders => (j.val.2 : ℝ)) (fun _ => false)
    (fun j => ENNReal.ofReal (Real.exp (((j.val.2 : ℝ)-1)*cost j.val.1))) p q

theorem RenyiTable.core_gridBound {orders : Array Numerics.Binary64}
    (t : RenyiTable orders) (p q : Law A)
    (h : RenyiCoreHolds (tableCurve orders t.values) p q)
    (hf : ∀ i : Fin orders.size, Model.isFinite t.values[i.val] = true) :
    GridRenyiBound orders (fun j => Model.toReal t.values[j.val]) p q := by
  intro j
  have hm := h.2 orders t.values (by simp [tableCurve]) j.val.1 j.val.2
    j.property.1 j.property.2
  simpa using hm.2.2 _ (Model.toEReal_eq_coe_toReal_of_isFinite _ (hf j.val.1)).le

/-- A finite table's one-shot mixture witness covers every grid
    coordinate simultaneously, rather than choosing witnesses per order. -/
theorem RenyiTable.indexedMixture {orders : Array Numerics.Binary64}
    (t : RenyiTable orders) (p q : Law A) (h : t.Holds p q)
    (hf : ∀ i : Fin orders.size, Model.isFinite t.values[i.val] = true) :
    WithMixture t.delta p q (GridRenyiBound orders (fun j => Model.toReal t.values[j.val])) := by
  change WithMixture t.delta p q (RenyiCoreHolds (tableCurve orders t.values)) at h
  apply WithMixture.imp _ _ _ _ _ h
  exact fun u v hc => t.core_gridBound u v hc hf

/-- A stronger moment budget can be weakened coordinatewise without
    changing the mechanism-level witness. -/
theorem IndexedRenyiBound.weaken (order : J → ℝ) (reverse : J → Bool)
    (b c : J → ℝ≥0∞) (p q : Law A) (h : IndexedRenyiBound order reverse b p q)
    (hle : ∀ j, b j ≤ c j) : IndexedRenyiBound order reverse c p q :=
  fun j => (h j).trans (hle j)

/-- A full concentrated-DP core supplies any requested finite grid of
    orders. No new mixture decomposition is needed for grid extraction. -/
theorem ZCDP.indexedRenyiBound (rho : Rat) (p q : Law A)
    (h : ZCDP.Holds rho p q) (order : J → ℝ) (ha : ∀ j, 1 < order j) :
    IndexedRenyiBound order (fun _ => false)
      (fun j => ENNReal.ofReal (Real.exp ((rho : ℝ)*order j*(order j-1)))) p q := by
  intro j
  simpa using h.2.2 (order j) (ha j)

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
theorem concurrent_scalarRenyiFilter_of_charge (child : I → Protocol X Q A) (x y : X)
    (order : J → ℝ) (reverse : J → Bool) (weight : J → ℝ)
    (ha : ∀ j, 1 < order j) (hw : ∀ j, 0 ≤ weight j)
    (cost : I → Rat × Rat) (budget : Rat × Rat)
    (admit : (Rat × Rat) → I → Option (Rat × Rat))
    (hcharge : ∀ r i next, admit r i = some next → scalarBudgetCharge r (cost i) = some next)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ i, (child i).StrongMixture x y (cost i).2
      (IndexedRenyiBound order reverse
        (fun j => ENNReal.ofReal (Real.exp (((cost i).1 : ℝ)*weight j))))) :
    (concurrentProtocol child admit budget).StrongMixture
      x y budget.2 (IndexedRenyiBound order reverse
        (fun j => ENNReal.ofReal (Real.exp ((budget.1 : ℝ)*weight j)))) := by
  let valid : Rat × Rat → Prop := fun r => 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.2 ≤ 1
  apply concurrent_strongRenyi child x y order reverse ha
    (fun i j => ENNReal.ofReal (Real.exp (((cost i).1 : ℝ)*weight j)))
    (fun r j => ENNReal.ofReal (Real.exp ((r.1 : ℝ)*weight j)))
    (fun i => (cost i).2) (fun r => 1-slack r.2)
    admit budget valid budget.2 hb.2.1 hb.2.2
    ⟨hb.1,hb.2.1,hb.2.2.le⟩ le_rfl (fun _ _ => tsub_le_self) ?_ ?_ hcost
  · intro r hr j
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
      (mul_nonneg (by exact_mod_cast hr.1) (hw j)))
  · intro r i next hr h
    have hn := scalarBudgetCharge_sound r (cost i) next (hcharge r i next h)
    refine ⟨hn.1,?_,?_⟩
    · have hd := hcost i
      rw [← hn.2.2,productSlack_weight _ _ hd.1 hd.2.1.le hn.1.2.1 hn.1.2.2]
    · intro j
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have he : ((cost i).1 : ℝ)+(next.1 : ℝ) = (r.1 : ℝ) := by exact_mod_cast hn.2.1
      rw [← add_mul,he]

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
        (fun j => ENNReal.ofReal (Real.exp ((budget.1 : ℝ)*weight j)))) :=
  concurrent_scalarRenyiFilter_of_charge child x y order reverse weight ha hw cost budget _ (fun _ _ _ h => h) hb hcost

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

/-- Concurrent closure for the existing finite-grid accountant. The
    directional table of each child supplies one common witness at
    every requested order. Both directional tables are still charged
    atomically by the original admission rule. -/
theorem concurrent_accountantRenyiFilter_of_charge {orders : Array Numerics.Binary64}
    (caps : Vector Rat orders.size) (delta : Rat) (hd0 : 0 ≤ delta) (hd : delta < 1)

    (child : I → Protocol X Q A) (x y : X) (reverse : Bool)
    (guarantee : I → PrivacyGuarantee) (cost : I → RenyiTable orders)
    (hinit : ∀ t, (MultiDPAccountant.exactRDPZero orders).directionTable reverse = some t →
      t.fits caps delta = true)
    (admit : MultiDPAccountant orders → I → Option (MultiDPAccountant orders))
    (hcharge : ∀ s i next, admit s i = some next → s.addRDPWithin (guarantee i) caps delta = some next)
    (hcostTable : ∀ s i next, admit s i = some next → (if reverse then (guarantee i).withPureZCDP.reverse
      else (guarantee i).withPureZCDP.forward).mixtureTable orders = some (cost i))
    (hcost : ∀ i, (child i).StrongMixture x y (cost i).delta
      (GridRenyiBound orders (fun j => Model.toReal (cost i).values[j.val]))) :
    (concurrentProtocol child admit (MultiDPAccountant.exactRDPZero orders)).StrongMixture x y delta
      (GridRenyiBound orders (fun j => (caps[j.val] : ℝ))) := by
  let J := RenyiGridIndex orders
  let alpha (i : J) : ℝ := (i.val.2 : ℝ)
  have ha (i : J) : 1 < alpha i := i.order_gt_one
  let initial := MultiDPAccountant.exactRDPZero orders
  let valid (s : MultiDPAccountant orders) :=
    ∃ t, s.directionTable reverse = some t ∧ t.fits caps delta = true
  let potential (s : MultiDPAccountant orders) (i : J) : ℝ :=
    match s.directionTable reverse with
    | some t => (alpha i-1)*((caps[i.val.1.val] : ℝ)-Model.toReal t.values[i.val.1.val])
    | none => 0
  let slackLeft (s : MultiDPAccountant orders) : Rat :=
    match s.directionTable reverse with
    | some t => remainingMixtureSlack delta t.delta
    | none => 0
  have hv : valid initial := by
    let t : RenyiTable orders := ⟨Vector.ofFn (fun _ => Model.posZero FloatFormat.binary64),0⟩
    have ht : initial.directionTable reverse = some t := by cases reverse <;> rfl
    exact ⟨t,ht,hinit t ht⟩
  have hzero (i : J) : potential initial i = (alpha i-1)*(caps[i.val.1.val] : ℝ) := by
    cases reverse <;> simp [potential,initial,MultiDPAccountant.exactRDPZero,
      MultiDPAccountant.directionTable,Model.toReal_posZero]
  have hz : slackLeft initial = delta := by
    cases reverse <;> simp [slackLeft,initial,MultiDPAccountant.exactRDPZero,
      MultiDPAccountant.directionTable,remainingMixtureSlack]
  have hvalid (s : MultiDPAccountant orders) (hs : valid s) :
      (∀ i, 0 ≤ potential s i) ∧ 0 ≤ slackLeft s ∧ slackLeft s ≤ 1 := by
    obtain ⟨t,ht,hfit⟩ := hs
    have hsl := t.fits_slack caps delta hfit
    refine ⟨?_,by simpa [slackLeft,ht] using remainingMixtureSlack_valid delta t.delta hsl.2 hd⟩
    intro i
    have hcoord := t.fits_mixture_coordinate caps delta hfit i.val.1
    simpa [potential,ht] using mul_nonneg (sub_nonneg.mpr (ha i).le)
      (sub_nonneg.mpr hcoord.2.2.2)
  have h := concurrent_strongRenyi child x y alpha (fun _ => false) ha
    (fun i j => ENNReal.ofReal (Real.exp ((alpha j-1)*Model.toReal (cost i).values[j.val.1.val])))
    (fun s j => ENNReal.ofReal (Real.exp (potential s j)))
    (fun i => (cost i).delta) (fun s => 1-slack (slackLeft s))
    admit initial valid delta hd0 hd hv (by rw [hz])
    (fun _ _ => tsub_le_self) (fun s hs j => by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr ((hvalid s hs).1 j)))
    (by
      intro s i next hs hadmit
      obtain ⟨spent,c,out,hspent,hc,hadd,hout⟩ :=
        s.addRDPWithin_step next (guarantee i) caps delta (hcharge s i next hadmit) reverse
      have he : c = cost i := Option.some.inj (hc.symm.trans (hcostTable s i next hadmit))
      subst c
      obtain ⟨t,ht,hfit⟩ := hs
      have he : t = spent := Option.some.inj (ht.symm.trans hspent)
      subst t
      obtain ⟨_,hcfit,hn,hdelta,_⟩ := spent.addWithin_sound (cost i) out caps delta hadd
      have hcδ := (cost i).fits_slack caps delta hcfit
      have hvnext : valid next := ⟨out,hout,hn⟩
      refine ⟨hvnext,?_,?_⟩
      · have hs' := spent.fits_slack caps delta hfit
        have ho := out.fits_slack caps delta hn
        have hcharge := remainingMixtureSlack_charge delta spent.delta (cost i).delta hs'.2
          (hdelta ▸ ho.2) hd
        have hnext := (hvalid next hvnext).2
        simp only [slackLeft,hspent,hout] at hnext ⊢
        rw [hdelta] at hnext ⊢
        rw [← hcharge,productSlack_weight _ _ hcδ.1 (hcδ.2.trans hd.le) hnext.1 hnext.2]
      · intro j
        have hb := (spent.addWithin_mixture_coordinate (cost i) out caps delta hadd j.val.1).2.2.2.2
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        simp only [potential,hspent,hout]
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (ha j).le))
    hcost
  change (concurrentProtocol child admit initial).StrongMixture x y delta
    (IndexedRenyiBound alpha (fun _ => false)
      (fun j => ENNReal.ofReal (Real.exp ((alpha j-1)*(caps[j.val.1.val] : ℝ)))))
  simpa only [hzero] using h


theorem concurrent_accountantRenyiFilter {orders : Array Numerics.Binary64}
    (caps : Vector Rat orders.size) (delta : Rat) (hd0 : 0 ≤ delta) (hd : delta < 1)

    (child : I → Protocol X Q A) (x y : X) (reverse : Bool)
    (guarantee : I → PrivacyGuarantee) (cost : I → RenyiTable orders)
    (hinit : ∀ t, (MultiDPAccountant.exactRDPZero orders).directionTable reverse = some t →
      t.fits caps delta = true)
    (hcostTable : ∀ i, (if reverse then (guarantee i).withPureZCDP.reverse
      else (guarantee i).withPureZCDP.forward).mixtureTable orders = some (cost i))
    (hcost : ∀ i, (child i).StrongMixture x y (cost i).delta
      (GridRenyiBound orders (fun j => Model.toReal (cost i).values[j.val]))) :
    (concurrentProtocol child (fun s i => s.addRDPWithin (guarantee i) caps delta)
      (MultiDPAccountant.exactRDPZero orders)).StrongMixture x y delta
      (GridRenyiBound orders (fun j => (caps[j.val] : ℝ))) :=
  concurrent_accountantRenyiFilter_of_charge caps delta hd0 hd child x y reverse
    guarantee cost hinit _ (fun _ _ _ h => h) (fun _ i _ _ => hcostTable i) hcost


/-- The first response of a native interactive release may be an error.
    A failed initialization retains its charged logical slot, but no
    usable native handle is returned. The status query is public routing,
    not a second private initialization. -/
def initializationStatus (s : Except E S) : Except E (Option A) :=
  match s with
  | .ok _ => .ok none
  | .error e => .error e

noncomputable def observedInitProtocol (p : Protocol X Q A)
    (init : X → Law (Except E p.State))
    (hi : ∀ x, (init x).IsProbability) :
    Protocol X (Option Q) (Except E (Option A)) where
  State := Except E p.State
  init := init
  step x s q :=
    match q with
    | none => Law.dirac (s,initializationStatus s)
    | some q =>
      match s with
      | .error e => Law.dirac (s,.error e)
      | .ok t => (p.step x t q).push fun (u,a) =>
          (.ok u,.ok (some a))
  init_probability := hi
  step_probability x s q := by
    cases q with
    | none => exact Law.dirac_probability _
    | some q =>
      cases s with
      | error e => exact Law.dirac_probability _
      | ok t => exact Law.push_probability _ (p.step_probability x t q) _

/-- Observing initialization status reveals precisely the outcome of
    the original initialization, including its error law. A privacy
    contract for this protocol must cover that status. -/
theorem observedInitProtocol_status (p : Protocol X Q A)
    (init : X → Law (Except E p.State))
    (hi : ∀ x, (init x).IsProbability) (x : X) :
    (init x).bind (fun s => (observedInitProtocol p init hi).step x s none) =
      (init x).push (fun s => (s,initializationStatus (A := A) s)) := by
  change (init x).bind (fun s => Law.dirac (s,initializationStatus (A := A) s)) = _
  exact Law.bind_dirac _ _

/-- Interpret one native child creation as admission followed by an
    immediate status observation. The concrete dependent state type is
    shared by both operations. -/
noncomputable def startObservedChild
    (child : I → Protocol X (Option Q) (Except E (Option A)))
    (admit : R → I → Option R) (initial : R)
    (x : X) (s : ConcurrentState child R) (i : I) :
    Law (ConcurrentState child R × Except E (Option Nat)) :=
  Law.bind (A := ConcurrentState child R × ConcurrentAnswer (Except E (Option A)))
    ((concurrentProtocol child admit initial).step x s (.inl i))
    (fun (a : ConcurrentState child R × ConcurrentAnswer (Except E (Option A))) =>
      match a.2 with
      | some (.inl k) =>
        Law.push (A := ConcurrentState child R × ConcurrentAnswer (Except E (Option A)))
          ((concurrentProtocol child admit initial).step x a.1 (.inr (k,none)))
          (fun (b : ConcurrentState child R × ConcurrentAnswer (Except E (Option A))) =>
            (b.1,match b.2 with
              | some (.inr (.ok _)) => .ok (some k)
              | some (.inr (.error e)) => .error e
              | _ => .ok none))
      | _ => Law.dirac (a.1,.ok none))

/-- A private initialization error consumes the entire admitted charge
    and returns the error, rather than masquerading as public rejection.
    A successful initialization yields the fresh logical handle.
    The status operation must leave the child's private state unchanged. -/
theorem concurrentStartObservedChild_law
    (child : I → Protocol X (Option Q) (Except E (Option A)))
    (status : (i : I) → (child i).State → Except E (Option A))
    (hstatus : ∀ i x t, (child i).step x t none = Law.dirac (t,status i t))
    (admit : R → I → Option R) (initial : R) (x : X)
    (s : ConcurrentState child R) (i : I) :
    startObservedChild child admit initial x s i =
    match admit s.1 i with
    | none => Law.dirac (s,.ok none)
    | some next => ((child i).init x).push fun t =>
        ((next,s.2 ++ [⟨i,t⟩]),(status i t).map fun _ => some s.2.length) := by
  cases h : admit s.1 i with
  | none =>
    unfold startObservedChild
    rw [show (concurrentProtocol child admit initial).step x s (.inl i) =
      Law.dirac (s,none) by simp [concurrentProtocol,concurrentStep,h],Law.dirac_bind]
  | some next =>
    unfold startObservedChild
    rw [show (concurrentProtocol child admit initial).step x s (.inl i) =
      ((child i).init x).push (fun t =>
        ((next,s.2 ++ [⟨i,t⟩]),some (.inl s.2.length))) by
      simp [concurrentProtocol,concurrentStep,h],Law.push_bind]
    change ((child i).init x).bind _ =
      ((child i).init x).push (fun t =>
        ((next,s.2 ++ [⟨i,t⟩]),(status i t).map fun _ => some s.2.length))
    rw [← Law.bind_dirac]
    apply congrArg (Law.bind ((child i).init x))
    funext t
    let registry := s.2 ++ [⟨i,t⟩]
    have hidx : s.2.length < registry.length := by simp [registry]
    have hget : registry[s.2.length]? = some ⟨i,t⟩ := by
      unfold registry
      rw [List.getElem?_append_right (Nat.le_refl s.2.length)]
      simp
    have hval : registry[s.2.length] = ⟨i,t⟩ := by
      rw [List.getElem?_eq_getElem hidx] at hget
      exact Option.some.inj hget
    have hset : registry.set s.2.length ⟨i,t⟩ = registry := by
      rw [← hval]
      exact List.set_getElem_self hidx
    change Law.push (A := ConcurrentState child R × ConcurrentAnswer (Except E (Option A)))
      ((concurrentProtocol child admit initial).step x
        (next,registry) (.inr (s.2.length,none))) _ =
      Law.dirac ((next,registry),(status i t).map fun _ => some s.2.length)
    have hstep : (concurrentProtocol child admit initial).step x
        (next,registry) (.inr (s.2.length,none)) =
        Law.dirac ((next,registry),some (.inr (status i t))) := by
      simp [concurrentProtocol,concurrentStep,hget,hstatus,Law.dirac_push,hset]
    rw [hstep,Law.dirac_push]
    cases status i t <;> rfl

end OpenDP
