module

public import OpenDP.ConcurrentRDP
public import OpenDP.ConcurrentProduct

@[expose] public section

open scoped ENNReal

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange
open Compact (Sampler)

set_option warningAsError true

theorem Measurement.reveal_probability [Domain D] [Metric K] [MetricSpace D K]
    (m : Measurement D K A Id Compact.Sampler) (x : ValidInput m.inputDomain) :
    Law.IsProbability (m.eval x.val).law := m.normalized x.val x.property

/-- Sample a verified measurement once. Every query returns the same
    sample, so arbitrary adaptive interaction is public postprocessing. -/
noncomputable def Measurement.reveal [Domain D] [Metric K] [MetricSpace D K]
    (m : Measurement D K A Id Compact.Sampler) (Q : Type) : InteractiveMeasurement D K Q A where
  inputDomain := m.inputDomain
  inputMetric := m.inputMetric
  inputCompatible := m.inputCompatible
  protocol := revealProtocol Q (fun (x : ValidInput m.inputDomain) => (m.eval x.val).law)
    (m.reveal_probability)
  map := fun d => some (m.map d)
  private' x y d g hxy hg := by
    have he : m.map d = g := Option.some.inj hg
    subst g
    intro analyst n
    let reply : ValidInput m.inputDomain → Law A := fun z => (m.eval z.val).law
    change (m.map d).Holds ((revealProtocol Q reply (m.reveal_probability)).view x analyst n)
      ((revealProtocol Q reply (m.reveal_probability)).view y analyst n)
    rw [revealProtocol_view Q reply (m.reveal_probability) x analyst n,
      revealProtocol_view Q reply (m.reveal_probability) y analyst n]
    have h := (m.map d).postprocess_sound (m.eval x.val) (m.eval y.val)
      (fun a => revealTrace a analyst n [])
      (m.private' x.val y.val d x.property y.property hxy)
      (m.normalized x.val x.property) (m.normalized y.val y.property)
    simpa only [Sampler.map_law_push] using h

/-- Singleton composition with an ordinary child never samples again
    after startup. Its entire serial observation obeys the original
    (unpromoted) map of the verified sampler. -/
theorem Measurement.reveal_singleton_startup_holds [Domain D] [Metric K] [MetricSpace D K]
    [DecidableEq I] (m : Measurement D K A Id Compact.Sampler) (i : I) (q : Q)
    (x y : ValidInput m.inputDomain) (d : Metric.Distance K)
    (close : MetricSpace.close m.inputDomain m.inputMetric x.val y.val d)
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    let child := fun _ : I => (m.reveal Q).protocol
    let cfg := concurrentProtocol child fixedRosterCharge [i]
    let view z := cfg.startupView z (rosterStartupRequests (fun _ => some q) 0 [i])
      (rosterStartupVisible (fun _ => some q) [i]) later n
    (m.map d).Holds (view x) (view y) := by
  let reply : ValidInput m.inputDomain → Law A := fun z => (m.eval z.val).law
  let child := fun _ : I => revealProtocol Q reply m.reveal_probability
  let view z := (concurrentProtocol child fixedRosterCharge [i]).startupView z
    (rosterStartupRequests (fun _ => some q) 0 [i]) (rosterStartupVisible (fun _ => some q) [i]) later n
  change (m.map d).Holds (view x) (view y)
  have eq z : view z = (reply z).push (fun a => ([some a],singletonRevealTrace a (later [some a]) n [])) :=
    concurrent_singleton_reveal_startup reply m.reveal_probability i q z later n
  rw [eq x,eq y]
  exact (m.map d).push_sound _ _ _ (m.private' x.val y.val d x.property y.property close)
    (m.reveal_probability x) (m.reveal_probability y)

/-- Noninteractive approximate DP has a mechanism-level mixture
    decomposition, without increasing the declared slack. -/
theorem Measurement.reveal_strongApproxDP [Domain D] [Metric K] [MetricSpace D K]
    (m : Measurement D K A Id Compact.Sampler) (Q : Type) :
    (m.reveal Q).StrongApproxDPCost := by
  intro x y d g c hxy hg hcost hd
  change some (m.map d) = some g at hg
  have he : m.map d = g := Option.some.inj hg
  subst g
  have h := (m.map d).approxDPCost_sound _ _
    (m.private' x.val y.val d x.property y.property hxy) c hcost
  exact ⟨revealProtocol_strongDP Q _ (m.reveal_probability)
      x y c.1 c.2 h.1.1 h.1.2.1 hd h.2.1,
    revealProtocol_strongDP Q _ (m.reveal_probability)
      y x c.1 c.2 h.1.1 h.1.2.1 hd h.2.2⟩

/-- The actual accountant's selected directional table, including any
    certified pure-DP conversion, determines the lifted child's cost. -/
theorem Measurement.reveal_strongRenyiCost [Domain D] [Metric K] [MetricSpace D K]
    (m : Measurement D K A Id Compact.Sampler) (Q : Type) (orders : Array Numerics.Binary64) :
    (m.reveal Q).StrongRenyiCost orders := by
  intro x y d g t reverse hxy hg ht hd hf
  change some (m.map d) = some g at hg
  have he : m.map d = g := Option.some.inj hg
  subst g
  have hp := m.normalized x.val x.property
  have hq := m.normalized y.val y.property
  have h := (m.map d).withPureZCDP_sound _ _
    (m.private' x.val y.val d x.property y.property hxy) hp hq
  let J := RenyiGridIndex orders
  have ha (j : J) : (1 : ℝ) < (j.val.2 : ℝ) := j.order_gt_one
  have htable : t.Holds (m.eval (if reverse then y else x).val).law
      (m.eval (if reverse then x else y).val).law := by
    cases reverse
    · exact DirectionalGuarantee.mixtureTable_sound _ orders _ _ h.1 hp hq t ht
    · exact DirectionalGuarantee.mixtureTable_sound _ orders _ _ h.2 hq hp t ht
  exact revealProtocol_strongRenyi Q _ (m.reveal_probability)
    _ _ t.delta _ _ _ ha (t.indexedMixture _ _ htable hf) hd

/-- Lift the executable composition curve as a whole, rather than
    extracting a separate table and good witness for each order grid. -/
theorem Measurement.reveal_strongCompositionRenyi [Domain D] [Metric K] [MetricSpace D K]
    (m : Measurement D K A Id Compact.Sampler) (Q : Type) (x y : ValidInput m.inputDomain)
    (d : Metric.Distance K) (close : MetricSpace.close m.inputDomain m.inputMetric x.val y.val d)
    (reverse : Bool) (b : RenyiRepresentation)
    (selected : (if reverse then (m.map d).withPureZCDP.reverse else
      (m.map d).withPureZCDP.forward).compositionRenyi = some b)
    (strict : b.delta < 1) :
    (m.reveal Q).protocol.StrongMixture (if reverse then y else x) (if reverse then x else y) b.delta
      (RenyiCoreHolds b.curve) := by
  have hp := m.reveal_probability x
  have hq := m.reveal_probability y
  have h := (m.map d).withPureZCDP_sound _ _ (m.private' x.val y.val d x.property y.property close) hp hq
  have hb : b.Holds (m.eval (if reverse then y else x).val).law (m.eval (if reverse then x else y).val).law := by
    cases reverse
    · exact DirectionalGuarantee.compositionRenyi_sound _ _ _ h.1 hp hq b selected
    · exact DirectionalGuarantee.compositionRenyi_sound _ _ _ h.2 hq hp b selected
  apply revealProtocol_strongMixture Q _ (m.reveal_probability) _ _ b.delta _ _ hb strict
  intro u v hu hv hc f
  let exactCurve : RenyiRepresentation := ⟨b.curve,0,none⟩
  have exactH : exactCurve.Holds u v := by simpa [exactCurve,RenyiRepresentation.Holds,WithMixture] using hc
  simpa [exactCurve,RenyiRepresentation.Holds,WithMixture] using exactCurve.push u v hu hv f exactH

/-- The same one-shot release supports every concentrated-DP order
    with one common witness per direction. -/
theorem Measurement.reveal_strongApproxZCDP [Domain D] [Metric K] [MetricSpace D K]
    (m : Measurement D K A Id Compact.Sampler) (Q : Type) :
    (m.reveal Q).StrongApproxZCDPCost := by
  intro x y d g c hxy hg hcost hd
  change some (m.map d) = some g at hg
  have he : m.map d = g := Option.some.inj hg
  subst g
  have hp := m.reveal_probability x
  have hq := m.reveal_probability y
  have h := (m.map d).approxZCDPCost_sound _ _
    (m.private' x.val y.val d x.property y.property hxy) hp hq c hcost
  have post (u v : Law A) (hu : u.IsProbability) (hv : v.IsProbability)
      (hc : ZCDP.Holds c.rho u v) (f : A → History Q A) :
      ZCDP.Holds c.rho (u.push f) (v.push f) := by
    refine ⟨hc.1,fun a => ⟨ne_top_of_le_ne_top (by simp) (u.push_mass_le_one hu f a),
      ne_top_of_le_ne_top (by simp) (v.push_mass_le_one hv f a)⟩,?_⟩
    intro a ha
    exact (renyiMoment_push u v hu hv f a ha).trans (hc.2.2 a ha)
  exact ⟨revealProtocol_strongMixture Q _ (m.reveal_probability) x y c.delta _ _ h.1.2 hd post,
    revealProtocol_strongMixture Q _ (m.reveal_probability) y x c.delta _ _ h.2.2 hd post⟩

/-- One-shot leaves meet the flat roster's field-by-field contract for
    their actual map, not just for the accountant's selected scalar cost.
    All witnesses lift the same single sample used by `reveal`. -/
theorem Measurement.reveal_rosterLeafPrivacy [Domain D] [Metric K] [MetricSpace D K]
    (m : Measurement D K A Id Compact.Sampler) (Q : Type) (x y : ValidInput m.inputDomain)
    (d : Metric.Distance K) (close : MetricSpace.close m.inputDomain m.inputMetric x.val y.val d) :
    RosterLeafPrivacy (m.reveal Q).protocol x y (m.map d) := by
  have both := (m.map d).withPureZCDP_sound _ _ (m.private' x.val y.val d x.property y.property close)
    (m.reveal_probability x) (m.reveal_probability y)
  have directional (rev : Bool) : (renyiOperand (m.map d) rev).Holds
      (m.eval (if rev then y else x).val).law (m.eval (if rev then x else y).val).law := by
    cases rev
    · exact both.1
    · exact both.2
  refine ⟨(m.reveal Q).private' x y d _ close rfl,?_,?_,?_⟩
  · intro rev b e hb he _ strict
    have h := (directional rev).1 b hb
    have eps := decode_epsilon _ _ he
    have nonneg := h.2.1
    rw [eps] at nonneg
    apply revealProtocol_strongDP Q _ (m.reveal_probability) _ _ e b.delta (by exact_mod_cast nonneg) h.2.2.1 strict
    exact h.2.2.2.2 (e : ℝ) eps.le
  · intro rev b hb _ strict
    have h := (directional rev).2.2.1 b hb
    apply revealProtocol_strongMixture Q _ (m.reveal_probability) _ _ b.delta _ _ h strict
    intro u v hu hv hc f
    let exactCurve : RenyiRepresentation := ⟨b.curve,0,none⟩
    have exactH : exactCurve.Holds u v := by simpa [exactCurve,RenyiRepresentation.Holds,WithMixture] using hc
    simpa [exactCurve,RenyiRepresentation.Holds,WithMixture] using exactCurve.push u v hu hv f exactH
  · intro rev b hb _ strict
    have h := (directional rev).2.2.2.1 b hb
    apply revealProtocol_strongMixture Q _ (m.reveal_probability) _ _ b.delta _ _ h.2 strict
    intro u v hu hv hc f
    refine ⟨hc.1,fun a => ⟨ne_top_of_le_ne_top (by simp) (u.push_mass_le_one hu f a),
      ne_top_of_le_ne_top (by simp) (v.push_mass_le_one hv f a)⟩,?_⟩
    intro a ha
    exact (renyiMoment_push u v hu hv f a ha).trans (hc.2.2 a ha)

/-- Two levels of typed concurrent filters over a verified measurement.
    Each parent uses only the child's rounded public map and strong
    certificate; the leaf is sampled independently at each admission. -/
example [Domain D] [Metric K] [MetricSpace D K]
    (m : Measurement D K A Id Compact.Sampler) (d : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ r x y, covers r = true →
      MetricSpace.close m.inputDomain m.inputMetric x y r →
      MetricSpace.close m.inputDomain m.inputMetric x y d)
    (innerBudget outerBudget : Rat × Rat)
    (hi : 0 ≤ innerBudget.1 ∧ 0 ≤ innerBudget.2 ∧ innerBudget.2 < 1)
    (ho : 0 ≤ outerBudget.1 ∧ 0 ≤ outerBudget.2 ∧ outerBudget.2 < 1) :
    ∃ outer : InteractiveMeasurement D K
      (ConcurrentQuery Unit (ConcurrentQuery Unit Unit)) (ConcurrentAnswer (ConcurrentAnswer A)),
      outer.StrongApproxDPCost := by
  let leaf : {m : InteractiveMeasurement D K Unit A // m.StrongApproxDPCost} :=
    ⟨m.reveal Unit,m.reveal_strongApproxDP Unit⟩
  let inner := makeConcurrentApproxDPFamilyFilter m.inputDomain m.inputMetric m.inputCompatible
    d covers hcover (fun (_ : Unit) => leaf) (fun _ => ⟨rfl,rfl⟩) innerBudget hi
  let outer := makeConcurrentApproxDPFamilyFilter m.inputDomain m.inputMetric m.inputCompatible
    d covers hcover (fun (_ : Unit) => inner) (fun _ => ⟨rfl,rfl⟩) outerBudget ho
  exact ⟨outer.val,outer.property⟩

/-- Exercise two levels of finite-grid composition, with the parent
    extracting the inner rounded table instead of its internal budget. -/
example [Domain D] [Metric K] [MetricSpace D K]
    (m : Measurement D K A Id Compact.Sampler) (d : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ r x y, covers r = true →
      MetricSpace.close m.inputDomain m.inputMetric x y r →
      MetricSpace.close m.inputDomain m.inputMetric x y d)
    (orders : Array Numerics.Binary64)
    (caps innerCaps : Vector Rat orders.size) (delta innerDelta : Rat)
    (hd0 : 0 ≤ delta) (hd : delta < 1)
    (hi0 : 0 ≤ innerDelta) (hi : innerDelta < 1)
    (hinit : (RenyiTable.zero orders).fits caps delta = true)
    (hinner : (RenyiTable.zero orders).fits innerCaps innerDelta = true) :
    ∃ outer : InteractiveMeasurement D K
      (ConcurrentQuery Unit (ConcurrentQuery Unit Unit)) (ConcurrentAnswer (ConcurrentAnswer A)),
      outer.StrongRenyiCost orders := by
  let leaf : {m : InteractiveMeasurement D K Unit A // m.StrongRenyiCost orders} :=
    ⟨m.reveal Unit,m.reveal_strongRenyiCost Unit orders⟩
  let inner := makeConcurrentRDPFamilyFilter m.inputDomain m.inputMetric m.inputCompatible
    d covers hcover orders innerCaps innerDelta hi0 hi (fun (_ : Unit) => leaf)
    (fun _ => ⟨rfl,rfl⟩) hinner
  let outer := makeConcurrentRDPFamilyFilter m.inputDomain m.inputMetric m.inputCompatible
    d covers hcover orders caps delta hd0 hd (fun (_ : Unit) => inner)
    (fun _ => ⟨rfl,rfl⟩) hinit
  exact ⟨outer.val,outer.property⟩

/-- A zCDP child can enter a Rényi filter using its actual native cap
    map, with no separately asserted mixture certificate. -/
example [Domain D] [Metric K] [MetricSpace D K]
    (m : Measurement D K A Id Compact.Sampler) (d : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ r x y, covers r = true →
      MetricSpace.close m.inputDomain m.inputMetric x y r →
      MetricSpace.close m.inputDomain m.inputMetric x y d)
    (budget : Rat × Rat) (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size) (delta : Rat)
    (hd0 : 0 ≤ delta) (hd : delta < 1)
    (hinit : (RenyiTable.zero orders).fits caps delta = true) :
    ∃ outer : InteractiveMeasurement D K
      (ConcurrentQuery Unit (ConcurrentQuery Unit Unit)) (ConcurrentAnswer (ConcurrentAnswer A)),
      outer.StrongRenyiCost orders := by
  let leaf : {m : InteractiveMeasurement D K Unit A // m.StrongApproxZCDPCost} :=
    ⟨m.reveal Unit,m.reveal_strongApproxZCDP Unit⟩
  let inner := makeConcurrentZCDPFamilyFilter m.inputDomain m.inputMetric m.inputCompatible
    d covers hcover (fun (_ : Unit) => leaf) (fun _ => ⟨rfl,rfl⟩) budget hb
  have hmap : ∀ r g, inner.val.map r = some g →
      ∃ b : Rat × Rat, g = PrivacyGuarantee.symmetric {zcdp := some ⟨b.1,b.2⟩} := by
    intro r g hg
    change approxZCDPBudgetMap covers budget r = some g at hg
    by_cases h : covers r = true
    · exact ⟨budget,(by simpa [approxZCDPBudgetMap,h] using hg.symm)⟩
    · simp [approxZCDPBudgetMap,h] at hg
  let converted : {m : InteractiveMeasurement D K (ConcurrentQuery Unit Unit) (ConcurrentAnswer A) // m.StrongRenyiCost orders} :=
    ⟨inner.val,inner.val.strongRenyi_of_zcdpMap inner.property hmap orders⟩
  let outer := makeConcurrentRDPFamilyFilter m.inputDomain m.inputMetric m.inputCompatible
    d covers hcover orders caps delta hd0 hd (fun (_ : Unit) => converted)
    (fun _ => ⟨rfl,rfl⟩) hinit
  exact ⟨outer.val,outer.property⟩

end OpenDP
