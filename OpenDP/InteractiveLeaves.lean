module

public import OpenDP.ConcurrentRDP

@[expose] public section

open scoped ENNReal

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange
open Compact (Sampler)

set_option warningAsError true

theorem VerifiedMeasurement.reveal_probability [Domain D] [Metric K] [MetricSpace D K]
    (m : VerifiedMeasurement D K A) (x : ValidInput m.inputDomain) :
    Law.IsProbability (m.eval x.val).law := m.normalized x.val x.property

/-- Sample a verified measurement once. Every query returns the same
    sample, so arbitrary adaptive interaction is public postprocessing. -/
noncomputable def VerifiedMeasurement.reveal [Domain D] [Metric K] [MetricSpace D K]
    (m : VerifiedMeasurement D K A) (Q : Type) : InteractiveMeasurement D K Q A where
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

/-- Noninteractive approximate DP has a mechanism-level mixture
    decomposition, without increasing the declared slack. -/
theorem VerifiedMeasurement.reveal_strongApproxDP [Domain D] [Metric K] [MetricSpace D K]
    (m : VerifiedMeasurement D K A) (Q : Type) :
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

/-- A finite table's one-shot mixture witness covers every grid
    coordinate simultaneously, rather than choosing witnesses per order. -/
theorem RenyiTable.indexedMixture {orders : Array Numerics.Binary64}
    (t : RenyiTable orders) (p q : Law A) (h : t.Holds p q)
    (hf : ∀ i : Fin orders.size, Model.isFinite t.values[i.val] = true) :
    WithMixture t.delta p q (IndexedRenyiBound
      (fun j : {ia : Fin orders.size × Rat // Model.toRat? orders[ia.1] = some ia.2 ∧ 1 < ia.2} =>
        (j.val.2 : ℝ)) (fun _ => false)
      (fun j => ENNReal.ofReal (Real.exp (((j.val.2 : ℝ)-1) *
        Model.toReal t.values[j.val.1.val])))) := by
  change WithMixture t.delta p q (RenyiCoreHolds (tableCurve orders t.values)) at h
  apply WithMixture.imp _ _ _ _ _ h
  intro u v hc j
  have hm := hc.2 orders t.values (by simp [tableCurve]) j.val.1 j.val.2
    j.property.1 j.property.2
  simpa using hm.2.2 _ (Model.toEReal_eq_coe_toReal_of_isFinite _ (hf j.val.1)).le

/-- The actual accountant's selected directional table, including any
    certified pure-DP conversion, determines the lifted child's cost. -/
theorem VerifiedMeasurement.reveal_strongRenyi [Domain D] [Metric K] [MetricSpace D K]
    (m : VerifiedMeasurement D K A) (Q : Type)
    (x y : ValidInput m.inputDomain) (d : Metric.Distance K)
    (hxy : MetricSpace.close m.inputDomain m.inputMetric x.val y.val d)
    (orders : Array Numerics.Binary64) (t : RenyiTable orders) (reverse : Bool)
    (ht : (if reverse then (m.map d).withPureZCDP.reverse
      else (m.map d).withPureZCDP.forward).mixtureTable orders = some t)
    (hd : t.delta < 1)
    (hf : ∀ i : Fin orders.size, Model.isFinite t.values[i.val] = true) :
    (m.reveal Q).protocol.StrongMixture (if reverse then y else x) (if reverse then x else y) t.delta
      (IndexedRenyiBound
        (fun j : {ia : Fin orders.size × Rat // Model.toRat? orders[ia.1] = some ia.2 ∧ 1 < ia.2} =>
          (j.val.2 : ℝ)) (fun _ => false)
        (fun j => ENNReal.ofReal (Real.exp (((j.val.2 : ℝ)-1) *
          Model.toReal t.values[j.val.1.val])))) := by
  have hp := m.normalized x.val x.property
  have hq := m.normalized y.val y.property
  have h := (m.map d).withPureZCDP_sound _ _
    (m.private' x.val y.val d x.property y.property hxy) hp hq
  let J := {ia : Fin orders.size × Rat // Model.toRat? orders[ia.1] = some ia.2 ∧ 1 < ia.2}
  have ha (j : J) : (1 : ℝ) < (j.val.2 : ℝ) := by exact_mod_cast j.property.2
  have htable : t.Holds (m.eval (if reverse then y else x).val).law
      (m.eval (if reverse then x else y).val).law := by
    cases reverse
    · exact DirectionalGuarantee.mixtureTable_sound _ orders _ _ h.1 hp hq t ht
    · exact DirectionalGuarantee.mixtureTable_sound _ orders _ _ h.2 hq hp t ht
  exact revealProtocol_strongRenyi Q _ (m.reveal_probability)
    _ _ t.delta _ _ _ ha (t.indexedMixture _ _ htable hf) hd

/-- The same one-shot release supports every concentrated-DP order
    with one common witness per direction. -/
theorem VerifiedMeasurement.reveal_strongApproxZCDP [Domain D] [Metric K] [MetricSpace D K]
    (m : VerifiedMeasurement D K A) (Q : Type) :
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

/-- Two levels of typed concurrent filters over a verified measurement.
    Each parent uses only the child's rounded public map and strong
    certificate; the leaf is sampled independently at each admission. -/
example [Domain D] [Metric K] [MetricSpace D K]
    (m : VerifiedMeasurement D K A) (d : Metric.Distance K) (fallback : A)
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
  let leaf := m.reveal Unit
  let inner := makeConcurrentApproxDPFamilyFilter m.inputDomain m.inputMetric
    m.inputCompatible d covers hcover (fun (_ : Unit) => leaf)
    (fun _ => ⟨rfl,rfl⟩) (fun _ => m.reveal_strongApproxDP Unit) fallback innerBudget hi
  have hs : inner.StrongApproxDPCost :=
    makeConcurrentApproxDPFamilyFilter_strong m.inputDomain m.inputMetric
      m.inputCompatible d covers hcover (fun (_ : Unit) => leaf)
      (fun _ => ⟨rfl,rfl⟩) (fun _ => m.reveal_strongApproxDP Unit) fallback innerBudget hi
  exact ⟨makeConcurrentApproxDPFamilyFilter m.inputDomain m.inputMetric m.inputCompatible
    d covers hcover (fun (_ : Unit) => inner) (fun _ => ⟨rfl,rfl⟩)
    (fun _ => hs) none outerBudget ho,
    makeConcurrentApproxDPFamilyFilter_strong m.inputDomain m.inputMetric m.inputCompatible
      d covers hcover (fun (_ : Unit) => inner) (fun _ => ⟨rfl,rfl⟩)
      (fun _ => hs) none outerBudget ho⟩

/-- Every finite accountant-selected table on a verified one-shot
    measurement can be used directly by a typed concurrent RDP parent. -/
theorem VerifiedMeasurement.reveal_strongRenyiCost [Domain D] [Metric K] [MetricSpace D K]
    (m : VerifiedMeasurement D K A) (Q : Type) (orders : Array Numerics.Binary64) :
    (m.reveal Q).StrongRenyiCost orders := by
  intro x y d g t reverse hxy hg ht hd hf
  change some (m.map d) = some g at hg
  have he : m.map d = g := Option.some.inj hg
  subst g
  exact m.reveal_strongRenyi Q x y d hxy orders t reverse ht hd hf

/-- Exercise two levels of finite-grid composition, with the parent
    extracting the inner rounded table instead of its internal budget. -/
example [Domain D] [Metric K] [MetricSpace D K]
    (m : VerifiedMeasurement D K A) (d : Metric.Distance K) (fallback : A)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ r x y, covers r = true →
      MetricSpace.close m.inputDomain m.inputMetric x y r →
      MetricSpace.close m.inputDomain m.inputMetric x y d)
    (orders : Array Numerics.Binary64) (hsize : 0 < orders.size)
    (caps innerCaps : Vector Rat orders.size) (delta innerDelta : Rat)
    (hd0 : 0 ≤ delta) (hd : delta < 1)
    (hi0 : 0 ≤ innerDelta) (hi : innerDelta < 1)
    (hinit : ∀ reverse t, (MultiDPAccountant.exactRDPZero orders).directionTable reverse = some t →
      t.fits caps delta = true)
    (hinner : ∀ reverse t, (MultiDPAccountant.exactRDPZero orders).directionTable reverse = some t →
      t.fits innerCaps innerDelta = true) :
    ∃ outer : InteractiveMeasurement D K
      (ConcurrentQuery Unit (ConcurrentQuery Unit Unit)) (ConcurrentAnswer (ConcurrentAnswer A)),
      outer.StrongRenyiCost orders := by
  let leaf := m.reveal Unit
  let inner := makeConcurrentRDPFamilyFilter m.inputDomain m.inputMetric m.inputCompatible
    d covers hcover orders innerCaps innerDelta hi0 hi hsize (fun (_ : Unit) => leaf)
    (fun _ => ⟨rfl,rfl⟩) (fun _ => m.reveal_strongRenyiCost Unit orders) fallback hinner
  have hs : inner.StrongRenyiCost orders :=
    makeConcurrentRDPFamilyFilter_strong m.inputDomain m.inputMetric m.inputCompatible
      d covers hcover orders innerCaps innerDelta hi0 hi hsize (fun (_ : Unit) => leaf)
      (fun _ => ⟨rfl,rfl⟩) (fun _ => m.reveal_strongRenyiCost Unit orders) fallback hinner
  exact ⟨makeConcurrentRDPFamilyFilter m.inputDomain m.inputMetric m.inputCompatible
    d covers hcover orders caps delta hd0 hd hsize (fun (_ : Unit) => inner)
    (fun _ => ⟨rfl,rfl⟩) (fun _ => hs) none hinit,
    makeConcurrentRDPFamilyFilter_strong m.inputDomain m.inputMetric m.inputCompatible
      d covers hcover orders caps delta hd0 hd hsize (fun (_ : Unit) => inner)
      (fun _ => ⟨rfl,rfl⟩) (fun _ => hs) none hinit⟩

end OpenDP
