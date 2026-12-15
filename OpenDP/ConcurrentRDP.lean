module

public import OpenDP.ConcurrentMeasurements

@[expose] public section

open scoped ENNReal

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- A common directional witness for every coordinate of a finite table. -/
def Protocol.StrongRenyiTable (p : Protocol X Q A) (x y : X)
    {orders : Array Numerics.Binary64} (t : RenyiTable orders) : Prop :=
  p.StrongMixture x y t.delta
    (IndexedRenyiBound
      (fun j : {ia : Fin orders.size × Rat // Model.toRat? orders[ia.1] = some ia.2 ∧ 1 < ia.2} =>
        (j.val.2 : ℝ)) (fun _ => false)
      (fun j => ENNReal.ofReal (Real.exp (((j.val.2 : ℝ)-1) *
        Model.toReal t.values[j.val.1.val]))))

/-- The strong certificate concerns the accountant-selected table, not
    independent per-order mixtures or an alternative cheaper curve. -/
def InteractiveMeasurement.StrongRenyiCost [Domain D] [Metric K] [MetricSpace D K]
    (m : InteractiveMeasurement D K Q A) (orders : Array Numerics.Binary64) : Prop :=
  ∀ x y d g t (reverse : Bool),
    MetricSpace.close m.inputDomain m.inputMetric x.val y.val d →
    m.map d = some g →
    (if reverse then g.withPureZCDP.reverse else g.withPureZCDP.forward).mixtureTable orders = some t →
    t.delta < 1 → (∀ i : Fin orders.size, Model.isFinite t.values[i.val] = true) →
    m.protocol.StrongRenyiTable (if reverse then y else x) (if reverse then x else y) t

/-- Reconstruct the public rounded cap using the same good witness. -/
theorem concurrent_accountantCap_strong {orders : Array Numerics.Binary64}
    (caps : Vector Rat orders.size) (delta : Rat)
    (hd0 : 0 ≤ delta) (hd : delta < 1) (hsize : 0 < orders.size)
    (child : I → Protocol X Q A) (x y : X) (fallback : A) (reverse : Bool)
    (guarantee : I → PrivacyGuarantee)
    (hinit : ∀ t, (MultiDPAccountant.exactRDPZero orders).directionTable reverse = some t →
      t.fits caps delta = true)
    (hcost : ∀ i t, (if reverse then (guarantee i).withPureZCDP.reverse
      else (guarantee i).withPureZCDP.forward).mixtureTable orders = some t →
      t.fits caps delta = true → (child i).StrongRenyiTable x y t) :
    (concurrentProtocol child (fun s i => s.addRDPWithin (guarantee i) caps delta)
      (MultiDPAccountant.exactRDPZero orders)).StrongMixture x y delta
      (RenyiCoreHolds (tableCurve orders (renyiCapTable orders caps).values)) := by
  have h := concurrent_optionalAccountantRenyiFilter caps delta hd0 hd hsize child x y
    fallback reverse guarantee hinit hcost
  have hn (i : Fin orders.size) : 0 ≤ caps[i.val] := by
    let t : RenyiTable orders := ⟨Vector.ofFn (fun _ => Model.posZero FloatFormat.binary64),0⟩
    have ht : (MultiDPAccountant.exactRDPZero orders).directionTable reverse = some t := by
      cases reverse <;> rfl
    have hc := (t.fits_mixture_coordinate caps delta (hinit t ht) i).2.2.2
    simp [t,Model.toReal_posZero] at hc
    exact_mod_cast hc
  refine Protocol.StrongMixture.imp _ x y delta _ _ h ?_
  intro u v hu hv hm
  have hc := renyiCapTable_sound orders caps u v hu hv hn (fun i a ha ha1 =>
    by simpa [IndexedRenyiBound] using hm ⟨(i,a),ha,ha1⟩)
  simpa [RenyiTable.Holds,RenyiTable.representation,RenyiRepresentation.Holds,
    renyiCapTable,WithMixture] using hc

/-- A cap certificate is available at exactly its declared grid. The
    exact and approximate selection branches yield the same table. -/
theorem renyiCapTable_mixtureTable (orders : Array Numerics.Binary64)
    (caps : Vector Rat orders.size) (delta : Rat) (reverse : Bool) :
    let t := { renyiCapTable orders caps with delta := delta }
    let g := PrivacyGuarantee.symmetric {renyi := some t.representation}
    (if reverse then g.withPureZCDP.reverse else g.withPureZCDP.forward).mixtureTable orders = some t := by
  dsimp only
  by_cases hd : delta = 0
  all_goals
    cases reverse <;> simp [PrivacyGuarantee.symmetric,PrivacyGuarantee.withPureZCDP,
      DirectionalGuarantee.pureBound,DirectionalGuarantee.mixtureTable,
      DirectionalGuarantee.compositionRenyi,DirectionalGuarantee.exactRenyi,
      DirectionalGuarantee.zCDPBound,intersectOptionalRenyi,RenyiRepresentation.tabulate,
      RenyiTable.representation,tableCurve,hd,renyiCapTable]

section
variable [Domain D] [Metric K] [MetricSpace D K]

/-- A typed finite-grid filter with directional accounting. The proof
    uses the same atomic admission rule as the executable accountant. -/
noncomputable def makeConcurrentRDPPrivacyFilter (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size) (delta : Rat)
    (hd0 : 0 ≤ delta) (hd : delta < 1) (hsize : 0 < orders.size)
    (child : I → Protocol (ValidInput domain) Q A) (fallback : A)
    (guarantee : I → PrivacyGuarantee)
    (hinit : ∀ reverse t, (MultiDPAccountant.exactRDPZero orders).directionTable reverse = some t →
      t.fits caps delta = true)
    (hcost : ∀ (x y : ValidInput domain), MetricSpace.close domain metric x.val y.val dIn →
      ∀ i t (reverse : Bool), (if reverse then (guarantee i).withPureZCDP.reverse
        else (guarantee i).withPureZCDP.forward).mixtureTable orders = some t →
      t.fits caps delta = true →
      (child i).StrongRenyiTable (if reverse then y else x) (if reverse then x else y) t) :
    InteractiveMeasurement D K (ConcurrentQuery I Q) (ConcurrentAnswer A) where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  protocol := concurrentProtocol child (fun s i => s.addRDPWithin (guarantee i) caps delta)
    (MultiDPAccountant.exactRDPZero orders)
  map := fun d => exactRDPFilterMap orders caps covers d delta
  private' x y d g hxy hg := by
    by_cases hcov : covers d = true
    · let t := { renyiCapTable orders caps with delta := delta }
      have he : PrivacyGuarantee.symmetric {renyi := some t.representation} = g := by
        simpa [exactRDPFilterMap,hcov,t] using hg
      subst g
      have hh := hcost x y (hcover d x.val y.val hcov hxy)
      have hf := concurrent_accountantCap_strong caps delta hd0 hd hsize child x y fallback false
        guarantee (hinit false) (fun i t ht hfit => hh i t false ht hfit)
      have hr := concurrent_accountantCap_strong caps delta hd0 hd hsize child y x fallback true
        guarantee (hinit true) (fun i t ht hfit => hh i t true ht hfit)
      intro analyst n
      have hF := Protocol.StrongMixture.view _ x y delta _ hf analyst n
      have hR := Protocol.StrongMixture.view _ y x delta _ hr analyst n
      simpa [PrivacyGuarantee.Holds,PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,
        OptionalHolds,RenyiTable.representation,RenyiRepresentation.Holds,t] using And.intro hF hR
    · simp [exactRDPFilterMap,hcov] at hg

/-- The reported finite-grid cap is itself a strong accountant
    certificate. A parent can use the rounded table without access to the
    child's original budget or internal accounting state. -/
theorem makeConcurrentRDPPrivacyFilter_strong (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size) (delta : Rat)
    (hd0 : 0 ≤ delta) (hd : delta < 1) (hsize : 0 < orders.size)
    (child : I → Protocol (ValidInput domain) Q A) (fallback : A)
    (guarantee : I → PrivacyGuarantee)
    (hinit : ∀ reverse t, (MultiDPAccountant.exactRDPZero orders).directionTable reverse = some t →
      t.fits caps delta = true)
    (hcost : ∀ (x y : ValidInput domain), MetricSpace.close domain metric x.val y.val dIn →
      ∀ i t (reverse : Bool), (if reverse then (guarantee i).withPureZCDP.reverse
        else (guarantee i).withPureZCDP.forward).mixtureTable orders = some t →
      t.fits caps delta = true →
      (child i).StrongRenyiTable (if reverse then y else x) (if reverse then x else y) t) :
    (makeConcurrentRDPPrivacyFilter domain metric hc dIn covers hcover orders caps delta
      hd0 hd hsize child fallback guarantee hinit hcost).StrongRenyiCost orders := by
  intro x y d g t reverse hxy hg ht _ hfinite
  change exactRDPFilterMap orders caps covers d delta = some g at hg
  by_cases hcov : covers d = true
  · let cap := { renyiCapTable orders caps with delta := delta }
    have he : PrivacyGuarantee.symmetric {renyi := some cap.representation} = g := by
      simpa [exactRDPFilterMap,hcov,cap] using hg
    subst g
    have heq : cap = t := Option.some.inj ((renyiCapTable_mixtureTable orders caps delta reverse).symm.trans ht)
    subst t
    have hh := hcost x y (hcover d x.val y.val hcov hxy)
    have h := concurrent_accountantCap_strong caps delta hd0 hd hsize child
      (if reverse then y else x) (if reverse then x else y) fallback reverse
      guarantee (hinit reverse) (fun i t ht hfit => hh i t reverse ht hfit)
    refine Protocol.StrongMixture.imp _ _ _ delta _ _ h ?_
    intro u v _ _ hcore j
    have hm := hcore.2 orders cap.values (by simp [tableCurve,cap]) j.val.1 j.val.2
      j.property.1 j.property.2
    simpa using hm.2.2 _ (Model.toEReal_eq_coe_toReal_of_isFinite _ (hfinite j.val.1)).le
  · simp [exactRDPFilterMap,hcov] at hg

/-- Compose typed children using only their public privacy maps. An absent
    map is represented by the empty guarantee, which has no RDP table. -/
noncomputable def makeConcurrentRDPFamilyFilter (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size) (delta : Rat)
    (hd0 : 0 ≤ delta) (hd : delta < 1) (hsize : 0 < orders.size)
    (family : I → InteractiveMeasurement D K Q A)
    (hspace : ∀ i, (family i).inputDomain = domain ∧ (family i).inputMetric = metric)
    (hstrong : ∀ i, (family i).StrongRenyiCost orders) (fallback : A)
    (hinit : ∀ reverse t, (MultiDPAccountant.exactRDPZero orders).directionTable reverse = some t →
      t.fits caps delta = true) :
    InteractiveMeasurement D K (ConcurrentQuery I Q) (ConcurrentAnswer A) :=
  makeConcurrentRDPPrivacyFilter domain metric hc dIn covers hcover orders caps delta hd0 hd hsize
    (fun i => (family i).protocolOn domain (hspace i).1) fallback
    (fun i => ((family i).map dIn).getD (PrivacyGuarantee.symmetric {})) hinit
    (by
      intro x y hxy i t reverse ht hfit
      let m := family i
      have hdom : m.inputDomain = domain := (hspace i).1
      have hmet : m.inputMetric = metric := (hspace i).2
      have hcert := hstrong i
      change (if reverse then ((m.map dIn).getD (PrivacyGuarantee.symmetric {})).withPureZCDP.reverse
        else ((m.map dIn).getD (PrivacyGuarantee.symmetric {})).withPureZCDP.forward).mixtureTable orders = some t at ht
      change (m.protocolOn domain hdom).StrongRenyiTable
        (if reverse then y else x) (if reverse then x else y) t
      cases hg : m.map dIn with
      | none =>
        cases reverse <;> simp [hg,PrivacyGuarantee.symmetric,PrivacyGuarantee.withPureZCDP,
          DirectionalGuarantee.pureBound,DirectionalGuarantee.mixtureTable,
          DirectionalGuarantee.compositionRenyi,DirectionalGuarantee.exactRenyi,
          DirectionalGuarantee.zCDPBound,intersectOptionalRenyi] at ht
      | some g =>
        have htable : (if reverse then g.withPureZCDP.reverse else g.withPureZCDP.forward).mixtureTable orders = some t := by
          simpa [hg] using ht
        have hdelta := ((t.fits_mixture_coordinate caps delta hfit ⟨0,hsize⟩).1.2).trans_lt hd
        have hfinite (j : Fin orders.size) := (t.fits_mixture_coordinate caps delta hfit j).2.1
        subst domain
        subst metric
        exact hcert x y dIn g t reverse hxy hg htable hdelta hfinite)

theorem makeConcurrentRDPFamilyFilter_strong (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size) (delta : Rat)
    (hd0 : 0 ≤ delta) (hd : delta < 1) (hsize : 0 < orders.size)
    (family : I → InteractiveMeasurement D K Q A)
    (hspace : ∀ i, (family i).inputDomain = domain ∧ (family i).inputMetric = metric)
    (hstrong : ∀ i, (family i).StrongRenyiCost orders) (fallback : A)
    (hinit : ∀ reverse t, (MultiDPAccountant.exactRDPZero orders).directionTable reverse = some t →
      t.fits caps delta = true) :
    (makeConcurrentRDPFamilyFilter domain metric hc dIn covers hcover orders caps delta hd0 hd hsize
      family hspace hstrong fallback hinit).StrongRenyiCost orders := by
  unfold makeConcurrentRDPFamilyFilter
  exact makeConcurrentRDPPrivacyFilter_strong domain metric hc dIn covers hcover
    orders caps delta hd0 hd hsize _ _ _ _ _

end

end OpenDP
