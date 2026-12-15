module

public import OpenDP.ConcurrentMeasurements

@[expose] public section

open scoped ENNReal

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- The accountant's selected table for a zCDP-only cap uses the same
    curve and slack, whether the cap is exact or approximate. -/
theorem zcdpCap_mixtureTable (b : Rat × Rat) (orders : Array Numerics.Binary64)
    (reverse : Bool) :
    let g := PrivacyGuarantee.symmetric {zcdp := some ⟨b.1,b.2⟩}
    (if reverse then g.withPureZCDP.reverse else g.withPureZCDP.forward).mixtureTable orders =
      (⟨linearRenyi 0 b.1,b.2,none⟩ : RenyiRepresentation).tabulate orders := by
  dsimp only
  by_cases hd : b.2 = 0
  all_goals
    cases reverse <;> simp [PrivacyGuarantee.symmetric,PrivacyGuarantee.withPureZCDP,
      DirectionalGuarantee.pureBound,DirectionalGuarantee.mixtureTable,
      DirectionalGuarantee.compositionRenyi,DirectionalGuarantee.exactRenyi,
      DirectionalGuarantee.zCDPBound,intersectOptionalRenyi,hd]

/-- Tabulation of the linear zCDP curve preserves the original good
    protocols at every selected order simultaneously. -/
theorem Protocol.strongZCDP_table (p : Protocol X Q A) (x y : X)
    (b : Rat × Rat) (orders : Array Numerics.Binary64) (t : RenyiTable orders)
    (ht : (⟨linearRenyi 0 b.1,b.2,none⟩ : RenyiRepresentation).tabulate orders = some t)
    (hf : ∀ i : Fin orders.size, Model.isFinite t.values[i.val] = true)
    (h : p.StrongMixture x y b.2 (ZCDP.Holds b.1)) :
    p.StrongRenyiTable x y t := by
  unfold RenyiRepresentation.tabulate at ht
  cases hv : linearRenyi 0 b.1 orders with
  | none => simp [hv] at ht
  | some vs =>
    have he : (⟨vs,b.2⟩ : RenyiTable orders) = t := by simpa [hv] using ht
    subst t
    refine Protocol.StrongMixture.imp _ x y _ _ _ h ?_
    intro u v hu hv' hz
    have hc : RenyiCoreHolds (linearRenyi 0 b.1) u v := by
      apply linearRenyi_sound u v 0 b.1 le_rfl hz.1 hz.2.1
      intro a ha
      simp only [Rat.cast_zero,zero_add]
      rw [show (a-1)*((b.1 : ℝ)*a) = (b.1 : ℝ)*a*(a-1) by ring]
      exact hz.2.2 a ha
    intro j
    have hm := hc.2 orders vs hv j.val.1 j.val.2 j.property.1 j.property.2
    simpa using hm.2.2 _ (Model.toEReal_eq_coe_toReal_of_isFinite _ (hf j.val.1)).le

/-- A strong zCDP-only map is a strong Rényi map on any grid. Other
    representations may select different witnesses and are not covered
    by this conversion. -/
theorem InteractiveMeasurement.strongRenyi_of_zcdpMap [Domain D] [Metric K] [MetricSpace D K]
    (m : InteractiveMeasurement D K Q A) (hs : m.StrongApproxZCDPCost)
    (hmap : ∀ d g, m.map d = some g →
      ∃ b : Rat × Rat, g = PrivacyGuarantee.symmetric {zcdp := some ⟨b.1,b.2⟩})
    (orders : Array Numerics.Binary64) : m.StrongRenyiCost orders := by
  intro x y d g t reverse hxy hg ht hd hf
  obtain ⟨b,rfl⟩ := hmap d g hg
  have hb : (⟨linearRenyi 0 b.1,b.2,none⟩ : RenyiRepresentation).tabulate orders = some t :=
    (zcdpCap_mixtureTable b orders reverse).symm.trans ht
  have hdelta : t.delta = b.2 := by
    unfold RenyiRepresentation.tabulate at hb
    cases hv : linearRenyi 0 b.1 orders with
    | none => simp [hv] at hb
    | some vs =>
      have he : (⟨vs,b.2⟩ : RenyiTable orders) = t := by simpa [hv] using hb
      exact (congrArg RenyiTable.delta he).symm
  have hc : (PrivacyGuarantee.symmetric {zcdp := some ⟨b.1,b.2⟩}).approxZCDPCost =
      some ⟨b.1,b.2⟩ := by
    simp [PrivacyGuarantee.approxZCDPCost,PrivacyGuarantee.withPureZCDP,
      DirectionalGuarantee.pureBound,PrivacyGuarantee.symmetric]
  have h := hs x y d _ _ hxy hg hc (hdelta ▸ hd)
  cases reverse
  · exact m.protocol.strongZCDP_table x y b orders t hb hf h.1
  · exact m.protocol.strongZCDP_table y x b orders t hb hf h.2

/-- Reconstruct the public rounded cap using the same good witness. -/
theorem concurrent_accountantCap_strong {orders : Array Numerics.Binary64}
    (caps : Vector Rat orders.size) (delta : Rat)
    (hd0 : 0 ≤ delta) (hd : delta < 1)
    (child : I → Protocol X Q A) (x y : X) (reverse : Bool)
    (guarantee : I → PrivacyGuarantee)
    (hinit : (RenyiTable.zero orders).fits caps delta = true)
    (hcost : ∀ i t, (if reverse then (guarantee i).withPureZCDP.reverse
      else (guarantee i).withPureZCDP.forward).mixtureTable orders = some t →
      t.fits caps delta = true → (child i).StrongRenyiTable x y t) :
    (concurrentProtocol child (fun s i => s.addRDPWithin (guarantee i) caps delta)
      (RDPFilterState.zero orders)).StrongMixture x y delta
      (RenyiCoreHolds (tableCurve orders (renyiCapTable orders caps).values)) := by
  have h := concurrent_optionalAccountantRenyiFilter caps delta hd0 hd child x y
    reverse guarantee hinit hcost
  have hn (i : Fin orders.size) : 0 ≤ caps[i.val] :=
    RenyiTable.zero_caps_nonneg caps delta hinit i
  refine Protocol.StrongMixture.imp _ x y delta _ _ h ?_
  intro u v hu hv hm
  have hc := renyiCapTable_sound orders caps u v hu hv hn (fun i a ha ha1 =>
    by simpa [GridRenyiBound,IndexedRenyiBound] using hm ⟨(i,a),ha,ha1⟩)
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
    (hd0 : 0 ≤ delta) (hd : delta < 1)
    (child : I → Protocol (ValidInput domain) Q A)
    (guarantee : I → PrivacyGuarantee)
    (hinit : (RenyiTable.zero orders).fits caps delta = true)
    (hcost : ∀ (x y : ValidInput domain), MetricSpace.close domain metric x.val y.val dIn →
      ∀ i t (reverse : Bool), (if reverse then (guarantee i).withPureZCDP.reverse
        else (guarantee i).withPureZCDP.forward).mixtureTable orders = some t →
      t.fits caps delta = true →
      (child i).StrongRenyiTable (if reverse then y else x) (if reverse then x else y) t) :
    {m : InteractiveMeasurement D K (ConcurrentQuery I Q) (ConcurrentAnswer A) //
      m.StrongRenyiCost orders} := by
  let t := { renyiCapTable orders caps with delta := delta }
  let m := InteractiveMeasurement.atRadius domain metric hc dIn covers hcover
    (concurrentProtocol child (fun s i => s.addRDPWithin (guarantee i) caps delta)
      (RDPFilterState.zero orders))
    (.symmetric {renyi := some t.representation})
    (fun d => exactRDPFilterMap orders caps covers d delta) (fun _ => rfl) (by
      intro x y hxy
      have hh := hcost x y hxy
      have hf := concurrent_accountantCap_strong caps delta hd0 hd child x y false
        guarantee hinit (fun i t ht hfit => hh i t false ht hfit)
      have hr := concurrent_accountantCap_strong caps delta hd0 hd child y x true
        guarantee hinit (fun i t ht hfit => hh i t true ht hfit)
      intro analyst n
      have hF := Protocol.StrongMixture.view _ x y delta _ hf analyst n
      have hR := Protocol.StrongMixture.view _ y x delta _ hr analyst n
      simpa [PrivacyGuarantee.Holds,PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,
        OptionalHolds,RenyiTable.representation,RenyiRepresentation.Holds,t] using And.intro hF hR)
  refine ⟨m, ?_⟩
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
    have h := concurrent_accountantCap_strong caps delta hd0 hd child
      (if reverse then y else x) (if reverse then x else y) reverse
      guarantee hinit (fun i t ht hfit => hh i t reverse ht hfit)
    refine Protocol.StrongMixture.imp _ _ _ delta _ _ h ?_
    exact fun u v _ _ hcore => cap.core_gridBound u v hcore hfinite
  · simp [exactRDPFilterMap,hcov] at hg

/-- Compose typed children using only their public privacy maps. An absent
    map is represented by the empty guarantee, which has no RDP table. -/
noncomputable def makeConcurrentRDPFamilyFilter (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size) (delta : Rat)
    (hd0 : 0 ≤ delta) (hd : delta < 1)
    (family : I → {m : InteractiveMeasurement D K Q A // m.StrongRenyiCost orders})
    (hspace : ∀ i, (family i).val.inputDomain = domain ∧ (family i).val.inputMetric = metric)

    (hinit : (RenyiTable.zero orders).fits caps delta = true) :
    {m : InteractiveMeasurement D K (ConcurrentQuery I Q) (ConcurrentAnswer A) //
      m.StrongRenyiCost orders} :=
  makeConcurrentRDPPrivacyFilter domain metric hc dIn covers hcover orders caps delta hd0 hd
    (fun i => (family i).val.protocolOn domain (hspace i).1)
    (fun i => ((family i).val.map dIn).getD (PrivacyGuarantee.symmetric {})) hinit
    (by
      intro x y hxy i t reverse ht hfit
      let m := (family i).val
      have hdom : m.inputDomain = domain := (hspace i).1
      have hmet : m.inputMetric = metric := (hspace i).2
      have hcert := (family i).property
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
        have hdelta := (t.fits_slack caps delta hfit).2.trans_lt hd
        have hfinite (j : Fin orders.size) := (t.fits_mixture_coordinate caps delta hfit j).2.1
        subst domain
        subst metric
        exact hcert x y dIn g t reverse hxy hg htable hdelta hfinite)

end

end OpenDP
