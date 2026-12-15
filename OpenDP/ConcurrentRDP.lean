module

public import OpenDP.ConcurrentMeasurements

@[expose] public section

open scoped ENNReal

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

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

/-- Fixed scalar Rényi slots use the same directional table witness as
    a finite-grid filter. Only children that can actually be admitted
    require a witness. Unused slot capacity is discarded. -/
theorem concurrent_fixedRenyi_strong (order : Numerics.Binary64)
    (child : I → Protocol X Q A) (x y : X) (reverse : Bool)
    (guarantee : I → PrivacyGuarantee) (slots : List (Rat × Rat))
    (hv : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (hcost : ∀ i t, (if reverse then (guarantee i).withPureZCDP.reverse
      else (guarantee i).withPureZCDP.forward).mixtureTable #[order] = some t →
      t.delta < 1 → (∀ j : Fin (#[order] : Array Numerics.Binary64).size,
        Model.isFinite t.values[j.val] = true) →
      (child i).StrongRenyiTable x y t) :
    (concurrentProtocol child
      (fixedSlotCharge (fun b i => fixedApproxRenyiAllows order b (guarantee i))) slots).StrongMixture
      x y (scalarMixtureTotal slots).2
      (RenyiCoreHolds (tableCurve #[order]
        (renyiCapTable #[order] ⟨#[(scalarMixtureTotal slots).1],rfl⟩).values)) := by
  let orders := #[order]
  let J := RenyiGridIndex orders
  let table (i : I) := (if reverse then (guarantee i).withPureZCDP.reverse
    else (guarantee i).withPureZCDP.forward).mixtureTable orders
  let cost (i : I) := (table i).getD (RenyiTable.zero orders)
  let admit := fixedSlotCharge (fun b i => fixedApproxRenyiAllows order b (guarantee i))
  let valid (r : List (Rat × Rat)) := ∀ b ∈ r, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1
  have bounds (r : List (Rat × Rat)) (hr : valid r) :=
    scalarMixtureTotal_valid r (fun b hb => ⟨(hr b hb).1,(hr b hb).2.1,(hr b hb).2.2.le⟩)
  have hD (r : List (Rat × Rat)) (hr : valid r) : (scalarMixtureTotal r).2 < 1 := by
    induction r with
    | nil => decide
    | cons b rest ih =>
      have hb := hr b (by simp)
      have ht := ih (fun c hc => hr c (by simp [hc]))
      change productSlack b.2 (scalarMixtureTotal rest).2 < 1
      unfold productSlack
      nlinarith [mul_pos (sub_pos.mpr hb.2.2) (sub_pos.mpr ht)]
  have h := concurrent_strongRenyi child x y (fun j : J => (j.val.2 : ℝ))
    (fun _ => false) (fun j => j.order_gt_one)
    (fun i j => ENNReal.ofReal (Real.exp (((j.val.2 : ℝ)-1)*Model.toReal (cost i).values[j.val.1.val])))
    (fun r j => ENNReal.ofReal (Real.exp (((j.val.2 : ℝ)-1)*((scalarMixtureTotal r).1 : ℝ))))
    (fun i => (cost i).delta) (fun r => 1-slack (scalarMixtureTotal r).2)
    admit slots valid _ (bounds slots hv).2.1 (hD slots hv) hv le_rfl
    (fun _ _ => tsub_le_self) (fun r hr j => by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
        (mul_nonneg (sub_nonneg.mpr j.order_gt_one.le) (by exact_mod_cast (bounds r hr).1))))
    (by
      intro r i next hr ha
      obtain ⟨b,rfl,hb⟩ := fixedSlotCharge_sound _ r next i ha
      obtain ⟨t,ht,hfit⟩ := fixedApproxRenyiAllows_step order b (guarantee i) hb reverse
      have hc : cost i = t := by simp [cost,table,orders,ht]
      have hn : valid next := fun c hmem => hr c (by simp [hmem])
      have hd := t.fits_slack _ _ hfit
      refine ⟨hn,?_,?_⟩
      · rw [hc]
        apply scalarCharge_weight_le (scalarMixtureTotal (b::next)) (0,t.delta)
          (scalarMixtureTotal next) ⟨hd.1,hd.2.trans (hr b (by simp)).2.2.le⟩
          (bounds next hn).2
        change productSlack t.delta (scalarMixtureTotal next).2 ≤ productSlack b.2 (scalarMixtureTotal next).2
        unfold productSlack
        nlinarith [mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr (bounds next hn).2.2)]
      · intro j
        rw [hc,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
        have hj := (t.fits_mixture_coordinate _ _ hfit j.val.1).2.2.2
        have hcap : (⟨#[b.1],rfl⟩ : Vector Rat 1)[j.val.1.val] = b.1 := by
          simp
        rw [hcap] at hj
        have hs : ((scalarMixtureTotal (b::next)).1 : ℝ) =
            (b.1 : ℝ) + ((scalarMixtureTotal next).1 : ℝ) := by simp [scalarMixtureTotal]
        rw [hs, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr j.order_gt_one.le)) le_rfl)
    (by
      rintro i ⟨r,next,ha⟩
      obtain ⟨b,_,hb⟩ := fixedSlotCharge_sound _ r next i ha
      obtain ⟨t,ht,hfit⟩ := fixedApproxRenyiAllows_step order b (guarantee i) hb reverse
      have hc : cost i = t := by simp [cost,table,orders,ht]
      have hd : b.2 < 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hb).1
      rw [hc]
      exact hcost i t ht ((t.fits_slack _ _ hfit).2.trans_lt hd)
        (fun j => (t.fits_mixture_coordinate _ _ hfit j).2.1))
  refine Protocol.StrongMixture.imp _ x y _ _ _ h ?_
  intro u v hu hv' hm
  have hc := renyiCapTable_sound orders ⟨#[(scalarMixtureTotal slots).1],rfl⟩ u v hu hv'
    (fun j => by
      simpa using (bounds slots hv).1)
    (fun j a ha ha1 => by
      have hj := hm ⟨(j,a),ha,ha1⟩
      simpa using hj)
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

/-- Certify a protocol whose directional witnesses bound the public cap. -/
noncomputable def certifyRenyiProtocol (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size) (delta : Rat)
    (p : Protocol (ValidInput domain) Q A)
    (hstrong : ∀ x y : ValidInput domain, MetricSpace.close domain metric x.val y.val dIn →
      ∀ reverse : Bool, p.StrongMixture
        (if reverse then y else x) (if reverse then x else y) delta
        (RenyiCoreHolds (tableCurve orders (renyiCapTable orders caps).values))) :
    {m : InteractiveMeasurement D K Q A // m.StrongRenyiCost orders} := by
  let t := { renyiCapTable orders caps with delta := delta }
  let m := InteractiveMeasurement.atRadius domain metric hc dIn covers hcover
    p
    (.symmetric {renyi := some t.representation})
    (fun d => exactRDPFilterMap orders caps covers d delta) (fun _ => rfl) (by
      intro x y hxy
      have hf := hstrong x y hxy false
      have hr := hstrong x y hxy true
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
    have h := hstrong x y (hcover d x.val y.val hcov hxy) reverse
    refine Protocol.StrongMixture.imp _ _ _ delta _ _ h ?_
    exact fun u v _ _ hcore => cap.core_gridBound u v hcore hfinite
  · simp [exactRDPFilterMap,hcov] at hg

/-- A finite-grid filter uses the selected directional table witnesses. -/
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
      m.StrongRenyiCost orders} :=
  certifyRenyiProtocol domain metric hc dIn covers hcover orders caps delta
    (concurrentProtocol child (fun s i => s.addRDPWithin (guarantee i) caps delta)
      (RDPFilterState.zero orders))
    (fun x y hxy reverse => concurrent_accountantCap_strong caps delta hd0 hd child
      (if reverse then y else x) (if reverse then x else y) reverse guarantee hinit
      (fun i t ht hfit => hcost x y hxy i t reverse ht hfit))

/-- Fixed-order allocations use the same certified cap map as the
    native constructor and the same strong table premise as the filter. -/
noncomputable def makeConcurrentFixedRenyi (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (order : Numerics.Binary64)
    (child : I → Protocol (ValidInput domain) Q A)
    (guarantee : I → PrivacyGuarantee) (slots : List (Rat × Rat))
    (hv : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (hcost : ∀ (x y : ValidInput domain), MetricSpace.close domain metric x.val y.val dIn →
      ∀ i t (reverse : Bool), (if reverse then (guarantee i).withPureZCDP.reverse
        else (guarantee i).withPureZCDP.forward).mixtureTable #[order] = some t →
      t.delta < 1 → (∀ j : Fin (#[order] : Array Numerics.Binary64).size,
        Model.isFinite t.values[j.val] = true) →
      (child i).StrongRenyiTable (if reverse then y else x) (if reverse then x else y) t) :
    {m : InteractiveMeasurement D K (ConcurrentQuery I Q) (ConcurrentAnswer A) //
      m.StrongRenyiCost #[order]} :=
  certifyRenyiProtocol domain metric hc dIn covers hcover #[order]
    ⟨#[(scalarMixtureTotal slots).1],rfl⟩ (scalarMixtureTotal slots).2
    (concurrentProtocol child (fixedSlotCharge fun b i =>
      fixedApproxRenyiAllows order b (guarantee i)) slots)
    (fun x y hxy reverse => concurrent_fixedRenyi_strong order child
      (if reverse then y else x) (if reverse then x else y) reverse guarantee slots hv
      (fun i t ht hd hf => hcost x y hxy i t reverse ht hd hf))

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
