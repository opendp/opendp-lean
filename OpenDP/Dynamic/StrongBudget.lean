module

public import OpenDP.AdaptiveStrong
public import OpenDP.ConcurrentProduct

@[expose] public section

open scoped ENNReal
open FloatLib.Floats.Formats.BinaryInterchange

namespace OpenDP.Dynamic

set_option warningAsError true

private def scalarValid (minimum : Rat) (r : Rat × Rat) : Prop :=
  0 ≤ r.1 ∧ 0 < minimum ∧ minimum ≤ r.2 ∧ r.2 ≤ 1

private theorem scalarRemaining_valid (minimum : Rat) (r : Rat × Rat) (hr : scalarValid minimum r) :
    0 ≤ (scalarMassRemaining minimum r).1 ∧ 0 ≤ (scalarMassRemaining minimum r).2 ∧
      (scalarMassRemaining minimum r).2 < 1 := by
  have hp : 0 < r.2 := hr.2.1.trans_le hr.2.2.1
  exact ⟨hr.1,sub_nonneg.mpr ((div_le_one hp).mpr hr.2.2.1),sub_lt_self _ (div_pos hr.2.1 hp)⟩

/-- DP and zCDP filters use the same exact scalar ledger. Only cost
    selection and the good-kernel privacy core differ. -/
private theorem scalarChecked {Q : Type u} (select : Q → Option (Rat × Rat))
    (minimum : Rat) (r : Rat × Rat) (q : Q) (next : Rat × Rat)
    (hr : scalarValid minimum r) (h : (select q).bind (scalarMassCharge minimum r) = some next) :
    let c := (select q).getD (0,0)
    let remain := scalarMassRemaining minimum
    select q = some c ∧ scalarValid minimum next ∧ 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 < 1 ∧
      c.1+(remain next).1 = (remain r).1 ∧ productSlack c.2 (remain next).2 = (remain r).2 := by
  cases hq : select q with
  | none => simp [hq] at h
  | some c =>
    simp only [Option.getD_some]
    have hc : scalarMassCharge minimum r c = some next := by simpa [hq] using h
    have v := scalarMassCharge_valid minimum r c next hr.2 hc
    have casted := scalarMassCharge_refines minimum r c hr.2
    rw [hc,Option.map_some] at casted
    have law := scalarBudgetCharge_sound _ _ _ casted.symm
    have allowed : 0 ≤ c.1 ∧ c.1 ≤ (scalarMassRemaining minimum r).1 ∧ 0 ≤ c.2 ∧
        c.2 ≤ (scalarMassRemaining minimum r).2 ∧ (scalarMassRemaining minimum r).2 < 1 :=
      (show _ ∧ _ from by simpa [scalarBudgetCharge] using casted).1
    exact ⟨trivial,⟨law.1.1,v⟩,allowed.1,allowed.2.2.1,allowed.2.2.2.1.trans_lt allowed.2.2.2.2,law.2⟩

private def fixedValid (rs : List (Rat × Rat)) : Prop :=
  ∀ b ∈ rs, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1

theorem fixedScalarTotal_valid (rs : List (Rat × Rat))
    (h : ∀ b ∈ rs, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) :
    0 ≤ (scalarMixtureTotal rs).1 ∧ 0 ≤ (scalarMixtureTotal rs).2 ∧ (scalarMixtureTotal rs).2 < 1 :=
  let v := scalarMixtureTotal_valid rs (fun b hb => ⟨(h b hb).1,(h b hb).2.1,(h b hb).2.2.le⟩)
  ⟨v.1,v.2.1,scalarMixtureTotal_lt_one rs (fun b hb => (h b hb).2.2)⟩

private theorem fixedChecked {Q : Type u} (select : Q → Option (Rat × Rat))
    (r : List (Rat × Rat)) (q : Q) (next : List (Rat × Rat)) (hr : fixedValid r)
    (h : fixedSlotCharge (fun b q => fixedScalarSlotAllows b (select q)) r q = some next) :
    let c := (select q).getD (0,0)
    select q = some c ∧ fixedValid next ∧ c.2 < 1 ∧
      c.1+(scalarMixtureTotal next).1 ≤ (scalarMixtureTotal r).1 ∧
      productSlack c.2 (scalarMixtureTotal next).2 ≤ (scalarMixtureTotal r).2 := by
  obtain ⟨b,rfl,can⟩ := fixedSlotCharge_sound _ r next q h
  obtain ⟨c,hc,he,hd,strict⟩ := fixedScalarSlotAllows_sound b _ can
  simp only [hc,Option.getD_some]
  have hv : fixedValid next := fun c h => hr c (List.mem_cons_of_mem _ h)
  refine ⟨trivial,hv,strict,add_le_add he le_rfl,?_⟩
  change productSlack c.2 (scalarMixtureTotal next).2 ≤ productSlack b.2 (scalarMixtureTotal next).2
  unfold productSlack
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (sub_le_sub_left hd 1)
    (sub_nonneg.mpr (fixedScalarTotal_valid _ hv).2.2.le)) 1

theorem scalarDPBudget_strong (reply : X → Q → Law A) (normalized : ∀ x q, (reply x q).IsProbability)
    (cost : Q → PrivacyGuarantee) (eps delta : Rat) (he : 0 ≤ eps) (hd : 0 ≤ delta) (strict : delta < 1)
    (x y : X) (private' : ∀ q, (cost q).Holds (reply x q) (reply y q))
    (rev : Bool) :
    (budgetProtocol reply normalized
      (fun r q => (cost q).approxDPCost.bind (scalarMassCharge (1-delta) r)) (eps,1)).StrongMixture (if rev then y else x) (if rev then x else y) delta (PureRatioBound (ENNReal.ofReal (Real.exp (eps : ℝ)))) := by
  let minimum := 1-delta
  let valid := scalarValid minimum
  let remain := scalarMassRemaining minimum
  let reqCost (q : Q) := (cost q).approxDPCost.getD (0,0)
  let admit := fun r (q : Q) => (cost q).approxDPCost.bind (scalarMassCharge (1-delta) r)
  have hi : valid (eps,1) := ⟨he,sub_pos.mpr strict,sub_le_self _ hd,le_rfl⟩
  let checked := scalarChecked (fun q => (cost q).approxDPCost) minimum
  let hv := scalarRemaining_valid minimum
  have good := budgetProtocol_strongDP reply
    normalized admit (eps,1) (fun r => (remain r).1) (fun r => (remain r).2) reqCost valid hv
    (if rev then y else x) (if rev then x else y) (by
      intro q h
      obtain ⟨r,next,hr,h⟩ := h
      obtain ⟨hq,_,ce,cd,cs,_,_⟩ := checked r q next hr h
      have localDP := ((cost q).approxDPCost_sound _ _ (private' q) _ hq).2
      exact ⟨ce,cd,cs,by cases rev; exact localDP.1; exact localDP.2⟩)
    (by intro r q next hr h; obtain ⟨_,hn,_,_,_,e,d⟩ := checked r q next hr h; exact ⟨hn,e.le,d.le⟩) hi
  have init : (remain (eps,1)).2 = delta := by simp [remain,scalarMassRemaining,minimum]
  rw [init] at good
  exact good

theorem scalarZCDPBudget_strong (reply : X → Q → Law A) (normalized : ∀ x q, (reply x q).IsProbability)
    (cost : Q → PrivacyGuarantee) (budget : Rat × Rat)
    (h : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (x y : X) (private' : ∀ q, (cost q).Holds (reply x q) (reply y q))
    (rev : Bool) :
    (budgetProtocol reply normalized
      (fun r q => (cost q).approxZCDPScalarCost.bind (scalarMassCharge (1-budget.2) r)) (budget.1,1)).StrongMixture (if rev then y else x) (if rev then x else y) budget.2
      (ZCDP.Holds budget.1) := by
  let minimum := 1-budget.2
  let valid := scalarValid minimum
  let remaining (r : Rat × Rat) : ZCDPRepresentation :=
    ⟨r.1,(scalarMassRemaining minimum r).2⟩
  let admit r (q : Q) := (cost q).approxZCDPScalarCost.bind (scalarMassCharge (1-budget.2) r)
  let reqCost (q : Q) : ZCDPRepresentation :=
    let c := (cost q).approxZCDPScalarCost.getD (0,0)
    ⟨c.1,c.2⟩
  have hi : valid (budget.1,1) := ⟨h.1,sub_pos.mpr h.2.2,sub_le_self _ h.2.1,le_rfl⟩
  let checked := scalarChecked (fun q => (cost q).approxZCDPScalarCost) minimum
  have good := budgetProtocol_strongZCDP reply
    normalized admit (budget.1,1) remaining reqCost valid
    (scalarRemaining_valid minimum) (if rev then y else x) (if rev then x else y) (by
      intro q localAdmit
      obtain ⟨r,next,hr,step⟩ := localAdmit
      obtain ⟨hq,_,_,_,strict,_,_⟩ := checked r q next hr step
      have localZ := (cost q).approxZCDPScalarCost_sound _ _ (private' q)
        (normalized x q) (normalized y q) _ hq
      exact ⟨strict,by cases rev; exact localZ.1; exact localZ.2⟩)
    (by intro r q next hr step; obtain ⟨_,hn,_,_,_,e,s⟩ := checked r q next hr step; exact ⟨hn,e.le,s.le⟩) hi
  have init : (remaining (budget.1,1)).delta = budget.2 := by simp [remaining,scalarMassRemaining,minimum]
  rw [init] at good
  exact good

theorem fixedDPBudget_strong (reply : X → Q → Law A) (normalized : ∀ x q, (reply x q).IsProbability)
    (cost : Q → PrivacyGuarantee) (slots : List (Rat × Rat)) (validSlots : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (x y : X) (private' : ∀ q, (cost q).Holds (reply x q) (reply y q))
    (rev : Bool) :
    (budgetProtocol reply normalized
      (fun r q => fixedSlotCharge (fun b g => fixedScalarSlotAllows b g.approxDPCost) r (cost q)) slots).StrongMixture
      (if rev then y else x) (if rev then x else y) (scalarMixtureTotal slots).2
      (PureRatioBound (ENNReal.ofReal (Real.exp ((scalarMixtureTotal slots).1 : ℝ)))) := by
  let valid := fixedValid
  let reqCost (q : Q) := (cost q).approxDPCost.getD (0,0)
  let admit := fun rs (q : Q) => fixedSlotCharge (fun b g => fixedScalarSlotAllows b g.approxDPCost) rs (cost q)
  let hv := fixedScalarTotal_valid
  let checked := fixedChecked (fun q => (cost q).approxDPCost)
  exact budgetProtocol_strongDP reply
    normalized admit slots (fun r => (scalarMixtureTotal r).1) (fun r => (scalarMixtureTotal r).2)
    reqCost valid hv (if rev then y else x) (if rev then x else y) (by
      intro q h
      obtain ⟨r,next,hr,h⟩ := h
      obtain ⟨hq,_,strict,_,_⟩ := checked r q next hr h
      have own := (cost q).approxDPCost_sound _ _ (private' q) _ hq
      exact ⟨own.1.1,own.1.2.1,strict,by cases rev; exact own.2.1; exact own.2.2⟩)
    (by intro r q next hr h; obtain ⟨_,hn,_,e,d⟩ := checked r q next hr h; exact ⟨hn,e,d⟩) validSlots

theorem fixedZCDPBudget_strong (reply : X → Q → Law A) (normalized : ∀ x q, (reply x q).IsProbability)
    (cost : Q → PrivacyGuarantee) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (x y : X) (private' : ∀ q, (cost q).Holds (reply x q) (reply y q))
    (rev : Bool) :
    (budgetProtocol reply normalized
      (fun r q => fixedSlotCharge (fun b g => fixedScalarSlotAllows b g.approxZCDPScalarCost) r (cost q)) slots).StrongMixture
      (if rev then y else x) (if rev then x else y) (scalarMixtureTotal slots).2
      (ZCDP.Holds (scalarMixtureTotal slots).1) := by
  let admit rs (q : Q) := fixedSlotCharge (fun b g => fixedScalarSlotAllows b g.approxZCDPScalarCost) rs (cost q)
  let remaining rs : ZCDPRepresentation := ⟨(scalarMixtureTotal rs).1,(scalarMixtureTotal rs).2⟩
  let reqCost (q : Q) : ZCDPRepresentation :=
    let c := (cost q).approxZCDPScalarCost.getD (0,0)
    ⟨c.1,c.2⟩
  let checked := fixedChecked (fun q => (cost q).approxZCDPScalarCost)
  exact budgetProtocol_strongZCDP reply
    normalized admit slots remaining reqCost fixedValid fixedScalarTotal_valid
    (if rev then y else x) (if rev then x else y) (by
      intro q h
      obtain ⟨r,next,hr,step⟩ := h
      obtain ⟨hq,_,strict,_,_⟩ := checked r q next hr step
      have localZ := (cost q).approxZCDPScalarCost_sound _ _ (private' q)
        (normalized x q) (normalized y q) _ hq
      exact ⟨strict,by cases rev; exact localZ.1; exact localZ.2⟩)
    (by intro r q next hr step; obtain ⟨_,hn,_,e,s⟩ := checked r q next hr step; exact ⟨hn,e,s⟩) valid

private theorem gridGoodKernels (reply : X → Q → Law A)
    (normalized : ∀ x q, (reply x q).IsProbability) (cost : Q → PrivacyGuarantee) {orders : Array Numerics.Binary64}
    (x y : X) (private' : ∀ q, (cost q).Holds (reply x q) (reply y q))
    (rev : Bool) (active : Q → Prop) (t : Q → RenyiTable orders)
    (selected : ∀ q, active q → (renyiOperand (cost q) rev).mixtureTable orders = some (t q) ∧
      (t q).delta < 1 ∧ ∀ j : Fin orders.size, Model.isFinite (t q).values[j.val] = true) (q : Q) :
    let l := if rev then y else x
    let r := if rev then x else y
    ∃ a b : Law A, a.IsProbability ∧ b.IsProbability ∧
      (active q → GridRenyiBound orders (fun j => Model.toReal (t q).values[j.val]) a b ∧
        (∀ v, (1-slack (t q).delta)*a v ≤ reply l q v) ∧
        (∀ v, (1-slack (t q).delta)*b v ≤ reply r q v)) := by
  classical
  let l := if rev then y else x
  let r := if rev then x else y
  let answer (z : X) : Law A := reply z q
  let prob (z : X) : (answer z).IsProbability := normalized z q
  by_cases h : active q
  · obtain ⟨table,strict,finite⟩ := selected q h
    have cert := (cost q).withPureZCDP_sound _ _ (private' q) (prob x) (prob y)
    let dir := renyiOperand (cost q) rev
    have holds : dir.Holds (answer l) (answer r) := by
      cases rev <;> first | exact cert.1 | exact cert.2
    have law := dir.mixtureTable_sound orders _ _ holds (prob l) (prob r) (t q) table
    have mix := (t q).indexedMixture _ _ law finite
    obtain ⟨a,b,ha,hb,core,left,right⟩ := WithMixture.good _ _ _ _ mix (prob l) (prob r) strict
    exact ⟨a,b,ha,hb,fun _ => ⟨core,left,right⟩⟩
  · exact ⟨answer l,answer r,prob l,prob r,fun admitted => (h admitted).elim⟩

theorem exactRDPBudget_strongGrid (reply : X → Q → Law A)
    (normalized : ∀ x q, (reply x q).IsProbability) (cost : Q → PrivacyGuarantee) {orders : Array Numerics.Binary64}
    (caps : Vector Rat orders.size) (delta : Rat) (initial : RDPFilterState orders)
    (checked : exactRDPInitial orders caps delta = some initial)
    (x y : X) (private' : ∀ q, (cost q).Holds (reply x q) (reply y q))
    (rev : Bool) :
    (budgetProtocol reply normalized
      (fun s q => s.addRDPWithin (cost q) caps delta) initial).StrongMixture (if rev then y else x) (if rev then x else y) delta
      (GridRenyiBound orders (fun j => (caps[j.val] : ℝ))) := by
  classical
  obtain ⟨hd,strict,fits,zero⟩ := exactRDPInitial_sound checked
  subst initial
  let initial := RDPFilterState.zero orders
  let l := if rev then y else x
  let r := if rev then x else y
  let valid (s : RDPFilterState orders) := s.Valid caps delta rev
  let remaining (s : RDPFilterState orders) := s.slackLeft delta rev
  let pot (s : RDPFilterState orders) := s.potential caps rev
  let admit (s : RDPFilterState orders) (q : Q) := s.addRDPWithin (cost q) caps delta
  let dir q := renyiOperand (cost q) rev
  let t q := ((dir q).mixtureTable orders).getD (RenyiTable.zero orders)
  have charged s q next (h : admit s q = some next) :
      (dir q).mixtureTable orders = some (t q) ∧ (t q).fits caps delta = true ∧ valid next ∧
      (∀ j : RenyiGridIndex orders,
        ((j.val.2 : ℝ)-1)*Model.toReal (t q).values[j.val.1.val] + pot next j ≤ pot s j) ∧
      productSlack (t q).delta (remaining next) = remaining s := by
    obtain ⟨c,hc,hf,hv,hm,hs⟩ := s.addRDPWithin_budget next (cost q) caps delta rev strict h
    have eq : t q = c := by simp [t,dir,renyiOperand,hc]
    simpa only [eq,dir,renyiOperand] using And.intro hc (And.intro hf (And.intro hv (And.intro hm hs)))
  have kernels := gridGoodKernels reply normalized cost x y private' rev (CanAdmit admit) t (by
    rintro q ⟨s,next,accepted⟩
    obtain ⟨selected,fit,_,_,_⟩ := charged s q next accepted
    exact ⟨selected,((t q).fits_slack caps delta fit).2.trans_lt strict,
      fun j => ((t q).fits_mixture_coordinate caps delta fit j).2.1⟩)
  choose a b ha hb evidence using kernels
  let good (v : Bool) q := if v then b q else a q
  have norm v q : (good v q).IsProbability := by cases v <;> first | exact ha q | exact hb q
  have initValid : valid initial := by cases rev <;> exact fits
  have initSlack : remaining initial = delta := RDPFilterState.zero_slack delta rev
  have common : (budgetProtocol reply normalized admit initial).StrongMixture l r (remaining initial)
      (GridRenyiBound orders (fun j => (caps[j.val] : ℝ))) := by
    apply budgetProtocol_strongOfGood reply good normalized norm admit initial l r remaining valid initValid
      (by rw [initSlack]; exact ⟨hd,strict⟩)
    · intro s q next _ h
      obtain ⟨_,fit,hv,_,hs⟩ := charged s q next h
      obtain ⟨_,left,right⟩ := evidence q ⟨s,next,h⟩
      refine ⟨hv,1-slack (t q).delta,?_,left,right⟩
      have ht := (t q).fits_slack caps delta fit
      have hn := next.valid_sound caps delta rev strict hv
      rw [← productSlack_weight _ _ ht.1 (ht.2.trans strict.le) hn.2.1 hn.2.2,hs]
    · intro analyst n j
      have moment := budgetProtocol_run_moment good norm admit initial (fun s => pot s j) valid
        (fun s hs => (s.valid_sound caps delta rev strict hs).1 j) false true
        (j.val.2 : ℝ) 1 j.order_gt_one zero_le_one (by
          intro s q next _ accepted
          obtain ⟨_,_,hv,hp,_⟩ := charged s q next accepted
          exact ⟨_,hv,hp j,by simpa only [one_mul,good,Bool.false_eq_true,ite_false,ite_true] using (evidence q ⟨s,next,accepted⟩).1 j⟩)
        analyst n initial initValid []
      simpa only [one_mul,Bool.false_eq_true,ite_false, show pot initial j = _ from RDPFilterState.zero_potential caps rev j] using moment
  rwa [initSlack] at common

theorem exactRDPBudget_strong (reply : X → Q → Law A)
    (normalized : ∀ x q, (reply x q).IsProbability) (cost : Q → PrivacyGuarantee) {orders : Array Numerics.Binary64}
    (caps : Vector Rat orders.size) (delta : Rat) (initial : RDPFilterState orders)
    (checked : exactRDPInitial orders caps delta = some initial)
    (x y : X) (private' : ∀ q, (cost q).Holds (reply x q) (reply y q)) (rev : Bool) :
    (budgetProtocol reply normalized
      (fun s q => s.addRDPWithin (cost q) caps delta) initial).StrongMixture (if rev then y else x) (if rev then x else y) delta
      (RenyiCoreHolds (tableCurve orders (renyiCapTable orders caps).values)) := by
  have grid := exactRDPBudget_strongGrid reply normalized cost caps delta initial checked x y private' rev
  have fits := (exactRDPInitial_sound checked).2.2.1
  exact Protocol.StrongMixture.imp _ _ _ _ _ _ grid fun a b ha hb h =>
    h.capCore caps a b ha hb (RenyiTable.zero_caps_nonneg caps delta fits)

theorem fixedRDPBudget_strong (reply : X → Q → Law A)
    (normalized : ∀ x q, (reply x q).IsProbability) (cost : Q → PrivacyGuarantee) (order : Numerics.Binary64)
    (slots : List (Rat × Rat)) (validSlots : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (x y : X) (private' : ∀ q, (cost q).Holds (reply x q) (reply y q))
    (rev : Bool) :
    let total := scalarMixtureTotal slots
    (budgetProtocol reply normalized
      (fun r q => fixedSlotCharge (fixedApproxRenyiAllows order) r (cost q)) slots).StrongMixture
      (if rev then y else x) (if rev then x else y) total.2
      (RenyiCoreHolds (tableCurve #[order] (renyiCapTable #[order] ⟨#[total.1],rfl⟩).values)) := by
  classical
  let l := if rev then y else x
  let r := if rev then x else y
  let orders := #[order]
  let total := scalarMixtureTotal
  let caps : Vector Rat orders.size := ⟨#[(total slots).1],rfl⟩
  let valid (rs : List (Rat × Rat)) := ∀ b ∈ rs, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1
  have bounds rs (hr : valid rs) : 0 ≤ (total rs).1 ∧ 0 ≤ (total rs).2 ∧ (total rs).2 < 1 := fixedScalarTotal_valid rs hr
  let accept b (q : Q) := fixedApproxRenyiAllows order b (cost q)
  let admit := fixedSlotCharge accept
  let dir q := renyiOperand (cost q) rev
  let t q := ((dir q).mixtureTable orders).getD (RenyiTable.zero orders)
  have selected b q (h : accept b q = true) :
      (dir q).mixtureTable orders = some (t q) ∧ (t q).fits ⟨#[b.1],rfl⟩ b.2 = true := by
    obtain ⟨c,hc,hf⟩ := fixedApproxRenyiAllows_step order b (cost q) h rev
    have eq : t q = c := by simp [t,dir,orders,renyiOperand,hc]
    exact ⟨eq.symm ▸ hc,eq.symm ▸ hf⟩
  have kernels := gridGoodKernels reply normalized cost x y private' rev (fun q => ∃ slot, accept slot q = true) t (by
    rintro q ⟨slot,accepted⟩
    obtain ⟨table,fit⟩ := selected slot q accepted
    have strict : slot.2 < 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).1
    exact ⟨table,((t q).fits_slack _ _ fit).2.trans_lt strict,
      fun j => ((t q).fits_mixture_coordinate _ _ fit j).2.1⟩)
  choose a b ha hb evidence using kernels
  let good (v : Bool) q := if v then b q else a q
  have norm v q : (good v q).IsProbability := by cases v <;> first | exact ha q | exact hb q
  have common : (budgetProtocol reply normalized admit slots).StrongMixture l r (total slots).2
      (GridRenyiBound orders (fun j => (caps[j.val] : ℝ))) := by
    apply budgetProtocol_strongOfGood reply good normalized norm admit slots l r (fun rs => (total rs).2) valid validSlots
      (bounds slots validSlots).2
    · intro rs q next hv h
      obtain ⟨slot,rfl,accepted⟩ := fixedSlotCharge_sound accept rs next q h
      have hn : valid next := fun c hc => hv c (List.mem_cons_of_mem _ hc)
      have fit := (selected slot q accepted).2
      have ht := (t q).fits_slack _ _ fit
      have nextBounds := (bounds next hn).2
      have hslot := (hv slot List.mem_cons_self).2.2.le
      obtain ⟨_,left,right⟩ := evidence q ⟨slot,accepted⟩
      refine ⟨hn,1-slack (t q).delta,?_,left,right⟩
      rw [← productSlack_weight _ _ ht.1 (ht.2.trans hslot) nextBounds.1 nextBounds.2.le]
      have hs : productSlack (t q).delta (total next).2 ≤ productSlack slot.2 (total next).2 := by
        unfold productSlack
        exact sub_le_sub_left (mul_le_mul_of_nonneg_right (sub_le_sub_left ht.2 1) (sub_nonneg.mpr nextBounds.2.le)) 1
      exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (by exact_mod_cast hs)) 1
    · intro analyst n j
      have moment := budgetProtocol_run_moment good norm admit slots (fun rs => ((total rs).1 : ℝ)) valid
        (fun rs h => by exact_mod_cast (bounds rs h).1) false true
        (j.val.2 : ℝ) ((j.val.2 : ℝ)-1) j.order_gt_one (sub_nonneg.mpr j.order_gt_one.le) (by
          intro rs q next hv accepted
          obtain ⟨slot,rfl,step⟩ := fixedSlotCharge_sound accept rs next q accepted
          have fit := (selected slot q step).2
          have coord := (t q).fits_mixture_coordinate _ _ fit j.val.1
          refine ⟨Model.toReal (t q).values[j.val.1.val],(fun c hc => hv c (List.mem_cons_of_mem _ hc)),?_,?_⟩
          · simp only [total,scalarMixtureTotal,Rat.cast_add]
            exact add_le_add (by simpa using coord.2.2.2) le_rfl
          · simpa only [good,Bool.false_eq_true,ite_false,ite_true] using (evidence q ⟨slot,step⟩).1 j)
        analyst n slots validSlots []
      simpa [caps,Bool.false_eq_true] using moment
  exact Protocol.StrongMixture.imp _ _ _ _ _ _ common (fun a b ha hb h =>
    h.capCore caps a b ha hb (fun j => by simpa [caps] using (bounds slots validSlots).1))

end OpenDP.Dynamic
