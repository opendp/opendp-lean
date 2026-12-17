module

public import OpenDP.ConcurrentDP
public import OpenDP.Core.Composition

@[expose] public section

open scoped ENNReal
open FloatLib.Floats.Formats.BinaryInterchange

namespace OpenDP

set_option warningAsError true

/-- Each position in a fixed public list is initialized exactly once,
    in order. No further creation is authorized after the list is spent. -/
def fixedRosterCharge [DecidableEq I] (rest : List I) (i : I) : Option (List I) :=
  fixedSlotCharge (fun j i => decide (i = j)) rest i

def rosterSlack (delta : I → Rat) (ids : List I) : Rat :=
  (scalarMixtureTotal (ids.map fun i => (0,delta i))).2

private theorem rosterSlack_valid (delta : I → Rat) (ids : List I)
    (hd : ∀ i, 0 ≤ delta i ∧ delta i ≤ 1) :
    0 ≤ rosterSlack delta ids ∧ rosterSlack delta ids ≤ 1 :=
  (scalarMixtureTotal_valid _ (by
    intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨le_rfl,hd i⟩)).2

theorem rosterSlack_weight (delta : I → Rat) (ids : List I)
    (hd : ∀ i, 0 ≤ delta i ∧ delta i ≤ 1) :
    1-slack (rosterSlack delta ids) = (ids.map (fun i => 1-slack (delta i))).prod := by
  induction ids with
  | nil => simp [rosterSlack,scalarMixtureTotal,slack]
  | cons i rest ih =>
    change 1-slack (productSlack (delta i) (rosterSlack delta rest)) =
      (1-slack (delta i))*(rest.map (fun i => 1-slack (delta i))).prod
    have hr := rosterSlack_valid delta rest hd
    rw [productSlack_weight _ _ (hd i).1 (hd i).2 hr.1 hr.2,ih]

private theorem rosterProduct_ge_one (ids : List I) (f : I → ℝ≥0∞)
    (hf : ∀ i, 1 ≤ f i) : 1 ≤ (ids.map f).prod := by
  induction ids with
  | nil => exact le_rfl
  | cons i rest ih =>
    change 1 ≤ f i * (rest.map f).prod
    simpa only [one_mul] using mul_le_mul' (hf i) ih

/-- Fixed nonadaptive composition retains the same multiplicative
    Rényi powers and mixture slack as ordinary product accounting.
    The family can contain every order of a curve. -/
theorem concurrent_fixedRenyiProduct [DecidableEq I]
    (child : I → Protocol X Q A) (x y : X) (ids : List I)
    (order : J → ℝ) (reverse : J → Bool) (ha : ∀ j, 1 < order j)
    (cost : I → J → ℝ≥0∞) (delta : I → Rat)
    (hc : ∀ i j, 1 ≤ cost i j)
    (hD : rosterSlack delta ids < 1)
    (hcost : ∀ i, (child i).StrongMixture x y (delta i)
      (IndexedRenyiBound order reverse (cost i))) :
    (concurrentProtocol child fixedRosterCharge ids).StrongMixture x y
      (rosterSlack delta ids)
      (IndexedRenyiBound order reverse (fun j => (ids.map (fun i => cost i j)).prod)) := by
  have hd (i : I) : 0 ≤ delta i ∧ delta i ≤ 1 := ⟨(hcost i).1,(hcost i).2.1.le⟩
  apply concurrent_strongRenyi child x y order reverse ha cost
    (fun rest j => (rest.map (fun i => cost i j)).prod)
    delta (fun rest => 1-slack (rosterSlack delta rest))
    fixedRosterCharge ids (fun _ => True) _ (rosterSlack_valid delta ids hd).1 hD
    trivial le_rfl (fun _ _ => tsub_le_self)
    (fun rest _ j => rosterProduct_ge_one rest _ (fun i => hc i j)) ?_ (fun i _ => hcost i)
  intro rest i next _ h
  unfold fixedRosterCharge at h
  obtain ⟨k,rfl,hk⟩ := fixedSlotCharge_sound _ rest next i h
  have hi : i = k := by simpa using hk
  subst k
  refine ⟨trivial,?_,fun j => le_rfl⟩
  rw [rosterSlack_weight delta (i::next) hd,rosterSlack_weight delta next hd]
  exact le_rfl

private theorem rosterExp (cost : I → Rat) (ids : List I) (w : ℝ) :
    (ids.map (fun i => ENNReal.ofReal (Real.exp ((cost i : ℝ)*w)))).prod =
      ENNReal.ofReal (Real.exp (((ids.map cost).sum : ℝ)*w)) := by
  induction ids with
  | nil => simp
  | cons i ids ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,Rat.cast_add,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    rw [add_mul]

/-- Specialize the indexed product to every real order above one.  There
    is one good roster protocol for the entire directional zCDP bound. -/
theorem concurrent_fixedZCDPProduct [DecidableEq I]
    (child : I → Protocol X Q A) (x y : X) (ids : List I)
    (rho delta : I → Rat) (hρ : ∀ i, 0 ≤ rho i) (hD : rosterSlack delta ids < 1)
    (hcost : ∀ i, (child i).StrongMixture x y (delta i) (ZCDP.Holds (rho i))) :
    (concurrentProtocol child fixedRosterCharge ids).StrongMixture x y
      (rosterSlack delta ids) (ZCDP.Holds ((ids.map rho).sum)) := by
  let J := {a : ℝ // 1 < a}
  let order (a : J) := a.val
  let cost (i : I) (a : J) := ENNReal.ofReal (Real.exp ((rho i : ℝ)*a.val*(a.val-1)))
  have hc (i : I) (a : J) : 1 ≤ cost i a := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
      (mul_nonneg (mul_nonneg (by exact_mod_cast hρ i) (by linarith [a.property]))
        (by linarith [a.property])))
  have h := concurrent_fixedRenyiProduct child x y ids order (fun _ => false)
    (fun a => a.property) cost delta hc hD (fun i =>
      Protocol.StrongMixture.imp _ x y _ _ _ (hcost i) (fun p q _ _ hp =>
        ZCDP.indexedRenyiBound (rho i) p q hp order (fun a => a.property)))
  have prod (as : List I) (a : J) : (as.map (fun i => cost i a)).prod =
      ENNReal.ofReal (Real.exp (((as.map rho).sum : ℝ)*a.val*(a.val-1))) := by
    simpa only [cost,mul_assoc] using rosterExp rho as (a.val*(a.val-1))
  refine Protocol.StrongMixture.imp _ x y _ _ _ h (fun p q hp hq hgood => ?_)
  refine ⟨List.sum_nonneg (by simpa using fun i (_ : i ∈ ids) => hρ i),
    fun a => ⟨p.point_ne_top hp a,q.point_ne_top hq a⟩,?_⟩
  intro a ha
  simpa only [order,IndexedRenyiBound,Bool.false_eq_true,ite_false,prod] using hgood (⟨a,ha⟩ : J)

private theorem zcdp_kept (g : PrivacyGuarantee) (rev : Bool) (b : ZCDPRepresentation)
    (h : (if rev then g.reverse else g.forward).zcdp = some b) :
    (if rev then g.withPureZCDP.reverse else g.withPureZCDP.forward).zcdp = some b := by
  cases rev <;> cases hf : g.forward.pureBound <;> cases hr : g.reverse.pureBound <;>
    simp_all [PrivacyGuarantee.withPureZCDP]

private theorem zcdp_product (g h : PrivacyGuarantee) (rev : Bool) (a b : ZCDPRepresentation)
    (ha : (if rev then g.withPureZCDP.reverse else g.withPureZCDP.forward).zcdp = some a)
    (hb : (if rev then h.withPureZCDP.reverse else h.withPureZCDP.forward).zcdp = some b) :
    (if rev then (g.product h).reverse else (g.product h).forward).zcdp =
      some ⟨a.rho+b.rho,productSlack a.delta b.delta⟩ := by
  cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true] at * <;>
    simp [PrivacyGuarantee.product,DirectionalGuarantee.product,ha,hb]

/-- The zCDP projection follows the exact right-associated map fold. A
    singleton is not promoted by the executable map; conversion here is
    only the one applied to an operand by its parent product. -/
private theorem composition_zcdp_operand (g : I → PrivacyGuarantee)
    (rho delta : I → Rat) (rev : Bool)
    (hm : ∀ i, (if rev then (g i).withPureZCDP.reverse else (g i).withPureZCDP.forward).zcdp =
      some ⟨rho i,delta i⟩) (i : I) (ids : List I) :
    let out := (compositionGuarantee g (i :: ids)).withPureZCDP
    (if rev then out.reverse else out.forward).zcdp =
      some ⟨((i :: ids).map rho).sum,rosterSlack delta (i :: ids)⟩ := by
  induction ids generalizing i with
  | nil =>
    simpa [compositionGuaranteeM,rosterSlack,scalarMixtureTotal,productSlack] using hm i
  | cons j ids ih =>
    have eq := zcdp_product (g i) (compositionGuarantee g (j :: ids)) rev _ _ (hm i) (ih j)
    exact zcdp_kept _ _ _ eq

/-- A fixed mathematical roster has the exact directional zCDP field
    emitted by a non-singleton product. This is a statement about the
    concurrent protocol, not a correspondence with native startup. -/
theorem concurrent_composition_zCDP [DecidableEq I]
    (child : I → Protocol X Q A) (x y : X) (i j : I) (ids : List I)
    (g : I → PrivacyGuarantee) (rev : Bool) (rho delta : I → Rat)
    (hm : ∀ k, (if rev then (g k).withPureZCDP.reverse else (g k).withPureZCDP.forward).zcdp =
      some ⟨rho k,delta k⟩)
    (hρ : ∀ k, 0 ≤ rho k) (hd : ∀ k, 0 ≤ delta k ∧ delta k ≤ 1)
    (hcost : rosterSlack delta (i :: j :: ids) < 1 →
      ∀ k, (child k).StrongMixture x y (delta k) (ZCDP.Holds (rho k)))
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    let cfg := concurrentProtocol child fixedRosterCharge (i :: j :: ids)
    let out := compositionGuarantee g (i :: j :: ids)
    let b : ZCDPRepresentation := ⟨((i :: j :: ids).map rho).sum,rosterSlack delta (i :: j :: ids)⟩
    (if rev then out.reverse else out.forward).zcdp = some b ∧
      b.Holds (cfg.view x analyst n) (cfg.view y analyst n) := by
  have eq := zcdp_product (g i) (compositionGuarantee g (j :: ids)) rev _ _ (hm i)
    (composition_zcdp_operand g rho delta rev hm j ids)
  refine ⟨eq,List.sum_nonneg (by simpa using fun k (_ : k ∈ i :: j :: ids) => hρ k),?_⟩
  by_cases strict : rosterSlack delta (i :: j :: ids) < 1
  · have strong := concurrent_fixedZCDPProduct child x y (i :: j :: ids) rho delta hρ strict (hcost strict)
    exact Protocol.StrongMixture.view _ x y _ _ strong analyst n
  · have one := le_antisymm (rosterSlack_valid delta (i :: j :: ids) hd).2 (le_of_not_gt strict)
    dsimp only
    simp [one,WithMixture]

/-- The same roster argument retains the ordinary product of exact
    likelihood-ratio factors, including approximate-DP mixture slack. -/
theorem concurrent_fixedDPProduct [DecidableEq I]
    (child : I → Protocol X Q A) (x y : X) (ids : List I)
    (cost : I → ℝ≥0∞) (delta : I → Rat)
    (hc : ∀ i, 1 ≤ cost i) (hD : rosterSlack delta ids < 1)
    (hcost : ∀ i, (child i).StrongMixture x y (delta i) (PureRatioBound (cost i))) :
    (concurrentProtocol child fixedRosterCharge ids).StrongMixture x y
      (rosterSlack delta ids) (PureRatioBound ((ids.map cost).prod)) := by
  have hd (i : I) : 0 ≤ delta i ∧ delta i ≤ 1 := ⟨(hcost i).1,(hcost i).2.1.le⟩
  apply concurrent_strongDP child x y cost
    (fun rest => (rest.map cost).prod) delta
    (fun rest => 1-slack (rosterSlack delta rest))
    fixedRosterCharge ids (fun _ => True) _ (rosterSlack_valid delta ids hd).1 hD
    trivial le_rfl (fun _ _ => tsub_le_self)
    (fun rest _ => rosterProduct_ge_one rest cost hc) ?_ (fun i _ => hcost i)
  intro rest i next _ h
  unfold fixedRosterCharge at h
  obtain ⟨k,rfl,hk⟩ := fixedSlotCharge_sound _ rest next i h
  have hi : i = k := by simpa using hk
  subst k
  refine ⟨trivial,?_,le_rfl⟩
  rw [rosterSlack_weight delta (i::next) hd,rosterSlack_weight delta next hd]
  exact le_rfl

private theorem approxDP_kept (g : PrivacyGuarantee) (rev : Bool) :
    (if rev then g.withPureZCDP.reverse else g.withPureZCDP.forward).approxDP =
      (if rev then g.reverse else g.forward).approxDP := by
  cases rev <;> cases hf : g.forward.pureBound <;> cases hr : g.reverse.pureBound <;>
    simp [PrivacyGuarantee.withPureZCDP,hf,hr]

private theorem approxDP_product (g h : PrivacyGuarantee) (rev : Bool) :
    (if rev then (g.product h).reverse else (g.product h).forward).approxDP = (do
      let a ← (if rev then g.reverse else g.forward).approxDP
      let b ← (if rev then h.reverse else h.forward).approxDP
      a.product b) := by
  cases rev
  · have hg : g.withPureZCDP.forward.approxDP = g.forward.approxDP := approxDP_kept g false
    have hh : h.withPureZCDP.forward.approxDP = h.forward.approxDP := approxDP_kept h false
    simp only [Bool.false_eq_true,ite_false,PrivacyGuarantee.product,DirectionalGuarantee.product,hg,hh]
  · have hg : g.withPureZCDP.reverse.approxDP = g.reverse.approxDP := approxDP_kept g true
    have hh : h.withPureZCDP.reverse.approxDP = h.reverse.approxDP := approxDP_kept h true
    simp only [ite_true,PrivacyGuarantee.product,DirectionalGuarantee.product,hg,hh]

private theorem composition_approxDP (g : I → PrivacyGuarantee)
    (eps delta : I → Rat) (rev : Bool)
    (hm : ∀ i, ∃ a, (if rev then (g i).reverse else (g i).forward).approxDP = some a ∧
      Model.toRat? a.epsilon = some (eps i) ∧ a.delta = delta i)
    (i : I) (ids : List I) (b : ApproxDP)
    (ho : let out := compositionGuarantee g (i :: ids)
      (if rev then out.reverse else out.forward).approxDP = some b) :
    Model.isNaN b.epsilon = false ∧ b.delta = rosterSlack delta (i :: ids) ∧
      ((((i :: ids).map eps).sum : ℝ) : EReal) ≤ Model.toEReal b.epsilon := by
  induction ids generalizing i b with
  | nil =>
    obtain ⟨a,ha,he,hd⟩ := hm i
    change (if rev then (g i).reverse else (g i).forward).approxDP = some b at ho
    rw [ha] at ho
    cases ho
    refine ⟨Model.isNaN_eq_false_of_isFinite_eq_true _ (Model.Algebraic.isFinite_of_toRat?_eq_some he),?_,?_⟩
    · simpa [rosterSlack,scalarMixtureTotal,productSlack] using hd
    · simp [decode_epsilon _ _ he]
  | cons j ids ih =>
    let t := compositionGuarantee g (j :: ids)
    change (if rev then ((g i).product t).reverse else ((g i).product t).forward).approxDP = some b at ho
    obtain ⟨a,ha,he,hd⟩ := hm i
    rw [approxDP_product,ha] at ho
    cases ht : (if rev then t.reverse else t.forward).approxDP with
    | none => simp [ht] at ho
    | some c =>
      obtain ⟨_,hc,hcost⟩ := ih j c ht
      rw [ht] at ho
      change a.product c = some b at ho
      unfold ApproxDP.product at ho
      rw [he] at ho
      cases ht' : Model.toRat? c.epsilon with
      | none => simp [ht'] at ho
      | some f =>
        have eq : (⟨Numerics.roundUp (eps i+f),productSlack a.delta c.delta⟩ : ApproxDP) = b := by
          simpa [ht'] using ho
        subst b
        refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide), ?_, ?_⟩
        · exact congrArg₂ productSlack hd hc
        · rw [decode_epsilon _ _ ht'] at hcost
          have hsum : (((j :: ids).map eps).sum : ℝ) ≤ (f : ℝ) := by exact_mod_cast hcost
          apply le_trans _ (Numerics.roundUp_sound (eps i+f))
          change ((((eps i + ((j :: ids).map eps).sum : Rat) : ℝ)) : EReal) ≤ _
          exact_mod_cast (show (eps i : ℝ) + (((j :: ids).map eps).sum : ℝ) ≤ (eps i : ℝ) + (f : ℝ)
            by simpa only [add_comm] using add_le_add_left hsum (eps i : ℝ))

/-- Mathematical roster privacy for an approximate-DP field that survives
    the executable fold. Intermediate rounding may increase the output
    epsilon or drop the field; this proof makes no reassociation. -/
theorem concurrent_composition_approxDP [DecidableEq I]
    (child : I → Protocol X Q A) (x y : X) (i : I) (ids : List I)
    (g : I → PrivacyGuarantee) (rev : Bool) (eps delta : I → Rat)
    (hm : ∀ k, ∃ a, (if rev then (g k).reverse else (g k).forward).approxDP = some a ∧
      Model.toRat? a.epsilon = some (eps k) ∧ a.delta = delta k)
    (he : ∀ k, 0 ≤ eps k) (hd : ∀ k, 0 ≤ delta k ∧ delta k ≤ 1)
    (hcost : rosterSlack delta (i :: ids) < 1 → ∀ k, (child k).StrongMixture x y (delta k)
      (PureRatioBound (ENNReal.ofReal (Real.exp (eps k : ℝ)))))
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    let cfg := concurrentProtocol child fixedRosterCharge (i :: ids)
    let out := compositionGuarantee g (i :: ids)
    OptionalHolds (if rev then out.reverse else out.forward).approxDP
      (fun b => b.Holds (cfg.view x analyst n) (cfg.view y analyst n)) := by
  dsimp only
  intro b hb
  obtain ⟨notNaN,hδ,heps⟩ := composition_approxDP g eps delta rev hm i ids b hb
  let cfg := concurrentProtocol child fixedRosterCharge (i :: ids)
  let total := ((i :: ids).map eps).sum
  let D := rosterSlack delta (i :: ids)
  have htot : 0 ≤ total := List.sum_nonneg (by simpa using fun k (_ : k ∈ i :: ids) => he k)
  have hD := rosterSlack_valid delta (i :: ids) hd
  refine ⟨notNaN, (show (0 : EReal) ≤ ((total : ℝ) : EReal) by exact_mod_cast htot).trans heps,
    hδ ▸ hD.1,hδ ▸ hD.2,?_⟩
  intro t ht event
  by_cases strict : D < 1
  · have hc (k : I) : 1 ≤ ENNReal.ofReal (Real.exp (eps k : ℝ)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by exact_mod_cast he k))
    have strong := concurrent_fixedDPProduct child x y (i :: ids) _ delta hc strict (hcost strict)
    have eq : ((i :: ids).map (fun k => ENNReal.ofReal (Real.exp (eps k : ℝ)))).prod =
        ENNReal.ofReal (Real.exp (total : ℝ)) := by
      simpa only [mul_one] using rosterExp eps (i :: ids) 1
    rw [eq] at strong
    have h := WithMixture.approxDP_of_pureRatio total D _ _
      (Protocol.StrongMixture.view _ x y _ _ strong analyst n) strict
    have ht' : (total : ℝ) ≤ t := EReal.coe_le_coe_iff.mp (heps.trans ht)
    exact (h event).trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ht')) le_rfl)
      (by rw [hδ]))
  · have one : b.delta = 1 := hδ.trans (le_antisymm hD.2 (le_of_not_gt strict))
    rw [one]
    have hmass := (cfg.view x analyst n).mass_le_one_of_probability (cfg.view_probability x analyst n) event
    exact hmass.trans (by simp [slack])

end OpenDP
