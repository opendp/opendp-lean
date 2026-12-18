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

private noncomputable def renyiFactor (a : ℝ) (e : EReal) : ℝ≥0∞ :=
  if e = ⊤ then ⊤ else ENNReal.ofReal (Real.exp ((a-1)*max 0 e.toReal))

private theorem renyiFactor_mono {a : ℝ} (ha : 1 < a) {e f : EReal}
    (he : 0 ≤ e) (hef : e ≤ f) : renyiFactor a e ≤ renyiFactor a f := by
  by_cases hf : f = ⊤
  · simp [renyiFactor,hf]
  have he' : e ≠ ⊤ := fun h => hf (top_le_iff.mp (h ▸ hef))
  have coe (g : EReal) (hg : 0 ≤ g) (ht : g ≠ ⊤) : (g.toReal : EReal) = g :=
    EReal.coe_toReal ht (ne_of_gt ((show (⊥ : EReal) < 0 by simp).trans_le hg))
  have h : e.toReal ≤ f.toReal := EReal.coe_le_coe_iff.mp
    ((coe e he he').trans_le (hef.trans_eq (coe f (he.trans hef) hf).symm))
  simpa only [renyiFactor,he',hf,ite_false] using ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le_max le_rfl h) (sub_nonneg.mpr ha.le)))

private theorem renyiFactor_real (a e : ℝ) (he : 0 ≤ e) :
    renyiFactor a (e : EReal) = ENNReal.ofReal (Real.exp ((a-1)*e)) := by
  simp [renyiFactor,max_eq_right he]

private theorem renyiFactor_add (a : ℝ) (ha : 1 < a) (u v : Numerics.Binary64)
    (hu : 0 ≤ Model.toEReal u) (hv : 0 ≤ Model.toEReal v) :
    0 ≤ Model.toEReal (addRenyi u v) ∧
      renyiFactor a (Model.toEReal u) * renyiFactor a (Model.toEReal v) ≤
        renyiFactor a (Model.toEReal (addRenyi u v)) := by
  cases eu : Model.isFinite u <;> cases ev : Model.isFinite v
  all_goals try
    rw [addRenyi,eu,ev]
    simp only [Bool.false_and,Bool.and_false,Bool.false_eq_true,ite_false]
    rw [Model.toEReal_posInf _ (by decide)]
    simp [renyiFactor]
  · have h := addRenyi_finite u v eu ev
    rw [Model.toEReal_eq_coe_toReal_of_isFinite _ eu] at hu ⊢
    rw [Model.toEReal_eq_coe_toReal_of_isFinite _ ev] at hv ⊢
    have u0 : 0 ≤ Model.toReal u := by exact_mod_cast hu
    have v0 : 0 ≤ Model.toReal v := by exact_mod_cast hv
    have s0 : (0 : EReal) ≤ ((Model.toReal u+Model.toReal v : ℝ) : EReal) := by
      exact_mod_cast add_nonneg u0 v0
    refine ⟨s0.trans h,?_⟩
    calc
      _ = renyiFactor a ((Model.toReal u+Model.toReal v : ℝ) : EReal) := by
        rw [renyiFactor_real _ _ u0,renyiFactor_real _ _ v0,renyiFactor_real _ _ (add_nonneg u0 v0),
          ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,mul_add]
      _ ≤ _ := renyiFactor_mono ha s0 h

private structure RenyiQuery where
  xs : Array Numerics.Binary64
  i : Fin xs.size
  a : Rat
  decoded : Model.toRat? xs[i] = some a
  strict : 1 < a

private def RenyiQuery.order (q : RenyiQuery) : ℝ := q.a

private theorem RenyiQuery.order_gt (q : RenyiQuery) : 1 < q.order := by
  change (1 : ℝ) < (q.a : ℝ)
  exact_mod_cast q.strict

private noncomputable def curveFactor (f : Curve) (q : RenyiQuery) : ℝ≥0∞ :=
  match f q.xs with
  | none => ⊤
  | some ys => renyiFactor q.order (Model.toEReal ys[q.i.val])

private theorem curveFactor_ge_one (f : Curve) (q : RenyiQuery) : 1 ≤ curveFactor f q := by
  unfold curveFactor
  split
  · exact le_top
  · unfold renyiFactor
    split
    · exact le_top
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
        (mul_nonneg (sub_nonneg.mpr q.order_gt.le) (le_max_left _ _)))

private theorem RenyiCoreHolds.indexed_curveFactor {f : Curve} {p q : Law A}
    (h : RenyiCoreHolds f p q) : IndexedRenyiBound RenyiQuery.order (fun _ => false) (curveFactor f) p q := by
  intro j
  simp only [Bool.false_eq_true,ite_false]
  unfold curveFactor
  split
  · exact le_top
  · rename_i ys eq
    obtain ⟨_, nonneg, bound⟩ := h.2 j.xs ys eq j.i j.a j.decoded j.strict
    let e := Model.toEReal ys[j.i.val]
    change _ ≤ renyiFactor j.order e
    unfold renyiFactor
    split
    · exact le_top
    · rename_i finite
      have coe := EReal.coe_toReal finite (ne_of_gt ((show (⊥ : EReal) < 0 by simp).trans_le nonneg))
      exact (bound e.toReal coe.ge).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr j.order_gt.le))))

/-- A nonempty right-associated curve fold. Unlike a sum of real bounds,
    this retains batch failures and every intermediate directed rounding. -/
private def rosterCurve (f : I → Curve) (i : I) : List I → Curve
  | [] => f i
  | j :: ids => productRenyi (f i) (rosterCurve f j ids)

private theorem rosterCurve_bound (f : I → Curve) (i : I) (ids : List I) (q : RenyiQuery)
    (valid : ∀ k ys, f k q.xs = some ys →
      Model.isNaN ys[q.i.val] = false ∧ 0 ≤ Model.toEReal ys[q.i.val])
    (ys : Vector Numerics.Binary64 q.xs.size) (eq : rosterCurve f i ids q.xs = some ys) :
    Model.isNaN ys[q.i.val] = false ∧ 0 ≤ Model.toEReal ys[q.i.val] ∧
      ((i :: ids).map (fun k => curveFactor (f k) q)).prod ≤ renyiFactor q.order (Model.toEReal ys[q.i.val]) := by
  induction ids generalizing i ys with
  | nil =>
    obtain ⟨hn,h0⟩ := valid i ys eq
    exact ⟨hn,h0,by simp [curveFactor,show f i q.xs = some ys from eq]⟩
  | cons j ids ih =>
    cases hu : f i q.xs with
    | none => simp [rosterCurve,productRenyi,hu] at eq
    | some u =>
      cases hv : rosterCurve f j ids q.xs with
      | none => simp [rosterCurve,productRenyi,hu,hv] at eq
      | some v =>
        have result : (Vector.ofFn fun k : Fin q.xs.size => addRenyi u[k.val] v[k.val]) = ys := by
          simpa [rosterCurve,productRenyi,hu,hv] using eq
        have elem : ys[q.i.val] = addRenyi u[q.i.val] v[q.i.val] := by
          rw [← result,Vector.getElem_ofFn]
        have ⟨_,h0,hprod⟩ := ih j v hv
        have ⟨hadd,hfactor⟩ := renyiFactor_add q.order q.order_gt _ _ (valid i u hu).2 h0
        refine ⟨elem ▸ addRenyi_notNaN _ _,elem ▸ hadd,?_⟩
        rw [elem,List.map_cons,List.prod_cons]
        simp only [curveFactor,hu]
        exact (mul_le_mul' le_rfl hprod).trans hfactor

/-- A single good protocol accounts for the entire rounded roster curve:
    all successful batches, including different bounds for the same order
    in different batches. The leaf hypothesis is likewise a common-good
    guarantee, not a family of per-view or per-order mixtures. -/
private theorem concurrent_rosterCurve [DecidableEq I]
    (child : I → Protocol X Q A) (x y : X) (i : I) (ids : List I)
    (f : I → Curve) (delta : I → Rat) (hd : ∀ k, 0 ≤ delta k ∧ delta k ≤ 1)
    (hcost : rosterSlack delta (i :: ids) < 1 →
      ∀ k, (child k).StrongMixture x y (delta k) (RenyiCoreHolds (f k)))
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    let cfg := concurrentProtocol child fixedRosterCharge (i :: ids)
    let b : RenyiRepresentation := ⟨rosterCurve f i ids,rosterSlack delta (i :: ids),none⟩
    b.Holds (cfg.view x analyst n) (cfg.view y analyst n) := by
  by_cases strict : rosterSlack delta (i :: ids) < 1
  · have strong := concurrent_fixedRenyiProduct child x y (i :: ids)
      RenyiQuery.order (fun _ => false) RenyiQuery.order_gt (fun k => curveFactor (f k)) delta
      (fun k => curveFactor_ge_one (f k)) strict (fun k =>
        Protocol.StrongMixture.imp _ x y _ _ _ (hcost strict k) (fun _ _ _ _ h => h.indexed_curveFactor))
    apply Protocol.StrongMixture.view _ x y _ _ _ analyst n
    apply Protocol.StrongMixture.imp _ x y _ _ _ strong
    intro p q hp hq h
    refine ⟨?_,?_⟩
    · exact fun a => ⟨p.point_ne_top hp a,q.point_ne_top hq a⟩
    · intro xs ys eq j a ha ha1
      let query : RenyiQuery := ⟨xs,j,a,ha,ha1⟩
      obtain ⟨hn,h0,hprod⟩ := rosterCurve_bound f i ids query (fun k zs hz => by
        obtain ⟨_,_,good,hgood⟩ := hcost strict k
        have valid := (hgood (fun _ => none) 0).2.2.2 xs zs hz j a ha ha1
        exact ⟨valid.1,valid.2.1⟩) ys eq
      refine ⟨hn,h0,fun t ht => ?_⟩
      have ht0 : 0 ≤ t := by exact_mod_cast h0.trans ht
      have upper := (h query).trans (hprod.trans (renyiFactor_mono query.order_gt h0 ht))
      simpa only [renyiFactor_real _ _ ht0,Bool.false_eq_true,ite_false,RenyiQuery.order,query] using upper
  · have one := le_antisymm (rosterSlack_valid delta (i :: ids) hd).2 (le_of_not_gt strict)
    simp [RenyiRepresentation.Holds,one,WithMixture]

private theorem renyi_kept (g : PrivacyGuarantee) (rev : Bool) :
    (if rev then g.withPureZCDP.reverse else g.withPureZCDP.forward).renyi =
      (if rev then g.reverse else g.forward).renyi := by
  cases rev <;> cases hf : g.forward.pureBound <;> cases hr : g.reverse.pureBound <;>
    simp [PrivacyGuarantee.withPureZCDP,hf,hr]

private theorem composition_renyi_operand (g : I → PrivacyGuarantee) (rev : Bool)
    (b : I → RenyiRepresentation)
    (selected : ∀ i, (if rev then (g i).withPureZCDP.reverse else (g i).withPureZCDP.forward).compositionRenyi =
      some (b i))
    (emit : ∀ i, let d := if rev then (g i).withPureZCDP.reverse else (g i).withPureZCDP.forward
      (d.approxDP.isNone && d.renyi.isNone) = false)
    (i : I) (ids : List I)
    (native : ∀ k l rest, List.IsSuffix (k :: l :: rest) (i :: ids) →
      let out := (compositionGuarantee g (k :: l :: rest)).withPureZCDP
      (if rev then out.reverse else out.forward).exactRenyi = none) :
    let out := (compositionGuarantee g (i :: ids)).withPureZCDP
    (if rev then out.reverse else out.forward).compositionRenyi =
      some (if ids.isEmpty then b i else
        ⟨rosterCurve (fun k => (b k).curve) i ids,rosterSlack (fun k => (b k).delta) (i :: ids),none⟩) := by
  induction ids generalizing i with
  | nil => exact selected i
  | cons j ids ih =>
    let p := compositionGuarantee g (j :: ids)
    let e := if rev then (g i).withPureZCDP.reverse else (g i).withPureZCDP.forward
    let f := if rev then p.withPureZCDP.reverse else p.withPureZCDP.forward
    let tail := if ids.isEmpty then b j else
      ⟨rosterCurve (fun k => (b k).curve) j ids,rosterSlack (fun k => (b k).delta) (j :: ids),none⟩
    have hn : (e.approxDP.isNone && f.approxDP.isNone && e.renyi.isNone && f.renyi.isNone) = false := by
      have h := emit i
      change (e.approxDP.isNone && e.renyi.isNone) = false at h
      cases a : e.approxDP.isNone <;> cases r : e.renyi.isNone <;> simp_all
    have hs := ih j (fun k l rest suffix => native k l rest (suffix.trans (List.suffix_cons _ _)))
    have hr : (e.product f).renyi = some
        ⟨productRenyi (b i).curve tail.curve,productSlack (b i).delta tail.delta,none⟩ := by
      simp [DirectionalGuarantee.product,hn,show e.compositionRenyi = some (b i) from selected i,
        show f.compositionRenyi = some tail from hs]
    change (if rev then ((g i).product p).withPureZCDP.reverse else
      ((g i).product p).withPureZCDP.forward).compositionRenyi = _
    have hx := native i j ids (List.suffix_refl _)
    change (if rev then ((g i).product p).withPureZCDP.reverse else
      ((g i).product p).withPureZCDP.forward).exactRenyi = none at hx
    rw [DirectionalGuarantee.compositionRenyi,hx]
    have renyi : (if rev then ((g i).product p).reverse else ((g i).product p).forward).renyi =
        (e.product f).renyi := by cases rev <;> rfl
    rw [renyi_kept,renyi,hr]
    cases ids <;> simp [tail,rosterCurve,rosterSlack,scalarMixtureTotal,productSlack]

/-- The emitted directional Rényi representation for a non-singleton
    mathematical roster when the head operands keep Rényi enabled at
    each product node. `selected` follows the executable representation
    choice. Each proper non-singleton suffix must reuse its emitted
    native curve. An exact-curve intersection or aggregate zCDP fallback
    on such a suffix is not covered by this theorem. -/
theorem concurrent_composition_renyi [DecidableEq I]
    (child : I → Protocol X Q A) (x y : X) (i j : I) (ids : List I)
    (g : I → PrivacyGuarantee) (rev : Bool) (b : I → RenyiRepresentation)
    (selected : ∀ k, (if rev then (g k).withPureZCDP.reverse else (g k).withPureZCDP.forward).compositionRenyi =
      some (b k))
    (emit : ∀ k, let d := if rev then (g k).withPureZCDP.reverse else (g k).withPureZCDP.forward
      (d.approxDP.isNone && d.renyi.isNone) = false)
    (native : ∀ k l rest, List.IsSuffix (k :: l :: rest) (j :: ids) →
      let out := (compositionGuarantee g (k :: l :: rest)).withPureZCDP
      (if rev then out.reverse else out.forward).exactRenyi = none)
    (hd : ∀ k, 0 ≤ (b k).delta ∧ (b k).delta ≤ 1)
    (hcost : rosterSlack (fun k => (b k).delta) (i :: j :: ids) < 1 →
      ∀ k, (child k).StrongMixture x y (b k).delta (RenyiCoreHolds (b k).curve))
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    let cfg := concurrentProtocol child fixedRosterCharge (i :: j :: ids)
    let out := compositionGuarantee g (i :: j :: ids)
    OptionalHolds (if rev then out.reverse else out.forward).renyi
      (fun r => r.Holds (cfg.view x analyst n) (cfg.view y analyst n)) := by
  dsimp only
  intro r hr
  let out := compositionGuarantee g (i :: j :: ids)
  let p := compositionGuarantee g (j :: ids)
  let e := if rev then (g i).withPureZCDP.reverse else (g i).withPureZCDP.forward
  let f := if rev then p.withPureZCDP.reverse else p.withPureZCDP.forward
  let tail := if ids.isEmpty then b j else
    ⟨rosterCurve (fun k => (b k).curve) j ids,rosterSlack (fun k => (b k).delta) (j :: ids),none⟩
  have hs : f.compositionRenyi = some tail := composition_renyi_operand g rev b selected emit j ids native
  have hn : (e.approxDP.isNone && f.approxDP.isNone && e.renyi.isNone && f.renyi.isNone) = false := by
    have h := emit i
    change (e.approxDP.isNone && e.renyi.isNone) = false at h
    cases a : e.approxDP.isNone <;> cases r : e.renyi.isNone <;> simp_all
  have heq : (if rev then out.reverse else out.forward).renyi = (e.product f).renyi := by
    cases rev <;> rfl
  change (if rev then out.reverse else out.forward).renyi = some r at hr
  rw [heq] at hr
  have eq : r = ⟨rosterCurve (fun k => (b k).curve) i (j :: ids),
      rosterSlack (fun k => (b k).delta) (i :: j :: ids),none⟩ := by
    cases ids <;> simpa [DirectionalGuarantee.product,hn,show e.compositionRenyi = some (b i) from selected i,
      hs,tail,rosterCurve,rosterSlack,scalarMixtureTotal,productSlack] using hr.symm
  subst r
  exact concurrent_rosterCurve child x y i (j :: ids) (fun k => (b k).curve) (fun k => (b k).delta) hd hcost analyst n

end OpenDP
