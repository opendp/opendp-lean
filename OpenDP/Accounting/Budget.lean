module

public import OpenDP.Accounting
public meta import Mathlib.Tactic.Linarith

public import OpenDP.Odometer.Definitions

@[expose] public section

open scoped ENNReal

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- A foreign interactive transcript contract alone does not certify a
    common good protocol at positive slack. Keep only the exact fields
    used in native accounting; profile and GDP remain report-only. -/
def DirectionalGuarantee.exactAccounting (g : DirectionalGuarantee) : DirectionalGuarantee :=
  { g with
    approxDP := g.approxDP.filter (fun b => decide (b.delta = 0))
    renyi := g.renyi.filter (fun b => decide (b.delta = 0))
    zcdp := g.zcdp.filter (fun b => decide (b.delta = 0)) }

def PrivacyGuarantee.exactAccounting (g : PrivacyGuarantee) : PrivacyGuarantee :=
  ⟨g.forward.exactAccounting,g.reverse.exactAccounting⟩

private theorem filterExact_sound (delta : T → Rat) (o : Option T) (b : T)
    (h : o.filter (fun c => decide (delta c = 0)) = some b) :
    o = some b ∧ delta b = 0 := by
  cases o with
  | none => simp at h
  | some c =>
    by_cases hc : delta c = 0
    · have he : c = b := by simpa [Option.filter,hc] using h
      subst b
      exact ⟨rfl,hc⟩
    · simp [Option.filter,hc] at h

/-- Projection retains valid certificates and only zero-slack accounting
    coordinates, without changing the represented exact curves. -/
theorem DirectionalGuarantee.exactAccounting_fields (g : DirectionalGuarantee) :
    (∀ b, g.exactAccounting.approxDP = some b → g.approxDP = some b ∧ b.delta = 0) ∧
    (∀ b, g.exactAccounting.renyi = some b → g.renyi = some b ∧ b.delta = 0) ∧
    (∀ b, g.exactAccounting.zcdp = some b → g.zcdp = some b ∧ b.delta = 0) :=
  ⟨fun b h => filterExact_sound ApproxDP.delta _ b h,
    fun b h => filterExact_sound RenyiRepresentation.delta _ b h,
    fun b h => filterExact_sound ZCDPRepresentation.delta _ b h⟩

theorem DirectionalGuarantee.exactAccounting_sound (g : DirectionalGuarantee)
    (p q : Law A) (h : g.Holds p q) : g.exactAccounting.Holds p q :=
  ⟨fun b hb => h.1 b ((g.exactAccounting_fields).1 b hb).1,
    h.2.1,fun b hb => h.2.2.1 b ((g.exactAccounting_fields).2.1 b hb).1,
    fun b hb => h.2.2.2.1 b ((g.exactAccounting_fields).2.2 b hb).1,h.2.2.2.2⟩

theorem PrivacyGuarantee.exactAccounting_sound (g : PrivacyGuarantee)
    (p q : Law A) (h : g.Holds p q) : g.exactAccounting.Holds p q :=
  ⟨g.forward.exactAccounting_sound p q h.1,g.reverse.exactAccounting_sound q p h.2⟩

/-- Charge and record an admitted request in the same transition.
    The ledger is in reverse chronological order. -/
def recordBudgetCharge (charge : R → C → Option R)
    (s : R × List I) (request : C × I) : Option (R × List I) :=
  (charge s.1 request.1).map fun next => (next,request.2::s.2)

/-- Public budget transition; missing costs are rejected. -/
def pureDPCharge (r : Rat) (cost : Option Rat) : Option Rat :=
  match cost with
  | some e => if 0 ≤ e ∧ e ≤ r then some (r-e) else none
  | none => none

/-- Shared fixed-slot protocol, parameterized only by a public admission test. -/
def fixedSlotCharge (admit : R → Q → Bool) (slots : List R) (q : Q) : Option (List R) :=
  match slots with
  | [] => none
  | e::rest => if admit e q then some rest else none

/-- Successful fixed-slot admission consumes exactly the head allocation. -/
theorem fixedSlotCharge_sound (admit : R → Q → Bool) (slots next : List R) (q : Q)
    (h : fixedSlotCharge admit slots q = some next) :
    ∃ b, slots = b::next ∧ admit b q = true := by
  cases slots with
  | nil => simp [fixedSlotCharge] at h
  | cons b rest =>
    by_cases hb : admit b q = true
    · have hn : rest = next := by simpa [fixedSlotCharge,hb] using h
      exact ⟨b,by rw [hn],hb⟩
    · simp [fixedSlotCharge,hb] at h

/-- Fixed-budget adaptive composition discards unused capacity in each slot. -/
def fixedBudgetCharge (slots : List Rat) (cost : Option Rat) : Option (List Rat) :=
  fixedSlotCharge (fun e c => match c with
    | some c => decide (0 ≤ c ∧ c ≤ e)
    | none => false) slots cost

/-- The executable map is shared by the transcript proof and native constructor. -/
def fixedBudgetMap (covers : T → Bool) (slots : List Rat) (d : T) :
    Option PrivacyGuarantee :=
  if covers d then some (PrivacyGuarantee.pureDP (Numerics.roundUp slots.sum)) else none

theorem ApproxDPBound.weaken (e d E D : Rat) (p q : Law A)
    (h : ApproxDPBound e d p q) (he : e ≤ E) (hd : d ≤ D) :
    ApproxDPBound E D p q := by
  intro event
  apply (h event).trans
  exact add_le_add
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by exact_mod_cast he))) le_rfl)
    (ENNReal.ofReal_le_ofReal (by exact_mod_cast hd))

/-- A finite pure-DP cost must certify both directions. Missing certificates
    are not treated as zero, nor converted from approximate privacy. -/
def PrivacyGuarantee.finitePureCost (g : PrivacyGuarantee) : Option Rat := do
  let a ← g.forward.pureBound
  let b ← g.reverse.pureBound
  return max a b

/-- Increase both coordinates of an approximate zCDP certificate. -/
theorem ZCDPRepresentation.weaken (b c : ZCDPRepresentation) (p q : Law A)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (h : b.Holds p q) (hr : b.rho ≤ c.rho) (hd : b.delta ≤ c.delta)
    (hd1 : c.delta ≤ 1) : c.Holds p q := by
  refine ⟨h.1.trans hr,?_⟩
  exact WithMixture.weakenSlack _ _ p q _
    (WithMixture.imp _ p q _ _ h.2 (fun pg qg h => ZCDP.weaken _ _ pg qg h hr))
    hp hq hd hd1

/-- The same upward-rounded addition used in independent accounting also
    bounds the increase in an adaptive RDP accumulator. An overflowing
    coordinate cannot be admitted under a finite cap. -/
theorem addRenyi_spent_le (spent cost : Numerics.Binary64)
    (hs : Model.isFinite spent = true) (hc : Model.isFinite cost = true)
    (hn : Model.isFinite (addRenyi spent cost) = true) (cap : ℝ) :
    Model.toReal cost + (cap - Model.toReal (addRenyi spent cost)) ≤
      cap - Model.toReal spent := by
  have h := addRenyi_finite spent cost hs hc
  rw [Model.toEReal_eq_coe_toReal_of_isFinite _ hn] at h
  have hreal : Model.toReal spent + Model.toReal cost ≤ Model.toReal (addRenyi spent cost) := by
    exact_mod_cast h
  linarith

/-- A finite coordinate of an exact table bounds the conditional moment.
    The proof uses the existing table certificate, not a new RDP map. -/
theorem RenyiTable.exactMoment {orders : Array Numerics.Binary64}
    (t : RenyiTable orders) (p q : Law A) (ht : t.Holds p q)
    (hd : t.delta = 0) (i : Fin orders.size) (alpha : Rat)
    (ha : Model.toRat? orders[i] = some alpha) (ha1 : 1 < alpha)
    (hf : Model.isFinite t.values[i.val] = true) :
    (∑' x, p x^(alpha : ℝ)*q x^(1-(alpha : ℝ))) ≤
      ENNReal.ofReal (Real.exp (((alpha : ℝ)-1)*Model.toReal t.values[i.val])) := by
  have hcore : RenyiCoreHolds (tableCurve orders t.values) p q := by
    simpa [RenyiTable.Holds,RenyiTable.representation,RenyiRepresentation.Holds,WithMixture,hd] using ht
  have h := hcore.2 orders t.values (by simp [tableCurve]) i alpha ha ha1
  exact h.2.2 _ (Model.toEReal_eq_coe_toReal_of_isFinite _ hf).le

/-- Exact finite tables are the coordinates of a finite-cap RDP filter.
    The check excludes overflow, negative costs, and mixture slack. -/
def renyiCoordinateFits (v : Numerics.Binary64) (cap : Rat) : Bool :=
  match Model.toRat? v with
  | some r => decide (0 ≤ r ∧ r ≤ cap)
  | none => false

theorem RenyiGridIndex.order_gt_one {orders : Array Numerics.Binary64}
    (i : RenyiGridIndex orders) : (1 : ℝ) < (i.val.2 : ℝ) := by
  exact_mod_cast i.property.2

def RenyiTable.fits {orders : Array Numerics.Binary64}
    (t : RenyiTable orders) (caps : Vector Rat orders.size) (delta : Rat := 0) : Bool :=
  decide (0 ≤ t.delta ∧ t.delta ≤ delta ∧ ∀ i : Fin orders.size,
    renyiCoordinateFits t.values[i.val] caps[i.val] = true)

theorem RenyiTable.fits_slack {orders : Array Numerics.Binary64}
    (t : RenyiTable orders) (caps : Vector Rat orders.size)
    (delta : Rat) (h : t.fits caps delta = true) : 0 ≤ t.delta ∧ t.delta ≤ delta := by
  have hh : 0 ≤ t.delta ∧ t.delta ≤ delta ∧ ∀ i : Fin orders.size,
      renyiCoordinateFits t.values[i.val] caps[i.val] = true := of_decide_eq_true h
  exact ⟨hh.1,hh.2.1⟩

theorem RenyiTable.fits_mixture_coordinate {orders : Array Numerics.Binary64}
    (t : RenyiTable orders) (caps : Vector Rat orders.size)
    (delta : Rat) (h : t.fits caps delta = true) (i : Fin orders.size) :
    (0 ≤ t.delta ∧ t.delta ≤ delta) ∧ Model.isFinite t.values[i.val] = true ∧
      0 ≤ Model.toReal t.values[i.val] ∧ Model.toReal t.values[i.val] ≤ (caps[i.val] : ℝ) := by
  have hh : 0 ≤ t.delta ∧ t.delta ≤ delta ∧ ∀ i : Fin orders.size,
      renyiCoordinateFits t.values[i.val] caps[i.val] = true := of_decide_eq_true h
  have hi := hh.2.2 i
  cases hv : Model.toRat? t.values[i.val] with
  | none => simp [renyiCoordinateFits,hv] at hi
  | some v =>
    have hb : 0 ≤ v ∧ v ≤ caps[i.val] := by simpa [renyiCoordinateFits,hv] using hi
    refine ⟨⟨hh.1,hh.2.1⟩,Model.Algebraic.isFinite_of_toRat?_eq_some hv,?_,?_⟩
    · rw [Model.Algebraic.toReal_of_toRat?_eq_some hv]
      exact_mod_cast hb.1
    · rw [Model.Algebraic.toReal_of_toRat?_eq_some hv]
      exact_mod_cast hb.2

/-- Add one mixture table using the existing directed RDP arithmetic.
    A failure leaves the previous state unchanged. -/
def RenyiTable.addWithin {orders : Array Numerics.Binary64}
    (spent cost : RenyiTable orders) (caps : Vector Rat orders.size) (delta : Rat := 0) :
    Option (RenyiTable orders) :=
  let next : RenyiTable orders :=
    ⟨Vector.ofFn (fun i => addRenyi spent.values[i.val] cost.values[i.val]),productSlack spent.delta cost.delta⟩
  if spent.fits caps delta && cost.fits caps delta && next.fits caps delta then some next else none

/-- Successful admission validates both operands and the updated table. -/
theorem RenyiTable.addWithin_sound {orders : Array Numerics.Binary64}
    (spent cost next : RenyiTable orders) (caps : Vector Rat orders.size)
    (delta : Rat) (h : spent.addWithin cost caps delta = some next) :
    spent.fits caps delta = true ∧ cost.fits caps delta = true ∧
      next.fits caps delta = true ∧
      next.delta = productSlack spent.delta cost.delta ∧
      (∀ i : Fin orders.size, next.values[i.val] = addRenyi spent.values[i.val] cost.values[i.val]) := by
  unfold RenyiTable.addWithin at h
  let out : RenyiTable orders :=
    ⟨Vector.ofFn (fun j => addRenyi spent.values[j.val] cost.values[j.val]),productSlack spent.delta cost.delta⟩
  change (if spent.fits caps delta && cost.fits caps delta && out.fits caps delta then some out else none) =
    some next at h
  split at h
  · rename_i hc
    have he : out = next := Option.some.inj h
    subst next
    have hb : spent.fits caps delta = true ∧ cost.fits caps delta = true ∧ out.fits caps delta = true := by
      simpa only [Bool.and_eq_true, and_assoc] using hc
    exact ⟨hb.1,hb.2.1,hb.2.2,rfl,fun i => by simp [out]⟩
  · contradiction

theorem RenyiTable.addWithin_mixture_coordinate {orders : Array Numerics.Binary64}
    (spent cost next : RenyiTable orders) (caps : Vector Rat orders.size)
    (delta : Rat) (h : spent.addWithin cost caps delta = some next) (i : Fin orders.size) :
    next.fits caps delta = true ∧
      (0 ≤ cost.delta ∧ cost.delta ≤ delta) ∧
      next.delta = productSlack spent.delta cost.delta ∧
      Model.isFinite cost.values[i.val] = true ∧
      Model.toReal cost.values[i.val] +
        ((caps[i.val] : ℝ) - Model.toReal next.values[i.val]) ≤
          (caps[i.val] : ℝ) - Model.toReal spent.values[i.val] := by
  obtain ⟨hs,hc,hn,hd,hv⟩ := spent.addWithin_sound cost next caps delta h
  have hspent := spent.fits_mixture_coordinate caps delta hs i
  have hcost := cost.fits_mixture_coordinate caps delta hc i
  have hnext := next.fits_mixture_coordinate caps delta hn i
  refine ⟨hn,hcost.1,hd,hcost.2.1,?_⟩
  rw [hv i] at hnext ⊢
  exact addRenyi_spent_le _ _ hspent.2.1 hcost.2.1 hnext.2.1 _

/-- Select one certified curve per direction before tabulation. -/
def DirectionalGuarantee.mixtureTable (g : DirectionalGuarantee)
    (orders : Array Numerics.Binary64) : Option (RenyiTable orders) := do
  let b ← g.compositionRenyi
  b.tabulate orders

theorem DirectionalGuarantee.mixtureTable_sound (g : DirectionalGuarantee)
    (orders : Array Numerics.Binary64) (p q : Law A) (hg : g.Holds p q)
    (hp : p.IsProbability) (hq : q.IsProbability) (t : RenyiTable orders)
    (ht : g.mixtureTable orders = some t) : t.Holds p q := by
  cases hb : g.compositionRenyi with
  | none => simp [DirectionalGuarantee.mixtureTable,hb] at ht
  | some b =>
    exact b.tabulate_sound orders t p q (g.compositionRenyi_sound p q hg hp hq b hb)
      (by simpa [DirectionalGuarantee.mixtureTable,hb] using ht)

/-- Reuse the exact native curve and the existing table representation.
    No approximate-mixture certificate enters a finite-cap exact filter. -/
def DirectionalGuarantee.exactTable (g : DirectionalGuarantee)
    (orders : Array Numerics.Binary64) : Option (RenyiTable orders) := do
  let c ← g.exactRenyi
  let values ← c orders
  return ⟨values,0⟩

theorem DirectionalGuarantee.exactTable_sound (g : DirectionalGuarantee)
    (orders : Array Numerics.Binary64) (p q : Law A)
    (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (t : RenyiTable orders) (ht : g.exactTable orders = some t) :
    t.Holds p q := by
  unfold DirectionalGuarantee.exactTable at ht
  cases hc : g.exactRenyi with
  | none => simp [hc] at ht
  | some c =>
    cases hv : c orders with
    | none => simp [hc,hv] at ht
    | some values =>
      have he : (⟨values,0⟩ : RenyiTable orders) = t := by simpa [hc,hv] using ht
      subst t
      let b : RenyiRepresentation := ⟨c,0,none⟩
      have hb : b.Holds p q := by
        change WithMixture 0 p q (RenyiCoreHolds c)
        exact ⟨le_rfl,by decide,by simpa using g.exactRenyi_sound p q hg hp hq c hc⟩
      exact b.tabulate_sound orders _ p q hb (by simp [b,RenyiRepresentation.tabulate,hv])

/-- A filter always owns two concrete tables. Other MultiDP certificates
    belong to independent accounting, not finite-grid admission. -/
abbrev RDPFilterState (orders : Array Numerics.Binary64) := RenyiTable orders × RenyiTable orders

def RenyiTable.zero (orders : Array Numerics.Binary64) : RenyiTable orders :=
  ⟨Vector.ofFn (fun _ => Model.posZero FloatFormat.binary64),0⟩

def RDPFilterState.zero (orders : Array Numerics.Binary64) : RDPFilterState orders :=
  (RenyiTable.zero orders,RenyiTable.zero orders)

def RDPFilterState.directionTable {orders : Array Numerics.Binary64}
    (s : RDPFilterState orders) (reverse : Bool) : RenyiTable orders :=
  if reverse then s.2 else s.1

/-- Both directional updates succeed atomically or the query is rejected. -/
def RDPFilterState.addRDPWithin {orders : Array Numerics.Binary64}
    (s : RDPFilterState orders) (g : PrivacyGuarantee)
    (caps : Vector Rat orders.size) (delta : Rat) : Option (RDPFilterState orders) := do
  let g := g.withPureZCDP
  let fc ← g.forward.mixtureTable orders
  let rc ← g.reverse.mixtureTable orders
  let f ← s.1.addWithin fc caps delta
  let r ← s.2.addWithin rc caps delta
  return (f,r)

/-- Validate the public order grid and initial budget once. -/
def exactRDPInitial (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size) (delta : Rat := 0) :
    Option (RDPFilterState orders) := do
  if delta < 0 || delta ≥ 1 || orders.isEmpty || !(orders.all fun a => match Model.toRat? a with
      | some r => decide (1 < r)
      | none => false) then none else
    if (RenyiTable.zero orders).fits caps delta then some (RDPFilterState.zero orders) else none

/-- Extract the accounting premises from the actual checked initialization. -/
theorem exactRDPInitial_sound {orders : Array Numerics.Binary64} {caps : Vector Rat orders.size}
    {delta : Rat} {s : RDPFilterState orders} (h : exactRDPInitial orders caps delta = some s) :
    0 ≤ delta ∧ delta < 1 ∧ (RenyiTable.zero orders).fits caps delta = true ∧
      s = RDPFilterState.zero orders := by
  by_cases nonneg : 0 ≤ delta
  · by_cases strict : delta < 1
    · by_cases fit : (RenyiTable.zero orders).fits caps delta = true
      · refine ⟨nonneg,strict,fit,?_⟩
        unfold exactRDPInitial at h
        split at h
        · contradiction
        · simpa [fit,eq_comm] using h
      · unfold exactRDPInitial at h
        split at h <;> simp_all
    · simp [exactRDPInitial,le_of_not_gt strict] at h
  · simp [exactRDPInitial,lt_of_not_ge nonneg] at h

/-- A successful atomic charge exposes the selected directional update. -/
theorem RDPFilterState.addRDPWithin_step {orders : Array Numerics.Binary64}
    (s next : RDPFilterState orders) (g : PrivacyGuarantee)
    (caps : Vector Rat orders.size) (delta : Rat)
    (h : s.addRDPWithin g caps delta = some next) (reverse : Bool) :
    ∃ cost : RenyiTable orders,
      (if reverse then g.withPureZCDP.reverse else g.withPureZCDP.forward).mixtureTable orders = some cost ∧
      (s.directionTable reverse).addWithin cost caps delta = some (next.directionTable reverse) := by
  cases hfc : g.withPureZCDP.forward.mixtureTable orders with
  | none => simp [RDPFilterState.addRDPWithin,hfc] at h
  | some fc =>
    cases hrc : g.withPureZCDP.reverse.mixtureTable orders with
    | none => simp [RDPFilterState.addRDPWithin,hfc,hrc] at h
    | some rc =>
      cases hf : s.1.addWithin fc caps delta with
      | none => simp [RDPFilterState.addRDPWithin,hfc,hrc,hf] at h
      | some f =>
        cases hr : s.2.addWithin rc caps delta with
        | none => simp [RDPFilterState.addRDPWithin,hfc,hrc,hr] at h
        | some r =>
          have he : (f,r) = next := by
            simpa [RDPFilterState.addRDPWithin,hfc,hrc,hf,hr] using h
          subst next
          cases reverse
          · exact ⟨fc,hfc,hf⟩
          · exact ⟨rc,hrc,hr⟩

/-- Report the declared cap, rather than the data-dependent spent budget. -/
def renyiCapTable (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size) :
    RenyiTable orders :=
  ⟨Vector.ofFn (fun i => Numerics.roundUp caps[i.val]),0⟩

theorem renyiCapTable_sound (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size)
    (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (hn : ∀ i : Fin orders.size, 0 ≤ caps[i.val])
    (hm : ∀ (i : Fin orders.size) (a : Rat), Model.toRat? orders[i] = some a → 1 < a →
      (∑' x, p x^(a : ℝ)*q x^(1-(a : ℝ))) ≤
        ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(caps[i.val] : ℝ)))) :
    (renyiCapTable orders caps).Holds p q := by
  change WithMixture 0 p q (RenyiCoreHolds (tableCurve orders (renyiCapTable orders caps).values))
  refine ⟨le_rfl,by decide,?_⟩
  change RenyiCoreHolds _ p q
  refine ⟨fun x => ⟨p.point_ne_top hp x,q.point_ne_top hq x⟩,?_⟩
  intro xs ys hy j a ha ha1
  by_cases he : orders = xs
  · subst xs
    have hv : (renyiCapTable orders caps).values = ys := by simpa [tableCurve] using hy
    subst ys
    dsimp only
    rw [show (renyiCapTable orders caps).values[j.val] = Numerics.roundUp caps[j.val] by
      simp [renyiCapTable]]
    refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),
      (show (0 : EReal) ≤ ((caps[j.val] : ℝ) : EReal) by exact_mod_cast hn j).trans
        (Numerics.roundUp_sound _),?_⟩
    intro g hg
    have hle : (caps[j.val] : ℝ) ≤ g := by
      exact_mod_cast (Numerics.roundUp_sound caps[j.val]).trans hg
    have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    exact (hm j a ha ha1).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ha'.le))))
  · simp [tableCurve,he] at hy

/-- Remaining mixture slack after spending a public prefix. -/
def remainingMixtureSlack (cap spent : Rat) : Rat :=
  (cap-spent)/(1-spent)

theorem remainingMixtureSlack_valid (cap spent : Rat)
    (hc : spent ≤ cap) (hcap : cap < 1) :
    0 ≤ remainingMixtureSlack cap spent ∧ remainingMixtureSlack cap spent ≤ 1 := by
  have hp : 0 < 1-spent := by linarith
  refine ⟨div_nonneg (sub_nonneg.mpr hc) hp.le,?_⟩
  exact (div_le_iff₀ hp).mpr (by linarith)

theorem remainingMixtureSlack_charge (cap spent cost : Rat)
    (hs' : spent ≤ cap)
    (hn : productSlack spent cost ≤ cap) (hd : cap < 1) :
    productSlack cost (remainingMixtureSlack cap (productSlack spent cost)) =
      remainingMixtureSlack cap spent := by
  have hp : 0 < 1-spent := by linarith
  have hq : 0 < 1-productSlack spent cost := by linarith
  have he : 1-productSlack spent cost = (1-spent)*(1-cost) := by
    unfold productSlack
    ring
  have hk : 1-cost ≠ 0 := by
    intro hz
    rw [he,hz,mul_zero] at hq
    exact (lt_irrefl 0) hq
  unfold remainingMixtureSlack
  rw [he]
  unfold productSlack
  field_simp [ne_of_gt hp,hk]
  ring

/-- The directional budget invariant shared by sequential and concurrent
    filters. Successful charges already validate both directional tables. -/
def RDPFilterState.Valid {orders : Array Numerics.Binary64}
    (s : RDPFilterState orders) (caps : Vector Rat orders.size) (delta : Rat)
    (reverse : Bool) : Prop := (s.directionTable reverse).fits caps delta = true

noncomputable def RDPFilterState.potential {orders : Array Numerics.Binary64}
    (s : RDPFilterState orders) (caps : Vector Rat orders.size) (reverse : Bool)
    (i : RenyiGridIndex orders) : ℝ :=
  ((i.val.2 : ℝ)-1)*((caps[i.val.1.val] : ℝ)-
    Model.toReal (s.directionTable reverse).values[i.val.1.val])

def RDPFilterState.slackLeft {orders : Array Numerics.Binary64}
    (s : RDPFilterState orders) (delta : Rat) (reverse : Bool) : Rat :=
  remainingMixtureSlack delta (s.directionTable reverse).delta

theorem RDPFilterState.zero_valid {orders : Array Numerics.Binary64}
    (caps : Vector Rat orders.size) (delta : Rat) (reverse : Bool)
    (h : (RenyiTable.zero orders).fits caps delta = true) :
    (RDPFilterState.zero orders).Valid caps delta reverse := by
  cases reverse <;> exact h

theorem RDPFilterState.zero_potential {orders : Array Numerics.Binary64}
    (caps : Vector Rat orders.size) (reverse : Bool) (i : RenyiGridIndex orders) :
    (RDPFilterState.zero orders).potential caps reverse i = ((i.val.2 : ℝ)-1)*(caps[i.val.1.val] : ℝ) := by
  cases reverse <;> simp [RDPFilterState.potential,RDPFilterState.directionTable,
    RDPFilterState.zero,RenyiTable.zero,Model.toReal_posZero]

theorem RDPFilterState.zero_slack {orders : Array Numerics.Binary64}
    (delta : Rat) (reverse : Bool) : (RDPFilterState.zero orders).slackLeft delta reverse = delta := by
  cases reverse <;> simp [RDPFilterState.slackLeft,RDPFilterState.directionTable,
    RDPFilterState.zero,RenyiTable.zero,remainingMixtureSlack]

theorem RenyiTable.zero_caps_nonneg {orders : Array Numerics.Binary64}
    (caps : Vector Rat orders.size) (delta : Rat)
    (h : (RenyiTable.zero orders).fits caps delta = true) (i : Fin orders.size) :
    0 ≤ caps[i.val] := by
  have hb := ((RenyiTable.zero orders).fits_mixture_coordinate caps delta h i).2.2.2
  simp [RenyiTable.zero,Model.toReal_posZero] at hb
  exact_mod_cast hb

theorem RDPFilterState.valid_sound {orders : Array Numerics.Binary64}
    (s : RDPFilterState orders) (caps : Vector Rat orders.size) (delta : Rat) (reverse : Bool)
    (hd : delta < 1) (hs : s.Valid caps delta reverse) :
    (∀ i, 0 ≤ s.potential caps reverse i) ∧
      0 ≤ s.slackLeft delta reverse ∧ s.slackLeft delta reverse ≤ 1 := by
  let t := s.directionTable reverse
  have ht : t.fits caps delta = true := hs
  have hsl := t.fits_slack caps delta ht
  refine ⟨?_,remainingMixtureSlack_valid delta t.delta hsl.2 hd⟩
  intro i
  have hc := t.fits_mixture_coordinate caps delta ht i.val.1
  exact mul_nonneg (sub_nonneg.mpr i.order_gt_one.le) (sub_nonneg.mpr hc.2.2.2)

theorem RDPFilterState.addRDPWithin_budget {orders : Array Numerics.Binary64}
    (s next : RDPFilterState orders) (g : PrivacyGuarantee)
    (caps : Vector Rat orders.size) (delta : Rat) (reverse : Bool)
    (hd : delta < 1) (h : s.addRDPWithin g caps delta = some next) :
    ∃ cost : RenyiTable orders,
      (if reverse then g.withPureZCDP.reverse else g.withPureZCDP.forward).mixtureTable orders = some cost ∧
      cost.fits caps delta = true ∧ next.Valid caps delta reverse ∧
      (∀ i : RenyiGridIndex orders,
        ((i.val.2 : ℝ)-1)*Model.toReal cost.values[i.val.1.val] + next.potential caps reverse i ≤
          s.potential caps reverse i) ∧
      productSlack cost.delta (next.slackLeft delta reverse) = s.slackLeft delta reverse := by
  obtain ⟨cost,hcost,hadd⟩ := s.addRDPWithin_step next g caps delta h reverse
  let spent := s.directionTable reverse
  let out := next.directionTable reverse
  have hadd' : spent.addWithin cost caps delta = some out := hadd
  obtain ⟨hs,hc,hn,hdelta,_⟩ := spent.addWithin_sound cost out caps delta hadd'
  refine ⟨cost,hcost,hc,hn,?_,?_⟩
  · intro i
    have hb := (spent.addWithin_mixture_coordinate cost out caps delta hadd' i.val.1).2.2.2.2
    change ((i.val.2 : ℝ)-1)*Model.toReal cost.values[i.val.1.val] +
      ((i.val.2 : ℝ)-1)*((caps[i.val.1.val] : ℝ)-Model.toReal out.values[i.val.1.val]) ≤
      ((i.val.2 : ℝ)-1)*((caps[i.val.1.val] : ℝ)-Model.toReal spent.values[i.val.1.val])
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr i.order_gt_one.le)
  · have hs' := spent.fits_slack caps delta hs
    have ho := out.fits_slack caps delta hn
    change productSlack cost.delta (remainingMixtureSlack delta out.delta) =
      remainingMixtureSlack delta spent.delta
    rw [hdelta]
    exact remainingMixtureSlack_charge delta spent.delta cost.delta hs'.2 (hdelta ▸ ho.2) hd

def exactRDPFilterMap (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size)
    (covers : T → Bool) (d : T) (delta : Rat := 0) : Option PrivacyGuarantee :=
  if covers d then some (.symmetric {renyi := some ({ renyiCapTable orders caps with delta := delta }).representation})
  else none

/-- Scalar mixture allocations add their cost and multiply their good weights. -/
def scalarMixtureTotal : List (Rat × Rat) → Rat × Rat
  | [] => (0,0)
  | b::rest =>
    let t := scalarMixtureTotal rest
    (b.1+t.1,productSlack b.2 t.2)

theorem scalarMixtureTotal_valid (slots : List (Rat × Rat))
    (h : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1) :
    0 ≤ (scalarMixtureTotal slots).1 ∧
      0 ≤ (scalarMixtureTotal slots).2 ∧ (scalarMixtureTotal slots).2 ≤ 1 := by
  induction slots with
  | nil => exact ⟨le_rfl,le_rfl,by decide⟩
  | cons b rest ih =>
    have hb := h b (by simp)
    have ht := ih (fun c hc => h c (by simp [hc]))
    refine ⟨add_nonneg hb.1 ht.1,?_,?_⟩
    · change 0 ≤ productSlack b.2 (scalarMixtureTotal rest).2
      unfold productSlack
      nlinarith [mul_nonneg hb.2.1 (sub_nonneg.mpr ht.2.2)]
    · change productSlack b.2 (scalarMixtureTotal rest).2 ≤ 1
      unfold productSlack
      nlinarith [mul_nonneg (sub_nonneg.mpr hb.2.2) (sub_nonneg.mpr ht.2.2)]

/-- A finite list of allocations with positive good weights retains
    positive good weight. -/
theorem scalarMixtureTotal_lt_one (slots : List (Rat × Rat))
    (h : ∀ b ∈ slots, b.2 < 1) : (scalarMixtureTotal slots).2 < 1 := by
  induction slots with
  | nil => decide
  | cons b rest ih =>
    have hb := h b (by simp)
    have ht := ih (fun c hc => h c (by simp [hc]))
    change productSlack b.2 (scalarMixtureTotal rest).2 < 1
    unfold productSlack
    nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr ht)]

/-- A fixed allocation may exceed the actual charge; unused capacity
    is discarded. Express this in the same coordinates as scalarBudgetCharge. -/
theorem fixedScalarCharge_sound (admit : (Rat × Rat) → I → Bool)
    (cost : I → Rat × Rat) (slots next : List (Rat × Rat)) (i : I)
    (hv : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1)
    (hfit : ∀ b i, admit b i = true → (cost i).1 ≤ b.1 ∧ (cost i).2 ≤ b.2)
    (h : fixedSlotCharge admit slots i = some next) :
    (∀ b ∈ next, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1) ∧
      (cost i).1 + (scalarMixtureTotal next).1 ≤ (scalarMixtureTotal slots).1 ∧
      productSlack (cost i).2 (scalarMixtureTotal next).2 ≤ (scalarMixtureTotal slots).2 := by
  obtain ⟨b,rfl,hb⟩ := fixedSlotCharge_sound admit slots next i h
  have hn : ∀ c ∈ next, 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ 1 :=
    fun c hc => hv c (by simp [hc])
  have hf := hfit b i hb
  refine ⟨hn,add_le_add hf.1 le_rfl,?_⟩
  change productSlack (cost i).2 (scalarMixtureTotal next).2 ≤
    productSlack b.2 (scalarMixtureTotal next).2
  unfold productSlack
  nlinarith [mul_nonneg (sub_nonneg.mpr hf.2)
    (sub_nonneg.mpr (scalarMixtureTotal_valid next hn).2.2)]

/-- Translate the rational accounting inequalities into the multiplicative
    factors used by concurrent DP and Rényi composition. -/
theorem scalarCharge_weight_le (r c next : Rat × Rat)
    (hc : 0 ≤ c.2 ∧ c.2 ≤ 1) (hn : 0 ≤ next.2 ∧ next.2 ≤ 1)
    (h : productSlack c.2 next.2 ≤ r.2) :
    1-slack r.2 ≤ (1-slack c.2)*(1-slack next.2) := by
  rw [← productSlack_weight _ _ hc.1 hc.2 hn.1 hn.2]
  exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (by exact_mod_cast h)) _

theorem scalarCharge_exp_le (r c next : Rat × Rat) (w : ℝ) (hw : 0 ≤ w)
    (h : c.1+next.1 ≤ r.1) :
    ENNReal.ofReal (Real.exp ((c.1 : ℝ)*w)) *
      ENNReal.ofReal (Real.exp ((next.1 : ℝ)*w)) ≤
        ENNReal.ofReal (Real.exp ((r.1 : ℝ)*w)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,← add_mul]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hw))

/-- Fixed slots use exactly the same directional mixture selection as the
    finite-grid accountant. A reporting predicate may use a different
    certificate, and must not serve as the strong protocol admission rule. -/
def fixedApproxRenyiAllows (order : Numerics.Binary64) (b : Rat × Rat)
    (g : PrivacyGuarantee) : Bool :=
  let g := g.withPureZCDP
  let caps : Vector Rat 1 := ⟨#[b.1],rfl⟩
  decide (b.2 < 1) &&
    ((g.forward.mixtureTable #[order]).any (fun t => t.fits caps b.2) &&
      (g.reverse.mixtureTable #[order]).any (fun t => t.fits caps b.2))

theorem fixedApproxRenyiAllows_step (order : Numerics.Binary64) (b : Rat × Rat)
    (g : PrivacyGuarantee) (h : fixedApproxRenyiAllows order b g = true)
    (reverse : Bool) :
    ∃ t : RenyiTable #[order],
      (if reverse then g.withPureZCDP.reverse else g.withPureZCDP.forward).mixtureTable #[order] = some t ∧
      t.fits (⟨#[b.1],rfl⟩ : Vector Rat 1) b.2 = true := by
  have hh := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
  cases reverse
  · cases ht : g.withPureZCDP.forward.mixtureTable #[order] with
    | none => simp [ht] at hh
    | some t => exact ⟨t,ht,by simpa [ht] using hh.1⟩
  · cases ht : g.withPureZCDP.reverse.mixtureTable #[order] with
    | none => simp [ht] at hh
    | some t => exact ⟨t,ht,by simpa [ht] using hh.2⟩

/-- The selected singleton table supplies the ordinary one-shot
    certificate as well as the strong protocol witness. -/
theorem RenyiTable.fits_singleton_sound (order : Numerics.Binary64)
    (t : RenyiTable #[order]) (b : Rat × Rat) (alpha : Rat)
    (ha : Model.toRat? order = some alpha) (ha1 : 1 < alpha)
    (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (ht : t.Holds p q) (hfit : t.fits (⟨#[b.1],rfl⟩ : Vector Rat 1) b.2 = true)
    (hd : b.2 ≤ 1) : WithMixture b.2 p q (RenyiAt alpha b.1) := by
  have hs := t.fits_slack _ _ hfit
  apply WithMixture.weakenSlack _ _ p q _ _ hp hq hs.2 hd
  apply WithMixture.imp _ _ _ _ _ ht
  intro pg qg hg
  change RenyiCoreHolds (tableCurve #[order] t.values) pg qg at hg
  have hf := t.fits_mixture_coordinate _ _ hfit (0 : Fin 1)
  have he : tableCurve #[order] t.values #[order] = some t.values := by simp [tableCurve]
  have hm := hg.2 #[order] t.values he (0 : Fin 1) alpha ha ha1
  have hfinite : Model.isFinite t.values[0] = true := hf.2.1
  have hle : Model.toEReal t.values[0] ≤ ((b.1 : ℝ) : EReal) := by
    rw [Model.toEReal_eq_coe_toReal_of_isFinite _ hfinite]
    exact_mod_cast (show Model.toReal t.values[0] ≤ (b.1 : ℝ) from hf.2.2.2)
  exact hm.2.2 _ hle

def fixedApproxRenyiMap (order : Numerics.Binary64) (covers : T → Bool)
    (slots : List (Rat × Rat)) (d : T) : Option PrivacyGuarantee :=
  let b := scalarMixtureTotal slots
  let t := { renyiCapTable #[order] ⟨#[b.1],rfl⟩ with delta := b.2 }
  if covers d then some (.symmetric {renyi := some t.representation}) else none

/-- Decode the finite approximate-DP certificate without rounding. -/
def DirectionalGuarantee.approxDPCost (g : DirectionalGuarantee) : Option (Rat × Rat) := do
  let b ← g.approxDP
  let e ← Model.toRat? b.epsilon
  return (e,b.delta)

theorem DirectionalGuarantee.approxDPCost_sound (g : DirectionalGuarantee)
    (p q : Law A) (hg : g.Holds p q) (c : Rat × Rat)
    (hc : g.approxDPCost = some c) :
    (0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ 1) ∧ ApproxDPBound c.1 c.2 p q := by
  cases hb : g.approxDP with
  | none => simp [DirectionalGuarantee.approxDPCost,hb] at hc
  | some b =>
    cases he : Model.toRat? b.epsilon with
    | none => simp [DirectionalGuarantee.approxDPCost,hb,he] at hc
    | some e =>
      have hpair : (e,b.delta) = c := by
        simpa [DirectionalGuarantee.approxDPCost,hb,he] using hc
      subst c
      have h := hg.1 b hb
      have hreal := decode_epsilon _ _ he
      have hn : 0 ≤ e := by
        have hnonneg := h.2.1
        rw [hreal] at hnonneg
        exact_mod_cast hnonneg
      exact ⟨⟨hn,h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2 (e : ℝ) hreal.le⟩

/-- Both directional certificates must cover the admitted query. -/
def PrivacyGuarantee.approxDPCost (g : PrivacyGuarantee) : Option (Rat × Rat) := do
  let f ← g.forward.approxDPCost
  let r ← g.reverse.approxDPCost
  return (max f.1 r.1,max f.2 r.2)

theorem PrivacyGuarantee.approxDPCost_sound (g : PrivacyGuarantee)
    (p q : Law A) (hg : g.Holds p q) (c : Rat × Rat)
    (hc : g.approxDPCost = some c) :
    (0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ 1) ∧
      ApproxDPBound c.1 c.2 p q ∧ ApproxDPBound c.1 c.2 q p := by
  cases hf : g.forward.approxDPCost with
  | none => simp [PrivacyGuarantee.approxDPCost,hf] at hc
  | some f =>
    cases hr : g.reverse.approxDPCost with
    | none => simp [PrivacyGuarantee.approxDPCost,hf,hr] at hc
    | some r =>
      have he : (max f.1 r.1,max f.2 r.2) = c := by
        simpa [PrivacyGuarantee.approxDPCost,hf,hr] using hc
      subst c
      have hF := g.forward.approxDPCost_sound p q hg.1 f hf
      have hR := g.reverse.approxDPCost_sound q p hg.2 r hr
      exact ⟨⟨hF.1.1.trans (le_max_left _ _),hF.1.2.1.trans (le_max_left _ _),
          max_le hF.1.2.2 hR.1.2.2⟩,
        ApproxDPBound.weaken _ _ _ _ _ _ hF.2 (le_max_left _ _) (le_max_left _ _),
        ApproxDPBound.weaken _ _ _ _ _ _ hR.2 (le_max_right _ _) (le_max_right _ _)⟩

private theorem DirectionalGuarantee.approxDPCost_of_pureBound (g : DirectionalGuarantee)
    (e : Rat) (h : g.pureBound = some e) : g.approxDPCost = some (e,0) := by
  cases hb : g.approxDP with
  | none => simp [DirectionalGuarantee.pureBound,hb] at h
  | some b =>
    by_cases hd : b.delta = 0
    · have he : Model.toRat? b.epsilon = some e := by
        simpa [DirectionalGuarantee.pureBound,hb,hd] using h
      simp [DirectionalGuarantee.approxDPCost,hb,he,hd]
    · simp [DirectionalGuarantee.pureBound,hb,hd] at h

private theorem PrivacyGuarantee.approxDPCost_of_finitePureCost (g : PrivacyGuarantee)
    (e : Rat) (h : g.finitePureCost = some e) : g.approxDPCost = some (e,0) := by
  cases hf : g.forward.pureBound with
  | none => simp [PrivacyGuarantee.finitePureCost,hf] at h
  | some f =>
    cases hr : g.reverse.pureBound with
    | none => simp [PrivacyGuarantee.finitePureCost,hf,hr] at h
    | some r =>
      have he : max f r = e := by
        simpa [PrivacyGuarantee.finitePureCost,hf,hr] using h
      simp [PrivacyGuarantee.approxDPCost,
        g.forward.approxDPCost_of_pureBound f hf,g.reverse.approxDPCost_of_pureBound r hr,he]

theorem PrivacyGuarantee.finitePureCost_sound (g : PrivacyGuarantee)
    (p q : Law A) (hg : g.Holds p q) (e : Rat) (he : g.finitePureCost = some e) :
    0 ≤ e ∧
      (∀ a, p a ≤ ENNReal.ofReal (Real.exp (e : ℝ)) * q a) ∧
      (∀ a, q a ≤ ENNReal.ofReal (Real.exp (e : ℝ)) * p a) := by
  have h := g.approxDPCost_sound p q hg (e,0) (g.approxDPCost_of_finitePureCost e he)
  refine ⟨h.1.1,?_,?_⟩
  · intro a
    apply Law.point_le_mul p q _
    simpa [ApproxDPBound,slack] using h.2.1
  · intro a
    apply Law.point_le_mul q p _
    simpa [ApproxDPBound,slack] using h.2.2

/-- Convert exact accounting coordinates into the public certificate. -/
theorem ApproxDPBound.roundUp (e d : Rat) (p q : Law A)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hd1 : d ≤ 1) (h : ApproxDPBound e d p q) :
    (⟨Numerics.roundUp e,d⟩ : ApproxDP).Holds p q := by
  refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),
    (show (0 : EReal) ≤ ((e : ℝ) : EReal) by exact_mod_cast he).trans
      (Numerics.roundUp_sound _),hd,hd1,?_⟩
  intro t ht event
  have ht' : (e : ℝ) ≤ t := by
    exact_mod_cast (Numerics.roundUp_sound e).trans ht
  exact (h event).trans (add_le_add
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ht')) le_rfl) le_rfl)

def approxDPBudgetMap (covers : T → Bool) (budget : Rat × Rat) (d : T) :
    Option PrivacyGuarantee :=
  if covers d then some (PrivacyGuarantee.symmetric
    {approxDP := some ⟨Numerics.roundUp budget.1,budget.2⟩}) else none

/-- Extract a symmetric approximate-zCDP certificate from the two
    directional certificates, including the existing pure-DP conversion. -/
def PrivacyGuarantee.approxZCDPCost (g : PrivacyGuarantee) : Option ZCDPRepresentation := do
  let g := g.withPureZCDP
  let f ← g.forward.zcdp
  let r ← g.reverse.zcdp
  return ⟨max f.rho r.rho,max f.delta r.delta⟩

theorem PrivacyGuarantee.approxZCDPCost_sound (g : PrivacyGuarantee)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (c : ZCDPRepresentation) (hc : g.approxZCDPCost = some c) :
    c.Holds p q ∧ c.Holds q p := by
  have h := g.withPureZCDP_sound p q hg hp hq
  cases hf : g.withPureZCDP.forward.zcdp with
  | none => simp [PrivacyGuarantee.approxZCDPCost,hf] at hc
  | some f =>
    cases hr : g.withPureZCDP.reverse.zcdp with
    | none => simp [PrivacyGuarantee.approxZCDPCost,hf,hr] at hc
    | some r =>
      have he : (⟨max f.rho r.rho,max f.delta r.delta⟩ : ZCDPRepresentation) = c := by
        simpa [PrivacyGuarantee.approxZCDPCost,hf,hr] using hc
      subst c
      have hF := h.1.2.2.2.1 f hf
      have hR := h.2.2.2.2.1 r hr
      have hd := max_le hF.2.2.1 hR.2.2.1
      exact ⟨ZCDPRepresentation.weaken _ _ p q hp hq hF (le_max_left _ _) (le_max_left _ _) hd,
        ZCDPRepresentation.weaken _ _ q p hq hp hR (le_max_right _ _) (le_max_right _ _) hd⟩

/-- Accounting uses exact scalar coordinates, independently of the
    semantic representation used to certify the privacy map. -/
def PrivacyGuarantee.approxZCDPScalarCost (g : PrivacyGuarantee) : Option (Rat × Rat) :=
  g.approxZCDPCost.map fun c => (c.rho,c.delta)

theorem PrivacyGuarantee.approxZCDPScalarCost_sound (g : PrivacyGuarantee)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (c : Rat × Rat) (hc : g.approxZCDPScalarCost = some c) :
    (ZCDPRepresentation.mk c.1 c.2).Holds p q ∧
      (ZCDPRepresentation.mk c.1 c.2).Holds q p := by
  cases hb : g.approxZCDPCost with
  | none => simp [PrivacyGuarantee.approxZCDPScalarCost,hb] at hc
  | some b =>
    have he : (b.rho,b.delta) = c := by
      simpa [PrivacyGuarantee.approxZCDPScalarCost,hb] using hc
    subst c
    cases b
    exact g.approxZCDPCost_sound p q hg hp hq _ hb

def exactScalarCost (c : Option (Rat × Rat)) : Option Rat := do
  let b ← c
  if b.2 = 0 then some b.1 else none

theorem exactScalarCost_eq_some (c : Option (Rat × Rat)) (e : Rat) :
    exactScalarCost c = some e ↔ c = some (e,0) := by
  cases c with
  | none => simp [exactScalarCost]
  | some b =>
    obtain ⟨r,d⟩ := b
    by_cases hd : d = 0
    · subst d
      simp [exactScalarCost]
    · simp [exactScalarCost,hd]

/-- Exact costs are the zero-slack restriction of the same extractor. -/
def PrivacyGuarantee.finiteZCDPCost (g : PrivacyGuarantee) : Option Rat :=
  exactScalarCost g.approxZCDPScalarCost

theorem PrivacyGuarantee.finiteZCDPCost_sound (g : PrivacyGuarantee)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (e : Rat) (he : g.finiteZCDPCost = some e) :
    ZCDP.Holds e p q ∧ ZCDP.Holds e q p := by
  have hc := (exactScalarCost_eq_some g.approxZCDPScalarCost e).mp he
  obtain ⟨hf,hr⟩ := g.approxZCDPScalarCost_sound p q hg hp hq (e,0) hc
  exact ⟨by simpa using hf.2.2.2,by simpa using hr.2.2.2⟩

def ZCDPRepresentation.Valid (b : ZCDPRepresentation) : Prop :=
  0 ≤ b.rho ∧ 0 ≤ b.delta ∧ b.delta ≤ 1

/-- Shared scalar admission arithmetic for ordinary approximate DP and
    approximate zCDP. Unit slack is unsupported because the remaining
    slack would require division by zero. -/
def scalarBudgetCharge (r c : Rat × Rat) : Option (Rat × Rat) :=
  if 0 ≤ c.1 ∧ c.1 ≤ r.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ r.2 ∧ r.2 < 1 then
    some (r.1-c.1,(r.2-c.2)/(1-c.2))
  else none

theorem scalarBudgetCharge_sound (r c next : Rat × Rat)
    (h : scalarBudgetCharge r c = some next) :
    (0 ≤ next.1 ∧ 0 ≤ next.2 ∧ next.2 ≤ 1) ∧
      c.1+next.1 = r.1 ∧ productSlack c.2 next.2 = r.2 := by
  unfold scalarBudgetCharge at h
  split at h
  next hc =>
    have he := Option.some.inj h
    subst next
    have hp : 0 < 1-c.2 := by linarith [hc.2.2.2.1,hc.2.2.2.2]
    refine ⟨⟨sub_nonneg.mpr hc.2.1,
      div_nonneg (sub_nonneg.mpr hc.2.2.2.1) hp.le,?_⟩,?_,?_⟩
    · apply (div_le_iff₀ hp).mpr
      linarith [hc.2.2.2.2]
    · dsimp
      ring
    · dsimp [productSlack]
      field_simp [ne_of_gt hp]; ring
  next => contradiction

/-- Native scalar accounting stores remaining additive budget and the
    product of accepted good masses. The fixed minimum is one minus the
    declared slack cap. -/
def scalarMassCharge (minimum : Rat) (r c : Rat × Rat) : Option (Rat × Rat) :=
  let next := r.2*(1-c.2)
  if 0 ≤ c.1 ∧ c.1 ≤ r.1 ∧ 0 ≤ c.2 ∧ minimum ≤ next then
    some (r.1-c.1,next)
  else none

/-- Projection to the residual slack coordinates used by the proofs. -/
def scalarMassRemaining (minimum : Rat) (r : Rat × Rat) : Rat × Rat :=
  (r.1,1-minimum/r.2)

theorem scalarMassCharge_valid (minimum : Rat) (r c next : Rat × Rat)
    (hr : 0 < minimum ∧ minimum ≤ r.2 ∧ r.2 ≤ 1)
    (h : scalarMassCharge minimum r c = some next) :
    0 < minimum ∧ minimum ≤ next.2 ∧ next.2 ≤ 1 := by
  unfold scalarMassCharge at h
  dsimp only at h
  split at h
  next hc =>
    cases h
    refine ⟨hr.1,hc.2.2.2,?_⟩
    have hp : 0 ≤ r.2 := by linarith [hr.1,hr.2.1]
    change r.2*(1-c.2) ≤ 1
    nlinarith [mul_nonneg hp hc.2.2.1,hr.2.2]
  next => contradiction

/-- Both representations make the same public admission decision and
    conserve exactly the same remaining budget. -/
theorem scalarMassCharge_refines (minimum : Rat) (r c : Rat × Rat)
    (hr : 0 < minimum ∧ minimum ≤ r.2 ∧ r.2 ≤ 1) :
    (scalarMassCharge minimum r c).map (scalarMassRemaining minimum) =
      scalarBudgetCharge (scalarMassRemaining minimum r) c := by
  have hp : 0 < r.2 := lt_of_lt_of_le hr.1 hr.2.1
  have hlt : 1-minimum/r.2 < 1 := by linarith [div_pos hr.1 hp]
  have hfit : minimum ≤ r.2*(1-c.2) ↔ c.2 ≤ 1-minimum/r.2 := by
    constructor
    · intro h
      have h' := (div_le_iff₀ hp).mpr (show minimum ≤ (1-c.2)*r.2 by simpa [mul_comm] using h)
      linarith
    · intro h
      have h' := (div_le_iff₀ hp).mp (show minimum/r.2 ≤ 1-c.2 by linarith)
      simpa [mul_comm] using h'
  unfold scalarMassCharge scalarBudgetCharge
  dsimp only
  split
  next hf =>
    have hc := hfit.mp hf.2.2.2
    have hcp : 0 < 1-c.2 := by linarith
    have hf' : 0 ≤ c.1 ∧ c.1 ≤ r.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ 1-minimum/r.2 ∧
        1-minimum/r.2 < 1 := ⟨hf.1,hf.2.1,hf.2.2.1,hc,hlt⟩
    split
    next _ =>
      apply congrArg some
      apply Prod.ext
      · rfl
      · change 1-minimum/(r.2*(1-c.2)) = (1-minimum/r.2-c.2)/(1-c.2)
        field_simp [ne_of_gt hp,ne_of_gt hcp]
        ring
    next hn => exact (hn hf').elim
  next hf =>
    split
    next hs =>
      have hs' : 0 ≤ c.1 ∧ c.1 ≤ r.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ 1-minimum/r.2 ∧
          1-minimum/r.2 < 1 := hs
      exact (hf ⟨hs'.1,hs'.2.1,hs'.2.2.1,hfit.mpr hs'.2.2.2.1⟩).elim
    next _ => rfl

def scalarSlotAllows (b : Rat × Rat) (cost : Option (Rat × Rat)) : Bool :=
  match cost with
  | none => false
  | some c => decide (c.1 ≤ b.1 ∧ c.2 ≤ b.2)

/-- Native concurrent fixed slots have positive good weight. The guard
    ensures that even hypothetical admission states cannot admit a cost
    for which the strong-mixture premise is unavailable. -/
def fixedScalarSlotAllows (b : Rat × Rat) (cost : Option (Rat × Rat)) : Bool :=
  decide (b.2 < 1) && scalarSlotAllows b cost

theorem fixedScalarSlotAllows_eq (b : Rat × Rat) (cost : Option (Rat × Rat))
    (h : b.2 < 1) : fixedScalarSlotAllows b cost = scalarSlotAllows b cost := by
  simp [fixedScalarSlotAllows,h]

theorem fixedScalarSlotAllows_sound (b : Rat × Rat) (cost : Option (Rat × Rat))
    (h : fixedScalarSlotAllows b cost = true) :
    ∃ c, cost = some c ∧ c.1 ≤ b.1 ∧ c.2 ≤ b.2 ∧ c.2 < 1 := by
  have hb := Bool.and_eq_true_iff.mp h
  have hd : b.2 < 1 := of_decide_eq_true hb.1
  cases hc : cost with
  | none => simp [scalarSlotAllows,hc] at hb
  | some c =>
    have hf : c.1 ≤ b.1 ∧ c.2 ≤ b.2 := by simpa [scalarSlotAllows,hc] using hb.2
    exact ⟨c,rfl,hf.1,hf.2,hf.2.trans_lt hd⟩

def fixedApproxDPMap (covers : T → Bool) (slots : List (Rat × Rat)) (d : T) :
    Option PrivacyGuarantee :=
  approxDPBudgetMap covers (scalarMixtureTotal slots) d

def approxZCDPBudgetMap (covers : T → Bool) (budget : Rat × Rat) (d : T) :
    Option PrivacyGuarantee :=
  if covers d then some (PrivacyGuarantee.symmetric {zcdp := some ⟨budget.1,budget.2⟩})
  else none

def fixedApproxZCDPMap (covers : T → Bool) (slots : List (Rat × Rat)) (d : T) :
    Option PrivacyGuarantee :=
  approxZCDPBudgetMap covers (scalarMixtureTotal slots) d

/-- A missing or negative certificate cannot contribute a finite total.
    Rational accumulation avoids repeated floating-point rounding. -/
def sumFiniteCosts (cost : T → Option Rat) : List T → Option Rat
  | [] => some 0
  | x::xs => do
    let e ← cost x
    if 0 ≤ e then
      let rest ← sumFiniteCosts cost xs
      some (e+rest)
    else none

theorem sumFiniteCosts_eq (cost : T → Option Rat) (xs : List T) (f : T → Rat)
    (h : ∀ x ∈ xs, cost x = some (f x) ∧ 0 ≤ f x) :
    sumFiniteCosts cost xs = some (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp [sumFiniteCosts,hx.1,hx.2,ht]

/-- Evaluate each curve once per batch, not through a nested chain of
    callbacks. Round each finite sum upward once; unavailable coordinates
    cannot certify a finite bound. -/
def sumExactRenyi (cs : List Curve) : Curve := fun orders => do
  let vs ← cs.mapM (· orders)
  return Vector.ofFn fun i =>
    match sumFiniteCosts (fun v => Model.toRat? v[i.val]) vs with
    | some e => Numerics.roundUp e
    | none => Model.posInf FloatFormat.binary64

theorem sumExactRenyi_coordinate (cs : List Curve) (orders : Array Numerics.Binary64)
    (vs : List (Vector Numerics.Binary64 orders.size))
    (hv : cs.mapM (· orders) = some vs) (i : Fin orders.size)
    (f : Vector Numerics.Binary64 orders.size → Rat)
    (hf : ∀ v ∈ vs, Model.toRat? v[i.val] = some (f v) ∧ 0 ≤ f v)
    (ys : Vector Numerics.Binary64 orders.size) (hy : sumExactRenyi cs orders = some ys) :
    ((((vs.map f).sum : Rat) : ℝ) : EReal) ≤ Model.toEReal ys[i.val] := by
  have hs := sumFiniteCosts_eq (fun v : Vector Numerics.Binary64 orders.size =>
    Model.toRat? v[i.val]) vs f hf
  have he : Vector.ofFn (fun j : Fin orders.size =>
      match sumFiniteCosts (fun v => Model.toRat? v[j.val]) vs with
      | some e => Numerics.roundUp e
      | none => Model.posInf FloatFormat.binary64) = ys := by
    simpa [sumExactRenyi,hv] using hy
  rw [← he,Vector.getElem_ofFn,hs]
  exact Numerics.roundUp_sound _

/-- Accumulate the same public costs as the filter, rejecting missing or
    invalid certificates. Round only when exporting the result. -/
def checkedScalarCost (cost : T → Option (Rat × Rat)) (g : T) : Option (Rat × Rat) := do
  let c ← cost g
  if 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ 1 then some c else none

def sumScalarCosts (cost : T → Option (Rat × Rat)) (gs : List T) : Option (Rat × Rat) :=
  (gs.mapM (checkedScalarCost cost)).map scalarMixtureTotal

theorem sumScalarCosts_eq (cost : T → Option (Rat × Rat)) (gs : List T) (f : T → Rat × Rat)
    (h : ∀ g ∈ gs, cost g = some (f g) ∧
      0 ≤ (f g).1 ∧ 0 ≤ (f g).2 ∧ (f g).2 ≤ 1) :
    sumScalarCosts cost gs = some (scalarMixtureTotal (gs.map f)) := by
  have hm : gs.mapM (checkedScalarCost cost) = some (gs.map f) := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      have hg := h g (by simp)
      have ht := ih (fun x hx => h x (by simp [hx]))
      rw [List.mapM_cons]
      simp [checkedScalarCost,hg.1,hg.2,ht]
  simp [sumScalarCosts,hm]

def sumApproxDPCosts := sumScalarCosts PrivacyGuarantee.approxDPCost

theorem sumApproxDPCosts_eq (gs : List PrivacyGuarantee) (f : PrivacyGuarantee → Rat × Rat)
    (h : ∀ g ∈ gs, g.approxDPCost = some (f g) ∧
      0 ≤ (f g).1 ∧ 0 ≤ (f g).2 ∧ (f g).2 ≤ 1) :
    sumApproxDPCosts gs = some (scalarMixtureTotal (gs.map f)) :=
  sumScalarCosts_eq _ gs f h

private theorem scalarMixtureTotal_exact (gs : List T) (f : T → Rat) :
    scalarMixtureTotal (gs.map fun g => (f g,0)) = ((gs.map f).sum,0) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp [scalarMixtureTotal,ih,productSlack]

/-- Exact scalar accumulation is independent of chronological orientation. -/
theorem scalarMixtureTotal_reverse (xs : List (Rat × Rat)) :
    scalarMixtureTotal xs.reverse = scalarMixtureTotal xs := by
  have appendOne (xs : List (Rat × Rat)) (c : Rat × Rat) :
      scalarMixtureTotal (xs ++ [c]) =
        (c.1+(scalarMixtureTotal xs).1,productSlack c.2 (scalarMixtureTotal xs).2) := by
    induction xs with
    | nil =>
      simp [scalarMixtureTotal,productSlack]
    | cons b xs ih =>
      simp only [List.cons_append,scalarMixtureTotal,ih]
      apply Prod.ext
      · dsimp
        ring
      · dsimp [productSlack]
        ring
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    rw [List.reverse_cons,appendOne,ih]
    rfl

/-- A finite coordinate of the same mixture representation used for
    reporting is a certified scalar moment cost. -/
def RenyiRepresentation.scalarCost (b : RenyiRepresentation)
    (order : Numerics.Binary64) : Option (Rat × Rat) := do
  let v ← b.curve #[order]
  let e ← Model.toRat? v[0]
  return (e,b.delta)

/-- Accumulate directional Rényi representations without intersecting
    approximate curves that may describe different good laws. The existing
    batch curve sum rounds each coordinate once. -/
def sumMixtureRenyi (bs : List RenyiRepresentation) : Option RenyiRepresentation := do
  let total ← sumScalarCosts (fun b => some (0,b.delta)) bs
  return ⟨sumExactRenyi (bs.map (·.curve)),total.2,none⟩

theorem sumMixtureRenyi_eq (bs : List RenyiRepresentation)
    (h : ∀ b ∈ bs, 0 ≤ b.delta ∧ b.delta ≤ 1) :
    sumMixtureRenyi bs = some
      ⟨sumExactRenyi (bs.map (·.curve)),
        (scalarMixtureTotal (bs.map fun b => (0,b.delta))).2,none⟩ := by
  have hs := sumScalarCosts_eq (fun b : RenyiRepresentation => some (0,b.delta))
    bs (fun b => (0,b.delta)) (fun b hb => ⟨rfl,le_rfl,(h b hb).1,(h b hb).2⟩)
  simp [sumMixtureRenyi,hs]

def RealizedPrivacyLoss.pureDP (g : RealizedPrivacyLoss) : Option Rat :=
  exactScalarCost g.approxDP

def RealizedPrivacyLoss.zCDP (g : RealizedPrivacyLoss) : Option Rat :=
  exactScalarCost g.approxZCDP

def realizedCosts (gs : List PrivacyGuarantee) : RealizedPrivacyLoss :=
  let renyi (direction : PrivacyGuarantee → DirectionalGuarantee) : Option RenyiRepresentation := do
    let bs ← gs.mapM fun g => (direction g.withPureZCDP).compositionRenyi
    sumMixtureRenyi bs
  ⟨sumApproxDPCosts gs,
    sumScalarCosts PrivacyGuarantee.approxZCDPScalarCost gs,
    renyi (·.forward),renyi (·.reverse)⟩

/-- Evaluate the public admitted-map ledger in chronological order.
    Missing or failed maps are not silently omitted. -/
def reportBudgetLedger (ledger : List I) (eval : I → Except E PrivacyGuarantee) :
    Except E RealizedPrivacyLoss :=
  (ledger.reverse.mapM eval).map realizedCosts

theorem realizedCosts_approxZCDP (gs : List PrivacyGuarantee) (f : PrivacyGuarantee → Rat × Rat)
    (h : ∀ g ∈ gs, g.approxZCDPScalarCost = some (f g) ∧
      0 ≤ (f g).1 ∧ 0 ≤ (f g).2 ∧ (f g).2 ≤ 1) :
    (realizedCosts gs).approxZCDP = some (scalarMixtureTotal (gs.map f)) :=
  sumScalarCosts_eq _ gs f h

theorem realizedCosts_zCDP (gs : List PrivacyGuarantee) (f : PrivacyGuarantee → Rat)
    (h : ∀ g ∈ gs, g.finiteZCDPCost = some (f g) ∧ 0 ≤ f g) :
    (realizedCosts gs).zCDP = some (gs.map f).sum := by
  have ha := realizedCosts_approxZCDP gs (fun g => (f g,0)) (by
    intro g hg
    exact ⟨(exactScalarCost_eq_some _ _).mp (h g hg).1,(h g hg).2,
      le_rfl,by change (0 : Rat) ≤ 1; decide⟩)
  simp [RealizedPrivacyLoss.zCDP,exactScalarCost,ha,scalarMixtureTotal_exact]

theorem realizedCosts_approxDP (gs : List PrivacyGuarantee) (f : PrivacyGuarantee → Rat × Rat)
    (h : ∀ g ∈ gs, g.approxDPCost = some (f g) ∧
      0 ≤ (f g).1 ∧ 0 ≤ (f g).2 ∧ (f g).2 ≤ 1) :
    (realizedCosts gs).approxDP = some (scalarMixtureTotal (gs.map f)) :=
  sumApproxDPCosts_eq gs f h

theorem realizedCosts_pureDP (gs : List PrivacyGuarantee) (f : PrivacyGuarantee → Rat)
    (h : ∀ g ∈ gs, g.finitePureCost = some (f g) ∧ 0 ≤ f g) :
    (realizedCosts gs).pureDP = some (gs.map f).sum := by
  have ha := realizedCosts_approxDP gs (fun g => (f g,0)) (by
    intro g hg
    exact ⟨g.approxDPCost_of_finitePureCost _ (h g hg).1,(h g hg).2,le_rfl,by change (0 : Rat) ≤ 1; decide⟩)
  simp [RealizedPrivacyLoss.pureDP,exactScalarCost,ha,scalarMixtureTotal_exact]

/-- The directional totals may have different slack. Take their maximum
    only after composition, without changing the constituent mixture witnesses. -/
def RealizedPrivacyLoss.renyiDelta (g : RealizedPrivacyLoss) : Option Rat := do
  let f ← g.forward
  let r ← g.reverse
  return max f.delta r.delta

/-- Read one realized Rényi coordinate and the corresponding mixture slack.
    No optimization over the order or conversion to another measure. -/
def RealizedPrivacyLoss.approxRenyiCost (g : RealizedPrivacyLoss)
    (order : Numerics.Binary64) : Option (Rat × Rat) := do
  let get (b : Option RenyiRepresentation) : Option Rat := do
    let b ← b
    let v ← b.curve #[order]
    let r ← Model.toRat? v[0]
    if 0 ≤ r then some r else none
  return (max (← get g.forward) (← get g.reverse), ← g.renyiDelta)

def RealizedPrivacyLoss.renyiCost (g : RealizedPrivacyLoss)
    (order : Numerics.Binary64) : Option Rat :=
  exactScalarCost (g.approxRenyiCost order)

def RealizedPrivacyLoss.fitsRenyi (g : RealizedPrivacyLoss)
    (order : Numerics.Binary64) (cap : Rat) : Bool :=
  scalarSlotAllows (cap,0) (g.approxRenyiCost order)

private theorem mixtureRenyi_coordinates (bs : List RenyiRepresentation)
    (order : Numerics.Binary64) (f : RenyiRepresentation → Rat × Rat)
    (h : ∀ b ∈ bs, b.scalarCost order = some (f b) ∧
      0 ≤ (f b).1 ∧ 0 ≤ (f b).2 ∧ (f b).2 ≤ 1) :
    ∃ vs : List (Vector Numerics.Binary64 1),
      (bs.map (·.curve)).mapM (· #[order]) = some vs ∧
      sumFiniteCosts (fun v => Model.toRat? v[0]) vs =
        some (scalarMixtureTotal (bs.map f)).1 ∧
      (scalarMixtureTotal (bs.map f)).2 =
        (scalarMixtureTotal (bs.map fun b => (0,b.delta))).2 ∧
      (∀ b ∈ bs, 0 ≤ b.delta ∧ b.delta ≤ 1) := by
  induction bs with
  | nil => exact ⟨[],rfl,rfl,rfl,by simp⟩
  | cons b bs ih =>
    have hb := h b (by simp)
    cases hv : b.curve #[order] with
    | none => simp [RenyiRepresentation.scalarCost,hv] at hb
    | some v =>
      cases hr : Model.toRat? v[0] with
      | none => simp [RenyiRepresentation.scalarCost,hv,hr] at hb
      | some e =>
        have he : (e,b.delta) = f b := by
          simpa [RenyiRepresentation.scalarCost,hv,hr] using hb.1
        have he₁ : e = (f b).1 := congrArg Prod.fst he
        have he₂ : b.delta = (f b).2 := congrArg Prod.snd he
        obtain ⟨vs,hvs,hs,hd,hvalid⟩ := ih (fun x hx => h x (by simp [hx]))
        refine ⟨v::vs,?_,?_,?_,?_⟩
        · rw [List.map_cons,List.mapM_cons]
          simp [hv,hvs]
        · simp [sumFiniteCosts,hr,he₁,hb.2.1,hs,scalarMixtureTotal]
        · simp only [List.map_cons,scalarMixtureTotal]
          rw [← he₂,hd]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rw [he₂]
            exact hb.2.2
          · exact hvalid x hx

/-- The rounded directional curve total dominates the exact scalar total
    at the same order, and preserves the exact mixture slack. -/
theorem sumMixtureRenyi_scalarCost_bound (bs : List RenyiRepresentation)
    (order : Numerics.Binary64) (f : RenyiRepresentation → Rat × Rat)
    (h : ∀ b ∈ bs, b.scalarCost order = some (f b) ∧
      0 ≤ (f b).1 ∧ 0 ≤ (f b).2 ∧ (f b).2 ≤ 1)
    (total : RenyiRepresentation) (ht : sumMixtureRenyi bs = some total)
    (c : Rat × Rat) (hc : total.scalarCost order = some c) :
    (scalarMixtureTotal (bs.map f)).1 ≤ c.1 ∧
      (scalarMixtureTotal (bs.map f)).2 = c.2 := by
  obtain ⟨vs,hvs,hs,hd,hvalid⟩ := mixtureRenyi_coordinates bs order f h
  rw [sumMixtureRenyi_eq bs hvalid] at ht
  have ht' := Option.some.inj ht
  subst total
  let e := (scalarMixtureTotal (bs.map f)).1
  have hc' : (do
      let v ← Model.toRat? (Numerics.roundUp e)
      some (v,(scalarMixtureTotal (bs.map fun b => (0,b.delta))).2)) = some c := by
    have hcoord := hc
    simp [RenyiRepresentation.scalarCost,sumExactRenyi,hvs] at hcoord
    change (do
      let v ← Model.toRat? (match sumFiniteCosts
          (fun v : Vector Numerics.Binary64 1 => Model.toRat? v[0]) vs with
        | some r => Numerics.roundUp r
        | none => Model.posInf FloatFormat.binary64)
      some (v,(scalarMixtureTotal (bs.map fun b => (0,b.delta))).2)) = some c at hcoord
    rw [hs] at hcoord
    exact hcoord
  cases hr : Model.toRat? (Numerics.roundUp e) with
  | none => simp [hr] at hc'
  | some v =>
    have he : (v,(scalarMixtureTotal (bs.map fun b => (0,b.delta))).2) = c := by
      simpa [hr] using hc'
    subst c
    refine ⟨?_,hd⟩
    change e ≤ v
    have hh := Numerics.roundUp_sound e
    rw [decode_epsilon _ _ hr] at hh
    exact_mod_cast hh

end OpenDP
