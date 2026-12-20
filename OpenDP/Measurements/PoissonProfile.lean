module

public import OpenDP.Measurements.Poisson
public import OpenDP.Measurements.PoissonMixture
public import OpenDP.Measurements.AmplificationNumerics
public import OpenDP.Reporting
public meta import Mathlib.Tactic.Ring
public meta import Mathlib.Tactic.Linarith

@[expose] public section

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange
open scoped ENNReal
open Compact (Sampler)

set_option warningAsError true

/-- Validate the actual binary64 input to the base profile, rather than
    merely the rational inverse candidate before rounding. -/
def poissonProfileCutoff (q e : Rat) : Option (Numerics.Binary64 × Rat) := do
  let x := Model.ofRat FloatFormat.binary64 (poissonEpsilonInverseLower q e) (mode := .down)
  let a ← Model.toRat? x
  if 0 ≤ a ∧ poissonEpsilonUpper q a ≤ e then some (x,a) else none

theorem poissonProfileCutoff_sound (q e : Rat) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (x : Numerics.Binary64) (a : Rat)
    (h : poissonProfileCutoff q e = some (x,a)) :
    Model.toRat? x = some a ∧ 0 ≤ a ∧
      1+(q : ℝ)*(Real.exp (a : ℝ)-1) ≤ Real.exp (e : ℝ) := by
  unfold poissonProfileCutoff at h
  let v := Model.ofRat FloatFormat.binary64 (poissonEpsilonInverseLower q e) (mode := .down)
  change (do
    let b ← Model.toRat? v
    if 0 ≤ b ∧ poissonEpsilonUpper q b ≤ e then some (v,b) else none) = some (x,a) at h
  cases hv : Model.toRat? v with
  | none => simp [hv] at h
  | some b =>
    by_cases hb : 0 ≤ b ∧ poissonEpsilonUpper q b ≤ e
    · have he : (v,b) = (x,a) := by simpa [hv,hb] using h
      have hx : v = x := congrArg Prod.fst he
      have ha : b = a := congrArg Prod.snd he
      rw [← hx,← ha]
      exact ⟨hv,hb.1,(poissonEpsilonUpper_sound q b hq hq1 hb.1).2.trans
        (Real.exp_le_exp.mpr (by exact_mod_cast hb.2))⟩
    · simp [hv,hb] at h

/-- Log-space slack for a group of n neighboring steps. This is the same
    conservative geometric-sum bound used for approximate DP. Negative
    infinity remains exact, and the logarithmic representation avoids
    an intermediate rounded probability. -/
def poissonProfileLogSlack (q e : Rat) (n : Nat) (v : Numerics.Binary64) :
    Numerics.Binary64 :=
  if n = 0 ∨ q = 0 ∨ v = Model.negInf FloatFormat.binary64 then
    Model.negInf FloatFormat.binary64
  else match Model.toRat? v with
    | none => Model.posZero FloatFormat.binary64
    | some l => Numerics.roundUp (min 0 (l+Numerics.logUpper (q*n)+(↑(n-1) : Rat)*e))

/-- Query the existing reporting curve at the certified inverse cutoff.
    Group distances use epsilon/n before inversion; missing evaluations
    yield a trivial log-delta bound. -/
def poissonProfilePoint (g : DirectionalGuarantee) (q : Rat) (n : Nat)
    (e : Rat) : Numerics.Binary64 :=
  if n = 0 ∨ q = 0 then Model.negInf FloatFormat.binary64
  else
    let step := e/n
    match poissonProfileCutoff q step with
    | none => Model.posZero FloatFormat.binary64
    | some (x,_) =>
      match g.logDeltaBatch #[x] with
      | none => Model.posZero FloatFormat.binary64
      | some ys => poissonProfileLogSlack q step n ys[0]

/-- Profile outputs must be nonpositive. Retain finite nonpositive
    logarithms and exact negative infinity, using the trivial bound
    otherwise. This also handles exceptional numerical results. -/
def capProfileLog (v : Numerics.Binary64) : Numerics.Binary64 :=
  if v = Model.negInf FloatFormat.binary64 then v
  else match Model.toRat? v with
    | some r => if r ≤ 0 then v else Model.posZero FloatFormat.binary64
    | none => Model.posZero FloatFormat.binary64

def poissonProfile (g : DirectionalGuarantee) (q : Rat) (n : Nat) : Profile :=
  ⟨fun xs => some (Vector.ofFn fun i =>
    match Model.toRat? xs[i.val] with
    | some e => capProfileLog (poissonProfilePoint g q n e)
    | none => Model.posZero FloatFormat.binary64),0⟩

/-- Either the clipped output is already trivial, or choose a finite
    upper bound on the child's log slack that certifies the group slack.
    This also handles a child reporting negative infinity exactly. -/
theorem poissonProfileLogSlack_sound (q e : Rat) (n : Nat)
    (v : Numerics.Binary64) (hq : 0 < q) (hn : 0 < n)
    (l : ℝ) (hl : Model.toEReal (poissonProfileLogSlack q e n v) ≤ (l : EReal)) :
    0 ≤ l ∨ ∃ r : ℝ, Model.toEReal v ≤ (r : EReal) ∧
      (q : ℝ)*(n : ℝ)*Real.exp r*Real.exp ((↑(n-1) : ℝ)*(e : ℝ)) ≤ Real.exp l := by
  have hqn : 0 < q*n := mul_pos hq (by exact_mod_cast hn)
  have hlog : (q : ℝ)*(n : ℝ) ≤ Real.exp (Numerics.logUpper (q*n) : ℝ) := by
    have h := Numerics.logUpper_sound (q*n) hqn
    push_cast at h
    exact h
  let k : Rat := Numerics.logUpper (q*n)+(↑(n-1) : Rat)*e
  have hk : (q : ℝ)*(n : ℝ)*Real.exp ((↑(n-1) : ℝ)*(e : ℝ)) ≤ Real.exp (k : ℝ) := by
    dsimp [k]
    push_cast
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right hlog (Real.exp_nonneg _)
  have transfer (r : ℝ) (hr : r+(k : ℝ) ≤ l) :
      (q : ℝ)*(n : ℝ)*Real.exp r*Real.exp ((↑(n-1) : ℝ)*(e : ℝ)) ≤ Real.exp l := by
    calc
      _ = ((q : ℝ)*(n : ℝ)*Real.exp ((↑(n-1) : ℝ)*(e : ℝ)))*Real.exp r := by ring
      _ ≤ Real.exp (k : ℝ)*Real.exp r := mul_le_mul_of_nonneg_right hk (Real.exp_nonneg _)
      _ = Real.exp (r+(k : ℝ)) := by rw [← Real.exp_add,add_comm]
      _ ≤ _ := Real.exp_le_exp.mpr hr
  by_cases hz : v = Model.negInf FloatFormat.binary64
  · right
    refine ⟨l-(k : ℝ),?_,transfer _ (by linarith)⟩
    rw [hz,Model.toEReal_negInf _ (by decide)]
    exact bot_le
  have hnot : ¬(n = 0 ∨ q = 0 ∨ v = Model.negInf FloatFormat.binary64) := by
    simp [Nat.ne_of_gt hn,ne_of_gt hq,hz]
  unfold poissonProfileLogSlack at hl
  rw [ite_eq_right hnot] at hl
  cases hv : Model.toRat? v with
  | none =>
    left
    simp only [hv] at hl
    have hzero : Model.toEReal (Model.posZero FloatFormat.binary64) = 0 := by
      rw [Model.toEReal_eq_coe_toReal_of_isFinite _ (Model.isFinite_posZero _),Model.toReal_posZero]
      rfl
    rw [hzero] at hl
    exact_mod_cast hl
  | some r =>
    simp only [hv] at hl
    have h := (Numerics.roundUp_sound (min 0 (r+Numerics.logUpper (q*n)+(↑(n-1) : Rat)*e))).trans hl
    have hh : ((min 0 (r+Numerics.logUpper (q*n)+(↑(n-1) : Rat)*e) : Rat) : ℝ) ≤ l := by
      exact_mod_cast h
    by_cases hc : 0 ≤ r+k
    · left
      have hcap : min 0 (r+Numerics.logUpper (q*n)+(↑(n-1) : Rat)*e) = 0 := by
        rw [min_eq_left]
        simpa only [k,add_assoc] using hc
      rw [hcap] at hh
      exact_mod_cast hh
    · right
      have hcap : min 0 (r+Numerics.logUpper (q*n)+(↑(n-1) : Rat)*e) = r+k := by
        rw [add_assoc,← show k = Numerics.logUpper (q*n)+(↑(n-1) : Rat)*e from rfl,
          min_eq_right (le_of_not_ge hc)]
      rw [hcap] at hh
      refine ⟨(r : ℝ),(decode_epsilon _ _ hv).le,transfer _ ?_⟩
      exact_mod_cast hh

set_option maxHeartbeats 1000000 in
/-- Every finite epsilon query of the sampled profile is valid at the
    actual symmetric input distance, not just at neighboring datasets. -/
theorem poissonProfilePoint_sound [Domain D]
    (m : PoissonAccountingInput D B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hzero : (m.map (0 : Nat)).forward.zeroBound = true)
    (xs ys : List (Domain.Carrier D)) (n : Nat)
    (hx : Domain.member m.inputDomain xs) (hy : Domain.member m.inputDomain ys)
    (hxy : SymmetricClose xs ys n) (e : Rat) (he : 0 ≤ e) :
    LogDeltaHolds e (poissonProfilePoint (m.map (1 : Nat)).forward ((num : Rat)/den) n e)
      (poissonKernel num den hd hn xs m.eval) (poissonKernel num den hd hn ys m.eval) := by
  let q : Rat := (num : Rat)/den
  let p := poissonKernel num den hd hn xs m.eval
  let r := poissonKernel num den hd hn ys m.eval
  have hq : 0 ≤ q := div_nonneg (by positivity) (by positivity)
  have hq1 : q ≤ 1 := (div_le_one (by exact_mod_cast hd : (0 : Rat) < den)).mpr (by exact_mod_cast hn)
  have hp : p.IsProbability :=
    poissonKernel_normalized _ hsize _ _ hd hn xs m.eval hx m.normalized
  have htriv (l : ℝ) (hl : 0 ≤ l) (event : B → Bool) :
      p.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*r.mass event+
        ENNReal.ofReal (Real.exp l) := by
    have h : 1 ≤ ENNReal.ofReal (Real.exp l) := by
      rw [← ENNReal.ofReal_one,← Real.exp_zero]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hl)
    exact (p.mass_le_one_of_probability hp event).trans (h.trans le_add_self)
  have hzeroLog : Model.toEReal (Model.posZero FloatFormat.binary64) = 0 := by
    rw [Model.toEReal_eq_coe_toReal_of_isFinite _ (Model.isFinite_posZero _),Model.toReal_posZero]
    rfl
  have hzeroCase : LogDeltaHolds e (Model.posZero FloatFormat.binary64) p r := by
    refine ⟨by decide,?_⟩
    intro l hl event
    rw [hzeroLog] at hl
    exact htriv l (by exact_mod_cast hl) event
  change LogDeltaHolds e (poissonProfilePoint (m.map (1 : Nat)).forward q n e) p r
  unfold poissonProfilePoint
  by_cases hz : n = 0 ∨ q = 0
  · rw [ite_eq_left hz]
    refine ⟨by decide,?_⟩
    intro l _ event
    have hb (u v : List (Domain.Carrier D)) (hu : Domain.member m.inputDomain u)
        (_ : Domain.member m.inputDomain v) (_ : SymmetricClose u v 1) (ev : B → Bool) :
        Law.mass (m.eval u) ev ≤ ENNReal.ofReal (Real.exp ((0 : Rat) : ℝ)) *
          Law.mass (m.eval v) ev+ENNReal.ofReal (1 : ℝ) := by
      exact (Law.mass_le_one_of_probability _ (m.normalized u hu) ev).trans
        (by simp)
    have hh := poissonRelease_group_bound m hsize num den hd hn hzero 0 0
      (by decide) (by decide) 1 (by norm_num) (by simp) hb xs ys n hx hy hxy event
    have hpure : p.mass event ≤ r.mass event := by
      rcases hz with h | h
      · simpa [p,r,h] using hh
      · change (num : Rat)/den = 0 at h
        simpa [p,r,← Rat.cast_div,h] using hh
    have hmult : 1 ≤ ENNReal.ofReal (Real.exp (e : ℝ)) := by
      rw [← ENNReal.ofReal_one,← Real.exp_zero]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by exact_mod_cast he))
    have hweak : r.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*r.mass event := by
      simpa using mul_le_mul' hmult (le_rfl : r.mass event ≤ r.mass event)
    exact hpure.trans (hweak.trans le_self_add)
  rw [ite_eq_right hz]
  have hn' : 0 < n := Nat.pos_of_ne_zero (fun h => hz (Or.inl h))
  have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm (fun h => hz (Or.inr h)))
  let step : Rat := e/n
  have hstep : 0 ≤ step := div_nonneg he (by positivity)
  change LogDeltaHolds e (match poissonProfileCutoff q step with
    | none => Model.posZero FloatFormat.binary64
    | some (x,_) => match (m.map (1 : Nat)).forward.logDeltaBatch #[x] with
      | none => Model.posZero FloatFormat.binary64
      | some vs => poissonProfileLogSlack q step n vs[0]) p r
  cases hc : poissonProfileCutoff q step with
  | none => exact hzeroCase
  | some cut =>
    obtain ⟨x,a⟩ := cut
    have hcut := poissonProfileCutoff_sound q step hq hq1 x a hc
    change LogDeltaHolds e (match (m.map (1 : Nat)).forward.logDeltaBatch #[x] with
      | none => Model.posZero FloatFormat.binary64
      | some vs => poissonProfileLogSlack q step n vs[0]) p r
    cases hv : (m.map (1 : Nat)).forward.logDeltaBatch #[x] with
    | none => exact hzeroCase
    | some vs =>
      change LogDeltaHolds e (poissonProfileLogSlack q step n vs[0]) p r
      refine ⟨?_,?_⟩
      · unfold poissonProfileLogSlack
        split
        · decide
        split
        · decide
        · exact Model.isNaN_ofRat_up_eq_false _ _ (by decide)
      intro l hl event
      rcases poissonProfileLogSlack_sound q step n vs[0] hq' hn' l hl with hl0 | ⟨t,ht,hs⟩
      · exact htriv l hl0 event
      have hb (u v : List (Domain.Carrier D)) (hu : Domain.member m.inputDomain u)
          (hv' : Domain.member m.inputDomain v) (hclose : SymmetricClose u v 1) (ev : B → Bool) :
          Law.mass (m.eval u) ev ≤ ENNReal.ofReal (Real.exp (a : ℝ)) *
            Law.mass (m.eval v) ev+ENNReal.ofReal (Real.exp t) := by
        have hreport := (m.map (1 : Nat)).forward.logDeltaBatch_sound
          (m.eval u) (m.eval v) (m.private' u v (1 : Nat) hu hv' hclose).1
          (m.normalized u hu) (m.normalized v hv') #[x] vs hv ⟨0,by simp⟩ a
          hcut.1 hcut.2.1
        exact hreport.2 t ht ev
      have hh := poissonRelease_group_bound m hsize num den hd hn hzero a step
        hcut.2.1 hstep (Real.exp t) (Real.exp_nonneg _) hcut.2.2 hb xs ys n hx hy hxy event
      have hmul : (n : ℝ)*(step : ℝ) = (e : ℝ) := by
        dsimp [step]
        push_cast
        field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hn']
      rw [hmul] at hh
      exact hh.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hs))

/-- The trivial log-delta certificate is valid for normalized releases. -/
theorem poissonTrivialLog_sound (e : Rat) (p r : Law B) (hp : p.IsProbability) :
    LogDeltaHolds e (Model.posZero FloatFormat.binary64) p r := by
  refine ⟨by decide,?_⟩
  intro l hl event
  have hz : Model.toEReal (Model.posZero FloatFormat.binary64) = 0 := by
    rw [Model.toEReal_eq_coe_toReal_of_isFinite _ (Model.isFinite_posZero _),Model.toReal_posZero]
    rfl
  rw [hz] at hl
  have h : 1 ≤ ENNReal.ofReal (Real.exp l) := by
    rw [← ENNReal.ofReal_one,← Real.exp_zero]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by exact_mod_cast hl))
  exact (p.mass_le_one_of_probability hp event).trans (h.trans le_add_self)

theorem capProfileLog_sound (e : Rat) (v : Numerics.Binary64)
    (p r : Law B) (hp : p.IsProbability) (h : LogDeltaHolds e v p r) :
    Model.toEReal (capProfileLog v) ≤ 0 ∧ LogDeltaHolds e (capProfileLog v) p r := by
  have hz : Model.toEReal (Model.posZero FloatFormat.binary64) = 0 := by
    rw [Model.toEReal_eq_coe_toReal_of_isFinite _ (Model.isFinite_posZero _),Model.toReal_posZero]
    rfl
  have ht := poissonTrivialLog_sound e p r hp
  unfold capProfileLog
  split
  next hv =>
    refine ⟨?_,h⟩
    rw [hv,Model.toEReal_negInf _ (by decide)]
    exact bot_le
  split
  next r' hr =>
    split
    next hle =>
      refine ⟨?_,h⟩
      rw [decode_epsilon _ _ hr]
      exact_mod_cast hle
    next _ => exact ⟨hz.le,ht⟩
  next _ => exact ⟨hz.le,ht⟩

theorem poissonProfile_sound [Domain D]
    (m : PoissonAccountingInput D B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hzero : (m.map (0 : Nat)).forward.zeroBound = true)
    (xs ys : List (Domain.Carrier D)) (n : Nat)
    (hx : Domain.member m.inputDomain xs) (hy : Domain.member m.inputDomain ys)
    (hxy : SymmetricClose xs ys n) :
    (poissonProfile (m.map (1 : Nat)).forward ((num : Rat)/den) n).Holds
      (poissonKernel num den hd hn xs m.eval) (poissonKernel num den hd hn ys m.eval) := by
  let p := poissonKernel num den hd hn xs m.eval
  let r := poissonKernel num den hd hn ys m.eval
  let g := (m.map (1 : Nat)).forward
  let q : Rat := (num : Rat)/den
  have hp : p.IsProbability :=
    poissonKernel_normalized _ hsize _ _ hd hn xs m.eval hx m.normalized
  change (poissonProfile g q n).Holds p r
  unfold poissonProfile Profile.Holds
  refine ⟨by change (0 : Rat) ≤ 0; decide,by change (0 : Rat) ≤ 1; decide,?_⟩
  intro inputs outputs houtputs i _ hnonneg
  have hv := Option.some.inj houtputs
  subst outputs
  change 0 ≤ Model.toEReal inputs[i.val] at hnonneg
  let v : Numerics.Binary64 := match Model.toRat? inputs[i.val] with
    | some e => capProfileLog (poissonProfilePoint g q n e)
    | none => Model.posZero FloatFormat.binary64
  have hv' : (Vector.ofFn (fun j : Fin inputs.size => match Model.toRat? inputs[j.val] with
    | some e => capProfileLog (poissonProfilePoint g q n e)
    | none => Model.posZero FloatFormat.binary64))[i] = v := by
      change (Vector.ofFn (fun j : Fin inputs.size => match Model.toRat? inputs[j.val] with
        | some e => capProfileLog (poissonProfilePoint g q n e)
        | none => Model.posZero FloatFormat.binary64))[i.val] = v
      rw [Vector.getElem_ofFn]
  rw [hv']
  change Model.isNaN v = false ∧ Model.toEReal v ≤ 0 ∧
    ∀ l : ℝ, Model.toEReal v ≤ (l : EReal) →
      (∀ eps : ℝ, Model.toEReal inputs[i.val] ≤ (eps : EReal) → ∀ event,
        p.mass event ≤ ENNReal.ofReal (Real.exp eps)*r.mass event+
          (slack 0+ENNReal.ofReal (Real.exp l))) ∧
      (∀ event, r.mass event = 0 → p.mass event ≤ slack 0+ENNReal.ofReal (Real.exp l))
  cases he : Model.toRat? inputs[i.val] with
  | none =>
    simp only [v,he]
    have h := poissonTrivialLog_sound 0 p r hp
    have hz : Model.toEReal (Model.posZero FloatFormat.binary64) = 0 := by
      rw [Model.toEReal_eq_coe_toReal_of_isFinite _ (Model.isFinite_posZero _),Model.toReal_posZero]
      rfl
    refine ⟨h.1,hz.le,?_⟩
    intro l hl
    have hl0 : 0 ≤ l := by rw [hz] at hl; exact_mod_cast hl
    have h1 : 1 ≤ ENNReal.ofReal (Real.exp l) := by
      rw [← ENNReal.ofReal_one,← Real.exp_zero]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hl0)
    constructor
    · intro eps _ event
      exact (p.mass_le_one_of_probability hp event).trans
        (by simpa [slack] using h1.trans (le_add_self : ENNReal.ofReal (Real.exp l) ≤ _))
    · intro event _
      exact (p.mass_le_one_of_probability hp event).trans (by simpa [slack] using h1)
  | some e =>
    simp only [v,he]
    have hE := decode_epsilon _ _ he
    have he0 : 0 ≤ e := by rw [hE] at hnonneg; exact_mod_cast hnonneg
    have hpoint := poissonProfilePoint_sound m hsize num den hd hn hzero xs ys n hx hy hxy e he0
    have h := capProfileLog_sound e (poissonProfilePoint g q n e) p r hp hpoint
    refine ⟨h.2.1,h.1,?_⟩
    intro l hl
    constructor
    · intro eps heps event
      have hle : (e : ℝ) ≤ eps := by rw [hE] at heps; exact_mod_cast heps
      exact (h.2.2 l hl event).trans (by
        simp only [slack,Rat.cast_zero,ENNReal.ofReal_zero,zero_add]
        exact add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle)) le_rfl) le_rfl)
    · intro event hr
      simpa [hr,slack] using h.2.2 l hl event

theorem poissonRelease_zero [Domain D]
    (m : PoissonAccountingInput D B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hzero : (m.map (0 : Nat)).forward.zeroBound = true)
    (xs ys : List (Domain.Carrier D))
    (hx : Domain.member m.inputDomain xs) (hxy : SymmetricClose xs ys 0) :
    poissonKernel num den hd hn xs m.eval = poissonKernel num den hd hn ys m.eval := by
  obtain ⟨s,a,b,ha,hb,hn'⟩ := hxy
  have ha0 : a = [] := List.length_eq_zero_iff.mp (by omega)
  have hb0 : b = [] := List.length_eq_zero_iff.mp (by omega)
  have hp : xs.Perm ys := by
    have h₁ : xs.Perm s := by simpa [ha0] using ha
    have h₂ : ys.Perm s := by simpa [hb0] using hb
    exact h₁.trans h₂.symm
  exact poissonKernel_perm_member _ hsize _ _ hd hn xs ys hx hp m.eval
    (m.perm_law hzero hsize)

/-- At zero rate every population induces the same release law. -/
theorem poissonRelease_rate_zero (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hq : (num : Rat)/den = 0) (xs : List A) (m : List A → Law B) :
    poissonKernel num den hd hn xs m = poissonKernel num den hd hn [] m := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [poissonKernel_cons_mixture,hq]
    funext z
    simp only [Law.mixture,slack,Rat.cast_zero,ENNReal.ofReal_zero,tsub_zero,one_mul,zero_mul,add_zero]
    exact congrFun ih z

/-- Retain a direct budget certificate when the base supplies one. -/
def poissonDirectCertificate (g : DirectionalGuarantee) (q : Rat) (n : Nat) :
    Option ApproxDP := do
  let b ← g.approxDP
  let e ← Model.toRat? b.epsilon
  if 0 ≤ e ∧ 0 ≤ b.delta ∧ b.delta ≤ 1 then
    some (poissonGroupCertificate q e b.delta n)
  else none

/-- Direct Rényi amplification currently certifies unit distance only.
    The profile remains available at every symmetric distance. -/
def poissonRenyiCertificate (g : DirectionalGuarantee) (q : Rat) (n : Nat) :
    Option RenyiRepresentation :=
  if n = 1 then
    match g.exactRenyi with
    | some c => some ⟨poissonRenyiCurve q c,0,none⟩
    | none => do
      let b ← g.compositionRenyi
      if 0 ≤ b.delta ∧ b.delta < 1 then
        some ⟨poissonRenyiCurveWithRate (fun _ => poissonGoodRate q b.delta) b.curve,q*b.delta,none⟩
      else none
  else none

/-- Share the executable privacy map across the typed and runtime constructors. -/
def poissonMap (g : DirectionalGuarantee) (q : Rat) (n : Nat) : PrivacyGuarantee :=
  if n = 0 ∨ q = 0 then PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64)
  else PrivacyGuarantee.symmetric {
    approxDP := poissonDirectCertificate g q n
    profile := some (poissonProfile g q n)
    renyi := poissonRenyiCertificate g q n }

theorem poissonMap_sound [Domain D]
    (m : PoissonAccountingInput D B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hzero : (m.map (0 : Nat)).forward.zeroBound = true)
    (xs ys : List (Domain.Carrier D)) (n : Nat)
    (hx : Domain.member m.inputDomain xs) (hy : Domain.member m.inputDomain ys)
    (hxy : SymmetricClose xs ys n) :
    (poissonMap (m.map (1 : Nat)).forward ((num : Rat)/den) n).Holds
      (poissonKernel num den hd hn xs m.eval) (poissonKernel num den hd hn ys m.eval) := by
  let q : Rat := (num : Rat)/den
  let g := (m.map (1 : Nat)).forward
  let release (u : List (Domain.Carrier D)) := poissonKernel num den hd hn u m.eval
  change (poissonMap g q n).Holds (release xs) (release ys)
  unfold poissonMap
  by_cases hz : n = 0 ∨ q = 0
  · rw [ite_eq_left hz]
    have he : release xs = release ys := by
      rcases hz with hn0 | hq0
      · subst n
        exact poissonRelease_zero m hsize num den hd hn hzero xs ys hx hxy
      · exact (poissonRelease_rate_zero num den hd hn hq0 xs m.eval).trans
          (poissonRelease_rate_zero num den hd hn hq0 ys m.eval).symm
    rw [he]
    exact PrivacyGuarantee.pureDP_sound _ _ _
      (MaxDivergence.reflexive _) (MaxDivergence.reflexive _)
  rw [ite_eq_right hz]
  have profile (u v : List (Domain.Carrier D)) (hu : Domain.member m.inputDomain u)
      (hv : Domain.member m.inputDomain v) (hc : SymmetricClose u v n)
      (b : Profile) (hb : some (poissonProfile g q n) = some b) :
      b.Holds (release u) (release v) := by
    rw [← Option.some.inj hb]
    exact poissonProfile_sound m hsize num den hd hn hzero u v n hu hv hc
  have direct (u v : List (Domain.Carrier D)) (hu : Domain.member m.inputDomain u)
      (hv : Domain.member m.inputDomain v) (hc : SymmetricClose u v n)
      (b : ApproxDP) (hb : poissonDirectCertificate g q n = some b) :
      b.Holds (release u) (release v) := by
    unfold poissonDirectCertificate at hb
    cases hbase : g.approxDP with
    | none => simp [hbase] at hb
    | some c =>
      cases he : Model.toRat? c.epsilon with
      | none => simp [hbase,he] at hb
      | some e =>
        by_cases hvalid : 0 ≤ e ∧ 0 ≤ c.delta ∧ c.delta ≤ 1
        · have hcert : poissonGroupCertificate q e c.delta n = b := by
            simpa [hbase,he,hvalid] using hb
          rw [← hcert]
          exact poissonDirect_sound m hsize num den hd hn hzero c hbase e he
            hvalid.1 hvalid.2.1 u v n hu hv hc
        · simp [hbase,he,hvalid] at hb
  have renyi (u v : List (Domain.Carrier D)) (hu : Domain.member m.inputDomain u)
      (hv : Domain.member m.inputDomain v) (hdist : SymmetricClose u v n)
      (b : RenyiRepresentation) (hb : poissonRenyiCertificate g q n = some b) :
      b.Holds (release u) (release v) := by
    by_cases hunit : n = 1
    · cases hc : g.exactRenyi with
      | none =>
        cases hb' : g.compositionRenyi with
        | none => simp [poissonRenyiCertificate,hunit,hc,hb'] at hb
        | some base =>
          by_cases hvalid : 0 ≤ base.delta ∧ base.delta < 1
          · have he : (⟨poissonRenyiCurveWithRate (fun _ => poissonGoodRate q base.delta) base.curve,
                q*base.delta,none⟩ : RenyiRepresentation) = b := by
              simpa [poissonRenyiCertificate,hunit,hc,hb',hvalid] using hb
            rw [← he]
            exact poissonRelease_approxRenyi m hsize num den hd hn hzero base hb'
              hvalid.1 hvalid.2 u v hu hv (hunit ▸ hdist)
          · simp [poissonRenyiCertificate,hunit,hc,hb',hvalid] at hb
      | some c =>
        have he : (⟨poissonRenyiCurve q c,0,none⟩ : RenyiRepresentation) = b := by
          simpa [poissonRenyiCertificate,hunit,hc] using hb
        rw [← he]
        have hd' : SymmetricClose u v 1 := hunit ▸ hdist
        have hs := poissonRenyiCurve_sound m hsize num den hd hn hzero c hc u v hu hv hd'
        refine ⟨le_rfl,by change (0 : Rat) ≤ 1; decide,?_⟩
        simpa [RenyiRepresentation.Holds,WithMixture] using hs
    · simp [poissonRenyiCertificate,hunit] at hb
  have hrev : SymmetricClose ys xs n := by
    obtain ⟨c,a,b,ha,hb,h⟩ := hxy
    exact ⟨c,b,a,hb,ha,by simpa [Nat.add_comm] using h⟩
  constructor
  · refine ⟨direct xs ys hx hy hxy,profile xs ys hx hy hxy,renyi xs ys hx hy hxy,?_,?_⟩
    all_goals intro b hb; contradiction
  · refine ⟨direct ys xs hy hx hrev,profile ys xs hy hx hrev,renyi ys xs hy hx hrev,?_,?_⟩
    all_goals intro b hb; contradiction

/-- The exact nonnegative rational used for both the sampling coins and
    the amplification certificate. -/
theorem poissonRate_eq (rate : Rat) (h : 0 ≤ rate) :
    ((rate.num.toNat : Rat)/rate.den) = rate := by
  have hn : (rate.num.toNat : Rat) = (rate.num : Rat) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr h)
  rw [hn, Rat.num_div_den]

theorem poissonRate_le (rate : Rat) (h : 0 ≤ rate) (h' : rate ≤ 1) :
    rate.num.toNat ≤ rate.den := by
  have hq : (rate.num.toNat : Rat)/rate.den ≤ 1 :=
    (poissonRate_eq rate h).trans_le h'
  exact_mod_cast (div_le_one (by exact_mod_cast rate.den_pos : (0 : Rat) < rate.den)).mp hq

/-- The zero-rate release uses the empty population, with no sampling or
    evaluation of the child's unit-distance map. -/
def Internal.MeasurementProgram.poissonZeroUnchecked [Domain D] [MetricSpace D SymmetricDistance] [Pure F]
    (m : Internal.MeasurementProgram D SymmetricDistance B F S) (empty : Domain.Carrier D) :
    Internal.MeasurementProgram D SymmetricDistance B F S :=
  { m with
    eval := fun _ => m.eval empty
    map := fun _ => pure (PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64)) }

/-- Shared higher-order sampled release and accounting. The caller supplies
    the carrier conversions and the interpretation of sequential sampling
    in its release effect. -/
def Internal.MeasurementProgram.poissonInteriorUnchecked [Domain D] [MetricSpace D SymmetricDistance] [Pure F]
    (m : Internal.MeasurementProgram D SymmetricDistance B F S)
    (unpack : Domain.Carrier D → List A) (pack : List A → Domain.Carrier D)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (unit : DirectionalGuarantee)
    (sampleThen : Sampler (List A) → (List A → S B) → S B) :
    Internal.MeasurementProgram D SymmetricDistance B F S :=
  { m with
    eval := fun xs => sampleThen (poissonSample num den hd hn (unpack xs))
      (fun ys => m.eval (pack ys))
    map := fun n => pure (poissonMap unit ((num : Rat)/den) n) }

/-- The executable constructor after certificate acquisition. Endpoint
    releases ignore the unit certificate and do not sample. -/
def Internal.MeasurementProgram.poissonUnchecked [Domain D] [MetricSpace D SymmetricDistance] [Pure F]
    (m : Internal.MeasurementProgram D SymmetricDistance B F S)
    (unpack : Domain.Carrier D → List A) (pack : List A → Domain.Carrier D)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den) (unit : DirectionalGuarantee)
    (sampleThen : Sampler (List A) → (List A → S B) → S B) :
    Internal.MeasurementProgram D SymmetricDistance B F S :=
  if num = den then m
  else if num = 0 then m.poissonZeroUnchecked (pack [])
  else m.poissonInteriorUnchecked unpack pack num den hd hn unit sampleThen

def makePoissonExact [Domain D]
    (m : Measurement (VectorDomain D) SymmetricDistance B Id Compact.Sampler)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hzero : (m.map (0 : Nat)).forward.zeroBound = true) :
    Measurement (VectorDomain D) SymmetricDistance B Id Compact.Sampler :=
  if num = den then m
  else if num = 0 then {
    toProgram := m.toProgram.poissonZeroUnchecked []
    checked := fun _ _ => {
      normalized := fun _ _ => m.normalized [] ⟨by simp [hsize],by simp⟩
      private' := fun _ _ _ _ _ _ => PrivacyGuarantee.pureDP_sound _ _ _
        (MaxDivergence.reflexive _) (MaxDivergence.reflexive _)
    }
    }
  else {
    toProgram := m.toProgram.poissonInteriorUnchecked id id num den hd hn
      (m.map (1 : Nat)).forward (fun s k => s.bind k)
    checked := fun _ _ => {
      normalized xs hx :=
        poissonRelease_normalized m.inputDomain hsize num den hd hn xs m.eval hx m.normalized
      private' xs ys n hx hy hxy := by
        change (poissonMap (m.map (1 : Nat)).forward ((num : Rat)/den) n).Holds
          ((poissonSample num den hd hn xs).bind m.eval).law
          ((poissonSample num den hd hn ys).bind m.eval).law
        rw [poissonRelease_eq_kernel,poissonRelease_eq_kernel]
        exact poissonMap_sound m.poissonAccountingInput hsize num den hd hn hzero xs ys n hx hy hxy
    }
    }

/-- The verified constructor is precisely the pure interpretation of
    the common executable constructor. -/
theorem makePoissonExact_toProgram [Domain D]
    (m : Measurement (VectorDomain D) SymmetricDistance B Id Compact.Sampler)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hzero : (m.map (0 : Nat)).forward.zeroBound = true) :
    (makePoissonExact m hsize num den hd hn hzero).toProgram =
      m.toProgram.poissonUnchecked id id num den hd hn (m.map (1 : Nat)).forward
        (fun s k => s.bind k) := by
  by_cases hf : num = den
  · simp [makePoissonExact,Internal.MeasurementProgram.poissonUnchecked,hf]
  · by_cases hz : num = 0
    · simp [makePoissonExact,Internal.MeasurementProgram.poissonUnchecked,hz,Ne.symm (Nat.ne_of_gt hd)]
    · simp [makePoissonExact,Internal.MeasurementProgram.poissonUnchecked,hf,hz]

def makePoisson [Domain D]
    (m : Measurement (VectorDomain D) SymmetricDistance B Id Compact.Sampler)
    (num den : Nat) : Option (Measurement (VectorDomain D) SymmetricDistance B Id Compact.Sampler) :=
  if hs : m.inputDomain.size = none then
    if hd : 0 < den then
      if hn : num ≤ den then
        if hz : (m.map (0 : Nat)).forward.zeroBound = true then
          some (makePoissonExact m hs num den hd hn hz)
        else none
      else none
    else none
  else none

theorem makePoisson_inputDomain [Domain D]
    (m out : Measurement (VectorDomain D) SymmetricDistance B Id Compact.Sampler)
    (num den : Nat) (h : makePoisson m num den = some out) :
    out.inputDomain = m.inputDomain := by
  unfold makePoisson at h
  repeat' first | split at h | contradiction
  cases h
  unfold makePoissonExact
  split
  · rfl
  split <;> rfl

end OpenDP
