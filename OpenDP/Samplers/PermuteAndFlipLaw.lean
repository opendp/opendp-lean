module

public import OpenDP.Samplers.PermuteAndFlip
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public meta import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

open scoped ENNReal BigOperators

namespace OpenDP.Compact.Sampler

set_option warningAsError true

/-- For each other candidate with success probability p, the factor
    1 - p*t is its probability of not being an earlier success when
    the distinguished candidate has uniform priority t. -/
noncomputable def pfProduct (s : Finset A) (p : A → ℝ) (t : ℝ) : ℝ :=
  ∏ a ∈ s, (1-p a*t)

noncomputable def pfFactor (s : Finset A) (p : A → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, pfProduct s p t

theorem pfProduct_continuous (s : Finset A) (p : A → ℝ) :
    Continuous (pfProduct s p) := by
  unfold pfProduct
  apply continuous_finsetProd
  intro a _
  fun_prop

theorem pfProduct_nonneg (s : Finset A) (p : A → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a ∧ p a ≤ 1)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ pfProduct s p t := by
  apply Finset.prod_nonneg
  intro a ha
  have h := mul_le_mul (hp a ha).2 ht.2 ht.1 (by norm_num : (0 : ℝ) ≤ 1)
  linarith

/-- Thinning competitors by a common factor c can increase the
    distinguished candidate's conditional winning probability by at
    most 1/c. Integrate the pointwise product bound and change variables. -/
theorem pfFactor_thin (s : Finset A) (p q : A → ℝ) (c : ℝ)
    (hc : 0 < c) (hc' : c ≤ 1)
    (hp : ∀ a ∈ s, 0 ≤ p a ∧ p a ≤ 1)
    (hq : ∀ a ∈ s, 0 ≤ q a ∧ q a ≤ 1)
    (h : ∀ a ∈ s, c*q a ≤ p a) :
    c*pfFactor s p ≤ pfFactor s q := by
  have hcmp : pfFactor s p ≤ ∫ t in (0 : ℝ)..1, pfProduct s q (c*t) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((pfProduct_continuous s p).intervalIntegrable _ _)
      (((pfProduct_continuous s q).comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    intro t ht
    unfold pfProduct
    apply Finset.prod_le_prod₀
    · intro a ha
      have hh := mul_le_mul (hp a ha).2 ht.2 ht.1 (by norm_num : (0 : ℝ) ≤ 1)
      linarith
    · intro a ha
      have hh := mul_le_mul_of_nonneg_right (h a ha) ht.1
      change 1-p a*t ≤ 1-q a*(c*t)
      nlinarith only [hh]
  have hsub : c*(∫ t in (0 : ℝ)..1, pfProduct s q (c*t)) =
      ∫ t in (0 : ℝ)..c, pfProduct s q t := by
    simpa only [smul_eq_mul,mul_zero,mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (f := pfProduct s q)
        (a := (0 : ℝ)) (b := (1 : ℝ)) c)
  have htail : 0 ≤ ∫ t in c..1, pfProduct s q t := intervalIntegral.integral_nonneg hc'
    (fun t ht => pfProduct_nonneg s q hq t ⟨hc.le.trans ht.1,ht.2⟩)
  have hadd : (∫ t in (0 : ℝ)..c, pfProduct s q t) + (∫ t in c..1, pfProduct s q t) =
      ∫ t in (0 : ℝ)..1, pfProduct s q t := intervalIntegral.integral_add_adjacent_intervals
    ((pfProduct_continuous s q).intervalIntegrable 0 c)
    ((pfProduct_continuous s q).intervalIntegrable c 1)
  calc
    _ ≤ c*(∫ t in (0 : ℝ)..1, pfProduct s q (c*t)) :=
      mul_le_mul_of_nonneg_left hcmp hc.le
    _ = _ := hsub
    _ ≤ pfFactor s q := by unfold pfFactor; linarith

/-- The integral factor satisfies exactly the first-step recursion of
    a uniform permutation with independent acceptance coins.
    Differentiate (1-t) times the product of the competitor factors,
    then integrate from 0 to 1. -/
theorem pfFactor_recursion [DecidableEq A] (s : Finset A) (p : A → ℝ) :
    ((s.card : ℝ)+1)*pfFactor s p =
      1 + ∑ a ∈ s, (1-p a)*pfFactor (s.erase a) p := by
  let P := pfProduct s p
  let G (t : ℝ) := ∑ a ∈ s, (1-p a)*pfProduct (s.erase a) p t
  have hG : Continuous G := by
    dsimp [G]
    apply continuous_finsetSum
    intro a _
    exact continuous_const.mul (pfProduct_continuous _ _)
  have hP : Continuous P := pfProduct_continuous _ _
  have hderiv (t : ℝ) : HasDerivAt (fun u : ℝ => (1-u)*P u)
      (G t - ((s.card : ℝ)+1)*P t) t := by
    have hp : HasDerivAt P (∑ a ∈ s, pfProduct (s.erase a) p t * (-p a)) t := by
      unfold P pfProduct
      simpa only [smul_eq_mul] using
        (HasDerivAt.fun_finsetProd (u := s) (x := t)
          (f := fun (a : A) (u : ℝ) => 1-p a*u)
          (f' := fun a => -p a)
          (fun a _ => by
            convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (p a)) using 1 <;> first | rfl | ring))
    have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul hp
    have hsum : G t = ∑ a ∈ s, (P t+(1-t)*(pfProduct (s.erase a) p t * (-p a))) := by
      apply Finset.sum_congr rfl
      intro a ha
      have he : pfProduct (s.erase a) p t * (1-p a*t) = P t := by
        unfold P pfProduct
        exact Finset.prod_erase_mul _ _ ha
      nlinarith only [he]
    have he : G t - ((s.card : ℝ)+1)*P t =
        (0-1)*P t+(1-t)*(∑ a ∈ s, pfProduct (s.erase a) p t * (-p a)) := by
      rw [hsum,Finset.sum_add_distrib,← Finset.mul_sum]
      simp
      ring
    rw [he]
    exact h
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t)
    ((hG.sub (continuous_const.mul hP)).intervalIntegrable _ _)
    (a := (0 : ℝ)) (b := 1)
  have hzero : P 0 = 1 := by simp [P,pfProduct]
  simp only [sub_self,zero_mul,sub_zero,one_mul,hzero] at hint
  have hC : Continuous (fun t : ℝ => ((s.card : ℝ)+1)*P t) :=
    continuous_const.mul hP
  rw [intervalIntegral.integral_sub (hG.intervalIntegrable 0 1)
    (hC.intervalIntegrable 0 1),intervalIntegral.integral_const_mul] at hint
  have hgi : (∫ t in (0 : ℝ)..1, G t) =
      ∑ a ∈ s, (1-p a)*pfFactor (s.erase a) p := by
    unfold G
    have hc (a : A) : Continuous (fun t : ℝ => (1-p a)*pfProduct (s.erase a) p t) :=
      continuous_const.mul (pfProduct_continuous _ _)
    rw [intervalIntegral.integral_finsetSum (fun a _ => (hc a).intervalIntegrable 0 1)]
    simp only [intervalIntegral.integral_const_mul,pfFactor]
  rw [hgi] at hint
  change _ - ((s.card : ℝ)+1)*pfFactor s p = _ at hint
  linarith

/-- An exponential coin table with a common lower log-change bound -t
    and upper bound D-t gives the D bound for each candidate's integral
    probability. This includes both orientations of monotonic scores. -/
theorem pfProbability_range (s : Finset A) (u v : A → ℝ) (a : A)
    (t D : ℝ) (ht : 0 ≤ t)
    (hu : ∀ j ∈ s, u j ≤ 0) (hv : ∀ j ∈ s, v j ≤ 0)
    (hlo : ∀ j ∈ s, -t ≤ u j-v j)
    (hhi : u a-v a ≤ D-t) :
    Real.exp (u a)*pfFactor s (fun j => Real.exp (u j)) ≤
      Real.exp D*(Real.exp (v a)*pfFactor s (fun j => Real.exp (v j))) := by
  let c := Real.exp (-t)
  have hc : 0 < c := Real.exp_pos _
  have hc' : c ≤ 1 := by
    dsimp [c]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hthin := pfFactor_thin s (fun j => Real.exp (u j)) (fun j => Real.exp (v j))
    c hc hc'
    (fun j hj => ⟨Real.exp_nonneg _, (Real.exp_le_exp.mpr (hu j hj)).trans_eq (Real.exp_zero)⟩)
    (fun j hj => ⟨Real.exp_nonneg _, (Real.exp_le_exp.mpr (hv j hj)).trans_eq (Real.exp_zero)⟩)
    (fun j hj => by
      dsimp [c]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hlo j hj]))
  have hupper : Real.exp (u a) ≤ c*(Real.exp D*Real.exp (v a)) := by
    dsimp [c]
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hnonneg : 0 ≤ pfFactor s (fun j => Real.exp (u j)) :=
    intervalIntegral.integral_nonneg (by norm_num)
      (fun z hz => pfProduct_nonneg s _ (fun i hi =>
        ⟨Real.exp_nonneg _, (Real.exp_le_exp.mpr (hu i hi)).trans_eq Real.exp_zero⟩) z hz)
  calc
    _ ≤ (c*(Real.exp D*Real.exp (v a)))*pfFactor s (fun j => Real.exp (u j)) :=
      mul_le_mul_of_nonneg_right hupper hnonneg
    _ = (Real.exp D*Real.exp (v a))*(c*pfFactor s (fun j => Real.exp (u j))) := by ring
    _ ≤ (Real.exp D*Real.exp (v a))*pfFactor s (fun j => Real.exp (v j)) :=
      mul_le_mul_of_nonneg_left hthin (by positivity)
    _ = _ := by ring

/-- The swap-delete operation is a bijection onto all positions except
    the removed one. The sampler never needs to materialize this map. -/
def remainingPosition (j : Fin (k+1)) (i : Fin k) : Fin (k+1) :=
  if i.val = j.val then ⟨k,Nat.lt_succ_self k⟩ else i.castSucc

theorem remainingPosition_ne (j : Fin (k+1)) (i : Fin k) :
    remainingPosition j i ≠ j := by
  intro h
  have he := congrArg Fin.val h
  unfold remainingPosition at he
  split at he
  · simp_all
    omega
  · simp_all

theorem remainingPosition_injective (j : Fin (k+1)) :
    Function.Injective (remainingPosition j) := by
  intro a b h
  apply Fin.ext
  have he := congrArg Fin.val h
  unfold remainingPosition at he
  split at he <;> split at he <;> simp_all <;> omega

theorem removeCandidate_get (xs : Vector A (k+1)) (j : Fin (k+1)) (i : Fin k) :
    (removeCandidate xs j)[i.val]'i.isLt =
      xs[(remainingPosition j i).val]'(remainingPosition j i).isLt := by
  unfold removeCandidate
  rw [Vector.getElem_pop',Vector.getElem_swap]
  unfold remainingPosition
  by_cases h : i.val = j.val
  · simp [h]
  · have h' : i.val ≠ k := by omega
    simp [h,h']

noncomputable def candidateSet [DecidableEq A] (xs : Vector A k) : Finset A :=
  Finset.univ.image (fun i : Fin k => xs[i.val]'i.isLt)

theorem mem_candidateSet [DecidableEq A] (xs : Vector A k) (a : A) :
    a ∈ candidateSet xs ↔ a ∈ xs := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact Vector.mem_iff_getElem.mpr ⟨i.val,i.isLt,hi⟩
  · intro h
    obtain ⟨i,hi,he⟩ := Vector.mem_iff_getElem.mp h
    exact Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,he⟩

theorem card_candidateSet [DecidableEq A] (xs : Vector A k)
    (h : Function.Injective (fun i : Fin k => xs[i.val]'i.isLt)) :
    (candidateSet xs).card = k := by
  unfold candidateSet
  rw [Finset.card_image_of_injective _ h]
  simp

theorem removeCandidate_injective (xs : Vector A (k+1)) (j : Fin (k+1))
    (h : Function.Injective (fun i : Fin (k+1) => xs[i.val]'i.isLt)) :
    Function.Injective (fun i : Fin k => (removeCandidate xs j)[i.val]'i.isLt) := by
  intro a b he
  apply remainingPosition_injective j
  apply h
  simpa only [removeCandidate_get] using he

theorem candidateSet_remove [DecidableEq A] (xs : Vector A (k+1)) (j : Fin (k+1))
    (h : Function.Injective (fun i : Fin (k+1) => xs[i.val]'i.isLt)) :
    candidateSet (removeCandidate xs j) = (candidateSet xs).erase xs[j.val] := by
  ext a
  rw [Finset.mem_erase,mem_candidateSet,mem_candidateSet]
  constructor
  · intro ha
    obtain ⟨i,hi,he⟩ := Vector.mem_iff_getElem.mp ha
    have hh := removeCandidate_get xs j ⟨i,hi⟩
    rw [he] at hh
    constructor
    · intro eq
      have hj := h (hh.symm.trans eq)
      exact remainingPosition_ne j ⟨i,hi⟩ hj
    · exact Vector.mem_iff_getElem.mpr
        ⟨(remainingPosition j ⟨i,hi⟩).val,(remainingPosition j ⟨i,hi⟩).isLt,hh.symm⟩
  · rintro ⟨hne,ha⟩
    exact mem_removeCandidate xs j a ha hne

/-- Exact real probabilities of the existing exponential coin. -/
theorem expCoin_false_real (num den : Nat) (hd : 0 < den) :
    ((expCoin num den hd).law false).toReal =
      1-Real.exp (-(num : ℝ)/(den : ℝ)) := by
  have hn := expCoin_normalized num den hd
  change (∑' b, (expCoin num den hd).law b) = 1 at hn
  rw [tsum_fintype,Fintype.sum_bool] at hn
  have hfinite (b : Bool) : (expCoin num den hd).law b ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ b)
  have he := congrArg ENNReal.toReal hn
  rw [ENNReal.toReal_add (hfinite true) (hfinite false),ENNReal.toReal_one,
    expCoin_true,ENNReal.toReal_ofReal (Real.exp_nonneg _)] at he
  linarith

theorem permuteAndFlipAux_step_real [DecidableEq A]
    (num den : A → Nat) (hd : ∀ a, 0 < den a)
    (k : Nat) (xs : Vector A (k+1)) (a : A) :
    ((permuteAndFlipAux num den hd (k+1) xs).law (some a)).toReal =
      ((k : ℝ)+1)⁻¹ * ∑ j : Fin (k+1),
        (let p := Real.exp (-(num xs[j.val] : ℝ)/(den xs[j.val] : ℝ))
         p * (if a = xs[j.val] then 1 else 0) +
           (1-p)*((permuteAndFlipAux num den hd k (removeCandidate xs j)).law (some a)).toReal) := by
  rw [permuteAndFlipAux_step,tsum_fintype]
  have hf {B : Type} (p : Sampler B) (z : B) : p.law z ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one p z)
  have hi : (((k+1 : Nat) : ℝ≥0∞)⁻¹) ≠ ∞ := ENNReal.inv_ne_top.mpr (by positivity)
  rw [ENNReal.toReal_sum (fun j _ =>
    ENNReal.mul_ne_top hi (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (hf _ true) (by split <;> simp),
       ENNReal.mul_ne_top (hf _ false) (hf _ _)⟩)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [ENNReal.toReal_mul,ENNReal.toReal_add
    (ENNReal.mul_ne_top (hf _ true) (by split <;> simp))
    (ENNReal.mul_ne_top (hf _ false) (hf _ _))]
  have hcast : ((k : ℝ≥0∞)+1).toReal = (k : ℝ)+1 := by
    rw [ENNReal.toReal_add (by simp) (by simp),ENNReal.toReal_natCast,ENNReal.toReal_one]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,Nat.cast_succ,hcast,
    expCoin_true,ENNReal.toReal_ofReal (Real.exp_nonneg _),expCoin_false_real,Option.some.injEq]
  by_cases h : a = xs[j.val] <;> simp [h]

/-- The sampler's probability law agrees with the integral formula.
    The induction is over the shrinking candidate array, not a full
    permutation or a second sampling implementation. -/
theorem permuteAndFlipAux_probability [DecidableEq A]
    (num den : A → Nat) (hd : ∀ a, 0 < den a)
    (k : Nat) (xs : Vector A k) (a : A)
    (hinj : Function.Injective (fun i : Fin k => xs[i.val]'i.isLt)) :
    ((permuteAndFlipAux num den hd k xs).law (some a)).toReal =
      if a ∈ candidateSet xs then
        Real.exp (-(num a : ℝ)/(den a : ℝ)) *
          pfFactor ((candidateSet xs).erase a) (fun b => Real.exp (-(num b : ℝ)/(den b : ℝ)))
      else 0 := by
  induction k with
  | zero =>
    have h : a ∉ candidateSet xs := by
      intro hm
      obtain ⟨i,_,_⟩ := Finset.mem_image.mp hm
      exact Fin.elim0 i
    simp [permuteAndFlipAux,law_pure,h]
  | succ k ih =>
    let p (b : A) := Real.exp (-(num b : ℝ)/(den b : ℝ))
    let S := candidateSet xs
    have hcard : S.card = k+1 := card_candidateSet xs hinj
    rw [permuteAndFlipAux_step_real]
    have hsum :
        (∑ j : Fin (k+1),
          (p xs[j.val] * (if a = xs[j.val] then 1 else 0) +
            (1-p xs[j.val])*((permuteAndFlipAux num den hd k (removeCandidate xs j)).law (some a)).toReal)) =
        ∑ b ∈ S, (p b*(if a = b then 1 else 0) +
          (1-p b)*(if a ∈ S.erase b then p a*pfFactor ((S.erase b).erase a) p else 0)) := by
      unfold S candidateSet
      rw [Finset.sum_image hinj.injOn]
      apply Finset.sum_congr rfl
      intro j _
      rw [ih _ (removeCandidate_injective xs j hinj),candidateSet_remove xs j hinj]
      rfl
    change ((k : ℝ)+1)⁻¹ * (∑ j : Fin (k+1),
      (p xs[j.val] * (if a = xs[j.val] then 1 else 0) +
        (1-p xs[j.val])*((permuteAndFlipAux num den hd k (removeCandidate xs j)).law (some a)).toReal)) =
      if a ∈ S then p a*pfFactor (S.erase a) p else 0
    rw [hsum]
    by_cases ha : a ∈ S
    · rw [ite_eq_left ha]
      let f (b : A) := p b*(if a = b then 1 else 0) +
        (1-p b)*(if a ∈ S.erase b then p a*pfFactor ((S.erase b).erase a) p else 0)
      change ((k : ℝ)+1)⁻¹ * (∑ b ∈ S, f b) = _
      have hsplit := Finset.sum_erase_add S f ha
      have hfa : f a = p a := by simp [f]
      have hrest : (∑ b ∈ S.erase a, f b) =
          p a*(∑ b ∈ S.erase a, (1-p b)*pfFactor ((S.erase a).erase b) p) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b hb
        have hne : b ≠ a := (Finset.mem_erase.mp hb).1
        have hm : a ∈ S.erase b := Finset.mem_erase.mpr ⟨Ne.symm hne,ha⟩
        have he : (S.erase b).erase a = (S.erase a).erase b := by
          ext z; simp only [Finset.mem_erase]; tauto
        simp only [f,ite_eq_right (Ne.symm hne),mul_zero,zero_add,ite_eq_left hm,he]
        ring
      rw [hfa,hrest] at hsplit
      rw [← hsplit]
      have hc := Finset.card_erase_add_one ha
      rw [hcard] at hc
      have hc' : (S.erase a).card = k := by omega
      have hrec := pfFactor_recursion (S.erase a) p
      rw [hc'] at hrec
      have hk : (0 : ℝ) < (k : ℝ)+1 := by positivity
      rw [show p a*(∑ b ∈ S.erase a, (1-p b)*pfFactor ((S.erase a).erase b) p)+p a =
        p a*(1+∑ b ∈ S.erase a, (1-p b)*pfFactor ((S.erase a).erase b) p) by ring,
        ← hrec]
      field_simp
    · rw [ite_eq_right ha]
      have hz : (∑ b ∈ S, (p b*(if a = b then 1 else 0) +
          (1-p b)*(if a ∈ S.erase b then p a*pfFactor ((S.erase b).erase a) p else 0))) = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        have hne : a ≠ b := by
          intro h
          exact ha (h ▸ hb)
        have hm : a ∉ S.erase b := fun h => ha (Finset.mem_of_mem_erase h)
        simp [hne,hm]
      rw [hz,mul_zero]

/-- The initial array contains every index exactly once. -/
theorem permuteAndFlip_probability (n : Nat) (num den : Fin n → Nat)
    (hd : ∀ i, 0 < den i) (i : Fin n) :
    ((permuteAndFlip n num den hd).law (some i)).toReal =
      Real.exp (-(num i : ℝ)/(den i : ℝ)) *
        pfFactor (Finset.univ.erase i) (fun j => Real.exp (-(num j : ℝ)/(den j : ℝ))) := by
  have hinj : Function.Injective (fun j : Fin n => (Vector.ofFn id)[j.val]'j.isLt) := by
    intro a b h
    simpa using h
  have hs : candidateSet (Vector.ofFn (id : Fin n → Fin n)) = Finset.univ := by
    ext a
    simp [candidateSet]
  unfold permuteAndFlip
  rw [permuteAndFlipAux_probability _ _ _ _ _ _ hinj,hs,ite_eq_left (Finset.mem_univ i)]

/-- The sharp range bound for normalized exponential gaps. The second
    table has a sure success, so the minimum log-change is nonpositive.
    The first table also has a sure success, ruling out exhaustion in
    both laws. -/
theorem permuteAndFlip_range (n : Nat) (num den num' den' : Fin n → Nat)
    (hd : ∀ i, 0 < den i) (hd' : ∀ i, 0 < den' i)
    (hz : ∃ i, num i = 0) (hz' : ∃ i, num' i = 0)
    (D : ℝ)
    (hr : ∀ i j : Fin n,
      (-(num i : ℝ)/(den i : ℝ) - (-(num' i : ℝ)/(den' i : ℝ))) -
      (-(num j : ℝ)/(den j : ℝ) - (-(num' j : ℝ)/(den' j : ℝ))) ≤ D)
    (event : Option (Fin n) → Bool) :
    Law.mass (permuteAndFlip n num den hd).law event ≤
      ENNReal.ofReal (Real.exp D) * Law.mass (permuteAndFlip n num' den' hd').law event := by
  classical
  let u (i : Fin n) : ℝ := -(num i : ℝ)/(den i : ℝ)
  let v (i : Fin n) : ℝ := -(num' i : ℝ)/(den' i : ℝ)
  have hu (i : Fin n) : u i ≤ 0 := by dsimp [u]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hv (i : Fin n) : v i ≤ 0 := by dsimp [v]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  obtain ⟨i0,hi0⟩ := hz
  obtain ⟨j0,hj0⟩ := hz'
  let shifts := Finset.univ.image (fun i => u i-v i)
  have hne : shifts.Nonempty :=
    ⟨u j0-v j0,Finset.mem_image.mpr ⟨j0,Finset.mem_univ _,rfl⟩⟩
  let lo := shifts.min' hne
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.min'_mem shifts hne)
  have hlo (i : Fin n) : lo ≤ u i-v i :=
    Finset.min'_le shifts _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hv0 : v j0 = 0 := by simp [v,hj0]
  have hnonpos : lo ≤ 0 := by
    have h := hlo j0
    rw [hv0,sub_zero] at h
    exact h.trans (hu j0)
  apply Law.mass_le_mul
  intro a
  cases a with
  | none =>
    have hmem : i0 ∈ Vector.ofFn (id : Fin n → Fin n) :=
      Vector.mem_iff_getElem.mpr ⟨i0.val,i0.isLt,by simp⟩
    unfold permuteAndFlip
    rw [permuteAndFlipAux_none _ _ _ _ _ i0 hmem hi0]
    exact zero_le
  | some i =>
    let p := permuteAndFlip n num den hd
    let q := permuteAndFlip n num' den' hd'
    have hf (s : Sampler (Option (Fin n))) : s.law (some i) ≠ ∞ :=
      ne_top_of_le_ne_top (by simp) (law_le_one _ _)
    change p.law (some i) ≤ ENNReal.ofReal (Real.exp D) * q.law (some i)
    apply (ENNReal.toReal_le_toReal (hf p)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf q))).1
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    change ((permuteAndFlip n num den hd).law (some i)).toReal ≤
      Real.exp D*((permuteAndFlip n num' den' hd').law (some i)).toReal
    rw [permuteAndFlip_probability,permuteAndFlip_probability]
    change Real.exp (u i)*pfFactor (Finset.univ.erase i) (fun j => Real.exp (u j)) ≤
      Real.exp D*(Real.exp (v i)*pfFactor (Finset.univ.erase i) (fun j => Real.exp (v j)))
    apply pfProbability_range _ u v i (-lo) D (by linarith)
      (fun j _ => hu j) (fun j _ => hv j)
    · intro k _
      linarith [hlo k]
    · have hh : (u i-v i)-(u j-v j) ≤ D := hr i j
      change u j-v j = lo at hj
      linarith

end OpenDP.Compact.Sampler
