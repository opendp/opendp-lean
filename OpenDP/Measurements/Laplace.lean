module

public import OpenDP.Metrics
public import OpenDP.Measures
public import OpenDP.Samplers.Laplace
public meta import Mathlib.Tactic.Linarith

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Exact integer addition; there is no output rounding or overflow. -/
def laplaceAt (num den : Nat) (hn : 0 < num) (hd : 0 < den) (x : Int) : Sampler Int :=
  Sampler.map (fun z => x+z) (Sampler.discreteLaplace num den hn hd)

theorem laplaceAt_normalized (num den : Nat) (hn : 0 < num) (hd : 0 < den) (x : Int) :
    (laplaceAt num den hn hd x).Normalized :=
  Sampler.map_normalized _ _ (Sampler.discreteLaplace_normalized _ _ _ _)

/-- The executable location shift is a bijection of the integer carrier. -/
theorem laplaceAt_law (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x z : Int) :
    (laplaceAt num den hn hd x).law z =
      (Sampler.discreteLaplace num den hn hd).law (z-x) := by
  let e : Int ≃ Int :=
    { toFun := fun u => x+u
      invFun := fun u => u-x
      left_inv := fun u => by dsimp; omega
      right_inv := fun u => by dsimp; omega }
  exact Sampler.map_equiv_law e _ z

/-- Split the release law at an integer threshold. The positive side
    starts at the threshold and the negative side ends one below it. -/
theorem laplaceAt_upper_tail (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x : Int) (k : Nat) :
    Law.mass (laplaceAt num den hn hd x).law (fun z => decide (x+(k : Int) ≤ z)) =
      (ENNReal.ofReal (Real.exp (-(den : ℝ)/num)))^k /
        (1+ENNReal.ofReal (Real.exp (-(den : ℝ)/num))) := by
  classical
  let e : Nat ⊕ Nat ≃ Int :=
    Sampler.intSignEquiv.trans
      { toFun := fun u => x+(k : Int)+u
        invFun := fun u => u-(x+(k : Int))
        left_inv := fun u => by dsimp; omega
        right_inv := fun u => by dsimp; omega }
  unfold Law.mass
  rw [← e.tsum_eq, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  have hpos (n : Nat) : e (.inl n) = x+((n+k : Nat) : Int) := by
    change x+(k : Int)+(n : Int) = _
    push_cast
    omega
  have hneg (n : Nat) : e (.inr n) = x+(k : Int)-((n+1 : Nat) : Int) := by
    change x+(k : Int)+Int.negSucc n = _
    omega
  simp only [hpos,hneg]
  have h1 (n : Nat) : x+(k : Int) ≤ x+((n+k : Nat) : Int) := by omega
  have h2 (n : Nat) : ¬ x+(k : Int) ≤ x+(k : Int)-((n+1 : Nat) : Int) := by omega
  simp only [h1,h2,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false,tsum_zero,add_zero,laplaceAt_law]
  have hs (n : Nat) : x+((n+k : Nat) : Int)-x = ((n+k : Nat) : Int) := by omega
  simp only [hs]
  exact Sampler.discreteLaplace_tail num den hn hd k

theorem laplaceAt_lower_tail (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x : Int) (k : Nat) :
    Law.mass (laplaceAt num den hn hd x).law (fun z => decide (z ≤ x-(k : Int))) =
      (ENNReal.ofReal (Real.exp (-(den : ℝ)/num)))^k /
        (1+ENNReal.ofReal (Real.exp (-(den : ℝ)/num))) := by
  classical
  let e : Int ≃ Int :=
    { toFun := fun z => 2*x-z
      invFun := fun z => 2*x-z
      left_inv := fun z => by dsimp; omega
      right_inv := fun z => by dsimp; omega }
  unfold Law.mass
  rw [← e.tsum_eq]
  calc
    _ = Law.mass (laplaceAt num den hn hd x).law (fun z => decide (x+(k : Int) ≤ z)) := by
      unfold Law.mass
      apply tsum_congr
      intro z
      have he : e z ≤ x-(k : Int) ↔ x+(k : Int) ≤ z := by
        change 2*x-z ≤ x-(k : Int) ↔ _
        omega
      have hsym : (laplaceAt num den hn hd x).law (e z) =
          (laplaceAt num den hn hd x).law z := by
        rw [laplaceAt_law,laplaceAt_law]
        have h : e z-x = -(z-x) := by change 2*x-z-x = _; omega
        rw [h,Sampler.discreteLaplace_neg]
      by_cases h : x+(k : Int) ≤ z
      · simp [h,he.mpr h,hsym]
      · simp [h,show ¬ e z ≤ x-(k : Int) from fun hh => h (he.mp hh)]
    _ = _ := laplaceAt_upper_tail num den hn hd x k

/-- The privacy-loss cutoff for two integer locations. A threshold m
    between the locations has loss rate(k-2m); the next integer is below it.
    These inequalities are the only floor-arithmetic facts needed to
    identify the maximizing half-line. -/
theorem laplaceCutoff (k m : Nat) (e rate : ℝ)
    (hrate : 0 < rate) (hm : m ≤ k)
    (he : 0 ≤ e)
    (hlo : e ≤ rate*((k : ℝ)-2*(m : ℝ)))
    (hhi : rate*((k : ℝ)-2*((m : ℝ)+1)) ≤ e)
    (z : Int) :
    ((z ≤ (m : Int)) →
      e ≤ rate*(((z-(k : Int)).natAbs : ℝ)-(z.natAbs : ℝ))) ∧
    (((m : Int) < z) →
      rate*(((z-(k : Int)).natAbs : ℝ)-(z.natAbs : ℝ)) ≤ e) := by
  constructor
  · intro hz
    by_cases hz0 : z ≤ 0
    · have h1 : (z-(k : Int)).natAbs = ((k : Int)-z).toNat := by omega
      have h2 : z.natAbs = (-z).toNat := by omega
      rw [h1,h2]
      have hc : (((k : Int)-z).toNat : ℝ) = (k : ℝ)-(z : ℝ) := by
        have hi : (((k : Int)-z).toNat : Int) = (k : Int)-z := by omega
        exact_mod_cast hi
      have hz' : ((-z).toNat : ℝ) = -(z : ℝ) := by
        have hi : ((-z).toNat : Int) = -z := by omega
        exact_mod_cast hi
      rw [hc,hz']
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
      nlinarith
    · have hzk : z ≤ (k : Int) := by omega
      have h1 : ((z-(k : Int)).natAbs : Int) = (k : Int)-z := by omega
      have h2 : (z.natAbs : Int) = z := by omega
      have h1' : ((z-(k : Int)).natAbs : ℝ) = (k : ℝ)-(z : ℝ) := by
        have hcast := congrArg (fun t : Int => (t : ℝ)) h1
        simp only [Int.cast_natCast,Int.cast_sub] at hcast
        exact hcast
      have h2' : (z.natAbs : ℝ) = (z : ℝ) := by
        have hcast := congrArg (fun t : Int => (t : ℝ)) h2
        simp only [Int.cast_natCast,Int.cast_sub] at hcast
        exact hcast
      rw [h1',h2']
      have hz' : (z : ℝ) ≤ (m : ℝ) := by exact_mod_cast hz
      nlinarith
  · intro hz
    by_cases hzk : (k : Int) ≤ z
    · have h1 : ((z-(k : Int)).natAbs : Int) = z-(k : Int) := by omega
      have h2 : (z.natAbs : Int) = z := by omega
      have h1' : ((z-(k : Int)).natAbs : ℝ) = (z : ℝ)-(k : ℝ) := by
        have hcast := congrArg (fun t : Int => (t : ℝ)) h1
        simp only [Int.cast_natCast,Int.cast_sub] at hcast
        exact hcast
      have h2' : (z.natAbs : ℝ) = (z : ℝ) := by
        have hcast := congrArg (fun t : Int => (t : ℝ)) h2
        simp only [Int.cast_natCast,Int.cast_sub] at hcast
        exact hcast
      rw [h1',h2']
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
      nlinarith
    · have h1 : ((z-(k : Int)).natAbs : Int) = (k : Int)-z := by omega
      have h2 : (z.natAbs : Int) = z := by omega
      have h1' : ((z-(k : Int)).natAbs : ℝ) = (k : ℝ)-(z : ℝ) := by
        have hcast := congrArg (fun t : Int => (t : ℝ)) h1
        simp only [Int.cast_natCast,Int.cast_sub] at hcast
        exact hcast
      have h2' : (z.natAbs : ℝ) = (z : ℝ) := by
        have hcast := congrArg (fun t : Int => (t : ℝ)) h2
        simp only [Int.cast_natCast,Int.cast_sub] at hcast
        exact hcast
      rw [h1',h2']
      have hz' : (m : ℝ)+1 ≤ (z : ℝ) := by
        have hi : (m : Int)+1 ≤ z := by omega
        exact_mod_cast hi
      nlinarith

/-- A sign-separated event realizes the hockey-stick bound. This statement
    also handles ties at the cutoff without requiring a strict inequality. -/
theorem Law.mass_maximizer (p q : Law A) (hq : q.IsProbability)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (cut event : A → Bool)
    (hpos : ∀ z, cut z = true → c*q z ≤ p z)
    (hneg : ∀ z, cut z = false → p z ≤ c*q z) :
    p.mass event ≤ c*q.mass event+(p.mass cut-c*q.mass cut) := by
  have hsum : p.mass cut = (∑' z, (p z-c*q z))+c*q.mass cut := by
    unfold Law.mass
    rw [← ENNReal.tsum_mul_left,← tsum_add]
    apply tsum_congr
    intro z
    cases hz : cut z
    · simp [tsub_eq_zero_of_le (hneg z hz)]
    · simp only [ite_true]
      exact (tsub_add_cancel_of_le (hpos z hz)).symm
  have hfin : c*q.mass cut ≠ ∞ :=
    ENNReal.mul_ne_top hc (ne_top_of_le_ne_top (by simp) (q.mass_le_one_of_probability hq cut))
  have hres : (∑' z, (p z-c*q z)) = p.mass cut-c*q.mass cut :=
    ENNReal.eq_sub_of_add_eq hfin hsum.symm
  rw [← hres]
  unfold Law.mass
  rw [← ENNReal.tsum_mul_left,← tsum_add]
  apply tsum_le_tsum
  intro z
  cases hz : event z
  · simp [hz]
  · simp only [hz,ite_true]
    rcases le_total (p z) (c*q z) with h | h
    · exact h.trans le_self_add
    · rw [add_comm,tsub_add_cancel_of_le h]

/-- The maximizing event for a pair at distance k, when m brackets
    the privacy-loss threshold. -/
theorem laplaceAt_hockeyStick (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (k m : Nat) (e : ℝ) (hm : m ≤ k) (he : 0 ≤ e)
    (hlo : e ≤ ((den : ℝ)/num)*((k : ℝ)-2*(m : ℝ)))
    (hhi : ((den : ℝ)/num)*((k : ℝ)-2*((m : ℝ)+1)) ≤ e)
    (event : Int → Bool) :
    let p : Law Int := (laplaceAt num den hn hd 0).law
    let q : Law Int := (laplaceAt num den hn hd (k : Int)).law
    let c := ENNReal.ofReal (Real.exp e)
    let cut : Int → Bool := fun z => decide (z ≤ (m : Int))
    p.mass event ≤ c*q.mass event+(p.mass cut-c*q.mass cut) := by
  dsimp only
  let rate : ℝ := (den : ℝ)/num
  have hr : 0 < rate := by dsimp [rate]; positivity
  let p : Law Int := (laplaceAt num den hn hd 0).law
  let q : Law Int := (laplaceAt num den hn hd (k : Int)).law
  let c := ENNReal.ofReal (Real.exp e)
  let C := (Sampler.discreteLaplace num den hn hd).law 0
  have hp (z : Int) : p z = C*ENNReal.ofReal (Real.exp (-rate*(z.natAbs : ℝ))) := by
    dsimp [p]
    rw [laplaceAt_law,sub_zero,Sampler.discreteLaplace_law_relative]
    change C*ENNReal.ofReal (Real.exp (-(den : ℝ)*(z.natAbs : ℝ)/num)) = _
    congr 2
    dsimp [rate]
    ring
  have hq (z : Int) : c*q z =
      C*ENNReal.ofReal (Real.exp (e-rate*((z-(k : Int)).natAbs : ℝ))) := by
    dsimp [q]
    rw [laplaceAt_law,Sampler.discreteLaplace_law_relative]
    change ENNReal.ofReal (Real.exp e)*(C*ENNReal.ofReal
      (Real.exp (-(den : ℝ)*((z-(k : Int)).natAbs : ℝ)/num))) = _
    rw [show e-rate*((z-(k : Int)).natAbs : ℝ) =
        e+(-(den : ℝ)*((z-(k : Int)).natAbs : ℝ)/num) by dsimp [rate]; ring,
      Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ac_rfl
  change p.mass event ≤ c*q.mass event+
    (p.mass (fun z => decide (z ≤ (m : Int)))-c*q.mass (fun z => decide (z ≤ (m : Int))))
  apply Law.mass_maximizer p q (laplaceAt_normalized num den hn hd _) c (by simp [c])
  · intro z hz
    have hz' : z ≤ (m : Int) := of_decide_eq_true hz
    have h := (laplaceCutoff k m e rate hr hm he hlo hhi z).1 hz'
    rw [hq,hp]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))
  · intro z hz
    have hz' : (m : Int) < z := lt_of_not_ge (of_decide_eq_false hz)
    have h := (laplaceCutoff k m e rate hr hm he hlo hhi z).2 hz'
    rw [hq,hp]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))

noncomputable def laplaceMass (p : Sampler Nat) (x : Int)
    (event : Int → Bool) (ab : Nat × Nat) : ℝ≥0∞ :=
  if event (x + ((ab.1 : Int)-(ab.2 : Int))) then p.law ab.1 * p.law ab.2 else 0

theorem laplaceAt_mass (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x : Int) (event : Int → Bool) :
    Law.mass (laplaceAt num den hn hd x).law event =
      ∑' ab, laplaceMass (Sampler.laplaceMagnitude num den hn hd) x event ab := by
  unfold laplaceAt Sampler.discreteLaplace
  simp only [Sampler.map, mass_bind_pure]
  unfold Law.mass laplaceMass
  apply tsum_congr
  rintro ⟨a,b⟩
  rw [Sampler.pair_law]
  rfl

/-- Shift one magnitude by the input difference. The shift preserves
    the release and changes its probability by the exact privacy factor. -/
theorem laplaceAt_distance (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x : Int) (k : Nat) (event : Int → Bool) :
    let c := ENNReal.ofReal (Real.exp ((den : ℝ)*(k : ℝ)/num))
    Law.mass (laplaceAt num den hn hd x).law event ≤
      c * Law.mass (laplaceAt num den hn hd (x+k)).law event ∧
    Law.mass (laplaceAt num den hn hd (x+k)).law event ≤
      c * Law.mass (laplaceAt num den hn hd x).law event := by
  dsimp only
  let p := Sampler.laplaceMagnitude num den hn hd
  let c := ENNReal.ofReal (Real.exp ((den : ℝ)*(k : ℝ)/num))
  have hs (a : Nat) : p.law a = c * p.law (a+k) :=
    Sampler.laplaceMagnitude_shift num den hn hd a k
  simp only [laplaceAt_mass]
  change (∑' ab, laplaceMass p x event ab) ≤ c * (∑' ab, laplaceMass p (x+k) event ab) ∧
      (∑' ab, laplaceMass p (x+k) event ab) ≤ c * (∑' ab, laplaceMass p x event ab)
  constructor
  · let shift : Nat × Nat → Nat × Nat := fun ab => (ab.1,ab.2+k)
    have hi : Function.Injective shift := by
      rintro ⟨a,b⟩ ⟨u,v⟩ h
      simp [shift] at h
      simp [h]
    calc
      _ = ∑' ab, c * laplaceMass p (x+k) event (shift ab) := by
        apply tsum_congr
        rintro ⟨a,b⟩
        have he : x+(k : Int)+((a : Int)-((b+k : Nat) : Int)) = x+((a : Int)-(b : Int)) := by
          push_cast
          omega
        simp only [laplaceMass,shift,he]
        split
        · conv_lhs => rw [hs b]
          ac_rfl
        · simp
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl (tsum_comp_le_tsum_of_injective hi _)
  · let shift : Nat × Nat → Nat × Nat := fun ab => (ab.1+k,ab.2)
    have hi : Function.Injective shift := by
      rintro ⟨a,b⟩ ⟨u,v⟩ h
      simp [shift] at h
      simp [h]
    calc
      _ = ∑' ab, c * laplaceMass p x event (shift ab) := by
        apply tsum_congr
        rintro ⟨a,b⟩
        have he : x+(((a+k : Nat) : Int)-(b : Int)) = x+(k : Int)+((a : Int)-(b : Int)) := by
          push_cast
          omega
        simp only [laplaceMass,shift,he]
        split
        · conv_lhs => rw [hs a]
          ac_rfl
        · simp
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl (tsum_comp_le_tsum_of_injective hi _)

theorem laplaceAt_bound (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x y : Int) (d : Nat) (h₁ : x ≤ y+(d : Int)) (h₂ : y ≤ x+(d : Int))
    (event : Int → Bool) :
    Law.mass (laplaceAt num den hn hd x).law event ≤
      ENNReal.ofReal (Real.exp ((den : ℝ)*(d : ℝ)/num)) *
        Law.mass (laplaceAt num den hn hd y).law event := by
  have hcoef (k : Nat) (hk : k ≤ d) :
      ENNReal.ofReal (Real.exp ((den : ℝ)*(k : ℝ)/num)) ≤
        ENNReal.ofReal (Real.exp ((den : ℝ)*(d : ℝ)/num)) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity)) (by positivity)
  by_cases h : x ≤ y
  · let k := (y-x).toNat
    have he : y = x+(k : Int) := by dsimp [k]; omega
    have hk : k ≤ d := by dsimp [k]; omega
    have hb := (laplaceAt_distance num den hn hd x k event).1
    rw [← he] at hb
    exact hb.trans (mul_le_mul' (hcoef k hk) le_rfl)
  · let k := (x-y).toNat
    have he : x = y+(k : Int) := by dsimp [k]; omega
    have hk : k ≤ d := by dsimp [k]; omega
    have hb := (laplaceAt_distance num den hn hd y k event).2
    rw [← he] at hb
    exact hb.trans (mul_le_mul' (hcoef k hk) le_rfl)

/-- Intermediate locations are never farther from a point than both
    endpoints. Hence their hockey-stick divergences from the first
    endpoint are dominated pointwise by the endpoint divergence. -/
theorem laplaceAt_hockeyStick_mono (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (k d : Nat) (hk : k ≤ d) (c : ℝ≥0∞) (hc : 1 ≤ c) (z : Int) :
    ((laplaceAt num den hn hd 0).law z-c*(laplaceAt num den hn hd (k : Int)).law z) ≤
      ((laplaceAt num den hn hd 0).law z-c*(laplaceAt num den hn hd (d : Int)).law z) := by
  let p := Sampler.discreteLaplace num den hn hd
  have hmono (u v : Int) (h : u.natAbs ≤ v.natAbs) : p.law v ≤ p.law u := by
    dsimp [p]
    rw [Sampler.discreteLaplace_law_relative num den hn hd v,
      Sampler.discreteLaplace_law_relative num den hn hd u]
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hr : 0 ≤ (den : ℝ) / num := by positivity
    have h' : (u.natAbs : ℝ) ≤ (v.natAbs : ℝ) := by exact_mod_cast h
    calc
      _ = -((den : ℝ)/num)*(v.natAbs : ℝ) := by ring
      _ ≤ -((den : ℝ)/num)*(u.natAbs : ℝ) :=
        mul_le_mul_of_nonpos_left h' (neg_nonpos.mpr hr)
      _ = _ := by ring
  simp only [laplaceAt_law,sub_zero]
  by_cases hz : z ≤ (k : Int)
  · have h : (z-(k : Int)).natAbs ≤ (z-(d : Int)).natAbs := by omega
    exact tsub_le_tsub_left (mul_le_mul' le_rfl (hmono _ _ h)) _
  · have h : (z-(k : Int)).natAbs ≤ z.natAbs := by omega
    have hp : p.law z ≤ c*p.law (z-(k : Int)) := by
      calc
        _ ≤ p.law (z-(k : Int)) := hmono _ _ h
        _ = 1*p.law (z-(k : Int)) := (one_mul _).symm
        _ ≤ _ := mul_le_mul' hc le_rfl
    change p.law z-c*p.law (z-(k : Int)) ≤ _
    rw [tsub_eq_zero_of_le hp]
    exact bot_le

theorem laplaceAt_bound_of_endpoint (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (k d : Nat) (hk : k ≤ d) (c delta : ℝ≥0∞) (hc : 1 ≤ c) (hf : c ≠ ∞)
    (h : ∀ event, Law.mass (laplaceAt num den hn hd 0).law event ≤
      c*Law.mass (laplaceAt num den hn hd (d : Int)).law event+delta)
    (event : Int → Bool) :
    Law.mass (laplaceAt num den hn hd 0).law event ≤
      c*Law.mass (laplaceAt num den hn hd (k : Int)).law event+delta := by
  let p : Law Int := (laplaceAt num den hn hd 0).law
  let q : Law Int := (laplaceAt num den hn hd (k : Int)).law
  let r : Law Int := (laplaceAt num den hn hd (d : Int)).law
  have hres : (∑' z,(p z-c*q z)) ≤ delta :=
    (tsum_le_tsum (laplaceAt_hockeyStick_mono num den hn hd k d hk c hc)).trans
      (hockeyStick_le p r (laplaceAt_normalized num den hn hd _) c delta hf h)
  change p.mass event ≤ c*q.mass event+delta
  calc
    _ ≤ c*q.mass event+(∑' z,(p z-c*q z)) := by
      unfold Law.mass
      rw [← ENNReal.tsum_mul_left,← tsum_add]
      apply tsum_le_tsum
      intro z
      cases event z
      · simp
      · simp only [ite_true]
        exact le_add_tsub
    _ ≤ _ := add_le_add le_rfl hres

/-- Translation and reflection transport the entire event inequality,
    without changing the probability of any release. -/
theorem laplaceAt_isometry_mass (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x y : Int) (rev : Bool) (event : Int → Bool) :
    Law.mass (laplaceAt num den hn hd (x+(if rev then -y else y))).law event =
      Law.mass (laplaceAt num den hn hd y).law
        (fun z => event (x+(if rev then -z else z))) := by
  let f (z : Int) := x+(if rev then -z else z)
  let e : Int ≃ Int :=
    { toFun := f
      invFun := fun z => if rev then x-z else z-x
      left_inv := fun z => by cases rev <;> dsimp [f] <;> omega
      right_inv := fun z => by cases rev <;> dsimp [f] <;> omega }
  unfold Law.mass
  rw [← e.tsum_eq]
  apply tsum_congr
  intro z
  have h : (laplaceAt num den hn hd (f y)).law (f z) =
      (laplaceAt num den hn hd y).law z := by
    rw [laplaceAt_law,laplaceAt_law]
    cases rev
    · have he : f z-f y = z-y := by dsimp [f]; omega
      rw [he]
    · have he : f z-f y = -(z-y) := by dsimp [f]; omega
      rw [he,Sampler.discreteLaplace_neg]
  change (if event (f z) then (laplaceAt num den hn hd (f y)).law (f z) else 0) = _
  rw [h]

theorem laplaceAt_profile_bound (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x y : Int) (d : Nat) (h₁ : x ≤ y+(d : Int)) (h₂ : y ≤ x+(d : Int))
    (c delta : ℝ≥0∞) (hc : 1 ≤ c) (hf : c ≠ ∞)
    (h : ∀ event, Law.mass (laplaceAt num den hn hd 0).law event ≤
      c*Law.mass (laplaceAt num den hn hd (d : Int)).law event+delta)
    (event : Int → Bool) :
    Law.mass (laplaceAt num den hn hd x).law event ≤
      c*Law.mass (laplaceAt num den hn hd y).law event+delta := by
  let k := (y-x).natAbs
  let rev := decide (y < x)
  have hk : k ≤ d := by dsimp [k]; omega
  have hy : y = x+(if rev then -(k : Int) else (k : Int)) := by
    by_cases h : y < x
    · simp only [rev,k,decide_true h,ite_true]
      omega
    · simp only [rev,k,decide_false h,Bool.false_eq_true,ite_false]
      omega
  have hp := laplaceAt_isometry_mass num den hn hd x 0 rev event
  have hq := laplaceAt_isometry_mass num den hn hd x (k : Int) rev event
  rw [← hy] at hq
  have hzero : x+(if rev then -(0 : Int) else 0) = x := by
    cases rev <;> simp
  rw [hzero] at hp
  rw [hp,hq]
  exact laplaceAt_bound_of_endpoint num den hn hd k d hk c delta hc hf h _

/-- Positive rational scale, unbounded integer carrier, and a single
    outward rounding of the exact sensitivity/scale quotient. -/
def makeDiscreteLaplace (domain : IntDomain Int) (metric : AbsoluteDistance)
    (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    Measurement (IntDomain Int) AbsoluteDistance Int where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := True.intro
  eval := laplaceAt num den hn hd
  map d := PrivacyGuarantee.pureDP (Numerics.roundUp ((den : Rat)*(d : Rat)/num))
  normalized x _ := laplaceAt_normalized num den hn hd x
  private' x y d _ _ h := by
    apply PrivacyGuarantee.pureDP_sound
    · apply MaxDivergence.of_exp_bound
      · positivity
      · intro event
        have hb := laplaceAt_bound num den hn hd x y d h.1 h.2 event
        push_cast
        exact hb
    · apply MaxDivergence.of_exp_bound
      · positivity
      · intro event
        have hb := laplaceAt_bound num den hn hd y x d h.2 h.1 event
        push_cast
        exact hb

/-- A finite positive binary64 scale is an exact positive rational.
    The denominator invariant is supplied by Rat, not a second runtime check.
    Reject zero, negative scales, infinities and NaNs. -/
def makeDiscreteLaplaceFloat (domain : IntDomain Int) (metric : AbsoluteDistance) (scale : Float) :
    Option (Measurement (IntDomain Int) AbsoluteDistance Int) := do
  let s ← Model.toRat? (Numerics.ofFloat scale)
  if h : 0 < s.num.toNat then
    some (makeDiscreteLaplace domain metric s.num.toNat s.den h s.den_pos)
  else none

end OpenDP
