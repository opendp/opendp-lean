module

public import OpenDP.Samplers.Geometric
public meta import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open scoped ENNReal

namespace OpenDP.Compact.Sampler

set_option warningAsError true

/-- A block of width roughly equal to the scale avoids a geometric loop
    with expected length proportional to the scale. For positive scales
    num/den, width = floor(num/den)+1 is always positive. -/
def laplaceBlockWidth (num den : Nat) : Nat := num/den+1

/-- A uniformly drawn residue is accepted with probability exp(-den*u/num).
    The retry primitive requires entropy consumption on rejection. -/
def residueProposal (width num den : Nat) (hw : 0 < width) (hn : 0 < num) :
    Sampler (Sum (Fin width) Unit) :=
  (uniformBelowRetry width hw).bind fun u =>
    map (fun b => if b then .inl u else .inr ()) (expCoin (den*u.val) num hn)

theorem residueProposal_progress (width num den : Nat) (hw : 0 < width) (hn : 0 < num) :
    Progress (fun _ : Unit => residueProposal width num den hw hn) :=
  fun _ c t d h => bind_left_consumes (uniformBelowRetry width hw)
    (fun u => map (fun (b : Bool) => (if b then Sum.inl u else Sum.inr () : Sum (Fin width) Unit))
      (expCoin (den*u.val) num hn))
    (uniformBelowRetry_consumes width hw) c (Sum.inr t) d (by change (residueProposal width num den hw hn).run c = some (.inr t,d) at h; simpa only [residueProposal] using h)

theorem residueProposal_normalized (width num den : Nat) (hw : 0 < width) (hn : 0 < num) :
    (residueProposal width num den hw hn).Normalized :=
  normalized_bind _ _ (uniformBelowRetry_normalized width hw)
    fun _ => map_normalized _ _ (expCoin_normalized _ _ _)

theorem residueProposal_accept (width num den : Nat) (hw : 0 < width) (hn : 0 < num)
    (a : Fin width) :
    (residueProposal width num den hw hn).law (.inl a) =
      (width : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (Real.exp (-(den : ℝ)*(a.val : ℝ)/num)) := by
  unfold residueProposal map
  rw [law_bind,tsum_eq_single a]
  · rw [law_bind,tsum_fintype,Fintype.sum_bool,uniformBelowRetry_law,expCoin_true]
    push_cast
    simp [law_pure]
  · intro u hu
    rw [law_bind,tsum_fintype,Fintype.sum_bool]
    simp [law_pure,Ne.symm hu]

/-- At least the zero residue is accepted with positive probability. -/
theorem residueProposal_reject_lt (width num den : Nat) (hw : 0 < width) (hn : 0 < num) :
    (residueProposal width num den hw hn).law (.inr ()) < 1 := by
  let p := residueProposal width num den hw hn
  let z : Fin width := ⟨0,hw⟩
  have ha : p.law (.inl z) = (width : ℝ≥0∞)⁻¹ := by
    rw [residueProposal_accept]
    simp [z]
  have hsum := residueProposal_normalized width num den hw hn
  change (∑' x, p.law x) = 1 at hsum
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable] at hsum
  have hs : p.law (.inl z) + p.law (.inr ()) ≤ 1 := by
    calc
      _ ≤ (∑' a : Fin width, p.law (.inl a)) + (∑' u : Unit, p.law (.inr u)) :=
        add_le_add (le_tsum _ z) (le_tsum _ ())
      _ = 1 := hsum
  have hfinite (x : Sum (Fin width) Unit) : p.law x ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  have hr := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hs
  rw [ENNReal.toReal_add (hfinite _) (hfinite _),ENNReal.toReal_one,ha,
    ENNReal.toReal_inv,ENNReal.toReal_natCast] at hr
  have hp : 0 < ((width : ℝ)⁻¹) := by positivity
  apply (ENNReal.toReal_lt_toReal (hfinite _) (by simp)).1
  simp only [ENNReal.toReal_one]
  linarith

def laplaceResidue (width num den : Nat) (hw : 0 < width) (hn : 0 < num) :
    Sampler (Fin width) :=
  if width = 1 then pure ⟨0,hw⟩
  else retry (residueProposal width num den hw hn) (residueProposal_progress width num den hw hn)

theorem laplaceResidue_normalized (width num den : Nat) (hw : 0 < width) (hn : 0 < num) :
    (laplaceResidue width num den hw hn).Normalized := by
  unfold laplaceResidue
  split
  · exact pure_normalized _
  · exact retry_normalized _ _ (residueProposal_normalized _ _ _ _ _)
      (residueProposal_reject_lt _ _ _ _ _)

/-- The rejection normalizer is the same for every residue. Taking the
    zero-residue probability as the constant avoids evaluating a finite
    geometric sum in this proof. -/
theorem laplaceResidue_law (width num den : Nat) (hw : 0 < width) (hn : 0 < num)
    (u : Fin width) :
    (laplaceResidue width num den hw hn).law u =
      (laplaceResidue width num den hw hn).law ⟨0,hw⟩ *
        ENNReal.ofReal (Real.exp (-(den : ℝ)*(u.val : ℝ)/num)) := by
  by_cases h : width = 1
  · have hu : u = ⟨0,hw⟩ := Fin.ext (by have hv := u.isLt; omega)
    subst u
    simp
  simp only [laplaceResidue,ite_eq_right h]
  let p := residueProposal width num den hw hn
  let q := retry p (residueProposal_progress width num den hw hn)
  let z : Fin width := ⟨0,hw⟩
  have hu := retry_law p (residueProposal_progress width num den hw hn)
    (residueProposal_reject_lt width num den hw hn) u
  have hz := retry_law p (residueProposal_progress width num den hw hn)
    (residueProposal_reject_lt width num den hw hn) z
  change (q.law u).toReal = _ at hu
  change (q.law z).toReal = _ at hz
  have ha (v : Fin width) : p.law (.inl v) =
      (width : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (-(den : ℝ)*(v.val : ℝ)/num)) :=
    residueProposal_accept width num den hw hn v
  rw [ha,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hu
  rw [ha] at hz
  simp [z] at hz
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast] at hu
  have hf (v : Fin width) : q.law v ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  change q.law u = q.law z * _
  apply (ENNReal.toReal_eq_toReal_iff' (hf u)
    (ENNReal.mul_ne_top (hf z) (by simp))).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _),hu,hz]
  ring

/-- Exact geometric magnitude at rational scale num/den, using an
    independent geometric block index and exponentially tilted residue.
    The block coin's success probability is at most exp(-1). -/
def laplaceMagnitude (num den : Nat) (hn : 0 < num) (hd : 0 < den) : Sampler Nat :=
  let w := laplaceBlockWidth num den
  let hw : 0 < w := Nat.succ_pos _
  map (fun (k,u) => k*w+u.val)
    (pair (geometricExp (den*w) num hn (Nat.mul_pos hd hw))
      (laplaceResidue w num den hw hn))

theorem laplaceMagnitude_normalized (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    (laplaceMagnitude num den hn hd).Normalized := by
  unfold laplaceMagnitude
  exact map_normalized _ _ (pair_normalized _ _
    (geometricExp_normalized _ _ _ _) (laplaceResidue_normalized _ _ _ _ _))

/-- The magnitude's entire law is determined by its zero mass and the
    exponential tilt. Division with remainder is a bijection, so there
    is no convolution or infinite summation in this step. -/
theorem laplaceMagnitude_law (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (n : Nat) :
    (laplaceMagnitude num den hn hd).law n =
      (laplaceMagnitude num den hn hd).law 0 *
        ENNReal.ofReal (Real.exp (-(den : ℝ)*(n : ℝ)/num)) := by
  let w := laplaceBlockWidth num den
  have hw : 0 < w := Nat.succ_pos _
  let _ : NeZero w := ⟨Nat.ne_of_gt hw⟩
  let p := geometricExp (den*w) num hn (Nat.mul_pos hd hw)
  let q := laplaceResidue w num den hw hn
  let e : (Nat × Fin w) ≃ Nat := (Nat.divModEquiv w).symm
  have hmap (j : Nat) : (laplaceMagnitude num den hn hd).law j =
      p.law (j/w) * q.law ⟨j%w,Nat.mod_lt _ hw⟩ := by
    change (map (fun (k,u) => k*w+u.val) (pair p q)).law j = _
    have he : (fun (v : Nat × Fin w) => v.1*w+v.2.val) = e := rfl
    rw [he,map_equiv_law]
    exact pair_law p q _ _
  have hzero : (laplaceMagnitude num den hn hd).law 0 =
      p.law 0 * q.law ⟨0,hw⟩ := by
    simpa using hmap 0
  have hp (k : Nat) : p.law k = p.law 0 *
      ENNReal.ofReal (Real.exp (-(den : ℝ)*(w : ℝ)*(k : ℝ)/num)) := by
    dsimp only [p]
    rw [geometricExp_law,geometricExp_law (den*w) num hn (Nat.mul_pos hd hw) 0,
      pow_zero,mul_one,← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    have he : (k : ℝ)*(-(↑(den*w) : ℝ)/num) = -(den : ℝ)*(w : ℝ)*(k : ℝ)/num := by
      push_cast
      ring
    rw [he]
  have hq : q.law ⟨n%w,Nat.mod_lt _ hw⟩ = q.law ⟨0,hw⟩ *
      ENNReal.ofReal (Real.exp (-(den : ℝ)*((n%w : Nat) : ℝ)/num)) :=
    laplaceResidue_law w num den hw hn _
  rw [hmap n,hzero,hp (n/w),hq]
  calc
    _ = (p.law 0 * q.law ⟨0,hw⟩) *
      (ENNReal.ofReal (Real.exp (-(den : ℝ)*(w : ℝ)*((n/w : Nat) : ℝ)/num)) *
       ENNReal.ofReal (Real.exp (-(den : ℝ)*((n%w : Nat) : ℝ)/num))) := by ac_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      have h := congrArg (fun k : Nat => (k : ℝ)) (Nat.mod_add_div n w)
      push_cast at h
      have he : -(den : ℝ)*(w : ℝ)*((n/w : Nat) : ℝ)/num +
          -(den : ℝ)*((n%w : Nat) : ℝ)/num = -(den : ℝ)*(n : ℝ)/num := by
        rw [← h]
        ring
      rw [he]

/-- Shifting the magnitude by k multiplies its probability by exactly
    exp(-den*k/num). The inverse shift identity is the one needed by
    the privacy proof of a difference of independent magnitudes. -/
theorem laplaceMagnitude_shift (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (n k : Nat) :
    (laplaceMagnitude num den hn hd).law n =
      ENNReal.ofReal (Real.exp ((den : ℝ)*(k : ℝ)/num)) *
        (laplaceMagnitude num den hn hd).law (n+k) := by
  rw [laplaceMagnitude_law num den hn hd n,
    laplaceMagnitude_law num den hn hd (n+k)]
  let c := (laplaceMagnitude num den hn hd).law 0
  let x : ℝ := (den : ℝ)*(k : ℝ)/num
  let y : ℝ := -(den : ℝ)*((n+k : Nat) : ℝ)/num
  change c * ENNReal.ofReal (Real.exp (-(den : ℝ)*(n : ℝ)/num)) =
    ENNReal.ofReal (Real.exp x) * (c * ENNReal.ofReal (Real.exp y))
  have he : x+y = -(den : ℝ)*(n : ℝ)/num := by
    dsimp [x,y]
    push_cast
    ring
  rw [← he,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  ac_rfl

/-- The difference of two independent geometric magnitudes is discrete
    Laplace. This initially favors reuse of the existing shift proof;
    signed-magnitude rejection can be compared on end-to-end performance. -/
def discreteLaplace (num den : Nat) (hn : 0 < num) (hd : 0 < den) : Sampler Int :=
  map (fun (a,b) => (a : Int) - (b : Int))
    (pair (laplaceMagnitude num den hn hd) (laplaceMagnitude num den hn hd))

theorem discreteLaplace_normalized (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    (discreteLaplace num den hn hd).Normalized :=
  map_normalized _ _ (pair_normalized _ _
    (laplaceMagnitude_normalized _ _ _ _) (laplaceMagnitude_normalized _ _ _ _))


/-- Evaluate a single fiber of the difference of independent magnitudes.
    The two signs use the same sum, via exchanging the magnitudes. -/
theorem discreteLaplace_fiber (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (z : Int) :
    (discreteLaplace num den hn hd).law z =
      ∑' ab : Nat × Nat, if (ab.1 : Int)-(ab.2 : Int) = z then
        (laplaceMagnitude num den hn hd).law ab.1 *
          (laplaceMagnitude num den hn hd).law ab.2 else 0 := by
  unfold discreteLaplace map
  rw [law_bind]
  apply tsum_congr
  rintro ⟨a,b⟩
  rw [pair_law,law_pure]
  by_cases h : (a : Int)-(b : Int) = z <;> simp [h,Ne.symm]

theorem discreteLaplace_neg (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (z : Int) :
    (discreteLaplace num den hn hd).law (-z) =
      (discreteLaplace num den hn hd).law z := by
  rw [discreteLaplace_fiber,discreteLaplace_fiber]
  let e : Nat × Nat ≃ Nat × Nat := Equiv.prodComm Nat Nat
  rw [← e.tsum_eq]
  apply tsum_congr
  rintro ⟨a,b⟩
  change (if (b : Int)-(a : Int) = -z then _ else _) =
    (if (a : Int)-(b : Int) = z then _ else _)
  have he : (b : Int)-(a : Int) = -z ↔ (a : Int)-(b : Int) = z := by omega
  by_cases h : (a : Int)-(b : Int) = z
  · rw [ite_eq_left (he.mpr h),ite_eq_left h]
    change (laplaceMagnitude num den hn hd).law b * (laplaceMagnitude num den hn hd).law a = _
    exact mul_comm _ _
  · rw [ite_eq_right (fun h' => h (he.mp h')),ite_eq_right h]

private theorem discreteLaplace_negative_fiber (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (k : Nat) :
    (discreteLaplace num den hn hd).law (-(k : Int)) =
      ∑' a : Nat, (laplaceMagnitude num den hn hd).law a *
        (laplaceMagnitude num den hn hd).law (a+k) := by
  rw [discreteLaplace_fiber,tsum_prod']
  apply tsum_congr
  intro a
  rw [tsum_eq_single (a+k)]
  · simp
  · intro b hb
    have he : (a : Int)-(b : Int) ≠ -(k : Int) := by omega
    simp [he]

/-- Exact relative point mass, with the zero mass as normalizer.
    No transcendental arithmetic is executed by this theorem. -/
theorem discreteLaplace_law_relative (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (z : Int) :
    (discreteLaplace num den hn hd).law z =
      (discreteLaplace num den hn hd).law 0 *
        ENNReal.ofReal (Real.exp (-(den : ℝ)*(z.natAbs : ℝ)/num)) := by
  have hneg (k : Nat) :
      (discreteLaplace num den hn hd).law (-(k : Int)) =
        (discreteLaplace num den hn hd).law 0 *
          ENNReal.ofReal (Real.exp (-(den : ℝ)*(k : ℝ)/num)) := by
    let p := laplaceMagnitude num den hn hd
    let r := ENNReal.ofReal (Real.exp (-(den : ℝ)*(k : ℝ)/num))
    have hz := discreteLaplace_negative_fiber num den hn hd 0
    simp only [Nat.cast_zero,neg_zero,Nat.add_zero] at hz
    rw [discreteLaplace_negative_fiber,hz,← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro a
    have hshift : p.law (a+k) = p.law a*r := by
      dsimp [p,r]
      rw [laplaceMagnitude_law num den hn hd (a+k),laplaceMagnitude_law num den hn hd a]
      rw [mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      congr 2
      push_cast
      ring
    rw [hshift,mul_assoc]
  cases z with
  | ofNat k =>
    change (discreteLaplace num den hn hd).law (k : Int) = _
    exact (discreteLaplace_neg num den hn hd (k : Int)).symm.trans (hneg k)
  | negSucc k =>
    change (discreteLaplace num den hn hd).law (-((k+1 : Nat) : Int)) =
      (discreteLaplace num den hn hd).law 0 *
        ENNReal.ofReal (Real.exp (-(den : ℝ)*((k+1 : Nat) : ℝ)/num))
    exact hneg (k+1)



/-- Split the integer carrier into nonnegative and strictly negative
    integers, without duplicating zero in the normalization sum. -/
noncomputable def intSignEquiv : Nat ⊕ Nat ≃ Int where
  toFun := fun z => match z with
    | .inl n => Int.ofNat n
    | .inr n => Int.negSucc n
  invFun := fun z => match z with
    | .ofNat n => .inl n
    | .negSucc n => .inr n
  left_inv := fun z => by cases z <;> rfl
  right_inv := fun z => by cases z <;> rfl

theorem discreteLaplace_law_pow (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (z : Int) :
    (discreteLaplace num den hn hd).law z =
      (discreteLaplace num den hn hd).law 0 *
        (ENNReal.ofReal (Real.exp (-(den : ℝ)/num)))^z.natAbs := by
  rw [discreteLaplace_law_relative,← ENNReal.ofReal_pow (Real.exp_nonneg _),
    ← Real.exp_nat_mul]
  congr 2
  ring

/-- Normalization gives the familiar geometric normalizer. Express the
    identity without division by a potentially zero ENNReal quantity. -/
theorem discreteLaplace_zero_mul (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    let r := ENNReal.ofReal (Real.exp (-(den : ℝ)/num))
    (discreteLaplace num den hn hd).law 0 * (1+r) = 1-r := by
  dsimp only
  let p := discreteLaplace num den hn hd
  let r := ENNReal.ofReal (Real.exp (-(den : ℝ)/num))
  have hr : r < 1 := by
    dsimp [r]
    rw [← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hd)) (by positivity)
  have hsum : (∑' z : Int,p.law z) = 1 :=
    discreteLaplace_normalized num den hn hd
  have hsplit : (∑' z : Nat ⊕ Nat,p.law (intSignEquiv z)) = 1 := by
    rw [intSignEquiv.tsum_eq]
    exact hsum
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable] at hsplit
  have hpos (n : Nat) : p.law (intSignEquiv (.inl n)) = p.law 0*r^n :=
    discreteLaplace_law_pow num den hn hd (Int.ofNat n)
  have hneg (n : Nat) : p.law (intSignEquiv (.inr n)) = p.law 0*r^(n+1) :=
    discreteLaplace_law_pow num den hn hd (Int.negSucc n)
  simp only [hpos,hneg,ENNReal.tsum_mul_left,ENNReal.tsum_geometric,
    ENNReal.tsum_geometric_add_one] at hsplit
  have hsub : 1-r ≠ 0 := ne_of_gt (tsub_pos_of_lt hr)
  have hfin : 1-r ≠ ∞ := ENNReal.sub_ne_top (by simp)
  have hm := congrArg (fun x : ℝ≥0∞ => x*(1-r)) hsplit
  rw [add_mul, mul_assoc, ENNReal.inv_mul_cancel hsub hfin, mul_one] at hm
  have hh : (p.law 0*(r*(1-r)⁻¹))*(1-r) = p.law 0*r := by
    rw [mul_assoc,mul_assoc,ENNReal.inv_mul_cancel hsub hfin,mul_one]
  rw [hh,one_mul] at hm
  simpa only [mul_add,mul_one] using hm

/-- The two one-sided geometric tails share the same closed form. -/
theorem discreteLaplace_tail (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (k : Nat) :
    let r := ENNReal.ofReal (Real.exp (-(den : ℝ)/num))
    (∑' n : Nat,(discreteLaplace num den hn hd).law ((n+k : Nat) : Int)) =
      r^k/(1+r) := by
  dsimp only
  let p := discreteLaplace num den hn hd
  let r := ENNReal.ofReal (Real.exp (-(den : ℝ)/num))
  have hr : r < 1 := by
    dsimp [r]
    rw [← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hd)) (by positivity)
  have hz : p.law 0*(1+r) = 1-r := discreteLaplace_zero_mul num den hn hd
  have hsub : 1-r ≠ 0 := ne_of_gt (tsub_pos_of_lt hr)
  have hfin : 1-r ≠ ∞ := ENNReal.sub_ne_top (by simp)
  have hadd : 1+r ≠ ∞ := ENNReal.add_ne_top.mpr ⟨by simp,ne_top_of_le_ne_top (by simp) hr.le⟩
  have hnz : 1+r ≠ 0 := by simp
  have hnormal : p.law 0*(1-r)⁻¹ = (1+r)⁻¹ := by
    calc
      _ = p.law 0*((1+r)*(1+r)⁻¹)*(1-r)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hnz hadd,mul_one]
      _ = (1+r)⁻¹*((p.law 0*(1+r))*(1-r)⁻¹) := by ac_rfl
      _ = _ := by rw [hz,ENNReal.mul_inv_cancel hsub hfin,mul_one]
  have hpoint (n : Nat) : p.law ((n+k : Nat) : Int) = (p.law 0*r^k)*r^n := by
    rw [discreteLaplace_law_pow]
    change p.law 0*r^(n+k) = _
    rw [pow_add]
    ac_rfl
  change (∑' n : Nat,p.law ((n+k : Nat) : Int)) = _
  simp only [hpoint,ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  change (p.law 0*r^k)*(1-r)⁻¹ = r^k/(1+r)
  calc
    _ = r^k*(p.law 0*(1-r)⁻¹) := by ac_rfl
    _ = _ := by rw [hnormal,div_eq_mul_inv]


end OpenDP.Compact.Sampler
