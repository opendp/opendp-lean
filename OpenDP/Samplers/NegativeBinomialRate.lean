module

public import OpenDP.Samplers.NegativeBinomialDerivative
public import OpenDP.Numerics
public import FloatLib.Numerics.Enclosure.Interval.ExactProof
public import FloatLib.Numerics.Enclosure.Elementary.BinaryGridProof
public import FloatLib.Numerics.Enclosure.Rational.Product

@[expose] public section

namespace OpenDP.Compact.Sampler

open FloatLib.Numerics (RationalInterval)
open FloatLib.Numerics.RationalInterval

set_option warningAsError true

private theorem contains_mul' {a b : RationalInterval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.mul b).Contains (x*y) :=
  (contains_iff_containsReal _ _).2
    (FloatLib.Numerics.Interval.Exact.containsReal_mul
      ((contains_iff_containsReal _ _).1 hx) ((contains_iff_containsReal _ _).1 hy))

/-- Division is permitted only when the denominator enclosure excludes zero. -/
def meanQuotient (a b : RationalInterval) : Option RationalInterval :=
  if b.hi < 0 ∨ 0 < b.lo then
    some (FloatLib.Numerics.Interval.Exact.div a b)
  else none

theorem meanQuotient_sound (a b i : RationalInterval) {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) (h : meanQuotient a b = some i) :
    i.Contains (x/y) := by
  unfold meanQuotient at h
  split at h
  next hn =>
    have he := Option.some.inj h
    subst i
    exact (contains_iff_containsReal _ _).2
      (FloatLib.Numerics.Interval.Exact.containsReal_div hn
        ((contains_iff_containsReal _ _).1 hx) ((contains_iff_containsReal _ _).1 hy))
  next => contradiction

/-- Fixed-grid elementary enclosures avoid the enormous exact rational
    denominators produced by a power of a logarithm enclosure. Every
    endpoint remains certified, independently of the grid resolution. -/
def countLogBounds (i : RationalInterval) (precision : Nat) : RationalInterval :=
  let log := fun x => FloatLib.Numerics.Enclosure.BinaryGrid.log x (precision/2+8) (precision+32)
  ⟨(log i.lo).lo,(log i.hi).hi⟩

theorem countLogBounds_sound (i : RationalInterval) (precision : Nat) (hlo : 0 < i.lo)
    {x : ℝ} (hx : i.Contains x) : (countLogBounds i precision).Contains (Real.log x) := by
  have hlo' : 0 < (i.lo : ℝ) := by exact_mod_cast hlo
  have hx' : 0 < x := hlo'.trans_le hx.1
  have hhi : 0 < i.hi := by exact_mod_cast hx'.trans_le hx.2
  exact ⟨(FloatLib.Numerics.Enclosure.BinaryGrid.contains_log i.lo _ _ hlo).1.trans
      (Real.log_le_log hlo' hx.1),
    (Real.log_le_log hx' hx.2).trans
      (FloatLib.Numerics.Enclosure.BinaryGrid.contains_log i.hi _ _ hhi).2⟩

def countExpBounds (i : RationalInterval) (precision : Nat) : RationalInterval :=
  ⟨(FloatLib.Numerics.Enclosure.expGrid i.lo precision).lo,
    (FloatLib.Numerics.Enclosure.expGrid i.hi precision).hi⟩

theorem countExpBounds_sound (i : RationalInterval) (precision : Nat)
    {x : ℝ} (hx : i.Contains x) : (countExpBounds i precision).Contains (Real.exp x) :=
  ⟨((FloatLib.Numerics.Enclosure.converges_expGrid i.lo).contains precision).1.trans
      (Real.exp_le_exp.mpr hx.1),
    (Real.exp_le_exp.mpr hx.2).trans
      ((FloatLib.Numerics.Enclosure.converges_expGrid i.hi).contains precision).2⟩

def countPowerBounds (i : RationalInterval) (eta : Rat) (precision : Nat) : RationalInterval :=
  countExpBounds ((countLogBounds i precision).scale eta) precision

theorem countPowerBounds_sound (i : RationalInterval) (eta : Rat) (precision : Nat)
    (hlo : 0 < i.lo) {x : ℝ} (hx : i.Contains x) :
    (countPowerBounds i eta precision).Contains (x^(eta : ℝ)) := by
  have hx' : 0 < x := (show 0 < (i.lo : ℝ) by exact_mod_cast hlo).trans_le hx.1
  rw [Real.rpow_def_of_pos hx',mul_comm (Real.log x)]
  exact countExpBounds_sound _ _ (contains_scale (countLogBounds_sound i precision hlo hx) eta)

/-- A checked enclosure of the expected count at the actual rational rate.
    Inconclusive interval arithmetic returns none, never a finite bound.
    The precision is public and does not affect the sampling distribution. -/
def negativeBinomialMeanBounds (rate eta : Rat) (precision : Nat) :
    Option RationalInterval := do
  let q := Numerics.expNeg rate precision
  let gamma := (point 1).sub q
  if 0 < gamma.lo then
    if eta = 0 then
      let logGamma := countLogBounds gamma precision
      meanQuotient q.neg (gamma.mul logGamma)
    else
      let power := countPowerBounds gamma eta precision
      meanQuotient (q.scale eta) (gamma.mul ((point 1).sub power))
  else none

noncomputable def negativeBinomialMeanReal (rate eta : Rat) : ℝ :=
  let q := Real.exp (-(rate : ℝ))
  if eta = 0 then -q/((1-q)*Real.log (1-q))
  else (eta : ℝ)*q/((1-q)*(1-(1-q)^(eta : ℝ)))

theorem negativeBinomialMeanBounds_sound (rate eta : Rat) (precision : Nat)
    (i : RationalInterval) (h : negativeBinomialMeanBounds rate eta precision = some i) :
    i.Contains (negativeBinomialMeanReal rate eta) := by
  let q := Numerics.expNeg rate precision
  let gamma := (point 1).sub q
  let Q := Real.exp (-(rate : ℝ))
  have hq : q.Contains Q := by
    simpa [q,Q] using (Numerics.expNeg_converges rate).contains precision
  have hg : gamma.Contains (1-Q) := by
    simpa [gamma] using contains_sub (contains_point 1) hq
  by_cases hgamma : 0 < gamma.lo
  · by_cases he : eta = 0
    · have hi : meanQuotient q.neg (gamma.mul
          (countLogBounds gamma precision)) = some i := by
        simpa [negativeBinomialMeanBounds,q,gamma,hgamma,he] using h
      have hl := countLogBounds_sound gamma precision hgamma hg
      simpa [negativeBinomialMeanReal,he,Q] using
        meanQuotient_sound _ _ _ (contains_neg hq) (contains_mul' hg hl) hi
    · let power := countPowerBounds gamma eta precision
      have hi : meanQuotient (q.scale eta)
          (gamma.mul ((point 1).sub power)) = some i := by
        simpa [negativeBinomialMeanBounds,q,gamma,hgamma,he,power] using h
      have hpow : power.Contains ((1-Q)^(eta : ℝ)) :=
        countPowerBounds_sound gamma eta precision hgamma hg
      have hd : ((point 1).sub power).Contains (1-(1-Q)^(eta : ℝ)) := by
        simpa using contains_sub (contains_point 1) hpow
      simpa [negativeBinomialMeanReal,he,Q] using
        meanQuotient_sound _ _ _ (contains_scale hq eta) (contains_mul' hg hd) hi
  · simp [negativeBinomialMeanBounds,q,gamma,hgamma] at h

/-- A candidate rate is acceptable only if the certified upper endpoint
    meets the requested mean. This check is independent of how a candidate
    rate was found. -/
def negativeBinomialRateOK (rate eta mean : Rat) (precision : Nat) : Bool :=
  if 0 < rate then
    match negativeBinomialMeanBounds rate eta precision with
    | some i => decide (i.hi ≤ mean)
    | none => false
  else false

theorem negativeBinomialRateOK_sound (rate eta mean : Rat) (precision : Nat)
    (h : negativeBinomialRateOK rate eta mean precision = true) :
    0 < rate ∧ negativeBinomialMeanReal rate eta ≤ (mean : ℝ) := by
  unfold negativeBinomialRateOK at h
  split at h
  next hr =>
    cases hi : negativeBinomialMeanBounds rate eta precision with
    | none => simp [hi] at h
    | some i =>
      have hb : i.hi ≤ mean := by simpa [hi] using h
      exact ⟨hr,(negativeBinomialMeanBounds_sound _ _ _ _ hi).2.trans
        (by exact_mod_cast hb)⟩
  next => contradiction


/-- Dyadic trial rates cover a wide range without repeatedly halving from
    a rate near one. Failure to certify is treated as an unsuccessful
    trial, even if the actual mean might satisfy the requested bound. -/
def rateAt (e : Int) : Rat :=
  if e < 0 then 1/(2 : Rat)^(-e).toNat else (2 : Rat)^e.toNat

/-- Search a public, bounded range of rates. The bracket is only a
    numerical heuristic; the final independent certificate establishes
    the bound. The mean-one point mass is handled by the caller. -/
def resolveNegativeBinomialRate (mean eta : Rat) : Option Rat := Id.run do
  if mean ≤ 1 || eta ≤ -1 || 1 < eta then return none
  let ok := fun rate => negativeBinomialRateOK rate eta mean 128
  let mut lo : Int := -1074
  let mut hi : Int := 6
  if !ok (rateAt hi) then return none
  for _ in [:11] do
    if lo+1 < hi then
      let mid := (lo+hi)/2
      if ok (rateAt mid) then hi := mid else lo := mid
  let mut a := rateAt lo
  let mut b := rateAt hi
  for _ in [:16] do
    let mid := (a+b)/2
    if ok mid then b := mid else a := mid
  return some b

/-- Expose only a rate with an independent, checked certificate. -/
def certifyNegativeBinomialRate (mean eta : Rat) : Option Rat := do
  let rate ← resolveNegativeBinomialRate mean eta
  if negativeBinomialRateOK rate eta mean 128 then some rate else none

theorem certifyNegativeBinomialRate_sound (mean eta rate : Rat)
    (h : certifyNegativeBinomialRate mean eta = some rate) :
    0 < rate ∧ negativeBinomialMeanReal rate eta ≤ (mean : ℝ) := by
  unfold certifyNegativeBinomialRate at h
  cases hs : resolveNegativeBinomialRate mean eta with
  | none => simp [hs] at h
  | some candidate =>
    by_cases hc : negativeBinomialRateOK candidate eta mean 128 = true
    · have he : candidate = rate := by simpa [hs,hc] using h
      subst rate
      exact negativeBinomialRateOK_sound _ _ _ _ hc
    · simp [hs,hc] at h


/-- Convert a positive rational to the exact natural-number parameters
    used by the exponential and Bernoulli samplers. -/
private theorem positiveRat_parts (x : Rat) (hx : 0 < x) :
    (x.num.toNat : ℝ)/(x.den : ℝ) = (x : ℝ) := by
  have hn : 0 ≤ x.num := (Rat.num_pos.mpr hx).le
  have he : (x.num.toNat : ℝ) = (x.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  rw [he,Rat.cast_def]

private theorem shape_le (eta : Rat) (he : -1 < eta ∧ eta ≤ 1) :
    (eta+1).num.toNat ≤ 2*(eta+1).den := by
  have hp : 0 < eta+1 := by linarith [he.1]
  have h := positiveRat_parts (eta+1) hp
  have hd : (0 : ℝ) < (eta+1).den := by exact_mod_cast (eta+1).den_pos
  have hle : ((eta+1 : Rat) : ℝ) ≤ 2 := by
    exact_mod_cast (show eta+1 ≤ 2 by linarith [he.2])
  have h' := (div_le_iff₀ hd).mp (h.trans_le hle)
  exact_mod_cast h'

/-- The sampler and mean certificate take the identical rational rate
    and shape; no floating-point conversion intervenes. -/
def negativeBinomialAtRate (rate eta : Rat) (hr : 0 < rate)
    (_he : -1 < eta ∧ eta ≤ 1) : Sampler Nat :=
  negativeBinomialExp rate.num.toNat rate.den (eta+1).num.toNat (eta+1).den
    rate.den_pos (by have h := Rat.num_pos.mpr hr; omega) (eta+1).den_pos

theorem negativeBinomialAtRate_normalized (rate eta : Rat) (hr : 0 < rate)
    (he : -1 < eta ∧ eta ≤ 1) :
    (negativeBinomialAtRate rate eta hr he).Normalized := by
  unfold negativeBinomialAtRate
  exact negativeBinomialExp_normalized _ _ _ _ _ _ _ (shape_le eta he)

theorem negativeBinomialAtRate_expected (rate eta : Rat) (hr : 0 < rate)
    (he : -1 < eta ∧ eta ≤ 1) :
    HasSum (fun n : Nat => (n : ℝ)*((negativeBinomialAtRate rate eta hr he).law n).toReal)
      (negativeBinomialMeanReal rate eta) := by
  have hrate := positiveRat_parts rate hr
  have hs : 0 < eta+1 := by linarith [he.1]
  have hshape : ((eta+1).num.toNat : ℝ)/((eta+1).den : ℝ)-1 = (eta : ℝ) := by
    rw [positiveRat_parts (eta+1) hs,Rat.cast_add,Rat.cast_one]
    ring
  have hn : 0 < rate.num.toNat := by
    have h := Rat.num_pos.mpr hr
    omega
  by_cases hz : eta = 0
  · subst eta
    have hm := negativeBinomialExp_mean_zero rate.num.toNat rate.den 1 rate.den_pos hn (by decide)
    dsimp only at hm
    rw [show -(rate.num.toNat : ℝ)/(rate.den : ℝ) = -(rate : ℝ) by rw [neg_div,hrate]] at hm
    simpa [negativeBinomialAtRate,negativeBinomialMeanReal] using hm
  · have hne : ((eta+1).num.toNat : ℝ)/((eta+1).den : ℝ)-1 ≠ 0 := by
      rw [hshape]
      exact_mod_cast hz
    have hm := negativeBinomialExp_mean_nonzero rate.num.toNat rate.den
      (eta+1).num.toNat (eta+1).den rate.den_pos hn (eta+1).den_pos (shape_le eta he) hne
    dsimp only at hm
    rw [show -(rate.num.toNat : ℝ)/(rate.den : ℝ) = -(rate : ℝ) by rw [neg_div,hrate],hshape] at hm
    simpa [negativeBinomialAtRate,negativeBinomialMeanReal,hz] using hm

theorem negativeBinomialAtRate_certified (mean eta rate : Rat)
    (h : certifyNegativeBinomialRate mean eta = some rate)
    (hr : 0 < rate) (he : -1 < eta ∧ eta ≤ 1) :
    (∑' n : Nat, (n : ℝ)*((negativeBinomialAtRate rate eta hr he).law n).toReal) ≤ (mean : ℝ) := by
  rw [(negativeBinomialAtRate_expected rate eta hr he).tsum_eq]
  exact (certifyNegativeBinomialRate_sound mean eta rate h).2


/-- The rational-rate sampler's derivative uses its certified mean and
    the exact rate and shape supplied to execution. -/
theorem negativeBinomialAtRate_derivative (rate eta : Rat) (hr : 0 < rate)
    (he : -1 < eta ∧ eta ≤ 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : Nat => (n+1 : ℝ)*((negativeBinomialAtRate rate eta hr he).law (n+1)).toReal*t^n)
      (negativeBinomialMeanReal rate eta *
        ((1-Real.exp (-(rate : ℝ)))/(1-Real.exp (-(rate : ℝ))*t))^((eta : ℝ)+1)) := by
  let count := negativeBinomialAtRate rate eta hr he
  have hmean := negativeBinomialAtRate_expected rate eta hr he
  have htail : HasSum (fun n : Nat => (n+1 : ℝ)*(count.law (n+1)).toReal)
      (negativeBinomialMeanReal rate eta) := by
    simpa [count, Nat.cast_succ] using (hasSum_nat_add_iff' 1).2 hmean
  have hn : 0 < rate.num.toNat := by
    have h := Rat.num_pos.mpr hr
    omega
  have hs : 0 < eta+1 := by linarith [he.1]
  have hshape := positiveRat_parts (eta+1) hs
  rw [Rat.cast_add,Rat.cast_one] at hshape
  have h := negativeBinomialExp_derivative rate.num.toNat rate.den
    (eta+1).num.toNat (eta+1).den rate.den_pos hn (eta+1).den_pos (shape_le eta he) t ht
  change HasSum (fun n : Nat => (n+1 : ℝ)*(count.law (n+1)).toReal*t^n)
      ((∑' n : Nat, (n+1 : ℝ)*(count.law (n+1)).toReal) *
        ((1-Real.exp (-(rate.num.toNat : ℝ)/(rate.den : ℝ)))^
          ((eta+1).num.toNat/( (eta+1).den : ℝ)) /
        (1-Real.exp (-(rate.num.toNat : ℝ)/(rate.den : ℝ))*t)^
          ((eta+1).num.toNat/((eta+1).den : ℝ)))) at h
  rw [htail.tsum_eq, neg_div, positiveRat_parts rate hr, hshape] at h
  have hr' : 0 < (rate : ℝ) := by exact_mod_cast hr
  have hq : Real.exp (-(rate : ℝ)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  rw [Real.div_rpow (sub_nonneg.mpr hq.le)
    (sub_nonneg.mpr ((mul_le_of_le_one_right (Real.exp_nonneg _) ht.2).trans hq.le))]
  exact h

theorem negativeBinomialAtRate_zero (rate eta : Rat) (hr : 0 < rate)
    (he : -1 < eta ∧ eta ≤ 1) :
    (negativeBinomialAtRate rate eta hr he).law 0 = 0 := by
  unfold negativeBinomialAtRate
  exact negativeBinomialExp_zero _ _ _ _ _ _ _ (shape_le eta he)

end OpenDP.Compact.Sampler
