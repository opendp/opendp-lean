module

public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Conversion
public import FloatLib.Numerics.Enclosure.Elementary.Image
public import FloatLib.Numerics.Enclosure.Special.Erfcx
public meta import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

namespace OpenDP.Numerics

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (RationalInterval)
open FloatLib.Numerics.RationalInterval

/-- Binary64, with its exact bit-level model. No host transcendental is used
    in a certificate. -/
abbrev Binary64 := Model FloatFormat.binary64

def ofFloat (x : Float) : Binary64 := Model.ofNatBits x.toBits.toNat

def toFloat (x : Binary64) : Float := Float.ofBits x.toNatBits.toUInt64

def roundUp (q : Rat) : Binary64 :=
  Model.ofRat FloatFormat.binary64 q (mode := .up)

theorem roundUp_sound (q : Rat) : ((q : ℝ) : EReal) ≤ Model.toEReal (roundUp q) :=
  Model.le_toEReal_ofRat_up _ q (by decide)

/-- The arithmetic kernel for a positive-scale Laplace map.
    This is not yet a new measurement or a proof of its sampling law. -/
def laplaceEpsilon (d scale : Rat) : Binary64 := roundUp (d / scale)

theorem laplaceEpsilon_sound (d scale : Rat) :
    (((d / scale : Rat) : ℝ) : EReal) ≤ Model.toEReal (laplaceEpsilon d scale) :=
  roundUp_sound _

/-- The only shared operations needed by this experiment. Scalar arithmetic
    is exact in the certified instance and native in the search instance.
    Keep this dictionary local to the fixed-order formula rather than
    introducing a library-wide numerical hierarchy. -/
structure Evaluation (S I : Type) where
  point : S → I
  log : S → I
  log1p : S → I
  scale : S → I → I
  add : I → I → I
  sub : I → I → I
  small : S → Bool

/-- Stable Balle–Canonne fixed-order log-delta expression. For t = alpha-1,
    t log t - alpha log(1+t) equals alpha log(1-1/alpha) - log t.
    The branch is shared by search, certification and the real semantics. -/
def fixedOrder [OfNat S 1] [Sub S] [Mul S] [Div S] [Neg S]
    (e : Evaluation S I) (a g eps : S) : I :=
  let t := a - 1
  let correction :=
    if e.small t then
      e.sub (e.scale t (e.log t)) (e.scale a (e.log1p t))
    else
      e.sub (e.scale a (e.log1p (-(1 / a)))) (e.log t)
  e.add (e.point (t * (g - eps))) correction

/-- Only a heuristic: using x near zero avoids cancellation in log(1+x).
    Neither its error nor the search algorithm enters the proof. -/
def approxLog1p (x : Float) : Float :=
  if x.abs < 1e-8 then x else Float.log (1+x)

def approximate : Evaluation Float Float where
  point := id
  log := Float.log
  log1p := approxLog1p
  scale := (· * ·)
  add := (· + ·)
  sub := (· - ·)
  small t := decide (t ≤ 1)

def certified (precision : Nat) : Evaluation Rat RationalInterval where
  point := RationalInterval.point
  log q := FloatLib.Numerics.Enclosure.logInterval (RationalInterval.point q) precision
  log1p q := FloatLib.Numerics.Enclosure.logInterval (RationalInterval.point (1+q)) precision
  scale q i := i.scale q
  add := RationalInterval.add
  sub := RationalInterval.sub
  small t := decide (t ≤ 1)

noncomputable def exact : Evaluation Rat ℝ where
  point q := q
  log q := Real.log q
  log1p q := Real.log ((1+q : Rat) : ℝ)
  scale q r := (q : ℝ) * r
  add := (· + ·)
  sub := (· - ·)
  small t := decide (t ≤ 1)

private theorem log_sound (q : Rat) (hq : 0 < q) (n : Nat) :
    (FloatLib.Numerics.Enclosure.logInterval (RationalInterval.point q) n).Contains (Real.log q) :=
  FloatLib.Numerics.Enclosure.contains_logInterval hq (contains_point q) n

/-- The certificate is independent of how the order was selected. -/
theorem fixedOrder_sound (a g eps : Rat) (ha : 1 < a) (n : Nat) :
    (fixedOrder (certified n) a g eps).Contains (fixedOrder exact a g eps) := by
  have ht : 0 < a - 1 := sub_pos.mpr ha
  have ha0 : 0 < a := lt_trans (by norm_num) ha
  have hlog : 0 < 1 + -(1 / a) := by
    have h : 1 / a < 1 := (div_lt_iff₀ ha0).2 (by simpa using ha)
    linarith
  have hplus : 0 < (1 : Rat) + (a - 1) := by linarith
  by_cases hs : a - 1 ≤ 1
  · simp only [fixedOrder, certified, exact, decide_eq_true hs]
    exact contains_add (contains_point _) (contains_sub
      (contains_scale (log_sound _ ht n) _)
      (contains_scale (log_sound _ hplus n) _))
  · simp only [fixedOrder, certified, exact, decide_eq_false hs]
    exact contains_add (contains_point _) (contains_sub
      (contains_scale (log_sound _ hlog n) _) (log_sound _ ht n))

def upper (i : RationalInterval) : Binary64 := roundUp i.hi

theorem upper_sound (i : RationalInterval) {x : ℝ} (h : i.Contains x) :
    (x : EReal) ≤ Model.toEReal (upper i) :=
  le_trans (by exact_mod_cast h.2) (roundUp_sound i.hi)

/-- Certify the chosen binary64 order against an exact-rational zCDP curve.
    Invalid orders produce no bound. General RDP callbacks must supply their
    own certified value at this exact order. -/
def certifyZCDP (rho eps : Rat) (order : Float) (n : Nat) : Option Binary64 := do
  let a ← Model.toRat? (ofFloat order)
  if 1 < a then some (upper (fixedOrder (certified n) a (rho*a) eps)) else none

theorem certifyZCDP_sound (rho eps : Rat) (order : Float) (n : Nat)
    (b : Binary64) (h : certifyZCDP rho eps order n = some b) :
    ∃ a : Rat, Model.toRat? (ofFloat order) = some a ∧ 1 < a ∧
      ((fixedOrder exact a (rho*a) eps : ℝ) : EReal) ≤ Model.toEReal b := by
  unfold certifyZCDP at h
  cases he : Model.toRat? (ofFloat order) with
  | none => simp [he] at h
  | some a =>
    by_cases ha : 1 < a
    · have hb : upper (fixedOrder (certified n) a (rho*a) eps) = b := by
        simpa [he, ha] using h
      subst b
      exact ⟨a, rfl, ha, upper_sound _ (fixedOrder_sound _ _ _ ha _)⟩
    · simp [he, ha] at h

/-- Exact probability refinement, reusable by a future PSRN comparison. -/
def expNeg (q : Rat) (n : Nat) : RationalInterval := FloatLib.Numerics.Enclosure.expGrid (-q) n

theorem expNeg_converges (q : Rat) :
    Converges (expNeg q) (Real.exp ((-q : Rat) : ℝ)) :=
  FloatLib.Numerics.Enclosure.converges_expGrid (-q)

/-- GDP tail kernel at rational x,y, not yet the full parameter conversion.
    A failed positivity check must never certify zero delta. -/
def gdpTail (x y : Rat) (n : Nat) : Option RationalInterval :=
  let diff := (FloatLib.Numerics.Enclosure.erfcx x n).sub (FloatLib.Numerics.Enclosure.erfcx y n)
  if 0 < diff.lo then
    some ((RationalInterval.point (-(x*x))).sub
      (FloatLib.Numerics.Enclosure.logInterval (RationalInterval.point 2) n) |>.add
      (FloatLib.Numerics.Enclosure.logInterval diff n))
  else none

theorem gdpTail_sound (x y : Rat) (n : Nat) (i : RationalInterval)
    (h : gdpTail x y n = some i) :
    i.Contains (((-(x*x) : Rat) : ℝ) - Real.log 2 +
      Real.log (FloatLib.Numerics.erfcx x - FloatLib.Numerics.erfcx y)) := by
  let diff := (FloatLib.Numerics.Enclosure.erfcx x n).sub
    (FloatLib.Numerics.Enclosure.erfcx y n)
  by_cases hd : 0 < diff.lo
  · have hi : ((RationalInterval.point (-(x*x))).sub
        (FloatLib.Numerics.Enclosure.logInterval (RationalInterval.point 2) n)).add
        (FloatLib.Numerics.Enclosure.logInterval diff n) = i := by
      simpa [gdpTail, diff, hd] using h
    subst i
    have hm := contains_sub ((FloatLib.Numerics.Enclosure.converges_erfcx x).contains n)
      ((FloatLib.Numerics.Enclosure.converges_erfcx y).contains n)
    exact contains_add (contains_sub (contains_point _) (by
      simpa using log_sound 2 (by norm_num) n))
      (FloatLib.Numerics.Enclosure.contains_logInterval hd hm n)
  · simp [gdpTail, diff, hd] at h

/-- The shifted exponential is only used at nonpositive arguments.
    Clamping from below bounds the discarded tail without constructing
    an exponentially large rational denominator. -/
def shiftedExpUpper (x : Rat) : Rat :=
  (FloatLib.Numerics.Enclosure.expGrid (max x (-80)) 80).hi

theorem shiftedExpUpper_sound (x : Rat) :
    Real.exp (x : ℝ) ≤ (shiftedExpUpper x : ℝ) := by
  have h : (x : ℝ) ≤ ((max x (-80) : Rat) : ℝ) := by exact_mod_cast le_max_left x (-80)
  exact (Real.exp_le_exp.mpr h).trans
    ((FloatLib.Numerics.Enclosure.converges_expGrid (max x (-80))).contains 80).2

/-- Lower exponential bound for nonpositive arguments. Avoid evaluating
    far-tail exponentials whose contribution is negligible at this precision. -/
def shiftedExpLower (x : Rat) : Rat :=
  if -80 ≤ x ∧ x ≤ 0 then
    max 0 (FloatLib.Numerics.Enclosure.expGrid x 80).lo
  else 0

theorem shiftedExpLower_sound (x : Rat) :
    (shiftedExpLower x : ℝ) ≤ Real.exp (x : ℝ) := by
  unfold shiftedExpLower
  split
  · rw [Rat.cast_max,Rat.cast_zero]
    exact max_le (Real.exp_nonneg _) 
      ((FloatLib.Numerics.Enclosure.converges_expGrid x).contains 80).1
  · simpa only [Rat.cast_zero] using Real.exp_nonneg (x : ℝ)

/-- Certified upper bound on the discrete Laplace profile expression.
    All three exponent arguments are nonpositive at a valid cutoff.
    Work with the difference before taking its logarithm. -/
def laplaceDeltaUpper (a b r : Rat) : Rat :=
  max 0 (1-(shiftedExpLower a+shiftedExpLower b)/(1+shiftedExpUpper r))

theorem laplaceDeltaUpper_sound (a b r : Rat) :
    1-(Real.exp (a : ℝ)+Real.exp (b : ℝ))/(1+Real.exp (r : ℝ)) ≤
      (laplaceDeltaUpper a b r : ℝ) := by
  have ha := shiftedExpLower_sound a
  have hb := shiftedExpLower_sound b
  have hr := shiftedExpUpper_sound r
  have hnonneg (x : Rat) : 0 ≤ (shiftedExpLower x : ℝ) := by
    unfold shiftedExpLower
    split
    · rw [Rat.cast_max,Rat.cast_zero]
      exact le_max_left _ _
    · simp
  have hd : 0 < 1+Real.exp (r : ℝ) := by positivity
  have hfrac :
      ((shiftedExpLower a : ℝ)+(shiftedExpLower b : ℝ))/(1+(shiftedExpUpper r : ℝ)) ≤
        (Real.exp (a : ℝ)+Real.exp (b : ℝ))/(1+Real.exp (r : ℝ)) :=
    (div_le_div_of_nonneg_left (add_nonneg (hnonneg a) (hnonneg b)) hd
      (add_le_add_right hr 1)).trans
      (div_le_div_of_nonneg_right (add_le_add ha hb) hd.le)
  unfold laplaceDeltaUpper
  push_cast
  exact (sub_le_sub_left hfrac 1).trans (le_max_right _ _)

/-- Convert a finite log probability to an upper binary64 probability.
    Clamp only beyond the subnormal range; the enclosure remains positive. -/
def probabilityUpper (l : Rat) : Binary64 :=
  roundUp (min 1 (FloatLib.Numerics.Enclosure.expGrid (max l (-746)) 1100).hi)

theorem probabilityUpper_sound (l : Rat) (hl : l ≤ 0) :
    ((Real.exp (l : ℝ)) : EReal) ≤ Model.toEReal (probabilityUpper l) := by
  have h₁ : Real.exp (l : ℝ) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr (show (l : ℝ) ≤ 0 by exact_mod_cast hl)
  have h₂ : Real.exp (l : ℝ) ≤
      ((FloatLib.Numerics.Enclosure.expGrid (max l (-746)) 1100).hi : ℝ) :=
    (Real.exp_le_exp.mpr (by exact_mod_cast le_max_left l (-746))).trans
      ((FloatLib.Numerics.Enclosure.converges_expGrid (max l (-746))).contains 1100).2
  unfold probabilityUpper
  refine le_trans ?_ (roundUp_sound _)
  rw [Rat.cast_min, Rat.cast_one]
  exact EReal.coe_le_coe_iff.mpr (le_min h₁ h₂)

def logUpper (x : Rat) : Rat :=
  (FloatLib.Numerics.Enclosure.logInterval (RationalInterval.point x) 80).hi

def logLower (x : Rat) : Rat :=
  (FloatLib.Numerics.Enclosure.logInterval (RationalInterval.point x) 80).lo

theorem logUpper_sound (x : Rat) (h : 0 < x) :
    (x : ℝ) ≤ Real.exp (logUpper x : ℝ) := by
  calc
    _ = Real.exp (Real.log (x : ℝ)) := (Real.exp_log (by exact_mod_cast h)).symm
    _ ≤ _ := Real.exp_le_exp.mpr (log_sound x h 80).2

theorem logLower_sound (x : Rat) (h : 0 < x) :
    Real.exp (logLower x : ℝ) ≤ (x : ℝ) := by
  calc
    _ ≤ Real.exp (Real.log (x : ℝ)) := Real.exp_le_exp.mpr (log_sound x h 80).1
    _ = _ := Real.exp_log (by exact_mod_cast h)

def probabilityLogLower (x : Rat) : Binary64 :=
  Model.ofRat FloatFormat.binary64 (logLower x) (mode := .down)

theorem probabilityLogLower_sound (x : Rat) (h : 0 < x) :
    Model.toEReal (probabilityLogLower x) ≤ ((Real.log (x : ℝ)) : EReal) := by
  have hlog : (logLower x : ℝ) ≤ Real.log (x : ℝ) :=
    Real.exp_le_exp.mp ((logLower_sound x h).trans_eq (Real.exp_log (by exact_mod_cast h)).symm)
  exact (Model.toEReal_ofRat_down_le _ _ (by decide)).trans
    (EReal.coe_le_coe_iff.mpr hlog)

/-- Lower bound on a Bernoulli log-moment summand, after subtracting
    the certified log-moment budget. The coefficient of log q is negative. -/
def bernoulliTermLower (a g p q : Rat) : Rat :=
  a*logLower p+(1-a)*logUpper q-(a-1)*g

theorem bernoulliTermLower_sound (a g p q : Rat) (ha : 1 < a)
    (hp : 0 < p) (hq : 0 < q) :
    (bernoulliTermLower a g p q : ℝ) ≤
      (a : ℝ)*Real.log (p : ℝ)+(1-(a : ℝ))*Real.log (q : ℝ)-
        ((a : ℝ)-1)*(g : ℝ) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have ha' : 1 < (a : ℝ) := by exact_mod_cast ha
  have hl := Real.exp_le_exp.mp ((logLower_sound p hp).trans_eq (Real.exp_log hp').symm)
  have hu := Real.exp_le_exp.mp ((Real.exp_log hq').trans_le (logUpper_sound q hq))
  unfold bernoulliTermLower
  push_cast
  exact sub_le_sub_right (add_le_add
    (mul_le_mul_of_nonneg_left hl (by linarith))
    (mul_le_mul_of_nonpos_left hu (by linarith))) _

/-- A strict certificate that the Bernoulli pair exceeds an RDP budget.
    Only exponentials of nonpositive arguments are evaluated, and a
    positive normalized log summand already suffices for exclusion.
    Endpoints are left to the caller's conservative fallback. -/
def bernoulliExceeds (a g p q : Rat) : Bool :=
  if 1 < a ∧ 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 then
    let x := bernoulliTermLower a g p q
    let y := bernoulliTermLower a g (1-p) (1-q)
    decide (0 < x ∨ 0 < y ∨ 1 < shiftedExpLower x+shiftedExpLower y)
  else false

theorem bernoulliExceeds_sound (a g p q : Rat)
    (h : bernoulliExceeds a g p q = true) :
    Real.exp (((a : ℝ)-1)*(g : ℝ)) <
      (p : ℝ)^(a : ℝ)*(q : ℝ)^(1-(a : ℝ))+
        (1-(p : ℝ))^(a : ℝ)*(1-(q : ℝ))^(1-(a : ℝ)) := by
  unfold bernoulliExceeds at h
  split at h
  next hv =>
    obtain ⟨ha,hp,hp1,hq,hq1⟩ := hv
    let x := bernoulliTermLower a g p q
    let y := bernoulliTermLower a g (1-p) (1-q)
    let b := ((a : ℝ)-1)*(g : ℝ)
    have hcert : 0 < x ∨ 0 < y ∨ 1 < shiftedExpLower x+shiftedExpLower y := by
      exact of_decide_eq_true h
    have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    have hp1' : 0 < 1-(p : ℝ) := sub_pos.mpr (by exact_mod_cast hp1)
    have hq1' : 0 < 1-(q : ℝ) := sub_pos.mpr (by exact_mod_cast hq1)
    have hx := bernoulliTermLower_sound a g p q ha hp hq
    have hy := bernoulliTermLower_sound a g (1-p) (1-q) ha
      (sub_pos.mpr hp1) (sub_pos.mpr hq1)
    push_cast at hy
    have hterm (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
        Real.exp ((a : ℝ)*Real.log u+(1-(a : ℝ))*Real.log v-b) =
          u^(a : ℝ)*v^(1-(a : ℝ))/Real.exp b := by
      rw [Real.exp_sub,Real.exp_add,Real.rpow_def_of_pos hu,Real.rpow_def_of_pos hv]
      ring
    have hxl := (Real.exp_le_exp.mpr hx).trans_eq (hterm _ _ hp' hq')
    have hyl := (Real.exp_le_exp.mpr hy).trans_eq (hterm _ _ hp1' hq1')
    have hsum : 1 < Real.exp (x : ℝ)+Real.exp (y : ℝ) := by
      rcases hcert with hx0 | hy0 | hsum
      · have hpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
        have hh := Real.exp_lt_exp.mpr hpos
        rw [Real.exp_zero] at hh
        linarith [Real.exp_pos (y : ℝ)]
      · have hpos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy0
        have hh := Real.exp_lt_exp.mpr hpos
        rw [Real.exp_zero] at hh
        linarith [Real.exp_pos (x : ℝ)]
      · have hh : (1 : ℝ) < ((shiftedExpLower x : Rat) : ℝ)+((shiftedExpLower y : Rat) : ℝ) := by
          exact_mod_cast hsum
        exact hh.trans_le (add_le_add (shiftedExpLower_sound x) (shiftedExpLower_sound y))
    have hh := hsum.trans_le (add_le_add hxl hyl)
    rw [← add_div] at hh
    have hh' := (lt_div_iff₀ (Real.exp_pos b)).mp hh
    simpa only [one_mul,b] using hh'
  next => contradiction

/-- Upper bound on log(exp a + exp b), shifted by the larger argument.
    Only exponentials in [-80,0] are evaluated. -/
def logAddUpper (a b : Rat) : Rat :=
  let m := max a b
  m + logUpper (shiftedExpUpper (a-m)+shiftedExpUpper (b-m))

theorem logAddUpper_sound (a b : Rat) :
    Real.exp (a : ℝ)+Real.exp (b : ℝ) ≤ Real.exp (logAddUpper a b : ℝ) := by
  let m := max a b
  let u := shiftedExpUpper (a-m)+shiftedExpUpper (b-m)
  have ha := shiftedExpUpper_sound (a-m)
  have hb := shiftedExpUpper_sound (b-m)
  have hpos : (0 : ℝ) < (u : ℝ) := by
    dsimp [u]
    push_cast
    linarith [Real.exp_pos ((a-m : Rat) : ℝ),Real.exp_pos ((b-m : Rat) : ℝ)]
  have hu : 0 < u := by exact_mod_cast hpos
  have hsum : Real.exp ((a-m : Rat) : ℝ)+Real.exp ((b-m : Rat) : ℝ) ≤ (u : ℝ) := by
    dsimp [u]
    push_cast
    simpa only [Rat.cast_sub] using add_le_add ha hb
  have hfactor : Real.exp (a : ℝ)+Real.exp (b : ℝ) =
      Real.exp (m : ℝ)*(Real.exp ((a-m : Rat) : ℝ)+Real.exp ((b-m : Rat) : ℝ)) := by
    rw [mul_add,← Real.exp_add,← Real.exp_add]
    push_cast
    congr 2 <;> ring
  rw [hfactor]
  change _ ≤ Real.exp (((m+logUpper u : Rat) : ℝ))
  push_cast
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by simpa only [Rat.cast_sub] using hsum.trans (logUpper_sound u hu)) (Real.exp_nonneg _)

/-- Log upper bound on d+(1-d)*exp x. The zero-slack path is exact,
    and positive slack is handled by a shifted log-sum-exp. -/
def mixtureLogUpper (d x : Rat) : Option Rat :=
  if d = 0 then some x
  else if d = 1 then some 0
  else if 0 < d ∧ d < 1 then some (logAddUpper (logUpper d) (x+logUpper (1-d)))
  else none

theorem mixtureLogUpper_sound (d x y : Rat) (h : mixtureLogUpper d x = some y) :
    (1-(d : ℝ))*Real.exp (x : ℝ)+(d : ℝ) ≤ Real.exp (y : ℝ) := by
  unfold mixtureLogUpper at h
  split at h
  next hd =>
    subst d
    have he := Option.some.inj h
    subst y
    simp
  next =>
    split at h
    next hd =>
      subst d
      have he := Option.some.inj h
      subst y
      simp
    next =>
      split at h
      next hd =>
        have he := Option.some.inj h
        subst y
        have hu := logUpper_sound (1-d) (sub_pos.mpr hd.2)
        have hd' := logUpper_sound d hd.1
        have hmul : (1-(d : ℝ))*Real.exp (x : ℝ) ≤
            Real.exp ((x+logUpper (1-d) : Rat) : ℝ) := by
          push_cast at hu ⊢
          rw [Real.exp_add]
          exact (mul_le_mul_of_nonneg_right hu (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
        exact (add_le_add hmul hd').trans
          (by simpa only [add_comm] using logAddUpper_sound (logUpper d) (x+logUpper (1-d)))
      next => simp at h

/-- Lower bound on log((exp l-d)/(1-d)). Factor out exp l before
    subtracting the slack, so deep budgets do not underflow. -/
def mixtureCoreLogLower (d l : Rat) : Option Rat :=
  if d = 0 then some l
  else if 0 < d ∧ d < 1 then
    let t := logUpper d-l
    if t < 0 then
      let r := 1-shiftedExpUpper t
      if 0 < r then some (l+logLower r-logUpper (1-d)) else none
    else none
  else none

theorem mixtureCoreLogLower_sound (d l y : Rat) (h : mixtureCoreLogLower d l = some y) :
    (1-(d : ℝ))*Real.exp (y : ℝ)+(d : ℝ) ≤ Real.exp (l : ℝ) := by
  unfold mixtureCoreLogLower at h
  split at h
  next hd =>
    subst d
    have he := Option.some.inj h
    subst y
    simp
  next =>
    split at h
    next hd =>
      let t := logUpper d-l
      change (if t < 0 then _ else none) = some y at h
      split at h
      next ht =>
        let r := 1-shiftedExpUpper t
        change (if 0 < r then _ else none) = some y at h
        split at h
        next hr =>
          have he : l+logLower r-logUpper (1-d) = y := Option.some.inj h
          subst y
          have hr' : 0 < r := hr
          have h1 := logUpper_sound (1-d) (sub_pos.mpr hd.2)
          have h2 := logLower_sound r hr'
          have h3 := logUpper_sound d hd.1
          have h4 := shiftedExpUpper_sound t
          have hgood : (1-(d : ℝ))*Real.exp ((l+logLower r-logUpper (1-d) : Rat) : ℝ)
              ≤ Real.exp (l : ℝ)*(r : ℝ) := by
            push_cast at h1 ⊢
            calc
              _ ≤ Real.exp (logUpper (1-d) : ℝ) *
                  Real.exp ((l : ℝ)+(logLower r : ℝ)-(logUpper (1-d) : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
              _ = Real.exp (l : ℝ)*Real.exp (logLower r : ℝ) := by
                rw [← Real.exp_add,← Real.exp_add]
                congr 1
                ring
              _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
          have hbad : (d : ℝ) ≤ Real.exp (l : ℝ)*(shiftedExpUpper t : ℝ) := by
            calc
              _ ≤ Real.exp (logUpper d : ℝ) := h3
              _ = Real.exp (l : ℝ)*Real.exp (t : ℝ) := by
                rw [← Real.exp_add]
                dsimp [t]
                push_cast
                congr 1
                ring
              _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Real.exp_nonneg _)
          calc
            _ ≤ Real.exp (l : ℝ)*(r : ℝ)+Real.exp (l : ℝ)*(shiftedExpUpper t : ℝ) :=
              add_le_add hgood hbad
            _ = _ := by
              dsimp [r]
              push_cast
              ring
        next => simp at h
      next => simp at h
    next => simp at h

/-- Enclose log(exp x - 1) as x + log(1 - exp(-x)).
    Large positive arguments never enter the exponential kernel, and
    cancellation near zero returns no certificate if the enclosure
    cannot establish positivity. -/
def logExpm1 (x : Rat) : Option RationalInterval :=
  let r : RationalInterval :=
    ⟨1-shiftedExpUpper (-x),
      1-(if x ≤ 80 then (FloatLib.Numerics.Enclosure.expGrid (-x) 80).lo else 0)⟩
  if 0 < x ∧ 0 < r.lo then
    some ((RationalInterval.point x).add (FloatLib.Numerics.Enclosure.logInterval r 80))
  else none

theorem logExpm1_sound (x : Rat) (i : RationalInterval) (h : logExpm1 x = some i) :
    i.Contains (Real.log (Real.exp (x : ℝ)-1)) := by
  let r : RationalInterval :=
    ⟨1-shiftedExpUpper (-x),
      1-(if x ≤ 80 then (FloatLib.Numerics.Enclosure.expGrid (-x) 80).lo else 0)⟩
  by_cases hx : 0 < x ∧ 0 < r.lo
  · have hi : (RationalInterval.point x).add
        (FloatLib.Numerics.Enclosure.logInterval r 80) = i := by
      simpa [logExpm1,r,hx] using h
    subst i
    have hpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx.1
    have hr : r.Contains (1-Real.exp (-(x : ℝ))) := by
      constructor
      · change ((1-shiftedExpUpper (-x) : Rat) : ℝ) ≤ _
        push_cast
        have hu := shiftedExpUpper_sound (-x)
        push_cast at hu
        linarith
      · change _ ≤ ((1-(if x ≤ 80 then
          (FloatLib.Numerics.Enclosure.expGrid (-x) 80).lo else 0) : Rat) : ℝ)
        split
        next hsmall =>
          have hl := ((FloatLib.Numerics.Enclosure.converges_expGrid (-x)).contains 80).1
          push_cast at hl ⊢
          linarith
        next =>
          push_cast
          linarith [Real.exp_pos (-(x : ℝ))]
    have hlog := contains_add (contains_point x)
      (FloatLib.Numerics.Enclosure.contains_logInterval hx.2 hr 80)
    have hfactor : Real.exp (x : ℝ)-1 =
        Real.exp (x : ℝ)*(1-Real.exp (-(x : ℝ))) := by
      rw [mul_sub,mul_one,← Real.exp_add,add_neg_cancel,Real.exp_zero]
    have hrpos : 0 < 1-Real.exp (-(x : ℝ)) := by
      have ht : Real.exp (-(x : ℝ)) < Real.exp 0 :=
        Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_zero] at ht
      linarith
    rw [hfactor,Real.log_mul (Real.exp_pos _).ne' hrpos.ne',Real.log_exp]
    exact hlog
  · change (if 0 < x ∧ 0 < r.lo then some _ else none) = some i at h
    rw [if_neg hx] at h
    contradiction

/-- Forward Asoodeh certificate before mixture slack. -/
def asoodehLogCore (a g eps : Rat) : Option Rat := do
  if 1 < a ∧ 0 < g ∧ g < eps then
    let n ← logExpm1 ((a-1)*g)
    let d ← logExpm1 ((a-1)*eps)
    some (n.hi-logLower a-d.lo)
  else none

theorem asoodehLogCore_sound (a g eps y : Rat) (h : asoodehLogCore a g eps = some y) :
    1 < a ∧ 0 < eps ∧
      (Real.exp (((a : ℝ)-1)*(g : ℝ))-1)/
        ((a : ℝ)*(Real.exp (((a : ℝ)-1)*(eps : ℝ))-1)) ≤ Real.exp (y : ℝ) := by
  unfold asoodehLogCore at h
  split at h
  next hv =>
    cases hn : logExpm1 ((a-1)*g) with
    | none => simp [hn] at h
    | some n =>
      cases hd : logExpm1 ((a-1)*eps) with
      | none => simp [hn,hd] at h
      | some d =>
        have hy : n.hi-logLower a-d.lo = y := by simpa [hn,hd] using h
        subst y
        have ha : (1 : ℝ) < (a : ℝ) := by exact_mod_cast hv.1
        have hg : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hv.2.1
        have he : (0 : ℝ) < (eps : ℝ) := by exact_mod_cast hv.2.1.trans hv.2.2
        have hN := (logExpm1_sound _ _ hn).2
        have hD := (logExpm1_sound _ _ hd).1
        have hA := (log_sound a (by linarith [hv.1]) 80).1
        change (logLower a : ℝ) ≤ Real.log (a : ℝ) at hA
        push_cast at hN hD
        have hpN : 0 < Real.exp (((a : ℝ)-1)*(g : ℝ))-1 := by
          have := Real.exp_lt_exp.mpr (mul_pos (sub_pos.mpr ha) hg)
          rw [Real.exp_zero] at this
          linarith
        have hpD : 0 < Real.exp (((a : ℝ)-1)*(eps : ℝ))-1 := by
          have := Real.exp_lt_exp.mpr (mul_pos (sub_pos.mpr ha) he)
          rw [Real.exp_zero] at this
          linarith
        have ha0 : (0 : ℝ) < (a : ℝ) := by linarith
        refine ⟨hv.1,hv.2.1.trans hv.2.2,?_⟩
        rw [← Real.exp_log (div_pos hpN (mul_pos ha0 hpD)),
          Real.log_div hpN.ne' (mul_pos ha0 hpD).ne',Real.log_mul ha0.ne' hpD.ne']
        apply Real.exp_le_exp.mpr
        push_cast
        linarith
  next => simp at h

/-- Direct inverse of the Asoodeh bound, using the existing stable
    log-sum-exp kernel for softplus. -/
def asoodehEpsilonCore (a g l : Rat) : Option Rat := do
  if 1 < a ∧ 0 < g ∧ logUpper a+l < 0 then
    let n ← logExpm1 ((a-1)*g)
    some (max 0 (logAddUpper 0 (n.hi-logLower a-l)/(a-1)))
  else none

theorem asoodehEpsilonCore_sound (a g l e : Rat) (h : asoodehEpsilonCore a g l = some e) :
    1 < a ∧ 0 < e ∧
      Real.exp (((a : ℝ)-1)*(g : ℝ))-1 ≤
        (a : ℝ)*(Real.exp (((a : ℝ)-1)*(e : ℝ))-1)*Real.exp (l : ℝ) := by
  unfold asoodehEpsilonCore at h
  split at h
  next hv =>
    cases hn : logExpm1 ((a-1)*g) with
    | none => simp [hn] at h
    | some n =>
      let u := n.hi-logLower a-l
      let r := max 0 (logAddUpper 0 u/(a-1))
      have he : r = e := by simpa [hn,r,u] using h
      subst e
      have ha : (1 : ℝ) < (a : ℝ) := by exact_mod_cast hv.1
      have hg : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hv.2.1
      have hpN : 0 < Real.exp (((a : ℝ)-1)*(g : ℝ))-1 := by
        have ht := Real.exp_lt_exp.mpr (mul_pos (sub_pos.mpr ha) hg)
        rw [Real.exp_zero] at ht
        linarith
      have hN := (logExpm1_sound _ _ hn).2
      push_cast at hN
      have hNum : Real.exp (((a : ℝ)-1)*(g : ℝ))-1 ≤ Real.exp (n.hi : ℝ) := by
        rw [← Real.exp_log hpN]
        exact Real.exp_le_exp.mpr hN
      have hmul : logAddUpper 0 u ≤ r*(a-1) :=
        (div_le_iff₀ (sub_pos.mpr hv.1)).mp (le_max_right _ _)
      have hmul' : (logAddUpper 0 u : ℝ) ≤ ((a : ℝ)-1)*(r : ℝ) := by
        rw [mul_comm]
        exact_mod_cast hmul
      have hsoft := logAddUpper_sound 0 u
      simp only [Rat.cast_zero,Real.exp_zero] at hsoft
      have hratio : Real.exp (u : ℝ) ≤ Real.exp (((a : ℝ)-1)*(r : ℝ))-1 := by
        linarith [hsoft.trans (Real.exp_le_exp.mpr hmul')]
      have hfactor : Real.exp (n.hi : ℝ) =
          Real.exp (logLower a : ℝ)*Real.exp (u : ℝ)*Real.exp (l : ℝ) := by
        rw [← Real.exp_add,← Real.exp_add]
        congr 1
        dsimp [u]
        push_cast
        ring
      have hr : 0 < (r : ℝ) := by
        by_contra! hn
        have hx := Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.le) hn)
        rw [Real.exp_zero] at hx
        linarith [Real.exp_pos (u : ℝ)]
      refine ⟨hv.1,by exact_mod_cast hr,hNum.trans ?_⟩
      rw [hfactor]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (logLower_sound a (by linarith [hv.1])) hratio (Real.exp_nonneg _)
          (by linarith [ha])) (Real.exp_nonneg _)
  next => simp at h

open scoped Topology in
open Filter in
open MeasureTheory in
/-- The Gaussian integral above an arbitrary real cutoff, expressed using
    FloatLib's error-function specification. -/
theorem gaussianTailIntegral (c a : ℝ) (hc : 0 < c) :
    (∫ x in Set.Ioi a, Real.exp (-c*x^2)) =
      Real.sqrt (Real.pi/c)*(FloatLib.Numerics.erfc (Real.sqrt c*a)/2) := by
  have hunit (u : ℝ) : (∫ x in Set.Ioi u, Real.exp (-x^2)) =
      Real.sqrt Real.pi/2*FloatLib.Numerics.erfc u := by
    let g (x : ℝ) := Real.sqrt Real.pi/2*FloatLib.Numerics.erf x
    have hd (x : ℝ) : HasDerivAt g (Real.exp (-x^2)) x := by
      have h := (FloatLib.Numerics.hasDerivAt_erf x).const_mul (Real.sqrt Real.pi/2)
      have he : Real.sqrt Real.pi/2*(2/Real.sqrt Real.pi*Real.exp (-x^2)) =
          Real.exp (-x^2) := by field_simp
      rwa [he] at h
    have hg : Tendsto g atTop (𝓝 (Real.sqrt Real.pi/2)) := by
      simpa [g] using FloatLib.Numerics.tendsto_erf_atTop.const_mul (Real.sqrt Real.pi/2)
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hd x)
      (fun x _ => Real.exp_nonneg _) hg]
    unfold g FloatLib.Numerics.erfc
    ring
  have hfun : (fun x : ℝ => Real.exp (-c*x^2)) =
      fun x => Real.exp (-(Real.sqrt c*x)^2) := by
    funext x
    rw [mul_pow,Real.sq_sqrt hc.le,neg_mul]
  rw [hfun,integral_comp_mul_left_Ioi (fun x : ℝ => Real.exp (-x^2)) a
    (Real.sqrt_pos.mpr hc),hunit,Real.sqrt_div Real.pi_pos.le]
  simp only [smul_eq_mul]
  ring

end OpenDP.Numerics
