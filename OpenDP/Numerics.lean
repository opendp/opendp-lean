module

public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Conversion
public import FloatLib.Numerics.Enclosure.Elementary.Image
public import FloatLib.Numerics.Enclosure.Special.Erfcx

@[expose] public section

namespace OpenDP.Numerics

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (RationalInterval)
open FloatLib.Numerics.RationalInterval
open FloatLib.Numerics (Enclosure)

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
  log q := Enclosure.logInterval (RationalInterval.point q) precision
  log1p q := Enclosure.logInterval (RationalInterval.point (1+q)) precision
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
    (Enclosure.logInterval (RationalInterval.point q) n).Contains (Real.log q) :=
  Enclosure.contains_logInterval hq (contains_point q) n

/-- The certificate is independent of how the order was selected. -/
theorem fixedOrder_sound (a g eps : Rat) (ha : 1 < a) (n : Nat) :
    (fixedOrder (certified n) a g eps).Contains (fixedOrder exact a g eps) := by
  have ht : 0 < a - 1 := sub_pos.mpr ha
  have ha0 : 0 < a := lt_trans (by norm_num) ha
  have hlog : 0 < 1 + -(1 / a) := by
    have h : 1 / a < 1 := (div_lt_iff₀ ha0).2 (by simpa using ha)
    linarith
  by_cases hs : a - 1 ≤ 1
  · simp only [fixedOrder, certified, exact, decide_eq_true hs, if_true]
    exact contains_add (contains_point _) (contains_sub
      (contains_scale (log_sound _ ht n) _)
      (contains_scale (log_sound _ (by linarith) n) _))
  · simp only [fixedOrder, certified, exact, decide_eq_false hs, if_false]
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
      (fixedOrder exact a (rho*a) eps : EReal) ≤ Model.toEReal b := by
  unfold certifyZCDP at h
  cases he : Model.toRat? (ofFloat order) with
  | none => simp [he] at h
  | some a =>
    simp only [he, Option.bind_some] at h
    split at h
    next ha =>
      cases h
      exact ⟨a, rfl, ha, upper_sound _ (fixedOrder_sound _ _ _ ha _)⟩
    next => contradiction

/-- Exact probability refinement, reusable by a future PSRN comparison. -/
def expNeg (q : Rat) (n : Nat) : RationalInterval := Enclosure.expGrid (-q) n

theorem expNeg_converges (q : Rat) :
    Converges (expNeg q) (Real.exp ((-q : Rat) : ℝ)) :=
  Enclosure.converges_expGrid (-q)

/-- GDP tail kernel at rational x,y, not yet the full parameter conversion.
    A failed positivity check must never certify zero delta. -/
def gdpTail (x y : Rat) (n : Nat) : Option RationalInterval :=
  let diff := (Enclosure.erfcx x n).sub (Enclosure.erfcx y n)
  if 0 < diff.lo then
    some ((RationalInterval.point (-(x*x))).sub
      (Enclosure.logInterval (RationalInterval.point 2) n) |>.add
      (Enclosure.logInterval diff n))
  else none

theorem gdpTail_sound (x y : Rat) (n : Nat) (i : RationalInterval)
    (h : gdpTail x y n = some i) :
    i.Contains (((-(x*x) : Rat) : ℝ) - Real.log 2 +
      Real.log (FloatLib.Numerics.erfcx x - FloatLib.Numerics.erfcx y)) := by
  unfold gdpTail at h
  split at h
  next hd =>
    cases h
    have hm := contains_sub ((Enclosure.converges_erfcx x).contains n)
      ((Enclosure.converges_erfcx y).contains n)
    exact contains_add (contains_sub (contains_point _) (by
      simpa using log_sound 2 (by norm_num) n))
      (Enclosure.contains_logInterval hd hm n)
  next => contradiction

end OpenDP.Numerics
