module

public import OpenDP.Probability.Definitions
public import OpenDP.Numerics.Definitions
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Addition
public meta import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public meta import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

/-- Epsilon is an executable binary64 bound on a real divergence.
    At +infinity the bound is vacuous, including when the two laws have
    disjoint supports. NaN and negative epsilon never certify anything. -/
def MaxDivergence.Holds (eps : Numerics.Binary64) (p q : Law A) : Prop :=
  Model.isNaN eps = false ∧ 0 ≤ Model.toEReal eps ∧
    ∀ e : ℝ, Model.toEReal eps ≤ (e : EReal) →
      ∀ event, p.mass event ≤ ENNReal.ofReal (Real.exp e) * q.mass event

/-- Executable approximate-DP certificates. Pure DP is the zero-slack
    case; its likelihood-ratio proof need not use floating arithmetic. -/
structure ApproxDP where
  epsilon : Numerics.Binary64
  delta : Rat

/-- Finite point masses and the unlogged Rényi moment. With alpha > 1,
    positive mass over zero mass contributes infinity, while zero mass
    contributes zero (including at a common zero). No logarithm or division
    by alpha-1 is required in the specification. -/
def ZCDP.Holds (rho : Rat) (p q : Law A) : Prop :=
  0 ≤ rho ∧ (∀ a, p a ≠ ∞ ∧ q a ≠ ∞) ∧
  ∀ alpha : ℝ, 1 < alpha →
    (∑' a, p a ^ alpha * q a ^ (1-alpha)) ≤
      ENNReal.ofReal (Real.exp ((rho : ℝ)*alpha*(alpha-1)))

def ApproxDP.Holds (b : ApproxDP) (p q : Law A) : Prop :=
  Model.isNaN b.epsilon = false ∧ 0 ≤ Model.toEReal b.epsilon ∧
  0 ≤ b.delta ∧ b.delta ≤ 1 ∧
  ∀ e : ℝ, Model.toEReal b.epsilon ≤ (e : EReal) →
    ∀ event, p.mass event ≤ ENNReal.ofReal (Real.exp e) * q.mass event + slack b.delta


/-- A batch may exploit all queries jointly. The dependent output length
    prevents mismatched results; failure is explicit. -/
abbrev Curve := (xs : Array Numerics.Binary64) → Option (Vector Numerics.Binary64 xs.size)

structure Profile where
  logDelta : Curve
  deltaSlack : Rat

structure RenyiRepresentation where
  curve : Curve
  delta : Rat
  /-- Optional order grid for reporting. Every sampled value is still
      certified by the curve's own semantics. -/
  reportGrid : Option (Array Numerics.Binary64) := none

structure ZCDPRepresentation where
  rho : Rat
  delta : Rat := 0

/-- Approximate Rényi bounds use a common-weight mixture decomposition.
    The same pair of good laws witnesses the entire Rényi curve, and the
    bad laws may overlap the support of the good laws. At delta zero the
    original laws are used, and at delta one the bound is vacuous. -/
def WithMixture (delta : Rat) (p q : Law A) (holds : Law A → Law A → Prop) : Prop :=
  0 ≤ delta ∧ delta ≤ 1 ∧
    (if delta = 0 then holds p q
     else if delta = 1 then True
     else ∃ (pg qg pb qb : Law A),
       pg.IsProbability ∧ qg.IsProbability ∧ pb.IsProbability ∧ qb.IsProbability ∧
       p = Law.mixture delta pg pb ∧ q = Law.mixture delta qg qb ∧ holds pg qg)

def ZCDPRepresentation.Holds (b : ZCDPRepresentation) (p q : Law A) : Prop :=
  0 ≤ b.rho ∧ WithMixture b.delta p q (ZCDP.Holds b.rho)

def RenyiCoreHolds (curve : Curve) (p q : Law A) : Prop :=
  (∀ a, p a ≠ ∞ ∧ q a ≠ ∞) ∧
  ∀ xs ys, curve xs = some ys → ∀ (i : Fin xs.size) (a : Rat),
    Model.toRat? xs[i] = some a → 1 < a →
    let y := ys[i.val]
    Model.isNaN y = false ∧ 0 ≤ Model.toEReal y ∧
    ∀ g : ℝ, Model.toEReal y ≤ (g : EReal) →
      (∑' x, p x ^ (a : ℝ) * q x ^ (1-(a : ℝ))) ≤
        ENNReal.ofReal (Real.exp (((a : ℝ)-1)*g))

def RenyiRepresentation.Holds (b : RenyiRepresentation) (p q : Law A) : Prop :=
  WithMixture b.delta p q (RenyiCoreHolds b.curve)

/-- Profile slack is additive, unlike approximate Rényi mixture slack.
    A negative-infinite log bound is interpreted through all finite upper
    bounds, hence certifies zero core delta. -/
def Profile.Holds (b : Profile) (p q : Law A) : Prop :=
  0 ≤ b.deltaSlack ∧ b.deltaSlack ≤ 1 ∧
  ∀ xs ys, b.logDelta xs = some ys → ∀ (i : Fin xs.size),
    Model.isNaN xs[i] = false → 0 ≤ Model.toEReal xs[i] →
    let y := ys[i]
    Model.isNaN y = false ∧ Model.toEReal y ≤ 0 ∧
    ∀ l : ℝ, Model.toEReal y ≤ (l : EReal) →
      (∀ eps : ℝ, Model.toEReal xs[i] ≤ (eps : EReal) → ∀ event,
        p.mass event ≤ ENNReal.ofReal (Real.exp eps)*q.mass event +
          (slack b.deltaSlack + ENNReal.ofReal (Real.exp l))) ∧
      (∀ event, q.mass event = 0 →
        p.mass event ≤ slack b.deltaSlack + ENNReal.ofReal (Real.exp l))

/-- GDP is defined by the Gaussian testing tradeoff. Parameterizing the
    type-I error by a normal quantile avoids an inverse CDF in the semantics. -/
noncomputable def normalCDF (t : ℝ) : ℝ≥0∞ :=
  ProbabilityTheory.gaussianReal 0 1 (Set.Iic t)

def GDP.Holds (mu : Rat) (p q : Law A) : Prop :=
  0 ≤ mu ∧ ∀ test : A → ℝ≥0∞, (∀ x, test x ≤ 1) → ∀ t : ℝ,
    (∑' x, p x * test x) ≤ normalCDF t →
    normalCDF (-t-(mu : ℝ)) ≤ ∑' x, q x * (1-test x)

/-- Each present representation is a simultaneous certified upper bound.
    A missing field provides no information. -/
structure DirectionalGuarantee where
  approxDP : Option ApproxDP := none
  profile : Option Profile := none
  renyi : Option RenyiRepresentation := none
  zcdp : Option ZCDPRepresentation := none
  gaussian : Option Rat := none

def OptionalHolds (o : Option T) (holds : T → Prop) : Prop :=
  ∀ b, o = some b → holds b

def DirectionalGuarantee.Holds (g : DirectionalGuarantee) (p q : Law A) : Prop :=
  OptionalHolds g.approxDP (fun b => b.Holds p q) ∧
  OptionalHolds g.profile (fun b => b.Holds p q) ∧
  OptionalHolds g.renyi (fun b => b.Holds p q) ∧
  OptionalHolds g.zcdp (fun b => b.Holds p q) ∧
  OptionalHolds g.gaussian (fun mu => GDP.Holds mu p q)

def DirectionalGuarantee.pureDP (eps : Numerics.Binary64) : DirectionalGuarantee :=
  { approxDP := some ⟨eps,0⟩ }

def DirectionalGuarantee.zCDP (rho : Rat) : DirectionalGuarantee :=
  { zcdp := some ⟨rho,0⟩ }

/-- A privacy map supplies both ordered bounds at the same input distance.
    Each direction retains its own approximate-Rényi mixture witness. -/
structure PrivacyGuarantee where
  forward : DirectionalGuarantee
  reverse : DirectionalGuarantee

def PrivacyGuarantee.Holds (g : PrivacyGuarantee) (p q : Law A) : Prop :=
  g.forward.Holds p q ∧ g.reverse.Holds q p

def PrivacyGuarantee.symmetric (g : DirectionalGuarantee) : PrivacyGuarantee := ⟨g,g⟩

def PrivacyGuarantee.pureDP (eps : Numerics.Binary64) : PrivacyGuarantee :=
  .symmetric (DirectionalGuarantee.pureDP eps)

def PrivacyGuarantee.zCDP (rho : Rat) : PrivacyGuarantee :=
  .symmetric (DirectionalGuarantee.zCDP rho)

/-- Exact directional DP as a likelihood-ratio bound on probability
    laws; the factor is public. -/
def PureRatioBound (c : ℝ≥0∞) (p q : Law A) : Prop :=
  ∀ a, p a ≤ c*q a

/-- A family of directional Rényi-power bounds, all on the same pair
    of laws. A symmetric certificate includes both directions. -/
def IndexedRenyiBound (order : J → ℝ) (reverse : J → Bool)
    (bound : J → ℝ≥0∞) (p q : Law A) : Prop :=
  ∀ j, (∑' a, (if reverse j then q a else p a)^(order j) *
    (if reverse j then p a else q a)^(1-order j)) ≤ bound j

/-- Ordinary approximate DP in exact rational accounting coordinates. -/
def ApproxDPBound (e d : Rat) (p q : Law A) : Prop :=
  ∀ event, p.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*q.mass event+slack d

/-- An accountant retains one certified batch at a fixed, public order grid.
    Its size is independent of the number of products composed. -/
structure RenyiTable (orders : Array Numerics.Binary64) where
  values : Vector Numerics.Binary64 orders.size
  delta : Rat

/-- A table certifies exactly the sampled batch, not unsampled orders. -/
def tableCurve (orders : Array Numerics.Binary64)
    (values : Vector Numerics.Binary64 orders.size) : Curve := fun xs =>
  if h : orders = xs then some (h ▸ values) else none

def RenyiTable.representation {orders : Array Numerics.Binary64}
    (t : RenyiTable orders) : RenyiRepresentation :=
  ⟨tableCurve orders t.values,t.delta,some orders⟩

def RenyiTable.Holds {orders : Array Numerics.Binary64}
    (t : RenyiTable orders) (p q : Law A) : Prop :=
  t.representation.Holds p q

/-- Valid decoded coordinates of a public Rényi grid. -/
abbrev RenyiGridIndex (orders : Array Numerics.Binary64) :=
  {ia : Fin orders.size × Rat // Model.toRat? orders[ia.1] = some ia.2 ∧ 1 < ia.2}

/-- A common moment predicate for the public finite grid. -/
def GridRenyiBound (orders : Array Numerics.Binary64)
    (cost : Fin orders.size → ℝ) (p q : Law A) : Prop :=
  IndexedRenyiBound (fun j : RenyiGridIndex orders => (j.val.2 : ℝ)) (fun _ => false)
    (fun j => ENNReal.ofReal (Real.exp (((j.val.2 : ℝ)-1)*cost j.val.1))) p q

end OpenDP
