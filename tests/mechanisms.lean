import OpenDP.Transformations
import Lean
import Mathlib.Data.Nat.Basic
import OpenDP.Measurements
import OpenDP.Measurements.Laplace
import OpenDP.Measurements.Gaussian
import OpenDP.Measurements.Vector
import OpenDP.Measurements.Staircase
import OpenDP.Measurements.EstimatorRows
import OpenDP.Accounting
import OpenDP.AdaptiveRenyi
import OpenDP.Queryable

open Lean Elab Command
open OpenDP
open OpenDP.Sampling (Byte)
open OpenDP.Compact (Sampler)
open OpenDP.Compact.Sampler (bernoulli64 bernoulliGrid uniformBelow bernoulli expUnit expCoin discreteLaplace)
open FloatLib.Floats.Formats.BinaryInterchange

-- Extract the single approximate-DP fact emitted by this mechanism.
def epsilon (g : PrivacyGuarantee) : Numerics.Binary64 :=
  match g.forward.approxDP with
  | some b => b.epsilon
  | _ => Model.posInf FloatFormat.binary64

-- Replay at the exact threshold and immediately below it. Both paths
-- consume precisely eight bytes and leave the sentinel untouched.
#eval show IO Unit from do
  let below : List Byte := [127,255,255,255,255,255,255,255,42]
  let atThreshold : List Byte := [128,0,0,0,0,0,0,0,42]
  let p := bernoulli64 (bernoulliGrid / 2)
  unless p.logical below == some (true,[42]) &&
      p.logical atThreshold == some (false,[42]) &&
      p.logical [128,0,0,0,0,0,0] == none do
    throw (IO.userError "fixed-width threshold or cursor mismatch")
  unless (uniformBelow 3 (by decide)).logical [255,254,42] ==
      some ((⟨2,by decide⟩ : Fin 3),[42]) do
    throw (IO.userError "uniform retry did not preserve the suffix")
  unless (uniformBelow 1 (by decide)).logical [] == some ((⟨0,by decide⟩ : Fin 1),[]) &&
      (bernoulli 0 3 (by decide) (by decide)).logical [] == some (false,[]) &&
      (bernoulli 3 3 (by decide) (by decide)).logical [] == some (true,[]) do
    throw (IO.userError "degenerate sampling consumed entropy")

-- A large denominator uses the binary expansion, not a wide uniform draw.
-- 1/3 starts with binary digits 0,1; the first byte selects the digit.
#eval show IO Unit from do
  let p := bernoulli (2^80) (3*2^80) (by decide) (by decide)
  unless p.logical [128,42] == some (false,[42]) &&
      p.logical [0,128,42] == some (true,[42]) &&
      p.logical [0] == none do
    throw (IO.userError "lazy rational coin or cursor mismatch")

-- The unit exponential coin skips its certain initial success. The next
-- two trial outcomes have different parity; no statistical assertion.
#eval show IO Unit from do
  unless (expCoin 0 3 (by decide)).logical [] == some (true,[]) &&
      (expUnit 1 1 (by decide) (by decide)).logical [1,42] == some (false,[42]) &&
      (expUnit 1 1 (by decide) (by decide)).logical [0,2,42] == some (true,[42]) &&
      (expCoin 2 1 (by decide)).logical [1,42] == some (false,[42]) do
    throw (IO.userError "exponential coin parity or short circuit")

-- Integer exponents must not draw from the denominator's range.
#eval show IO Unit from do
  unless (expCoin (2^100) (2^100) (by decide)).logical [1,42] == some (false,[42]) do
    throw (IO.userError "unit exponential coin depends on denominator")

-- Rejected residue, accepted positive residue, and independent block coins.
#eval show IO Unit from do
  unless (OpenDP.Compact.Sampler.laplaceResidue 1 1 2 (by decide) (by decide)).logical [] ==
      some ((0 : Fin 1),[]) do
    throw (IO.userError "singleton Laplace residue consumed entropy")
  let p := discreteLaplace 1 1 (by decide) (by decide)
  unless p.logical [1,1,1,0,1,1,0,2,42] == some (-1, [42]) do
    throw (IO.userError "Laplace block/residue replay")

-- Public conversion: exact zero, finite loss immediately below one, and
-- infinity at one. Invalid probabilities must fail at construction.
#eval show IO Unit from do
  let some fair := makeRandomizedResponseBool 0.5
    | throw (IO.userError "half probability rejected")
  let some certain := makeRandomizedResponseBool 1
    | throw (IO.userError "unit probability rejected")
  let some almost := makeRandomizedResponseBool (Float.ofBits 0x3fefffffffffffff)
    | throw (IO.userError "near-unit probability rejected")
  unless (epsilon (fair.map true)).toNatBits == 0 &&
      (epsilon (certain.map true)).toNatBits == 0x7ff0000000000000 &&
      (epsilon (certain.map false)).toNatBits == 0 &&
      (epsilon (almost.map true)).toNatBits < 0x7ff0000000000000 &&
      (epsilon (almost.map true)).toNatBits > 0 do
    throw (IO.userError "randomized response privacy boundary")
  unless (makeRandomizedResponseBool 0.49).isNone &&
      (makeRandomizedResponseBool (Float.ofBits 0x7ff8000000000000)).isNone do
    throw (IO.userError "invalid probability accepted")

-- The scale is decoded exactly, and the map is rounded upward.
-- The smallest positive subnormal is accepted; only its epsilon
-- overflows to infinity, not the scale or the sampler.
#eval show IO Unit from do
  let domain : IntDomain Int := {bounds := {lower := some (-5), upper := some 5}}
  let some p := makeDiscreteLaplaceFloat (Q := Nat) domain .unit 3
    | throw (IO.userError "positive scale rejected")
  let some tiny := makeDiscreteLaplaceFloat (Q := Nat) ({} : IntDomain Int) .unit (Float.ofBits 1)
    | throw (IO.userError "positive subnormal scale rejected")
  unless (thenMeasurement (identity domain AbsoluteDistance.unit True.intro) p).isSome &&
      (epsilon (p.map (1 : Nat))).toNatBits == 0x3fd5555555555556 &&
      (epsilon (tiny.map (1 : Nat))).toNatBits == 0x7ff0000000000000 do
    throw (IO.userError "Laplace privacy map rounding or overflow")
  unless (makeDiscreteLaplaceFloat (Q := Nat) ({} : IntDomain Int) .unit (-1)).isNone &&
      (makeDiscreteLaplaceFloat (Q := Nat) ({} : IntDomain Int) .unit Float.inf).isNone &&
      (makeDiscreteLaplaceFloat (Q := Nat) ({} : IntDomain Int) .unit (Float.ofBits 0x7ff8000000000000)).isNone do
    throw (IO.userError "invalid Laplace scale accepted")

-- At sigma=1/2, a negative zero proposal is rejected and the next
-- zero is accepted. At sigma=1 and proposal scale 1, magnitude one
-- has acceptance probability one, so no extra byte is consumed.
#eval show IO Unit from do
  let p := OpenDP.Compact.Sampler.discreteGaussian 1 2 (by decide) (by decide)
  let q := OpenDP.Compact.Sampler.gaussianProposal 1 1 1 (by decide) (by decide) (by decide)
  unless p.logical [0,1,0,1,1,1,0,1,42] == some (0,[42]) &&
      q.logical [0,1,1,0,2,42] == some (Sum.inl (-1),[42]) &&
      q.logical [1,1,1,0,2,42] == some (Sum.inl 1,[42]) do
    throw (IO.userError "Gaussian sign, retry, or acceptance replay")

-- Independent approximate-DP composition multiplies the retained good mass.
#eval show IO Unit from do
  let a : DirectionalGuarantee := { approxDP := some ⟨Numerics.ofFloat 0.25,1/10⟩ }
  let b : DirectionalGuarantee := { approxDP := some ⟨Numerics.ofFloat 0.5,1/5⟩ }
  let some c := (a.product b).approxDP
    | throw (IO.userError "approximate-DP composition lost certificate")
  unless c.delta == 7/25 && Numerics.toFloat c.epsilon == 0.75 &&
      ((a.product { approxDP := some ⟨Numerics.ofFloat 1,1⟩ }).approxDP.map (·.delta)) == some 1 do
    throw (IO.userError "approximate-DP composition slack")

-- Mixture slack is the probability that at least one good draw fails.
#eval show IO Unit from do
  let g : DirectionalGuarantee := { zcdp := some ⟨1/3,1/10⟩ }
  let h : DirectionalGuarantee := { zcdp := some ⟨1/7,1/5⟩ }
  let some z := (g.product h).zcdp | throw (IO.userError "mixture composition lost zCDP")
  unless z.rho == 10/21 && z.delta == 7/25 && (g.product h).renyi.isNone do
    throw (IO.userError "zCDP product mixture")
  let mixed := g.product { renyi := some ⟨linearRenyi 1 0,1/5,none⟩ }
  let some b := mixed.renyi | throw (IO.userError "mixture composition lost RDP")
  let some ys := b.curve #[Numerics.ofFloat 3] | throw (IO.userError "mixture curve rejected")
  unless b.delta == 7/25 && Numerics.toFloat ys[0]! == 2 do
    throw (IO.userError "heterogeneous product mixture")

-- Exact certificates can be intersected even when one callback rejects a batch.
#eval show IO Unit from do
  let g : DirectionalGuarantee := {
    approxDP := some ⟨Numerics.ofFloat 1,0⟩
    zcdp := some ⟨1/8,0⟩
    renyi := some ⟨fun _ => none,0,none⟩ }
  let some c := g.exactRenyi | throw (IO.userError "exact RDP intersection missing")
  let some ys := c (#[2.0,16.0].map Numerics.ofFloat)
    | throw (IO.userError "exact RDP intersection rejected")
  unless Numerics.toFloat ys[0]! == 0.25 && Numerics.toFloat ys[1]! == 1 do
    throw (IO.userError "exact RDP intersection")

-- Common certificates compose independently without numerical rounding of rho.
#eval show IO Unit from do
  let g : DirectionalGuarantee := { zcdp := some ⟨1/3,0⟩, approxDP := some ⟨Numerics.ofFloat 1,0⟩ }
  let h := DirectionalGuarantee.zCDP (1/7)
  unless (g.product h).zCDPBound == some (10/21) &&
      (g.product h).pureBound.isNone &&
      (h.product (DirectionalGuarantee.pureDP (Numerics.ofFloat 1))).zcdp.isNone do
    throw (IO.userError "zCDP accounting selected an invalid certificate")
  let mixed := h.product (DirectionalGuarantee.pureDP (Numerics.ofFloat 1))
  let some b := mixed.renyi | throw (IO.userError "mixed composition lost its RDP bound")
  let some ys := b.curve (#[2.0,8.0].map Numerics.ofFloat)
    | throw (IO.userError "mixed RDP curve rejected")
  unless b.delta == 0 && Numerics.toFloat ys[0]! ≥ 9.0/7 &&
      Numerics.toFloat ys[0]! < 1.286 && Numerics.toFloat ys[1]! ≥ 15.0/7 &&
      Numerics.toFloat ys[1]! < 2.143 do
    throw (IO.userError "mixed RDP composition")
  let both := PrivacyGuarantee.symmetric mixed
  unless both.allows ⟨Numerics.ofFloat 4,1/1000⟩ &&
      !(both.allows ⟨Numerics.ofFloat 4,0⟩) do
    throw (IO.userError "mixed RDP budget enforcement")

-- A profile-only certificate must participate in the public budget check.
#eval show IO Unit from do
  let g := PrivacyGuarantee.symmetric {
    profile := some ⟨fun xs => some (Vector.ofFn fun _ => Numerics.ofFloat (-10)),0⟩ }
  unless g.allows ⟨Numerics.ofFloat 0,1/1000⟩ &&
      !(g.allows ⟨Numerics.ofFloat 0,1/100000⟩) do
    throw (IO.userError "profile budget enforcement")
  let g := PrivacyGuarantee.symmetric {
    profile := some ⟨fun xs => some (Vector.ofFn fun _ => Numerics.ofFloat (-10)),1/1000⟩ }
  unless g.allows ⟨Numerics.ofFloat 0,1/900⟩ &&
      !(g.allows ⟨Numerics.ofFloat 0,1/1000⟩) do
    throw (IO.userError "additive profile slack")
  let g := PrivacyGuarantee.symmetric {
    profile := some ⟨fun xs => some (Vector.ofFn fun _ => Numerics.ofFloat (-Float.inf)),1/1000⟩ }
  unless g.allows ⟨Numerics.ofFloat 0,1/900⟩ &&
      !(g.allows ⟨Numerics.ofFloat 0,1/1100⟩) do
    throw (IO.userError "negative-infinite core profile")

#eval show IO Unit from do
  let some m := makeDiscreteGaussianFloat (Q := Nat) ({} : IntDomain Int) .unit 3
    | throw (IO.userError "Gaussian scale rejected")
  unless (m.map (1 : Nat)).forward.zCDPBound == some (1/18) &&
      (m.map (3 : Nat)).forward.zCDPBound == some (1/2) &&
      (m.map (0 : Nat)).allowsZCDP 0 && !(m.map (1 : Nat)).allowsZCDP 0 &&
      (makeDiscreteGaussianFloat (Q := Nat) ({} : IntDomain Int) .unit Float.inf).isNone do
    throw (IO.userError "Gaussian privacy map or scale validation")

-- Directional composition retains opposing asymmetries until reporting.
#eval show IO Unit from do
  let a : PrivacyGuarantee := ⟨DirectionalGuarantee.pureDP (Numerics.ofFloat 1),
    DirectionalGuarantee.pureDP (Numerics.ofFloat 0.125)⟩
  let b : PrivacyGuarantee := ⟨a.reverse,a.forward⟩
  let c := a.product b
  unless c.forward.pureBound == some (9/8) && c.reverse.pureBound == some (9/8) do
    throw (IO.userError "directional composition symmetrized prematurely")
  unless a.allows ⟨Numerics.ofFloat 1,0⟩ && !(a.allows ⟨Numerics.ofFloat 0.125,0⟩) do
    throw (IO.userError "symmetric budget check ignored a direction")
  let some ys := a.epsilonBatch #[Numerics.ofFloat (-1000)]
    | throw (IO.userError "symmetric inverse batch rejected")
  unless Numerics.toFloat ys[0]! == 1 do
    throw (IO.userError "symmetric reporting ignored a direction")

-- The sharp correction matters: at order 50 the elementary moment
-- bound is exp(-24.5) > 1e-12, but the corrected bound is < 1e-12.
#eval show IO Unit from do
  unless zCDPAllowsAt (1/100) 1 (1/1000000000000) 50 &&
      !(zCDPAllowsAt (1/100) 1 (1/1000000000000000) 50) &&
      !(zCDPAllowsAt (1/100) 1 0 50) &&
      !(zCDPAllowsAt (1/100) 1 (1/1000000000000) 1) do
    throw (IO.userError "fixed-order zCDP conversion")

-- The chosen order is certified, including at a log delta too small
-- to be materialized as a positive binary64 probability.
#eval show IO Unit from do
  let g := DirectionalGuarantee.zCDP (1/100)
  let some ys := g.logDeltaBatch (#[0.0,1.0,10.0].map Numerics.ofFloat)
    | throw (IO.userError "valid log-delta batch rejected")
  let y := ys.toArray.map Numerics.toFloat
  unless y[0]! ≤ 0 && y[1]! < -27 && y[2]! < -2000 &&
      (g.logDeltaBatch #[Numerics.ofFloat (-1)]).isNone do
    throw (IO.userError "log-delta reporting")
  let b : ApproxDP := ⟨Numerics.ofFloat 1,1/1000000000000⟩
  unless b.allowsCertified g && !({ b with delta := 1/1000000000000000 }).allowsCertified g do
    throw (IO.userError "optimized zCDP budget certification")

-- Direct inversion of a deep log budget remains finite and does not
-- round through an ordinary probability.
#eval show IO Unit from do
  let g := DirectionalGuarantee.zCDP (1/20)
  let some ys := g.epsilonBatch (#[0.0,-5.0,-1000.0].map Numerics.ofFloat)
    | throw (IO.userError "inverse batch rejected")
  let e := ys.toArray.map Numerics.toFloat
  unless e[0]! == 0 && 0.0 < e[1]! && e[1]! < 1 &&
      10.0 < e[2]! && e[2]! < 15 &&
      (g.epsilonBatch #[Numerics.ofFloat 1]).isNone do
    throw (IO.userError "direct epsilon inversion")

-- A positive mixture floor survives a deep log-delta query; inversion
-- rejects budgets below that floor rather than losing slack to underflow.
#eval show IO Unit from do
  let g : DirectionalGuarantee := { zcdp := some ⟨1/100,1/1000⟩ }
  let some logs := g.logDeltaBatch (#[1.0,100.0].map Numerics.ofFloat)
    | throw (IO.userError "mixture batch rejected")
  let some eps := g.epsilonBatch (#[-6.0,-7.0,-1000.0].map Numerics.ofFloat)
    | throw (IO.userError "mixture inverse batch rejected")
  let l := logs.toArray.map Numerics.toFloat
  let e := eps.toArray.map Numerics.toFloat
  let b : ApproxDP := ⟨Numerics.ofFloat 1,1/500⟩
  unless b.allowsCertified g && !({ b with delta := 1/1000 }).allowsCertified g do
    throw (IO.userError "mixture budget check")
  unless (-6.908 : Float) < l[1]! && l[1]! < -6.907 &&
      l[0]! ≥ l[1]! && e[0]! < 1 && e[1]! == Float.inf && e[2]! == Float.inf do
    throw (IO.userError "mixture slack conversion")

-- One batched curve callback supplies all candidate orders. Use a constant
-- RDP bound and verify reporting improves at the large-order pure-DP limit.
#eval show IO Unit from do
  let g : DirectionalGuarantee := { renyi := some ⟨fun xs =>
    some (Vector.ofFn fun _ => Numerics.ofFloat 0.5),0,none⟩ }
  let some logs := g.logDeltaBatch (#[0.0,0.25,1.0].map Numerics.ofFloat)
    | throw (IO.userError "RDP batch rejected")
  let l := logs.toArray.map Numerics.toFloat
  unless l[0]! < 0 && l[1]! ≤ l[0]! && l[2]! < -1000 do
    throw (IO.userError "RDP batch conversion")
  let some es := g.epsilonBatch (#[-2.0,-1000.0].map Numerics.ofFloat)
    | throw (IO.userError "RDP inverse batch rejected")
  let e := es.toArray.map Numerics.toFloat
  unless e[0]! ≤ e[1]! && e[1]! ≤ 0.500000000000001 do
    throw (IO.userError "RDP batch inversion")

-- The RDP search recovers the independently optimized zCDP curve
-- between coarse-grid orders without requesting an enormous initial batch.
#eval show IO Unit from do
  let g : DirectionalGuarantee := { renyi := some ⟨fun xs =>
    if xs.size > 50 then none else some (Vector.ofFn fun i =>
      Numerics.roundUp ((1/20)*((Model.toRat? xs[i.val]).getD 0))),0,none⟩ }
  let some logs := g.logDeltaBatch (#[0.0,0.1,0.5,1.0,4.0].map Numerics.ofFloat)
    | throw (IO.userError "refined RDP batch rejected")
  let expected : Array Float := #[-1.6596119467953165,-1.9532831441902743,-3.7708838493803984,
    -7.860426934296489,-82.70445940135605]
  for i in List.finRange expected.size do
    unless (Numerics.toFloat logs[i.val]! - expected[i.val]).abs < 1e-8 do
      throw (IO.userError "refined RDP log-delta tightness")
  let some eps := g.epsilonBatch (#[-1000.0,-100.0,-20.0,-5.0].map Numerics.ofFloat)
    | throw (IO.userError "refined RDP inverse rejected")
  let expected : Array Float := #[14.149981943532737,4.413717799180481,1.84286910872799,
    0.6811384705716178]
  for i in List.finRange expected.size do
    unless (Numerics.toFloat eps[i.val]! - expected[i.val]).abs < 1e-8 do
      throw (IO.userError "refined RDP inverse tightness")

-- The complementary bounds prefer different orders. At epsilon 0.1,
-- BC selects 17 (log delta ≈ -4.6032), whereas Asoodeh selects 2
-- (log delta ≈ -5.3482). Inversion has the same competing candidates.
#eval show IO Unit from do
  let g : DirectionalGuarantee := { renyi := some ⟨fun xs => some (Vector.ofFn fun i =>
    let a := Numerics.toFloat xs[i.val]
    if a == 2 then Numerics.roundUp (1/1000)
    else if a == 17 then Numerics.roundUp (1/20)
    else Numerics.ofFloat Float.inf),0,none⟩ }
  let some ys := g.logDeltaBatch #[Numerics.ofFloat 0.1]
    | throw (IO.userError "Asoodeh reporting rejected")
  unless (Numerics.toFloat ys[0]! - (-5.348233956831326)).abs < 1e-9 do
    throw (IO.userError "Asoodeh order selection")
  let some es := g.epsilonBatch #[Numerics.ofFloat (-5)]
    | throw (IO.userError "Asoodeh inverse rejected")
  unless Numerics.toFloat es[0]! < 0.08 do
    throw (IO.userError "Asoodeh inverse order selection")


-- One ULP of upward rounding, plus the nonfinite fallback.
#eval show IO Unit from do
  let x := Numerics.ofFloat 1
  let y := Numerics.ofFloat (Float.exp2 (-54))
  unless (addRenyi x y).toNatBits == 0x3ff0000000000001 &&
      (addRenyi (Numerics.ofFloat Float.inf) x).toNatBits == 0x7ff0000000000000 do
    throw (IO.userError "directed Rényi addition")

-- The accumulator retains only the original batch. Nonlinear, asymmetric
-- bounds and mixture slack survive repeated independent composition.
#eval show IO Unit from do
  let orders := (#[2.0,4.0,8.0] : Array Float).map Numerics.ofFloat
  let g : PrivacyGuarantee := ⟨
    { renyi := some ⟨fun xs => if xs.size != 3 then none else
      some (Vector.ofFn fun i => let a := (Model.toRat? xs[i.val]).getD 0
                                Numerics.roundUp (a*a/64)),1/10,none⟩ },
    DirectionalGuarantee.zCDP (1/16)⟩
  let a := g.accountant orders
  let b := a.add g
  let some f := b.forward.renyi | throw (IO.userError "RDP accumulator lost")
  unless f.delta == 19/100 &&
      b.reverse.zcdp.map (·.rho) == some (1/8) && b.reverse.renyi.isNone &&
      f.values.toArray.map Numerics.toFloat == #[0.125,0.5,2.0] &&
      b.allows ⟨Numerics.ofFloat 4,1/4⟩ &&
      !(b.allows ⟨Numerics.ofFloat 4,1/10⟩) do
    throw (IO.userError "MultiDP accumulator or reporting")
  let some logs := b.logDeltaBatch #[Numerics.ofFloat 4]
    | throw (IO.userError "accountant log reporting")
  let some es := b.epsilonBatch #[Numerics.ofFloat (-1.4)]
    | throw (IO.userError "accountant epsilon reporting")
  unless Numerics.toFloat logs[0]! < -1.4 && Numerics.toFloat es[0]! < 4 do
    throw (IO.userError "accountant reporting grid")
  -- Heterogeneous composition activates the grid only in the direction
  -- that needs it. A missing callback leaves the direct certificate intact.
  let c := (PrivacyGuarantee.zCDP (1/16)).accountant orders
  let d := c.add (PrivacyGuarantee.pureDP (Numerics.ofFloat 1))
  let some f := d.forward.renyi | throw (IO.userError "heterogeneous accumulator")
  unless f.values.toArray.map Numerics.toFloat == #[1.125,1.25,1.5] &&
      d.forward.zcdp.map (·.rho) == some (9/16) &&
      ((PrivacyGuarantee.zCDP (1/16)).product (PrivacyGuarantee.pureDP (Numerics.ofFloat 1))).forward.zcdp.map (·.rho) == some (9/16) do
    throw (IO.userError "heterogeneous grid")
  let asymmetric : PrivacyGuarantee :=
    ⟨DirectionalGuarantee.pureDP (Numerics.ofFloat 0.125),
      DirectionalGuarantee.pureDP (Numerics.ofFloat 0.25)⟩
  let a := asymmetric.accountant orders
  unless a.forward.zcdp.map (·.rho) == some (1/32) &&
      a.reverse.zcdp.map (·.rho) == some (1/32) &&
      (({ asymmetric with reverse := {} }).accountant orders).forward.zcdp.isNone do
    throw (IO.userError "two-sided pure-DP conversion")
  let g := { DirectionalGuarantee.zCDP (1/16) with renyi := some ⟨fun _ => none,0,none⟩ }
  let a := (PrivacyGuarantee.symmetric g).accountant orders
  unless a.forward.renyi.isNone && a.forward.zcdp.map (·.rho) == some (1/16) do
    throw (IO.userError "missing callback discarded direct certificate")


-- A many-to-one deterministic release retains the pure-DP map and
-- consumes exactly the entropy of the original randomized response.
#eval show IO Unit from do
  let some m := makeRandomizedResponseBool 0.75
    | throw (IO.userError "postprocessing source")
  let b := m.postprocess (fun _ => ())
  unless (epsilon (b.map true)).toNatBits == (epsilon (m.map true)).toNatBits do
    throw (IO.userError "postprocessing changed pure-DP certificate")
  let tape : List Byte := [0,0,0,0,0,0,0,0,42]
  let original := (m.eval true).logical tape
  unless original.isSome && (b.eval true).logical tape ==
      original.map (fun (_,c) => ((),c)) do
    throw (IO.userError "postprocessing changed entropy consumption")

-- Directional tradeoff reporting: the reverse bound controls the
-- small-alpha supporting line and the forward bound the other line.
#eval show IO Unit from do
  let g : PrivacyGuarantee := ⟨DirectionalGuarantee.pureDP (Numerics.ofFloat 1),
    DirectionalGuarantee.pureDP (Numerics.ofFloat 2)⟩
  let some ys := g.tradeoffBatch (#[0.0,0.01,0.5,1.0].map Numerics.ofFloat)
    | throw (IO.userError "tradeoff report")
  let vals := ys.toArray.map Numerics.toFloat
  unless vals[0]! > 0.999999 && vals[1]! > 0.92 && vals[1]! ≤ 0.927 &&
      vals[2]! > 0.18 && vals[2]! < 0.185 && vals[3]! == 0 do
    throw (IO.userError "directional tradeoff bounds")

-- Inversion retains a certified upper endpoint even at a discontinuity
-- and reports infinity when no sampled epsilon meets the budget.
#eval show IO Unit from do
  let g : DirectionalGuarantee := {
    profile := some ⟨fun xs => some (Vector.ofFn fun i =>
      Numerics.ofFloat (if Numerics.toFloat xs[i.val] < 1.3 then -5 else -20)),0⟩ }
  let some ys := g.epsilonBatch (#[(-10 : Float),-30].map Numerics.ofFloat)
    | throw (IO.userError "profile inverse rejected")
  unless 1.3 ≤ Numerics.toFloat ys[0]! && Numerics.toFloat ys[0]! < 1.300000001 &&
      Numerics.toFloat ys[1]! == Float.inf do
    throw (IO.userError "certified profile inverse")

-- Postprocessing a Gaussian release retains its native zCDP certificate.
#eval show IO Unit from do
  let some m := makeDiscreteGaussianFloat (Q := Nat) ({} : IntDomain Int) .unit 3
    | throw (IO.userError "Gaussian postprocessing source")
  let b := m.postprocess (fun _ => ())
  unless (b.map (3 : Nat)).forward.zCDPBound == some (1/2) do
    throw (IO.userError "postprocessing discarded zCDP")

-- Both Bernoulli outcomes contribute to the exclusion certificate.
#eval show IO Unit from do
  unless Numerics.bernoulliExceeds 2 (4/5) (1/4) (3/4) &&
      !Numerics.bernoulliExceeds 2 (9/10) (1/4) (3/4) &&
      !Numerics.bernoulliExceeds 2 0 0 1 do
    throw (IO.userError "Bernoulli moment certificate")

-- The discrete Laplace profile is strictly sharper than its pure-DP bound
-- inside the support of the privacy loss, and is zero at the threshold.
#eval show IO Unit from do
  let m := makeDiscreteLaplace (Q := Nat) ({} : IntDomain Int) .unit 1 1 (by decide) (by decide)
  let some ys := (m.map (2 : Nat)).logDeltaBatch (#[0.0,1.0,2.0].map Numerics.ofFloat)
    | throw (IO.userError "Laplace profile missing")
  let vals := ys.toArray.map Numerics.toFloat
  -- delta(0) = 1-exp(-1); delta(1) = 1-2/(exp(1)+1).
  unless -0.459 < vals[0]! && vals[0]! < -0.458 &&
      -0.772 < vals[1]! && vals[1]! < -0.771 &&
      vals[2]! == -Float.inf do
    throw (IO.userError s!"incorrect Laplace profile: {vals}")

-- At order two, the Bernoulli moment is 1+(p-q)^2/(q*(1-q)).
-- For the reverse direction q=1/4 and budget log(7/3), the root is p=3/4.
-- A positive mixture slack scales the same core tradeoff.
#eval show IO Unit from do
  let b : RenyiRepresentation := ⟨linearRenyi (8472978604/10000000000) 0,1/5,
    some #[Numerics.ofFloat 2]⟩
  let g : PrivacyGuarantee := ⟨{}, {renyi := some b}⟩
  let v := renyiTradeoffAt (1/5) 2 (8472978604/10000000000) (1/5) false
  unless 199999/1000000 < v && v ≤ 1/5 do
    throw (IO.userError s!"incorrect mixture tradeoff {v}")
  let some ys := g.tradeoffBatch #[Numerics.ofFloat 0.2]
    | throw (IO.userError "direct Rényi tradeoff missing")
  unless 0.199999 < Numerics.toFloat ys[0]! && Numerics.toFloat ys[0]! ≤ 0.2 do
    throw (IO.userError "direct Rényi tradeoff not reported")

-- Audit the entire imported OpenDP mechanism implementation, including
-- the transitive FloatLib proof dependencies of its certificates.
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "OpenDP." then
      for ax in ← Lean.collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name}: unapproved axiom {ax}"

-- Joint geometry: L2 radius 5 for changes of 3 and 4.
-- Use a non-unit scale so the privacy maps exercise their exact quotient.
#eval show IO Unit from do
  let domain : VectorDomain (IntDomain Int) :=
    ⟨{bounds := {lower := some (-4), upper := some 4}}, none⟩
  let l := makeVectorLaplace (Q := Nat) domain .unit 2 1 (by decide) (by decide)
  let g := makeVectorGaussian domain .unit 2 1 (by decide) (by decide)
  unless decide (l.inputDomain = domain ∧ g.inputDomain = domain) &&
      coordinateDistance 1 ([3,0] : List Int) [0,4] == 7 &&
      coordinateDistance 2 ([3,0] : List Int) [0,4] == 25 &&
      (epsilon (l.map (7 : Nat))).toNatBits == 0x400c000000000000 &&
      (g.map (5 : Float)).forward.zcdp.map (·.rho) == some (25/8 : Rat) &&
      (g.map (1.5 : Float)).forward.zcdp.map (·.rho) == some (9/32 : Rat) do
    throw (IO.userError "joint vector privacy geometry")
  unless (vectorNoise (fun x : Int => Sampler.pure (x+1)) [3,4]).logical [42] ==
      some ([4,5],[42]) do
    throw (IO.userError "vector sampler order or cursor")

-- A deterministic entropy replay crosses the carrier endpoint. Analyst
-- bounds restrict inputs, not the release.
#eval show IO Unit from do
  let domain : IntDomain Int :=
    { bounds := {lower := some (-128), upper := some (-128)}
      carrierBounds := signedCarrierBounds 8 }
  let m := makeDiscreteLaplace (Q := Nat) domain .unit 1 1 (by decide) (by decide)
  unless (m.eval (-128 : Int)).logical [1,1,1,0,1,1,0,2,42] == some (-128, [42]) do
    throw (IO.userError "integer release saturation")
  let raw := makeDiscreteLaplace (Q := Nat) {bounds := domain.bounds} .unit 1 1 (by decide) (by decide)
  unless (raw.eval (-128 : Int)).logical [1,1,1,0,1,1,0,2,42] == some (-129, [42]) do
    throw (IO.userError "analyst bounds incorrectly saturated release")

-- Dense, non-power-of-two inputs and multiword coefficients exercise the
-- balanced packing, carry-free product, and unpacking together.
#eval show IO Unit from do
  let a := (List.range 257).map fun i => (i*i+1)*2^50
  let b := (List.range 129).map fun i => (i+3)*2^48
  unless OpenDP.PLD.convolve a b == OpenDP.PLD.directConvolve a b &&
      OpenDP.PLD.convolve [0,0] [0,0,0] == [0,0,0,0,0] do
    throw (IO.userError "packed integer convolution")

-- The same scalar kernel and map apply to signed and unsigned carriers.
#eval show IO Unit from do
  let domain : IntDomain Nat := {
    bounds := { lower := some 5, upper := some 10 }
    carrierBounds := unsignedCarrierBounds 8 }
  let m := makeDiscreteLaplace (Q := Nat) domain .unit 1 1 (by decide) (by decide)
  let tape : List Byte := [1,1,1,0,1,1,0,2,42]
  unless (m.eval (5 : Nat)).logical tape == some (4, [42]) &&
      (m.eval (0 : Nat)).logical tape == some (0, [42]) &&
      IntegerCarrier.release domain.carrierBounds 256 == 255 do
    throw (IO.userError "unsigned release saturation")

-- Construct a two-sided randomized-response PLD from exact profile
-- samples, then compose it with itself. This exercises the hull,
-- quantization, grid alignment and convolution, not just the kernel.
#eval show IO Unit from do
  let g : OpenDP.PLD.Grid := ⟨2,3,3*2^64,by decide,by decide⟩
  let samples := (Array.range g.size).map fun i =>
    let t := g.ratio i
    max 0 (1/3-t*(2/3)) + max 0 (2/3-t*(1/3))
  let some a := OpenDP.PLD.State.ofCertifiedSamples g samples
    | throw (IO.userError "randomized-response PLD construction")
  unless a.masses == #[0,0,2^64,0,2*2^64,0,0] &&
      a.deltaAt false 1 == 1/3 && a.deltaAt true 1 == 1/3 do
    throw (IO.userError s!"randomized-response grid {a.masses}")
  let b := a.compose a
  -- The denominator is 3*2^64, so each ninth is rounded down by
  -- less than one unit. Both directions must enclose the exact value.
  let f := b.deltaAt false 1
  let r := b.deltaAt true 1
  unless 1/3 ≤ f && f < 1/3+1/1000000000 &&
      1/3 ≤ r && r < 1/3+1/1000000000 do
    throw (IO.userError s!"composed randomized-response grid {f}, {r}")

-- Exercise the existing MultiDP batched profile interface, including
-- negative thresholds reconstructed from the reverse direction.
#eval show IO Unit from do
  let g : OpenDP.PLD.Grid := ⟨2,3,2^64,by decide,by decide⟩
  let profile := Profile.ofDelta fun e =>
    max 0 ((2 : Rat)/3-(Numerics.shiftedExpUpper (-e))⁻¹/3)
  let p := PrivacyGuarantee.symmetric { profile := some profile }
  let account := p.accountant #[] (some g)
  let some ⟨_,a⟩ := account.pld
    | throw (IO.userError "profile-to-PLD conversion")
  unless 1/3 ≤ a.deltaAt false 1 && a.deltaAt false 1 < 0.34 &&
      1/3 ≤ a.deltaAt true 1 && a.deltaAt true 1 < 0.34 do
    throw (IO.userError s!"profile-to-PLD {a.deltaAt false 1}, {a.deltaAt true 1}")
  let composed := account.product account
  let some ⟨_,b⟩ := composed.pld
    | throw (IO.userError "composed PLD unavailable")
  unless 1/3 ≤ b.deltaAt false 1 && b.deltaAt false 1 < 0.34 do
    throw (IO.userError "stateful PLD composition")
  unless composed.allows ⟨Numerics.ofFloat 0, 34/100⟩ &&
      !(composed.allows ⟨Numerics.ofFloat 0, 32/100⟩) do
    throw (IO.userError "PLD accountant reporting")
  -- The same slot can admit a strictly smaller bound but must reject
  -- a guarantee that permits larger total variation.
  unless a.dominatesGuarantee (PrivacyGuarantee.pureDP (Numerics.ofFloat 0.125)) &&
      !(a.dominatesGuarantee (PrivacyGuarantee.symmetric {
        approxDP := some ⟨Numerics.ofFloat 0,1/2⟩ })) do
    throw (IO.userError "fixed PLD allocation admission")
  let some small := makeRandomizedResponseBool 0.52
    | throw (IO.userError "small randomized response rejected")
  let some large := makeRandomizedResponseBool 0.9
    | throw (IO.userError "large randomized response rejected")
  let query ← newFixedSlotQueryable BoolDomain.all DiscreteDistance.unit true
    ⟨true,True.intro⟩ [a] (fixedSlotCharge fun slot guarantee =>
      slot.dominatesGuarantee guarantee)
  unless (← query large).isNone && (← query small).isSome &&
      (← query small).isNone do
    throw (IO.userError "PLD fixed-slot query driver")


-- The framework's independent measurement compositor owns the grid:
-- its map returns an ordinary profile, not an accounting-state object.
#eval show IO Unit from do
  let m := makeDiscreteLaplace (Q := Nat) ({} : IntDomain Int) .unit 1 1 (by decide) (by decide)
  let grid : OpenDP.PLD.Grid := ⟨2,3,2^64,by decide,by decide⟩
  let some composed := composeMeasurements [m,m] (some ⟨#[],some grid⟩)
    | throw (IO.userError "configured independent composition rejected")
  let g := composed.map (1 : Nat)
  unless g.forward.profile.isSome && g.reverse.profile.isSome &&
      g.allows ⟨Numerics.ofFloat 0, 3/5⟩ &&
      !(g.allows ⟨Numerics.ofFloat 0, 2/5⟩) do
    throw (IO.userError "independent measurement PLD reporting")


-- List composition preserves output order, consumes independent entropy,
-- and rejects inconsistent input descriptors.
#eval show IO Unit from do
  let some a := makeRandomizedResponseBool 0.5
    | throw (IO.userError "fair response rejected")
  let some b := makeRandomizedResponseBool 0.75
    | throw (IO.userError "biased response rejected")
  let some m := composeMeasurements [a,b,a]
    | throw (IO.userError "compatible composition rejected")
  let tape : List Byte :=
    [0,0,0,0,0,0,0,0,255,255,255,255,255,255,255,255,
     128,0,0,0,0,0,0,0,42]
  unless (m.eval true).logical tape == some ([true,false,false],[42]) &&
      (epsilon (m.map true)).toNatBits == (epsilon (b.map true)).toNatBits do
    throw (IO.userError "composition release or privacy map mismatch")
  let some p := makeDiscreteLaplaceFloat (Q := Nat) ({bounds := {lower := some (-5)}} : IntDomain Int) .unit 1
    | throw (IO.userError "bounded Laplace rejected")
  let some q := makeDiscreteLaplaceFloat (Q := Nat) {} .unit 1
    | throw (IO.userError "unbounded Laplace rejected")
  unless (composeMeasurements [p,q]).isNone do
    throw (IO.userError "incompatible composition accepted")

-- The same budget is shared by every alias. A second positive-cost query
-- is rejected, but a zero-cost query is still authorized.
#eval show IO Unit from do
  let some m := makeRandomizedResponseBool 0.75
    | throw (IO.userError "randomized response rejected")
  let some fair := makeRandomizedResponseBool 0.5
    | throw (IO.userError "fair response rejected")
  let some budget := (m.map true).finitePureCost
    | throw (IO.userError "missing pure-DP certificate")
  let query ← newPureDPQueryable BoolDomain.all DiscreteDistance.unit true
    ⟨true,True.intro⟩ budget
  let other := query
  unless (← query m).isSome && (← other m).isNone && (← other fair).isSome do
    throw (IO.userError "queryable did not enforce its shared budget")

  -- A failed release must consume its authorized charge, and a subsequent
  -- rejected query must not call the release runner.
  let state ← Std.Mutex.new (BudgetSlot.initial budget)
  let failing := runBudgetQuery (reserveBudgetQuery state (fun r g => pureDPCharge r g.finitePureCost))
    (pure (m.map true)) (fun _ => (throw (IO.userError "release failed") : IO Bool))
  let failed ← try
    let _ ← failing
    pure false
  catch _ => pure true
  unless failed && (← failing).isNone do
    throw (IO.userError "failed release refunded its charge")

-- A stale finalizer cannot unlock a later reservation or restore its budget.
#eval show IO Unit from do
  let state ← Std.Mutex.new (BudgetSlot.initial (3 : Nat))
  let charge (r g : Nat) : Option Nat := if g ≤ r then some (r-g) else none
  let some first ← reserveBudgetQuery state charge 1
    | throw (IO.userError "first reservation rejected")
  first
  let some second ← reserveBudgetQuery state charge 1
    | throw (IO.userError "second reservation rejected")
  first
  unless (← reserveBudgetQuery state charge 1).isNone do
    throw (IO.userError "stale finalizer unlocked current reservation")
  second
  first
  let current ← state.atomically (m := BaseIO) get
  unless current.ready == some 1 do
    throw (IO.userError "stale finalizer changed charged budget")

-- A Float32 measurement keeps the caller's sensitivity representation and
-- returns native Float32, including exact preservation of shared infinities.
#eval show IO Unit from do
  let d : FloatDomain Float32 := {}
  let m := makeFloatNoise false d .unit rfl 1 (by decide)
  let inf := Float32.ofBits 0x7f800000
  unless (m.eval inf).logical [42] == some (inf,[42]) &&
      (m.map (2 : Float)).forward.pureBound == some 2 do
    throw (IO.userError "binary32 carrier or sensitivity adaptation")

#eval show IO Unit from do
  let d : VectorDomain (FloatDomain Float32) := ⟨{},some 2⟩
  let m := makeFloatListGaussian d .unit rfl 1 (by decide)
  let xs : List Float32 := [Float32.ofBits 0x7f800000, Float32.ofBits 0xff800000]
  unless (m.eval xs).logical [42] == some (xs,[42]) &&
      (m.map (1.5 : Float)).forward.zcdp.map (·.rho) == some (9/8 : Rat) do
    throw (IO.userError "binary32 vector Gaussian release or map")




-- Mixed-sign changes attain twice the coordinate radius, and are not
-- monotonic. Zero differences do not prevent a common weak direction.
example : integerLInfClose ({} : LInfDistance Nat) [1,0] [0,1] 1 := by
  unfold integerLInfClose
  decide

example : ¬ integerLInfClose ({ monotonic := true } : LInfDistance Nat) [1,0] [0,1] 1 := by
  unfold integerLInfClose
  decide

example : integerLInfClose ({ monotonic := true } : LInfDistance Nat) [1,0] [0,0] 1 := by
  unfold integerLInfClose
  decide

-- The exponential choice retries rejected proposals, not final outputs.
#eval show IO Unit from do
  let p := OpenDP.Compact.Sampler.exponentialChoice 2 (by decide)
    (fun i => i.val) (fun _ => 1) (by intro _; decide)
  unless p.logical [1,1,0,42] == some ((0 : Fin 2),[42]) &&
      p.logical [1,0,2,42] == some ((1 : Fin 2),[42]) &&
      p.logical [1,1] == none do
    throw (IO.userError "exponential selection retry or cursor mismatch")

-- Common shifts do not affect sampling, including negative scores.
-- Minimum selection reverses the orientation without machine overflow.
#eval show IO Unit from do
  let domain : VectorDomain (IntDomain Int) := {elementDomain := {}, size := some 2}
  let metric : LInfDistance Nat := {monotonic := true}
  let some m := makeNoisyMax domain metric 1
    | throw (IO.userError "exponential max rejected")
  let some r := makeNoisyMax domain metric 1 true
    | throw (IO.userError "exponential min rejected")
  unless (m.eval ([-10,-11] : List Int)).logical [1,1,0,42] == some (0,[42]) &&
      (m.eval ([5,4] : List Int)).logical [1,1,0,42] == some (0,[42]) &&
      (r.eval ([-10,-11] : List Int)).logical [0,1,1,42] == some (1,[42]) &&
      (epsilon (m.map (1 : Nat))).toNatBits == (Numerics.ofFloat 1).toNatBits &&
      (m.map (1 : Nat)).forward.zcdp.map (·.rho) == some (1/8 : Rat) &&
      (makeNoisyMax {elementDomain := {}} metric 1).isNone &&
      (makeNoisyMax domain metric (-1)).isNone do
    throw (IO.userError "exponential max orientation, map or validation")

-- An unsigned score larger than the signed machine range still participates
-- in exact gap arithmetic. Fractional radii round down on integer scores.
#eval show IO Unit from do
  let domain : VectorDomain (IntDomain Nat) := {
    elementDomain := {carrierBounds := unsignedCarrierBounds 64}, size := some 2}
  let some m := makeNatNoisyMaxFloatDistance domain {monotonic := true} 1
    | throw (IO.userError "unsigned exponential max rejected")
  let scores : List Nat := [18446744073709551615,18446744073709551614]
  unless (m.eval scores).logical [1,1,0,42] == some (0,[42]) &&
      (epsilon (m.map (1.5 : Float))).toNatBits == (Numerics.ofFloat 1).toNatBits do
    throw (IO.userError "unsigned selection or fractional radius")

#eval show IO Unit from do
  let p := OpenDP.Compact.Sampler.permuteAndFlip 2 (fun i => i.val)
    (fun _ => 1) (by intro _; decide)
  unless p.logical [1,1,42] == some (some (0 : Fin 2),[42]) &&
      p.logical [1,0,2,42] == some (some (1 : Fin 2),[42]) &&
      p.logical [0,42] == some (some (0 : Fin 2),[42]) do
    throw (IO.userError "permute-and-flip rejection or cursor mismatch")

-- Permute-and-flip uses the same score orientation and pure-DP map,
-- but never receives the exponential mechanism's bounded-range certificate.
#eval show IO Unit from do
  let domain : VectorDomain (IntDomain Int) := {elementDomain := {}, size := some 2}
  let metric : LInfDistance Nat := {monotonic := true}
  let some m := makeNoisyMax domain metric 1 true .permuteAndFlip
    | throw (IO.userError "permute-and-flip min rejected")
  unless (m.eval ([-10,-11] : List Int)).logical [0,1,42] == some (1,[42]) &&
      (epsilon (m.map (1 : Nat))).toNatBits == (Numerics.ofFloat 1).toNatBits &&
      (m.map (1 : Nat)).forward.zcdp.isNone do
    throw (IO.userError "permute-and-flip min orientation or map")


-- Fixed allocations cannot be pooled, and rejection leaves the next
-- allocation available. Exhaustion rejects even a zero-cost query.
#eval show IO Unit from do
  let some biased := makeRandomizedResponseBool 0.75
    | throw (IO.userError "randomized response rejected")
  let some fair := makeRandomizedResponseBool 0.5
    | throw (IO.userError "fair response rejected")
  let some e := (biased.map true).finitePureCost
    | throw (IO.userError "missing pure-DP certificate")
  let query ← newFixedBudgetQueryable BoolDomain.all DiscreteDistance.unit true
    ⟨true,True.intro⟩ [0,e]
  unless (← query biased).isNone && (← query fair).isSome &&
      (← query biased).isSome && (← query fair).isNone do
    throw (IO.userError "fixed allocation semantics")

-- Draw from the shrinking set, retaining original indices. With equal
-- scores every coin succeeds, so replay isolates the removal and cursor.
#eval show IO Unit from do
  let p := integerTopK .permuteAndFlip 3 2 1 1 (by decide) false [7,7,7]
  unless p.logical [0,0,42] == some ([0,2],[42]) do
    throw (IO.userError "top-k did not retain original indices or cursor")

-- Zero noise consumes no entropy. A positive radius has no finite certificate;
-- signed zeros must have identical deterministic floating releases.
#eval show IO Unit from do
  let some m := makeDiscreteLaplaceFloat (Q := Nat) ({} : IntDomain Int) .unit 0
    | throw (IO.userError "zero Laplace rejected")
  unless (m.eval (3 : Int)).logical [42] == some (3,[42]) &&
      (m.map (0 : Nat)).forward.pureBound == some 0 &&
      (m.map (1 : Nat)).forward.pureBound.isNone do
    throw (IO.userError "zero integer noise or privacy map")
  let some f := makeFloatNoiseFloat true ({} : FloatDomain Float32) .unit 0
    | throw (IO.userError "zero Gaussian rejected")
  let x := Float32.ofBits 0x80000000
  let y := Float32.ofBits 0
  unless ((f.eval x).logical [42]).map (fun (z,t) => (z.toBits,t)) == some (0,[42]) &&
      ((f.eval y).logical [42]).map (fun (z,t) => (z.toBits,t)) == some (0,[42]) &&
      (f.map (0 : Float)).forward.pureBound == some 0 &&
      (f.map (0.5 : Float)).forward.pureBound.isNone do
    throw (IO.userError "zero float noise or signed-zero canonicalization")

-- Radius representation is independent of coordinate representation and sampler.
#eval show IO Unit from do
  let d : VectorDomain (IntDomain Int) := ⟨{},some 2⟩
  let m := makeVectorGaussian d (L2Distance.unit : L2Distance Float32) 2 1 (by decide) (by decide)
  unless (m.map (1.5 : Float32)).forward.zCDPBound == some (9/32 : Rat) do
    throw (IO.userError "binary32 sensitivity was not decoded exactly")
  let f := makeFloatNoise false ({} : FloatDomain Float) (AbsoluteDistance.unit : AbsoluteDistance Nat)
    rfl 2 (by decide)
  unless (f.map (3 : Nat)).allows ⟨Numerics.ofFloat 1.5, 0⟩ do
    throw (IO.userError "integral sensitivity for a continuous release")

-- The same RDP grid is checked in both directions. A rejected transition
-- leaves the original accountant available for a cheaper query.
#eval show IO Unit from do
  let orders := #[Numerics.ofFloat 2, Numerics.ofFloat 4]
  let caps : Vector Rat orders.size := Vector.ofFn (fun i => if i.val = 0 then 1/2 else 3/4)
  let initial := RDPFilterState.zero orders
  let asymmetric : PrivacyGuarantee :=
    ⟨DirectionalGuarantee.zCDP (1/8),DirectionalGuarantee.zCDP (1/4)⟩
  unless (initial.addRDPWithin asymmetric caps 0).isNone do
    throw (IO.userError "reverse RDP coordinate exceeded cap")
  let cheap := PrivacyGuarantee.symmetric (DirectionalGuarantee.zCDP (1/8))
  let some next := initial.addRDPWithin cheap caps 0
    | throw (IO.userError "valid RDP update rejected")
  unless (next.addRDPWithin cheap caps 0).isNone do
    throw (IO.userError "higher RDP order exceeded cap")
  let t := next.1
  unless t.values[0].toNatBits == (Numerics.ofFloat 0.25).toNatBits &&
      t.values[1].toNatBits == (Numerics.ofFloat 0.5).toNatBits do
    throw (IO.userError "incorrect RDP accumulation")


-- The repeated-direct catalogue used by the mixed privacy regression:
-- scale-one Laplace charges 1 at order 2 and 2 at order 4 each time.
#eval show IO Unit from do
  let orders := #[Numerics.ofFloat 2,Numerics.ofFloat 4]
  let caps : Vector Rat orders.size := .ofFn (fun i => if i.val = 0 then 2 else 4)
  let m := makeDiscreteLaplace (Q := Nat) ({} : IntDomain Int) .unit 1 1 (by decide) (by decide)
  let some initial := exactRDPInitial orders caps (1/4)
    | throw (IO.userError "mixed RDP grid rejected")
  let cost := m.map (1 : Nat)
  let some first := initial.addRDPWithin cost caps (1/4)
    | throw (IO.userError "first mixed RDP charge rejected")
  let some second := first.addRDPWithin cost caps (1/4)
    | throw (IO.userError "second mixed RDP charge rejected")
  unless (second.addRDPWithin cost caps (1/4)).isNone do
    throw (IO.userError "mixed RDP grid allowed an over-cap repeat")

-- A live child's published grid cap is charged at its declared slack.
-- The same child can occupy two positions (slack 7/16), but a third
-- exceeds 1/2. A different grid cannot silently reinterpret its table.
#eval show IO Unit from do
  let orders := #[Numerics.ofFloat 2,Numerics.ofFloat 4]
  let childCaps : Vector Rat orders.size := .ofFn (fun i => if i.val = 0 then 2 else 4)
  let parentCaps : Vector Rat orders.size := .ofFn (fun _ => 16)
  let some child := exactRDPFilterMap orders childCaps (fun (_ : Unit) => true) () (1/4)
    | throw (IO.userError "exact RDP child map absent")
  let some initial := exactRDPInitial orders parentCaps (1/2)
    | throw (IO.userError "exact RDP parent grid rejected")
  let some first := initial.addRDPWithin child parentCaps (1/2)
    | throw (IO.userError "first grid child rejected")
  let some second := first.addRDPWithin child parentCaps (1/2)
    | throw (IO.userError "repeated grid child rejected")
  unless second.1.delta == 7/16 && second.2.delta == 7/16 &&
      (second.addRDPWithin child parentCaps (1/2)).isNone do
    throw (IO.userError "repeated grid child did not charge its declared slack")
  let other := #[Numerics.ofFloat 2,Numerics.ofFloat 8]
  let otherCaps : Vector Rat other.size := .ofFn (fun _ => 16)
  unless ((RDPFilterState.zero other).addRDPWithin child otherCaps (1/2)).isNone do
    throw (IO.userError "parent accepted an unsupported child grid")

-- Four quarter-ULP costs must add exactly one ULP, rather than rounding
-- each addition up to a full ULP. A missing coordinate must not become zero.
#eval show IO Unit from do
  let orders := #[Numerics.ofFloat 2]
  let costs := linearRenyi 1 0 :: List.replicate 4 (linearRenyi (1 / 18014398509481984) 0)
  let some ys := sumExactRenyi costs orders
    | throw (IO.userError "missing realized Renyi sum")
  unless Model.toRat? ys[0] == some (1 + 1 / 4503599627370496) do
    throw (IO.userError "realized Renyi cost rounded more than once")
  let unavailable : Curve := fun _ => none
  unless (sumExactRenyi (unavailable :: costs) orders).isNone do
    throw (IO.userError "missing Renyi curve treated as a finite cost")

-- Strict signed thresholding, including explicit zero keys, is
-- deterministic on a pure release kernel and consumes no entropy.
#eval show IO Unit from do
  let run (threshold x z : Int) :=
    (integerThresholdAt (fun _ => Sampler.pure z) threshold x).logical [42]
  unless run 3 1 3 == some (none, [42]) &&
      run 3 1 4 == some (some 4, [42]) &&
      run (-3) (-1) (-3) == some (none, [42]) &&
      run (-3) (-1) (-4) == some (some (-4), [42]) &&
      run 3 0 4 == some (none, [42]) do
    throw (IO.userError "signed threshold or explicit-zero handling")

-- Reordering map entries or inserting a zero key does not change which
-- key receives which draw, including the unused entropy suffix.
#eval show IO Unit from do
  let noise (_ : Int) :=
    Sampler.map (fun b => if b then (4 : Int) else 3) (bernoulli64 (bernoulliGrid / 2))
  let run (xs : List (Nat × Int)) :=
    (thresholdMap (integerThresholdAt noise 3) xs).logical
      [127,255,255,255,255,255,255,255,128,0,0,0,0,0,0,0,42]
  unless run [(9,1),(1,1),(4,0)] == some ([(1,4)],[42]) &&
      run [(1,1),(9,1)] == some ([(1,4)],[42]) do
    throw (IO.userError "threshold map order or zero padding")

-- Rare-event aggregation must not lose probability to cancellation, nor
-- accumulate an unbounded exact denominator when the count is large.
#eval show IO Unit from do
  let p : Rat := 1 / 10^24
  let d := repeatedSlackUpper p 100
  let big := repeatedSlackUpper p 1000000000
  unless repeatedSlackUpper p 0 == 0 &&
      decide (99*p ≤ d ∧ d ≤ 101*p) &&
      decide (999999000*p ≤ big ∧ big ≤ 1000001000*p) &&
      repeatedSlackUpper 1 100 == 1 do
    throw (IO.userError "rare-event probability aggregation")

-- Compare the four-candidate evaluation with exhaustive allocations
-- under small integer budgets, using the exact Laplace tail at exp(-1/b)=1/2.
#eval show IO Unit from do
  let p (a : Nat) : Rat := 1 / (3 * (2 : Rat)^(7-a))
  let rec exhaustive (n s b : Nat) : Rat :=
    match n with
    | 0 => 0
    | n+1 => (List.range (min s b+1)).foldl (fun d a =>
        max d (productSlack (if a = 0 then 0 else p a) (exhaustive n (s-a) b))) 0
  for n in [:5] do
    for s in [:11] do
      for b in [:5] do
        let expected := exhaustive n s b
        let actual := discreteThresholdSlackCandidate p n s b
        unless decide (expected ≤ actual ∧ actual ≤ expected+1/10^12) do
          throw (IO.userError s!"threshold majorization: {n}, {s}, {b}")

-- Exercise the verified constructor rather than only the scalar tail bound:
-- the rounded epsilon, nontrivial slack, and unsupported radius are public.
#eval show IO Unit from do
  letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
  let domain : MapDomain (IntDomain Nat) (IntDomain Int) := ⟨{},{}⟩
  let metric : L01InfDistance (AbsoluteDistance Nat) := ⟨.unit⟩
  let m := makeIntegerLaplaceThreshold (K := IntDomain Nat) (A := Int) (Q := Nat) domain metric 2 1 (by decide) (by decide) 4
  let b := (m.map ((2,3,2) : Nat × Nat × Nat)).forward.approxDP
  unless b.any (fun a => Model.toRat? a.epsilon == some (3/2 : Rat) &&
      decide (0 < a.delta ∧ a.delta < 1)) &&
      (m.map ((2,6,5) : Nat × Nat × Nat)).forward.approxDP.isNone do
    throw (IO.userError "threshold Laplace certificate")

-- At zero scale the constructor preserves deterministic thresholding and
-- certifies equivalent maps even when only one component forces equality.
#eval show IO Unit from do
  letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
  let domain : MapDomain (IntDomain Nat) (IntDomain Int) := ⟨{},{}⟩
  let metric : L01InfDistance (AbsoluteDistance Float) := ⟨.unit⟩
  match makeIntegerLaplaceThresholdFloat (K := IntDomain Nat) (A := Int) (Q := Float) domain metric 0 3 with
  | none => throw (IO.userError "zero threshold scale rejected")
  | some m =>
    unless (m.eval ([(9,3),(1,4),(4,0)] : List (Nat × Int))).logical [42] == some (([(1,4)] : List (Nat × Int)),[42]) &&
        (epsilon (m.map ((0,Float.inf,Float.inf) : Nat × Float × Float))).toNatBits == 0 &&
        (epsilon (m.map ((2,0.5,Float.inf) : Nat × Float × Float))).toNatBits == 0 &&
        (epsilon (m.map ((2,Float.inf,0.5) : Nat × Float × Float))).toNatBits == 0 &&
        (m.map ((1,1,1) : Nat × Float × Float)).forward.approxDP.isNone do
      throw (IO.userError "zero threshold scale semantics")

-- Inclusion decisions are independent by position, including duplicate
-- values. The following release must see the unused entropy suffix.
#eval show IO Unit from do
  let p := poissonSample 1 2 (by decide) (by decide) ([7,7,9] : List Nat)
  unless p.logical [0,1,0,42] == some ([7,9],[42]) &&
      p.logical [0,0,1,42] == some ([7,7],[42]) do
    throw (IO.userError "Poisson sampling merged duplicate records or lost entropy")

-- The amplification map must retain useful accuracy at ordinary and
-- very small sampling rates. Group slack is exact at unit distance.
#eval show IO Unit from do
  let b := poissonGroupCertificate (1/10) 1 (1/100) 1
  let some e := Model.toRat? b.epsilon
    | throw (IO.userError "Poisson epsilon was not finite")
  let tiny := poissonEpsilonUpper (1/10^24) 1
  unless decide (158/1000 ≤ e ∧ e ≤ 159/1000) &&
      b.delta == 1/1000 &&
      decide (17/10^25 ≤ tiny ∧ tiny ≤ 18/10^25) &&
      (poissonGroupCertificate (1/10) 1 (1/100) 0).delta == 0 do
    throw (IO.userError "Poisson amplification or group slack lost accuracy")

-- Inverse cutoffs must actually exploit amplification. A certified
-- identity fallback is sound but forfeits the epsilon improvement.
#eval show IO Unit from do
  let some (_, a) := poissonProfileCutoff (1/4) 1
    | throw (IO.userError "missing ordinary Poisson profile cutoff")
  let some (_, b) := poissonProfileCutoff (1/10^24) (1/10^24)
    | throw (IO.userError "missing rare-event Poisson profile cutoff")
  unless decide (206/100 ≤ a ∧ a ≤ 207/100) &&
      decide (69/100 ≤ b ∧ b ≤ 70/100) do
    throw (IO.userError s!"loose Poisson profile cutoffs: {a}, {b}")

-- Integer L2 accounting rounds the squared radius, not the radius.
#eval show IO Unit from do
  letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
  let domain : MapDomain (IntDomain Nat) (IntDomain Int) := ⟨{},{}⟩
  let metric : L02InfDistance (AbsoluteDistance Float) := ⟨.unit⟩
  match makeIntegerGaussianThresholdFloat (K := IntDomain Nat) (A := Int) (Q := Float) domain metric 2 5 with
  | none => throw (IO.userError "positive Gaussian threshold scale rejected")
  | some m =>
    let b := (m.map ((2,1.5,1) : Nat × Float × Float)).forward.zcdp
    unless b.any (fun a => a.rho == (1/4 : Rat) && decide (0 < a.delta ∧ a.delta < 1)) &&
        (m.map ((2,7,6) : Nat × Float × Float)).forward.zcdp.isNone do
      throw (IO.userError "threshold Gaussian certificate")
-- Zero-scale L2 sensitivity below one forces equality, even with infinite Linf.
#eval show IO Unit from do
  letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
  let domain : MapDomain (IntDomain Nat) (IntDomain Int) := ⟨{},{}⟩
  let metric : L02InfDistance (AbsoluteDistance Float) := ⟨.unit⟩
  match makeIntegerGaussianThresholdFloat (K := IntDomain Nat) (A := Int) (Q := Float) domain metric 0 3 with
  | none => throw (IO.userError "zero Gaussian threshold scale rejected")
  | some m =>
    unless (epsilon (m.map ((2,0.5,Float.inf) : Nat × Float × Float))).toNatBits == 0 &&
        (m.map ((1,1,1) : Nat × Float × Float)).forward.approxDP.isNone do
      throw (IO.userError "zero Gaussian threshold sensitivity")

-- Traverse a genuine breakpoint between two affine tails. The central
-- boundary and reflection must use the same exact reference quantile.
#eval show IO Unit from do
  let s : OpenDP.Canonical.Constraints := ⟨⟨3,0⟩,[⟨1,1/10⟩]⟩
  unless s.fixed == 3/10 &&
      OpenDP.Canonical.quantile s (1/100) == -16/5 &&
      OpenDP.Canonical.quantile s (1/20) == -2 &&
      OpenDP.Canonical.quantile s (3/10) == -1/2 &&
      OpenDP.Canonical.quantile s (99/100) == 16/5 do
    throw (IO.userError "canonical reference quantile at a breakpoint")

-- Width one is exactly the product Laplace law, so the accepted draw
-- must not consume another byte. Check the location shift and public
-- staircase-group map through the verified measurement constructor.
#eval show IO Unit from do
  let domain : VectorDomain (IntDomain Int) := ⟨{},some 1⟩
  let p := makeVectorL1Staircase (Q := Nat) domain .unit 1 1 1 1
    (by decide) (by decide) (by decide) (by decide)
  unless (p.eval ([2] : List Int)).logical [1,1,1,0,1,1,0,2,42] ==
      some ([1],[42]) do
    throw (IO.userError "width-one staircase release or cursor mismatch")
  let q := makeVectorL1Staircase (Q := Nat) domain .unit 2 1 3 2
    (by decide) (by decide) (by decide) (by decide)
  unless Model.toRat? (epsilon (q.map (0 : Nat))) == some 0 &&
      Model.toRat? (epsilon (q.map (1 : Nat))) == some (3/2) &&
      Model.toRat? (epsilon (q.map (2 : Nat))) == some (3/2) &&
      Model.toRat? (epsilon (q.map (3 : Nat))) == some 3 do
    throw (IO.userError "staircase privacy map group boundary")

-- Exact rounding must not consume entropy for integral or capped counts,
-- even at rates below the former floating-point cutoff.
#eval show IO Unit from do
  let p : ALP.Parameters := ⟨4,2,by decide,by decide⟩
  let some tiny := ALP.Parameters.ofRat 1 (1/2^64)
    | throw (IO.userError "ALP positive tiny rate rejected")
  unless (ALP.roundCount p 3 5).logical [0,42] == some (3,[42]) &&
      (ALP.roundCount p 3 5).logical [1,42] == some (2,[42]) &&
      (ALP.roundCount p 3 100).logical [42] == some (3,[42]) &&
      (ALP.roundCount p 3 (-5)).logical [42] == some (0,[42]) &&
      (ALP.roundCount tiny 3 (2^65)).logical [42] == some (2,[42]) do
    throw (IO.userError "ALP capped exact rounding or entropy mismatch")

-- Exercise the production projection across refill boundaries with colliding
-- hashes, and the privacy map with no finite Linf bound.
#eval show IO Unit from do
  letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
  let domain : MapDomain (IntDomain Nat) (IntDomain Int) := ⟨{},{}⟩
  let metric : L01InfDistance (AbsoluteDistance Float) := ⟨.unit⟩
  let p : ALP.Parameters := ⟨4,2,by decide,by decide⟩
  let hs : List (Nat → Nat) := [fun _ => 0,fun _ => 0,fun _ => 1]
  let m := ALP.makeWithHashers domain metric p 2 hs (by decide)
  unless (m.eval ([(0,3),(1,4)] : List (Nat × Int))).replay [] [[0],[1],[1,42]] ==
      some ([true,false],[42]) &&
      Model.toRat? (epsilon (m.map ((2,1.5,Float.inf) : Nat × Float × Float))) == some 3 &&
      Model.toRat? (epsilon (m.map ((0,0,Float.inf) : Nat × Float × Float))) == some 0 do
    throw (IO.userError "ALP production projection collision or L1 privacy map")

-- Public sizing, checked seed injection and the ordinary constructor.
#eval show IO Unit from
  letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
  do
    let domain : MapDomain (IntDomain Nat) (IntDomain Int) := ⟨{},{}⟩
    let metric : L01InfDistance (AbsoluteDistance Float) := ⟨.unit⟩
    let prehash : Nat → UInt64 := (fun k => if k == 7 then 2^62 else 0)
    let some c := ALP.config domain 2 (4 : Int) (some 4) (some 1) (some 4) | throw (IO.userError "ALP valid configuration rejected")
    let valid := c.m == 2 && c.s == 2 && c.l == 1 &&
      (ALP.config domain Float.inf 1 (some 4) none none).isNone &&
      (ALP.config domain 2 1 (some 4) none (some 0)).isNone &&
      (ALP.config domain 2 1 none none none).isNone
    let seeds : List ALP.HashSeed := [⟨1,0⟩,⟨3,0⟩]
    unless valid &&
        (ALP.makeQueryableChecked domain metric c prehash seeds).isSome &&
        (ALP.makeQueryableChecked domain metric c prehash []).isNone &&
        (ALP.makeQueryableChecked domain metric c prehash [⟨2,0⟩,⟨3,0⟩]).isNone &&
        (ALP.makeQueryableChecked domain metric {c with l := 0} prehash seeds).isNone do
      throw (IO.userError "ALP configuration or seed validation")
    -- Seeds (1,0) and (3,0), followed by a sentinel.
    let entropy ← IO.FS.Handle.mk "/dev/null" .read
    let cursor := Compact.cursor (List.replicate 23 0 ++ [1] ++ List.replicate 8 0 ++ [42])
    let _ : Unit ← ALP.withQueryable domain metric 2 (4 : Int) (some 4) (some 1) (some 4)
      prehash entropy cursor (fun q next => do
        match (q.eval ([(7,2)] : List (Nat × Int))).logical [1,1,42] with
        | some (f,rest) =>
          unless next.view == [42] && rest == [42] && f (7 : Nat) == 2 && f (8 : Nat) == 4 &&
              ALP.estimateUnary [true,false,true] == 2 &&
              ALP.estimateUnary [] == 0 && ALP.hash 0 ⟨1,0⟩ 0 == 0 do
            throw (IO.userError "ALP constructor or queryable decoding")
        | none => throw (IO.userError "ALP queryable exhausted entropy"))
    pure ()

run_cmd do
  let env ← getEnv
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "OpenDP.ALP." then
      for ax in ← Lean.collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name}: unapproved axiom {ax}"
-- The sampler retains both genuine affine segments but discards an
-- inactive constraint. Quantiles at the crossing and both tails agree.
#eval show IO Unit from do
  let s : Canonical.Constraints := ⟨⟨3,0⟩,[⟨1,1/10⟩,⟨20,1/2⟩]⟩
  let t := Canonical.prune s
  unless t.tail.length == 1 && t.fixed == s.fixed do
    throw (IO.userError "canonical constraint pruning")
  for u in ([1/100,1/20,3/10,7/8,99/100] : List Rat) do
    unless Canonical.quantile t u == Canonical.quantile s u do
      throw (IO.userError "canonical pruned quantile")

-- Canonical reference quantiles exercise both affine tails and a flat
-- drift, including the crossing where a unit step lands in the center.
#eval show IO Unit from do
  let geometric : Canonical.Constraints := ⟨⟨1,0⟩,[]⟩
  let flat : Canonical.Constraints := ⟨⟨0,1/5⟩,[]⟩
  unless Canonical.quantile geometric (1/8) == -2 &&
      Canonical.quantile geometric (7/8) == 2 &&
      Canonical.quantile flat (1/10) == -2 &&
      Canonical.quantile flat (1/4) == -(5/4 : Rat) do
    throw (IO.userError "canonical affine or constant drift quantile")

-- Specification compilation, the actual profile map, and the zero
-- scale saturation path. No empirical privacy assertions.
#eval show IO Unit from do
  let domain : FloatDomain Float := {}
  let spec := PrivacyGuarantee.pureDP (Numerics.ofFloat 1)
  let some m := makeCanonicalNoise (Q := Float) domain .unit 1 spec
    | throw (IO.userError "canonical pure DP specification rejected")
  let some z := makeCanonicalNoise (Q := Float) domain .unit 0 spec
    | throw (IO.userError "zero-scale canonical constructor rejected")
  let g := m.map (1 : Float)
  unless g.allows ⟨Numerics.ofFloat 1,0⟩ do
    throw (IO.userError "canonical profile does not certify the sampled pure DP budget")
  unless g.forward.profile.isSome && g.forward.approxDP.isNone &&
      g.forward.renyi.isNone && g.forward.zcdp.isNone &&
      (m.map (0 : Float)).allows ⟨Numerics.ofFloat 0,0⟩ &&
      !(m.map (2 : Float)).allows ⟨Numerics.ofFloat 1,0⟩ &&
      (z.eval Float.inf).logical [] == some (Float.ofBits 0x7fefffffffffffff,[]) &&
      (makeCanonicalNoiseFloat (Q := Float) domain .unit (Float.ofBits 0x8000000000000000) spec).isNone &&
      (makeCanonicalNoiseFloat (Q := Float) domain .unit Float.inf spec).isNone &&
      (makeCanonicalNoise (Q := Float) domain .unit 1 (.symmetric {})).isNone &&
      (makeCanonicalNoise (Q := Float) domain .unit 1
        (PrivacyGuarantee.pureDP (Numerics.ofFloat 0))).isNone do
    throw (IO.userError "canonical constructor, profile or degeneracy handling")

run_cmd do
  let env ← getEnv
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "OpenDP.Canonical." ||
        name.toString.startsWith "OpenDP.makeCanonical" then
      for ax in ← Lean.collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name}: unapproved axiom {ax}"


-- A tiny slope is deliberately beyond the practical reach of the
-- step-by-step reference recurrence. The directed jump must still give
-- a tight, correctly ordered enclosure without a huge denominator.
#eval show IO Unit from do
  let s : Canonical.Constraints := ⟨⟨1/1000000000000,0⟩,[]⟩
  let u : Rat := 1/4
  let l := Canonical.directedQuantile s u false 8
  let h := Canonical.directedQuantile s u true 8
  unless l ≤ h && h-l < 1/1000 && h < -100000000000 do
    throw (IO.userError "canonical tiny-slope quantile enclosure")
  let ordinary : Canonical.Constraints := ⟨⟨1,0⟩,[]⟩
  for u in ([1/100,1/8,1/3,1/2,7/8,99/100] : List Rat) do
    let q := Canonical.quantile ordinary u
    unless Canonical.directedQuantile ordinary u false 8 ≤ q &&
        q ≤ Canonical.directedQuantile ordinary u true 8 do
      throw (IO.userError "canonical directed quantile disagrees with reference")

#eval show IO Unit from do
  let t := makeBoundedRatSum (-3/2) 2
  let actual : Rat := t.eval ([1/3, -1/3, 1/7] : List Rat)
  let bound : Rat := t.map (3 : Nat)
  unless actual == 1/7 && bound == 6 do
    throw (IO.userError "exact bounded sum or sensitivity mismatch")

example : Measurement (VectorDomain RatDomain) SymmetricDistance Numerics.Binary64 Id Compact.Sampler :=
  thenMeasurementCompatible (makeBoundedRatSum (-3/2) 2)
    (makeContinuousGaussian {} .unit 1 (by decide)) rfl rfl

-- A subnormal contribution survives cancellation even when the ordinary
-- floating sum would depend on the order of the input.
#eval show IO Unit from do
  let lo : Float := -1.0
  let hi : Float := 1.0
  if h : decodeFloat lo = some (-1) ∧ decodeFloat hi = some 1 then
    let t := makeBoundedFloatSum lo hi (-1) 1 h.1 h.2
    let tiny := Float.ofBits 1
    let xs := (FloatArray.emptyWithCapacity 3).push hi |>.push tiny |>.push lo
    let ys := (FloatArray.emptyWithCapacity 3).push hi |>.push lo |>.push tiny
    let expected : Rat := 1 / 2^1074
    let actual : Rat := t.eval xs
    let reordered : Rat := t.eval ys
    let bound : Rat := t.map (3 : Nat)
    unless actual == expected && reordered == expected && bound == 3 do
      throw (IO.userError "packed exact sum or sensitivity mismatch")
  else
    throw (IO.userError "finite endpoint decoding")

example (lo hi : Float) (a b : Rat)
    (ha : decodeFloat lo = some a) (hb : decodeFloat hi = some b) :
    Measurement FloatArrayDomain SymmetricDistance Numerics.Binary64 Id Compact.Sampler :=
  thenMeasurementCompatible (makeBoundedFloatSum lo hi a b ha hb)
    (makeContinuousGaussian {} .unit 1 (by decide)) rfl rfl

-- A permutation can change the native sum at symmetric distance zero.
-- Its public roundoff allowance must cover that difference.
#eval show IO Unit from do
  let some t := makeNativeFloatSum? (-1.0) 1.0 3
    | throw (IO.userError "valid native sum rejected")
  let tiny := Float.ofBits 1
  let xs := (FloatArray.emptyWithCapacity 3).push 1 |>.push tiny |>.push (-1)
  let ys := (FloatArray.emptyWithCapacity 3).push 1 |>.push (-1) |>.push tiny
  let x : Rat := t.eval xs
  let y : Rat := t.eval ys
  let e : Rat := t.map (0 : Nat)
  unless x == 0 && y == 1 / 2^1074 && e == 48 / 2^53 do
    throw (IO.userError "native sum or distance-zero allowance mismatch")
  let big := Float.ofBits 0x7fefffffffffffff
  unless (makeNativeFloatSum? (-big) big 2).isNone do
    throw (IO.userError "potentially overflowing native sum accepted")


-- One workload combines count, weighted first moment and cross-product.
-- The public certificate rejects a non-finite scale before seeing records.
#eval show IO Unit from do
  let terms : Fin 3 → MomentTerm (Fin 3) := fun i =>
    match i.val with
    | 0 => ⟨1,[]⟩
    | 1 => ⟨1,[2,0]⟩
    | _ => ⟨1,[2,0,1]⟩
  let some t := makeSelectedMoments? ⟨3,4,false⟩ 2 terms
    | throw (IO.userError "valid selected moments rejected")
  let xs : List FloatArray := [⟨#[1,2,0.5]⟩,⟨#[-2,1,1]⟩]
  let actual : List Float := (t.eval xs).data.toList
  unless actual == [2,-1.5,-1] && decide ((0 : Rat) ≤ t.map (0 : Nat)) do
    throw (IO.userError "selected weighted moment mismatch")
  let bad : Fin 1 → MomentTerm (Fin 3) := fun _ => ⟨Float.ofBits 0x7ff0000000000000,[]⟩
  unless (makeSelectedMoments? ⟨3,4,false⟩ 2 bad).isNone do
    throw (IO.userError "non-finite moment scale accepted")

-- Full field products use one L2 energy bound per block, rather than
-- charging the feature radius independently for every coordinate.
#eval show IO Unit from do
  let domain : MomentFieldDomain := ⟨#[⟨2,2,false⟩,⟨1,1,false⟩]⟩
  let blocks : List (MomentProductBlock domain) :=
    [⟨1,[0]⟩,⟨1,[0,0]⟩,⟨1,[1,0]⟩]
  let some t := makeFieldBlockMoments? domain 1 blocks
    | throw (IO.userError "field block moments rejected")
  let xs : List (Array FloatArray) := [#[⟨#[1,1]⟩,⟨#[0.5]⟩]]
  let result : List Float := (t.eval xs).data.toList
  let radius : Rat := t.map (2 : Nat)
  unless result == [1,1,1,1,1,1,0.5,0.5] && decide (radius < 9) do
    throw (IO.userError "joint field block or dimension-independent radius mismatch")

-- A public upper bound need not disclose the actual row count. In the
-- variable-size case a single insertion contributes to sensitivity.
#eval show IO Unit from do
  let terms : Fin 1 → MomentTerm (Fin 1) := fun _ => ⟨1,[]⟩
  let some t := makeSelectedMoments? ⟨1,1,false⟩ 3 terms (fixed := false)
    | throw (IO.userError "bounded variable-size count rejected")
  let xs : List FloatArray := [⟨#[0]⟩]
  let member (zs : List FloatArray) :=
    @decide (Domain.member t.inputDomain zs)
      (t.inputDomain.memberDecidable t.inputDomain.vector.elementDomain.memberDecidable zs)
  let empty : FloatArray := t.eval []
  let one : FloatArray := t.eval xs
  let radius : Rat := t.map (1 : Nat)
  unless empty.data.toList == [0] && one.data.toList == [1] &&
      decide (1 ≤ radius ∧ radius < 2) &&
      member [] && member xs && !(member (xs ++ xs ++ xs ++ xs)) &&
      t.inputDomain.vector.size.isNone && t.inputDomain.maxRows == 3 do
    throw (IO.userError "bounded variable-size count semantics")

-- The certified transformation's actual carrier and descriptors match the
-- existing native Gaussian without an unverified conversion.
example (t : Transformation (MomentDatasetDomain L2FloatRowDomain)
    SymmetricDistance FloatArrayDomain (L2Distance Rat)) :
    Measurement (MomentDatasetDomain L2FloatRowDomain) SymmetricDistance FloatArray Id Compact.Sampler :=
  thenMeasurementCompatible t
    (makeFloatVectorGaussian (Q := Rat) t.outputDomain t.outputMetric t.outputCompatible 1 (by decide))
    rfl rfl

-- A triangular Gram block keeps one off-diagonal entry and preserves
-- the Frobenius diameter certificate. Reject an excessive public scale.
#eval show IO Unit from do
  let domain : MomentFieldDomain := ⟨#[⟨2,2,false⟩]⟩
  let off : Float := 1.414213562373095
  let some block := makeCompactGramBlock? domain 0 1 off
    | throw (IO.userError "compact Gram coefficient rejected")
  let some t := makeCertifiedFieldBlocks? domain 1 [block]
    | throw (IO.userError "compact Gram transformation rejected")
  let xs : List (Array FloatArray) := [#[⟨#[1,1]⟩]]
  let result : List Float := (t.eval xs).data.toList
  let radius : Rat := t.map (2 : Nat)
  unless result == [1,off,1] && decide (radius < 6) &&
      (makeCompactGramBlock? domain 0 1 2).isNone do
    throw (IO.userError "compact Gram encoding or diameter mismatch")


-- A sum and Gram share their center angle: the independent squared
-- diameter is 6, but the joint certificate is 9/2.
#eval show IO Unit from do
  let domain : MomentFieldDomain := ⟨#[⟨2,1,false⟩]⟩
  let some gram := makeCompactGramEncoding? domain 0 1 1.414213562373095
    | throw (IO.userError "compact Gram encoding rejected")
  let blocks := certifyMomentProducts domain
    [(⟨1,[0]⟩ : MomentProductBlock domain).encoding,gram]
  let some t := makeCertifiedFieldBlocks? domain 1 blocks
    | throw (IO.userError "star moment transformation rejected")
  let xs : List (Array FloatArray) := [#[⟨#[1,0]⟩]]
  let radius : Rat := t.map (2 : Nat)
  unless (blocks.map CertifiedMomentBlock.replacementSqBound).sum == (9/2 : Rat) &&
      (t.eval xs).data.toList == [1,0,1,0,0] && decide (radius < (9/4 : Rat)) do
    throw (IO.userError "joint star certificate or output mismatch")

-- Both fields' linear and quadratic moments share the same two angles.
-- The minimum is attained at x=y=-1/3, not on an edge of the box.
#eval show IO Unit from do
  let domain : MomentFieldDomain := ⟨#[⟨1,1,false⟩,⟨1,1,false⟩]⟩
  let products : List (MomentProductBlock domain) :=
    [⟨1,[0]⟩,⟨1,[1]⟩,⟨1,[0,0]⟩,⟨1,[1,1]⟩,⟨1,[0,1]⟩]
  let blocks := certifyJointMomentProducts domain (products.map MomentProductBlock.encoding)
  let some t := makeCertifiedFieldBlocks? domain 1 blocks
    | throw (IO.userError "two-field moment transformation rejected")
  let xs : List (Array FloatArray) := [#[⟨#[1]⟩,⟨#[-1]⟩]]
  let radius : Rat := t.map (2 : Nat)
  unless (blocks.map CertifiedMomentBlock.replacementSqBound).sum == (32/3 : Rat) &&
      (t.eval xs).data.toList == [1,-1,1,1,-1] && decide (radius < (7/2 : Rat)) do
    throw (IO.userError "joint two-field certificate or output mismatch")

-- A compact Gram and an additional trace-deficit measurement preserve
-- both ideal budgets, while supplying an independent noisy scalar.
#eval show IO Unit from do
  let domain : MomentFieldDomain := ⟨#[⟨2,1,false⟩]⟩
  let off : Float := 1.414213562373095
  let some gram := makeCompactGramEncoding? domain 0 1 off
    | throw (IO.userError "trace Gram encoding rejected")
  let some angular := makeAngularTraceBlock? gram 0 1 (-1)
    | throw (IO.userError "trace deficit certificate rejected")
  let block := angular.block
  let some t := makeCertifiedFieldBlocks? domain 1 [block] (fixed := false)
    | throw (IO.userError "trace moment transformation rejected")
  let xs : List (Array FloatArray) := [#[⟨#[0.5,0.5]⟩]]
  let radius : Rat := t.map (1 : Nat)
  unless block.sqBound == 1 && block.replacementSqBound == 2 &&
      (t.eval xs).data.toList == [0.25,0.25*off,0.25,-0.5] &&
      decide (radius < (101/100 : Rat)) &&
      (makeAngularTraceBlock? gram 0 2 (-2)).isNone do
    throw (IO.userError "trace precision, output or budget mismatch")

-- Within-unit scatter is the sum of four aligned outer products.
-- The ideal insertion radius is four, independent of feature width.
#eval show IO Unit from do
  let domain : MomentFieldDomain := ⟨#[⟨2,1,false⟩,⟨2,1,false⟩]⟩
  let blocks : List (MomentProductBlock domain) :=
    [⟨1,[0,0]⟩,⟨-1,[0,1]⟩,⟨-1,[1,0]⟩,⟨1,[1,1]⟩]
  let some block := certifyAlignedProductSum? domain 4 blocks
    | throw (IO.userError "aligned product sum rejected")
  let some t := makeCertifiedFieldBlocks? domain 1 [block] (fixed := false)
    | throw (IO.userError "aligned moment transformation rejected")
  let xs : List (Array FloatArray) := [#[⟨#[1,0]⟩,⟨#[0,1]⟩]]
  let radius : Rat := t.map (1 : Nat)
  unless block.sqBound == 16 && (t.eval xs).data.toList == [1,-1,-1,1] &&
      decide (radius < (401/100 : Rat)) &&
      (certifyAlignedProductSum? domain 3 blocks).isNone do
    throw (IO.userError "aligned scatter output or sensitivity mismatch")

-- Two complementary modes share a single trace budget. The unnormalized
-- coefficient matrices sum to twice the identity, not twice the budget.
#eval show IO Unit from do
  let domain : MomentFieldDomain := ⟨#[⟨1,1,false⟩,⟨1,1,false⟩]⟩
  let w : Fin 2 → Fin 1 → Rat := fun _ _ => 1
  let u : Fin 2 → Fin 1 → Fin 2 → Rat :=
    fun k _ i => if k.val == 0 && i.val == 1 then -1 else 1
  let scales : Fin 2 → Fin 2 → Fin 2 → Float :=
    fun k i j => if k.val == 0 && i != j then -1 else 1
  let some block := certifyScatterModes? domain (fun i : Fin 2 => i) (p := 1)
      (by decide) scales w u 2
    | throw (IO.userError "scatter partition rejected")
  let some t := makeCertifiedFieldBlocks? domain 1 [block] (fixed := false)
    | throw (IO.userError "scatter transformation rejected")
  let xs : List (Array FloatArray) := [#[⟨#[1]⟩,⟨#[-1]⟩]]
  let radius : Rat := t.map (1 : Nat)
  unless block.sqBound == 16 && block.replacementSqBound == 32 &&
      (t.eval xs).data.toList == [4,0] && decide (radius < (401/100 : Rat)) &&
      (certifyScatterModes? domain (fun i : Fin 2 => i) (p := 1)
        (by decide) scales w u 1).isNone do
    throw (IO.userError "scatter joint trace budget or exact partition check mismatch")
  -- A single nonzero slot pair must compile to a monomial, not a dense sum.
  let v : Fin 1 → Fin 1 → Fin 2 → Rat := fun _ _ i => if i.val == 0 then 1 else 0
  let s : Fin 1 → Fin 2 → Fin 2 → Float :=
    fun _ i j => if i.val == 0 && j.val == 0 then 1 else 0
  let some sparse := certifyScatterModes? domain (fun i : Fin 2 => i) (p := 1)
      (by decide) s (fun _ _ => 1) v 1
    | throw (IO.userError "sparse scatter rejected")
  match sparse.terms with
  | [.term t] =>
    unless t.factors.length == 2 do
      throw (IO.userError "sparse scatter monomial has unexpected degree")
  | _ => throw (IO.userError "zero scatter coefficients were not pruned")

-- Correlated intercept/slope effects are blocks of a single PSD
-- Gram. Their cross covariance must not be charged as another mode.
#eval show IO Unit from do
  let d : MomentFieldDomain := ⟨#[⟨1,1,false⟩,⟨1,1,false⟩,⟨1,1,false⟩,⟨1,1,false⟩]⟩
  let u (k : Fin 2) (_ : Fin 1) (i : Fin 4) : Rat :=
    if k.val == 1 && i.val < 2 then -1/2 else 1/2
  let f (k : Fin 2) (i : Fin 4) : Float :=
    if k.val == 1 && i.val < 2 then -0.5 else 0.5
  let scales (k : Fin (2*2)) (i j : Fin 4) :=
    let ij : Fin 2 × Fin 2 := finProdFinEquiv.symm k
    f ij.1 i * f ij.2 j
  let some b := certifyChannelGram? d (fun i : Fin 4 => i) (p := 1)
      (by decide) scales (fun _ : Fin 1 => 1) u 1 (fun k => k.val != 2)
    | throw (IO.userError "shared random-effects Gram rejected")
  let some t := makeCertifiedFieldBlocks? d 1 [b] (fixed := false)
    | throw (IO.userError "shared random-effects transformation rejected")
  let radius : Rat := t.map (1 : Nat)
  unless b.sqBound == 16 && b.replacementSqBound == 32 &&
      (t.eval [#[⟨#[1]⟩,⟨#[1]⟩,⟨#[1]⟩,⟨#[-1]⟩]]).data.toList == [1,-1,1] &&
      decide (radius < (401/100 : Rat)) do
    throw (IO.userError "shared random-effects Gram or sensitivity mismatch")

-- Center over occupied values, including actual zero observations, but
-- exclude duplicates and missing times. The ideal joint energy comes
-- from the original uncentered unit rather than independent slot bounds.
#eval show IO Unit from do
  let d : MomentCalendarDomain := ⟨⟨#[⟨1,1,false⟩]⟩,4⟩
  let some b := certifyCalendarCentered? d [⟨0,by decide⟩]
    | throw (IO.userError "occupied centered block rejected")
  let some t := makeCertifiedUnitBlocks? d 2 [b.unit] false
    | throw (IO.userError "occupied within scatter rejected")
  let xs : List (Nat × Array FloatArray) :=
    [(0,#[⟨#[0]⟩]),(1,#[⟨#[1]⟩]),(3,#[⟨#[-1]⟩]),(3,#[⟨#[1]⟩])]
  let radius : Rat := t.map (1 : Nat)
  unless (t.eval [xs]).data.toList == [0.5,0.5] && decide (radius < (401/100 : Rat)) do
    throw (IO.userError "occupied within scatter or trace budget mismatch")

-- Variable occupancy and duplicates are resolved within a complete
-- privacy unit. Slot-major packing is exact and does not alter unit count.
#eval show IO Unit from do
  let d : MomentCalendarDomain := ⟨⟨#[⟨1,1,false⟩,⟨2,1,false⟩]⟩,3⟩
  let some t := makeMomentCalendar? d 2
    | throw (IO.userError "calendar construction rejected")
  let row : Array FloatArray := #[⟨#[1]⟩,⟨#[0,1]⟩]
  let unit : List (Nat × Array FloatArray) := [(2,row),(0,row),(0,row)]
  let [packed] := t.eval [unit] | throw (IO.userError "calendar unit count mismatch")
  unless packed.toList.map (fun a => a.data.toList) ==
      [[0],[0,0],[0],[0,0],[1],[0,1]] do
    throw (IO.userError "calendar duplicate exclusion or padding mismatch")
-- Row adjacency: editing one public key changes at most one packed unit.
-- A duplicate timestamp invalidates that slot without changing the roster.
#eval show IO Unit from do
  let d : MomentGroupedCalendarDomain := ⟨⟨⟨#[⟨1,1,false⟩]⟩,2⟩,2⟩
  let some t := makeGroupedMomentCalendar? d 4
    | throw (IO.userError "grouped calendar construction rejected")
  let xs : List (Nat × (Nat × Array FloatArray)) :=
    [(0, (0, #[⟨#[1]⟩])), (1, (1, #[⟨#[0.5]⟩]))]
  let ys := (0, (0, #[⟨#[-1]⟩])) :: xs
  let read (rs : List (Array FloatArray)) := rs.map (fun row => row.toList.map (fun f => f.data.toList))
  unless (show Nat from t.map (1 : Nat)) == 2 && read (t.eval xs) == [[[1],[0]],[[0],[0.5]]] &&
      read (t.eval ys) == [[[0],[0]],[[0],[0.5]]] &&
      read (t.eval xs.reverse) == read (t.eval xs) do
    throw (IO.userError "grouped calendar adjacency or duplicate handling mismatch")

-- A rectangular cross-product workload shares one tensor contraction.
-- This also distinguishes multiplication by row weights from weighting
-- an already reduced Gram.
#eval show IO Unit from do
  let xs : List (Float × Float × Float) := [(2,3,1),(-1,4,0.5),(1,-2,2)]
  let left (x : Float × Float × Float) (i : Fin 2) :=
    x.2.2 * (if i.val == 0 then x.1 else x.2.1)
  let right (x : Float × Float × Float) (j : Fin 1) :=
    if j.val == 0 then x.2.1 else 0
  let gram := torchCrossMoments left right xs
  unless TorchLean.Tensor.get2 gram (0 : Fin 2) (0 : Fin 1) == 0 &&
      TorchLean.Tensor.get2 gram (1 : Fin 2) (0 : Fin 1) == 25 do
    throw (IO.userError "weighted tensor cross product mismatch")

-- Compare executable backends against a materialized zero-seeded tree,
-- including lengths on either side of powers of two in the leaf count.
#eval show IO Unit from do
  let scalar : MomentProgram Float ([.term ⟨1, [()]⟩] : List (MomentCoordinate Unit)) := .scalar _
  let signed : List Float := [9007199254740992, 1, -9007199254740992]
  for n in [0, 1, 2, 3, 4, 6, 7, 8, 14, 15, 16] do
    let xs := ((List.replicate 6 signed).flatten).take n
    let tree := TorchLean.Tensor.ReduceOrder.pairwise.tree xs.length
    let expected := tree.eval (· + ·) (fun i => i.elim (0 : Float) (fun j => xs[j.val]))
    let gram := torchCrossMoments (fun x (_ : Fin 1) => x) (fun _ (_ : Fin 1) => 1) xs
    let mean := expected / (max 1 xs.length).toFloat
    unless (scalar.run (fun x _ => x) xs).map Float.toBits == [expected.toBits] &&
        (torchMoments (fun x (_ : Fin 1) => x) xs).map Float.toBits == #[expected.toBits] &&
        (torchOccupiedMeans (fun x (_ : Fin 1) => x) xs).map Float.toBits == #[mean.toBits] &&
        (TorchLean.Tensor.get2 gram 0 0).toBits == expected.toBits do
      throw (IO.userError s!"pairwise moment schedule mismatch at actual length {n}")
    if n == 3 then
      unless expected == 1 && xs.foldl (· + ·) 0 == 0 do
        throw (IO.userError "signed fixture must distinguish the two schedules")

-- The public clip validator checks the centered interval, including its
-- rounded radius and sign, before a row transformation can be constructed.
#eval show IO Unit from do
  let source := momentDatasetDomain (⟨#[⟨1, 100, false⟩]⟩ : MomentFieldDomain) 2 true
  let build (radius : Rat) (positive : Bool) (spec : EstimatorClip) :=
    (makeEstimatorClip? source ⟨#[⟨1, radius, positive⟩]⟩ #[spec]).isSome
  let centered := EstimatorClip.centered 0 100 50
  unless build 50 false centered && !build 49 false centered && !build 50 true centered &&
      !build 50 false (.centered 100 0 50) do
    throw (IO.userError "centered response bounds were not validated")

-- Each singleton contributes its row Gram to pooled between scatter.
-- The pairwise tree preserves the two small off-diagonal contributions.
#eval show IO Unit from do
  let b : Float := 134217728 -- 2^27
  let row (x : Float × Float) (i : Fin 2) := if i == 0 then x.1 else x.2
  let pooled := torchPooledCenteredGrams row [[(b,b)], [(1,2)], [(1,2)]]
  let expected := ((0 + b*b) + (1*2 + 1*2) : Float)
  unless (TorchLean.Tensor.get2 pooled.2 0 1).toBits == expected.toBits do
    throw (IO.userError "pooled between Gram did not use the pairwise tree")

-- A nested unit is one privacy record, regardless of its number of
-- leaves. Ragged leaves produce three pooled orthogonal scatter modes.
#eval show IO Unit from do
  let row : MomentFieldDomain := ⟨#[⟨1,1,false⟩]⟩
  let d := momentDatasetDomain (momentDatasetDomain row 2 false) 3 false
  let some block := certifyNestedCentered? d [⟨0,by decide⟩]
    | throw (IO.userError "nested scatter certificate rejected")
  let some t := makeCertifiedUnitBlocks? d 2 [block] (fixed := false)
    | throw (IO.userError "nested scatter transformation rejected")
  let pos : Array FloatArray := #[⟨#[1]⟩]
  let neg : Array FloatArray := #[⟨#[-1]⟩]
  let xs : List (List (List (Array FloatArray))) :=
    [[[pos,neg],[pos],[pos]],[[neg]]]
  let radius : Rat := t.map (1 : Nat)
  unless block.sqBound == 36 && block.replacementSqBound == 72 &&
      (t.eval xs).data.toList == [2,1,2] &&
      (t.eval []).data.toList == [0,0,0] &&
      decide (6 ≤ radius ∧ radius < (601/100 : Rat)) do
    throw (IO.userError "nested scatter modes or joint sensitivity mismatch")

-- A genuine zero observation counts as occupied, while repeated
-- timestamps do not. This is essential to centered temporal workloads.
#eval show IO Unit from do
  let zero : Array FloatArray := #[⟨#[0.0]⟩]
  let one : Array FloatArray := #[⟨#[1.0]⟩]
  let xs := [(0,zero),(1,one),(1,zero),(3,one)]
  let mask := (momentCalendarSlots 5 xs).map Option.isSome
  unless mask == [true,false,false,true,false] && momentCalendarCount 5 xs == 2 &&
      (momentCalendarSlots 5 xs.reverse).map Option.isSome == mask do
    throw (IO.userError "calendar occupancy mismatch")

-- Occupancy normalization handles an empty unit without a zero divisor,
-- and retains the full consecutive-integer range of binary64.
#eval show IO Unit from do
  unless decodeFloat (momentOccupancyDivisor 0) == some 1 &&
      decodeFloat (momentOccupancyDivisor (2^53-1)) == some (2^53-1) &&
      decodeFloat (momentOccupancyDivisor (2^53)) == some (2^53) do
    throw (IO.userError "occupancy divisor conversion mismatch")

-- The ideal alias checker permits commuted products and reordered sums, but
-- rejects a different coordinate, scale, or missing physical index.
#eval show IO Unit from do
  let logical : MomentCoordinate (Fin 3) := .add (.term ⟨2,[0,1]⟩) (.term ⟨1,[1,2]⟩)
  let encoded : MomentCoordinate (Fin 3) :=
    .scale (.add (.term ⟨1,[2,1]⟩) (.term ⟨2,[1,0]⟩)) 0.75
  let physical : Array (MomentCoordinate (Fin 3)) := #[.term ⟨1,[0,0]⟩,encoded]
  let some view := certifyMomentAlias? physical logical 1 (4/3)
    | throw (IO.userError "valid scaled moment alias rejected")
  unless view.index.val == 1 && view.ratio == 4/3 &&
      (certifyMomentAlias? physical logical 0 (4/3)).isNone &&
      (certifyMomentAlias? physical logical 1 1).isNone &&
      (certifyMomentAlias? physical logical 2 (4/3)).isNone do
    throw (IO.userError "unchecked moment alias accepted")

-- A coupled encoding needs two coordinates to reconstruct either mode.
-- The proof checker collects equal monomials and cancels signed terms.
#eval show IO Unit from do
  let w : MomentCoordinate (Fin 2) := .term ⟨1,[0]⟩
  let b : MomentCoordinate (Fin 2) := .term ⟨1,[1]⟩
  let s : Float := 0.8660254037844386
  let some a := decodeFloat s | throw (IO.userError "invalid coupled scale")
  let encoded : Array (MomentCoordinate (Fin 2)) :=
    #[.scale (.add w b) s,.scale (.add w (.term ⟨-1,[1]⟩)) 0.5]
  let c := 1/(2*a)
  unless (certifyMomentLinearView? encoded w [(0,c),(1,1)]).isSome &&
      (certifyMomentLinearView? encoded b [(0,c),(1,-1)]).isSome &&
      (certifyMomentLinearView? encoded (.add w b) [(0,1/a)]).isSome &&
      (certifyMomentLinearView? encoded b [(0,c),(1,1)]).isNone &&
      (certifyMomentLinearView? encoded w [(0,c),(2,1)]).isNone do
    throw (IO.userError "invalid sparse coupled view check")

-- One person creates new inner buckets in two occupied outer groups.
-- The old sibling buckets retain their sums, but not their denominators.
#eval show IO Unit from do
  let x (q : Rat) : Fin 1 → Rat := fun _ => q
  let first := [(0,x 1),(0,x 1),(1,x 0)]
  let second := [(0,x (-1)),(1,x 1)]
  let added := [(0,x (-1)),(1,x 1),(1,x 1)]
  let keys := [0,1,2]
  let before := momentGroupedByPrivacyUnit keys [first,second] 0
  let after := momentGroupedByPrivacyUnit keys [first,second,added] 0
  unless before == 13/6 && after == 11/4 && after-before == 7/12 &&
      momentGroupedGram ([x (-1),x 1,x 1] :: [[x (-1)]]) 0 == 1/2 &&
      momentGroupedGram ([] : List (List (Fin 1 → Rat))) 0 == 0 &&
      momentGroupedGram [[x 1,x 1]] 0 == 2 do
    throw (IO.userError "normalized inner-bucket Gram mismatch")

-- Both factors may have preprocessing error. A one-sided product
-- certificate would miss the additional error of the second factor.
#eval show IO Unit from do
  let t : MomentCoordinate (Fin 2) := .term ⟨1,[0,1]⟩
  let input (i : Fin 2) : MomentBounds :=
    if i.val == 0 then ⟨2,5/2,1/2⟩ else ⟨3,7/2,1/2⟩
  let some b := t.boundsFor? input
    | throw (IO.userError "approximate product certificate rejected")
  let x (i : Fin 2) : Float := if i.val == 0 then 2.5 else 3.5
  let some q := decodeFloat (t.eval x)
    | throw (IO.userError "approximate product not finite")
  unless q == 35/4 && b.ideal == 6 && decide (|q-6| ≤ b.error ∧ b.error < 3) do
    throw (IO.userError "approximate product error accounting mismatch")

-- Center only occupied slots. Zero is a genuine observation and the
-- mean is shared by all occupied slots of a column.
#eval show IO Unit from do
  let slots : List (Option Float) := [some 0,none,some 6,some 3]
  let centered := torchCenterSlots (fun (x : Float) (_ : Fin 1) => x) slots
  unless centered == [some #[-3.0],none,some #[3.0],some #[0.0]] do
    throw (IO.userError "occupied tensor centering mismatch")
