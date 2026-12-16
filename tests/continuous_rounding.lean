import OpenDP.Samplers.Affine
import OpenDP.Samplers.StaircaseContinuousL1

open OpenDP.Compact.Sampler OpenDP.Numerics

#eval show IO Unit from do
  let midpoint : Rat := 1 + 1/(2^53)
  unless (roundRelease release64 midpoint).toNatBits == 4607182418800017408 do
    throw (IO.userError "nearest-even midpoint")
  unless (roundRelease release64 (maxFiniteRat release64*2)) == roundRelease release64 (maxFiniteRat release64) do
    throw (IO.userError "positive saturation")
  unless (roundRelease release64 (-1/(2^1076))).toNatBits == 0 do
    throw (IO.userError "negative underflow must canonicalize zero")
  let p := UniformPrefix.empty
  let scale : Rat := 1/(2^52)
  unless (affinePrefix release64 1 scale p).logical [16,42] ==
      some ((roundRelease release64 1,p.append 16),[42]) do
    throw (IO.userError "affine refinement consumed the wrong entropy")
  unless (affinePrefix release64 1 scale p).logical [] == none do
    throw (IO.userError "unresolved interval completed without entropy")

#eval show IO Unit from do
  let midpoint : Rat := 1 + 1/(2^24)
  unless (roundRelease release32 midpoint).toNatBits == 0x3f800000 &&
      (roundRelease release32 (midpoint + 1/(2^55))).toNatBits == 0x3f800001 &&
      (roundRelease release32 (midpoint - 1/(2^55))).toNatBits == 0x3f800000 do
    throw (IO.userError "binary32 direct rounding at a midpoint")
  let p := UniformPrefix.empty
  unless (affinePrefix release32 midpoint (1/(2^55)) p).logical [16,42] ==
      some ((roundRelease release32 (midpoint+1/(2^55)),p.append 16),[42]) do
    throw (IO.userError "binary32 affine refinement must not double-round")

-- The first joint refinement straddles a rounding midpoint in the
-- second spacing. Refine both prefixes, without consuming the sentinel.
#eval show IO Unit from do
  let p := UniformPrefix.empty
  let scale : Rat := 1/(2^52)
  let sampler := simplexRoundRetained release64 scale [(1,false),(1,false)] [p,p]
  let below := [(p.append 64).append 255,(p.append 192).append 0]
  let above := [(p.append 64).append 0,(p.append 192).append 255]
  let one := roundRelease release64 1
  let next := roundRelease release64 (1+scale)
  unless decide (sampler.logical [64,192] = none) &&
      decide (sampler.logical [64,192,255,0,42] = some (([one,one],below),[42])) &&
      decide (sampler.logical [64,192,0,255,42] = some (([one,next],above),[42])) do
    throw (IO.userError "joint simplex rounding or entropy mismatch")

#guard simplexSpacingsFast [⟨1,⟨192,by decide⟩⟩,⟨1,⟨64,by decide⟩⟩] =
  [(1/4,65/256),(127/256,129/256)]
