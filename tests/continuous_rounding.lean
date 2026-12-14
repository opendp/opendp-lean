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

-- The first refinement straddles the shell boundary. A second round
-- must distinguish its two sides without consuming the sentinel.
#eval show IO Unit from do
  let p := UniformPrefix.empty
  let zs : List LazyDeviate := [⟨false,(0,p)⟩,⟨true,(0,p)⟩]
  let below : List LazyDeviate := [⟨false,(0,(p.append 127).append 0)⟩,
    ⟨true,(0,(p.append 128).append 0)⟩]
  let above : List LazyDeviate := [⟨false,(0,(p.append 127).append 255)⟩,
    ⟨true,(0,(p.append 128).append 255)⟩]
  let shell := continuousShell 2 2 1 zs
  unless decide (shell.logical [127,128] = none) &&
      decide (shell.logical [127,128,0,0,42] = some ((0,below),[42])) &&
      decide (shell.logical [127,128,255,255,42] = some ((1,above),[42])) do
    throw (IO.userError "continuous L1 shell boundary or entropy mismatch")
