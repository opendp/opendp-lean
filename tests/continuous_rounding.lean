import OpenDP.Samplers.Affine

open OpenDP.Compact.Sampler OpenDP.Numerics

#eval show IO Unit from do
  let midpoint : Rat := 1 + 1/(2^53)
  unless (roundRelease midpoint).toNatBits == 4607182418800017408 do
    throw (IO.userError "nearest-even midpoint")
  unless (roundRelease (maxFiniteRat*2)) == roundRelease maxFiniteRat do
    throw (IO.userError "positive saturation")
  unless (roundRelease (-1/(2^1076))).toNatBits == 0 do
    throw (IO.userError "negative underflow must canonicalize zero")
  let p := UniformPrefix.empty
  let scale : Rat := 1/(2^52)
  unless (affinePrefix 1 scale p).logical [16,42] ==
      some ((roundRelease 1,p.append 16),[42]) do
    throw (IO.userError "affine refinement consumed the wrong entropy")
  unless (affinePrefix 1 scale p).logical [] == none do
    throw (IO.userError "unresolved interval completed without entropy")
