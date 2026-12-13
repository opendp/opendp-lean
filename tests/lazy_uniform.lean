import OpenDP.Samplers.LazyExponential

open OpenDP.Compact.Sampler

#eval show IO Unit from do
  let p := UniformPrefix.empty
  let u := p.append 1
  let x := p.append 128
  unless (lazyTrial 2 true u x).logical [42] == some ((true,(u,x)),[42]) do
    throw (IO.userError "decided comparison consumed entropy")
  unless (lazyTrial 1 false p p).logical [1,128,42] ==
      some ((true,(u,x)),[42]) do
    throw (IO.userError "comparison did not preserve revealed digits")
  unless (lazyTrial 1 false p p).logical [1] == none do
    throw (IO.userError "comparison completed with insufficient entropy")

-- Use exactly one comparison (failure) and two comparisons
-- (success then failure). The latter must retain the first x digit.
#eval show IO Unit from do
  let p := UniformPrefix.empty
  unless (lazyExpCoin false p).logical [200,64,42] ==
      some ((true,p.append 64),[42]) do
    throw (IO.userError "lazy exponential failure parity")
  unless (lazyExpCoin true p).logical [16,128,200,0,42] ==
      some ((false,(p.append 128).append 0),[42]) do
    throw (IO.userError "quadratic exponential coin lost its latent prefix")
