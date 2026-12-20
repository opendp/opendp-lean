module

public import OpenDP.Transformations.MomentDecoder

@[expose] public section

namespace OpenDP

set_option warningAsError true

inductive MomentFitModel
  | scaler
  | ridge (penalty : Rat) (standardized : Bool)
  | pca (components : Nat)
  deriving DecidableEq

def MomentFitModel.valid (p : Nat) : MomentFitModel → Bool
  | .scaler => true
  | .ridge penalty _ => decide (0 < penalty)
  | .pca k => decide (0 < k ∧ k ≤ p)

def MomentFitModel.needsGram : MomentFitModel → Bool
  | .scaler => false
  | _ => true

def MomentFitModel.needsResponse : MomentFitModel → Bool
  | .ridge .. => true
  | _ => false

def MomentFitModel.needsScaler : MomentFitModel → Bool
  | .scaler | .ridge _ true => true
  | _ => false

def MomentFitModel.needsRawSpectrum : MomentFitModel → Bool
  | .pca _ | .ridge _ false => true
  | _ => false

/-- Decoded statistics. A missing Gram is permitted for a diagonal-only
    workload. The effective mass is formed from a public or released count. -/
structure MomentFitStatistics where
  count : Rat
  sum : Array Rat
  diagonal : Array Rat
  gram : Option (Array (Array Rat))
  response : Option (Rat × Array Rat)

def MomentFitStatistics.mass (s : MomentFitStatistics) : Rat := max 1 s.count

def MomentFitStatistics.mean (s : MomentFitStatistics) : Array Rat :=
  s.sum.map (· / s.mass)

structure MomentScalerState where
  mean : Array Float
  variance : Array Float
  scale : Array Float

inductive MomentFitState
  | scaler (state : MomentScalerState)
  | ridge (intercept : Float) (coefficients : Array Float)
  | pca (mean : Array Float) (components : Array (Array Float)) (variances : Array Float)

def fitRound? (q : Rat) : Option Float := (momentDecodeWithError? q).map Subtype.val

def fitScaler? (s : MomentFitStatistics) : Option MomentScalerState := do
  let mean ← s.mean.mapM fitRound?
  let variance ← (s.diagonal.zipWith (fun q μ => max 0 (q/s.mass-μ^2)) s.mean).mapM fitRound?
  let scale := variance.map fun v => if v == 0 then 1 else v.sqrt
  if scale.all (fun x => x.isFinite && x > 0) then some ⟨mean,variance,scale⟩ else none

def fitMatrixSet {A : Type} (a : Array (Array A)) (i j : Nat) (x : A) : Array (Array A) :=
  a.modify i (·.set! j x)

/-- Standardization uses the released scaler's actual binary64 center and
    scale. These block formulas are AᵀGA and AᵀB with G₀₀ = effective mass. -/
def fitStandardize? (s : MomentFitStatistics) (mu scale : Array Rat) :
    Option MomentFitStatistics := do
  let q ← s.gram
  if scale.any (· ≤ 0) then none else
  let m := s.mass
  let sums := s.sum.mapIdx fun i si => (si-m*mu[i]!)/scale[i]!
  let gram := q.mapIdx fun i row => row.mapIdx fun j qij =>
    (qij-mu[i]!*s.sum[j]!-mu[j]!*s.sum[i]!+m*mu[i]!*mu[j]!)/(scale[i]!*scale[j]!)
  let response := s.response.map fun (t,c) =>
    (t,c.mapIdx fun i ci => (ci-t*mu[i]!)/scale[i]!)
  return ⟨m,sums,gram.mapIdx (fun i row => row[i]!),some gram,response⟩

def MomentFitStatistics.scatter? (s : MomentFitStatistics) : Option (Array (Array Rat)) := do
  let q ← s.gram
  return q.mapIdx fun i row => row.mapIdx fun j qij =>
    (qij+(q[j]!)[i]!)/2-s.sum[i]!*s.sum[j]!/s.mass

/-- A cyclic Jacobi rotation on a scaled symmetric matrix. Eigenvectors
    are the columns of v. The bounded matrix scaling also bounds the
    rotation arithmetic independently of the original released range. -/
def fitJacobiRotate (a v : Array (Array Float)) (i j : Nat) :
    Array (Array Float) × Array (Array Float) := Id.run do
  let aij := (a[i]!)[j]!
  let aii := (a[i]!)[i]!
  let ajj := (a[j]!)[j]!
  let delta := ajj-aii
  -- Rescale before squaring or halving. The pivot is nonzero, and at
  -- least one of the rescaled terms has magnitude at least 1/2.
  let pivotScale := max delta.abs aij.abs
  let d := (delta/pivotScale)/2
  let b := aij/pivotScale
  let t := (if delta < 0 then -b else b)/(d.abs+(d*d+b*b).sqrt)
  let c := 1/(1+t*t).sqrt
  let s := t*c
  let mut result := a
  for k in [:a.size] do
    if k != i && k != j then
      let aki := (a[k]!)[i]!
      let akj := (a[k]!)[j]!
      let bi := c*aki-s*akj
      let bj := s*aki+c*akj
      result := fitMatrixSet (fitMatrixSet result k i bi) i k bi
      result := fitMatrixSet (fitMatrixSet result k j bj) j k bj
  result := fitMatrixSet (fitMatrixSet result i i (aii-t*aij)) j j (ajj+t*aij)
  result := fitMatrixSet (fitMatrixSet result i j 0) j i 0
  let vectors := v.map fun row =>
    let vi := row[i]!
    let vj := row[j]!
    (row.set! i (c*vi-s*vj)).set! j (s*vi+c*vj)
  return (result,vectors)

structure MomentFitEigenpair where
  value : Rat
  direction : Array Float

/-- Centering is exact on the decoded statistics. The eigensolver itself
    is numerical postprocessing and returns failure on nonconvergence. -/
def fitSymmetricSpectrum? (scatter : Array (Array Rat)) : Option (Array MomentFitEigenpair) := do
  let p := scatter.size
  let magnitude := scatter.foldl (fun m row => row.foldl (fun v q => max v |q|) m) 0
  let normalizer := if magnitude = 0 then 1 else magnitude
  let mut a ← scatter.mapM (fun row => row.mapM (fun q => fitRound? (q/normalizer)))
  let mut v := (List.range p).toArray.map fun i =>
    (List.range p).toArray.map (fun j => if i = j then (1 : Float) else 0)
  let tolerance : Float := 1e-14
  let mut converged := false
  for _ in [:64] do
    let mut rotated := false
    for i in [:p] do
      for j in [i+1:p] do
        -- Compare the coupling to the two participating diagonal scales.
        -- Taking square roots separately avoids underflow in their product.
        let localScale := (a[i]!)[i]!.abs.sqrt * (a[j]!)[j]!.abs.sqrt
        if ((a[i]!)[j]!).abs > tolerance * localScale then
          let (nextA,nextV) := fitJacobiRotate a v i j
          a := nextA
          v := nextV
          rotated := true
    if !rotated then
      converged := true
      break
  if !converged || !(a.all (·.all Float.isFinite)) || !(v.all (·.all Float.isFinite)) then none else
  let pairs ← (List.range p).mapM fun i => do
    let q ← decodeFloat (a[i]!)[i]!
    return (⟨q*normalizer,v.map (fun row => row[i]!)⟩ : MomentFitEigenpair)
  return (pairs.mergeSort (fun a b => a.value ≥ b.value)).toArray

def fitSpectrum? (s : MomentFitStatistics) : Option (Array MomentFitEigenpair) :=
  s.scatter?.bind fitSymmetricSpectrum?

def fitDot (a b : Array Rat) : Rat :=
  (a.zipWith (· * ·) b).foldl (· + ·) 0

/-- Spectral PSD repair for ridge, and a minimum-norm positive-eigenspace
    solve for OLS. Right-hand sides and output slopes are response-major. -/
def fitLinearSolve? (spectrum : Array MomentFitEigenpair) (penalty : Rat)
    (rhs : Array (Array Rat)) : Option (Nat × Array (Array Rat)) := do
  let magnitude := spectrum.foldl (fun m pair => max m |pair.value|) 0
  let cutoff := magnitude * (max 1 spectrum.size : Nat) / 2^46
  let rank := spectrum.foldl (fun n pair => if pair.value > cutoff then n+1 else n) 0
  let mut slopes := rhs.map (fun c => Array.replicate c.size (0 : Rat))
  for pair in spectrum do
    if penalty > 0 || pair.value > cutoff then
      let v ← pair.direction.mapM decodeFloat
      let denominator := max 0 pair.value + penalty
      slopes := slopes.zipWith (fun b c =>
        let coefficient := fitDot v c / denominator
        b.zipWith (fun bi vi => bi + coefficient*vi) v) rhs
  return (rank,slopes)

def fitRidge? (s : MomentFitStatistics) (penalty : Rat) (spectrum : Array MomentFitEigenpair) :
    Option (Rat × Array Rat) := do
  let (t,c) ← s.response
  let mu := s.mean
  let rhs := c.zipWith (fun ci μ => ci-μ*t) mu
  let (_,slopes) ← fitLinearSolve? spectrum penalty #[rhs]
  let beta ← slopes[0]?
  return (t/s.mass-fitDot mu beta,beta)

def fitRidgeState? (intercept : Rat) (beta : Array Rat) : Option MomentFitState := do
  return .ridge (← fitRound? intercept) (← beta.mapM fitRound?)

def fitPca? (s : MomentFitStatistics) (k : Nat) (spectrum : Array MomentFitEigenpair) :
    Option MomentFitState := do
  let chosen := spectrum.extract 0 k
  let mean ← s.mean.mapM fitRound?
  let variances ← chosen.mapM (fun pair => fitRound? (max 0 pair.value / max 1 (s.mass-1)))
  return .pca mean (chosen.map MomentFitEigenpair.direction) variances

/-- Share numerical preparation without making one unavailable estimator
    invalidate consumers that do not depend on it. -/
def fitMomentStates (s : MomentFitStatistics) (models : List MomentFitModel)
    : List (Option MomentFitState) × Option (Array MomentFitEigenpair) := Id.run do
  let scaler := if models.any MomentFitModel.needsScaler then fitScaler? s else none
  let spectrum := if models.any MomentFitModel.needsRawSpectrum then fitSpectrum? s else none
  let standardized := if models.any (fun | .ridge _ true => true | _ => false) then do
    let state ← scaler
    let mu ← state.mean.mapM decodeFloat
    let scale ← state.scale.mapM decodeFloat
    let z ← fitStandardize? s mu scale
    some (z, ← fitSpectrum? z, mu, scale)
  else none
  let states := models.map fun
    | .scaler => scaler.map MomentFitState.scaler
    | .ridge penalty false => do
      let (a,b) ← fitRidge? s penalty (← spectrum)
      fitRidgeState? a b
    | .ridge penalty true => do
      let (z,e,mu,scale) ← standardized
      let (a,b) ← fitRidge? z penalty e
      let beta := b.zipWith (· / ·) scale
      fitRidgeState? (a-fitDot mu beta) beta
    | .pca k => do fitPca? s k (← spectrum)
  return (states,spectrum)

def fitMomentStates? (s : MomentFitStatistics) (models : List MomentFitModel) :
    Option (List MomentFitState) :=
  (fitMomentStates s models).1.mapM id

def MomentFitState.apply? (state : MomentFitState) (x : Array Rat) : Option (Array Float) := do
  match state with
  | .scaler state =>
    if x.size != state.mean.size || x.size != state.scale.size then none else
    let mean ← state.mean.mapM decodeFloat
    let scale ← state.scale.mapM decodeFloat
    if scale.any (· ≤ 0) then none else
    ((x.zipWith (· - ·) mean).zipWith (· / ·) scale).mapM fitRound?
  | .ridge a b =>
    if x.size != b.size then none else
    let intercept ← decodeFloat a
    let coeff ← b.mapM decodeFloat
    return #[← fitRound? (intercept+fitDot x coeff)]
  | .pca m vs _ =>
    if x.size != m.size || vs.any (·.size != x.size) then none else
    let mean ← m.mapM decodeFloat
    let z := x.zipWith (· - ·) mean
    vs.mapM fun v => do fitRound? (fitDot z (← v.mapM decodeFloat))

end OpenDP
