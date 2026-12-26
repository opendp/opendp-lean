module

public import OpenDP.Measurements.MomentModelFit

@[expose] public section

/-!
# Estimators from released moments

Each estimator reads sums of products of
one equation from a release (`MomentEquation.read?`) and computes its state in
floating point. It is postprocessing of the release: no estimator adds a
statistic, a bound or a proof obligation. The equation's terms are the
features; class estimators append a factor's indicators (and, for the
per-class second moments, the products of the features with them), and
estimators of several outputs read the products of the responses.

The linear algebra is plain binary64 on symmetric matrices, with the Jacobi
eigensolver of `symmetricSpectrum?`.
-/

namespace OpenDP

set_option warningAsError true

/-! ## Moments of an equation -/

/-- The first and second moments of some terms of an equation: the mass,
    the means and the covariance (divided by the mass, as the maximum
    likelihood estimate). `rd` reads the product of two endpoints. -/
structure MomentMoments where
  mass : Float
  mean : Array Float
  covariance : FloatMatrix

def momentRd (rd : MomentModelTerm → MomentModelTerm → Option Rat) (a b : MomentModelTerm) : Option Rat :=
  (rd a b).orElse fun _ => rd b a

def momentMomentsOf? (rd : MomentModelTerm → MomentModelTerm → Option Rat) (xs : List MomentModelTerm)
    (diagonal : Bool := false) : Option MomentMoments := do
  let f ← momentFeatureSummary? (momentRd rd) xs diagonal
  let n ← f.mass
  if n ≤ 0 then none
  let sums ← f.featureSums
  let squares ← f.featureSquares
  -- with `diagonal`, only the squares are read and the covariance is diagonal
  let second := f.featureGram.getD (squares.mapIdx fun i q =>
    sums.mapIdx fun j sj => if i == j then q else sums[i]! * sj / n)
  let cov := second.mapIdx fun i row => row.mapIdx fun j s => momentDecodeRat ((s - sums[i]! * sums[j]! / n) / n)
  return ⟨momentDecodeRat n,sums.map fun s => momentDecodeRat (s / n),cov⟩

/-! ## Scaler and principal components

These read the summary exactly and floor the mass at one. -/

/-- The scaler of the features: means, variances and scales (the standard
    deviation, or 1 where it is 0), over the mass floored at one. -/
structure MomentScalerState where
  mean : Array Float
  variance : Array Float
  scale : Array Float

def FitSummary.scaler? (s : FitSummary) : Option MomentScalerState := do
  let m := max 1 (← s.mass)
  let sums ← s.featureSums
  let squares ← s.featureSquares
  let mu := sums.map (· / m)
  let mean ← mu.mapM ratToFloat?
  let variance ← (squares.zipWith (fun q μ => max 0 (q/m-μ^2)) mu).mapM ratToFloat?
  let scale := variance.map fun v => if v == 0 then 1 else v.sqrt
  if scale.all (fun x => x.isFinite && x > 0) then some ⟨mean,variance,scale⟩ else none

/-- Principal components: the mean, the directions and their variances. -/
structure MomentPca where
  mean : Array Float
  components : Array (Array Float)
  variances : Array Float

/-- The top `k` principal components of the features: the mean, the
    directions and their variances, over the mass floored at one. -/
def FitSummary.pca? (s : FitSummary) (k : Nat) : Option MomentPca := do
  let m := max 1 (← s.mass)
  let sums ← s.featureSums
  let q ← s.featureGram
  let scatter := linearCenteredGram (q.mapIdx fun i row => row.mapIdx fun j qij => (qij+(q[j]!)[i]!)/2) sums m
  let spectrum ← symmetricSpectrum? scatter
  let chosen := spectrum.extract 0 k
  let mean ← (sums.map (· / m)).mapM ratToFloat?
  let variances ← chosen.mapM (fun pair => ratToFloat? (max 0 pair.value / max 1 (m-1)))
  return ⟨mean,chosen.map Eigenpair.direction,variances⟩

namespace MomentEquation

variable (e : MomentEquation)

def fitScaler? (Q : MomentReads) : Option MomentScalerState := do
  (← e.features? Q).scaler?

def fitPca? (Q : MomentReads) (k : Nat) : Option MomentPca := do
  (← e.features? Q).pca? k

end MomentEquation

/-! ## Covariance -/

/-- The empirical covariance, shrunk toward μ·I with μ its mean eigenvalue
    (scikit-learn's `ShrunkCovariance`; shrinkage 0 is `EmpiricalCovariance`),
    and its pseudo-inverse. -/
def momentShrunkCovariance? (m : MomentMoments) (shrinkage : Float) : Option (FloatMatrix × FloatMatrix) := do
  let p := m.covariance.size
  if p == 0 then none
  let mu := ((Array.range p).foldl (fun t i => t + (m.covariance[i]!)[i]!) 0) / p.toFloat
  let c := m.covariance.mapIdx fun i row => row.mapIdx fun j x =>
    (1 - shrinkage) * x + (if i == j then shrinkage * mu else 0)
  return (c,← pinv? c)

/-- The graphical lasso by block coordinate descent (scikit-learn's `cd`
    mode): the covariance W and precision Θ maximizing
    log det Θ − tr(SΘ) − α Σ_{i≠j} |Θ_ij|. -/
def momentGraphicalLasso? (S : FloatMatrix) (alpha : Float) (iterations : Nat := 100) (tol : Float := 1e-10) :
    Option (FloatMatrix × FloatMatrix) := do
  let p := S.size
  if p == 0 then none
  -- scikit-learn starts from the empirical covariance with off-diagonals
  -- shrunk by 0.95
  let mut W := S.mapIdx fun i row => row.mapIdx fun j x => if i == j then x else 0.95 * x
  let mut Theta ← pinv? W
  for _ in [0:iterations] do
    let mut change : Float := 0
    for idx in [0:p] do
      let others := (List.range p).filter (· != idx) |>.toArray
      let sub := others.map fun a => others.map fun b => (W[a]!)[b]!
      let row := others.map fun a => (S[idx]!)[a]!
      let start := others.map fun a => -((Theta[a]!)[idx]! / ((Theta[idx]!)[idx]! + 1000 * 2.2e-16))
      -- the l1-penalized Gram problem min ½ βᵀQβ − qᵀβ + α‖β‖₁
      let coefs := coordinateDescent sub row (others.map fun _ => alpha) 0 start 1000 1e-12
      let w := matVec sub coefs
      let diag := (W[idx]!)[idx]! - vecDot (others.map fun a => (W[a]!)[idx]!) coefs
      if diag ≤ 0 then none
      let th := 1 / diag
      Theta := Theta.set! idx (Theta[idx]!.set! idx th)
      for (a,k) in others.zipIdx do
        Theta := Theta.set! a (Theta[a]!.set! idx (-th * coefs[k]!))
        Theta := Theta.set! idx (Theta[idx]!.set! a (-th * coefs[k]!))
        change := max change ((W[idx]!)[a]! - w[k]!).abs
        W := W.set! idx (W[idx]!.set! a w[k]!)
        W := W.set! a (W[a]!.set! idx w[k]!)
    if change ≤ tol then break
  if !(W.all (·.all Float.isFinite)) || !(Theta.all (·.all Float.isFinite)) then none
  return (W,Theta)

/-! ## Factor analysis -/

/-- Factor analysis by the SVD iteration of scikit-learn's
    `FactorAnalysis(svd_method="lapack")`, on the covariance: each step takes
    the top eigenpairs of Ψ^{-1/2} C Ψ^{-1/2}. Returns the components (rows)
    and the noise variances. -/
def momentFactorAnalysis? (m : MomentMoments) (k : Nat) (iterations : Nat := 1000) (tol : Float := 1e-2) :
    Option (FloatMatrix × Array Float) := do
  let C := m.covariance
  let p := C.size
  if p == 0 || k == 0 || k > p then none
  let variance := (Array.range p).map fun i => (C[i]!)[i]!
  let small : Float := 1e-12
  let llconst := p.toFloat * Float.log (2 * 3.141592653589793) + k.toFloat
  let mut psi := Array.replicate p (1 : Float)
  let mut old : Float := -1e308
  let mut W : FloatMatrix := #[]
  for _ in [0:iterations] do
    let root := psi.map fun x => x.sqrt + small
    let M := C.mapIdx fun i row => row.mapIdx fun j x => x / (root[i]! * root[j]!)
    let (values,vectors) ← floatEigen? M
    let s := values.extract 0 k
    let unexplained := ((Array.range p).foldl (fun t i => t + (M[i]!)[i]!) 0) - s.foldl (· + ·) 0
    W := (vectors.extract 0 k).zipWith (fun v lam => v.mapIdx fun j x => (max (lam - 1) 0).sqrt * x * root[j]!) s
    let ll := -(m.mass / 2) * (llconst + (s.map fun x => Float.log (max x small)).foldl (· + ·) 0 +
      unexplained + (psi.map Float.log).foldl (· + ·) 0)
    if ll - old < tol then break
    old := ll
    psi := (Array.range p).map fun j => max (variance[j]! - W.foldl (fun t row => t + row[j]! * row[j]!) 0) small
  return (W,psi)

/-! ## Classes -/

/-- Linear discriminant analysis (scikit-learn's `LinearDiscriminantAnalysis`
    with the `lsqr` solver) from the moments of each class: the pooled
    within-class covariance Σ (the class covariances weighted by the class
    shares), the coefficients Σ⁻¹μ_k and intercepts −½ μ_kᵀΣ⁻¹μ_k + log π_k. -/
def momentLda? (classes : Array MomentMoments) : Option (FloatMatrix × FloatMatrix × Array Float) := do
  let n := classes.foldl (fun t c => t + c.mass) 0
  let p ← classes[0]?.map (·.mean.size)
  if n ≤ 0 then none
  let zero := (Array.range p).map fun _ => Array.replicate p (0 : Float)
  let Sw := classes.foldl (fun acc c => matAdd acc (matScale (c.mass / n) c.covariance)) zero
  let P ← pinv? Sw
  let coef := classes.map fun c => matVec P c.mean
  let intercept := (classes.zip coef).map fun (c,b) => -(vecDot c.mean b) / 2 + Float.log (c.mass / n)
  return (Sw,coef,intercept)

/-- The class shares n_k / n. -/
def momentPriors (classes : Array MomentMoments) : Array Float :=
  let n := classes.foldl (fun t c => t + c.mass) 0
  classes.map (·.mass / n)

/-- Quadratic discriminant analysis (scikit-learn's
    `QuadraticDiscriminantAnalysis`): each class's covariance with the
    unbiased divisor n_k − 1. -/
def momentQdaCovariances? (classes : Array MomentMoments) : Option (Array FloatMatrix) :=
  classes.mapM fun c => if c.mass ≤ 1 then none else some (matScale (c.mass / (c.mass - 1)) c.covariance)

/-- Gaussian naive Bayes (scikit-learn's `GaussianNB`): each class's
    variances, plus `smoothing` times the largest variance of the pooled
    data `total`. -/
def momentNaiveBayes (classes : Array MomentMoments) (total : MomentMoments) (smoothing : Float) :
    Array (Array Float) :=
  let p := total.mean.size
  let largest := (Array.range p).foldl (fun m i => max m (total.covariance[i]!)[i]!) 0
  classes.map fun c => (Array.range p).map fun i => (c.covariance[i]!)[i]! + smoothing * largest

/-! ## Several outputs -/

/-- Centered cross moments of features X and outputs Y (divided by the mass):
    Cxx, Cxy, Cyy, and the means. -/
structure MomentBlocks where
  mass : Float
  xMean : Array Float
  yMean : Array Float
  xx : FloatMatrix
  xy : FloatMatrix
  yy : FloatMatrix

/-- The blocks of features `xs` and outputs `ys` from the reads `rd`
    (the products of two outputs included). -/
def momentBlocksOf? (rd : MomentModelTerm → MomentModelTerm → Option Rat) (xs ys : List MomentModelTerm) :
    Option MomentBlocks := do
  let m ← momentMomentsOf? rd (xs ++ ys)
  let p := xs.length
  let all := m.covariance
  return { mass := m.mass, xMean := m.mean.extract 0 p, yMean := m.mean.extract p m.mean.size
           xx := (all.extract 0 p).map (·.extract 0 p), xy := (all.extract 0 p).map (·.extract p all.size)
           yy := (all.extract p all.size).map (·.extract p all.size) }

/-- Canonical correlation analysis: the top `k` pairs of directions
    maximizing corr(Xa, Yb), from the eigenpairs of
    Cxx^{-1/2} Cxy Cyy^{-1} Cyx Cxx^{-1/2}. Returns the x weights and y
    weights (one row per component, each with unit variance) and the
    correlations. -/
def momentCca? (b : MomentBlocks) (k : Nat) : Option (FloatMatrix × FloatMatrix × Array Float) := do
  let rx ← invSqrt? b.xx
  let iy ← pinv? b.yy
  let K := matMul (matMul rx b.xy) (matMul iy (matT (matMul rx b.xy)))
  let (values,vectors) ← floatEigen? K
  if k > values.size then none
  let xs := (vectors.extract 0 k).map fun u => matVec rx u
  let corr := (values.extract 0 k).map fun v => (max v 0).sqrt
  let ys := (xs.zip corr).map fun (a,_) =>
    let v := matVec iy (matVec (matT b.xy) a)
    let norm := (vecDot v (matVec b.yy v)).sqrt
    if norm > 0 then v.map (· / norm) else v.map fun _ => 0
  return (xs,ys,corr)

/-- Partial least squares regression (PLS2, scikit-learn's `PLSRegression`
    with `scale=False`) on the moments: each component's weight is the top
    left singular vector of the deflated cross moment, and the features are
    deflated by their loadings. Returns the coefficients (one row per
    output) and the intercepts. -/
def momentPls? (b : MomentBlocks) (k : Nat) : Option (FloatMatrix × Array Float) := do
  let p := b.xx.size
  if k == 0 || k > p then none
  let mut M := b.xx
  let mut C := b.xy
  let mut ws : FloatMatrix := #[]
  let mut ps : FloatMatrix := #[]
  let mut qs : FloatMatrix := #[]
  for _ in [0:k] do
    let (_,vectors) ← floatEigen? (matMul C (matT C))
    let w ← vectors[0]?
    let tt := vecDot w (matVec M w)
    if tt ≤ 0 then none
    let pl := (matVec M w).map (· / tt)
    let ql := (matVec (matT C) w).map (· / tt)
    -- X ← X (I − w pᵀ): M ← (I − p wᵀ) M (I − w pᵀ), C ← (I − p wᵀ) C
    let D := (Array.range p).map fun i => (Array.range p).map fun j => (if i == j then (1 : Float) else 0) - pl[i]! * w[j]!
    M := matMul (matMul D M) (matT D)
    C := matMul D C
    ws := ws.push w
    ps := ps.push pl
    qs := qs.push ql
  -- rotations R = W (PᵀW)⁻¹; coefficients B = R Qᵀ (features × outputs)
  let PW := matMul ps (matT ws)
  let inv ← momentPinvGeneral? PW
  let R := matMul (matT ws) inv
  let B := matMul R qs
  let coef := matT B
  let intercept := coef.zipWith (fun row muy => muy - vecDot row b.xMean) b.yMean
  return (coef,intercept)
where
  /-- The inverse of a small square matrix through its normal equations. -/
  momentPinvGeneral? (a : FloatMatrix) : Option FloatMatrix := do
    let ata ← pinv? (matMul (matT a) a)
    return matMul ata (matT a)

/-- Reduced-rank regression: least squares B = Cxx⁻¹Cxy restricted to the
    top `r` directions of the fitted outputs' covariance BᵀCxxB. Returns
    the coefficients (one row per output) and intercepts. -/
def momentReducedRank? (b : MomentBlocks) (r : Nat) : Option (FloatMatrix × Array Float) := do
  let ix ← pinv? b.xx
  let B := matMul ix b.xy
  let (values,vectors) ← floatEigen? (matMul (matT B) (matMul b.xx B))
  if r == 0 || r > values.size then none
  let V := vectors.extract 0 r
  let Br := matMul B (matMul (matT V) V)
  let coef := matT Br
  let intercept := coef.zipWith (fun row muy => muy - vecDot row b.xMean) b.yMean
  return (coef,intercept)

/-- The multi-task elastic net (scikit-learn's `MultiTaskElasticNet`; ratio 1
    is `MultiTaskLasso`): (1/2n)‖Y − XW‖² + αρ Σ_j ‖W_j‖₂ + ½α(1−ρ)‖W‖², by
    block coordinate descent on the centered moments. Returns the
    coefficients (one row per output) and intercepts. -/
def momentMultiTask? (b : MomentBlocks) (alpha rho : Float) (iterations : Nat := 10000) (tol : Float := 1e-12) :
    Option (FloatMatrix × Array Float) := do
  let p := b.xx.size
  let q := b.yMean.size
  let mut W : FloatMatrix := (Array.range p).map fun _ => Array.replicate q (0 : Float)
  for _ in [0:iterations] do
    let mut change : Float := 0
    for j in [0:p] do
      let r := (Array.range q).map fun t =>
        (b.xy[j]!)[t]! - (Array.range p).foldl (fun s k => if k == j then s else s + (b.xx[j]!)[k]! * (W[k]!)[t]!) 0
      let norm := (vecDot r r).sqrt
      let shrink := if norm > alpha * rho then 1 - alpha * rho / norm else 0
      let next := r.map fun x => shrink * x / ((b.xx[j]!)[j]! + alpha * (1 - rho))
      change := max change ((next.zip W[j]!).foldl (fun m (x,y) => max m (x - y).abs) 0)
      W := W.set! j next
    if change ≤ tol then break
  let coef := matT W
  let intercept := coef.zipWith (fun row muy => muy - vecDot row b.xMean) b.yMean
  if !(coef.all (·.all Float.isFinite)) then none
  return (coef,intercept)

end OpenDP
