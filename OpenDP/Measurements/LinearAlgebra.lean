module

public import OpenDP.Transformations.MomentFloat

@[expose] public section

/-!
# Linear algebra

The matrix code of the fits and estimators that postprocess released moments:
a cyclic Jacobi eigensolver for symmetric matrices, the spectral solves of
the linear fits (one rank cutoff for all of them), an exact PSD check,
binary64 matrix products and spectral functions (pseudo-inverse, inverse
square root), and cyclic coordinate descent for l1 penalties. Nothing here
adds a statistic or a proof obligation.
-/

namespace OpenDP

set_option warningAsError true

/-! ## Symmetric spectra of exact matrices -/

def ratToFloat? (q : Rat) : Option Float := (momentDecodeWithError? q).map Subtype.val

def matSet {A : Type} (a : Array (Array A)) (i j : Nat) (x : A) : Array (Array A) :=
  a.modify i (·.set! j x)

/-- A cyclic Jacobi rotation on a scaled symmetric matrix. Eigenvectors
    are the columns of v. The bounded matrix scaling also bounds the
    rotation arithmetic independently of the original released range. -/
def jacobiRotate (a v : Array (Array Float)) (i j : Nat) :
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
      result := matSet (matSet result k i bi) i k bi
      result := matSet (matSet result k j bj) j k bj
  result := matSet (matSet result i i (aii-t*aij)) j j (ajj+t*aij)
  result := matSet (matSet result i j 0) j i 0
  let vectors := v.map fun row =>
    let vi := row[i]!
    let vj := row[j]!
    (row.set! i (c*vi-s*vj)).set! j (s*vi+c*vj)
  return (result,vectors)

structure Eigenpair where
  value : Rat
  direction : Array Float

/-- Centering is exact on the decoded statistics. The eigensolver itself
    is numerical postprocessing and returns failure on nonconvergence. -/
def symmetricSpectrum? (scatter : Array (Array Rat)) : Option (Array Eigenpair) := do
  let p := scatter.size
  let magnitude := scatter.foldl (fun m row => row.foldl (fun v q => max v |q|) m) 0
  let normalizer := if magnitude = 0 then 1 else magnitude
  let mut a ← scatter.mapM (fun row => row.mapM (fun q => ratToFloat? (q/normalizer)))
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
          let (nextA,nextV) := jacobiRotate a v i j
          a := nextA
          v := nextV
          rotated := true
    if !rotated then
      converged := true
      break
  if !converged || !(a.all (·.all Float.isFinite)) || !(v.all (·.all Float.isFinite)) then none else
  let pairs ← (List.range p).mapM fun i => do
    let q ← decodeFloat (a[i]!)[i]!
    return (⟨q*normalizer,v.map (fun row => row[i]!)⟩ : Eigenpair)
  return (pairs.mergeSort (fun a b => a.value ≥ b.value)).toArray

def ratDot (a b : Array Rat) : Rat :=
  (a.zipWith (· * ·) b).foldl (· + ·) 0

/-- The rank cutoff of a spectrum: eigenvalues at or below it count as zero. -/
def spectralCutoff (spectrum : Array Eigenpair) : Rat :=
  spectrum.foldl (fun m pair => max m |pair.value|) 0 * (max 1 spectrum.size : Nat) / 2^46

/-- Spectral PSD repair for ridge, and a minimum-norm positive-eigenspace
    solve for OLS. Right-hand sides and output slopes are response-major. -/
def spectralSolve? (spectrum : Array Eigenpair) (penalty : Rat)
    (rhs : Array (Array Rat)) : Option (Nat × Array (Array Rat)) := do
  let cutoff := spectralCutoff spectrum
  let rank := spectrum.foldl (fun n pair => if pair.value > cutoff then n+1 else n) 0
  let mut slopes := rhs.map (fun c => Array.replicate c.size (0 : Rat))
  for pair in spectrum do
    if penalty > 0 || pair.value > cutoff then
      let v ← pair.direction.mapM decodeFloat
      let denominator := max 0 pair.value + penalty
      slopes := slopes.zipWith (fun b c =>
        let coefficient := ratDot v c / denominator
        b.zipWith (fun bi vi => bi + coefficient*vi) v) rhs
  return (rank,slopes)

/-- Require every eigenvalue to exceed the rank cutoff.
    This rejects indefinite and numerically singular systems. -/
def positiveSolve? (matrix rhs : Array (Array Rat)) : Option (Array (Array Rat)) := do
  let spectrum ← symmetricSpectrum? matrix
  let cutoff := spectralCutoff spectrum
  if spectrum.isEmpty || spectrum.any (fun pair => pair.value ≤ cutoff) then none else
  let (rank,solution) ← spectralSolve? spectrum 0 rhs
  if rank != matrix.size then none else some solution

/-- The solve with a quadratic penalty matrix `M` on the scatter given by
    its spectrum: a multiple of the identity is a ridge on the spectrum,
    any other matrix is added to the scatter and solved again. The rank is
    the scatter's. -/
def quadraticSolve? (spectrum : Array Eigenpair) (penalty rhs : Array (Array Rat)) :
    Option (Nat × Array (Array Rat)) := do
  let alpha := penalty[0]?.bind (·[0]?) |>.getD 0
  if (penalty.mapIdx fun i row => row.mapIdx fun j q => q == (if i == j then alpha else 0)).all (·.all id) then
    return ← spectralSolve? spectrum alpha rhs
  let (rank,_) ← spectralSolve? spectrum 0 #[]
  let basis ← spectrum.mapM fun pair => do
    return (max 0 pair.value, ← pair.direction.mapM decodeFloat)
  let system := penalty.mapIdx fun i row => row.mapIdx fun j q =>
    basis.foldl (fun a (value,v) => a + value*v[i]!*v[j]!) q
  let (_,slopes) ← spectralSolve? (← symmetricSpectrum? system) 0 rhs
  return (rank,slopes)

/-- Whether a `p × p` matrix is symmetric and positive semidefinite, checked
    exactly by elimination: a zero pivot in a PSD Schur complement must have
    a zero remaining row. -/
def exactPsd (p : Nat) (a : Array (Array Rat)) : Bool := Id.run do
  if a.size != p || a.any (·.size != p) then return false
  let mut a := a
  for i in [:p] do
    for j in [i+1:p] do
      if (a[i]!)[j]! != (a[j]!)[i]! then return false
  for i in [:p] do
    let pivot := (a[i]!)[i]!
    if pivot < 0 then return false
    if pivot == 0 then
      if (a[i]!.extract (i+1) p).any (· != 0) then return false
    else
      for j in [i+1:p] do
        a := a.modify j fun row => row.mapIdx fun k q =>
          if i < k then q - row[i]! * (a[i]!)[k]! / pivot else q
  return true

/-! ## Matrices -/

abbrev FloatMatrix := Array (Array Float)

def matT (a : FloatMatrix) : FloatMatrix :=
  let m := (a[0]?.map (·.size)).getD 0
  (Array.range m).map fun j => a.map fun row => row[j]!

def matMul (a b : FloatMatrix) : FloatMatrix :=
  let bt := matT b
  a.map fun row => bt.map fun col => (row.zip col).foldl (fun t (x,y) => t + x * y) 0

def matVec (a : FloatMatrix) (v : Array Float) : Array Float :=
  a.map fun row => (row.zip v).foldl (fun t (x,y) => t + x * y) 0

def vecDot (a b : Array Float) : Float := (a.zip b).foldl (fun t (x,y) => t + x * y) 0

def matAdd (a b : FloatMatrix) : FloatMatrix := a.zipWith (fun r s => r.zipWith (· + ·) s) b

def matScale (c : Float) (a : FloatMatrix) : FloatMatrix := a.map (·.map (c * ·))

/-- Eigenpairs of a symmetric float matrix, largest first: values and the
    eigenvectors as rows. -/
def floatEigen? (a : FloatMatrix) : Option (Array Float × FloatMatrix) := do
  let sym := a.mapIdx fun i row => row.mapIdx fun j x => (x + (a[j]!)[i]!) / 2
  let q ← sym.mapM (·.mapM decodeFloat)
  let pairs ← symmetricSpectrum? q
  return (pairs.map fun p => momentDecodeRat p.value, pairs.map (·.direction))

/-- f(A) for a symmetric matrix: Σ f(λ) v vᵀ over the eigenpairs whose
    eigenvalue exceeds a relative cutoff (a pseudo-inverse for f = 1/λ). -/
def spectralMap? (a : FloatMatrix) (f : Float → Float) : Option FloatMatrix := do
  let (values,vectors) ← floatEigen? a
  let top := values.foldl (fun m v => max m v.abs) 0
  let cutoff := top * (max 1 a.size).toFloat * 2.2e-16
  let n := a.size
  let mut out := (Array.range n).map fun _ => Array.replicate n (0 : Float)
  for (lam,v) in values.zip vectors do
    if lam > cutoff then
      let c := f lam
      out := out.mapIdx fun i row => row.mapIdx fun j x => x + c * v[i]! * v[j]!
  return out

def pinv? (a : FloatMatrix) : Option FloatMatrix := spectralMap? a (1 / ·)

def invSqrt? (a : FloatMatrix) : Option FloatMatrix := spectralMap? a (1 / ·.sqrt)


def vecNorm (a : Array Float) : Float := (vecDot a a).sqrt

/-! ## Coordinate descent -/

def softThreshold (z t : Float) : Float :=
  if z > t then z - t else if z < -t then z + t else 0

/-- Search (untrusted): cyclic coordinate descent for
    `½ bᵀGb − cᵀb + Σⱼ l1ⱼ|bⱼ| + (l2/2)‖b‖²` from `start`. A coordinate
    whose curvature `Gⱼⱼ + l2` is not positive is left as it is. Stops when
    a sweep moves no coordinate by more than `tol`, or after `iterations`
    sweeps. -/
def coordinateDescent (G : FloatMatrix) (c l1 : Array Float) (l2 : Float) (start : Array Float)
    (iterations : Nat) (tol : Float) : Array Float := Id.run do
  let p := start.size
  let mut b := start
  for _ in [:iterations] do
    let mut change : Float := 0
    for j in [:p] do
      let row := G[j]!
      let curvature := row[j]! + l2
      if curvature > 0 then
        let rest := (List.range p).foldl (fun s k => if k == j then s else s + row[k]! * b[k]!) 0
        let next := softThreshold (c[j]! - rest) l1[j]! / curvature
        change := max change (next - b[j]!).abs
        b := b.set! j next
    if change ≤ tol then break
  return b

end OpenDP
