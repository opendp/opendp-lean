module

public import OpenDP.Measurements.LinearAlgebra
public import OpenDP.Transformations.MomentTerm

@[expose] public section

/-!
# Variance components from released moments

Postprocessing that estimates covariance parameters of random effects from released
products: an exact two-column solve for a person intercept, and a projected least-squares
fit of the covariance blocks with a noise check on its weakest direction.
-/

namespace OpenDP

set_option warningAsError true

/-- Upper triangle in row-major order. Off-diagonal parameters are actual
    covariances, not doubled covariances. -/
def mixedTriangle (n : Nat) : Array (Nat × Nat) :=
  ((List.range n).flatMap fun i => ((List.range n).drop i).map (i, ·)).toArray

/-- Combine coefficients that refer to the same physical coordinate before
    computing any norm. Decoder aliases are not independent noise sources. -/
def momentSparseAdjoint (rows : Array (List (Nat × Rat))) (weights : Array Rat)
    (start : Nat := 0) : Std.HashMap Nat Rat := Id.run do
  let mut m : Std.HashMap Nat Rat := {}
  for j in [:min weights.size (rows.size-start)] do
    let g := weights[j]!
    for (i,q) in rows[start+j]! do
      m := m.insert i (m[i]?.getD 0 + q*g)
  return m

/-- Squared norm of the induced physical coefficients, without sorting or
    materializing a dense vector. A contiguous row span needs no copy. -/
def momentSparseAdjointEnergy (rows : Array (List (Nat × Rat))) (weights : Array Rat)
    (start : Nat := 0) : Rat :=
  (momentSparseAdjoint rows weights start).fold (fun s _ q => s+q*q) 0

structure MixedCovarianceResult where
  rank : Nat
  condition : Option Float
  /-- A missing solution distinguishes a rank/iteration failure from a
      feasible solution on the boundary, including the origin. -/
  parameters : Option (Array Float)
  boundary : Bool
  noiseRatio : Option Float := none
  deriving Inhabited

/-- Mass and nonempty-person count must give two independent columns in
    the random-intercept covariance system. Counts are released statistics. -/
structure PersonInterceptCounts where
  mass : Rat
  people : Rat
  valid : 0 < people ∧ people < mass

def PersonInterceptCounts.bind? (mass people : Rat) : Option PersonInterceptCounts :=
  if h : 0 < people ∧ people < mass then some ⟨mass,people,h⟩ else none

structure PersonInterceptSolution where
  person : Rat
  residual : Rat

def PersonInterceptSolution.boundary (x : PersonInterceptSolution) : Bool :=
  x.person == 0 || x.residual == 0

def PersonInterceptSolution.round? (x : PersonInterceptSolution) : Option (Float × Float) := do
  return (← ratToFloat? x.person,← ratToFloat? x.residual)

/-- Exact two-column nonnegative least squares. Keep the ordering of the
    two rays and the origin to preserve the tie rule on the boundary. -/
def PersonInterceptCounts.solve (c : PersonInterceptCounts) (rp ri : Rat) : PersonInterceptSolution := Id.run do
  let n := c.mass
  let g := c.people
  let raw := ((n*rp-g*ri)/(n*(n-g)), (ri-rp)/(n-g))
  if 0 ≤ raw.1 && 0 ≤ raw.2 then return ⟨raw.1,raw.2⟩
  let first := (max 0 ((rp+ri)/(2*n)),0)
  let second := (0,max 0 ((g*rp+n*ri)/(g^2+n^2)))
  let loss (v : Rat × Rat) := (n*v.1 + g*v.2 - rp)^2 + (n*v.1 + n*v.2 - ri)^2
  let (v,e) := [first,second].foldl (fun best v => if loss v < loss best then v else best) (0,0)
  return ⟨v,e⟩

/-- Project in orthonormal symmetric coordinates. The final one or two
    coordinates describe residual variance or nonnegative residual rays. -/
def mixedProject? (blocks : List Nat) (x : Array Float) : Option (Array Float) := do
  let root := (2 : Float).sqrt
  let mut offset := 0
  let mut result := #[]
  for n in blocks do
    let triangle := mixedTriangle n
    let mut matrix := Array.replicate n (Array.replicate n 0)
    for k in [:triangle.size] do
      let (i,j) := triangle[k]!
      let q ← decodeFloat (x[offset+k]! / if i == j then 1 else root)
      matrix := matSet (matSet matrix i j q) j i q
    let spectrum ← symmetricSpectrum? matrix
    let terms ← spectrum.mapM fun p => do
      return (← ratToFloat? (max 0 p.value),p.direction)
    for (i,j) in triangle do
      let q := terms.foldl (fun s (l,u) => s+l*u[i]!*u[j]!) 0
      result := result.push (q * if i == j then 1 else root)
    offset := offset + triangle.size
  return result ++ (x.extract offset x.size).map (max 0)

/-- Minimize the unweighted residual norm of the released, generally
    nonsymmetric D. Column equilibration is for rank reporting only: changing
    column geometry in the projected iteration would also change the cone
    projection. No unconstrained estimate is reported on failure. -/
def fitMixedCovariance? (blocks : List Nat) (lag : Bool) (d : Array (Array Rat))
    (r : Array Rat) (iterations : Nat := 8192) (noise : Option (Rat × Array (List (Nat × Rat))) := none) :
    Option MixedCovarianceResult := do
  let triangles := (blocks.map mixedTriangle).toArray.flatten
  let q := triangles.size + (if lag then 2 else 1)
  if blocks.any (· == 0) || d.size != r.size || d.any (·.size != q) then none else
  let columns := (List.range q).toArray.map fun i => d.map (·[i]!)
  let magnitudes := columns.map fun c => c.foldl (fun s t => max s |t|) 0
  let scaled := columns.mapIdx (fun i c => c.map (· / (if magnitudes[i]! == 0 then 1 else magnitudes[i]!)))
  let norms ← scaled.mapM fun c => do
    let n ← ratToFloat? (ratDot c c)
    decodeFloat (if n == 0 then 1 else n.sqrt)
  let scaled := scaled.mapIdx (fun i c => c.map (· / norms[i]!))
  let spectrum ← symmetricSpectrum? (scaled.map fun a => scaled.map (ratDot a))
  let largest : Rat := (← spectrum[0]?).value
  let rank := (spectrum.filter (fun p => p.value > largest * (q : Rat) / 2^46)).size
  if rank != q then return ⟨rank,none,none,false,none⟩
  let weakest ← spectrum.back?
  let condition := (← ratToFloat? (largest / weakest.value)).sqrt
  -- E‖ΔD u‖² for the weakest *column-equilibrated* direction u. Sum
  -- repeated physical entries before squaring, including cross-column aliases.
  let noiseRatio ← noise.mapM fun (sigma,rows) => do
    if rows.size != d.size*q then none else
    let u ← weakest.direction.mapM decodeFloat
    let u := u.mapIdx (fun j v => v/(magnitudes[j]!*norms[j]!))
    let mut variance := 0
    for i in [:d.size] do
      variance := variance + momentSparseAdjointEnergy rows u (i*q)
    if let some v := ratToFloat? (sigma^2*variance/weakest.value) then some v.sqrt else some Float.inf
  let failed : MixedCovarianceResult := ⟨rank,some condition,none,false,noiseRatio⟩
  if noiseRatio.any (· ≥ 1) then return failed
  let rScale := r.foldl (fun s t => max s |t|) 0
  if rScale == 0 then return { failed with parameters := some (Array.replicate q 0), boundary := true }
  let root := (2 : Float).sqrt
  -- Cone-preserving congruence scaling: each matrix entry is scaled by
  -- the product of its two positive axis scales. This reduces imbalances
  -- of the optimization coordinates without weighting D's rows.
  let mut scales : Array Rat := #[]
  let mut off := 0
  for n in blocks do
    let triangle := mixedTriangle n
    let axis ← (List.range n).toArray.mapM fun j => do
      let k ← triangle.findIdx? (· == (j,j))
      let v ← ratToFloat? (1/magnitudes[off+k]!)
      decodeFloat v.sqrt
    scales := scales ++ triangle.map (fun (j,k) => axis[j]!*axis[k]!)
    off := off + triangle.size
  let residualScale := 1 / (if lag then max magnitudes[q-2]! magnitudes[q-1]! else magnitudes[q-1]!)
  scales := scales ++ Array.replicate (if lag then 2 else 1) residualScale
  let a : Array (Array Float) ← d.mapM fun row => do
    let x ← (row.zipWith (· * ·) scales).mapM ratToFloat?
    if lag then
      let v := x[q-2]!
      let h := x[q-1]!/2
      return (triangles.mapIdx fun i (j,k) => x[i]! / if j == k then 1 else root) ++ #[v+h,v-h]
    else
      return (triangles.mapIdx fun i (j,k) => x[i]! / if j == k then 1 else root).push x[q-1]!
  let b ← r.mapM (fun v => ratToFloat? (v/rScale))
  let transposed := (List.range q).toArray.map fun i => a.map (·[i]!)
  let step := 1 / a.foldl (fun s row => s+vecDot row row) 0
  let update (x : Array Float) := do
    let residual := (a.map (vecDot x)).zipWith (· - ·) b
    mixedProject? blocks (x.zipWith (fun u v => u-step*v) (transposed.map (vecDot residual)))
  let unconstrained : Option (Array Float) := do
    let cols ← transposed.mapM (fun row => row.mapM decodeFloat)
    let rhs ← b.mapM decodeFloat
    let eig ← symmetricSpectrum? (cols.map (fun a => cols.map (ratDot a)))
    let (rank,solutions) ← spectralSolve? eig 0 #[cols.map (ratDot rhs)]
    if rank != q then none else (← solutions[0]?).mapM ratToFloat?
  let zero := Array.replicate q (0 : Float)
  let mut x := (unconstrained.bind (mixedProject? blocks)).getD zero
  let mut y := x
  let mut age := 0
  for _ in [:iterations] do
    let some next := update y | return failed
    let some check := update next | return failed
    if vecNorm (check.zipWith (· - ·) next) ≤ 1e-11 * max 1 (vecNorm next) then
      let mut theta := triangles.mapIdx fun i (j,l) => next[i]! / if j == l then 1 else root
      theta := if lag then theta ++ #[next[q-2]!+next[q-1]!, (next[q-2]!-next[q-1]!)/2]
        else theta.push next[q-1]!
      let some parameters := (theta.zipIdx).mapM (fun (t,i) =>
          (decodeFloat t).bind (fun u => ratToFloat? (u*rScale*scales[i]!))) | return failed
      let tolerance := 1e-9 * max 1 (vecNorm next)
      let mut boundary := next[q-1]! ≤ tolerance || (lag && next[q-2]! ≤ tolerance)
      let mut idx := 0
      for n in blocks do
        let mut matrix : Array (Array Rat) := Array.replicate n (Array.replicate n 0)
        for (i,j) in mixedTriangle n do
          let some v := decodeFloat (theta[idx]!) | return failed
          matrix := matSet (matSet matrix i j v) j i v
          idx := idx + 1
        let some smallest := (symmetricSpectrum? matrix).bind Array.back? | return failed
        let some value := ratToFloat? smallest.value | return failed
        boundary := boundary || value ≤ tolerance
      return { failed with parameters := some parameters, boundary := boundary }
    -- Restart momentum if the extrapolation pushes against the projected
    -- update. Never use the extrapolate as a feasible answer.
    let change := next.zipWith (· - ·) x
    age := if 0 < vecDot change (y.zipWith (· - ·) next) then 0 else age+1
    let momentum := age.toFloat / (age+3).toFloat
    y := next.zipWith (fun u v => u+momentum*v) change
    x := next
  return failed

end OpenDP
