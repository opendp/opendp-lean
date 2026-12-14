module

public import OpenDP.PLD.Convolution
public import OpenDP.Accounting

@[expose] public section

namespace OpenDP.PLD

/-- A symmetric range of logarithmic grid indices. The likelihood ratio
    of bin i is base^(i-radius), not a separately stored floating value. -/
structure Grid where
  base : Rat
  radius : Nat
  scale : Nat
  base_gt : 1 < base
  scale_pos : 0 < scale

def Grid.size (g : Grid) : Nat := 2*g.radius+1

/-- Fixed-point P masses. Finite Q masses are determined by the likelihood
    ratios. All missing mass is assigned to the corresponding singular
    atom; the two singular masses need not be stored. -/
structure State (g : Grid) where
  masses : List Nat
  length_eq : masses.length = g.size

def Grid.ratio (g : Grid) (i : Nat) : Rat :=
  g.base ^ ((i : Int)-(g.radius : Int))

def State.identity (g : Grid) : State g :=
  ⟨List.replicate g.radius 0 ++ [g.scale] ++ List.replicate g.radius 0,by
    simp [Grid.size]; omega⟩

/-- Convolve without intermediate rounding. Keep the configured range and
    round each surviving coefficient down once. Both discarded tails and
    the rounding residual go to singular mass in the pair semantics. -/
def State.compose {g : Grid} (a b : State g) : State g :=
  let raw := convolve a.masses b.masses
  let out := ((raw.drop g.radius).take g.size).map (· / g.scale)
  ⟨out,by
    have h : raw.length = g.size+g.size := by
      simp [raw,convolve_eq,directConvolve_length,a.length_eq,b.length_eq]
    simp only [out,List.length_map,List.length_take,List.length_drop,h]
    unfold Grid.size
    omega⟩

/-- Evaluate the pair's hockey-stick curve through its common overlap.
    This exact rational reference evaluator does not materialize singular
    mass and works in both directions. A faster enclosed evaluator can
    later replace it without altering the integer composition kernel. -/
def State.deltaAt {g : Grid} (a : State g) (reverse : Bool) (t : Rat) : Rat := Id.run do
  let mut ratio := g.ratio 0
  let mut overlap : Rat := 0
  for m in a.masses do
    let p : Rat := (m : Rat)/g.scale
    let q := p/ratio
    overlap := overlap + (if reverse then min q (t*p) else min p (t*q))
    ratio := ratio*g.base
  return max 0 (1-overlap)

structure Dot where
  index : Nat
  t : Rat
  d : Rat

def slope (a b : Dot) : Rat := (b.d-a.d)/(b.t-a.t)

/-- Maintain the lower convex hull of upper-bound samples. The stack is
    in reverse threshold order; each point is pushed and popped at most once. -/
def pushDot (p : Dot) : List Dot → List Dot
  | b::a::rest =>
    if slope a b ≥ slope b p then pushDot p (a::rest) else p::b::a::rest
  | stack => p::stack

def dotMass (g : Grid) (a b : Dot) (rightSlope : Rat) : Nat :=
  (((g.scale : Rat)*b.t*(rightSlope-slope a b)).floor).toNat

/-- Slope changes are finite Q masses. Multiply by the corresponding
    likelihood ratio and round down to obtain finite fixed-point P masses. -/
def hullMasses (g : Grid) : List Dot → Array Nat → Array Nat
  | a::b::c::rest, out =>
    hullMasses g (b::c::rest) (out.set! (b.index-1) (dotMass g a b (slope b c)))
  | [a,b], out => out.set! (b.index-1) (dotMass g a b 0)
  | _, out => out

/-- Construct a pessimistic PLD from upper bounds on D(t) at the grid
    thresholds, including t below one. Use the monotone prefix minimum,
    anchor D(0)=1, and extend the hull constantly to the right.

    This is the executable reference conversion. Its domination theorem
    is required before connecting it to MultiDP's public accountant. -/
def State.ofSamples (g : Grid) (samples : Array Rat) : Option (State g) := do
  if samples.size != g.size then none else
    let mut stack : List Dot := [⟨0,0,1⟩]
    let mut ratio := g.ratio 0
    let mut upper : Rat := 1
    for i in [:samples.size] do
      upper := min upper (max (max 0 (1-ratio)) samples[i]!)
      stack := pushDot ⟨i+1,ratio,upper⟩ stack
      ratio := ratio*g.base
    let out := hullMasses g stack.reverse (Array.replicate g.size 0)
    if h : out.size = g.size then
      some ⟨out.toList,by simpa using h⟩
    else none

end OpenDP.PLD
