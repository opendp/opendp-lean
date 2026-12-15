module

public import OpenDP.Measures.Definitions
public import OpenDP.Numerics

@[expose] public section

set_option warningAsError true

namespace OpenDP

/-! Order selection and scoring are heuristic. A selected result is usable
    only after the caller certifies it against the actual evaluated batch. -/

/-- Search in log2(alpha-1), shared by the specialized forward and
    inverse zCDP objectives. Search is outside the certificate. -/
def searchOrder (negative : Float → Float → Bool) : Float := Id.run do
  let mut lo : Float := -52
  let mut hi : Float := 1023
  for _ in [:64] do
    let mid := lo+(hi-lo)/2
    let t := Float.exp2 mid
    if negative t (1+t) then lo := mid else hi := mid
  return 1+Float.exp2 hi

def zCDPOrder (rho eps : Rat) : Float :=
  let r := Numerics.toFloat (Numerics.roundUp rho)
  let e := Numerics.toFloat (Numerics.roundUp eps)
  searchOrder fun t a =>
    decide (t*r+r/2-e/2+Numerics.approxLog1p (-(1/a))/2 < 0)

def zCDPInverseOrder (rho logDelta : Rat) : Float :=
  let r := Float.sqrt (Numerics.toFloat (Numerics.roundUp rho))
  let l := Numerics.toFloat (Numerics.roundUp logDelta)
  searchOrder fun t _ =>
    decide (t*r < Float.sqrt (max 0 (-l-Numerics.approxLog1p t)))

/-- Sample a prefix of the octave grid, expanding only when a query
    has not yet bracketed a useful order. -/
def renyiOrders (count : Nat) : Array Numerics.Binary64 :=
  ((#[(-52 : Float),-12,-8,-4,0,4,8].extract 0 count) ++
    (Array.range (min (count-7) 253)).map (fun (i : Nat) => (12 : Float)+4*Nat.toFloat i)).map
      (fun t => Numerics.ofFloat (1+Float.exp2 t))

def selectRenyiOrderWithScore (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (score : Float → Float → Float) : Option (Fin xs.size × Float) := Id.run do
  let mut best : Option (Fin xs.size × Float) := none
  let mut bound : Float := Float.inf
  for i in List.finRange xs.size do
    let a := Numerics.toFloat xs[i.val]
    let g := Numerics.toFloat ys[i.val]
    if 1.0 < a && a < Float.inf && 0.0 ≤ g && g < Float.inf then
      let value := score a g
      if value < bound then
        best := some (i,value)
        bound := value
  return best

def selectRenyiOrder (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (score : Float → Float → Float) : Option (Fin xs.size) :=
  (selectRenyiOrderWithScore xs ys score).map Prod.fst

/-- The proof field is erased. Retain the actual successful callback batch
    because curve bounds may depend on the other queries in that batch. -/
structure RenyiSample (b : RenyiRepresentation) where
  orders : Array Numerics.Binary64
  values : Vector Numerics.Binary64 orders.size
  evaluated : b.curve orders = some values

def sampleRenyi (b : RenyiRepresentation) (xs : Array Numerics.Binary64) : Option (RenyiSample b) :=
  match h : b.curve xs with
  | none => none
  | some ys => some ⟨xs,ys,h⟩

structure RenyiCandidate (b : RenyiRepresentation) where
  sample : RenyiSample b
  index : Fin sample.orders.size

def RenyiCandidate.score (c : RenyiCandidate b) (score : Float → Float → Float) : Float :=
  score (Numerics.toFloat c.sample.orders[c.index.val]) (Numerics.toFloat c.sample.values[c.index.val])

def bestRenyiCandidate (samples : Array (RenyiSample b)) (score : Float → Float → Float) :
    Option (RenyiCandidate b) := Id.run do
  let mut best := none
  let mut value := Float.inf
  for sample in samples do
    if let some (i,v) := selectRenyiOrderWithScore sample.orders sample.values score then
      if v < value then
        value := v
        best := some ⟨sample,i⟩
  return best

/-- Midpoint on the log(alpha-1) scale, without overflowing a product. -/
def renyiMidpoint (a b : Float) : Float :=
  1+Float.exp ((Float.log (a-1)+Float.log (b-1))/2)

/-- Refine on both sides of each winner. Preserve its neighboring orders
    even if the curve value is infinite there (finite support boundary).
    The next callback sees one sorted, deduplicated batch. -/
def refineRenyiOrders (sample : RenyiSample b) (scores : Array (Float → Float → Float)) :
    Array Numerics.Binary64 := Id.run do
  let mut probes : Array Float := #[]
  let mut refined := false
  for score in scores do
    if let some i := selectRenyiOrder sample.orders sample.values score then
      let a := Numerics.toFloat sample.orders[i.val]
      let lo := Numerics.toFloat sample.orders[i.val-1]!
      let hi := Numerics.toFloat sample.orders[min (i.val+1) (sample.orders.size-1)]!
      probes := probes.push lo |>.push a |>.push hi
      let l := renyiMidpoint lo a
      let r := renyiMidpoint a hi
      if lo < l && l < a then
        probes := probes.push l
        refined := true
      if a < r && r < hi then
        probes := probes.push r
        refined := true
  if !refined then return #[]
  let mut unique : Array Float := #[]
  for a in probes.qsort (fun a b => decide (a < b)) do
    if unique.back? != some a then unique := unique.push a
  return unique.map Numerics.ofFloat

/-- Expand when all objectives lack a finite candidate or any objective
    reaches the upper edge. Each objective is scanned at most once. -/
def needsRenyiExpansion (sample : RenyiSample b) (scores : Array (Float → Float → Float)) :
    Bool := Id.run do
  let mut found := false
  for score in scores do
    if let some i := selectRenyiOrder sample.orders sample.values score then
      if i.val+1 == sample.orders.size then return true
      found := true
  return !found

/-- Search quality is independent of the certificate. Keep sampled batches
    rather than re-evaluating the winner in a different callback context. -/
def searchRenyi (b : RenyiRepresentation) (scores : Array (Float → Float → Float)) :
    Array (RenyiSample b) := Id.run do
  if scores.isEmpty then return #[]
  if let some orders := b.reportGrid then
    let some sample := sampleRenyi b orders | return #[]
    return #[sample]
  let some first := sampleRenyi b (renyiOrders 7) | return #[]
  let mut current := first
  let mut samples := #[first]
  -- The sampled objective may be nonconvex because the callback only
  -- supplies upper bounds. This stopping rule affects tightness, not soundness.
  while current.orders.size < 260 && needsRenyiExpansion current scores do
    let some next := sampleRenyi b (renyiOrders (2*current.orders.size)) | break
    samples := samples.push next
    current := next
  for _ in [:40] do
    let orders := refineRenyiOrders current scores
    if orders.isEmpty then break
    let some next := sampleRenyi b orders | break
    samples := samples.push next
    current := next
  return samples

def renyiLogScore (eps : Rat) : Float → Float → Float :=
  let e := Numerics.toFloat (Numerics.roundUp eps)
  fun a g => Numerics.fixedOrder Numerics.approximate a g e

/-- Heuristic log(1-exp(-x)) for positive x. Near zero, use its
    first-order expansion rather than subtracting nearly equal floats. -/
def approxLogExpm1Correction (x : Float) : Float :=
  if x < 1e-5 then Float.log x-x/2
  else Numerics.approxLog1p (-Float.exp (-x))

def asoodehLogScore (eps : Rat) : Float → Float → Float :=
  let e := Numerics.toFloat (Numerics.roundUp eps)
  fun a g =>
    let t := a-1
    let x := t*g
    let y := t*e
    if 0.0 < g && g < e && 0.0 < x && 0.0 < y then
      t*(g-e)+approxLogExpm1Correction x-Float.log a-approxLogExpm1Correction y
    else Float.inf

def bestLogScore (eps : Rat) : Float → Float → Float :=
  let bc := renyiLogScore eps
  let ac := asoodehLogScore eps
  fun a g => min (bc a g) (ac a g)

/-- Divide the correction separately so scoring does not overflow the
    product (alpha-1)*gamma at large orders. -/
def renyiEpsilonScore (core : Rat) : Float → Float → Float :=
  let l := Numerics.toFloat (Numerics.roundUp core)
  fun a g => g+(Numerics.fixedOrder Numerics.approximate a 0 0-l)/(a-1)

def asoodehEpsilonScore (core : Rat) : Float → Float → Float :=
  let l := Numerics.toFloat (Numerics.roundUp core)
  fun a g =>
    let t := a-1
    let x := t*g
    let la := Float.log a
    if 0.0 < g && 0.0 < x && la+l < 0 then
      let correction := approxLogExpm1Correction x-la-l
      let u := x+correction
      -- Divide before adding gamma if softplus would overflow.
      if 0.0 < u then g+(correction+Numerics.approxLog1p (Float.exp (-u)))/t
      else Numerics.approxLog1p (Float.exp u)/t
    else Float.inf

def bestEpsilonScore (core : Rat) : Float → Float → Float :=
  let bc := renyiEpsilonScore core
  let ac := asoodehEpsilonScore core
  fun a g => min (bc a g) (ac a g)

/-- Approximate search policy only. The returned point is never trusted
    without a strict rational-enclosure exclusion certificate. -/
def bernoulliSearch (a g u : Float) (forward : Bool) : Float := Id.run do
  if !(0 < u && u < 1 && 1 < a) then return 1
  let mut lo := u
  let mut hi := 1.0
  for _ in [:40] do
    let v := (lo+hi)/2
    let p := if forward then u else v
    let q := if forward then v else u
    let x := a*Float.log p+(1-a)*Float.log q-(a-1)*g
    let y := a*Float.log (1-p)+(1-a)*Float.log (1-q)-(a-1)*g
    if Float.exp x+Float.exp y > 1 then hi := v else lo := v
  -- Leave a small margin to avoid certifying a numerically ambiguous root.
  return min 1 (hi+1e-10)

/-- Reuse the existing batched order search. Only the winning order
    needs the more expensive rational certificate. -/
def renyiTradeoffScore (d alpha : Rat) (forward : Bool) : Float → Float → Float :=
  let u := Numerics.toFloat (Numerics.roundUp (max (1/1099511627776) (alpha/(1-d))))
  fun a g => bernoulliSearch a g u forward

end OpenDP
