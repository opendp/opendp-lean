import Std

set_option warningAsError true
namespace OpenDP.Exact

/-- Integer coefficient on the public lattice 2^k, truncating toward zero.
    Nonfinite inputs are deliberately mapped to zero for this experiment.
    At k = -1074, every finite binary64 coefficient is exact. -/
def coefficient (k : Int) (x : Float) : Int :=
  match x.toModel.unpack with
  | .finite s m e _ =>
    let shift := e - k
    s.apply (if 0 ≤ shift then m <<< shift.toNat else m >>> (-shift).toNat)
  | _ => 0

def bounded (k : Int) (b : Nat) (x : Float) : Int :=
  max (-(b : Int)) (min (b : Int) (coefficient k x))

theorem bounded_range (k : Int) (b : Nat) (x : Float) :
    -(b : Int) ≤ bounded k b x ∧ bounded k b x ≤ (b : Int) := by
  unfold bounded
  omega

/-- Add/remove edit relation with a budget; no ordering restrictions on
    inserted or deleted values. -/
inductive Close : List Float → List Float → Nat → Prop where
  | nil : Close [] [] 0
  | keep : Close xs ys d → Close (x :: xs) (x :: ys) d
  | insert : Close xs ys d → Close xs (x :: ys) (d+1)
  | delete : Close xs ys d → Close (x :: xs) ys (d+1)

def sum (k : Int) (b : Nat) (xs : List Float) : Int :=
  (xs.map (bounded k b)).sum

/-- Exact integer aggregation requires no rounding-error sensitivity term. -/
theorem stable (k : Int) (b : Nat) (h : Close xs ys d) :
    sum k b xs ≤ sum k b ys + (d : Int)*b ∧
    sum k b ys ≤ sum k b xs + (d : Int)*b := by
  induction h with
  | nil => simp [sum]
  | @keep xs ys d x h ih =>
    simp only [sum, List.map_cons, List.sum_cons] at *
    omega
  | @insert xs ys d x h ih =>
    have hx := bounded_range k b x
    simp only [sum, List.map_cons, List.sum_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul] at *
    omega
  | @delete xs ys d x h ih =>
    have hx := bounded_range k b x
    simp only [sum, List.map_cons, List.sum_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul] at *
    omega

/-- Same intended dyadic conversion using native unboxed bit operations.
    The full equivalence theorem to coefficient remains to be proved. -/
@[inline] def coefficientFast (k : Int) (x : Float) : Int :=
  let bits := x.toBits
  let e := ((bits >>> 52) &&& 2047).toNat
  if e == 2047 then 0 else
    let frac := (bits &&& 0x000fffffffffffff).toNat
    let m := if e == 0 then frac else frac + 4503599627370496
    let exponent : Int := if e == 0 then -1074 else (e : Int)-1075
    let shift := exponent-k
    let n := if 0 ≤ shift then m <<< shift.toNat else m >>> (-shift).toNat
    if bits >>> 63 == 0 then (n : Int) else -(n : Int)

@[noinline] def sumFast (k : Int) (b : Nat) (xs : FloatArray) : Int :=
  xs.foldl (fun acc x => acc + max (-(b : Int)) (min (b : Int) (coefficientFast k x))) 0

/-- A third candidate: fixed-point conversion via native multiplication by
    an exact power of two, then truncation. The clipped interval is [-1,1].
    Only k = 20 or 50 is benchmarked. These paths need a floating-point
    conversion proof and a word-accumulator refinement proof. -/
@[inline] def wordCoefficient (scale : Float) (x : Float) : Int64 :=
  if !x.isFinite then 0 else
  let x := if x < -1.0 then -1.0 else if 1.0 < x then 1.0 else x
  (x*scale).toInt64

@[noinline] def sumWord (k : Nat) (xs : FloatArray) : Int := Id.run do
  let scale := Float.ofBits (UInt64.ofNat ((1023+k) <<< 52))
  -- At k ≤ 50 each 4096-element block is within signed 64-bit bounds.
  let mut total : Int := 0
  for i in [:((xs.size+4095)/4096)] do
    let acc := xs.foldl (fun acc x => acc + wordCoefficient scale x)
      (0 : Int64) (i*4096) (min xs.size ((i+1)*4096))
    total := total + acc.toInt
  return total

/-- Monomorphic tight loop: keep scale, coefficient and accumulator unboxed.
    The public bound is carried as an erased proof. -/
def wordBlock (xs : @& FloatArray) (scale : Float) (stop : Nat)
    (hstop : stop ≤ xs.size) (i : Nat) (acc : Int64) : Int64 :=
  if hi : i < stop then
    wordBlock xs scale stop hstop (i+1)
      (acc + wordCoefficient scale (xs[i]'(Nat.lt_of_lt_of_le hi hstop)))
  else acc
termination_by stop-i
decreasing_by omega

@[noinline] def sumWordDirect (k : Nat) (xs : FloatArray) : Int := Id.run do
  let scale := Float.ofBits (UInt64.ofNat ((1023+k) <<< 52))
  let mut total : Int := 0
  for i in [:((xs.size+4095)/4096)] do
    let stop := min xs.size ((i+1)*4096)
    let acc := wordBlock xs scale stop (Nat.min_le_left _ _) (i*4096) 0
    total := total + acc.toInt
  return total

/-- Candidate packed-array implementation; correspondence to list sum is
    tested below, not yet proved. -/
@[noinline] def sumPacked (k : Int) (b : Nat) (xs : FloatArray) : Int :=
  xs.foldl (fun acc x => acc + bounded k b x) 0

@[noinline] def sumFloat (xs : FloatArray) : Float :=
  xs.foldl (·+·) 0

def samples (n : Nat) : FloatArray := Id.run do
  let mut xs := FloatArray.empty
  for i in [:n] do
    let x := (Float.ofBits (UInt64.ofNat (0x3fe0000000000000 + (i*123456789)% (2^52))))
    xs := xs.push (if i%3 == 0 then -x else x)
  return xs

def bench (label : String) (f : Unit → Int) (expected : Int) : IO Unit := do
  let start ← IO.monoNanosNow
  let actual := f ()
  if actual != expected then throw (IO.userError s!"{label}: wrong sum")
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{label}: {elapsed/1000} us"

def main : IO Unit := do
  let n := 1000000
  let xs := samples n
  let tiny := Float.ofBits 1
  let big := Float.ofBits 0x7fefffffffffffff
  unless coefficient (-1074) tiny == 1 &&
      coefficient (-1074) (-tiny) == -1 &&
      coefficient (-1074) 1.0 == (1 : Int) <<< 1074 &&
      coefficient (-1074) big == ((2^53-1 : Int) <<< 2045) &&
      coefficient (-20) 0.5 == 524288 &&
      coefficient (-20) (-0.5) == -524288 &&
      coefficient (-20) Float.inf == 0 do
    throw (IO.userError "binary64 coefficient boundary check failed")
  -- Cross-check diverse bit patterns and quantization exponents, not a proof.
  for i in [:10000] do
    let x := Float.ofBits (UInt64.ofNat (i*11400714819323198485))
    for k in [(-1074 : Int), -50, -20, 0, 100] do
      unless coefficient k x == coefficientFast k x do
        throw (IO.userError s!"coefficient mismatch at {i}, {k}")
  let list := xs.toList
  for k in [(-1074 : Int), -50, -20] do
    let b := 2^(-k).toNat
    let expected := sum k b list
    for _ in [:3] do
      bench s!"packed k={k}, n={n}" (fun _ => sumPacked k b xs) expected
      bench s!"fast k={k}, n={n}" (fun _ => sumFast k b xs) expected
      if k != -1074 then
        bench s!"word k={k}, n={n}" (fun _ => sumWord (-k).toNat xs) expected
        bench s!"direct word k={k}, n={n}" (fun _ => sumWordDirect (-k).toNat xs) expected
  let start ← IO.monoNanosNow
  let value := sumFloat xs
  if !value.isFinite then throw (IO.userError "nonfinite float sum")
  IO.println s!"native float n={n}: {((← IO.monoNanosNow)-start)/1000} us, sum={value}"

#print axioms stable
end OpenDP.Exact

def main : IO Unit := OpenDP.Exact.main
