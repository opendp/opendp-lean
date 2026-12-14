import OpenDP.Transformations.BoundedFloatSum

open OpenDP

-- Experimental implementations only. The verified exactFloatSum is the oracle.
def parts (x : Float) : Nat × Int :=
  let bits := x.toBits
  let e := ((bits >>> 52) &&& 0x7ff).toNat
  let f := bits &&& 0xfffffffffffff
  let m := if e == 0 then f else f ||| 0x10000000000000
  let c := Int.ofNat m.toNat
  if e == 2047 then (0, 0)
  else (e - 1, if bits >>> 63 == 0 then c else -c)

def scaled (c : Int) (shift : Nat) : Int :=
  let n := Int.ofNat (c.natAbs <<< shift)
  if c < 0 then -n else n

def rationalLocation (c : Int) : Rat :=
  (FloatLib.Numerics.Dyadic.ofScaledInt c (-1074)).toRat

def fixedSum (xs : FloatArray) : Rat :=
  rationalLocation (xs.foldl (fun acc x =>
    let (e, c) := parts x
    acc + scaled c e) 0)

def binnedSum (xs : FloatArray) : Rat := Id.run do
  let mut bins : Array Int := Array.replicate 2046 0
  for i in [:xs.size] do
    let (e, c) := parts xs[i]!
    bins := bins.modify e (· + c)
  let mut acc : Int := 0
  for e in [:bins.size] do
    acc := acc + scaled bins[e]! e
  return rationalLocation acc

-- Keep each bin within ±2^62 before adding a 53-bit signed significand.
-- Flush a bin only when it approaches this threshold.
def wordBinnedSum (xs : FloatArray) : Rat := Id.run do
  let mut bins : Array Int64 := Array.replicate 2046 0
  let mut acc : Int := 0
  for i in [:xs.size] do
    let bits := xs[i]!.toBits
    let e := (bits >>> 52) &&& 0x7ff
    if e != 2047 then
      let f := bits &&& 0xfffffffffffff
      let m := if e == 0 then f else f ||| 0x10000000000000
      let c := if bits >>> 63 == 0 then m.toInt64 else -m.toInt64
      let k := e.toNat - 1
      let b := bins[k]!
      if b < -(4611686018427387904 : Int64) || b > (4611686018427387904 : Int64) then
        acc := acc + scaled b.toInt k
        bins := bins.set! k c
      else
        bins := bins.set! k (b + c)
  for k in [:bins.size] do
    let b := bins[k]!
    if b != 0 then
      acc := acc + scaled b.toInt k
  return rationalLocation acc

def bench (name : String) (xs : FloatArray) : IO Unit := do
  let start ← IO.monoNanosNow
  let expected := exactFloatSum xs
  IO.println s!"{name} dyadic: {((← IO.monoNanosNow) - start)/1000} us"
  let start ← IO.monoNanosNow
  let fixed := fixedSum xs
  IO.println s!"{name} fixed: {((← IO.monoNanosNow) - start)/1000} us"
  let start ← IO.monoNanosNow
  let binned := binnedSum xs
  IO.println s!"{name} binned: {((← IO.monoNanosNow) - start)/1000} us"
  let start ← IO.monoNanosNow
  let word := wordBinnedSum xs
  IO.println s!"{name} word-binned: {((← IO.monoNanosNow) - start)/1000} us"
  unless fixed == expected && binned == expected && word == expected do
    throw (IO.userError "exact accumulation disagreement")

def main : IO Unit := do
  let big := Float.ofBits 0x7fefffffffffffff
  let tiny := Float.ofBits 1
  let extremes := (FloatArray.emptyWithCapacity 5).push big |>.push big |>.push (-big) |>.push (-big) |>.push tiny
  unless fixedSum extremes == (1 : Rat)/2^1074 && binnedSum extremes == (1 : Rat)/2^1074 && wordBinnedSum extremes == (1 : Rat)/2^1074 do
    throw (IO.userError "exact cancellation disagreement")
  for wide in [false, true] do
    let n := 100000
    let mut xs := FloatArray.emptyWithCapacity n
    for i in [:n] do
      let exponent := if wide then i % 2047 else 1003 + i % 41
      let bits := (UInt64.ofNat exponent <<< 52) ||| UInt64.ofNat ((i * 11400714819323198485) % 2^52)
      let x := Float.ofBits bits
      xs := xs.push (if i % 3 == 0 then -x else x)
    bench (if wide then "wide" else "narrow") xs
  let repeated := (List.replicate 10000 big).toFloatArray
  bench "repeated-max" repeated
