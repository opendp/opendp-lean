import CompactComparison
import Init.Data.Rat.Basic

set_option warningAsError true

namespace OpenDP.CKS20
open OpenDP.Compact

/-- Read a uniformly random big-endian word of the specified byte length. -/
def word : Nat → Nat → Tape Nat
  | 0, acc => pure acc
  | n+1, acc => do
    let b ← draw
    word n (256*acc+b.toNat)

/-- Uniform on [0, upper). For positive upper, rejection leaves equal
    numbers of representatives of each residue class. -/
def uniformBelow (upper : Nat) : Tape Nat :=
  if upper ≤ 1 then pure 0 else
  let n := ((upper-1).log2+8)/8
  let base := 256^n
  let threshold := base - base % upper
  loop (fun (_ : Unit) => do
    let x ← word n 0
    return if x < threshold then .inl (x % upper) else .inr ()) ()

/-- Exact Bernoulli(n/d) for 0 ≤ n ≤ d and d > 0.
    No rational normalization is needed for this comparison. -/
def bernoulli (n d : Nat) : Tape Bool :=
  if n == 0 then pure false
  else if n == d then pure true
  else do
    let u ← uniformBelow d
    return u < n

/-- Compare a uniform binary fraction with n/d, exposing one digit at a time.
    Each unresolved comparison consumes one independent fair bit. -/
def bernoulliLazy (n d : Nat) : Tape Bool :=
  loop (fun r => do
    if r == 0 then return .inl false
    if r == d then return .inl true
    let bit ← draw
    if 2*r < d then
      return if bit < 128 then .inr (2*r) else .inl false
    else
      return if bit < 128 then .inl true else .inr (2*r-d)) n

/-- The unresolved binary digit preserves the fractional remainder.
    This is the arithmetic identity behind the lazy comparison; it is not
    yet the theorem about the law of the randomized program. -/
theorem remainder_step (n d : Nat) (h : n < d) :
    (if 2*n < d then 2*n else 2*n-d) < d ∧
    2*n = (if 2*n < d then 0 else d) +
          (if 2*n < d then 2*n else 2*n-d) := by
  split <;> omega

abbrev Coin := Nat → Nat → Tape Bool

/-- CKS20 alternating series sampler, for 0 ≤ n/d ≤ 1. -/
def expUnit (coin : Coin) (n d : Nat) : Tape Bool :=
  loop (fun k => do
    if ← coin n (d*k) then return .inr (k+1)
    else return .inl (k % 2 == 1)) (if n == d then 2 else 1)

/-- CKS20 exponential Bernoulli, for nonnegative x. -/
def expNat (coin : Coin) (d : Nat) : Nat → Tape Bool
  | 0 => pure true
  | k+1 => do
    if ← expUnit coin d d then expNat coin d k else pure false

def expCoin (coin : Coin) (x : Rat) : Tape Bool := do
  let n := x.num.natAbs
  let d := x.den
  if ← expNat coin 1 (n/d) then expUnit coin (n%d) d else pure false

def geometricOne (coin : Coin) : Tape Nat :=
  loop (fun k => do
    if ← expUnit coin 1 1 then return .inr (k+1) else return .inl k) 0

/-- CKS20 fast geometric with ratio exp(-x), for positive rational x. -/
def geometric (coin : Coin) (x : Rat) : Tape Nat := do
  let d := x.den
  let u ← loop (fun (_ : Unit) => do
    let u ← uniformBelow d
    if ← expUnit coin u d then return .inl u else return .inr ()) ()
  let v ← geometricOne coin
  return (v*d+u)/x.num.natAbs

def laplace (coin : Coin) (scale : Rat) : Tape Int :=
  if scale == 0 then pure 0 else
  let inverse := 1 / scale
  loop (fun (_ : Unit) => do
    let positive ← bernoulli 1 2
    let m ← geometric coin inverse
    if positive || m != 0 then
      return .inl (if positive then (m : Int) else -(m : Int))
    else return .inr ()) ()

/-- Same proposal scale and acceptance exponent as OpenDP 0.16 CKS20. -/
def gaussian (coin : Coin) (scale : Rat) : Tape Int :=
  if scale == 0 then pure 0 else
  let t : Rat := (scale.floor+1 : Int)
  let variance := scale*scale
  let center := variance / t
  let denom := 2*variance
  let proposal := laplace coin t
  loop (fun (_ : Unit) => do
    let z ← proposal
    let x := (z.natAbs : Rat) - center
    if ← expCoin coin (x*x/denom) then return .inl z else return .inr ()) ()

/-- Refill from OS entropy, preserving the exact unconsumed prefix on retry.
    This is an experimental IO driver, not yet formally verified. -/
def sampleIO (h : IO.FS.Handle) (p : Tape Int) (initial : Cursor) : IO (Int × Cursor) := do
  let mut c := initial
  let mut size := 4096
  repeat
    if let some r := p c then return r
    let more ← h.read (USize.ofNat size)
    if more.isEmpty then throw (IO.userError "entropy source exhausted")
    let bytes := c.bytes.extract c.pos c.stop ++ more
    c := ⟨bytes,0,bytes.size⟩
    size := size*2

/-- Cross-check the two pure execution modes on identical scripted bytes. -/
def checkReplay (name : String) (p : Tape Int) : IO Unit := do
  let bytes := scripted 1000000
  let expected := many p 100 ⟨bytes,0,bytes.size⟩ #[]
  let actual := many (replay p 4096 64) 100 ⟨bytes,0,0⟩ #[]
  unless actual.isSome && actual == expected do
    throw (IO.userError s!"{name}: replay mismatch")

/-- Time real entropy, sampling and allocation of the output array. -/
def runBench (name : String) (p : Tape Int) (n : Nat) (h : IO.FS.Handle) : IO Unit := do
  checkReplay name p
  let mut c : Cursor := ⟨ByteArray.empty,0,0⟩
  let mut times : Array Nat := #[]
  for _ in [:3] do
    let start ← IO.monoNanosNow
    let mut out := #[]
    for _ in [:n] do
      let (a,d) ← sampleIO h p c
      c := d
      out := out.push a
    let sum := out.foldl (·+·) 0
    if out.size != n then throw (IO.userError "wrong output count")
    let elapsed := (← IO.monoNanosNow)-start
    times := times.push elapsed
    IO.println s!"{name}: n={n}, {elapsed/1000} us, checksum={sum}"
  IO.println s!"{name}: best normalized ns/sample={(times.foldl min times[0]!)/n}"

def main : IO Unit := do
  let args ← IO.getEnv "CKS20_N"
  let n := (args.bind String.toNat?).getD 100000
  let h ← IO.FS.Handle.mk "/dev/urandom" .read
  for (name, make, count) in [
      ("Laplace scale 1", fun coin => laplace coin 1, n),
      ("Gaussian scale 1", fun coin => gaussian coin 1, n),
      ("Gaussian lattice 2^5", fun coin => gaussian coin ((2^5 : Nat) : Rat), n),
      ("Gaussian lattice 2^50", fun coin => gaussian coin ((2^50 : Nat) : Rat), n),
      ("Gaussian lattice 2^1074", fun coin => gaussian coin ((2^1074 : Nat) : Rat), min n 10000)] do
    runBench (name ++ " uniform coin") (make bernoulli) count h
    runBench (name ++ " lazy coin") (make bernoulliLazy) count h

#print axioms remainder_step

end OpenDP.CKS20

def main : IO Unit := OpenDP.CKS20.main
