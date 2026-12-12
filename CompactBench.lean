module

public import OpenDP

@[expose] public section

set_option warningAsError true
open OpenDP.Dynamic
open OpenDP.Dynamic.Compact (Cursor)
open OpenDP.Dynamic.CompactPrimary (Sampler)

/-- No public ABI or new probability abstraction: this is a controlled
    throughput comparison for the same scalar sampler and same tape. -/
def batch : Nat → Nat → Sampler Nat
  | 0, acc => Sampler.pure acc
  | n+1, acc => (rrSampler false).bind fun b =>
      batch n (acc + if b then 1 else 0)

def whole (n : Nat) (h : IO.FS.Handle) : IO (Nat × Cursor) :=
  (batch n 0).runBuffered h ⟨ByteArray.empty,0,Nat.zero_le _⟩

def checkpoint (n : Nat) (h : IO.FS.Handle) : IO (Nat × Cursor) := do
  let mut c : Cursor := ⟨ByteArray.empty,0,Nat.zero_le _⟩
  let mut count : Nat := 0
  let p := rrSampler false
  for _ in [:n] do
    let (b,rest) ← p.runBuffered h c
    c := rest
    count := count + if b then 1 else 0
  return (count,c)

def benchRun (label : String) (f : Nat → IO.FS.Handle → IO (Nat × Cursor))
    (n expected : Nat) (path : System.FilePath) : IO Unit := do
  let h ← IO.FS.Handle.mk path .read
  let start ← IO.monoNanosNow
  let (count,c) ← f n h
  let elapsed := (← IO.monoNanosNow)-start
  -- The first unconsumed byte is checked as well as output. Buffers have
  -- different sizes, so physical cursor indices need not be equal.
  unless count == expected && c.pos < c.bytes.size &&
      c.bytes[c.pos]! == UInt8.ofNat (n*73+19) do
    throw (IO.userError s!"{label}: wrong count or remaining entropy")
  IO.println s!"{label}, n={n}: {elapsed/1000} us"

def main : IO Unit := do
  let mut bytes := ByteArray.emptyWithCapacity 1048576
  for i in [:1048576] do
    bytes := bytes.push (UInt8.ofNat (i*73+19))
  IO.FS.withTempFile fun h path => do
    h.write bytes
    h.flush
    for n in [10000,100000] do
      let mut expected := 0
      for i in [:n] do
        if bytes[i]! < 64 then expected := expected + 1
      for _ in [:3] do
        benchRun "whole replay" whole n expected path
        benchRun "checkpoint" checkpoint n expected path
