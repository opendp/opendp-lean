module

public import OpenDP.Samplers.Definitions

@[expose] public section

namespace OpenDP.Entropy

/-- The only source opened by a fresh native release. -/
def openSource : IO IO.FS.Handle := IO.FS.Handle.mk "/dev/urandom" .read

/-- The byte sequence of one ideal entropy session. A stream is shared by
    reads and by all releases that reuse their unread cursor. -/
abbrev Stream := Nat → Sampling.Byte

def slice (ω : Stream) (offset count : Nat) : List Sampling.Byte :=
  (List.range' offset count).map ω

@[simp] theorem slice_zero (ω : Stream) (i : Nat) : slice ω i 0 = [] := rfl

@[simp] theorem slice_length (ω : Stream) (i n : Nat) : (slice ω i n).length = n := by
  simp [slice]

theorem slice_append (ω : Stream) (i m n : Nat) :
    slice ω i m ++ slice ω (i + m) n = slice ω i (m + n) := by
  simp only [slice, ← List.map_append, List.range'_append_1]

/-- Per-read execution contract. `atOffset` relates the external IO world
    to the number of bytes already fetched in this session. A positive read
    returns a nonempty, possibly short, consecutive slice and advances only
    by the returned length. No claim about the distribution or independence
    of read lengths is needed. There is no sampler or output in this contract. -/
def Reads (h : IO.FS.Handle) (ω : Stream)
    (atOffset : Nat → Void IO.RealWorld → Prop) : Prop :=
  ∀ n w, atOffset n w → ∀ request : USize, 0 < request.toNat →
    ∃ bytes u, h.read request w = .ok bytes u ∧
      0 < bytes.size ∧ bytes.size ≤ request.toNat ∧
      (⟨bytes, 0, Nat.zero_le _⟩ : Compact.Cursor).view = slice ω n bytes.size ∧
      atOffset (n + bytes.size) u

/-- A fresh session on a given stream opens without error, at read offset zero. -/
def Opens (ω : Stream) (before : Void IO.RealWorld) (h : IO.FS.Handle)
    (after : Void IO.RealWorld) (atOffset : Nat → Void IO.RealWorld → Prop) : Prop :=
  openSource before = .ok h after ∧ Reads h ω atOffset ∧ atOffset 0 after

/-- The coupling of a native session to its source stream. The coupling's
    fields locate the primitive calls; they make no claim about outputs. -/
structure Session where
  before : Stream → Void IO.RealWorld
  handle : Stream → IO.FS.Handle
  after : Stream → Void IO.RealWorld
  atOffset : Stream → Nat → Void IO.RealWorld → Prop

/-- `used` is the logical position, which can lag behind the read head.
    The buffer holds exactly the interval between the two positions. -/
def CursorAt (ω : Stream) (used fetched : Nat) (c : Compact.Cursor) : Prop :=
  used ≤ fetched ∧ c.view = slice ω used (fetched - used)

/-- On each stream with a successful trace, execute that trace, preserving
    the invariant of the logical cursor and the physical read head. This
    is a conclusion for built-in execution, not part of the source contract. -/
def Follows (run : IO.FS.Handle → Compact.Cursor → EIO E (A × Compact.Cursor))
    (p : Sampling.Tape A) : Prop :=
  ∀ (h : IO.FS.Handle) (ω : Stream) (atOffset : Nat → Void IO.RealWorld → Prop),
    Reads h ω atOffset → ∀ i j c w, CursorAt ω i j c → atOffset j w →
    ∀ a (t : Sampling.Trace p a), slice ω i t.val.length = t.val →
    ∃ d u k, run h c w = .ok (a,d) u ∧ j ≤ k ∧
      CursorAt ω (i + t.val.length) k d ∧ atOffset k u

end OpenDP.Entropy
