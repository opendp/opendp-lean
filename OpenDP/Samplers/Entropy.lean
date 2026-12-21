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

/-- Successful source calls, with their exact input and output worlds. -/
structure SourceSteps (World Handle : Type) where
  openSource : World → Handle → World → Prop
  read : Handle → USize → World → ByteArray → World → Prop

def nativeSourceSteps : SourceSteps (Void IO.RealWorld) IO.FS.Handle where
  openSource w h u := Entropy.openSource w = .ok h u
  read h req w bytes u := h.read req w = .ok bytes u

/-- Per-read execution contract. `atOffset` relates the external IO world
    to the number of bytes already fetched in this session. A positive read
    returns a nonempty, possibly short, consecutive slice and advances only
    by the returned length. No claim about the distribution or independence
    of read lengths is needed. There is no sampler or output in this contract. -/
def ReadsOn (h : IO.FS.Handle) (ω : Stream)
    (atOffset : Nat → Void IO.RealWorld → Prop) (allowed : Nat → USize → Prop) : Prop :=
  ∀ n w, atOffset n w → ∀ request : USize, 0 < request.toNat → allowed n request →
    ∃ bytes u, h.read request w = .ok bytes u ∧
      0 < bytes.size ∧ bytes.size ≤ request.toNat ∧
      (⟨bytes, 0, Nat.zero_le _⟩ : Compact.Cursor).view = slice ω n bytes.size ∧
      atOffset (n + bytes.size) u

/-- Unrestricted positive reads, including requests beyond any one trace. -/
def Reads (h : IO.FS.Handle) (ω : Stream) (atOffset : Nat → Void IO.RealWorld → Prop) : Prop :=
  ∀ n w, atOffset n w → ∀ request : USize, 0 < request.toNat →
    ∃ bytes u, h.read request w = .ok bytes u ∧
      0 < bytes.size ∧ bytes.size ≤ request.toNat ∧
      (⟨bytes, 0, Nat.zero_le _⟩ : Compact.Cursor).view = slice ω n bytes.size ∧
      atOffset (n + bytes.size) u

theorem Reads.restrict {h ω atOffset} (reads : Reads h ω atOffset) (allowed) : ReadsOn h ω atOffset allowed :=
  fun n w hw req positive _ => reads n w hw req positive

/-- Only requests whose entire requested interval lies within the given
    prefix. Short reads still advance by their actual length. -/
def ReadsWithin (h : IO.FS.Handle) (ω : Stream) (atOffset : Nat → Void IO.RealWorld → Prop)
    (limit : Nat) : Prop :=
  ReadsOn h ω atOffset (fun n request => n + request.toNat ≤ limit)

/-- Exact successful primitive path for one native refill. A short read
    causes another request for the remaining bytes. In particular this
    does not require a one-byte probe when the driver requests a block. -/
inductive SourceSteps.RefillPath (steps : SourceSteps World Handle) (h : Handle) :
    Nat → World → List Sampling.Byte → World → Prop
  | done (w) : SourceSteps.RefillPath steps h 0 w [] w
  | read {n w u v} {bytes : ByteArray} {tail : List Sampling.Byte}
      (call : steps.read h (USize.ofNat (min n 1048576)) w bytes u)
      (positive : 0 < bytes.size) (fits : bytes.size ≤ min n 1048576)
      (next : SourceSteps.RefillPath steps h (n - bytes.size) u tail v) :
      SourceSteps.RefillPath steps h n w
        ((⟨bytes, 0, Nat.zero_le _⟩ : Compact.Cursor).view ++ tail) v

abbrev RefillPath := nativeSourceSteps.RefillPath

abbrev RefillPath.read := @SourceSteps.RefillPath.read _ _ nativeSourceSteps

/-- Successful paths only for the refill sizes this buffered driver can
    use. Intermediate worlds need not satisfy the source's offset predicate;
    the path still records every successful primitive read at its exact world. -/
def RefillsWithin (h : IO.FS.Handle) (ω : Stream)
    (offset : Nat → Void IO.RealWorld → Prop) (cap limit : Nat) : Prop :=
  ∀ n k w, offset k w → 4096 ≤ n → n ≤ cap → k + n ≤ limit →
    ∃ u, RefillPath h n w (slice ω k n) u ∧ offset (k+n) u

theorem refillsWithin_4096_iff {h ω offset limit} :
    RefillsWithin h ω offset 4096 limit ↔
      ∀ k w, offset k w → k + 4096 ≤ limit →
        ∃ u, RefillPath h 4096 w (slice ω k 4096) u ∧ offset (k+4096) u := by
  refine ⟨fun paths k w hw fits => paths 4096 k w hw le_rfl le_rfl fits,?_⟩
  intro paths n k w hw hlo hhi fits
  obtain rfl := le_antisymm hhi hlo
  exact paths k w hw fits

/-- A finite, linear sequence of actual 4096-byte refills. Unlike
`RefillsWithin`, it mentions only the worlds on the supplied path. Each
refill may consist of several short primitive reads. -/
inductive SourceSteps.RefillChain4096 (steps : SourceSteps World Handle) (h : Handle) (ω : Stream) :
    Nat → Nat → World → Prop
  | done (k w) : SourceSteps.RefillChain4096 steps h ω 0 k w
  | next {n k w u} (read : steps.RefillPath h 4096 w (slice ω k 4096) u)
      (rest : SourceSteps.RefillChain4096 steps h ω n (k+4096) u) :
      SourceSteps.RefillChain4096 steps h ω (n+1) k w

abbrev RefillChain4096 := nativeSourceSteps.RefillChain4096

/-- Open a source and supply the refills through the rounded trace length.
    A startup operation can intervene between opening and the first read. -/
def SourceSteps.OpenReadChain (steps : SourceSteps World Handle) (w : World) (ω : Stream)
    (used : Nat) (beforeRead : World → World := id) : Prop :=
  ∃ h after, steps.openSource w h after ∧
    steps.RefillChain4096 h ω ((used + 4095) / 4096) 0 (beforeRead after)

/-- A linear primitive schedule supplies an offset predicate without any
assumption about worlds off that schedule or injectivity of world tokens. -/
theorem RefillChain4096.refillsWithin {h ω n k w} (chain : RefillChain4096 h ω n k w) :
    ∃ offset, offset k w ∧ RefillsWithin h ω offset 4096 (k+n*4096) := by
  induction chain with
  | done k w =>
    refine ⟨fun j v => j = k ∧ v = w,⟨rfl,rfl⟩,refillsWithin_4096_iff.mpr ?_⟩
    intro j v hj fits
    omega
  | @next n k w u read rest ih =>
    obtain ⟨offset,first,paths⟩ := ih
    refine ⟨fun j v => (j = k ∧ v = w) ∨ offset j v,Or.inl ⟨rfl,rfl⟩,refillsWithin_4096_iff.mpr ?_⟩
    intro j v atJ fits
    rcases atJ with ⟨rfl,rfl⟩ | prev
    · exact ⟨u,read,Or.inr first⟩
    · obtain ⟨z,path,hz⟩ := refillsWithin_4096_iff.mp paths j v prev (by omega)
      exact ⟨z,path,Or.inr hz⟩

/-- A frame can be transported over this schedule one primitive call at
    a time. No frame for the composed sampler needs to be postulated. -/
theorem RefillPath.frame {h n w bytes u} (path : RefillPath h n w bytes u)
    {P : Void IO.RealWorld → Prop} (preserve : ∀ req w bytes u, h.read req w = .ok bytes u → P w → P u)
    (before : P w) : P u := by
  induction path with
  | done => exact before
  | read call _ _ _ ih => exact ih (preserve _ _ _ _ call before)

theorem RefillPath.unique {h n w bytes u bytes' u'} (a : RefillPath h n w bytes u)
    (b : RefillPath h n w bytes' u') : bytes = bytes' ∧ u = u' := by
  induction a generalizing bytes' u' with
  | done =>
    cases b with
    | done => exact ⟨rfl,rfl⟩
    | read _ positive fits _ => omega
  | read call positive fits _ ih =>
    cases b with
    | done => omega
    | read call' _ _ next =>
      have eq := call.symm.trans call'
      cases eq
      obtain ⟨rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl⟩

theorem RefillsWithin.mono {h ω offset cap lo hi} (paths : RefillsWithin h ω offset cap hi) (le : lo ≤ hi) :
    RefillsWithin h ω offset cap lo :=
  fun n k w hw minSize maxSize fits => paths n k w hw minSize maxSize (fits.trans le)

theorem RefillsWithin.frame {h ω offset cap limit} (paths : RefillsWithin h ω offset cap limit)
    (P : Void IO.RealWorld → Prop) (preserve : ∀ req w bytes u, h.read req w = .ok bytes u → P w → P u) :
    RefillsWithin h ω (fun k w => offset k w ∧ P w) cap limit := by
  intro n k w hw minSize maxSize fits
  obtain ⟨u,path,next⟩ := paths n k w hw.1 minSize maxSize fits
  exact ⟨u,path,next,path.frame preserve hw.2⟩

/-- Strengthen an offset invariant by a frame preserved by successful
    primitive reads. This says nothing about the read lengths. -/
theorem Reads.frame {h : IO.FS.Handle} {ω : Stream} {offset : Nat → Void IO.RealWorld → Prop}
    (reads : Reads h ω offset) (P : Void IO.RealWorld → Prop)
    (preserve : ∀ req w bytes u, h.read req w = .ok bytes u → P w → P u) :
    Reads h ω (fun n w => offset n w ∧ P w) := by
  intro n w hw req positive
  obtain ⟨bytes,u,call,nonempty,fit,slice,next⟩ := reads n w hw.1 req positive
  exact ⟨bytes,u,call,nonempty,fit,slice,next,preserve req w bytes u call hw.2⟩

/-- A fresh session on a given stream opens without error, at read offset zero. -/
def Opens (ω : Stream) (before : Void IO.RealWorld) (h : IO.FS.Handle)
    (after : Void IO.RealWorld) (atOffset : Nat → Void IO.RealWorld → Prop) : Prop :=
  openSource before = .ok h after ∧ Reads h ω atOffset ∧ atOffset 0 after

private theorem readOne_agrees {h : IO.FS.Handle} {ω τ : Stream}
    {left right : Nat → Void IO.RealWorld → Prop} {n : Nat} {w : Void IO.RealWorld}
    (a : ∃ bytes u, h.read (1 : USize) w = .ok bytes u ∧ 0 < bytes.size ∧ bytes.size ≤ 1 ∧
      (⟨bytes, 0, Nat.zero_le _⟩ : Compact.Cursor).view = slice ω n bytes.size ∧ left (n + bytes.size) u)
    (b : ∃ bytes u, h.read (1 : USize) w = .ok bytes u ∧ 0 < bytes.size ∧ bytes.size ≤ 1 ∧
      (⟨bytes, 0, Nat.zero_le _⟩ : Compact.Cursor).view = slice τ n bytes.size ∧ right (n + bytes.size) u) :
    slice ω n 1 = slice τ n 1 ∧ ∃ u, left (n+1) u ∧ right (n+1) u := by
  obtain ⟨x,u,ax,hx,bx,sx,l'⟩ := a
  obtain ⟨y,v,by',_,_,sy,r'⟩ := b
  have same := ax.symm.trans by'
  cases same
  have size : x.size = 1 := by omega
  exact ⟨by simpa only [size] using sx.symm.trans sy,u,by simpa only [size] using l',by simpa only [size] using r'⟩

/-- Two finite-prefix contracts at the same handle and full world agree
    up to the smaller guaranteed horizon. No reads beyond it are used. -/
theorem ReadsWithin.slice_eq {h : IO.FS.Handle} {ω τ : Stream} {left right : Nat → Void IO.RealWorld → Prop}
    {lo hi : Nat} (a : ReadsWithin h ω left lo) (b : ReadsWithin h τ right hi)
    {n k : Nat} {w : Void IO.RealWorld} (l : left n w) (r : right n w)
    (ha : n + k ≤ lo) (hb : n + k ≤ hi) : slice ω n k = slice τ n k := by
  induction k generalizing n w with
  | zero => rfl
  | succ k ih =>
    have positive : 0 < (1 : USize).toNat := by simp
    have h₁ : n + (1 : USize).toNat ≤ lo := by simp; omega
    have h₂ : n + (1 : USize).toNat ≤ hi := by simp; omega
    obtain ⟨one,u,l',r'⟩ := readOne_agrees
      (by simpa using a n w l 1 positive h₁) (by simpa using b n w r 1 positive h₂)
    have tail := ih l' r' (by omega) (by omega)
    rw [show k + 1 = 1 + k by omega]
    rw [← slice_append ω n 1 k, ← slice_append τ n 1 k, one, tail]

/-- With a fixed handle and world, successful read traces cannot realize
    different suffixes. This uses determinism of the Lean action and
    `Reads`' nonempty progress law, not a stochastic assumption. -/
theorem Reads.eq_from {h : IO.FS.Handle} {ω τ : Stream} {left right : Nat → Void IO.RealWorld → Prop}
    (a : Reads h ω left) (b : Reads h τ right) {n : Nat} {w : Void IO.RealWorld}
    (l : left n w) (r : right n w) (k : Nat) : ω (n + k) = τ (n + k) := by
  have eq := ReadsWithin.slice_eq (k := k+1) (a.restrict _ : ReadsWithin h ω left (n+k+1))
    (b.restrict _ : ReadsWithin h τ right (n+k+1)) l r (by omega) (by omega)
  rw [← slice_append ω n k 1, ← slice_append τ n k 1] at eq
  have last := List.append_inj eq (by simp)
  simpa [slice] using last.2

/-- A successful ideal source open determines its stream from the full
    entry world. A fixed entry world cannot encode fresh entropy. -/
theorem Opens.stream_eq {ω τ : Stream} {w u v : Void IO.RealWorld} {h k : IO.FS.Handle}
    {left right : Nat → Void IO.RealWorld → Prop}
    (a : Opens ω w h u left) (b : Opens τ w k v right) : ω = τ := by
  have same := a.1.symm.trans b.1
  cases same
  funext i
  simpa only [Nat.zero_add] using a.2.1.eq_from b.2.1 a.2.2 b.2.2 i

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

/-- A sufficient bound on the physical head when the logical endpoint
    is `target`. If the bytes are already buffered, no read is required.
    Otherwise the last refill can fetch up to `cap - 1` extra bytes. -/
def readHorizon (cap target fetched : Nat) : Nat :=
  if target ≤ fetched then fetched else target + (cap - 1)

theorem le_readHorizon (cap target fetched : Nat) : fetched ≤ readHorizon cap target fetched := by
  unfold readHorizon
  split <;> omega

theorem readHorizon_buffered {cap target fetched : Nat} (h : target ≤ fetched) :
    readHorizon cap target fetched = fetched := if_pos h

theorem readHorizon_target_mono (cap fetched : Nat) {a b : Nat} (le : a ≤ b) :
    readHorizon cap a fetched ≤ readHorizon cap b fetched := by
  unfold readHorizon
  split <;> split <;> omega

/-- A later release can reuse the prefetched bytes from an earlier one.
    In particular, the prefetch allowance is not charged twice. -/
theorem readHorizon_chain {cap a b j k : Nat} (ordered : a ≤ b)
    (forward : j ≤ k) (within : k ≤ readHorizon cap a j) :
    readHorizon cap b k ≤ readHorizon cap b j := by
  unfold readHorizon at within ⊢
  split at within <;> split <;> split <;> omega

/-- For the fixed-size native driver, round up to the grid of possible
    physical heads measured from an empty session. -/
def roundedRefill4096 (target : Nat) : Nat := ((target + 4095) / 4096) * 4096

/-- On the fixed-refill grid, the general horizon never admits an extra
    refill. No read past the rounded endpoint is needed. -/
theorem RefillsWithin.ofRounded4096 {h ω offset target}
    (paths : RefillsWithin h ω offset 4096 (roundedRefill4096 target)) :
    RefillsWithin h ω (fun k w => offset k w ∧ k % 4096 = 0) 4096 (readHorizon 4096 target 0) := by
  intro n k w ⟨hw,aligned⟩ minSize maxSize fits
  obtain rfl := le_antisymm maxSize minSize
  have roundFits : k + 4096 ≤ roundedRefill4096 target := by
    unfold readHorizon at fits
    unfold roundedRefill4096
    split at fits <;> omega
  obtain ⟨u,path,atEnd⟩ := paths 4096 k w hw le_rfl le_rfl roundFits
  exact ⟨u,path,atEnd,by omega⟩

theorem readHorizon_refill {cap k n len : Nat} (need : 0 < n) (fits : len ≤ cap) :
    readHorizon cap (k+len+(n-len)) (k+len) ≤ readHorizon cap (k+n) k := by
  unfold readHorizon
  split <;> split <;> omega

/-- Finite-prefix execution with a shared physical read budget. The
    bound accounts only for prefetch at the final cursor. -/
def FollowsWithin (run : IO.FS.Handle → Compact.Cursor → EIO E (A × Compact.Cursor))
    (p : Sampling.Tape A) (cap : Nat) : Prop :=
  ∀ (h : IO.FS.Handle) (ω : Stream) (atOffset : Nat → Void IO.RealWorld → Prop)
    (limit : Nat), RefillsWithin h ω atOffset cap limit →
    ∀ i j c w, CursorAt ω i j c → atOffset j w →
    ∀ a (t : Sampling.Trace p a), slice ω i t.val.length = t.val → readHorizon cap (i + t.val.length) j ≤ limit →
    ∃ d u k, run h c w = .ok (a,d) u ∧ j ≤ k ∧ k ≤ readHorizon cap (i + t.val.length) j ∧
      CursorAt ω (i + t.val.length) k d ∧ atOffset k u

theorem ReadsWithin.mono {h ω offset lo hi} (reads : ReadsWithin h ω offset hi) (le : lo ≤ hi) :
    ReadsWithin h ω offset lo :=
  fun n w hw req positive within => reads n w hw req positive (within.trans le)

theorem refillRequest_toNat (n : Nat) : (USize.ofNat (min n 1048576)).toNat = min n 1048576 := by
  apply USize.toNat_ofNat_of_lt
  exact lt_of_le_of_lt (min_le_right ..) (lt_of_lt_of_le (by decide : 1048576 < 2^32) USize.le_size)

theorem ReadsWithin.refillPath {h ω offset limit} (reads : ReadsWithin h ω offset limit)
    (n k : Nat) (w : Void IO.RealWorld) (atStart : offset k w) (fits : k+n ≤ limit) :
    ∃ u, RefillPath h n w (slice ω k n) u ∧ offset (k+n) u := by
  induction n using Nat.strong_induction_on generalizing k w with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨w,.done w,by simpa using atStart⟩
    obtain ⟨bytes,v,call,positive,leReq,view,atNext⟩ :=
      reads k w atStart (USize.ofNat (min n 1048576)) (by rw [refillRequest_toNat]; omega)
        (by change k + (USize.ofNat (min n 1048576)).toNat ≤ limit; rw [refillRequest_toNat]; omega)
    rw [refillRequest_toNat] at leReq
    obtain ⟨u,path,atEnd⟩ := ih (n-bytes.size) (by omega) (k+bytes.size) v atNext (by omega)
    have total : bytes.size + (n-bytes.size) = n := by omega
    refine ⟨u,?_,by simpa only [Nat.add_assoc,total] using atEnd⟩
    have hpath := RefillPath.read call positive leReq path
    rwa [view,slice_append,total] at hpath

theorem ReadsWithin.refillsWithin {h ω offset limit} (reads : ReadsWithin h ω offset limit) (cap : Nat) :
    RefillsWithin h ω offset cap limit :=
  fun n k w hw _ _ fits => reads.refillPath n k w hw fits

theorem ReadsWithin.frame {h ω offset limit} (reads : ReadsWithin h ω offset limit)
    (P : Void IO.RealWorld → Prop)
    (preserve : ∀ req w bytes u, h.read req w = .ok bytes u → P w → P u) :
    ReadsWithin h ω (fun n w => offset n w ∧ P w) limit := by
  intro n w hw req positive within
  obtain ⟨bytes,u,call,nonempty,fit,slice,next⟩ := reads n w hw.1 req positive within
  exact ⟨bytes,u,call,nonempty,fit,slice,next,preserve req w bytes u call hw.2⟩

end OpenDP.Entropy
