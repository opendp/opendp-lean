import OpenDP

set_option warningAsError true

namespace OpenDP.Dynamic.Compact
open Sampling (Byte Sampler)

structure Cursor where
  bytes : ByteArray
  pos : Nat
  valid : pos ≤ bytes.size

def Cursor.view (c : Cursor) : List Byte :=
  (c.bytes.data.toList.drop c.pos).map fun b => ⟨b.toNat, b.toNat_lt⟩

def Cursor.read (c : Cursor) : Option (Byte × Cursor) :=
  if h : c.pos < c.bytes.size then
    let b := c.bytes[c.pos]
    some (⟨b.toNat,b.toNat_lt⟩, ⟨c.bytes,c.pos+1,h⟩)
  else none

def viewResult (r : Option (A × Cursor)) : Option (A × List Byte) :=
  r.map fun (a,c) => (a,c.view)

theorem read_refines (c : Cursor) :
    viewResult (c.read) = Sampling.readByte c.view := by
  unfold Cursor.read
  split
  next h =>
    have hl : c.pos < c.bytes.data.toList.length := by simpa [ByteArray.size_data] using h
    have he := List.drop_eq_getElem_cons hl
    unfold Cursor.view
    simp only [viewResult, Option.map_some, he, List.map_cons, Sampling.readByte]
    congr 2
  next h =>
    have hl : c.bytes.data.toList.length ≤ c.pos := by
      simpa [ByteArray.size_data] using Nat.le_of_not_gt h
    simp [viewResult, Cursor.view, List.drop_of_length_le hl, Sampling.readByte]

/-- A compact implementation of a logical sampler. The logical function is
    an index, used only by the refinement proof, not by run. This is an
    experiment in retaining existing list-level proofs without maintaining
    two executable algorithms in the runtime. -/
structure Impl (p : Sampler A) where
  run : Cursor → Option (A × Cursor)
  refines : ∀ c, viewResult (run c) = p.run c.view
  preserves : ∀ c a d, run c = some (a,d) → d.bytes = c.bytes ∧ c.pos ≤ d.pos

def Impl.pure (a : A) : Impl (Sampler.pure a) where
  run c := some (a,c)
  refines _ := rfl
  preserves c a d h := by
    cases h
    exact ⟨rfl, Nat.le_refl _⟩

def Impl.byte : Impl Sampler.byte where
  run := Cursor.read
  refines := read_refines
  preserves c a d h := by
    unfold Cursor.read at h
    split at h
    · cases h
      exact ⟨rfl, Nat.le_succ _⟩
    · contradiction

def Impl.bind {p : Sampler A} {f : A → Sampler B}
    (ip : Impl p) (ig : ∀ a, Impl (f a)) : Impl (p.bind f) where
  run c := do
    let (a,d) ← ip.run c
    (ig a).run d
  refines c := by
    have hp := ip.refines c
    change viewResult (ip.run c >>= fun (a,d) => (ig a).run d) =
      (p.run c.view >>= fun (a,s) => (f a).run s)
    cases h : ip.run c with
    | none =>
      simp [h, viewResult] at hp
      rw [← hp]
      rfl
    | some r =>
      obtain ⟨a,d⟩ := r
      simp only [h, viewResult, Option.map_some] at hp
      rw [← hp]
      exact (ig a).refines d
  preserves c b e h := by
    change (ip.run c >>= fun (a,d) => (ig a).run d) = some (b,e) at h
    cases hp : ip.run c with
    | none => simp [hp] at h
    | some r =>
      obtain ⟨a,d⟩ := r
      have hg : (ig a).run d = some (b,e) := by simpa [hp] using h
      have h₁ := ip.preserves c a d hp
      have h₂ := (ig a).preserves d b e hg
      exact ⟨h₂.1.trans h₁.1, Nat.le_trans h₁.2 h₂.2⟩

theorem Cursor.view_length (c : Cursor) :
    c.view.length = c.bytes.size - c.pos := by
  simp [Cursor.view, ByteArray.size_data]

theorem continuation_progress {body : S → Sampler (Sum A S)}
    (hb : Sampler.Progress body) (impl : ∀ s, Impl (body s))
    (s : S) (c d : Cursor) (t : S)
    (h : (impl s).run c = some (.inr t,d)) :
    d.view.length < c.view.length := by
  have hr := (impl s).refines c
  rw [h] at hr
  exact hb s c.view t d.view hr.symm

def loopRun {body : S → Sampler (Sum A S)}
    (hb : Sampler.Progress body) (impl : ∀ s, Impl (body s))
    (s : S) (c : Cursor) : Option (A × Cursor) :=
  match _h : (impl s).run c with
  | none => none
  | some (.inl a,d) => some (a,d)
  | some (.inr t,d) => loopRun hb impl t d
termination_by c.view.length
decreasing_by exact continuation_progress hb impl s c d t _h

theorem loop_refines {body : S → Sampler (Sum A S)}
    (hb : Sampler.Progress body) (impl : ∀ s, Impl (body s))
    (s : S) (c : Cursor) :
    viewResult (loopRun hb impl s c) = Sampler.loopRun body hb s c.view := by
  have hr := (impl s).refines c
  rw [loopRun, Sampler.loopRun]
  cases h : (impl s).run c with
  | none =>
    rw [h] at hr
    change none = (body s).run c.view at hr
    rw [← hr]
    rfl
  | some r =>
    obtain ⟨v,d⟩ := r
    rw [h] at hr
    change some (v,d.view) = (body s).run c.view at hr
    rw [← hr]
    cases v with
    | inl a => rfl
    | inr t => exact loop_refines hb impl t d
termination_by c.view.length
decreasing_by exact continuation_progress hb impl s c _ _ (by assumption)

theorem loop_preserves {body : S → Sampler (Sum A S)}
    (hb : Sampler.Progress body) (impl : ∀ s, Impl (body s))
    (s : S) (c e : Cursor) (a : A)
    (he : loopRun hb impl s c = some (a,e)) :
    e.bytes = c.bytes ∧ c.pos ≤ e.pos := by
  rw [loopRun] at he
  split at he
  next => contradiction
  next b d h =>
    cases he
    exact (impl s).preserves c (.inl a) e h
  next t d h =>
    have hd := (impl s).preserves c (.inr t) d h
    have hf := loop_preserves hb impl t d e a he
    exact ⟨hf.1.trans hd.1, Nat.le_trans hd.2 hf.2⟩
termination_by c.view.length
decreasing_by exact continuation_progress hb impl s c _ _ (by assumption)

def Impl.loop {body : S → Sampler (Sum A S)}
    (hb : Sampler.Progress body) (impl : ∀ s, Impl (body s)) (s : S) :
    Impl (Sampler.loop body hb s) where
  run := loopRun hb impl s
  refines c := loop_refines hb impl s c
  preserves c a d h := loop_preserves hb impl s c d a h

/-- A runtime driver retains unused entropy in a compact cursor. The prefix
    grows geometrically between retries, while individual OS reads are
    bounded. Environmental IO failures are not part of the ideal tape law. -/
def runBuffered {p : Sampler A} (ip : Impl p) (h : IO.FS.Handle)
    (initial : Cursor) : IO (A × Cursor) := do
  let mut c := initial
  repeat
    if let some r := ip.run c then return r
    let mut bytes := c.bytes.extract c.pos c.bytes.size
    let mut remaining := max 4096 bytes.size
    while remaining > 0 do
      let more ← h.read (USize.ofNat (min remaining 1048576))
      if more.isEmpty then throw (IO.userError "entropy source exhausted")
      bytes := bytes ++ more
      remaining := remaining - more.size
    c := ⟨bytes,0,Nat.zero_le _⟩

/-- Same sampler, now executing with constant-time packed byte reads. -/
def rr (x : Bool) : Impl (rrSampler x) :=
  Impl.byte.bind fun b => Impl.pure (rrEval x b)

/-- The existing randomized-response theorem applies without another
    probability proof, by refinement. -/
theorem rr_exec (x : Bool) (c : Cursor) :
    viewResult ((rr x).run c) = (rrSampler x).run c.view :=
  (rr x).refines c

/-- A refill model which retains the remaining suffix and all unread
    chunks on success, not only the returned value. -/
def replay (p : Sampler A) (xs : List Byte) :
    List (List Byte) → Option (A × List Byte)
  | [] => p.run xs
  | chunk :: chunks =>
    match p.run xs with
    | some (a,rest) => some (a,rest ++ (chunk :: chunks).flatten)
    | none => replay p (xs ++ chunk) chunks

theorem replay_eq (p : Sampler A) (xs : List Byte) (chunks : List (List Byte)) :
    replay p xs chunks = p.run (xs ++ chunks.flatten) := by
  induction chunks generalizing xs with
  | nil => simp [replay]
  | cons chunk chunks ih =>
    cases h : p.run xs with
    | none => simp [replay, h, ih, List.append_assoc]
    | some r =>
      obtain ⟨a,rest⟩ := r
      rw [replay,h,p.extend h]

#print axioms read_refines
#print axioms Impl.bind
#print axioms Impl.loop
#print axioms loop_refines
#print axioms rr_exec
#print axioms replay_eq
end OpenDP.Dynamic.Compact
