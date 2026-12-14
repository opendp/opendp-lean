module

public import Std
public meta import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.InformationTheory.Coding.Kraft
public meta import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP

namespace Sampling

abbrev Byte := Fin 256
abbrev Tape := StateT (List Byte) Option

def readByte : Tape Byte
  | [] => none
  | b :: rest => some (b, rest)

/-- Every successful tape evaluation has a consumed prefix, and its result
    depends only on that prefix. In particular no unconsumed byte is read. -/
def Causal (p : Tape α) : Prop :=
  ∀ xs a rest, p xs = some (a, rest) →
    ∃ used, xs = used ++ rest ∧ ∀ tail, p (used ++ tail) = some (a, tail)

theorem byte_causal : Causal readByte := by
  intro xs a rest h
  cases xs with
  | nil => simp [readByte] at h
  | cons b xs =>
    change some (b, xs) = some (a, rest) at h
    cases h
    exact ⟨[a], rfl, fun _ => rfl⟩

/-- A minimal successful trace consumes exactly all of its input. -/
def Trace (p : Tape α) (a : α) := { u : List Byte // p u = some (a, []) }

theorem trace_extend (hp : Causal p) (u : Trace p a) (v : List Byte) :
    p (u.val ++ v) = some (a, v) := by
  obtain ⟨w, hw, h⟩ := hp u.val a [] u.property
  have he : u.val = w := by simpa using hw
  rw [he]
  exact h v

/-- Successful sequential execution is exactly concatenation of successful
    traces, with a unique intermediate result and split point. -/
noncomputable def traceBindEquiv (p : Tape α) (f : α → Tape β) (b : β)
    (hp : Causal p) : (Σ a, Trace p a × Trace (f a) b) ≃ Trace (p >>= f) b := by
  let concat : (Σ a, Trace p a × Trace (f a) b) → Trace (p >>= f) b :=
    fun ⟨a, u, v⟩ => ⟨u.val ++ v.val, by
      change (p (u.val ++ v.val) >>= fun (a, s) => f a s) = _
      rw [trace_extend hp u v.val]
      exact v.property⟩
  refine Equiv.ofBijective concat ⟨?_, ?_⟩
  · rintro ⟨a, u, v⟩ ⟨a', u', v'⟩ h
    have he : u.val ++ v.val = u'.val ++ v'.val := congrArg Subtype.val h
    have hpair : (a, v.val) = (a', v'.val) := by
      apply Option.some.inj
      rw [← trace_extend hp u v.val, ← trace_extend hp u' v'.val, he]
    have ha : a = a' := congrArg Prod.fst hpair
    have hv : v.val = v'.val := congrArg Prod.snd hpair
    have he' : u.val ++ v'.val = u'.val ++ v'.val :=
      (congrArg (fun tail => u.val ++ tail) hv.symm).trans he
    have hu : u.val = u'.val := List.append_cancel_right he'
    subst a'
    have eu : u = u' := Subtype.ext hu
    have ev : v = v' := Subtype.ext hv
    cases eu
    cases ev
    rfl
  · intro w
    have hw := w.property
    change (p w.val >>= fun (a, s) => f a s) = some (b, []) at hw
    cases h : p w.val with
    | none => simp [h] at hw
    | some pair =>
      obtain ⟨a, s⟩ := pair
      have hv : f a s = some (b, []) := by simpa [h] using hw
      obtain ⟨u, hu, hs⟩ := hp w.val a s h
      have ht : p u = some (a, []) := by simpa using hs []
      exact ⟨⟨a, ⟨u, ht⟩, ⟨s, hv⟩⟩, Subtype.ext hu.symm⟩

noncomputable def weight (u : List Byte) : ℝ≥0∞ := (1 / 256) ^ u.length

theorem weight_append (u v : List Byte) : weight (u ++ v) = weight u * weight v := by
  simp [weight, List.length_append, pow_add]

/-- The SLang-compatible mass function. No normalization assumption. -/
noncomputable def denote (p : Tape α) (a : α) : ℝ≥0∞ :=
  ∑' u : Trace p a, weight u.val

theorem denote_bind (p : Tape α) (f : α → Tape β) (hp : Causal p) (b : β) :
    denote (p >>= f) b = ∑' a, denote p a * denote (f a) b := by
  let e := traceBindEquiv p f b hp
  calc
    _ = ∑' t : Σ a, Trace p a × Trace (f a) b, weight (e t).val :=
      (e.tsum_eq (fun t => weight t.val)).symm
    _ = ∑' t : Σ a, Trace p a × Trace (f a) b, weight t.2.1.val * weight t.2.2.val := by
      apply tsum_congr
      rintro ⟨a, u, v⟩
      exact weight_append u.val v.val
    _ = _ := by
      rw [tsum_sigma']
      apply tsum_congr
      intro a
      rw [tsum_prod']
      simp only [denote, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

theorem denote_pure [DecidableEq α] (a b : α) :
    denote (pure a : Tape α) b = if b = a then 1 else 0 := by
  classical
  by_cases h : b = a
  · subst b
    rw [ite_eq_left rfl, denote]
    let u : Trace (pure a : Tape α) a := ⟨[], rfl⟩
    rw [tsum_eq_single u]
    · simp [u, weight]
    · intro v hv
      exfalso
      apply hv
      apply Subtype.ext
      have he := v.property
      change some (a, v.val) = some (a, []) at he
      exact congrArg Prod.snd (Option.some.inj he)
  · rw [ite_eq_right h, denote]
    apply tsum_eq_zero_iff.mpr
    intro u
    exfalso
    apply h
    have he := u.property
    change some (a, u.val) = some (b, []) at he
    exact (congrArg Prod.fst (Option.some.inj he)).symm

theorem denote_readByte (a : Byte) : denote readByte a = 1 / 256 := by
  classical
  let u : Trace readByte a := ⟨[a], rfl⟩
  rw [denote, tsum_eq_single u]
  · simp [u, weight]
  · intro v hv
    exfalso
    apply hv
    apply Subtype.ext
    have he := v.property
    cases h : v.val with
    | nil => simp [h, readByte] at he
    | cons b xs =>
      rw [h] at he
      change some (b, xs) = some (a, []) at he
      have hp := Option.some.inj he
      have hb : b = a := congrArg Prod.fst hp
      have hx : xs = [] := congrArg Prod.snd hp
      simp [u, hb, hx]



/-- Each minimal successful input has a unique output; across all outputs
    minimal successful inputs form a prefix-free code. -/
noncomputable def Successful (p : Tape α) : Set (List Byte) :=
  {xs | ∃ a, p xs = some (a, [])}

theorem successful_prefixFree (p : Tape α) (hp : Causal p) :
    InformationTheory.IsPrefixFree (Successful p) := by
  intro u hu v hv huv
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  obtain ⟨tail, ht⟩ := huv
  have he := trace_extend hp (⟨u, ha⟩ : Trace p a) tail
  rw [ht, hb] at he
  have hnil : tail = [] := (congrArg Prod.snd (Option.some.inj he)).symm
  subst tail
  simpa using ht

noncomputable def successfulEquiv (p : Tape α) :
    (Σ a, Trace p a) ≃ Successful p := by
  refine Equiv.ofBijective (fun t => ⟨t.2.val, t.1, t.2.property⟩) ⟨?_, ?_⟩
  · rintro ⟨a,u⟩ ⟨b,v⟩ h
    have he : u.val = v.val := congrArg Subtype.val h
    have hab : a = b := by
      have hpair : (a, ([] : List Byte)) = (b, []) := by
        apply Option.some.inj
        rw [← u.property, ← v.property, he]
      exact congrArg Prod.fst hpair
    subst b
    have huv : u = v := Subtype.ext he
    cases huv
    rfl
  · intro u
    obtain ⟨a, ha⟩ := u.property
    exact ⟨⟨a, ⟨u.val, ha⟩⟩, rfl⟩

/-- Causality alone makes every sampler a subprobability distribution.
    Apply the existing Kraft inequality to all successful traces, not
    separately to the traces for each output. -/
theorem subprobability (p : Tape α) (hp : Causal p) : (∑' a, denote p a) ≤ 1 := by
  let e := successfulEquiv p
  have hk := (successful_prefixFree p hp).tsum_one_div_card_pow_length_le_one
  have hs := (successful_prefixFree p hp).summable_one_div_card_pow_length
  calc
    (∑' a, denote p a) = ∑' t : Σ a, Trace p a, weight t.2.val := by
      rw [tsum_sigma']
      rfl
    _ = ∑' u : Successful p, weight u.val := e.tsum_eq (fun u : Successful p => weight u.val)
    _ = ENNReal.ofReal (∑' u : Successful p,
          (1 / (Fintype.card Byte : ℝ)) ^ u.val.length) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
      apply tsum_congr
      intro u
      have hcard : (Fintype.card Byte : ℝ) = 256 := by norm_num [Byte]
      rw [hcard, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
      simp [weight]
    _ ≤ 1 := by
      simpa using ENNReal.ofReal_le_ofReal hk

end Sampling

namespace Compact
open Sampling (Byte)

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

theorem Cursor.view_length (c : Cursor) :
    c.view.length = c.bytes.size - c.pos := by
  simp [Cursor.view, ByteArray.size_data]

theorem Cursor.read_progress {c d : Cursor} {b : Byte}
    (h : c.read = some (b,d)) : d.view.length < c.view.length := by
  unfold Cursor.read at h
  split at h
  next hl =>
    cases h
    simp only [Cursor.view_length]
    omega
  next => contradiction

/-- Compaction discards precisely the consumed prefix of the byte array. -/
theorem Cursor.unread_data (c : Cursor) :
    (c.bytes.extract c.pos c.bytes.size).data.toList = c.bytes.data.toList.drop c.pos := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  apply List.take_of_length_le
  simp [ByteArray.size_data]

/-- The actual byte-array refill preserves unread entropy in order. The
    additional array can contain any number of consecutive OS reads. -/
theorem Cursor.refill_view (c : Cursor) (more : ByteArray) :
    (⟨c.bytes.extract c.pos c.bytes.size ++ more,0,Nat.zero_le _⟩ : Cursor).view =
      c.view ++ (⟨more,0,Nat.zero_le _⟩ : Cursor).view := by
  simp only [Cursor.view,List.drop_zero,ByteArray.toList_data_append,
    Cursor.unread_data,List.map_append]

/-- A runtime driver retains unused entropy in a compact cursor. The prefix
    grows geometrically between retries, while individual OS reads are
    bounded. Environmental IO failures are not part of the ideal tape law. -/
def runBuffered (run : Cursor → Option (A × Cursor)) (h : IO.FS.Handle)
    (initial : Cursor) : IO (A × Cursor) := do
  let mut c := initial
  repeat
    if let some r := run c then return r
    let mut bytes := c.bytes.extract c.pos c.bytes.size
    let mut remaining := max 4096 bytes.size
    while remaining > 0 do
      let more ← h.read (USize.ofNat (min remaining 1048576))
      if more.isEmpty then throw (IO.userError "entropy source exhausted")
      bytes := bytes ++ more
      remaining := remaining - more.size
    c := ⟨bytes,0,Nat.zero_le _⟩


/-- A canonical representation of a finite tape, used only to define its law. -/
def cursor (xs : List Byte) : Cursor :=
  ⟨⟨(xs.map fun b => UInt8.ofNatLT b.val b.isLt).toArray⟩, 0, Nat.zero_le _⟩

@[simp] theorem view_cursor (xs : List Byte) : (cursor xs).view = xs := by
  simp [cursor, Cursor.view, List.map_map, Function.comp_def]

/-- A successful compact execution consumes a prefix. The same prefix
    yields the same result on any cursor with any remaining suffix.
    This also makes execution independent of the buffer representation. -/
def Causal (run : Cursor → Option (A × Cursor)) : Prop :=
  ∀ c a d, run c = some (a,d) →
    ∃ used, c.view = used ++ d.view ∧
      ∀ e tail, e.view = used ++ tail →
        ∃ f, run e = some (a,f) ∧ f.view = tail

structure Sampler (A : Type) where
  run : Cursor → Option (A × Cursor)
  causal : Causal run

namespace Sampler

/-- The logical tape is an observation of execution, not a second program. -/
def logical (p : Sampler A) : Sampling.Tape A :=
  fun xs => viewResult (p.run (cursor xs))

theorem logical_causal (p : Sampler A) : Sampling.Causal p.logical := by
  intro xs a rest h
  change viewResult (p.run (cursor xs)) = some (a,rest) at h
  cases hr : p.run (cursor xs) with
  | none => simp [hr, viewResult] at h
  | some r =>
    obtain ⟨b,d⟩ := r
    simp only [hr, viewResult, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hab,hrest⟩ := h
    subst a
    subst rest
    obtain ⟨used,hu,ht⟩ := p.causal (cursor xs) b d hr
    refine ⟨used, by simpa using hu, ?_⟩
    intro tail
    obtain ⟨f,hf,hv⟩ := ht (cursor (used ++ tail)) tail (by simp)
    simp [logical, viewResult, hf, hv]

theorem refines (p : Sampler A) (c : Cursor) :
    viewResult (p.run c) = p.logical c.view := by
  change viewResult (p.run c) = viewResult (p.run (cursor c.view))
  cases hc : p.run c with
  | none =>
    cases hd : p.run (cursor c.view) with
    | none => rfl
    | some r =>
      obtain ⟨a,d⟩ := r
      obtain ⟨used,hu,ht⟩ := p.causal (cursor c.view) a d hd
      obtain ⟨f,hf,_⟩ := ht c d.view (by simpa using hu)
      rw [hc] at hf
      contradiction
  | some r =>
    obtain ⟨a,d⟩ := r
    obtain ⟨used,hu,ht⟩ := p.causal c a d hc
    obtain ⟨f,hf,hv⟩ := ht (cursor c.view) d.view (by simpa using hu)
    simp [viewResult, hf, hv]

/-- Pure and byte consume zero and one byte, respectively. -/
def pure (a : A) : Sampler A :=
  ⟨fun c => some (a,c), by
    intro c b d h
    cases h
    exact ⟨[], rfl, fun e tail ht => ⟨e,rfl,by simpa using ht⟩⟩⟩

def byte : Sampler Byte :=
  ⟨Cursor.read, by
    intro c a d h
    have hr := read_refines c
    rw [h] at hr
    have he : Sampling.readByte c.view = some (a,d.view) := hr.symm
    obtain ⟨u,hu,ht⟩ := Sampling.byte_causal c.view a d.view he
    refine ⟨u,hu,?_⟩
    intro e tail hv
    have hread := read_refines e
    rw [hv, ht tail] at hread
    cases he' : e.read with
    | none => simp [he', viewResult] at hread
    | some r =>
      obtain ⟨b,f⟩ := r
      simp only [he', viewResult, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hread
      obtain ⟨rfl,hv'⟩ := hread
      exact ⟨f,rfl,hv'⟩⟩

def bind (p : Sampler A) (f : A → Sampler B) : Sampler B :=
  ⟨fun c => do let (a,d) ← p.run c; (f a).run d, by
    intro c b e h
    change (p.run c >>= fun (a,d) => (f a).run d) = some (b,e) at h
    cases hp : p.run c with
    | none => simp [hp] at h
    | some r =>
      obtain ⟨a,d⟩ := r
      have hg : (f a).run d = some (b,e) := by simpa [hp] using h
      obtain ⟨u,hu,ht⟩ := p.causal c a d hp
      obtain ⟨v,hv,hs⟩ := (f a).causal d b e hg
      refine ⟨u ++ v, by rw [hu,hv,List.append_assoc], ?_⟩
      intro c' tail hc
      obtain ⟨d',hd',hview⟩ := ht c' (v ++ tail) (by simpa [List.append_assoc] using hc)
      obtain ⟨e',he',hv'⟩ := hs d' tail hview
      exact ⟨e',by simp [hd',he'],hv'⟩⟩

instance : Monad Sampler where
  pure := pure
  bind := bind

theorem logical_bind (p : Sampler A) (f : A → Sampler B) :
    (p.bind f).logical = p.logical >>= fun a => (f a).logical := by
  funext xs
  let c := cursor xs
  change viewResult (p.run c >>= fun (a,d) => (f a).run d) =
    (p.logical xs >>= fun (a,s) => (f a).logical s)
  have hp := p.refines c
  rw [show c.view = xs from view_cursor xs] at hp
  cases h : p.run c with
  | none =>
    simp [h,viewResult] at hp
    rw [← hp]
    rfl
  | some r =>
    obtain ⟨a,d⟩ := r
    simp only [h,viewResult,Option.map_some] at hp
    rw [← hp]
    exact (f a).refines d

noncomputable def law (p : Sampler A) : A → ℝ≥0∞ :=
  Sampling.denote p.logical

theorem law_bind (p : Sampler A) (f : A → Sampler B) (b : B) :
    (p.bind f).law b = ∑' a, p.law a * (f a).law b := by
  unfold law
  rw [logical_bind]
  exact Sampling.denote_bind p.logical (fun a => (f a).logical) p.logical_causal b

/-- Continuing iterations must consume entropy, so finite execution is total. -/
def Progress (body : S → Sampler (Sum A S)) : Prop :=
  ∀ s c t d, (body s).run c = some (.inr t,d) →
    d.view.length < c.view.length

def loopRun (body : S → Sampler (Sum A S)) (h : Progress body)
    (s : S) (c : Cursor) : Option (A × Cursor) :=
  match _h : (body s).run c with
  | none => none
  | some (.inl a,d) => some (a,d)
  | some (.inr t,d) => loopRun body h t d
termination_by c.view.length
decreasing_by exact h s c t d _h

theorem loop_causal (body : S → Sampler (Sum A S)) (h : Progress body)
    (s : S) (c : Cursor) (a : A) (e : Cursor)
    (he : loopRun body h s c = some (a,e)) :
    ∃ used, c.view = used ++ e.view ∧
      ∀ c' tail, c'.view = used ++ tail →
        ∃ e', loopRun body h s c' = some (a,e') ∧ e'.view = tail := by
  rw [loopRun] at he
  split at he
  next => contradiction
  next b d hb =>
    cases he
    obtain ⟨u,hu,ht⟩ := (body s).causal c (.inl a) e hb
    refine ⟨u,hu,?_⟩
    intro c' tail hc
    obtain ⟨e',he',hv⟩ := ht c' tail hc
    exact ⟨e',by rw [loopRun,he'],hv⟩
  next t d hb =>
    obtain ⟨u,hu,ht⟩ := (body s).causal c (.inr t) d hb
    obtain ⟨v,hv,hs⟩ := loop_causal body h t d a e he
    refine ⟨u ++ v,by rw [hu,hv,List.append_assoc],?_⟩
    intro c' tail hc
    obtain ⟨d',hd',hview⟩ := ht c' (v ++ tail) (by simpa [List.append_assoc] using hc)
    obtain ⟨e',he',hv'⟩ := hs d' tail hview
    exact ⟨e',by rw [loopRun,hd']; exact he',hv'⟩
termination_by c.view.length
decreasing_by exact h s c _ _ (by assumption)

def loop (body : S → Sampler (Sum A S)) (h : Progress body) (s : S) : Sampler A :=
  ⟨loopRun body h s, fun c a e he => loop_causal body h s c a e he⟩

theorem law_pure [DecidableEq A] (a b : A) :
    (pure a).law b = if b = a then 1 else 0 := by
  have he : (pure a).logical = (Pure.pure a : Sampling.Tape A) := by
    funext xs
    change some (a,(cursor xs).view) = some (a,xs)
    rw [view_cursor]
  unfold law
  rw [he]
  exact Sampling.denote_pure a b

theorem law_byte (b : Byte) : byte.law b = 1 / 256 := by
  have he : byte.logical = Sampling.readByte := by
    funext xs
    change viewResult ((cursor xs).read) = _
    rw [read_refines,view_cursor]
  unfold law
  rw [he]
  exact Sampling.denote_readByte b

def Normalized (p : Sampler A) : Prop := ∑' a, p.law a = 1

theorem subprobability (p : Sampler A) : (∑' a, p.law a) ≤ 1 :=
  Sampling.subprobability p.logical p.logical_causal

/-- Finite refill retains the unused suffix and all later unread chunks. -/
def replay (p : Sampler A) (xs : List Byte) :
    List (List Byte) → Option (A × List Byte)
  | [] => p.logical xs
  | chunk :: chunks =>
    match p.logical xs with
    | some (a,rest) => some (a,rest ++ (chunk :: chunks).flatten)
    | none => replay p (xs ++ chunk) chunks

theorem extend (p : Sampler A) {xs rest : List Byte} {a : A}
    (h : p.logical xs = some (a,rest)) (tail : List Byte) :
    p.logical (xs ++ tail) = some (a,rest ++ tail) := by
  obtain ⟨used,hu,hs⟩ := p.logical_causal xs a rest h
  rw [hu,List.append_assoc]
  exact hs _

theorem replay_eq (p : Sampler A) (xs : List Byte) (chunks : List (List Byte)) :
    replay p xs chunks = p.logical (xs ++ chunks.flatten) := by
  induction chunks generalizing xs with
  | nil => simp [replay]
  | cons chunk chunks ih =>
    cases h : p.logical xs with
    | none => simp [replay,h,ih,List.append_assoc]
    | some r =>
      obtain ⟨a,rest⟩ := r
      rw [replay,h,p.extend h]

theorem normalized_bind (p : Sampler A) (f : A → Sampler B)
    (hp : p.Normalized) (hf : ∀ a, (f a).Normalized) :
    (p.bind f).Normalized := by
  change (∑' b, (p.bind f).law b) = 1
  simp only [law_bind]
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_left, show ∀ a, (∑' b, (f a).law b) = 1 from hf, mul_one]
  exact hp

/-- Geometric count of low bytes before the first high byte. -/
def geomBody (n : Nat) : Sampler (Sum Nat Nat) :=
  byte.bind fun b => pure (if b.val < 128 then .inr (n+1) else .inl n)

theorem geomProgress : Progress geomBody := by
  intro n c t d h
  change (c.read >>= fun (b,e) =>
    some ((if b.val < 128 then Sum.inr (n+1) else Sum.inl n),e)) =
      some (.inr t,d) at h
  cases hr : c.read with
  | none => simp [hr] at h
  | some r =>
    obtain ⟨b,e⟩ := r
    have he : (if b.val < 128 then Sum.inr (n+1) else Sum.inl n,e) =
        (.inr t,d) := Option.some.inj (by simpa [hr] using h)
    have hd : e = d := congrArg Prod.snd he
    subst d
    exact Cursor.read_progress hr

def geomFrom (n : Nat) : Sampler Nat := loop geomBody geomProgress n

def geom : Sampler Nat := geomFrom 0

theorem geomFrom_run (n : Nat) (c : Cursor) :
    (geomFrom n).run c =
      (c.read >>= fun (b,d) =>
        if b.val < 128 then (geomFrom (n+1)).run d else some (n,d)) := by
  change loopRun geomBody geomProgress n c = _
  rw [loopRun]
  cases hr : c.read with
  | none =>
    have hbody : (geomBody n).run c = none := by
      change (c.read >>= fun (b,e) =>
        some ((if b.val < 128 then Sum.inr (n+1) else Sum.inl n),e)) = none
      rw [hr]
      rfl
    rw [hbody]
    rfl
  | some r =>
    obtain ⟨b,d⟩ := r
    have hbody : (geomBody n).run c =
        some ((if b.val < 128 then Sum.inr (n+1) else Sum.inl n),d) := by
      change (c.read >>= fun (b,e) =>
        some ((if b.val < 128 then Sum.inr (n+1) else Sum.inl n),e)) = _
      rw [hr]
      rfl
    by_cases hb : b.val < 128
    · rw [ite_eq_left hb] at hbody
      rw [hbody]
      simp [hb,geomFrom,loop]
    · rw [ite_eq_right hb] at hbody
      rw [hbody]
      simp [hb]

theorem geomFrom_ge (n : Nat) (c : Cursor) (k : Nat) (d : Cursor)
    (h : (geomFrom n).run c = some (k,d)) : n ≤ k := by
  rw [geomFrom_run] at h
  cases hr : c.read with
  | none => simp [hr] at h
  | some r =>
    obtain ⟨b,e⟩ := r
    by_cases hb : b.val < 128
    · have he : (geomFrom (n+1)).run e = some (k,d) := by simpa [hr,hb] using h
      have hh := geomFrom_ge (n+1) e k d he
      omega
    · have he : n = k ∧ e = d := by simpa [hr,hb] using h
      omega
termination_by c.view.length
decreasing_by exact Cursor.read_progress hr

theorem geomFrom_below (n k : Nat) (h : k < n) : (geomFrom n).law k = 0 := by
  unfold law Sampling.denote
  apply tsum_eq_zero_iff.mpr
  intro u
  exfalso
  have hu := u.property
  change viewResult ((geomFrom n).run (cursor u.val)) = some (k,[]) at hu
  cases hr : (geomFrom n).run (cursor u.val) with
  | none => simp [hr,viewResult] at hu
  | some r =>
    obtain ⟨a,d⟩ := r
    simp only [hr,viewResult,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hu
    have hh := geomFrom_ge n (cursor u.val) a d hr
    omega

theorem byte_half : (128 : ℝ≥0∞) * (256 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  have ht : (2 : ℝ≥0∞) * 2⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc
    _ = ((128 : ℝ≥0∞) * (2 * 2⁻¹)) * 256⁻¹ := by rw [ht,mul_one]
    _ = ((128 : ℝ≥0∞)*2) * 256⁻¹ * 2⁻¹ := by ac_rfl
    _ = _ := by
      rw [show (128 : ℝ≥0∞)*2 = 256 by norm_num,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]

set_option maxRecDepth 4096 in
theorem geomFrom_step (n k : Nat) :
    (geomFrom n).law k =
      (2 : ℝ≥0∞)⁻¹ * (geomFrom (n+1)).law k + (if k = n then 2⁻¹ else 0) := by
  have he : (geomFrom n).logical =
      (byte.bind fun b => if b.val < 128 then geomFrom (n+1) else pure n).logical := by
    funext xs
    unfold logical
    rw [geomFrom_run]
    change viewResult ((cursor xs).read >>= fun (b,d) =>
        if b.val < 128 then (geomFrom (n+1)).run d else some (n,d)) =
      viewResult ((cursor xs).read >>= fun (b,d) =>
        (if b.val < 128 then geomFrom (n+1) else pure n).run d)
    cases hr : (cursor xs).read with
    | none => rfl
    | some r =>
      obtain ⟨b,d⟩ := r
      by_cases hb : b.val < 128 <;> simp [hb,pure]
  have hl : (geomFrom n).law k =
      (byte.bind fun b => if b.val < 128 then geomFrom (n+1) else pure n).law k := by
    unfold law
    rw [he]
  rw [hl,law_bind]
  have hf (b : Byte) :
      (if b.val < 128 then geomFrom (n+1) else pure n).law k =
        if b.val < 128 then (geomFrom (n+1)).law k else if k = n then 1 else 0 := by
    by_cases hb : b.val < 128 <;> simp [hb,law_pure]
  simp only [law_byte,hf,tsum_fintype,mul_ite]
  rw [Finset.sum_ite,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have h₁ : (Finset.univ.filter fun b : Byte => b.val < 128).card = 128 := by decide
  have h₂ : (Finset.univ.filter fun b : Byte => ¬ b.val < 128).card = 128 := by decide
  rw [h₁,h₂]
  by_cases hk : k = n <;> simp [hk,← mul_assoc,byte_half]

theorem geomFrom_law (n k : Nat) :
    (geomFrom n).law (n+k) = ((2 : ℝ≥0∞)⁻¹)^(k+1) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.add_zero,geomFrom_step,geomFrom_below (n+1) n (by omega)]
    simp
  | succ k ih =>
    rw [geomFrom_step,show n+(k+1) = n+1+k by omega,ih]
    have hn : n+1+k ≠ n := by omega
    simp [hn,pow_succ']

theorem geom_law (k : Nat) : geom.law k = ((2 : ℝ≥0∞)⁻¹)^(k+1) := by
  simpa [geom] using geomFrom_law 0 k

theorem geom_normalized : geom.Normalized := by
  change (∑' k, geom.law k) = 1
  simp only [geom_law,ENNReal.tsum_geometric_add_one,ENNReal.one_sub_inv_two,inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem geom_two_succ (k : Nat) : 2 * geom.law (k+1) = geom.law k := by
  simp only [geom_law]
  rw [pow_succ',← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]

theorem pure_normalized (a : A) : (pure a).Normalized := by
  classical
  change (∑' b, (pure a).law b) = 1
  simp only [law_pure]
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    simp [hb]

/-- Independent product uses the same entropy stream, consuming disjoint prefixes. -/
def pair (p : Sampler A) (q : Sampler B) : Sampler (A × B) :=
  p.bind fun a => q.bind fun b => pure (a,b)

theorem pair_normalized (p : Sampler A) (q : Sampler B)
    (hp : p.Normalized) (hq : q.Normalized) : (pair p q).Normalized :=
  normalized_bind _ _ hp fun _ =>
    normalized_bind _ _ hq fun _ => pure_normalized _

theorem pair_law (p : Sampler A) (q : Sampler B) (a : A) (b : B) :
    (pair p q).law (a,b) = p.law a * q.law b := by
  classical
  unfold pair
  rw [law_bind]
  rw [tsum_eq_single a]
  · rw [law_bind, tsum_eq_single b]
    · simp [law_pure]
    · intro b' hb
      simp [law_pure, Ne.symm hb]
  · intro a' ha
    rw [law_bind]
    simp [law_pure, Ne.symm ha]

/-- Deterministic mapping needs no additional entropy. -/
def map (f : A → B) (p : Sampler A) : Sampler B :=
  p.bind fun a => pure (f a)

theorem map_normalized (f : A → B) (p : Sampler A) (hp : p.Normalized) :
    (map f p).Normalized :=
  normalized_bind _ _ hp fun _ => pure_normalized _

/-- The law of a bijective change of coordinates. -/
theorem map_equiv_law (e : A ≃ B) (p : Sampler A) (b : B) :
    (map e p).law b = p.law (e.symm b) := by
  classical
  unfold map
  rw [law_bind, tsum_eq_single (e.symm b)]
  · simp [law_pure]
  · intro a ha
    have hb : b ≠ e a := fun h => ha (e.injective (by simpa using h.symm))
    simp [law_pure, hb]

/-- Unfold a probabilistic loop once, at the level of laws. The
    implementation and its finite-tape progress proof are unchanged. -/
theorem loop_law (body : S → Sampler (Sum A S)) (h : Progress body)
    (s : S) (a : A) :
    (loop body h s).law a =
      ∑' z, (body s).law z * (match z with
        | .inl b => pure b
        | .inr t => loop body h t).law a := by
  let next : Sum A S → Sampler A := fun
    | .inl b => pure b
    | .inr t => loop body h t
  have he : (loop body h s).logical = ((body s).bind next).logical := by
    funext xs
    unfold logical
    change viewResult (loopRun body h s (cursor xs)) =
      viewResult ((body s).run (cursor xs) >>= fun (z,d) => (next z).run d)
    rw [loopRun]
    cases hr : (body s).run (cursor xs) with
    | none => rfl
    | some r =>
      obtain ⟨z,d⟩ := r
      cases z <;> rfl
  change (loop body h s).law a = ∑' z, (body s).law z * (next z).law a
  rw [← law_bind]
  unfold law
  rw [he]

/-- Unfold a loop whose control decision is a deterministic map of a draw.
    This avoids a second proof of the executable loop recurrence for each coin. -/
theorem loop_map_law (p : S → Sampler B) (f : S → B → Sum A S)
    (h : Progress (fun s => map (f s) (p s))) (s : S) (a : A) :
    (loop (fun s => map (f s) (p s)) h s).law a =
      ∑' b, (p s).law b * (match f s b with
        | .inl v => pure v
        | .inr t => loop (fun s => map (f s) (p s)) h t).law a := by
  classical
  conv_lhs => rw [loop_law]
  simp only [map, law_bind]
  simp_rw [← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm]
  apply tsum_congr
  intro b
  rw [ENNReal.tsum_mul_left, tsum_eq_single (f s b)]
  · simp [law_pure]
  · intro z hz
    simp [law_pure,hz]

/-- Subsequent sampler actions cannot undo consumption by the first draw. -/
theorem bind_left_consumes (p : Sampler A) (f : A → Sampler B)
    (hp : ∀ c a d, p.run c = some (a,d) → d.view.length < c.view.length)
    (c : Cursor) (b : B) (e : Cursor)
    (h : (p.bind f).run c = some (b,e)) : e.view.length < c.view.length := by
  change (p.run c >>= fun (a,d) => (f a).run d) = some (b,e) at h
  cases hr : p.run c with
  | none => simp [hr] at h
  | some v =>
    obtain ⟨a,d⟩ := v
    have he : (f a).run d = some (b,e) := by simpa [hr] using h
    obtain ⟨used,hu,_⟩ := (f a).causal d b e he
    have hle : e.view.length ≤ d.view.length := by rw [hu,List.length_append]; omega
    exact hle.trans_lt (hp c a d hr)

/-- Restart on rejection. Only rejected executions are required to consume
    entropy; successful executions may return without reading. -/
def retry (p : Sampler (Sum A Unit)) (h : Progress (fun _ : Unit => p)) :
    Sampler A := loop (fun _ => p) h ()

private theorem sum_unit (f : Sum A Unit → ℝ≥0∞) :
    (∑' z, f z) = (∑' a, f (.inl a)) + f (.inr ()) := by
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  simp

theorem retry_step (p : Sampler (Sum A Unit))
    (h : Progress (fun _ : Unit => p)) (a : A) :
    (retry p h).law a =
      p.law (.inl a) + p.law (.inr ()) * (retry p h).law a := by
  classical
  unfold retry
  conv_lhs => rw [loop_law, sum_unit]
  rw [tsum_eq_single a]
  · simp [law_pure]
  · intro b hb
    simp [law_pure, Ne.symm hb]

/-- A loop that consumes entropy on every successful step consumes entropy
    on every successful execution. Useful when composing variable-length coins. -/
theorem loop_consumes (body : S → Sampler (Sum A S)) (h : Progress body)
    (hc : ∀ s c z d, (body s).run c = some (z,d) → d.view.length < c.view.length)
    (s : S) (c : Cursor) (a : A) (d : Cursor)
    (hr : (loop body h s).run c = some (a,d)) :
    d.view.length < c.view.length := by
  change loopRun body h s c = some (a,d) at hr
  rw [loopRun] at hr
  split at hr
  next => contradiction
  next b e hb =>
    cases hr
    exact hc s c (.inl a) d hb
  next t e hb =>
    exact (loop_consumes body h hc t e a d hr).trans (hc s c (.inr t) e hb)
termination_by c.view.length
decreasing_by exact h s c _ _ (by assumption)

theorem law_le_one (p : Sampler A) (a : A) : p.law a ≤ 1 :=
  (le_tsum p.law a).trans p.subprobability

private theorem finite_of_le_one {x : ℝ≥0∞} (h : x ≤ 1) : x ≠ ∞ :=
  ne_top_of_le_ne_top (by simp) h

/-- The retry law is the accepted one-step mass divided by the probability
    of acceptance. This theorem does not require the proposal to be
    normalized: normalization is handled separately. -/
theorem retry_law (p : Sampler (Sum A Unit))
    (h : Progress (fun _ : Unit => p)) (hr : p.law (.inr ()) < 1) (a : A) :
    ((retry p h).law a).toReal =
      (p.law (.inl a)).toReal / (1 - (p.law (.inr ())).toReal) := by
  have hq := finite_of_le_one (law_le_one (retry p h) a)
  have ha := finite_of_le_one (law_le_one p (.inl a))
  have hb := finite_of_le_one (law_le_one p (.inr ()))
  have hm : p.law (.inr ()) * (retry p h).law a ≠ ∞ :=
    ENNReal.mul_ne_top hb hq
  have he := congrArg ENNReal.toReal (retry_step p h a)
  rw [ENNReal.toReal_add ha hm, ENNReal.toReal_mul] at he
  have hr' : (p.law (.inr ())).toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hb (by simp)).2 hr
  apply (eq_div_iff (by linarith : 1 - (p.law (.inr ())).toReal ≠ 0)).2
  nlinarith [he]

/-- Positive acceptance and normalized proposals imply almost-sure
    termination. No mechanism-specific trace enumeration is necessary. -/
theorem retry_normalized (p : Sampler (Sum A Unit))
    (h : Progress (fun _ : Unit => p)) (hp : p.Normalized)
    (hr : p.law (.inr ()) < 1) : (retry p h).Normalized := by
  let total := ∑' a, (retry p h).law a
  let accepted := ∑' a, p.law (.inl a)
  let rejected := p.law (.inr ())
  have htotal : total ≤ 1 := (retry p h).subprobability
  have hproposal : accepted + rejected = 1 := by
    change (∑' z, p.law z) = 1 at hp
    rw [sum_unit] at hp
    exact hp
  have hacc : accepted ≤ 1 := by
    calc accepted ≤ accepted + rejected := le_self_add
         _ = 1 := hproposal
  have hrej : rejected ≤ 1 := hr.le
  have hrec : total = accepted + rejected * total := by
    change (∑' a, (retry p h).law a) = _
    calc
      _ = ∑' a, (p.law (.inl a) + p.law (.inr ()) * (retry p h).law a) :=
        tsum_congr (retry_step p h)
      _ = _ := by rw [tsum_add, ENNReal.tsum_mul_left]
  have ht := finite_of_le_one htotal
  have ha := finite_of_le_one hacc
  have hb := finite_of_le_one hrej
  have hm := ENNReal.mul_ne_top hb ht
  have he := congrArg ENNReal.toReal hrec
  rw [ENNReal.toReal_add ha hm, ENNReal.toReal_mul] at he
  have hn := congrArg ENNReal.toReal hproposal
  rw [ENNReal.toReal_add ha hb, ENNReal.toReal_one] at hn
  have hr' : rejected.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hb (by simp)).2 hr
  have hz : (1 - rejected.toReal) * (total.toReal - 1) = 0 := by
    nlinarith [he, hn]
  have heq : total.toReal = 1 := by
    rcases mul_eq_zero.mp hz with hzero | hzero
    · linarith
    · linarith
  change total = 1
  rw [← ENNReal.ofReal_toReal ht, heq, ENNReal.ofReal_one]

/-- Independent homogeneous samples, with fixed public length. -/
def iid (p : Sampler A) : Nat → Sampler (List A)
  | 0 => pure []
  | n+1 => p.bind fun a => (iid p n).bind fun xs => pure (a :: xs)

theorem iid_normalized (p : Sampler A) (hp : p.Normalized) (n : Nat) :
    (iid p n).Normalized := by
  induction n with
  | zero => exact pure_normalized _
  | succ n ih => exact normalized_bind _ _ hp fun _ =>
      normalized_bind _ _ ih fun _ => pure_normalized _

def runBuffered (p : Sampler A) (h : IO.FS.Handle) (c : Cursor) :
    IO (A × Cursor) := Compact.runBuffered p.run h c

#print axioms law_bind
#print axioms subprobability
#print axioms normalized_bind
#print axioms loop
end Sampler
end Compact

open Compact (Sampler)

abbrev Law (A : Type) := A → ℝ≥0∞

noncomputable def Law.mass (p : Law A) (event : A → Bool) : ℝ≥0∞ :=
  ∑' a, if event a then p a else 0

/-- Pointwise domination of discrete laws implies domination of every event. -/
theorem Law.mass_le_mul (p q : Law A) (m : ℝ≥0∞)
    (h : ∀ a, p a ≤ m * q a) (event : A → Bool) :
    p.mass event ≤ m * q.mass event := by
  unfold Law.mass
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro a
  cases he : event a
  · simp [he]
  · simpa [he] using h a

/-- The event formulation includes all singleton events. -/
theorem Law.point_le_mul (p q : Law A) (m : ℝ≥0∞)
    (h : ∀ event, p.mass event ≤ m * q.mass event) (a : A) :
    p a ≤ m * q a := by
  classical
  have singleton (r : Law A) : r.mass (fun b => decide (b = a)) = r a := by
    unfold Law.mass
    rw [tsum_eq_single a]
    · simp
    · intro b hb
      simp [hb]
  simpa only [singleton] using h (fun b => decide (b = a))

/-- Deterministic postprocessing of a sampled value has exactly the
    pushforward law, including many-to-one functions. -/
theorem mass_bind_pure (p : Sampler A) (f : A → B) (event : B → Bool) :
    Law.mass (p.bind fun a => Sampler.pure (f a)).law event =
      Law.mass p.law (event ∘ f) := by
  classical
  unfold Law.mass
  calc
    _ = ∑' b, ∑' a, if event b then p.law a * (Sampler.pure (f a)).law b else 0 := by
      apply tsum_congr
      intro b
      rw [Sampler.law_bind]
      cases event b <;> simp
    _ = ∑' a, ∑' b, if event b then p.law a * (Sampler.pure (f a)).law b else 0 :=
      tsum_comm
    _ = _ := by
      apply tsum_congr
      intro a
      rw [tsum_eq_single (f a)]
      · simp [Sampler.law_pure]
      · intro b hb
        simp [Sampler.law_pure,hb]


end OpenDP
