module

public import Std
public meta import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.InformationTheory.Coding.Kraft

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP.Dynamic

/-- Reified interchange types; no registry or Cartesian product of types. -/
inductive Code where
  | nat
  | bool
  | f64Array
  | pair (left right : Code)
  deriving DecidableEq

abbrev Code.denote : Code → Type
  | .nat => Nat
  | .bool => Bool
  | .f64Array => FloatArray
  | .pair a b => a.denote × b.denote

structure Value where
  code : Code
  data : code.denote

def Value.as (v : Value) (c : Code) : Option c.denote :=
  if h : v.code = c then some (h ▸ v.data) else none

def Value.pair (a b : Value) : Value :=
  ⟨.pair a.code b.code, (a.data, b.data)⟩

def Value.first : Value → Option Value
  | ⟨.pair a _, (x, _)⟩ => some ⟨a, x⟩
  | _ => none

def Value.second : Value → Option Value
  | ⟨.pair _ b, (_, y)⟩ => some ⟨b, y⟩
  | _ => none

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

theorem pure_causal (a : α) : Causal (pure a : Tape α) := by
  intro xs b rest h
  change some (a, xs) = some (b, rest) at h
  cases h
  exact ⟨[], rfl, fun _ => rfl⟩

theorem bind_causal (p : Tape α) (f : α → Tape β)
    (hp : Causal p) (hf : ∀ a, Causal (f a)) : Causal (p >>= f) := by
  intro xs b rest h
  change (p xs >>= fun (a, s) => f a s) = some (b, rest) at h
  cases h₁ : p xs with
  | none => simp [h₁] at h
  | some pair =>
    obtain ⟨a, s⟩ := pair
    have h₂ : f a s = some (b, rest) := by simpa [h₁] using h
    obtain ⟨u, hu, hpu⟩ := hp xs a s h₁
    obtain ⟨v, hv, hfv⟩ := hf a s b rest h₂
    refine ⟨u ++ v, by rw [hu, hv, List.append_assoc], ?_⟩
    intro tail
    change (p ((u ++ v) ++ tail) >>= fun (a, s) => f a s) = some (b, tail)
    rw [List.append_assoc, hpu]
    exact hfv tail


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
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro a
      rw [ENNReal.tsum_prod']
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
    apply ENNReal.tsum_eq_zero.mpr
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
def Successful (p : Tape α) : Set (List Byte) :=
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
      rw [ENNReal.tsum_sigma']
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
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left, show ∀ a, (∑' b, (f a).law b) = 1 from hf, mul_one]
  exact hp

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
  apply ENNReal.tsum_le_tsum
  intro a
  cases event a
  · simp
  · simpa using h a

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

/-- The mathematical core does not depend on runtime type codes. -/
structure Space where
  Carrier : Type
  Distance : Type
  member : Carrier → Prop
  close : Carrier → Carrier → Distance → Prop

structure Transformation (X Y : Space) where
  eval : X.Carrier → Y.Carrier
  map : X.Distance → Y.Distance
  valid : ∀ x, X.member x → Y.member (eval x)
  stable : ∀ x y d, X.member x → X.member y →
    X.close x y d → Y.close (eval x) (eval y) (map d)

@[noinline]
def chain (f : Transformation X Y) (g : Transformation Y Z) :
    Transformation X Z where
  eval x := g.eval (f.eval x)
  map d := g.map (f.map d)
  valid x hx := g.valid _ (f.valid x hx)
  stable x y d hx hy hd :=
    g.stable _ _ _ (f.valid x hx) (f.valid y hy) (f.stable x y d hx hy hd)

def identity (s : Space) : Transformation s s where
  eval x := x
  map d := d
  valid _ h := h
  stable _ _ _ _ _ h := h

/-- Domains and metrics are independently selectable, indexed by carrier.
    No invalid carrier/metric combination can inhabit Spec. -/
inductive DomainSpec : Code → Type where
  | nat (upper : Option Nat) : DomainSpec .nat
  | array : DomainSpec .f64Array
  | bool : DomainSpec .bool
  deriving DecidableEq

inductive MetricSpec : Code → Type where
  | absolute : MetricSpec .nat
  | directional : MetricSpec .nat
  | length : MetricSpec .f64Array
  | discrete : MetricSpec .bool
  deriving DecidableEq

def DomainSpec.member : {c : Code} → DomainSpec c → c.denote → Prop
  | _, .nat none, _ => True
  | _, .nat (some k), x => x ≤ k
  | _, .array, _ => True
  | _, .bool, _ => True

/-- Runtime validation is derived from the same membership predicate used
    by the proofs. Native typed code need not check valid intermediate values. -/
def DomainSpec.memberDecidable : {c : Code} → (d : DomainSpec c) →
    (x : c.denote) → Decidable (d.member x)
  | _, .nat none, _ => isTrue True.intro
  | _, .nat (some k), x => inferInstanceAs (Decidable (x ≤ k))
  | _, .array, _ => isTrue True.intro
  | _, .bool, _ => isTrue True.intro

abbrev MetricSpec.distance : {c : Code} → MetricSpec c → Code
  | _, .absolute => .nat
  | _, .directional => .pair .nat .nat
  | _, .length => .nat
  | _, .discrete => .bool

def MetricSpec.close : {c : Code} → (m : MetricSpec c) →
    c.denote → c.denote → m.distance.denote → Prop
  | _, .absolute, x, y, d => x ≤ y+d ∧ y ≤ x+d
  | _, .directional, x, y, (a,b) => x ≤ y+a ∧ y ≤ x+b
  | _, .length, x, y, d => x.size ≤ y.size+d ∧ y.size ≤ x.size+d
  | _, .discrete, x, y, d => d = true ∨ x = y

structure Spec where
  code : Code
  domain : DomainSpec code
  metric : MetricSpec code
  deriving DecidableEq

abbrev Spec.nat (upper : Option Nat) : Spec := ⟨.nat, .nat upper, .directional⟩
abbrev Spec.absolute (upper : Option Nat) : Spec := ⟨.nat, .nat upper, .absolute⟩
abbrev Spec.f64Array : Spec := ⟨.f64Array, .array, .length⟩
abbrev Spec.bool : Spec := ⟨.bool, .bool, .discrete⟩

abbrev Spec.distance (s : Spec) : Code := s.metric.distance
abbrev Spec.member (s : Spec) := s.domain.member
abbrev Spec.close (s : Spec) := s.metric.close

abbrev Spec.denote (s : Spec) : Space :=
  ⟨s.code.denote, s.distance.denote, s.member, s.close⟩

def count : Transformation Spec.f64Array.denote (Spec.nat none).denote where
  eval xs := xs.size
  map d := (d,d)
  valid _ _ := True.intro
  stable _ _ _ _ _ h := h

def clamp (k : Nat) : Transformation (Spec.nat none).denote (Spec.nat (some k)).denote where
  eval x := min x k
  map d := d
  valid x _ := Nat.min_le_right _ _
  stable x y d _ _ h := by
    have bound (a b e : Nat) (h : a ≤ b+e) : min a k ≤ min b k+e := by omega
    exact ⟨bound x y d.1 h.1, bound y x d.2 h.2⟩

def nonzero (upper : Option Nat) :
    Transformation (Spec.nat upper).denote Spec.bool.denote where
  eval x := x != 0
  map d := d.1 != 0 || d.2 != 0
  valid _ _ := True.intro
  stable x y d _ _ h := by
    change x ≤ y+d.1 ∧ y ≤ x+d.2 at h
    change (d.1 != 0 || d.2 != 0) = true ∨ (x != 0) = (y != 0)
    by_cases h₁ : d.1 = 0
    · by_cases h₂ : d.2 = 0
      · right
        have hxy : (x : Nat) ≤ y := by simpa [h₁] using h.1
        have hyx : (y : Nat) ≤ x := by simpa [h₂] using h.2
        have he : x = y := Nat.le_antisymm hxy hyx
        rw [he]
      · left
        simp [h₂]
    · left
      simp [h₁]

structure Packed where
  input : Spec
  output : Spec
  value : Transformation input.denote output.denote

def Packed.chain (p q : Packed) : Option Packed :=
  if h : p.output = q.input then
    some ⟨p.input, q.output, OpenDP.Dynamic.chain (h ▸ p.value) q.value⟩
  else none

def Packed.invoke (p : Packed) (v : Value) : Option Value := do
  let x ← v.as p.input.code
  letI := p.input.domain.memberDecidable x
  if p.input.member x then some ⟨p.output.code, p.value.eval x⟩ else none

def Packed.map (p : Packed) (d : Value) : Option Value := do
  let d ← d.as p.input.distance
  return ⟨p.output.distance, p.value.map d⟩

theorem invoke_member (p : Packed) (v : Value) (x : p.input.code.denote)
    (hx : v.as p.input.code = some x) (hm : p.input.member x) :
    p.invoke v = some ⟨p.output.code, p.value.eval x⟩ ∧
      p.output.member (p.value.eval x) := by
  constructor
  · simp [Packed.invoke, hx, hm]
  · exact p.value.valid x hm

/-- Measures compare mathematical laws of executable samplers. -/
structure Measure where
  Budget : Type
  close : {A : Type} → Law A → Law A → Budget → Prop

structure Measurement (X : Space) (A : Type) (M : Measure) where
  eval : X.Carrier → Sampler A
  map : X.Distance → M.Budget
  normalized : ∀ x, X.member x → (eval x).Normalized
  private' : ∀ x y d, X.member x → X.member y →
    X.close x y d → M.close (eval x).law (eval y).law (map d)

@[noinline]
def thenMeasurement (f : Transformation X Y) (g : Measurement Y A M) :
    Measurement X A M where
  eval x := g.eval (f.eval x)
  map d := g.map (f.map d)
  normalized x hx := g.normalized _ (f.valid x hx)
  private' x y d hx hy hd :=
    g.private' _ _ _ (f.valid x hx) (f.valid y hy) (f.stable x y d hx hy hd)

/-- Multiplicative pure-DP budget m, requiring the bound for every event. -/
abbrev ratioMeasure : Measure :=
  ⟨Nat, fun {_} p q m => ∀ event, p.mass event ≤ (m : ℝ≥0∞) * q.mass event⟩

/-- Nonadaptive composition on the same input. The budget product is
    exact in multiplicative pure-DP coordinates (addition in log space). -/
def pairMeasurement (f : Measurement X A ratioMeasure)
    (g : Measurement X B ratioMeasure) : Measurement X (A × B) ratioMeasure where
  eval x := Sampler.pair (f.eval x) (g.eval x)
  map d := f.map d * g.map d
  normalized x hx := Sampler.pair_normalized _ _ (f.normalized x hx) (g.normalized x hx)
  private' x y d hx hy hd := by
    intro event
    apply Law.mass_le_mul _ _ _ _ event
    intro ab
    obtain ⟨a,b⟩ := ab
    rw [Sampler.pair_law, Sampler.pair_law]
    have hf := Law.point_le_mul _ _ _ (f.private' x y d hx hy hd) a
    have hg := Law.point_le_mul _ _ _ (g.private' x y d hx hy hd) b
    calc
      (f.eval x).law a * (g.eval x).law b ≤
          ((f.map d : ℝ≥0∞) * (f.eval y).law a) *
          ((g.map d : ℝ≥0∞) * (g.eval y).law b) := mul_le_mul' hf hg
      _ = _ := by rw [Nat.cast_mul]; ac_rfl

def rrEval (x : Bool) (b : Sampling.Byte) : Bool := if b.val < 64 then !x else x

def rrSampler (x : Bool) : Sampler Bool :=
  Sampler.byte.bind fun b => Sampler.pure (rrEval x b)

set_option maxRecDepth 4096 in
theorem rr_point (x y : Bool) :
    (rrSampler x).law y =
      ((if x = y then 192 else 64 : Nat) : ℝ≥0∞) * (1 / 256) := by
  unfold rrSampler
  rw [Sampler.law_bind]
  simp only [Sampler.law_byte, Sampler.law_pure, tsum_fintype, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter fun b : Sampling.Byte => y = rrEval x b).card =
      (if x = y then 192 else 64) := by cases x <;> cases y <;> decide
  rw [hc]

theorem rr_normalized (x : Bool) : (rrSampler x).Normalized := by
  change (∑' a, (rrSampler x).law a) = 1
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [rr_point]
  rw [← add_mul, ← Nat.cast_add]
  have h : (if x = true then 192 else 64 : Nat) +
      (if x = false then 192 else 64 : Nat) = 256 := by cases x <;> decide
  rw [h]
  simpa [one_div] using (ENNReal.mul_inv_cancel (a := (256 : ℝ≥0∞)) (by simp) (by simp))

theorem rr_bound (x y d : Bool) (h : d = true ∨ x = y) (event : Bool → Bool) :
    Law.mass (rrSampler x).law event ≤ ((if d then 3 else 1 : Nat) : ℝ≥0∞) * Law.mass (rrSampler y).law event := by
  apply Law.mass_le_mul _ _ _ _ event
  intro a
  rw [rr_point, rr_point, ← mul_assoc]
  apply mul_le_mul' ?_ le_rfl
  have hc : (if x = a then 192 else 64 : Nat) ≤
      (if d then 3 else 1 : Nat) * (if y = a then 192 else 64 : Nat) := by
    cases x <;> cases y <;> cases d <;> cases a <;> simp_all
  exact_mod_cast hc

def randomizedResponse : Measurement Spec.bool.denote Bool ratioMeasure where
  eval := rrSampler
  map d := if d then 3 else 1
  normalized x _ := rr_normalized x
  private' x y d _ _ h := rr_bound x y d h

/-- Measure descriptors are separate from carrier and metric descriptors.
    This experiment has one measure family but permits any output Code. -/
inductive MeasureCode where
  | ratio
  deriving DecidableEq

abbrev MeasureCode.budget : MeasureCode → Code
  | .ratio => .nat

abbrev MeasureCode.denote : MeasureCode → Measure
  | .ratio => ratioMeasure

structure PackedMeasurement where
  input : Spec
  output : Code
  measure : MeasureCode
  value : Measurement input.denote output.denote measure.denote

def Packed.thenMeasurement (p : Packed) (q : PackedMeasurement) :
    Option PackedMeasurement :=
  if h : p.output = q.input then
    some ⟨p.input, q.output, q.measure, OpenDP.Dynamic.thenMeasurement (h ▸ p.value) q.value⟩
  else none

def PackedMeasurement.pair (p q : PackedMeasurement) : Option PackedMeasurement :=
  match p, q with
  | ⟨i, a, .ratio, f⟩, ⟨j, b, .ratio, g⟩ =>
    if h : i = j then
      some ⟨j, .pair a b, .ratio, pairMeasurement (h ▸ f) g⟩
    else none

def PackedMeasurement.prepare (p : PackedMeasurement) (v : Value) :
    Option (Sampler Value) := do
  let x ← v.as p.input.code
  letI := p.input.domain.memberDecidable x
  if p.input.member x then
    some ((p.value.eval x).bind (fun a => Sampler.pure ⟨p.output, a⟩))
  else none

def PackedMeasurement.map (p : PackedMeasurement) (d : Value) : Option Value := do
  let d ← d.as p.input.distance
  return ⟨p.measure.budget, p.value.map d⟩

@[export odp_lean_dyn_count]
def ffiCount : Unit → Packed := fun _ => ⟨.f64Array, .nat none, count⟩

@[export odp_lean_dyn_clamp]
def ffiClamp (k : UInt64) : Packed :=
  ⟨.nat none, .nat (some k.toNat), clamp k.toNat⟩

@[export odp_lean_dyn_identity_array]
def ffiIdentityArray : Unit → Packed := fun _ => ⟨.f64Array, .f64Array, identity Spec.f64Array.denote⟩

/-- A runtime-selected identity uses one generic constructor. -/
@[export odp_lean_dyn_identity_output]
def ffiIdentityOutput (p : Packed) : Packed :=
  ⟨p.output, p.output, identity p.output.denote⟩

/-- Runtime constructor dispatch matches only the input family required. -/
@[export odp_lean_dyn_nonzero]
def ffiNonzero (p : Packed) : Option Packed :=
  match p.output with
  | ⟨.nat, .nat k, .directional⟩ => some ⟨.nat k, .bool, nonzero k⟩
  | _ => none

@[export odp_lean_dyn_absolute_identity]
def ffiAbsoluteIdentity (k : UInt64) : Packed :=
  ⟨Spec.absolute (some k.toNat), Spec.absolute (some k.toNat),
    identity (Spec.absolute (some k.toNat)).denote⟩

@[export odp_lean_dyn_chain]
def ffiChain (p q : Packed) : Option Packed := p.chain q

@[export odp_lean_dyn_invoke]
def ffiInvoke (p : Packed) (v : Value) : Option Value := p.invoke v

@[export odp_lean_dyn_map]
def ffiMap (p : Packed) (d : Value) : Option Value := p.map d

@[export odp_lean_rr]
def ffiRR : Unit → PackedMeasurement := fun _ =>
  ⟨.bool, .bool, .ratio, randomizedResponse⟩

@[export odp_lean_then_measurement]
def ffiThenMeasurement (p : Packed) (q : PackedMeasurement) : Option PackedMeasurement :=
  p.thenMeasurement q

@[export odp_lean_measure_pair]
def ffiMeasurePair (p q : PackedMeasurement) : Option PackedMeasurement := p.pair q

/-- All measurement invocation now runs the packed cursor implementation.
    The list interpreter is used only in its correctness proof. -/
def runSampler (p : Sampler α) (h : IO.FS.Handle) : IO α := do
  let (a, _) ← p.runBuffered h ⟨ByteArray.empty,0,Nat.zero_le _⟩
  return a

@[export odp_lean_measure_invoke]
def ffiMeasureInvoke (p : PackedMeasurement) (v : Value) : IO (Option Value) := do
  match p.prepare v with
  | none => pure none
  | some sampler =>
    let h ← IO.FS.Handle.mk "/dev/urandom" .read
    return some (← runSampler sampler h)

@[export odp_lean_measure_map]
def ffiMeasureMap (p : PackedMeasurement) (d : Value) : Option Value := p.map d

@[export odp_lean_value_nat]
def ffiNat (n : UInt64) : Value := ⟨.nat, n.toNat⟩

@[export odp_lean_value_bool]
def ffiBool (n : UInt8) : Value := ⟨.bool, n != 0⟩

@[export odp_lean_value_pair]
def ffiPair (a b : Value) : Value := a.pair b

@[export odp_lean_value_first]
def ffiFirst (v : Value) : Option Value := v.first

@[export odp_lean_value_second]
def ffiSecond (v : Value) : Option Value := v.second

@[export odp_lean_value_array]
def ffiArray (xs : FloatArray) : Value := ⟨.f64Array, xs⟩

@[export odp_lean_value_as_nat]
def ffiAsNat (v : Value) : Option UInt64 := do
  let n ← v.as .nat
  if n < 18446744073709551616 then some n.toUInt64 else none

@[export odp_lean_value_as_bool]
def ffiAsBool (v : Value) : Option UInt64 := do
  let b ← v.as .bool
  return if b then 1 else 0

@[export odp_lean_value_as_array]
def ffiAsArray (v : Value) : Option FloatArray := v.as .f64Array

#print axioms Packed.chain
#print axioms invoke_member
#print axioms clamp
#print axioms nonzero
#print axioms Compact.Sampler.loop_causal
#print axioms Compact.Sampler.replay_eq
#print axioms Compact.Sampler.normalized_bind
#print axioms Compact.Sampler.subprobability
#print axioms Sampling.denote_bind
#print axioms Law.mass_le_mul
#print axioms rr_normalized
#print axioms rr_bound
#print axioms Packed.thenMeasurement
#print axioms pairMeasurement
end OpenDP.Dynamic
