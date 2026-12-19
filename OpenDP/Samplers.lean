module

public import Std
public import OpenDP.Samplers.Entropy
import Init.Internal.Order.MonadTail
import all Init.System.ST
import all Init.System.IO
public import OpenDP.Probability.Law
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


theorem byte_causal : Causal readByte := by
  intro xs a rest h
  cases xs with
  | nil => simp [readByte] at h
  | cons b xs =>
    change some (b, xs) = some (a, rest) at h
    cases h
    exact ⟨[a], rfl, fun _ => rfl⟩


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


theorem weight_append (u v : List Byte) : weight (u ++ v) = weight u * weight v := by
  simp [weight, List.length_append, pow_add]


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


@[simp] theorem view_cursor (xs : List Byte) : (cursor xs).view = xs := by
  simp [cursor, Cursor.view, List.map_map, Function.comp_def]


namespace FiniteSampler


theorem logical_causal (p : FiniteSampler A) : Sampling.Causal p.logical := by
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

theorem refines (p : FiniteSampler A) (c : Cursor) :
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
def pure (a : A) : FiniteSampler A :=
  ⟨fun c => some (a,c), by
    intro c b d h
    cases h
    exact ⟨[], rfl, fun e tail ht => ⟨e,rfl,by simpa using ht⟩⟩⟩

def byte : FiniteSampler Byte :=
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

def bind (p : FiniteSampler A) (f : A → FiniteSampler B) : FiniteSampler B :=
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

instance : Monad FiniteSampler where
  pure := pure
  bind := bind

theorem logical_bind (p : FiniteSampler A) (f : A → FiniteSampler B) :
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

/-- Continuing iterations must consume entropy, so finite execution is total. -/
def Progress (body : S → FiniteSampler (Sum A S)) : Prop :=
  ∀ s c t d, (body s).run c = some (.inr t,d) →
    d.view.length < c.view.length

def RankedProgress (body : S → FiniteSampler (Sum A S)) (rank : S → Nat) : Prop :=
  ∀ s c t d, (body s).run c = some (.inr t,d) →
    Prod.Lex (· < ·) (· < ·) (d.view.length,rank t) (c.view.length,rank s)

def rankedRun (body : S → FiniteSampler (Sum A S)) (rank : S → Nat) (h : RankedProgress body rank)
    (s : S) (c : Cursor) : Option (A × Cursor) :=
  match _h : (body s).run c with
  | none => none
  | some (.inl a,d) => some (a,d)
  | some (.inr t,d) => rankedRun body rank h t d
termination_by (c.view.length,rank s)
decreasing_by exact h s c t d _h

theorem ranked_causal (body : S → FiniteSampler (Sum A S)) (rank : S → Nat) (h : RankedProgress body rank)
    (s : S) (c : Cursor) (a : A) (e : Cursor)
    (he : rankedRun body rank h s c = some (a,e)) :
    ∃ used, c.view = used ++ e.view ∧
      ∀ c' tail, c'.view = used ++ tail →
        ∃ e', rankedRun body rank h s c' = some (a,e') ∧ e'.view = tail := by
  rw [rankedRun] at he
  split at he
  next => contradiction
  next b d hb =>
    cases he
    obtain ⟨u,hu,ht⟩ := (body s).causal c (.inl a) e hb
    refine ⟨u,hu,?_⟩
    intro c' tail hc
    obtain ⟨e',he',hv⟩ := ht c' tail hc
    exact ⟨e',by rw [rankedRun,he'],hv⟩
  next t d hb =>
    obtain ⟨u,hu,ht⟩ := (body s).causal c (.inr t) d hb
    obtain ⟨v,hv,hs⟩ := ranked_causal body rank h t d a e he
    refine ⟨u ++ v,by rw [hu,hv,List.append_assoc],?_⟩
    intro c' tail hc
    obtain ⟨d',hd',hview⟩ := ht c' (v ++ tail) (by simpa [List.append_assoc] using hc)
    obtain ⟨e',he',hv'⟩ := hs d' tail hview
    exact ⟨e',by rw [rankedRun,hd']; exact he',hv'⟩
termination_by (c.view.length,rank s)
decreasing_by exact h s c _ _ (by assumption)

def rankedLoop (body : S → FiniteSampler (Sum A S)) (rank : S → Nat) (h : RankedProgress body rank) (s : S) : FiniteSampler A :=
  ⟨rankedRun body rank h s, fun c a e he => ranked_causal body rank h s c a e he⟩

theorem extend (p : FiniteSampler A) {xs rest : List Byte} {a : A}
    (h : p.logical xs = some (a,rest)) (tail : List Byte) :
    p.logical (xs ++ tail) = some (a,rest ++ tail) := by
  obtain ⟨used,hu,hs⟩ := p.logical_causal xs a rest h
  rw [hu,List.append_assoc]
  exact hs _


end FiniteSampler


namespace Sampler


theorem causal (p : Sampler A) : Causal p.run := p.stateCausal p.initial


theorem logical_causal (p : Sampler A) : Sampling.Causal p.logical :=
  (p.spec p.initial).logical_causal

theorem refines (p : Sampler A) (c : Cursor) :
    viewResult (p.run c) = p.logical c.view :=
  (p.spec p.initial).refines c

theorem extend (p : Sampler A) {xs rest : List Byte} {a : A}
    (h : p.logical xs = some (a,rest)) (tail : List Byte) :
    p.logical (xs ++ tail) = some (a,rest ++ tail) :=
  (p.spec p.initial).extend h tail

theorem waiting (p : Sampler A) (s : p.State) (c : Cursor) (t : p.State)
    (d : Cursor) (h : p.step s c = .inr (t,d)) :
    (p.spec t).logical d.view = none := by
  have hr := p.resume s c t d h []
  simp only [List.append_nil] at hr
  change (p.spec s).logical c.view = (p.spec t).logical d.view at hr
  rw [← hr,← (p.spec s).refines c]
  change viewResult (p.step s c).result = none
  rw [h]
  rfl

theorem correct (p : Sampler A) (s : p.State) (c : Cursor) (tail : List Byte) :
    (p.spec s).logical (c.view ++ tail) =
    match p.step s c with
    | .inl (a,d) => some (a,d.view ++ tail)
    | .inr (t,d) => (p.spec t).logical (d.view ++ tail) := by
  cases h : p.step s c with
  | inl z =>
    obtain ⟨a,d⟩ := z
    apply (p.spec s).extend
    rw [← (p.spec s).refines c]
    change viewResult (p.step s c).result = _
    rw [h]
    rfl
  | inr z =>
    obtain ⟨t,d⟩ := z
    exact p.resume s c t d h tail

/-- The existing sampler is used only as a proof view during this
    experiment. No reference function is stored beside the transition. -/
@[inline] def atomic (p : FiniteSampler A) : Sampler A where
  State := Unit
  initial := ()
  step _ c := match p.run c with
    | some z => .inl z
    | none => .inr ((),c)
  stateCausal _ := by
    have he : (fun c => Chunk.result (match p.run c with
        | some z => (Sum.inl z : Chunk A Unit)
        | none => .inr ((),c))) = p.run := by
      funext c
      cases p.run c <;> rfl
    rw [he]
    exact p.causal
  resume := by
    intro s c t d h tail
    cases hr : p.run c with
    | some z => simp [hr] at h
    | none =>
      simp only [hr, Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨_,rfl⟩ := h
      rfl

theorem run_atomic (p : FiniteSampler A) (c : Cursor) :
    (atomic p).run c = p.run c := by
  change Chunk.result (match p.run c with
    | some z => (Sum.inl z : Chunk A Unit)
    | none => .inr ((),c)) = _
  cases p.run c <;> rfl

abbrev BindState (p : Sampler A) (f : A → Sampler B) :=
  Sum p.State (Σ a : A, (f a).State)

@[inline] def rightStep (p : Sampler A) (f : A → Sampler B)
    (a : A) (s : (f a).State) (c : Cursor) : Chunk B (BindState p f) :=
  match (f a).step s c with
  | .inl z => .inl z
  | .inr (t,d) => .inr (.inr ⟨a,t⟩,d)

@[inline] def bindStep (p : Sampler A) (f : A → Sampler B) :
    BindState p f → Cursor → Chunk B (BindState p f)
  | .inr ⟨a,s⟩, c => rightStep p f a s c
  | .inl s, c =>
    match p.step s c with
    | .inr (t,d) => .inr (.inl t,d)
    | .inl (a,d) =>
      let q := f a
      match q.step q.initial d with
      | .inl z => .inl z
      | .inr (t,e) => .inr (.inr ⟨a,t⟩,e)

private def bindSpec (p : Sampler A) (f : A → Sampler B) :
    BindState p f → FiniteSampler B
  | .inr ⟨a,s⟩ => (f a).spec s
  | .inl s => (p.spec s).bind fun a => (f a).spec (f a).initial

private theorem right_result (p : Sampler A) (f : A → Sampler B)
    (a : A) (s : (f a).State) (c : Cursor) :
    (rightStep p f a s c).result = ((f a).step s c).result := by
  unfold rightStep
  cases (f a).step s c with
  | inl z => rfl
  | inr z => cases z; rfl

private theorem bind_result (p : Sampler A) (f : A → Sampler B)
    (s : BindState p f) (c : Cursor) :
    (bindStep p f s c).result = (bindSpec p f s).run c := by
  cases s with
  | inr z =>
    obtain ⟨a,s⟩ := z
    exact right_result p f a s c
  | inl s =>
    unfold bindStep
    change Chunk.result (match p.step s c with
      | .inr (t,d) => (.inr (.inl t,d) : Chunk B (BindState p f))
      | .inl (a,d) => rightStep p f a (f a).initial d) =
        ((p.step s c).result >>= fun (a,d) => ((f a).step (f a).initial d).result)
    cases he : p.step s c with
    | inr z => cases z; rfl
    | inl z =>
      obtain ⟨a,d⟩ := z
      exact right_result p f a (f a).initial d

/-- Prove the entire extension law once; the suspension case alone
    supplies the resumption proof. No separate waiting proof is needed. -/
private theorem bind_correct (p : Sampler A) (f : A → Sampler B)
    (s : BindState p f) (c : Cursor) (tail : List Byte) :
    (bindSpec p f s).logical (c.view ++ tail) =
      match bindStep p f s c with
      | .inl (b,d) => some (b,d.view ++ tail)
      | .inr (t,d) => (bindSpec p f t).logical (d.view ++ tail) := by
  cases s with
  | inr z =>
    obtain ⟨a,s⟩ := z
    have h := (f a).correct s c tail
    cases he : (f a).step s c <;> simpa [bindSpec,bindStep,rightStep,he] using h
  | inl s =>
    simp only [bindSpec,FiniteSampler.logical_bind,bindStep]
    change ((p.spec s).logical (c.view ++ tail) >>= fun (a,xs) =>
      ((f a).spec (f a).initial).logical xs) = _
    rw [p.correct s c tail]
    cases he : p.step s c with
    | inr z =>
      obtain ⟨t,d⟩ := z
      simp only [FiniteSampler.logical_bind]
      rfl
    | inl z =>
      obtain ⟨a,d⟩ := z
      change ((f a).spec (f a).initial).logical (d.view ++ tail) = _
      have h := (f a).correct (f a).initial d tail
      cases hf : (f a).step (f a).initial d <;>
        simpa [rightStep,bindSpec,hf] using h

@[inline] def bind (p : Sampler A) (f : A → Sampler B) : Sampler B where
  State := BindState p f
  initial := .inl p.initial
  step := bindStep p f
  stateCausal s := by
    have he : (fun c => (bindStep p f s c).result) = (bindSpec p f s).run :=
      funext (bind_result p f s)
    rw [he]
    exact (bindSpec p f s).causal
  resume s c t d h tail := by
    rw [bind_result,bind_result]
    have hc := bind_correct p f s c tail
    rw [h] at hc
    exact hc

theorem run_bind (p : Sampler A) (f : A → Sampler B) (c : Cursor) :
    (p.bind f).run c = (p.run c >>= fun (a,d) => (f a).run d) :=
  bind_result p f (.inl p.initial) c

/-- A suspended iteration retains its index and the dependent body state.
    This keeps the state in Type, avoiding a universe increase per nested loop. -/
inductive LoopState (body : S → Sampler (Sum A S)) where
  | start (s : S)
  | suspended (s : S) (state : (body s).State)

abbrev initialBody (body : S → Sampler (Sum A S)) (s : S) :=
  (body s).spec (body s).initial

def loopNext (body : S → Sampler (Sum A S))
    (rank : S → Nat) (h : FiniteSampler.RankedProgress (initialBody body) rank) : Sum A S → FiniteSampler A
  | .inl a => FiniteSampler.pure a
  | .inr t => FiniteSampler.rankedLoop (initialBody body) rank h t

def loopSpec (body : S → Sampler (Sum A S))
    (rank : S → Nat) (h : FiniteSampler.RankedProgress (initialBody body) rank)  : LoopState body → FiniteSampler A
  | .start s => FiniteSampler.rankedLoop (initialBody body) rank h s
  | .suspended s v => ((body s).spec v).bind (loopNext body rank h)

theorem loopSpec_initial (body : S → Sampler (Sum A S))
    (rank : S → Nat) (h : FiniteSampler.RankedProgress (initialBody body) rank) (s : S) :
    (loopSpec body rank h (.suspended s (body s).initial)).logical =
      (FiniteSampler.rankedLoop (initialBody body) rank h s).logical := by
  funext xs
  change viewResult ((initialBody body s).run (cursor xs) >>= fun (z,d) =>
    (loopNext body rank h z).run d) =
      viewResult (FiniteSampler.rankedRun (initialBody body) rank h s (cursor xs))
  rw [FiniteSampler.rankedRun]
  split
  next he => rw [he]; rfl
  next a d he => rw [he]; rfl
  next t d he => rw [he]; rfl

/-- Only fresh iterations recurse. Their complete continuing executions
    decrease the lexicographic entropy and state measure. -/
def freshStep (body : S → Sampler (Sum A S))
    (rank : S → Nat) (h : FiniteSampler.RankedProgress (initialBody body) rank) (s : S)
    (c : Cursor) : Chunk A (LoopState body) :=
  let p := body s
  match _he : p.step p.initial c with
  | .inr (u,d) => .inr (.suspended s u,d)
  | .inl (.inl a,d) => .inl (a,d)
  | .inl (.inr t,d) => freshStep body rank h t d
termination_by (c.view.length,rank s)
decreasing_by
  apply h s c t d
  change ((body s).step (body s).initial c).result = _
  rw [_he]
  rfl

theorem freshStep_eq (body : S → Sampler (Sum A S))
    (rank : S → Nat) (h : FiniteSampler.RankedProgress (initialBody body) rank) (s : S) (c : Cursor) :
    freshStep body rank h s c =
      match (body s).step (body s).initial c with
      | .inr (u,d) => .inr (.suspended s u,d)
      | .inl (.inl a,d) => .inl (a,d)
      | .inl (.inr t,d) => freshStep body rank h t d := by
  rw [freshStep]
  split <;> simp_all

/-- A resumed body runs once without a progress requirement. Subsequent
    fresh iterations use the ranked termination measure. -/
def nestedStep (body : S → Sampler (Sum A S))
    (rank : S → Nat) (h : FiniteSampler.RankedProgress (initialBody body) rank) 
    : LoopState body → Cursor → Chunk A (LoopState body)
  | .start s, c => freshStep body rank h s c
  | .suspended s v, c =>
    match (body s).step v c with
    | .inr (u,d) => .inr (.suspended s u,d)
    | .inl (.inl a,d) => .inl (a,d)
    | .inl (.inr t,d) => freshStep body rank h t d

theorem freshStep_correct (body : S → Sampler (Sum A S))
    (rank : S → Nat) (h : FiniteSampler.RankedProgress (initialBody body) rank) (s : S) (c : Cursor)
    (tail : List Byte) :
    (FiniteSampler.rankedLoop (initialBody body) rank h s).logical (c.view ++ tail) =
      match freshStep body rank h s c with
      | .inl (a,d) => some (a,d.view ++ tail)
      | .inr (u,d) => (loopSpec body rank h u).logical (d.view ++ tail) := by
  rw [← loopSpec_initial body rank h s, freshStep_eq]
  unfold loopSpec
  rw [FiniteSampler.logical_bind]
  change ((initialBody body s).logical (c.view ++ tail) >>= fun (z,rest) =>
    (loopNext body rank h z).logical rest) = _
  rw [(body s).correct (body s).initial c tail]
  cases he : (body s).step (body s).initial c with
  | inr z =>
    obtain ⟨u,d⟩ := z
    simp only [FiniteSampler.logical_bind]
    rfl
  | inl z =>
    obtain ⟨z,d⟩ := z
    cases z with
    | inl a =>
      change (FiniteSampler.pure a).logical (d.view ++ tail) = some (a,d.view ++ tail)
      simp [FiniteSampler.logical,FiniteSampler.pure,viewResult]
    | inr t =>
      change (FiniteSampler.rankedLoop (initialBody body) rank h t).logical (d.view ++ tail) = _
      exact freshStep_correct body rank h t d tail
termination_by (c.view.length,rank s)
decreasing_by
  apply h s c t d
  change ((body s).step (body s).initial c).result = _
  rw [he]
  rfl

/-- Nondependent equation for the existing finite loop observation. -/
private theorem finite_loop_eq (body : S → Sampler (Sum A S))
    (rank : S → Nat) (h : FiniteSampler.RankedProgress (initialBody body) rank) (s : S) (c : Cursor) :
    FiniteSampler.rankedRun (initialBody body) rank h s c =
      match ((body s).step (body s).initial c).result with
      | none => none
      | some (.inl a,d) => some (a,d)
      | some (.inr t,d) => FiniteSampler.rankedRun (initialBody body) rank h t d := by
  rw [FiniteSampler.rankedRun]
  split
  next he => rw [show ((body s).step (body s).initial c).result = none from he]
  next a d he =>
    rw [show ((body s).step (body s).initial c).result = some (.inl a,d) from he]
  next t d he =>
    rw [show ((body s).step (body s).initial c).result = some (.inr t,d) from he]

private theorem fresh_result (body : S → Sampler (Sum A S))
    (rank : S → Nat) (h : FiniteSampler.RankedProgress (initialBody body) rank) (s : S) (c : Cursor) :
    (freshStep body rank h s c).result = FiniteSampler.rankedRun (initialBody body) rank h s c := by
  rw [freshStep_eq,finite_loop_eq]
  cases he : (body s).step (body s).initial c with
  | inr z => cases z; rfl
  | inl z =>
    obtain ⟨z,d⟩ := z
    cases z with
    | inl a => rfl
    | inr t => exact fresh_result body rank h t d
termination_by (c.view.length,rank s)
decreasing_by
  apply h s c t d
  change ((body s).step (body s).initial c).result = _
  rw [he]
  rfl

private theorem nested_result (body : S → Sampler (Sum A S))
    (rank : S → Nat) (h : FiniteSampler.RankedProgress (initialBody body) rank) (u : LoopState body) (c : Cursor) :
    (nestedStep body rank h u c).result = (loopSpec body rank h u).run c := by
  cases u with
  | start s => exact fresh_result body rank h s c
  | suspended s v =>
    simp only [nestedStep,loopSpec,FiniteSampler.bind,spec]
    cases he : (body s).step v c with
    | inr z => cases z; rfl
    | inl z =>
      obtain ⟨z,d⟩ := z
      cases z with
      | inl a => rfl
      | inr t => exact fresh_result body rank h t d

private theorem nested_correct (body : S → Sampler (Sum A S))
    (rank : S → Nat) (h : FiniteSampler.RankedProgress (initialBody body) rank) (u : LoopState body) (c : Cursor)
    (tail : List Byte) :
    (loopSpec body rank h u).logical (c.view ++ tail) =
      match nestedStep body rank h u c with
      | .inl (a,d) => some (a,d.view ++ tail)
      | .inr (v,d) => (loopSpec body rank h v).logical (d.view ++ tail) := by
  cases u with
  | start s => exact freshStep_correct body rank h s c tail
  | suspended s v =>
    let p := body s
    unfold loopSpec
    rw [FiniteSampler.logical_bind]
    change ((p.spec v).logical (c.view ++ tail) >>= fun (z,rest) =>
      (loopNext body rank h z).logical rest) = _
    rw [p.correct v c tail]
    simp only [nestedStep]
    dsimp only [p]
    cases he : (body s).step v c with
    | inr z =>
      obtain ⟨w,d⟩ := z
      simp only [FiniteSampler.logical_bind]
      rfl
    | inl z =>
      obtain ⟨z,d⟩ := z
      cases z with
      | inl a =>
        change (FiniteSampler.pure a).logical (d.view ++ tail) = some (a,d.view ++ tail)
        simp [FiniteSampler.logical,FiniteSampler.pure,viewResult]
      | inr t =>
        change (FiniteSampler.rankedLoop (initialBody body) rank h t).logical (d.view ++ tail) = _
        have hc := freshStep_correct body rank h t d tail
        dsimp only
        cases hf : freshStep body rank h t d with
        | inl z =>
          obtain ⟨a,e⟩ := z
          simpa only [hf] using hc
        | inr z =>
          obtain ⟨u,e⟩ := z
          simpa only [hf,loopSpec] using hc

@[inline] def rankedLoop (body : S → Sampler (Sum A S))
    (rank : S → Nat) (h : FiniteSampler.RankedProgress (initialBody body) rank) (s : S) : Sampler A where
  State := LoopState body
  initial := .start s
  step := nestedStep body rank h
  stateCausal u := by
    have he : (fun c => (nestedStep body rank h u c).result) = (loopSpec body rank h u).run :=
      funext (nested_result body rank h u)
    rw [he]
    exact (loopSpec body rank h u).causal
  resume u c v d he tail := by
    rw [nested_result,nested_result]
    have hc := nested_correct body rank h u c tail
    rw [he] at hc
    exact hc

/-- Entropy-consuming rejection loops are the constant-rank specialization. -/
def loop (body : S → Sampler (Sum A S))
    (h : FiniteSampler.Progress (initialBody body)) (s : S) : Sampler A :=
  rankedLoop body (fun _ => 0) (fun s c t d he => Prod.Lex.left _ _ (h s c t d he)) s

/-- The finite observation of a ranked loop is its ordinary loop semantics. -/
theorem run_rankedLoop (body : S → Sampler (Sum A S))
    (rank : S → Nat) (h : FiniteSampler.RankedProgress (initialBody body) rank)
    (s : S) (c : Cursor) :
    (rankedLoop body rank h s).run c = FiniteSampler.rankedRun (initialBody body) rank h s c :=
  fresh_result body rank h s c

def foldBody (f : B → X → Sampler B) :
    List X × B → Sampler (Sum B (List X × B))
  | ([], b) => atomic (FiniteSampler.pure (.inl b))
  | (x::xs, b) => (f b x).bind fun a => atomic (FiniteSampler.pure (.inr (xs,a)))

private theorem foldBody_nil (f : B → X → Sampler B) (b : B) (c : Cursor) :
    (foldBody f ([],b)).run c = some (.inl b,c) := rfl

private theorem foldBody_cons (f : B → X → Sampler B)
    (x : X) (xs : List X) (b : B) (c : Cursor) :
    (foldBody f (x::xs,b)).run c =
      ((f b x).run c).map (fun (a,d) => (.inr (xs,a),d)) := by
  change ((f b x).bind fun a => atomic (FiniteSampler.pure (Sum.inr (xs,a) : Sum B (List X × B)))).run c = _
  rw [run_bind]
  cases he : (f b x).run c with
  | none => rfl
  | some z =>
    obtain ⟨a,d⟩ := z
    rfl

theorem foldProgress (f : B → X → Sampler B) :
    FiniteSampler.RankedProgress (initialBody (foldBody f)) (fun s => s.1.length) := by
  intro s c t d h
  obtain ⟨xs,b⟩ := s
  change (foldBody f (xs,b)).run c = some (.inr t,d) at h
  cases xs with
  | nil => rw [foldBody_nil] at h; simp at h
  | cons x xs =>
    rw [foldBody_cons] at h
    cases he : (f b x).run c with
    | none => simp [he] at h
    | some z =>
      obtain ⟨a,e⟩ := z
      have heq : (Sum.inr (xs,a),e) = (.inr t,d) :=
        Option.some.inj (by simpa only [he,Option.map_some] using h)
      obtain ⟨ht,hd⟩ := Prod.mk.inj heq
      have ht' := Sum.inr.inj ht
      subst t
      subst d
      obtain ⟨used,hu,_⟩ := ((f b x).spec (f b x).initial).causal c a e he
      have hle : e.view.length ≤ c.view.length := by
        rw [hu,List.length_append]
        omega
      apply Prod.lex_def.mpr
      change e.view.length < c.view.length ∨
        e.view.length = c.view.length ∧ xs.length < (x::xs).length
      simp only [List.length_cons]
      omega

/-- Bounded sequential sampling retains only the remaining inputs, accumulator,
    and unfinished draw. Iterations may consume no entropy. -/
def foldl (f : B → X → Sampler B) (b : B) (xs : List X) : Sampler B :=
  rankedLoop (foldBody f) (fun s => s.1.length) (foldProgress f) (xs,b)

/-- The iterative sampler has the ordinary monadic fold's finite behavior. -/
theorem foldl_run (f : B → X → Sampler B) (b : B) (xs : List X)
    (c : Cursor) :
    (foldl f b xs).run c =
      (xs.foldlM (fun b x => (f b x).spec (f b x).initial) b).run c := by
  unfold foldl
  rw [run_rankedLoop]
  induction xs generalizing b c with
  | nil =>
    rw [finite_loop_eq]
    rfl
  | cons x xs ih =>
    rw [finite_loop_eq]
    have hs := foldBody_cons f x xs b c
    change ((foldBody f (x::xs,b)).step (foldBody f (x::xs,b)).initial c).result =
      ((f b x).run c).map (fun (a,d) => (Sum.inr (xs,a),d)) at hs
    rw [hs]
    rw [List.foldlM_cons]
    change _ = ((f b x).run c >>= fun (a,d) =>
      (xs.foldlM (fun b x => (f b x).spec (f b x).initial) a).run d)
    cases he : (f b x).run c with
    | none => rfl
    | some z =>
      obtain ⟨a,d⟩ := z
      exact ih a d

/-- Arbitrary finite refill schedules have exactly the original tape
    semantics, including the unused suffix. This also covers schedules
    that never supply enough entropy. -/
def replayFrom (p : Sampler A) (s : p.State) (buf : List Byte) :
    List (List Byte) → Option (A × List Byte)
  | [] =>
    match p.step s (cursor buf) with
    | .inl (a,d) => some (a,d.view)
    | .inr _ => none
  | chunk::chunks =>
    match p.step s (cursor buf) with
    | .inl (a,d) => some (a,d.view ++ (chunk::chunks).flatten)
    | .inr (t,d) => replayFrom p t (d.view ++ chunk) chunks

theorem replayFrom_eq (p : Sampler A) (s : p.State) (buf : List Byte)
    (chunks : List (List Byte)) :
    replayFrom p s buf chunks = (p.spec s).logical (buf++chunks.flatten) := by
  induction chunks generalizing s buf with
  | nil =>
    have hc := p.correct s (cursor buf) []
    rw [view_cursor] at hc
    cases he : p.step s (cursor buf) with
    | inl z => obtain ⟨a,d⟩ := z; simpa [replayFrom,he] using hc.symm
    | inr z =>
      obtain ⟨t,d⟩ := z
      rw [he] at hc
      simpa [replayFrom,he,p.waiting s (cursor buf) t d he] using hc.symm
  | cons chunk chunks ih =>
    have hc := p.correct s (cursor buf) (chunk::chunks).flatten
    rw [view_cursor] at hc
    cases he : p.step s (cursor buf) with
    | inl z => obtain ⟨a,d⟩ := z; simpa [replayFrom,he] using hc.symm
    | inr z =>
      obtain ⟨t,d⟩ := z
      rw [he] at hc
      rw [replayFrom,he]
      change replayFrom p t (d.view ++ chunk) chunks = _
      rw [ih]
      simpa only [List.flatten_cons,List.append_assoc] using hc.symm

/-- A successful buffered execution, recording the aggregate bytes read at
    each suspension. The cursor update is exactly the driver's compaction
    followed by appending those bytes. The IO source itself is not modeled. -/
inductive BufferedRun (p : Sampler A) :
    p.State → Cursor → List ByteArray → A → Cursor → Prop where
  | done {s c a d} (h : p.step s c = .inl (a,d)) :
      BufferedRun p s c [] a d
  | resume {s c t d more chunks a e} (h : p.step s c = .inr (t,d))
      (next : BufferedRun p t
        ⟨d.bytes.extract d.pos d.bytes.size ++ more,0,Nat.zero_le _⟩ chunks a e) :
      BufferedRun p s c (more :: chunks) a e

/-- Every completed buffered run has its finite-tape meaning, including the
    actual returned cursor's unused bytes. -/
theorem BufferedRun.sound {p : Sampler A} {s c chunks a d}
    (h : BufferedRun p s c chunks a d) :
    (p.spec s).logical (c.view ++ (chunks.map fun b =>
      (⟨b,0,Nat.zero_le _⟩ : Cursor).view).flatten) = some (a,d.view) := by
  induction h with
  | @done s c a d he =>
    simpa only [List.map_nil,List.flatten_nil,List.append_nil,he] using p.correct s c []
  | @resume s c t d more chunks a e he next ih =>
    simp only [List.map_cons,List.flatten_cons]
    have hc := p.correct s c ((⟨more,0,Nat.zero_le _⟩ : Cursor).view ++
      (chunks.map fun b => (⟨b,0,Nat.zero_le _⟩ : Cursor).view).flatten)
    rw [he] at hc
    rw [hc]
    change (p.spec t).logical (d.view ++ ((⟨more,0,Nat.zero_le _⟩ : Cursor).view ++
      (chunks.map fun b => (⟨b,0,Nat.zero_le _⟩ : Cursor).view).flatten)) = _
    rw [← List.append_assoc,← Cursor.refill_view]
    exact ih

private theorem BufferedRun.bindRight (p : Sampler A) (f : A → Sampler B)
    (a : A) {s c chunks b d} (h : BufferedRun (f a) s c chunks b d) :
    BufferedRun (p.bind f) (.inr ⟨a,s⟩) c chunks b d := by
  induction h with
  | done he =>
    exact .done (by change rightStep p f a _ _ = _; rw [rightStep,he]; rfl)
  | resume he next ih =>
    exact .resume (by change rightStep p f a _ _ = _; rw [rightStep,he]; rfl) ih

/-- Two successive buffered releases and their fused sampler consume the
    same refill arrays in the same order and return the very same cursor.
    No equality of effectful IO computations or entropy-source law is assumed. -/
theorem BufferedRun.bind (p : Sampler A) (f : A → Sampler B)
    {s c chunks a d more b e} (hp : BufferedRun p s c chunks a d)
    (hq : BufferedRun (f a) (f a).initial d more b e) :
    BufferedRun (p.bind f) (.inl s) c (chunks ++ more) b e := by
  induction hp with
  | @done s c a d he =>
    cases hq with
    | done hf =>
      exact .done (by change bindStep p f (.inl s) c = _; simp [bindStep,he,hf]; rfl)
    | resume hf next =>
      exact .resume
        (by change bindStep p f (.inl s) c = _; simp [bindStep,he,hf]; rfl)
        (BufferedRun.bindRight p f a next)
  | @resume s c t d chunk chunks a e he next ih =>
    exact .resume (by change bindStep p f (.inl s) c = _; rw [bindStep,he]; rfl) (ih hq)

private abbrev Refill (initial : ByteArray) :=
  { bytes : ByteArray // ∃ more : ByteArray, bytes = initial ++ more }

private def refillAppend {initial : ByteArray} (bytes : Refill initial) (more : ByteArray) : Refill initial :=
  ⟨bytes.val ++ more, by
    obtain ⟨extra,he⟩ := bytes.property
    refine ⟨extra ++ more,?_⟩
    rw [he]
    simp only [ByteArray.ext_iff,ByteArray.data_append,Array.append_assoc]⟩

private def refillRequest (remaining : Nat) : USize :=
  USize.ofNat (min remaining 1048576)

/-- The real refill loop, including short reads. Only the byte array and
    remaining count are carried at runtime. -/
private def refillLoop (h : IO.FS.Handle) (initial : ByteArray) (remaining : Nat)
    (bytes : Refill initial) : IO (Refill initial) := do
  if remaining = 0 then return bytes
  let more ← h.read (refillRequest remaining)
  if _hz : more.size = 0 then throw (IO.userError "entropy source exhausted")
  else refillLoop h initial (remaining - more.size) (refillAppend bytes more)
termination_by remaining
decreasing_by omega

private def refillBytes (h : IO.FS.Handle) (initial : ByteArray) : IO (Refill initial) :=
  refillLoop h initial (max 4096 initial.size)
    ⟨initial,⟨ByteArray.empty,ByteArray.append_empty.symm⟩⟩

/-- The loop invariant retains the existence of a prefix of buffered
    transitions, not the prefix itself. -/
private def BufferedPrefix (p : Sampler A) (initial : Cursor)
    (s : p.State) (c : Cursor) : Prop :=
  ∃ chunks : List ByteArray, ∀ {more : List ByteArray} {a : A} {d : Cursor},
    BufferedRun p s c more a d →
    BufferedRun p p.initial initial (chunks ++ more) a d

private abbrev BufferedState (p : Sampler A) (initial : Cursor) :=
  { z : p.State × Cursor // BufferedPrefix p initial z.1 z.2 }

private abbrev BufferedResult (p : Sampler A) (initial : Cursor) :=
  { r : A × Cursor // ∃ chunks, BufferedRun p p.initial initial chunks r.1 r.2 }

@[inline] private def bufferedNext (p : Sampler A) (initial : Cursor) (cur : BufferedState p initial)
    (z : p.State × Cursor) (he : p.step cur.val.1 cur.val.2 = .inr z)
    (bytes : Refill (z.2.bytes.extract z.2.pos z.2.bytes.size)) : BufferedState p initial :=
  let next : Cursor := ⟨bytes.val,0,Nat.zero_le _⟩
  ⟨(z.1,next),by
    obtain ⟨chunks,hprefix⟩ := cur.property
    obtain ⟨extra,hbytes⟩ := bytes.property
    refine ⟨chunks ++ [extra],?_⟩
    intro more a e hnext
    have hn : BufferedRun p z.1
        ⟨z.2.bytes.extract z.2.pos z.2.bytes.size ++ extra,0,Nat.zero_le _⟩ more a e := by
      simpa only [next,hbytes] using hnext
    rw [List.append_assoc]
    exact hprefix (.resume (by cases z; exact he) hn)⟩

@[inline] private def bufferedStep (p : Sampler A) (h : IO.FS.Handle) (initial : Cursor)
    (cur : BufferedState p initial) : IO (BufferedState p initial ⊕ BufferedResult p initial) := do
  match he : p.step cur.val.1 cur.val.2 with
  | .inl r =>
    return .inr ⟨r,by
      obtain ⟨chunks,hprefix⟩ := cur.property
      exact ⟨chunks ++ [],hprefix (.done (by cases r; exact he))⟩⟩
  | .inr z =>
    let bytes ← refillBytes h (z.2.bytes.extract z.2.pos z.2.bytes.size)
    return .inl (bufferedNext p initial cur z he bytes)

private def bufferedLoop (p : Sampler A) (h : IO.FS.Handle) (initial : Cursor)
    (cur : BufferedState p initial) : IO (BufferedResult p initial) := do
  match ← bufferedStep p h initial cur with
  | .inl next => bufferedLoop p h initial next
  | .inr result => pure result
partial_fixpoint

/-- Execute the real buffered driver, certifying every successful return.
    Neither the transition history nor any proof is retained at runtime. -/
@[no_expose] def runBufferedCertified (p : Sampler A) (h : IO.FS.Handle) (initial : Cursor) :
    IO { r : A × Cursor // ∃ chunks, BufferedRun p p.initial initial chunks r.1 r.2 } :=
  bufferedLoop p h initial ⟨(p.initial,initial),⟨[],fun h => h⟩⟩

/-- The existing ABI-facing result is the erasure of the certified result. -/
@[inline] def runBuffered (p : Sampler A) (h : IO.FS.Handle)
    (initial : Cursor) : IO (A × Cursor) := do
  return (← p.runBufferedCertified h initial).val

private theorem ioBind_apply (r : IO A) (f : A → IO B) (w : Void IO.RealWorld) :
    (r >>= f) w = (match r w with
      | .ok a v => f a v
      | .error e v => .error e v) := by
  change EST.bind r f w = _
  unfold EST.bind
  cases r w <;> rfl

private theorem ioPure_apply (a : A) (w : Void IO.RealWorld) :
    (pure a : IO A) w = .ok a w := rfl

private def arrayView (b : ByteArray) : List Byte := (⟨b,0,Nat.zero_le _⟩ : Cursor).view

private theorem arrayView_append (a b : ByteArray) :
    arrayView (a ++ b) = arrayView a ++ arrayView b := by
  simp [arrayView, Cursor.view]

private theorem refillLoop_ofPath {h n w bytes u} (path : Entropy.RefillPath h n w bytes u)
    {initial : ByteArray} (b : Refill initial) :
    ∃ out, refillLoop h initial n b w = .ok out u ∧ arrayView out.val = arrayView b.val ++ bytes := by
  induction path generalizing b with
  | done => exact ⟨b,by rw [refillLoop]; rfl,by simp⟩
  | @read n w v u more tail call positive fits next ih =>
    have hn : n ≠ 0 := by omega
    have actual : h.read (refillRequest n) w = .ok more v := call
    obtain ⟨out,ok,view⟩ := ih (refillAppend b more)
    refine ⟨out,?_,?_⟩
    · rw [refillLoop]
      simpa only [ite_eq_right hn,ioBind_apply,actual,dite_eq_right (Nat.ne_of_gt positive)] using ok
    · change arrayView out.val = arrayView b.val ++ (arrayView more ++ tail)
      simpa only [refillAppend,arrayView_append,List.append_assoc] using view

private theorem refillBytes_ofPath {h w bytes u} (c : Cursor)
    (path : Entropy.RefillPath h (max 4096 (c.bytes.extract c.pos c.bytes.size).size) w bytes u) :
    ∃ out, refillBytes h (c.bytes.extract c.pos c.bytes.size) w = .ok out u ∧
      arrayView out.val = c.view ++ bytes := by
  obtain ⟨out,he,hout⟩ := refillLoop_ofPath path (initial := c.bytes.extract c.pos c.bytes.size) _
  refine ⟨out,he,?_⟩
  simpa only [arrayView, Cursor.view, List.drop_zero, Cursor.unread_data] using hout

/-- The actual loop terminates for any stream with a finite successful
    observation. Induct on the number of bytes needed beyond the current
    buffer, not on the number of transitions of the sampler. -/
private theorem bufferedLoop_reads (p : Sampler A) {atOffset : Nat → Void IO.RealWorld → Prop}
    (budget : Nat → Nat → Prop)
    (supply : ∀ s c t d, p.step s c = .inr (t,d) → ∀ n k w, 0 < n → budget n k → atOffset k w →
      let len := max 4096 (d.bytes.extract d.pos d.bytes.size).size
      ∃ u, Entropy.RefillPath h len w (Entropy.slice ω k len) u ∧ atOffset (k+len) u ∧ budget (n-len) (k+len))
    (initial : Cursor) (cur : BufferedState p initial) (n k : Nat) (w : Void IO.RealWorld)
    (hb : budget n k)
    (hw : atOffset k w) (a : A) (rest : List Byte)
    (hs : (p.spec cur.val.1).logical (cur.val.2.view ++ Entropy.slice ω k n) = some (a,rest)) :
    ∃ r u j, bufferedLoop p h initial cur w = .ok r u ∧ r.val.1 = a ∧ k ≤ j ∧
      (p.spec cur.val.1).logical (cur.val.2.view ++ Entropy.slice ω k (j-k)) =
        some (a,r.val.2.view) ∧ atOffset j u ∧ (∃ m, budget m j) := by
  induction n using Nat.strong_induction_on generalizing cur k w rest with
  | ind n ih =>
    have hs' := p.correct cur.val.1 cur.val.2 (Entropy.slice ω k n)
    rw [hs] at hs'
    rw [bufferedLoop, bufferedStep]
    split
    next r he =>
      obtain ⟨b,d⟩ := r
      rw [he] at hs'
      have hab : a = b := congrArg Prod.fst (Option.some.inj hs')
      subst b
      refine ⟨_,w,k,rfl,rfl,le_rfl,?_,hw,⟨n,hb⟩⟩
      simpa only [Nat.sub_self,Entropy.slice_zero,List.append_nil,he] using
        p.correct cur.val.1 cur.val.2 []
    next z he =>
      obtain ⟨s,d⟩ := z
      rw [he] at hs'
      change some (a,rest) = (p.spec s).logical (d.view ++ Entropy.slice ω k n) at hs'
      have hn : 0 < n := by
        by_contra! hn
        rw [Nat.eq_zero_of_le_zero hn,Entropy.slice_zero,List.append_nil] at hs'
        rw [p.waiting _ _ _ _ he] at hs'
        contradiction
      obtain ⟨v,path,hv,moreBudget⟩ := supply _ _ s d he n k w hn hb hw
      obtain ⟨out,hout,hview⟩ := refillBytes_ofPath d path
      -- Unfold the two binds of the executable loop at the actual read result.
      simp only [ioBind_apply, ioPure_apply, hout]
      let len := max 4096 (d.bytes.extract d.pos d.bytes.size).size
      have hlen : 0 < len := by dsimp [len]; omega
      have hslice (m : Nat) : Entropy.slice ω k len ++ Entropy.slice ω (k+len) m =
          Entropy.slice ω k (len+m) := Entropy.slice_append ..
      have hin : (p.spec s).logical (arrayView out.val ++ Entropy.slice ω (k+len) (n-len)) =
          some (a,rest ++ Entropy.slice ω (k+n) (len-n)) := by
        rw [hview,List.append_assoc,hslice]
        have heq : len + (n-len) = n + (len-n) := by omega
        rw [heq, ← Entropy.slice_append, ← List.append_assoc]
        exact (p.spec s).extend hs'.symm _
      let next := bufferedNext p initial cur (s,d) he out
      obtain ⟨r,u,j,heval,ha,hj,hr,huj,hbudget⟩ := ih (n-len) (by omega) next _ _ moreBudget hv _ hin
      change k+len ≤ j at hj
      refine ⟨r,u,j,heval,ha,by omega,?_,huj,hbudget⟩
      have heq : j-k = len+(j-(k+len)) := by omega
      rw [p.correct,he,heq]
      change (p.spec s).logical (d.view ++ Entropy.slice ω k (len+(j-(k+len)))) = _
      rw [← hslice,← List.append_assoc,← hview]
      exact hr

private theorem runBuffered_followsOn (p : Sampler A) {atOffset : Nat → Void IO.RealWorld → Prop}
    (budget : Nat → Nat → Prop)
    (supply : ∀ s c t d, p.step s c = .inr (t,d) → ∀ n k w, 0 < n → budget n k → atOffset k w →
      let len := max 4096 (d.bytes.extract d.pos d.bytes.size).size
      ∃ u, Entropy.RefillPath h len w (Entropy.slice ω k len) u ∧ atOffset (k+len) u ∧ budget (n-len) (k+len))
    (i j : Nat) (c : Cursor) (w : Void IO.RealWorld) (hc : Entropy.CursorAt ω i j c) (hw : atOffset j w)
    (a : A) (t : Sampling.Trace p.logical a) (ht : Entropy.slice ω i t.val.length = t.val)
    (hb : budget (t.val.length - (j-i)) j) :
    ∃ d u k, p.runBuffered h c w = .ok (a,d) u ∧ j ≤ k ∧
      Entropy.CursorAt ω (i + t.val.length) k d ∧ atOffset k u ∧ (∃ m, budget m k) := by
  obtain ⟨hij,hc⟩ := hc
  let n := t.val.length - (j-i)
  have heq : (j-i)+n = t.val.length + ((j-i)-t.val.length) := by dsimp [n]; omega
  have hpos : i+(j-i) = j := by omega
  have hs : (p.spec p.initial).logical (c.view ++ Entropy.slice ω j n) =
      some (a,Entropy.slice ω (i+t.val.length) ((j-i)-t.val.length)) := by
    rw [hc, show Entropy.slice ω j n = Entropy.slice ω (i+(j-i)) n from by rw [hpos],
      Entropy.slice_append,heq,← Entropy.slice_append,ht]
    exact Sampling.trace_extend p.logical_causal t _
  let start : BufferedState p c := ⟨(p.initial,c),⟨[],fun h => h⟩⟩
  obtain ⟨r,u,k,he,ha,hjk,hr,hu,hbudget⟩ := bufferedLoop_reads p budget supply c start n j w hb hw _ _ hs
  have hcs : c.view ++ Entropy.slice ω j (k-j) = Entropy.slice ω i (k-i) := by
    have he : j-i+(k-j) = k-i := by omega
    simpa only [hc, hpos, he] using Entropy.slice_append ω i (j-i) (k-j)
  rw [hcs] at hr
  change p.logical (Entropy.slice ω i (k-i)) = _ at hr
  have hle : t.val.length ≤ k-i := by
    by_contra! hl
    have hsplit : Entropy.slice ω i (k-i) ++ Entropy.slice ω k (t.val.length-(k-i)) = t.val := by
      have hi : i+(k-i) = k := by omega
      have he : k-i+(t.val.length-(k-i)) = t.val.length := by omega
      simpa only [hi,he,ht] using Entropy.slice_append ω i (k-i) (t.val.length-(k-i))
    have h := p.extend hr (Entropy.slice ω k (t.val.length-(k-i)))
    rw [hsplit,t.property] at h
    have hlen := congrArg List.length (congrArg Prod.snd (Option.some.inj h))
    simp only [List.length_nil,List.length_append,Entropy.slice_length] at hlen
    omega
  have hsplit : t.val ++ Entropy.slice ω (i+t.val.length) (k-i-t.val.length) =
      Entropy.slice ω i (k-i) := by
    have hsum : t.val.length+(k-i-t.val.length) = k-i := by omega
    simpa only [ht,hsum] using Entropy.slice_append ω i t.val.length (k-i-t.val.length)
  have hd := Sampling.trace_extend p.logical_causal t (Entropy.slice ω (i+t.val.length) (k-i-t.val.length))
  rw [hsplit,hr] at hd
  refine ⟨r.val.2,u,k,?_,hjk,?_,hu,hbudget⟩
  · unfold runBuffered runBufferedCertified
    change ((bufferedLoop p h c start) >>= fun z => pure z.val) w = _
    simp only [ioBind_apply, he, ioPure_apply]
    exact congrArg (fun b => EST.Out.ok (b,r.val.2) u) ha
  · refine ⟨by omega,?_⟩
    have hsub : k-(i+t.val.length) = k-i-t.val.length := by omega
    rw [hsub]
    exact congrArg Prod.snd (Option.some.inj hd)

/-- The native buffered driver returns the value of the actual consumed
    stream prefix. The cursor is the unread interval, not a fresh buffer. -/
theorem runBuffered_follows (p : Sampler A) : Entropy.Follows p.runBuffered p.logical := by
  intro h ω atOffset reads i j c w hc hw a t ht
  obtain ⟨d,u,k,call,hk,cursor,offset,_⟩ := p.runBuffered_followsOn (fun _ _ => True) (by
    intro _ _ _ d _ _ k w _ _ hw
    let len := max 4096 (d.bytes.extract d.pos d.bytes.size).size
    obtain ⟨u,path,offset⟩ := Entropy.ReadsWithin.refillPath
      (reads.restrict (fun n req => n + req.toNat ≤ k+len)) len k w hw le_rfl
    exact ⟨u,path,offset,trivial⟩) i j c w hc hw a t ht trivial
  exact ⟨d,u,k,call,hk,cursor,offset⟩

/-- A cap on the bytes fetched by one refill, including the driver's
    minimum bulk request. It does not bound the sampler's trace length. -/
def RefillBound (p : Sampler A) (cap : Nat) : Prop :=
  ∀ s c t d, p.step s c = .inr (t,d) → max 4096 (d.bytes.extract d.pos d.bytes.size).size ≤ cap

/-- A terminating logical trace needs only a finite physical prefix.
    One refill consumes at least one of the missing logical bytes when
    there is a wait, and may prefetch up to `cap` bytes. The sufficient
    bound below includes prefetch and holds for arbitrary short reads. -/
theorem runBuffered_followsRefillsWithin (p : Sampler A) {cap limit : Nat} (bounded : p.RefillBound cap)
    (reads : Entropy.RefillsWithin h ω atOffset cap limit)
    (i j : Nat) (c : Cursor) (w : Void IO.RealWorld) (hc : Entropy.CursorAt ω i j c) (hw : atOffset j w)
    (a : A) (t : Sampling.Trace p.logical a) (ht : Entropy.slice ω i t.val.length = t.val)
    (enough : j + (t.val.length - (j-i)) * cap ≤ limit) :
    ∃ d u k, p.runBuffered h c w = .ok (a,d) u ∧ j ≤ k ∧ k ≤ limit ∧
      Entropy.CursorAt ω (i + t.val.length) k d ∧ atOffset k u := by
  obtain ⟨d,u,k,call,hk,cursor,offset,m,hm⟩ := p.runBuffered_followsOn
    (fun n k => k + n * cap ≤ limit) (by
      intro s c t d wait n k w hn hb hw
      let len := max 4096 (d.bytes.extract d.pos d.bytes.size).size
      have hlen : len ≤ cap := bounded _ _ _ _ wait
      have pos : 0 < len := by dsimp [len]; omega
      have mul : (n-len+1) * cap ≤ n * cap := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at mul
      have more : k + len + (n-len) * cap ≤ limit := by omega
      obtain ⟨u,path,atEnd⟩ := reads len k w hw (le_max_left ..) hlen (by omega)
      exact ⟨u,path,atEnd,more⟩) i j c w hc hw a t ht enough
  exact ⟨d,u,k,call,hk,by omega,cursor,offset⟩

/-- Apart from the bytes already buffered, only the final refill can
    overshoot the logical endpoint. A prefix needs no per-byte multiplier. -/
theorem runBuffered_followsHorizon (p : Sampler A) {cap limit : Nat} (bounded : p.RefillBound cap)
    (reads : Entropy.RefillsWithin h ω atOffset cap limit)
    (i j : Nat) (c : Cursor) (w : Void IO.RealWorld) (hc : Entropy.CursorAt ω i j c) (hw : atOffset j w)
    (a : A) (t : Sampling.Trace p.logical a) (ht : Entropy.slice ω i t.val.length = t.val)
    (enough : Entropy.readHorizon cap (i + t.val.length) j ≤ limit) :
    ∃ d u k, p.runBuffered h c w = .ok (a,d) u ∧ j ≤ k ∧ k ≤ limit ∧
      Entropy.CursorAt ω (i + t.val.length) k d ∧ atOffset k u := by
  have start : Entropy.readHorizon cap (j + (t.val.length - (j-i))) j =
      Entropy.readHorizon cap (i + t.val.length) j := by
    have hij := hc.1
    unfold Entropy.readHorizon
    split <;> split <;> omega
  obtain ⟨d,u,k,call,advance,atCursor,atEnd,m,hm⟩ := p.runBuffered_followsOn
    (fun n k => Entropy.readHorizon cap (k+n) k ≤ limit) (by
      intro s c t d wait n k w hn hb hw
      let len := max 4096 (d.bytes.extract d.pos d.bytes.size).size
      have fits : len ≤ cap := bounded _ _ _ _ wait
      have more : Entropy.readHorizon cap (k+len+(n-len)) (k+len) ≤ limit :=
        (Entropy.readHorizon_refill hn fits).trans hb
      obtain ⟨u,path,atNext⟩ := reads len k w hw (le_max_left ..) fits
        ((Entropy.le_readHorizon ..).trans more)
      exact ⟨u,path,atNext,more⟩) i j c w hc hw a t ht (start ▸ enough)
  exact ⟨d,u,k,call,advance,(Entropy.le_readHorizon ..).trans hm,atCursor,atEnd⟩

theorem runBuffered_followsWithin (p : Sampler A) {cap limit : Nat} (bounded : p.RefillBound cap)
    (reads : Entropy.ReadsWithin h ω atOffset limit)
    (i j : Nat) (c : Cursor) (w : Void IO.RealWorld) (hc : Entropy.CursorAt ω i j c) (hw : atOffset j w)
    (a : A) (t : Sampling.Trace p.logical a) (ht : Entropy.slice ω i t.val.length = t.val)
    (enough : j + (t.val.length - (j-i)) * cap ≤ limit) :
    ∃ d u k, p.runBuffered h c w = .ok (a,d) u ∧ j ≤ k ∧ k ≤ limit ∧
      Entropy.CursorAt ω (i + t.val.length) k d ∧ atOffset k u :=
  p.runBuffered_followsRefillsWithin bounded (reads.refillsWithin cap) i j c w hc hw a t ht enough

/-- The single public sampler type derives both finite and buffered execution
    from the chunk transition. FiniteSampler is used only as a proof view. -/
@[inline] def pure (a : A) : Sampler A := atomic (FiniteSampler.pure a)
@[inline] def byte : Sampler Byte := atomic FiniteSampler.byte

instance : Monad Sampler where
  pure := pure
  bind := bind

theorem RefillBound.bind {p : Sampler A} {f : A → Sampler B} {cap : Nat}
    (left : p.RefillBound cap) (right : ∀ a, (f a).RefillBound cap) : (p.bind f).RefillBound cap := by
  intro s c t d wait
  change bindStep p f s c = .inr (t,d) at wait
  have onRight (a : A) (s : (f a).State) (cur : Cursor)
      (h : rightStep p f a s cur = .inr (t,d)) :
      max 4096 (d.bytes.extract d.pos d.bytes.size).size ≤ cap := by
    unfold rightStep at h
    cases next : (f a).step s cur with
    | inl z => simp [next] at h
    | inr z =>
      obtain ⟨u,e⟩ := z
      have eq : e = d := congrArg Prod.snd (Sum.inr.inj (by simpa only [next] using h))
      exact eq ▸ right a s cur u e next
  cases s with
  | inr state => exact onRight state.1 state.2 c wait
  | inl s =>
    cases next : p.step s c with
    | inr z =>
      obtain ⟨u,e⟩ := z
      have eq : e = d := congrArg Prod.snd (Sum.inr.inj (by simpa only [bindStep,next] using wait))
      exact eq ▸ left s c u e next
    | inl z =>
      obtain ⟨a,e⟩ := z
      cases pass : (f a).step (f a).initial e with
      | inl z => simp [bindStep,next,pass] at wait
      | inr z =>
        obtain ⟨u,c'⟩ := z
        have eq : c' = d := congrArg Prod.snd (Sum.inr.inj (by simpa only [bindStep,next,pass] using wait))
        exact eq ▸ right a (f a).initial e u c' pass

private theorem freshStep_refillBound {cap : Nat} (body : S → Sampler (Sum A S))
    (rank : S → Nat) (h : FiniteSampler.RankedProgress (initialBody body) rank)
    (bounded : ∀ s, (body s).RefillBound cap) (s : S) (c : Cursor) (u : LoopState body) (d : Cursor)
    (wait : freshStep body rank h s c = .inr (u,d)) : max 4096 (d.bytes.extract d.pos d.bytes.size).size ≤ cap := by
  rw [freshStep_eq] at wait
  cases step : (body s).step (body s).initial c with
  | inr p =>
    obtain ⟨v,e⟩ := p
    rw [step] at wait
    cases wait
    exact bounded s _ _ _ _ step
  | inl p =>
    obtain ⟨a,e⟩ := p
    cases a with
    | inl a => rw [step] at wait; cases wait
    | inr t =>
      rw [step] at wait
      exact freshStep_refillBound body rank h bounded t e u d wait
termination_by (c.view.length,rank s)
decreasing_by
  apply h s c t e
  change ((body s).step (body s).initial c).result = _
  rw [step]
  rfl

theorem RefillBound.rankedLoop {cap : Nat} {body : S → Sampler (Sum A S)}
    (bounded : ∀ s, (body s).RefillBound cap) (rank : S → Nat)
    (h : FiniteSampler.RankedProgress (initialBody body) rank) (s : S) :
    (rankedLoop body rank h s).RefillBound cap := by
  intro v c u d wait
  change nestedStep body rank h v c = .inr (u,d) at wait
  cases v with
  | start t => exact freshStep_refillBound body rank h bounded t c u d wait
  | suspended t state =>
    simp only [nestedStep] at wait
    cases step : (body t).step state c with
    | inr p =>
      obtain ⟨v,e⟩ := p
      rw [step] at wait
      cases wait
      exact bounded t _ _ _ _ step
    | inl p =>
      obtain ⟨a,e⟩ := p
      cases a with
      | inl a => rw [step] at wait; cases wait
      | inr t' =>
        rw [step] at wait
        exact freshStep_refillBound body rank h bounded t' e u d wait

theorem RefillBound.loop {cap : Nat} {body : S → Sampler (Sum A S)}
    (bounded : ∀ s, (body s).RefillBound cap) (h : FiniteSampler.Progress (initialBody body)) (s : S) :
    (loop body h s).RefillBound cap :=
  RefillBound.rankedLoop bounded _ _ s

theorem pure_refillBound (a : A) (cap : Nat) : (pure a).RefillBound cap := by
  intro s c t d wait
  simp [pure,atomic,FiniteSampler.pure] at wait

/-- A byte sampler only waits when nothing is buffered, so its refill
    is exactly the driver's minimum bulk read. -/
theorem byte_refillBound : byte.RefillBound 4096 := by
  intro s c t d wait
  simp only [byte, atomic, FiniteSampler.byte] at wait
  cases h : c.read with
  | some z => simp [h] at wait
  | none =>
    have same : c = d := congrArg Prod.snd (Sum.inr.inj (by simpa only [h] using wait))
    subst d
    have exhausted : c.bytes.size ≤ c.pos := by
      unfold Cursor.read at h
      split at h <;> simp_all only [reduceCtorEq, Nat.not_lt]
    have empty : (c.bytes.extract c.pos c.bytes.size).size = 0 := by
      simp [Nat.sub_eq_zero_of_le exhausted]
    simp [empty]

theorem RefillBound.mono {p : Sampler A} {cap larger : Nat} (h : p.RefillBound cap) (le : cap ≤ larger) :
    p.RefillBound larger := fun s c t d wait => (h s c t d wait).trans le

@[simp] theorem run_pure (a : A) (c : Cursor) :
    (pure a).run c = some (a,c) := rfl

@[simp] theorem run_byte (c : Cursor) : byte.run c = c.read :=
  run_atomic FiniteSampler.byte c

theorem logical_bind (p : Sampler A) (f : A → Sampler B) :
    (p.bind f).logical = p.logical >>= fun a => (f a).logical := by
  funext xs
  unfold logical
  rw [run_bind]
  exact congrFun (FiniteSampler.logical_bind (p.spec p.initial)
    (fun a => (f a).spec (f a).initial)) xs


theorem law_bind (p : Sampler A) (f : A → Sampler B) (b : B) :
    (p.bind f).law b = ∑' a, p.law a * (f a).law b := by
  unfold law
  rw [logical_bind]
  exact Sampling.denote_bind p.logical (fun a => (f a).logical) p.logical_causal b

abbrev Progress (body : S → Sampler (Sum A S)) := FiniteSampler.Progress (initialBody body)

def loopRun (body : S → Sampler (Sum A S)) (h : Progress body)
    (s : S) (c : Cursor) : Option (A × Cursor) :=
  (loop body h s).run c

theorem loopRun_eq (body : S → Sampler (Sum A S)) (h : Progress body)
    (s : S) (c : Cursor) :
    loopRun body h s c =
      match (body s).run c with
      | none => none
      | some (.inl a,d) => some (a,d)
      | some (.inr t,d) => loopRun body h t d := by
  let rank : S → Nat := fun _ => 0
  let hr : FiniteSampler.RankedProgress (initialBody body) rank :=
    fun s c t d he => Prod.Lex.left _ _ (h s c t d he)
  change (rankedLoop body rank hr s).run c = _
  rw [run_rankedLoop,finite_loop_eq]
  change (match (body s).run c with
    | none => none
    | some (.inl a,d) => some (a,d)
    | some (.inr t,d) => FiniteSampler.rankedRun (initialBody body) rank hr t d) = _
  cases he : (body s).run c with
  | none => rfl
  | some z =>
    obtain ⟨z,d⟩ := z
    cases z with
    | inl a => rfl
    | inr t => exact (run_rankedLoop body rank hr t d).symm

def replay (p : Sampler A) (xs : List Byte) (chunks : List (List Byte)) :
    Option (A × List Byte) := replayFrom p p.initial xs chunks

theorem replay_eq (p : Sampler A) (xs : List Byte) (chunks : List (List Byte)) :
    replay p xs chunks = p.logical (xs ++ chunks.flatten) :=
  replayFrom_eq p p.initial xs chunks

/-- Splitting a finite refill schedule at a completed release preserves both
    the next release and the unused entropy. This is a replay property,
    independent of the IO driver's choice of refill sizes. -/
theorem replay_bind (p : Sampler A) (f : A → Sampler B)
    (xs : List Byte) (chunks more : List (List Byte)) (a : A) (rest : List Byte)
    (h : p.replay xs chunks = some (a,rest)) :
    (p.bind f).replay xs (chunks ++ more) = (f a).replay rest more := by
  rw [replay_eq] at h
  rw [replay_eq (p.bind f), replay_eq (f a), logical_bind]
  simp only [List.flatten_append, ← List.append_assoc]
  change (p.logical ((xs ++ chunks.flatten) ++ more.flatten) >>= fun (b,tail) =>
    (f b).logical tail) = (f a).logical (rest ++ more.flatten)
  rw [p.extend h more.flatten]
  rfl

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
    unfold logical
    rw [run_byte,read_refines,view_cursor]
  unfold law
  rw [he]
  exact Sampling.denote_readByte b


theorem subprobability (p : Sampler A) : (∑' a, p.law a) ≤ 1 :=
  Sampling.subprobability p.logical p.logical_causal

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
  change (byte.bind fun b => pure (if b.val < 128 then Sum.inr (n+1) else Sum.inl n)).run c = some (.inr t,d) at h
  rw [run_bind,run_byte] at h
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
  rw [loopRun_eq]
  cases hr : c.read with
  | none =>
    have hbody : (geomBody n).run c = none := by
      unfold geomBody
      rw [run_bind,run_byte]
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
      unfold geomBody
      rw [run_bind,run_byte]
      change (c.read >>= fun (b,e) =>
        some ((if b.val < 128 then Sum.inr (n+1) else Sum.inl n),e)) = _
      rw [hr]
      rfl
    by_cases hb : b.val < 128
    · rw [ite_eq_left hb] at hbody
      rw [hbody]
      simp [hb,geomFrom,loopRun]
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
    rw [run_bind,run_byte]
    change viewResult ((cursor xs).read >>= fun (b,d) =>
        if b.val < 128 then (geomFrom (n+1)).run d else some (n,d)) =
      viewResult ((cursor xs).read >>= fun (b,d) =>
        (if b.val < 128 then geomFrom (n+1) else pure n).run d)
    cases hr : (cursor xs).read with
    | none => rfl
    | some r =>
      obtain ⟨b,d⟩ := r
      by_cases hb : b.val < 128 <;> simp [hb]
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
@[inline] def pair (p : Sampler A) (q : Sampler B) : Sampler (A × B) :=
  p.bind fun a => q.bind fun b => pure (a,b)

theorem RefillBound.pair {p : Sampler A} {q : Sampler B} {cap : Nat}
    (hp : p.RefillBound cap) (hq : q.RefillBound cap) : (pair p q).RefillBound cap :=
  hp.bind (fun a => hq.bind (fun b => pure_refillBound (a,b) cap))

/-- The native driver's two successive successful releases have the exact
    cursor-level trace of the typed independent product. -/
theorem BufferedRun.pair (p : Sampler A) (q : Sampler B)
    {c d e : Cursor} {chunks more : List ByteArray} {a : A} {b : B}
    (hp : BufferedRun p p.initial c chunks a d)
    (hq : BufferedRun q q.initial d more b e) :
    BufferedRun (pair p q) (pair p q).initial c (chunks ++ more) (a,b) e := by
  have hfinal : BufferedRun (pure (a,b)) (pure (a,b)).initial e [] (a,b) e :=
    .done rfl
  have hright := BufferedRun.bind q (fun b => pure (a,b)) hq hfinal
  rw [List.append_nil] at hright
  exact BufferedRun.bind p (fun a => q.bind fun b => pure (a,b)) hp hright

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
@[inline] def map (f : A → B) (p : Sampler A) : Sampler B :=
  p.bind fun a => pure (f a)

/-- Fuse a deterministic continuation without constructing a pure sampler.
    Keep the original state type so compiler substitution is proved by equality. -/
private def mapStep (f : A → B) (p : Sampler A) :
    BindState p (fun a => pure (f a)) → Cursor →
      Chunk B (BindState p (fun a => pure (f a)))
  | .inr ⟨a,_⟩, c => .inl (f a,c)
  | .inl s, c =>
    match p.step s c with
    | .inr (t,d) => .inr (.inl t,d)
    | .inl (a,d) => .inl (f a,d)

private theorem mapStep_eq (f : A → B) (p : Sampler A) :
    mapStep f p = bindStep p (fun a => pure (f a)) := by
  funext s c
  cases s with
  | inl s =>
    cases h : p.step s c <;> simp [mapStep,bindStep,h,pure,atomic,FiniteSampler.pure]
  | inr z =>
    obtain ⟨a,u⟩ := z
    cases u
    rfl

theorem RefillBound.map {p : Sampler A} {cap : Nat} (h : p.RefillBound cap) (f : A → B) :
    (map f p).RefillBound cap :=
  h.bind (fun a => pure_refillBound (f a) cap)

@[no_expose] def mapFast (f : A → B) (p : Sampler A) : Sampler B where
  State := BindState p (fun a => pure (f a))
  initial := .inl p.initial
  step := mapStep f p
  stateCausal := by
    rw [mapStep_eq]
    exact (map f p).stateCausal
  resume := by
    rw [mapStep_eq]
    exact (map f p).resume

private theorem sameTransition {S : Type} {initial : S}
    {step step' : S → Cursor → Chunk B S} (h : step = step')
    {hc hc' hr hr'} :
    (Sampler.mk S initial step hc hr : Sampler B) =
      Sampler.mk S initial step' hc' hr' := by
  subst step'
  rfl

@[csimp] theorem map_compiler_eq : @map = @mapFast := by
  funext A B f p
  unfold mapFast map bind
  exact sameTransition (mapStep_eq f p).symm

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
    rw [run_bind]
    change viewResult (loopRun body h s (cursor xs)) =
      viewResult ((body s).run (cursor xs) >>= fun (z,d) => (next z).run d)
    rw [loopRun_eq]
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
  rw [run_bind] at h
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

theorem RefillBound.retry {p : Sampler (Sum A Unit)} {cap : Nat} (hp : p.RefillBound cap)
    (h : Progress (fun _ : Unit => p)) : (retry p h).RefillBound cap :=
  RefillBound.loop (fun _ => hp) h ()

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
  rw [loopRun_eq] at hr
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

/-- A single positive accepted mass rules out certain rejection. Normalization
    of the proposal is not needed for this inequality. -/
theorem retry_reject_lt (p : Sampler (Sum A Unit)) (a : A)
    (ha : 0 < p.law (.inl a)) : p.law (.inr ()) < 1 := by
  have hs := p.subprobability
  rw [sum_unit] at hs
  have hb : p.law (.inl a) + p.law (.inr ()) ≤ 1 :=
    (add_le_add (le_tsum (fun z : A => p.law (.inl z)) a) le_rfl).trans hs
  have hf (z : Sum A Unit) := finite_of_le_one (law_le_one p z)
  have hr := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hb
  rw [ENNReal.toReal_add (hf _) (hf _),ENNReal.toReal_one] at hr
  have hap := ENNReal.toReal_pos (ne_of_gt ha) (hf _)
  apply (ENNReal.toReal_lt_toReal (hf _) (by simp)).1
  simp only [ENNReal.toReal_one]
  linarith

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

/-- The acceptance denominator is strictly positive. -/
theorem retry_acceptance_pos (p : Sampler (Sum A Unit))
    (hr : p.law (.inr ()) < 1) : 0 < 1-(p.law (.inr ())).toReal := by
  apply sub_pos.mpr
  simpa using (ENNReal.toReal_lt_toReal (finite_of_le_one hr.le) (by simp)).2 hr

/-- The same retry law in the native codomain of probability laws. -/
theorem retry_law_ennreal (p : Sampler (Sum A Unit))
    (h : Progress (fun _ : Unit => p)) (hr : p.law (.inr ()) < 1) (a : A) :
    (retry p h).law a = p.law (.inl a) /
      ENNReal.ofReal (1-(p.law (.inr ())).toReal) := by
  rw [← ENNReal.ofReal_toReal (finite_of_le_one (law_le_one (retry p h) a)),
    retry_law p h hr, ENNReal.ofReal_div_of_pos (retry_acceptance_pos p hr),
    ENNReal.ofReal_toReal (finite_of_le_one (law_le_one p (.inl a)))]

/-- A relative point-mass identity survives rejection normalization. -/
theorem retry_law_relative (p : Sampler (Sum A Unit))
    (h : Progress (fun _ : Unit => p)) (hr : p.law (.inr ()) < 1)
    (a b : A) (w : ℝ≥0∞) (hw : p.law (.inl a) = p.law (.inl b)*w) :
    (retry p h).law a = (retry p h).law b*w := by
  rw [retry_law_ennreal p h hr a,retry_law_ennreal p h hr b,hw]
  simp only [div_eq_mul_inv]
  ac_rfl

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

#print axioms law_bind
#print axioms subprobability
#print axioms normalized_bind
#print axioms loop
end Sampler
end Compact

open Compact (Sampler)


/-- The sampler law respects the mathematical probability operations. -/
theorem Compact.Sampler.pure_law_dirac (a : A) :
    (Compact.Sampler.pure a).law = Law.dirac a := by
  classical
  funext b
  exact Sampler.law_pure a b

theorem Compact.Sampler.bind_law (p : Sampler A) (f : A → Sampler B) :
    (p.bind f).law = Law.bind p.law (fun a => (f a).law) := by
  funext b
  exact Sampler.law_bind p f b

theorem Compact.Sampler.pair_law_product (p : Sampler A) (q : Sampler B) :
    (Sampler.pair p q).law = Law.product p.law q.law := by
  funext ab
  obtain ⟨a,b⟩ := ab
  exact Sampler.pair_law p q a b

theorem Compact.Sampler.map_law_push (p : Compact.Sampler A) (f : A → B) :
    (Compact.Sampler.map f p).law = Law.push p.law f := by
  classical
  funext b
  rw [Compact.Sampler.map,Compact.Sampler.law_bind]
  unfold Law.push
  apply tsum_congr
  intro x
  rw [Compact.Sampler.law_pure]
  by_cases h : f x = b <;> simp [h,Ne.symm]

/-- Deterministic postprocessing of a sampled value has exactly the
    pushforward law, including many-to-one functions. -/
theorem mass_bind_pure (p : Sampler A) (f : A → B) (event : B → Bool) :
    Law.mass (p.bind fun a => Sampler.pure (f a)).law event =
      Law.mass p.law (event ∘ f) := by
  change Law.mass (Sampler.map f p).law event = _
  rw [Sampler.map_law_push, Law.push_mass]


end OpenDP
