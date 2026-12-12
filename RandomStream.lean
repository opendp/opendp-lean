import Std
import Init.Internal.Order.MonadTail

set_option warningAsError true

namespace OpenDP.RandomStream
open Lean.Order
open scoped Lean.Order

/-- A single executable implementation, parameterized by the effect of
    drawing a byte. Recursion is justified by the standard tail-monad order. -/
@[specialize]
def untilSome [Monad m] [MonadTail m] [Nonempty α] (draw : m (Option α)) : m α := do
  match ← draw with
  | some a => pure a
  | none => untilSome draw
partial_fixpoint monotonicity by
  intro f g h
  apply MonadTail.bind_mono_right
  intro x
  cases x with
  | none => first | exact h | exact h _
  | some a => exact Lean.Order.PartialOrder.rel_refl

/-- The pure semantics supplies a finite prefix of an infinite random tape.
    None indicates that the computation needs more input or diverges. -/
abbrev Tape := StateT (List UInt8) Option

def readByte : Tape UInt8
  | [] => none
  | b :: rest => some (b, rest)

/-- 85 accepting bytes for true, 170 for false, one rejection. -/
def classify (b : UInt8) : Option Bool :=
  if b.toNat < 85 then some true
  else if b.toNat < 255 then some false
  else none

@[specialize]
def bernoulliThird [Monad m] [MonadTail m] (byte : m UInt8) : m Bool :=
  untilSome (classify <$> byte)

theorem tape_empty : bernoulliThird readByte [] = none := by
  unfold bernoulliThird
  rw [untilSome.eq_1]
  rfl

private theorem bind_run (p : Tape α) (f : α → Tape β) (xs : List UInt8) :
    (p >>= f) xs = (p xs >>= fun (a, s) => f a s) := rfl

theorem tape_step (b : UInt8) (xs : List UInt8) :
    bernoulliThird readByte (b :: xs) =
      match classify b with
      | some a => some (a, xs)
      | none => bernoulliThird readByte xs := by
  unfold bernoulliThird
  conv => lhs; rw [untilSome.eq_1]
  rw [bind_run]
  have hd : (classify <$> readByte : Tape (Option Bool)) (b :: xs) =
      some (classify b, xs) := rfl
  rw [hd]
  cases h : classify b <;> rfl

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

theorem bernoulli_causal : Causal (bernoulliThird readByte) := by
  intro xs
  induction xs with
  | nil => intro a rest h; rw [tape_empty] at h; contradiction
  | cons b xs ih =>
    intro a rest h
    rw [tape_step] at h
    cases hb : classify b with
    | some value =>
      rw [hb] at h
      cases h
      refine ⟨[b], rfl, ?_⟩
      intro tail
      change bernoulliThird readByte (b :: tail) = some (a, tail)
      rw [tape_step, hb]
    | none =>
      rw [hb] at h
      obtain ⟨used, hu, htail⟩ := ih a rest h
      refine ⟨b :: used, by simp [hu], ?_⟩
      intro tail
      change bernoulliThird readByte (b :: (used ++ tail)) = some (a, tail)
      rw [tape_step, hb]
      exact htail tail

def byteCount (o : Option Bool) : Nat :=
  (List.range 256).countP (fun n => classify (UInt8.ofNat n) == o)

set_option maxRecDepth 4096 in
theorem byte_counts : byteCount (some true) = 85 ∧
    byteCount (some false) = 170 ∧ byteCount none = 1 := by decide

#print axioms untilSome.eq_1
#print axioms bernoulli_causal
#print axioms byte_counts

end OpenDP.RandomStream
