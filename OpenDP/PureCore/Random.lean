module

public import OpenDP.Samplers
public import OpenDP.Probability.Push

@[expose] public section

open scoped ENNReal

namespace OpenDP.PureCore

open Compact (Sampler Cursor)

set_option warningAsError true

/-! # Randomized programs with host calls

A `Random A` is a program that draws from small samplers and calls host
components, then returns an `A`. It is a finite tree: every path ends in
`pure`, so its law needs no bound on the number of calls.

A host component is code the library cannot inspect. Its law is not a
value in the program. It is supplied by an environment, and every theorem
about a program holds for every honest environment. -/

/-- A host component, for this trial with integer arguments and replies.
    A reply is `some r`, or `none` when the host fails: a failure is an
    outcome of the call, so the component's claim covers it like any other
    reply. `claim` is what the component declares about its reply law. It
    must be satisfiable by some kernel, so that honest environments exist.

    `accepts` is a runtime defence and no part of the model: the driver
    rejects a reply it refuses, which poisons the release. A claim that
    implies every reply is accepted makes the check redundant in every
    honest environment. -/
structure Component where
  name : String
  claim : (Int → Law (Option Int)) → Prop
  realizable : ∃ k : Int → Law (Option Int), (∀ a, (k a).IsProbability) ∧ claim k
  accepts : Option Int → Bool := fun _ => true

/-- An environment: a reply law for each component, satisfying its claim.
    Native execution is assumed to realize some environment: each host
    call's reply is drawn from its component's law, independently of
    everything else in the execution. -/
structure Env where
  reply : Component → Int → Law (Option Int)
  probability : ∀ c a, (reply c a).IsProbability
  honest : ∀ c : Component, c.claim (reply c)

theorem Env.nonempty : Nonempty Env :=
  ⟨⟨fun c => Classical.choose c.realizable, fun c => (Classical.choose_spec c.realizable).1,
    fun c => (Classical.choose_spec c.realizable).2⟩⟩

/-- Draws from small samplers and host calls, then a value of any type. The
    sampler outputs stay in `Type`, so a large output such as a queryable
    does not raise the universe. -/
inductive Random (A : Type u) : Type (max 1 u) where
  | pure (a : A)
  | sample {B : Type} (p : Sampler B) (k : B → Random A)
  | call (c : Component) (arg : Int) (k : Option Int → Random A)

namespace Random

def ofSampler {A : Type} (p : Sampler A) : Random A := .sample p .pure

def map (f : A → B) : Random A → Random B
  | .pure a => .pure (f a)
  | .sample p k => .sample p fun b => map f (k b)
  | .call c a k => .call c a fun r => map f (k r)

def bind : Random A → (A → Random B) → Random B
  | .pure a, f => f a
  | .sample p k, f => .sample p fun b => bind (k b) f
  | .call c a k, f => .call c a fun r => bind (k r) f

/-- Execute on a finite tape. A host call cannot run here and gives `none`. -/
def run : Random A → Cursor → Option (A × Cursor)
  | .pure a, c => some (a, c)
  | .sample p k, c => match p.run c with
    | some (b, d) => run (k b) d
    | none => none
  | .call .., _ => none

noncomputable def law (E : Env) : Random A → Law A
  | .pure a => Law.dirac a
  | .sample p k => Law.bind p.law fun b => law E (k b)
  | .call c a k => (E.reply c a).bind fun r => law E (k r)

/-- Every sampler drawn terminates with probability one. Host replies are
    probability laws by the environment. -/
def Normalized : Random A → Prop
  | .pure _ => True
  | .sample p k => p.Normalized ∧ ∀ b, Normalized (k b)
  | .call _ _ k => ∀ r, Normalized (k r)

theorem law_probability (E : Env) : ∀ (r : Random A), r.Normalized → (r.law E).IsProbability
  | .pure a, _ => Law.dirac_probability a
  | .sample _ k, ⟨hp, hk⟩ =>
    Law.bind_probability _ _ hp fun b => law_probability E (k b) (hk b)
  | .call c a k, hk =>
    Law.bind_probability _ _ (E.probability c a) fun r => law_probability E (k r) (hk r)

theorem pure_law (E : Env) (a : A) : (pure a).law E = Law.dirac a := rfl

theorem pure_normalized (a : A) : (pure a).Normalized := trivial

theorem map_law (E : Env) (f : A → B) : ∀ r : Random A, (map f r).law E = (r.law E).push f
  | .pure a => (Law.dirac_push a f).symm
  | .sample p k => by
    change Law.bind p.law (fun b => (map f (k b)).law E) = (Law.bind p.law fun b => (k b).law E).push f
    rw [Law.push_bind_right]
    exact congrArg _ (funext fun b => map_law E f (k b))
  | .call c a k => by
    change (E.reply c a).bind (fun r => (map f (k r)).law E) =
      ((E.reply c a).bind fun r => (k r).law E).push f
    rw [Law.push_bind_right]
    exact congrArg _ (funext fun r => map_law E f (k r))

theorem map_map (f : A → B) (g : B → C) : ∀ r : Random A, map g (map f r) = map (g ∘ f) r
  | .pure _ => rfl
  | .sample p k => congrArg (Random.sample p) (funext fun b => map_map f g (k b))
  | .call c a k => congrArg (Random.call c a) (funext fun r => map_map f g (k r))

theorem map_normalized (f : A → B) : ∀ r : Random A, r.Normalized → (map f r).Normalized
  | .pure _, _ => trivial
  | .sample _ k, ⟨hp, hk⟩ => ⟨hp, fun b => map_normalized f (k b) (hk b)⟩
  | .call _ _ k, hk => fun r => map_normalized f (k r) (hk r)

theorem bind_law (E : Env) : ∀ (r : Random A) (f : A → Random B),
    (r.bind f).law E = (r.law E).bind fun a => (f a).law E
  | .pure a, f => (Law.dirac_bind a fun a => (f a).law E).symm
  | .sample p k, f => by
    change Law.bind p.law (fun b => ((k b).bind f).law E) =
      (Law.bind p.law fun b => (k b).law E).bind _
    rw [Law.bind_assoc]
    exact congrArg _ (funext fun b => bind_law E (k b) f)
  | .call c a k, f => by
    change (E.reply c a).bind (fun r => ((k r).bind f).law E) =
      ((E.reply c a).bind fun r => (k r).law E).bind _
    rw [Law.bind_assoc]
    exact congrArg _ (funext fun r => bind_law E (k r) f)

theorem bind_normalized : ∀ (r : Random A) (f : A → Random B), r.Normalized →
    (∀ a, (f a).Normalized) → (r.bind f).Normalized
  | .pure a, _, _, hf => hf a
  | .sample _ k, f, ⟨hp, hk⟩, hf => ⟨hp, fun b => bind_normalized (k b) f (hk b) hf⟩
  | .call _ _ k, f, hk, hf => fun r => bind_normalized (k r) f (hk r) hf

theorem ofSampler_law (E : Env) {A : Type} (p : Sampler A) : (ofSampler p).law E = p.law := by
  change Law.bind p.law (fun a => Law.dirac a) = p.law
  rw [Law.bind_dirac (A := A)]
  exact Law.push_id _

theorem ofSampler_normalized {A : Type} (p : Sampler A) (h : p.Normalized) :
    (ofSampler p).Normalized := ⟨h, fun _ => trivial⟩

end Random

end OpenDP.PureCore
