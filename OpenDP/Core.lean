module

public import OpenDP.Accounting
public import OpenDP.Samplers.Bulk

@[expose] public section

set_option warningAsError true

namespace OpenDP

open Compact (Sampler)

class Domain (D : Type) where
  Carrier : Type
  member : D → Carrier → Prop

abbrev ValidInput {D : Type} [Domain D] (domain : D) := {x : Domain.Carrier D // Domain.member domain x}

class Metric (M : Type) where
  Distance : Type

/-- Typeclass resolution selects the semantics for a pair of descriptor
    types. Compatibility may additionally depend on descriptor values. -/
class MetricSpace (D M : Type) [Domain D] [Metric M] where
  compatible : D → M → Prop := fun _ _ => True
  close : D → M → Domain.Carrier D → Domain.Carrier D → Metric.Distance M → Prop
  /-- A sufficient public test for adjacency weakening. No order is
      assumed for an arbitrary metric's distance type. -/
  covers (a b : Metric.Distance M) :
      {ok : Bool // ok = true → ∀ d m x y, close d m x y a → close d m x y b} :=
    ⟨false, by simp⟩

/-- The executable data of a transformation. Soundness is a separate
    proposition. Effects describe execution, not the provenance of a proof. -/
structure Transformation (DI MI DO MO : Type) (F : Type → Type)
    [Domain DI] [Metric MI] [MetricSpace DI MI]
    [Domain DO] [Metric MO] [MetricSpace DO MO] where
  inputDomain : DI
  inputMetric : MI
  outputDomain : DO
  outputMetric : MO
  eval : Domain.Carrier DI → F (Domain.Carrier DO)
  map : Metric.Distance MI → F (Metric.Distance MO)
  inputCompatible : MetricSpace.compatible inputDomain inputMetric
  outputCompatible : MetricSpace.compatible outputDomain outputMetric

/-- A proof-bearing view of the same pure computation. The extra fields
    are erased, and no trust assertion can construct this view. -/
structure VerifiedTransformation (DI MI DO MO : Type)
    [Domain DI] [Metric MI] [MetricSpace DI MI]
    [Domain DO] [Metric MO] [MetricSpace DO MO]
    extends Transformation DI MI DO MO Id where
  valid : ∀ x, Domain.member inputDomain x → Domain.member outputDomain (eval x)
  stable : ∀ x y d, Domain.member inputDomain x → Domain.member inputDomain y →
    MetricSpace.close inputDomain inputMetric x y d →
    MetricSpace.close outputDomain outputMetric (eval x) (eval y) (map d)

def Transformation.IsSound [Domain DI] [Metric MI] [MetricSpace DI MI]
    [Domain DO] [Metric MO] [MetricSpace DO MO]
    (t : Transformation DI MI DO MO Id) : Prop :=
  (∀ x, Domain.member t.inputDomain x → Domain.member t.outputDomain (t.eval x)) ∧
  (∀ x y d, Domain.member t.inputDomain x → Domain.member t.inputDomain y →
    MetricSpace.close t.inputDomain t.inputMetric x y d →
    MetricSpace.close t.outputDomain t.outputMetric (t.eval x) (t.eval y) (t.map d))

theorem VerifiedTransformation.sound [Domain DI] [Metric MI] [MetricSpace DI MI]
    [Domain DO] [Metric MO] [MetricSpace DO MO]
    (t : VerifiedTransformation DI MI DO MO) : t.toTransformation.IsSound :=
  ⟨t.valid, t.stable⟩

section
variable [Domain DI] [Metric MI] [MetricSpace DI MI]
  [Domain DX] [Metric MX] [MetricSpace DX MX]
  [Domain DO] [Metric MO] [MetricSpace DO MO]

/-- One executable chaining rule, independent of evidence. -/
@[inline]
def Transformation.chainUnchecked [Monad F] (f : Transformation DI MI DX MX F)
    (g : Transformation DX MX DO MO F) :
    Transformation DI MI DO MO F where
  inputDomain := f.inputDomain
  inputMetric := f.inputMetric
  outputDomain := g.outputDomain
  outputMetric := g.outputMetric
  eval x := f.eval x >>= g.eval
  map d := f.map d >>= g.map
  inputCompatible := f.inputCompatible
  outputCompatible := g.outputCompatible

@[inline] def Transformation.chain [Monad F] (f : Transformation DI MI DX MX F)
    (g : Transformation DX MX DO MO F)
    (_hd : f.outputDomain = g.inputDomain) (_hm : f.outputMetric = g.inputMetric) :
    Transformation DI MI DO MO F := f.chainUnchecked g

/-- Typed composition can use an already established equality of descriptors. -/
@[noinline]
def chainCompatible (f : VerifiedTransformation DI MI DX MX)
    (g : VerifiedTransformation DX MX DO MO)
    (hd : f.outputDomain = g.inputDomain) (hm : f.outputMetric = g.inputMetric) :
    VerifiedTransformation DI MI DO MO where
  toTransformation := f.toTransformation.chain g.toTransformation hd hm
  valid x hx := g.valid _ (hd ▸ f.valid x hx)
  stable x y d hx hy hxy := by
    have h := f.stable x y d hx hy hxy
    rw [hd, hm] at h
    exact g.stable _ _ _ (hd ▸ f.valid x hx) (hd ▸ f.valid y hy) h

/-- Runtime descriptor equality belongs in the native combinator. -/
def chain [DecidableEq DX] [DecidableEq MX]
    (f : VerifiedTransformation DI MI DX MX) (g : VerifiedTransformation DX MX DO MO) :
    Option (VerifiedTransformation DI MI DO MO) :=
  if hd : f.outputDomain = g.inputDomain then
    if hm : f.outputMetric = g.inputMetric then some (chainCompatible f g hd hm)
    else none
  else none
end

def identity [Domain D] [Metric M] [MetricSpace D M] (domain : D) (metric : M)
    (h : MetricSpace.compatible domain metric) : VerifiedTransformation D M D M where
  inputDomain := domain
  inputMetric := metric
  outputDomain := domain
  outputMetric := metric
  eval x := x
  map d := d
  inputCompatible := h
  outputCompatible := h
  valid _ h := h
  stable _ _ _ _ _ h := h

/-- An executable measurement. F is the map effect; S is the release
    effect. Neither determines whether the privacy contract has been proven. -/
structure Measurement (DI MI A : Type) (F : Type → Type) (S : Type → Type u)
    [Domain DI] [Metric MI] [MetricSpace DI MI] where
  inputDomain : DI
  inputMetric : MI
  eval : Domain.Carrier DI → S A
  map : Metric.Distance MI → F PrivacyGuarantee
  inputCompatible : MetricSpace.compatible inputDomain inputMetric

structure VerifiedMeasurement (DI MI A : Type)
    [Domain DI] [Metric MI] [MetricSpace DI MI]
    extends Measurement DI MI A Id Sampler where
  normalized : ∀ x, Domain.member inputDomain x → (eval x).Normalized
  private' : ∀ x y d, Domain.member inputDomain x → Domain.member inputDomain y →
    MetricSpace.close inputDomain inputMetric x y d →
    (map d).Holds (eval x).law (eval y).law

def Measurement.IsSound [Domain DI] [Metric MI] [MetricSpace DI MI]
    (m : Measurement DI MI A Id Sampler) : Prop :=
  (∀ x, Domain.member m.inputDomain x → (m.eval x).Normalized) ∧
  (∀ x y d, Domain.member m.inputDomain x → Domain.member m.inputDomain y →
    MetricSpace.close m.inputDomain m.inputMetric x y d →
    (m.map d).Holds (m.eval x).law (m.eval y).law)

theorem VerifiedMeasurement.sound [Domain DI] [Metric MI] [MetricSpace DI MI]
    (m : VerifiedMeasurement DI MI A) : m.toMeasurement.IsSound :=
  ⟨m.normalized, m.private'⟩

section
variable [Domain DI] [Metric MI] [MetricSpace DI MI]
  [Domain DX] [Metric MX] [MetricSpace DX MX]

@[inline]
def Transformation.thenMeasurementUnchecked [Monad F]
    (f : Transformation DI MI DX MX F) (g : Measurement DX MX A F S)
    (precompose : F (Domain.Carrier DX) → (Domain.Carrier DX → S A) → S A) :
    Measurement DI MI A F S where
  inputDomain := f.inputDomain
  inputMetric := f.inputMetric
  eval x := precompose (f.eval x) g.eval
  map d := f.map d >>= g.map
  inputCompatible := f.inputCompatible

@[inline] def Transformation.thenMeasurement [Monad F]
    (f : Transformation DI MI DX MX F) (g : Measurement DX MX A F S)
    (precompose : F (Domain.Carrier DX) → (Domain.Carrier DX → S A) → S A)
    (_hd : f.outputDomain = g.inputDomain) (_hm : f.outputMetric = g.inputMetric) :
    Measurement DI MI A F S := f.thenMeasurementUnchecked g precompose

@[noinline]
def thenMeasurementCompatible (f : VerifiedTransformation DI MI DX MX)
    (g : VerifiedMeasurement DX MX A)
    (hd : f.outputDomain = g.inputDomain) (hm : f.outputMetric = g.inputMetric) :
    VerifiedMeasurement DI MI A where
  toMeasurement := f.toTransformation.thenMeasurement g.toMeasurement (fun x k => k x) hd hm
  normalized x hx := g.normalized _ (hd ▸ f.valid x hx)
  private' x y d hx hy hxy := by
    have h := f.stable x y d hx hy hxy
    rw [hd, hm] at h
    exact g.private' _ _ _ (hd ▸ f.valid x hx) (hd ▸ f.valid y hy) h

def thenMeasurement [DecidableEq DX] [DecidableEq MX]
    (f : VerifiedTransformation DI MI DX MX) (g : VerifiedMeasurement DX MX A) :
    Option (VerifiedMeasurement DI MI A) :=
  if hd : f.outputDomain = g.inputDomain then
    if hm : f.outputMetric = g.inputMetric then some (thenMeasurementCompatible f g hd hm)
    else none
  else none

/-- Successful checked chaining evaluates the same typed composition. -/
theorem thenMeasurement_eval [DecidableEq DX] [DecidableEq MX]
    (f : VerifiedTransformation DI MI DX MX) (g : VerifiedMeasurement DX MX A)
    (m : VerifiedMeasurement DI MI A) (h : thenMeasurement f g = some m)
    (x : Domain.Carrier DI) : m.eval x = g.eval (f.eval x) := by
  unfold thenMeasurement at h
  split at h
  next hd =>
    split at h
    next hm => cases h; rfl
    next => contradiction
  next => contradiction

end




theorem DirectionalGuarantee.postprocess_sound (g : DirectionalGuarantee)
    (p q : Sampler A) (f : A → B) (hg : g.Holds p.law q.law)
    (hp : p.Normalized) (hq : q.Normalized) :
    g.Holds (Sampler.map f p).law (Sampler.map f q).law := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b hb
    have h := hg.1 b hb
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
    intro e he event
    simpa only [Sampler.map,mass_bind_pure] using h.2.2.2.2 e he (event ∘ f)
  · intro b hb
    have h := hg.2.1 b hb
    refine ⟨h.1,h.2.1,?_⟩
    intro xs ys hy i hx hnonneg
    have hh := h.2.2 xs ys hy i hx hnonneg
    refine ⟨hh.1,hh.2.1,?_⟩
    intro l hl
    have hcert := hh.2.2 l hl
    constructor
    · intro e he event
      simpa only [Sampler.map,mass_bind_pure] using hcert.1 e he (event ∘ f)
    · intro event he
      have hz : Law.mass q.law (event ∘ f) = 0 := by
        simpa only [Sampler.map,mass_bind_pure] using he
      simpa only [Sampler.map,mass_bind_pure] using hcert.2 (event ∘ f) hz
  · intro b hb
    rw [Sampler.map_law_push,Sampler.map_law_push]
    exact b.push p.law q.law hp hq f (hg.2.2.1 b hb)
  · intro b hb
    rw [Sampler.map_law_push,Sampler.map_law_push]
    exact b.push p.law q.law hp hq f (hg.2.2.2.1 b hb)
  · intro b hb
    rw [Sampler.map_law_push,Sampler.map_law_push]
    exact GDP.push b p.law q.law f (hg.2.2.2.2 b hb)

theorem PrivacyGuarantee.postprocess_sound (g : PrivacyGuarantee)
    (p q : Sampler A) (f : A → B) (hg : g.Holds p.law q.law)
    (hp : p.Normalized) (hq : q.Normalized) :
    g.Holds (Sampler.map f p).law (Sampler.map f q).law :=
  ⟨g.forward.postprocess_sound p q f hg.1 hp hq,g.reverse.postprocess_sound q p f hg.2 hq hp⟩

/-- Postprocessing preserves every certificate retained by the accountant,
    including domination by its internal PLD. -/
theorem MultiDPAccountant.postprocess_sound {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) (p q : Sampler A) (f : A → B)
    (h : a.Holds p.law q.law) (hp : p.Normalized) (hq : q.Normalized) :
    a.Holds (Sampler.map f p).law (Sampler.map f q).law := by
  refine ⟨a.baseRepresentation.postprocess_sound p q f h.1 hp hq,?_⟩
  intro s hs
  obtain ⟨hv,hd⟩ := h.2 s hs
  refine ⟨hv,?_⟩
  intro c hc
  apply hockeyStick_le _ _ (Sampler.map_normalized _ _ hq) _ _ hc
  intro event
  simpa only [Sampler.map,mass_bind_pure] using
    (PLD.hockeyStick_event_le p.law q.law c (event ∘ f)).trans
      (add_le_add le_rfl (hd c hc))

@[inline]
def Measurement.postprocess [Domain D] [Metric K] [MetricSpace D K] [Monad S]
    (m : Measurement D K A F S) (f : A → B) : Measurement D K B F S where
  inputDomain := m.inputDomain
  inputMetric := m.inputMetric
  inputCompatible := m.inputCompatible
  eval x := m.eval x >>= fun a => pure (f a)
  map := m.map

/-- A deterministic release transformation preserves the input space and
    requires no independent privacy proof from its caller. -/
def VerifiedMeasurement.postprocess [Domain D] [Metric K] [MetricSpace D K]
    (m : VerifiedMeasurement D K A) (f : A → B) : VerifiedMeasurement D K B where
  toMeasurement := m.toMeasurement.postprocess f
  normalized x hx := Sampler.map_normalized _ _ (m.normalized x hx)
  private' x y d hx hy hxy :=
    (m.map d).postprocess_sound (m.eval x) (m.eval y) f (m.private' x y d hx hy hxy)
      (m.normalized x hx) (m.normalized y hy)

/-- Adapt a measurement to an input representation and a certified sensitivity
    conversion. No finite guarantee is asserted when conversion is undefined. -/
def VerifiedMeasurement.withInput [Domain D] [Metric M] [MetricSpace D M]
    [Domain E] [Metric N] [MetricSpace E N] (m : VerifiedMeasurement D M A)
    (domain : E) (metric : N) (hc : MetricSpace.compatible domain metric)
    (encode : Domain.Carrier E → Domain.Carrier D)
    (convert : Metric.Distance N → Option (Metric.Distance M))
    (valid : ∀ x, Domain.member domain x → Domain.member m.inputDomain (encode x))
    (sound : ∀ x y d r, convert d = some r →
      MetricSpace.close domain metric x y d →
      MetricSpace.close m.inputDomain m.inputMetric (encode x) (encode y) r) :
    VerifiedMeasurement E N A where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  eval x := m.eval (encode x)
  map d := match convert d with
    | some r => m.map r
    | none => .symmetric {}
  normalized x hx := m.normalized _ (valid x hx)
  private' x y d hx hy h := by
    change (match convert d with
      | some r => m.map r
      | none => PrivacyGuarantee.symmetric {}).Holds
        (m.eval (encode x)).law (m.eval (encode y)).law
    cases he : convert d with
    | none =>
      simp only
      constructor <;> repeat' first | constructor | intro b hb; contradiction
    | some r =>
      exact m.private' _ _ r (valid x hx) (valid y hy) (sound x y d r he h)

/-- Change only the sensitivity representation. -/
def VerifiedMeasurement.withDistance [Domain D] [Metric M] [MetricSpace D M]
    [Metric N] [MetricSpace D N] (m : VerifiedMeasurement D M A) (metric : N)
    (convert : Metric.Distance N → Option (Metric.Distance M))
    (hc : MetricSpace.compatible m.inputDomain metric)
    (sound : ∀ x y d r, convert d = some r →
      MetricSpace.close m.inputDomain metric x y d →
      MetricSpace.close m.inputDomain m.inputMetric x y r) : VerifiedMeasurement D N A :=
  m.withInput m.inputDomain metric hc id convert (fun _ h => h) sound

@[inline]
def Measurement.pairUnchecked [Domain D] [Metric K] [MetricSpace D K] [Monad F] [Monad S]
    (f : Measurement D K A F S) (g : Measurement D K B F S) :
    Measurement D K (A × B) F S where
  inputDomain := f.inputDomain
  inputMetric := f.inputMetric
  inputCompatible := f.inputCompatible
  eval x := do
    let a ← f.eval x
    let b ← g.eval x
    return (a,b)
  map d := do
    let a ← f.map d
    let b ← g.map d
    return a.product b

@[inline] def Measurement.pair [Domain D] [Metric K] [MetricSpace D K] [Monad F] [Monad S]
    (f : Measurement D K A F S) (g : Measurement D K B F S)
    (_hd : f.inputDomain = g.inputDomain) (_hm : f.inputMetric = g.inputMetric) :
    Measurement D K (A × B) F S := f.pairUnchecked g

/-- Independent composition uses the single MultiDP accounting rule. -/
def pairMeasurementCompatible [Domain D] [Metric K] [MetricSpace D K]
    (f : VerifiedMeasurement D K A) (g : VerifiedMeasurement D K B)
    (hd : f.inputDomain = g.inputDomain) (hm : f.inputMetric = g.inputMetric) :
    VerifiedMeasurement D K (A × B) where
  toMeasurement := f.toMeasurement.pair g.toMeasurement hd hm
  normalized x hx := Sampler.pair_normalized _ _ (f.normalized x hx) (g.normalized x (hd ▸ hx))
  private' x y d hx hy hxy := by
    have lawPair (p : Sampler A) (q : Sampler B) :
        (Sampler.pair p q).law = Law.product p.law q.law := by
      funext ab
      obtain ⟨a,b⟩ := ab
      exact Sampler.pair_law p q a b
    change ((f.map d).product (g.map d)).Holds (Sampler.pair (f.eval x) (g.eval x)).law
      (Sampler.pair (f.eval y) (g.eval y)).law
    rw [lawPair,lawPair]
    have hg := hxy
    change MetricSpace.close f.inputDomain f.inputMetric x y d at hg
    rw [hd,hm] at hg
    exact PrivacyGuarantee.product_sound _ _ _ _ _ _ (f.private' x y d hx hy hxy)
      (g.private' x y d (hd ▸ hx) (hd ▸ hy) hg)
      (f.normalized x hx) (f.normalized y hy) (g.normalized x (hd ▸ hx)) (g.normalized y (hd ▸ hy))

def pairMeasurement [Domain D] [Metric K] [MetricSpace D K]
    [DecidableEq D] [DecidableEq K]
    (f : VerifiedMeasurement D K A) (g : VerifiedMeasurement D K B) :
    Option (VerifiedMeasurement D K (A × B)) :=
  if hd : f.inputDomain = g.inputDomain then
    if hm : f.inputMetric = g.inputMetric then
      some (pairMeasurementCompatible f g hd hm)
    else none
  else none


section

open FloatLib.Floats.Formats.BinaryInterchange

/-- Preserve singleton certificates; an empty traversal costs zero privacy. -/
def compositionGuaranteeM [Monad F] (g : X → F PrivacyGuarantee) :
    List X → F PrivacyGuarantee
  | [] => pure (PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64))
  | x::xs => match xs with
    | [] => g x
    | _::_ => do
      let a ← g x
      let b ← compositionGuaranteeM g xs
      pure (a.product b)

abbrev compositionGuarantee (g : X → PrivacyGuarantee) :=
  compositionGuaranteeM (F := Id) g

theorem composition_normalized (p : X → Sampler A) (xs : List X)
    (h : ∀ x ∈ xs, (p x).Normalized) : (Sampler.traverse p xs).Normalized := by
  induction xs with
  | nil =>
    unfold Sampler.Normalized
    rw [Sampler.traverse_nil]
    exact Sampler.pure_normalized _
  | cons x xs ih =>
    unfold Sampler.Normalized
    rw [Sampler.traverse_cons]
    exact Sampler.map_normalized _ _ (Sampler.pair_normalized _ _
      (h x (by simp)) (ih (fun y hy => h y (by simp [hy]))))

set_option maxHeartbeats 1000000 in
private theorem compositionGuarantee_sound (g : X → PrivacyGuarantee)
    (p q : X → Sampler A) (xs : List X)
    (hp : ∀ x ∈ xs, (p x).Normalized) (hq : ∀ x ∈ xs, (q x).Normalized)
    (h : ∀ x ∈ xs, (g x).Holds (p x).law (q x).law) :
    (compositionGuarantee g xs).Holds (Sampler.traverse p xs).law
      (Sampler.traverse q xs).law := by
  induction xs with
  | nil =>
    rw [Sampler.traverse_nil,Sampler.traverse_nil]
    exact PrivacyGuarantee.pureDP_sound _ _ _
      (MaxDivergence.reflexive _) (MaxDivergence.reflexive _)
  | cons x xs ih =>
    have hpx := hp x (by simp)
    have hqx := hq x (by simp)
    have hx := h x (by simp)
    have hp' : ∀ y ∈ xs, (p y).Normalized := fun y hy => hp y (by simp [hy])
    have hq' : ∀ y ∈ xs, (q y).Normalized := fun y hy => hq y (by simp [hy])
    have h' : ∀ y ∈ xs, (g y).Holds (p y).law (q y).law :=
      fun y hy => h y (by simp [hy])
    cases xs with
    | nil =>
      rw [Sampler.traverse_singleton, Sampler.traverse_singleton]
      exact (g x).postprocess_sound _ _ _ hx hpx hqx
    | cons y ys =>
      let r := Sampler.traverse p (y::ys)
      let s := Sampler.traverse q (y::ys)
      let b := (g x).product (compositionGuarantee g (y::ys))
      have hr : r.Normalized := composition_normalized p _ hp'
      have hs : s.Normalized := composition_normalized q _ hq'
      have htail := ih hp' hq' h'
      have lawPair (u : Sampler A) (v : Sampler (List A)) :
          (Sampler.pair u v).law = Law.product u.law v.law := by
        funext ab
        obtain ⟨a,as⟩ := ab
        exact Sampler.pair_law u v a as
      have hprod : b.Holds (Sampler.pair (p x) r).law (Sampler.pair (q x) s).law := by
        rw [lawPair,lawPair]
        exact PrivacyGuarantee.product_sound _ _ _ _ _ _ hx htail hpx hqx hr hs
      have hpost := b.postprocess_sound (Sampler.pair (p x) r) (Sampler.pair (q x) s)
        (fun (a,as) => a::as) hprod
        (Sampler.pair_normalized (p x) r hpx hr)
        (Sampler.pair_normalized (q x) s hqx hs)
      rw [Sampler.traverse_cons,Sampler.traverse_cons]
      exact hpost

/-- Fixed public numerical configuration for an independent compositor.
    This is not a privacy guarantee or an adaptive filter. -/
structure CompositionAccounting where
  orders : Array Numerics.Binary64
  pld : Option PLD.Grid := none

/-- Accumulate certificates without repeatedly converting PLDs back to
    profiles. A singleton is tabulated once, and the empty product is free. -/
def compositionAccountantM [Monad F] (config : CompositionAccounting)
    (g : X → F PrivacyGuarantee) : List X → F (MultiDPAccountant config.orders)
  | [] => pure ((PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64)).accountant
      config.orders config.pld)
  | x::xs => do
    let a := (← g x).accountant config.orders config.pld
    match xs with
    | [] => pure a
    | _::_ => pure (a.product (← compositionAccountantM config g xs))

abbrev compositionAccountant (config : CompositionAccounting) (g : X → PrivacyGuarantee) :=
  compositionAccountantM (F := Id) config g

set_option maxHeartbeats 1000000 in
theorem compositionAccountant_sound (config : CompositionAccounting)
    (g : X → PrivacyGuarantee) (p q : X → Sampler A) (xs : List X)
    (hp : ∀ x ∈ xs, (p x).Normalized) (hq : ∀ x ∈ xs, (q x).Normalized)
    (h : ∀ x ∈ xs, (g x).Holds (p x).law (q x).law) :
    (compositionAccountant config g xs).Holds (Sampler.traverse p xs).law
      (Sampler.traverse q xs).law := by
  induction xs with
  | nil =>
    rw [Sampler.traverse_nil,Sampler.traverse_nil]
    exact PrivacyGuarantee.accountant_sound _ _ _ _
      (PrivacyGuarantee.pureDP_sound _ _ _
        (MaxDivergence.reflexive _) (MaxDivergence.reflexive _))
      (Sampler.pure_normalized _) (Sampler.pure_normalized _) config.pld
  | cons x xs ih =>
    have hpx := hp x (by simp)
    have hqx := hq x (by simp)
    have hx := h x (by simp)
    have ha := (g x).accountant_sound config.orders _ _ hx hpx hqx config.pld
    have hp' : ∀ y ∈ xs, (p y).Normalized := fun y hy => hp y (by simp [hy])
    have hq' : ∀ y ∈ xs, (q y).Normalized := fun y hy => hq y (by simp [hy])
    have h' : ∀ y ∈ xs, (g y).Holds (p y).law (q y).law :=
      fun y hy => h y (by simp [hy])
    cases xs with
    | nil =>
      rw [Sampler.traverse_singleton,Sampler.traverse_singleton]
      exact ((g x).accountant config.orders config.pld).postprocess_sound _ _ _ ha hpx hqx
    | cons y ys =>
      let r := Sampler.traverse p (y::ys)
      let s := Sampler.traverse q (y::ys)
      let b := ((g x).accountant config.orders config.pld).product
        (compositionAccountant config g (y::ys))
      have hr : r.Normalized := composition_normalized p _ hp'
      have hs : s.Normalized := composition_normalized q _ hq'
      have htail := ih hp' hq' h'
      have lawPair (u : Sampler A) (v : Sampler (List A)) :
          (Sampler.pair u v).law = Law.product u.law v.law := by
        funext ab
        obtain ⟨a,as⟩ := ab
        exact Sampler.pair_law u v a as
      have hprod : b.Holds (Sampler.pair (p x) r).law (Sampler.pair (q x) s).law := by
        rw [lawPair,lawPair]
        exact MultiDPAccountant.product_sound _ _ _ _ _ _ ha htail hpx hqx hr hs
      have hpost := b.postprocess_sound (Sampler.pair (p x) r) (Sampler.pair (q x) s)
        (fun (a,as) => a::as) hprod
        (Sampler.pair_normalized (p x) r hpx hr)
        (Sampler.pair_normalized (q x) s hqx hs)
      rw [Sampler.traverse_cons,Sampler.traverse_cons]
      exact hpost

def compositionGuaranteeConfiguredM [Monad F] (config : Option CompositionAccounting)
    (g : X → F PrivacyGuarantee) (xs : List X) : F PrivacyGuarantee :=
  match config with
  | none => compositionGuaranteeM g xs
  | some config =>
    match xs with
    | [] => compositionGuaranteeM g xs
    | [x] => g x
    | _::_::_ => do
      let a ← compositionAccountantM config g xs
      pure a.representation

abbrev compositionGuaranteeConfigured (config : Option CompositionAccounting)
    (g : X → PrivacyGuarantee) :=
  compositionGuaranteeConfiguredM (F := Id) config g

theorem compositionGuaranteeConfigured_sound (config : Option CompositionAccounting)
    (g : X → PrivacyGuarantee) (p q : X → Sampler A) (xs : List X)
    (hp : ∀ x ∈ xs, (p x).Normalized) (hq : ∀ x ∈ xs, (q x).Normalized)
    (h : ∀ x ∈ xs, (g x).Holds (p x).law (q x).law) :
    (compositionGuaranteeConfigured config g xs).Holds (Sampler.traverse p xs).law
      (Sampler.traverse q xs).law := by
  cases config with
  | none => exact compositionGuarantee_sound g p q xs hp hq h
  | some config =>
    cases xs with
    | nil => exact compositionGuarantee_sound g p q [] hp hq h
    | cons x xs =>
      cases xs with
      | nil => exact compositionGuarantee_sound g p q [x] hp hq h
      | cons y ys =>
        exact (compositionAccountant config g (x::y::ys)).representation_sound _ _
          (compositionAccountant_sound config g p q _ hp hq h)
          (composition_normalized p _ hp) (composition_normalized q _ hq)


end

/-- Independent composition retains a flat list of computations. The
    projection lets verified callers retain their proof-bearing views
    without copying the list or introducing another composition rule. -/
def Measurement.composeUnchecked [Domain D] [Metric K] [MetricSpace D K] [Monad F] [Monad S]
    (domain : D) (metric : K) (hc : MetricSpace.compatible domain metric)
    (ms : List X) (get : X → Measurement D K A F S)
    (config : Option CompositionAccounting := none)
    (traverse : (X → S A) → List X → S (List A) := fun p xs => xs.mapM p) : Measurement D K (List A) F S where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  eval x := traverse (fun m => (get m).eval x) ms
  map d := compositionGuaranteeConfiguredM config (fun m => (get m).map d) ms

@[inline] def Measurement.compose [Domain D] [Metric K] [MetricSpace D K] [Monad F] [Monad S]
    (domain : D) (metric : K) (hc : MetricSpace.compatible domain metric)
    (ms : List X) (get : X → Measurement D K A F S)
    (_h : ∀ m ∈ ms, domain = (get m).inputDomain ∧ metric = (get m).inputMetric)
    (config : Option CompositionAccounting := none)
    (traverse : (X → S A) → List X → S (List A) := fun p xs => xs.mapM p) :
    Measurement D K (List A) F S :=
  Measurement.composeUnchecked domain metric hc ms get config traverse

/-- Verified list composition is a proof-bearing view of the same operation. -/
def composeMeasurementsCompatible [Domain D] [Metric K] [MetricSpace D K]
    (domain : D) (metric : K) (hc : MetricSpace.compatible domain metric)
    (ms : List (VerifiedMeasurement D K A))
    (h : ∀ m ∈ ms, domain = m.inputDomain ∧ metric = m.inputMetric)
    (config : Option CompositionAccounting := none) :
    VerifiedMeasurement D K (List A) where
  toMeasurement := Measurement.compose domain metric hc ms (·.toMeasurement) h config Sampler.traverse
  normalized x hx := by
    change (Sampler.traverse (fun (m : VerifiedMeasurement D K A) => m.eval x) ms).Normalized
    exact composition_normalized _ _ fun m hm => m.normalized x ((h m hm).1 ▸ hx)
  private' x y d hx hy hxy := by
    change (compositionGuaranteeConfigured config (fun (m : VerifiedMeasurement D K A) => m.map d) ms).Holds
      (Sampler.traverse (fun (m : VerifiedMeasurement D K A) => m.eval x) ms).law
      (Sampler.traverse (fun (m : VerifiedMeasurement D K A) => m.eval y) ms).law
    apply compositionGuaranteeConfigured_sound
    · intro m hm
      exact m.normalized x ((h m hm).1 ▸ hx)
    · intro m hm
      exact m.normalized y ((h m hm).1 ▸ hy)
    · intro m hm
      have he := h m hm
      change MetricSpace.close domain metric x y d at hxy
      rw [he.1,he.2] at hxy
      exact m.private' x y d (he.1 ▸ hx) (he.1 ▸ hy) hxy

/-- The inferred input space must be shared by every measurement.
    Reject empty input rather than inventing a space. -/
def composeMeasurements [Domain D] [Metric K] [MetricSpace D K]
    [DecidableEq D] [DecidableEq K] (ms : List (VerifiedMeasurement D K A))
    (config : Option CompositionAccounting := none) :
    Option (VerifiedMeasurement D K (List A)) :=
  match ms with
  | [] => none
  | m::_ =>
    if h : ∀ n ∈ ms, m.inputDomain = n.inputDomain ∧ m.inputMetric = n.inputMetric then
      some (composeMeasurementsCompatible m.inputDomain m.inputMetric m.inputCompatible ms h config)
    else none

/-- Recover the verified evaluation plan of a checked list composition. -/
theorem composeMeasurements_eval [Domain D] [Metric K] [MetricSpace D K]
    [DecidableEq D] [DecidableEq K] (ms : List (VerifiedMeasurement D K A))
    (m : VerifiedMeasurement D K (List A)) (h : composeMeasurements ms = some m)
    (x : Domain.Carrier D) : m.eval x = Sampler.traverse (fun (q : VerifiedMeasurement D K A) => q.eval x) ms := by
  cases ms with
  | nil => contradiction
  | cons q qs =>
    change (if h : ∀ n ∈ q::qs, q.inputDomain = n.inputDomain ∧ q.inputMetric = n.inputMetric then
      some (composeMeasurementsCompatible q.inputDomain q.inputMetric q.inputCompatible (q::qs) h)
      else none) = some m at h
    split at h
    · cases h
      rfl
    · contradiction

end OpenDP
