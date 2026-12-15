module

public import OpenDP.Core.Definitions
public import OpenDP.Measures

@[expose] public section

set_option warningAsError true

namespace OpenDP

open Compact (Sampler)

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

end OpenDP
