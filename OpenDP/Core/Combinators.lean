module

public import OpenDP.Core.Definitions
public import OpenDP.Core.Transformation
public import OpenDP.Measures
public import OpenDP.Samplers

@[expose] public section

set_option warningAsError true

namespace OpenDP

open Compact (Sampler)

section
variable [Domain DI] [Metric MI] [MetricSpace DI MI]
  [Domain DX] [Metric MX] [MetricSpace DX MX]

@[inline]
def Transformation.thenMeasurementUnchecked [TransformationEffect F]
    (f : Transformation DI MI DX MX F) (g : Internal.MeasurementProgram DX MX A F S)
    (precompose : F (Domain.Carrier DX) → (Domain.Carrier DX → S A) → S A) :
    Internal.MeasurementProgram DI MI A F S where
  inputDomain := f.inputDomain
  inputMetric := f.inputMetric
  eval x := precompose (f.eval x) g.eval
  map d := f.map d >>= g.map
  inputCompatible := f.inputCompatible

@[inline] def Transformation.thenMeasurement [TransformationEffect F]
    (f : Transformation DI MI DX MX F) (g : Internal.MeasurementProgram DX MX A F S)
    (precompose : F (Domain.Carrier DX) → (Domain.Carrier DX → S A) → S A)
    (_hd : f.outputDomain = g.inputDomain) (_hm : f.outputMetric = g.inputMetric) :
    Internal.MeasurementProgram DI MI A F S := f.thenMeasurementUnchecked g precompose

@[noinline]
def thenMeasurementCompatible (f : Transformation DI MI DX MX)
    (g : Measurement DX MX A Id Compact.Sampler)
    (hd : f.outputDomain = g.inputDomain) (hm : f.outputMetric = g.inputMetric) :
    Measurement DI MI A Id Compact.Sampler where
  toProgram := f.thenMeasurement g.toProgram (fun x k => k x) hd hm
  checked := fun _ _ => {
    normalized x hx := g.normalized _ (hd ▸ f.valid x hx)
    private' x y d hx hy hxy := by
      have h := f.stable x y d hx hy hxy
      rw [hd, hm] at h
      exact g.private' _ _ _ (hd ▸ f.valid x hx) (hd ▸ f.valid y hy) h
  }

def thenMeasurement [DecidableEq DX] [DecidableEq MX]
    (f : Transformation DI MI DX MX) (g : Measurement DX MX A Id Compact.Sampler) :
    Option (Measurement DI MI A Id Compact.Sampler) :=
  if hd : f.outputDomain = g.inputDomain then
    if hm : f.outputMetric = g.inputMetric then some (thenMeasurementCompatible f g hd hm)
    else none
  else none

/-- Successful checked chaining evaluates the same typed composition. -/
theorem thenMeasurement_eval [DecidableEq DX] [DecidableEq MX]
    (f : Transformation DI MI DX MX) (g : Measurement DX MX A Id Compact.Sampler)
    (m : Measurement DI MI A Id Compact.Sampler) (h : thenMeasurement f g = some m)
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
  rw [Sampler.map_law_push,Sampler.map_law_push]
  exact g.push_sound p.law q.law f hg hp hq

theorem PrivacyGuarantee.postprocess_sound (g : PrivacyGuarantee)
    (p q : Sampler A) (f : A → B) (hg : g.Holds p.law q.law)
    (hp : p.Normalized) (hq : q.Normalized) :
    g.Holds (Sampler.map f p).law (Sampler.map f q).law := by
  rw [Sampler.map_law_push,Sampler.map_law_push]
  exact g.push_sound p.law q.law f hg hp hq

@[inline]
def Internal.MeasurementProgram.postprocess [Domain D] [Metric K] [MetricSpace D K] [Monad S]
    (m : Internal.MeasurementProgram D K A F S) (f : A → B) : Internal.MeasurementProgram D K B F S where
  inputDomain := m.inputDomain
  inputMetric := m.inputMetric
  inputCompatible := m.inputCompatible
  eval x := m.eval x >>= fun a => pure (f a)
  map := m.map

/-- A deterministic release transformation preserves the input space and
    requires no independent privacy proof from its caller. -/
def Measurement.postprocess [Domain D] [Metric K] [MetricSpace D K]
    (m : Measurement D K A Id Compact.Sampler) (f : A → B) : Measurement D K B Id Compact.Sampler where
  toProgram := m.toProgram.postprocess f
  checked := fun _ _ => {
    normalized x hx := Sampler.map_normalized _ _ (m.normalized x hx)
    private' x y d hx hy hxy :=
      (m.map d).postprocess_sound (m.eval x) (m.eval y) f (m.private' x y d hx hy hxy)
        (m.normalized x hx) (m.normalized y hy)
  }

/-- Adapt a measurement to an input representation and a certified sensitivity
    conversion. No finite guarantee is asserted when conversion is undefined. -/
def Measurement.withInput [Domain D] [Metric M] [MetricSpace D M]
    [Domain E] [Metric N] [MetricSpace E N] (m : Measurement D M A Id Compact.Sampler)
    (domain : E) (metric : N) (hc : MetricSpace.compatible domain metric)
    (encode : Domain.Carrier E → Domain.Carrier D)
    (convert : Metric.Distance N → Option (Metric.Distance M))
    (valid : ∀ x, Domain.member domain x → Domain.member m.inputDomain (encode x))
    (sound : ∀ x y d r, convert d = some r →
      MetricSpace.close domain metric x y d →
      MetricSpace.close m.inputDomain m.inputMetric (encode x) (encode y) r) :
    Measurement E N A Id Compact.Sampler where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  eval x := m.eval (encode x)
  map d := match convert d with
    | some r => m.map r
    | none => .symmetric {}
  checked := fun _ _ => {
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
  }

/-- Change only the sensitivity representation. -/
def Measurement.withDistance [Domain D] [Metric M] [MetricSpace D M]
    [Metric N] [MetricSpace D N] (m : Measurement D M A Id Compact.Sampler) (metric : N)
    (convert : Metric.Distance N → Option (Metric.Distance M))
    (hc : MetricSpace.compatible m.inputDomain metric)
    (sound : ∀ x y d r, convert d = some r →
      MetricSpace.close m.inputDomain metric x y d →
      MetricSpace.close m.inputDomain m.inputMetric x y r) : Measurement D N A Id Compact.Sampler :=
  m.withInput m.inputDomain metric hc id convert (fun _ h => h) sound

@[inline]
def Internal.MeasurementProgram.pairUnchecked [Domain D] [Metric K] [MetricSpace D K] [Monad F] [Monad S]
    (f : Internal.MeasurementProgram D K A F S) (g : Internal.MeasurementProgram D K B F S) :
    Internal.MeasurementProgram D K (A × B) F S where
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

@[inline] def Internal.MeasurementProgram.pair [Domain D] [Metric K] [MetricSpace D K] [Monad F] [Monad S]
    (f : Internal.MeasurementProgram D K A F S) (g : Internal.MeasurementProgram D K B F S)
    (_hd : f.inputDomain = g.inputDomain) (_hm : f.inputMetric = g.inputMetric) :
    Internal.MeasurementProgram D K (A × B) F S := f.pairUnchecked g

/-- Independent composition uses the single MultiDP accounting rule. -/
def pairMeasurementCompatible [Domain D] [Metric K] [MetricSpace D K]
    (f : Measurement D K A Id Compact.Sampler) (g : Measurement D K B Id Compact.Sampler)
    (hd : f.inputDomain = g.inputDomain) (hm : f.inputMetric = g.inputMetric) :
    Measurement D K (A × B) Id Compact.Sampler where
  toProgram := f.toProgram.pair g.toProgram hd hm
  checked := fun _ _ => {
    normalized x hx := Sampler.pair_normalized _ _ (f.normalized x hx) (g.normalized x (hd ▸ hx))
    private' x y d hx hy hxy := by
      change ((f.map d).product (g.map d)).Holds (Sampler.pair (f.eval x) (g.eval x)).law
        (Sampler.pair (f.eval y) (g.eval y)).law
      rw [Sampler.pair_law_product,Sampler.pair_law_product]
      have hg := hxy
      change MetricSpace.close f.inputDomain f.inputMetric x y d at hg
      rw [hd,hm] at hg
      exact PrivacyGuarantee.product_sound _ _ _ _ _ _ (f.private' x y d hx hy hxy)
        (g.private' x y d (hd ▸ hx) (hd ▸ hy) hg)
        (f.normalized x hx) (f.normalized y hy) (g.normalized x (hd ▸ hx)) (g.normalized y (hd ▸ hy))
  }

def pairMeasurement [Domain D] [Metric K] [MetricSpace D K]
    [DecidableEq D] [DecidableEq K]
    (f : Measurement D K A Id Compact.Sampler) (g : Measurement D K B Id Compact.Sampler) :
    Option (Measurement D K (A × B) Id Compact.Sampler) :=
  if hd : f.inputDomain = g.inputDomain then
    if hm : f.inputMetric = g.inputMetric then
      some (pairMeasurementCompatible f g hd hm)
    else none
  else none

end OpenDP
