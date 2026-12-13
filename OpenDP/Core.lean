module

public import OpenDP.Samplers

@[expose] public section

set_option warningAsError true

namespace OpenDP

open Compact (Sampler)

class Domain (D : Type) where
  Carrier : Type
  member : D → Carrier → Prop

class Metric (M : Type) where
  Distance : Type

/-- Typeclass resolution selects the semantics for a pair of descriptor
    types. Compatibility may additionally depend on descriptor values. -/
class MetricSpace (D M : Type) [Domain D] [Metric M] where
  compatible : D → M → Prop := fun _ _ => True
  close : D → M → Domain.Carrier D → Domain.Carrier D → Metric.Distance M → Prop

structure Transformation (DI MI DO MO : Type)
    [Domain DI] [Metric MI] [MetricSpace DI MI]
    [Domain DO] [Metric MO] [MetricSpace DO MO] where
  inputDomain : DI
  inputMetric : MI
  outputDomain : DO
  outputMetric : MO
  eval : Domain.Carrier DI → Domain.Carrier DO
  map : Metric.Distance MI → Metric.Distance MO
  inputCompatible : MetricSpace.compatible inputDomain inputMetric
  outputCompatible : MetricSpace.compatible outputDomain outputMetric
  valid : ∀ x, Domain.member inputDomain x → Domain.member outputDomain (eval x)
  stable : ∀ x y d, Domain.member inputDomain x → Domain.member inputDomain y →
    MetricSpace.close inputDomain inputMetric x y d →
    MetricSpace.close outputDomain outputMetric (eval x) (eval y) (map d)

section
variable [Domain DI] [Metric MI] [MetricSpace DI MI]
  [Domain DX] [Metric MX] [MetricSpace DX MX]
  [Domain DO] [Metric MO] [MetricSpace DO MO]

/-- Typed composition can use an already established equality of descriptors. -/
@[noinline]
def chainCompatible (f : Transformation DI MI DX MX)
    (g : Transformation DX MX DO MO)
    (hd : f.outputDomain = g.inputDomain) (hm : f.outputMetric = g.inputMetric) :
    Transformation DI MI DO MO where
  inputDomain := f.inputDomain
  inputMetric := f.inputMetric
  outputDomain := g.outputDomain
  outputMetric := g.outputMetric
  eval x := g.eval (f.eval x)
  map d := g.map (f.map d)
  inputCompatible := f.inputCompatible
  outputCompatible := g.outputCompatible
  valid x hx := g.valid _ (hd ▸ f.valid x hx)
  stable x y d hx hy hxy := by
    have h := f.stable x y d hx hy hxy
    rw [hd, hm] at h
    exact g.stable _ _ _ (hd ▸ f.valid x hx) (hd ▸ f.valid y hy) h

/-- Runtime descriptor equality belongs in the native combinator. -/
def chain [DecidableEq DX] [DecidableEq MX]
    (f : Transformation DI MI DX MX) (g : Transformation DX MX DO MO) :
    Option (Transformation DI MI DO MO) :=
  if hd : f.outputDomain = g.inputDomain then
    if hm : f.outputMetric = g.inputMetric then some (chainCompatible f g hd hm)
    else none
  else none
end

def identity [Domain D] [Metric M] [MetricSpace D M] (domain : D) (metric : M)
    (h : MetricSpace.compatible domain metric) : Transformation D M D M where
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

/-- Measures compare mathematical laws of executable samplers. -/
structure Measure where
  Guarantee : Type
  close : {A : Type} → Law A → Law A → Guarantee → Prop

structure Measurement (DI MI A : Type) (M : Measure)
    [Domain DI] [Metric MI] [MetricSpace DI MI] where
  inputDomain : DI
  inputMetric : MI
  eval : Domain.Carrier DI → Sampler A
  map : Metric.Distance MI → M.Guarantee
  inputCompatible : MetricSpace.compatible inputDomain inputMetric
  normalized : ∀ x, Domain.member inputDomain x → (eval x).Normalized
  private' : ∀ x y d, Domain.member inputDomain x → Domain.member inputDomain y →
    MetricSpace.close inputDomain inputMetric x y d →
    M.close (eval x).law (eval y).law (map d)

section
variable [Domain DI] [Metric MI] [MetricSpace DI MI]
  [Domain DX] [Metric MX] [MetricSpace DX MX]

@[noinline]
def thenMeasurementCompatible (f : Transformation DI MI DX MX)
    (g : Measurement DX MX A M)
    (hd : f.outputDomain = g.inputDomain) (hm : f.outputMetric = g.inputMetric) :
    Measurement DI MI A M where
  inputDomain := f.inputDomain
  inputMetric := f.inputMetric
  eval x := g.eval (f.eval x)
  map d := g.map (f.map d)
  inputCompatible := f.inputCompatible
  normalized x hx := g.normalized _ (hd ▸ f.valid x hx)
  private' x y d hx hy hxy := by
    have h := f.stable x y d hx hy hxy
    rw [hd, hm] at h
    exact g.private' _ _ _ (hd ▸ f.valid x hx) (hd ▸ f.valid y hy) h

def thenMeasurement [DecidableEq DX] [DecidableEq MX]
    (f : Transformation DI MI DX MX) (g : Measurement DX MX A M) :
    Option (Measurement DI MI A M) :=
  if hd : f.outputDomain = g.inputDomain then
    if hm : f.outputMetric = g.inputMetric then some (thenMeasurementCompatible f g hd hm)
    else none
  else none
end

noncomputable def Law.product (p : Law A) (q : Law B) : Law (A × B) :=
  fun ab => p ab.1 * q ab.2


/-- Independent composition uses a proved accounting rule and checked
    equality of the input descriptors. -/
def pairMeasurementCompatible [Domain D] [Metric K] [MetricSpace D K]
    (f : Measurement D K A M) (g : Measurement D K B N)
    (hd : f.inputDomain = g.inputDomain) (hm : f.inputMetric = g.inputMetric)
    (P : Measure) (combine : M.Guarantee → N.Guarantee → P.Guarantee)
    (sound : ∀ (p q : Law A) (r s : Law B) m n,
      M.close p q m → N.close r s n → P.close (Law.product p r) (Law.product q s) (combine m n)) :
    Measurement D K (A × B) P where
  inputDomain := f.inputDomain
  inputMetric := f.inputMetric
  inputCompatible := f.inputCompatible
  eval x := Sampler.pair (f.eval x) (g.eval x)
  map d := combine (f.map d) (g.map d)
  normalized x hx := Sampler.pair_normalized _ _ (f.normalized x hx) (g.normalized x (hd ▸ hx))
  private' x y d hx hy hxy := by
    have lawPair (p : Sampler A) (q : Sampler B) :
        (Sampler.pair p q).law = Law.product p.law q.law := by
      funext ab
      obtain ⟨a,b⟩ := ab
      exact Sampler.pair_law p q a b
    change P.close (Sampler.pair (f.eval x) (g.eval x)).law
      (Sampler.pair (f.eval y) (g.eval y)).law (combine (f.map d) (g.map d))
    rw [lawPair,lawPair]
    have hg := hxy
    rw [hd,hm] at hg
    exact sound _ _ _ _ _ _ (f.private' x y d hx hy hxy)
      (g.private' x y d (hd ▸ hx) (hd ▸ hy) hg)

def pairMeasurement [Domain D] [Metric K] [MetricSpace D K]
    [DecidableEq D] [DecidableEq K]
    (f : Measurement D K A M) (g : Measurement D K B N)
    (P : Measure) (combine : M.Guarantee → N.Guarantee → P.Guarantee)
    (sound : ∀ (p q : Law A) (r s : Law B) m n,
      M.close p q m → N.close r s n → P.close (Law.product p r) (Law.product q s) (combine m n)) :
    Option (Measurement D K (A × B) P) :=
  if hd : f.inputDomain = g.inputDomain then
    if hm : f.inputMetric = g.inputMetric then
      some (pairMeasurementCompatible f g hd hm P combine sound)
    else none
  else none

end OpenDP
