module

public import OpenDP.Core.TransformationDefinitions

@[expose] public section

set_option warningAsError true

namespace OpenDP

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

end OpenDP
