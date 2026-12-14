module

public import OpenDP.Measures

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

/-- A relation applicable to every domain over the given carrier.
    Domain-restricted metrics instead define their MetricSpace directly. -/
class MetricOn (A M : Type) [Metric M] where
  close : M → A → A → Metric.Distance M → Prop

instance (priority := low) [Domain D] [Metric M] [MetricOn (Domain.Carrier D) M] :
    MetricSpace D M where
  close _ := MetricOn.close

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

structure Measurement (DI MI A : Type)
    [Domain DI] [Metric MI] [MetricSpace DI MI] where
  inputDomain : DI
  inputMetric : MI
  eval : Domain.Carrier DI → Sampler A
  map : Metric.Distance MI → PrivacyGuarantee
  inputCompatible : MetricSpace.compatible inputDomain inputMetric
  normalized : ∀ x, Domain.member inputDomain x → (eval x).Normalized
  private' : ∀ x y d, Domain.member inputDomain x → Domain.member inputDomain y →
    MetricSpace.close inputDomain inputMetric x y d →
    (map d).Holds (eval x).law (eval y).law

section
variable [Domain DI] [Metric MI] [MetricSpace DI MI]
  [Domain DX] [Metric MX] [MetricSpace DX MX]

@[noinline]
def thenMeasurementCompatible (f : Transformation DI MI DX MX)
    (g : Measurement DX MX A)
    (hd : f.outputDomain = g.inputDomain) (hm : f.outputMetric = g.inputMetric) :
    Measurement DI MI A where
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
    (f : Transformation DI MI DX MX) (g : Measurement DX MX A) :
    Option (Measurement DI MI A) :=
  if hd : f.outputDomain = g.inputDomain then
    if hm : f.outputMetric = g.inputMetric then some (thenMeasurementCompatible f g hd hm)
    else none
  else none

/-- Successful checked chaining evaluates the same typed composition. -/
theorem thenMeasurement_eval [DecidableEq DX] [DecidableEq MX]
    (f : Transformation DI MI DX MX) (g : Measurement DX MX A)
    (m : Measurement DI MI A) (h : thenMeasurement f g = some m)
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

/-- A deterministic release transformation preserves the input space and
    requires no independent privacy proof from its caller. -/
def Measurement.postprocess [Domain D] [Metric K] [MetricSpace D K]
    (m : Measurement D K A) (f : A → B) : Measurement D K B where
  inputDomain := m.inputDomain
  inputMetric := m.inputMetric
  inputCompatible := m.inputCompatible
  eval x := Sampler.map f (m.eval x)
  map := m.map
  normalized x hx := Sampler.map_normalized _ _ (m.normalized x hx)
  private' x y d hx hy hxy :=
    (m.map d).postprocess_sound (m.eval x) (m.eval y) f (m.private' x y d hx hy hxy)
      (m.normalized x hx) (m.normalized y hy)

/-- Change the sensitivity representation using a certified conversion.
    No finite guarantee is asserted when the conversion is undefined. -/
def Measurement.withDistance [Domain D] [Metric M] [MetricSpace D M]
    [Metric N] [MetricSpace D N] (m : Measurement D M A) (metric : N)
    (convert : Metric.Distance N → Option (Metric.Distance M))
    (hc : MetricSpace.compatible m.inputDomain metric)
    (sound : ∀ x y d r, convert d = some r →
      MetricSpace.close m.inputDomain metric x y d →
      MetricSpace.close m.inputDomain m.inputMetric x y r) : Measurement D N A where
  inputDomain := m.inputDomain
  inputMetric := metric
  inputCompatible := hc
  eval := m.eval
  map d := match convert d with
    | some r => m.map r
    | none => .symmetric {}
  normalized := m.normalized
  private' x y d hx hy h := by
    change (match convert d with
      | some r => m.map r
      | none => PrivacyGuarantee.symmetric {}).Holds (m.eval x).law (m.eval y).law
    cases he : convert d with
    | none =>
      simp only
      constructor <;> repeat' first | constructor | intro b hb; contradiction
    | some r =>
      exact m.private' x y r hx hy (sound x y d r he h)

/-- Independent composition uses the single MultiDP accounting rule. -/
def pairMeasurementCompatible [Domain D] [Metric K] [MetricSpace D K]
    (f : Measurement D K A) (g : Measurement D K B)
    (hd : f.inputDomain = g.inputDomain) (hm : f.inputMetric = g.inputMetric) :
    Measurement D K (A × B) where
  inputDomain := f.inputDomain
  inputMetric := f.inputMetric
  inputCompatible := f.inputCompatible
  eval x := Sampler.pair (f.eval x) (g.eval x)
  map d := (f.map d).product (g.map d)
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
    rw [hd,hm] at hg
    exact PrivacyGuarantee.product_sound _ _ _ _ _ _ (f.private' x y d hx hy hxy)
      (g.private' x y d (hd ▸ hx) (hd ▸ hy) hg)
      (f.normalized x hx) (f.normalized y hy) (g.normalized x (hd ▸ hx)) (g.normalized y (hd ▸ hy))

def pairMeasurement [Domain D] [Metric K] [MetricSpace D K]
    [DecidableEq D] [DecidableEq K]
    (f : Measurement D K A) (g : Measurement D K B) :
    Option (Measurement D K (A × B)) :=
  if hd : f.inputDomain = g.inputDomain then
    if hm : f.inputMetric = g.inputMetric then
      some (pairMeasurementCompatible f g hd hm)
    else none
  else none

end OpenDP
