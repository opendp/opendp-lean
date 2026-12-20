module

public import OpenDP.Core.TransformationDefinitions

@[expose] public section

set_option warningAsError true

namespace OpenDP

open TransformationEffect (bind_returns Premise)

section
variable [Domain DI] [Metric MI] [MetricSpace DI MI]
  [Domain DX] [Metric MX] [MetricSpace DX MX]
  [Domain DO] [Metric MO] [MetricSpace DO MO]

/-- One executable chaining rule for pure and checked code. The caller
    provides evidence of compatibility from its actual admission check. -/
@[inline]
def Transformation.chainWith [TransformationEffect F]
    (f : Transformation DI MI DX MX F) (g : Transformation DX MX DO MO F)
    (premise : Prop)
    (h : Premise (F := F) premise → f.assumptions ∧ g.assumptions ∧
      f.outputDomain = g.inputDomain ∧ f.outputMetric = g.inputMetric) :
    Transformation DI MI DO MO F where
  inputDomain := f.inputDomain
  inputMetric := f.inputMetric
  outputDomain := g.outputDomain
  outputMetric := g.outputMetric
  eval x := f.eval x >>= g.eval
  map d := f.map d >>= g.map
  inputCompatible := f.inputCompatible
  outputCompatible := g.outputCompatible
  obligation := premise
  checked hp := by
    obtain ⟨hf,hg,hd,hm⟩ := h hp
    have sf := f.checked hf
    have sg := g.checked hg
    constructor
    · intro x hx
      obtain ⟨a, ha, mem⟩ := sf.1 x hx
      obtain ⟨b, hb, hmem⟩ := sg.1 a (hd ▸ mem)
      exact ⟨b,(bind_returns _ _ _).2 ⟨a,ha,hb⟩,hmem⟩
    · intro x y d a b r hx hy hclose ha hb hr
      obtain ⟨x', ex, mx⟩ := sf.1 x hx
      obtain ⟨y', ey, my⟩ := sf.1 y hy
      obtain ⟨a', ha', ha''⟩ := (bind_returns _ _ _).1 ha
      obtain ⟨b', hb', hb''⟩ := (bind_returns _ _ _).1 hb
      obtain ⟨s, hs, hs'⟩ := (bind_returns _ _ _).1 hr
      have hc := sf.2 x y d a' b' s hx hy hclose ha' hb' hs
      rw [hd,hm] at hc
      have ma : x' = a' := TransformationEffect.returns_unique ex ha'
      have mb : y' = b' := TransformationEffect.returns_unique ey hb'
      exact sg.2 _ _ _ _ _ _ (hd ▸ ma ▸ mx) (hd ▸ mb ▸ my) hc ha'' hb'' hs'

/-- Typed composition can use an already established equality of descriptors. -/
@[noinline]
def chainCompatible (f : Transformation DI MI DX MX) (g : Transformation DX MX DO MO)
    (hd : f.outputDomain = g.inputDomain) (hm : f.outputMetric = g.inputMetric) :
    Transformation DI MI DO MO := f.chainWith g True (fun _ => ⟨trivial,trivial,hd,hm⟩)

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
    (h : MetricSpace.compatible domain metric) : Transformation D M D M :=
  .ofPure domain metric domain metric id id h h (fun _ h => h) (fun _ _ _ _ _ h => h)

end OpenDP
