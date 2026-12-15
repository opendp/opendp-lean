module

public import Std

@[expose] public section

set_option warningAsError true

namespace OpenDP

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

end OpenDP
