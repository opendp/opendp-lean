module

public import OpenDP.Dynamic.Core
public import OpenDP.Adaptive

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP.Dynamic

local instance contextualFilterDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance contextualFilterMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance contextualFilterSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst :=
  k.spaceInst

/-- The proof-side catalogue for a serial experiment that invokes each
    admitted one-shot query in a fresh session. All encoded inputs and
    distances refer to the same objects used at the exported boundary. -/
structure ContextualQuery (X : Type) (g : NativeSession.Guard) where
  packed : PackedMeasurement
  live : packed.assumptions g
  input : X → Domain.Carrier packed.input.D
  encoded : X → Value
  decoded : ∀ x, packed.inputSpace.readMember (encoded x) = .ok (input x)
  distance : Value
  raw : packed.input.distance.denote
  decodedDistance : distance.readDistance packed.input = .ok raw
  session : X → Entropy.Stream → Entropy.Session
  opened : ∀ x, NativeSession.Opened g (session x)

namespace ContextualQuery

noncomputable def reply (q : ContextualQuery X g) (x : X) : Law Value :=
  contextualInvokeLaw q.packed (q.encoded x) (q.session x)

def pureCost (q : ContextualQuery X g) : Option Rat := do
  let v ← (ffiMeasureMap q.packed q.distance).toOption
  let bound ← v.as .guarantee
  bound.finitePureCost

def Close (q : ContextualQuery X g) (x y : X) : Prop :=
  MetricSpace.close q.packed.value.inputDomain q.packed.value.inputMetric (q.input x) (q.input y)
    (cast q.packed.input.distance_eq.symm q.raw)

theorem reply_probability (q : ContextualQuery X g) (x : X) : (q.reply x).IsProbability := by
  obtain ⟨_,_,observed⟩ := ffiMeasureInvoke_contextual_law q.packed q.live
  unfold reply
  rw [observed _ (q.opened x) _ _ (q.decoded x)]
  exact PMF.tsum_coe _

theorem pureCost_sound (q : ContextualQuery X g) {x y : X} (close : q.Close x y)
    {e : Rat} (charged : q.pureCost = some e) :
    PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ))) (q.reply x) (q.reply y) ∧
    PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ))) (q.reply y) (q.reply x) := by
  generalize heq : q.packed.value.map (cast q.packed.input.distance_eq.symm q.raw) = mapped
  have mapABI : ffiMeasureMap q.packed q.distance = (mapped.mapError Error.code).map (Value.mk .guarantee) := by
    unfold ffiMeasureMap PackedMeasurement.map
    rw [q.decodedDistance]
    change (do
      let b ← q.packed.value.map (cast q.packed.input.distance_eq.symm q.raw)
      pure (Value.mk .guarantee b)).mapError Error.code = _
    rw [heq]
    cases mapped <;> rfl
  cases mapped with
  | error err =>
    have rejected : ffiMeasureMap q.packed q.distance = .error (Error.code err) := mapABI
    unfold pureCost at charged
    rw [rejected] at charged
    cases charged
  | ok b =>
    have mapped : ffiMeasureMap q.packed q.distance = .ok (.mk .guarantee b) := mapABI
    have charge : b.finitePureCost = some e := by
      unfold pureCost at charged
      rw [mapped] at charged
      exact charged
    have holds := (ffiMeasureInvoke_contextual_privacy q.packed q.live _ _ _
      (q.input x) (q.input y) q.raw (q.decoded x) (q.decoded y) q.decodedDistance close b
      mapped _ _ (q.opened x) (q.opened y)).1
    exact (b.finitePureCost_sound _ _ holds e charge).2

/-- Reuse the existing serial filter. Each accepted request observes the
    law of a new exported invocation under the catalogue's session premise. -/
noncomputable def filter (query : Q → ContextualQuery X g) (budget : Rat) :
    Protocol X Q (Option Value) :=
  pureDPFilter (fun x q => (query q).reply x)
    (fun x q => (query q).reply_probability x) (fun q => (query q).pureCost) budget

/-- The filter bounds both directions for any adaptive analyst and finite
    horizon, using the costs returned by the actual exported maps. -/
theorem filter_view_bound (query : Q → ContextualQuery X g)
    (budget : Rat) (valid : 0 ≤ budget) (x y : X) (close : ∀ q, (query q).Close x y)
    (analyst : Analyst Q (Option Value)) (n : Nat) (event : History Q (Option Value) → Bool) :
    let p := (filter query budget).view x analyst n
    let q := (filter query budget).view y analyst n
    let c := ENNReal.ofReal (Real.exp (budget : ℝ))
    p.mass event ≤ c * q.mass event ∧ q.mass event ≤ c * p.mass event :=
  ⟨pureDPFilter_view_bound (fun z q => (query q).reply z) _ _ _ valid x y
      (fun q _ h => ((query q).pureCost_sound (close q) h).1) analyst n event,
    pureDPFilter_view_bound (fun z q => (query q).reply z) _ _ _ valid y x
      (fun q _ h => ((query q).pureCost_sound (close q) h).2) analyst n event⟩

end ContextualQuery
end OpenDP.Dynamic
