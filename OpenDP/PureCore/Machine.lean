module

public import OpenDP.InteractiveLeaves

@[expose] public section

namespace OpenDP.PureCore

open Compact (Sampler)

set_option warningAsError true

/-- The immutable input is supplied separately from the machine's owned state. -/
structure Machine (X Q A : Type) where
  State : Type
  init : X → Sampler State
  step : X → State → Q → Sampler (State × A)
  init_normalized : ∀ x, (init x).Normalized
  step_normalized : ∀ x s q, (step x s q).Normalized

noncomputable def Machine.protocol (m : Machine X Q A) : Protocol X Q A :=
  Protocol.ofSampler m.init m.step m.init_normalized m.step_normalized

/-- Finite adaptive execution and the mathematical protocol use the same kernels. -/
theorem Machine.view_law (m : Machine X Q A) (x : X) (analyst : Analyst Q A) (n : Nat) :
    (viewSamplerProtocol (m.init x) (m.step x) analyst n).law =
      m.protocol.view x analyst n :=
  viewSamplerProtocol_law m.protocol x (m.init x) (m.step x) rfl (fun _ _ => rfl) analyst n

abbrev InteractivePrivacy := @RosterLeafPrivacy

/-- At least one privacy fact is present. This checks presence, not whether
    the stated numerical bound is informative. -/
def DirectionalNonempty (g : DirectionalGuarantee) : Prop :=
  g.approxDP.isSome ∨ g.profile.isSome ∨ g.renyi.isSome ∨ g.zcdp.isSome ∨ g.gaussian.isSome

def GuaranteeNonempty (g : PrivacyGuarantee) : Prop :=
  DirectionalNonempty g.forward ∨ DirectionalNonempty g.reverse

/-- Both the proof and the evaluator belong to the checked object. A
    distance at which the map declines to certify cannot authorize admission. -/
structure InteractiveMeasurement (D K Q A : Type) [Domain D] [Metric K] [MetricSpace D K] where
  inputDomain : D
  inputMetric : K
  inputCompatible : MetricSpace.compatible inputDomain inputMetric
  machine : Machine (ValidInput inputDomain) Q A
  map : Metric.Distance K → Option PrivacyGuarantee
  advertised : ∀ d g, map d = some g → GuaranteeNonempty g
  calibrated : ∃ d g, map d = some g
  private' : ∀ (x y : ValidInput inputDomain) d g,
    MetricSpace.close inputDomain inputMetric x.val y.val d → map d = some g →
    InteractivePrivacy machine.protocol x y g

/-- Transport the contract without choosing new good protocols. The same
    witnesses work for every analyst and horizon. -/
theorem InteractivePrivacy.of_views {p v : Protocol X Q A} {x y : X} {g : PrivacyGuarantee}
    (hx : ∀ h n, p.view x h n = v.view x h n)
    (hy : ∀ h n, p.view y h n = v.view y h n)
    (hv : InteractivePrivacy v x y g) : InteractivePrivacy p x y g := by
  have mixture (rev : Bool) (d : Rat) (H : Law (History Q A) → Law (History Q A) → Prop)
      (h : v.StrongMixture (if rev then y else x) (if rev then x else y) d H) :
      p.StrongMixture (if rev then y else x) (if rev then x else y) d H := by
    obtain ⟨h0,h1,good,hgood⟩ := h
    refine ⟨h0,h1,good,fun a n => ?_⟩
    cases rev <;> simpa only [Bool.false_eq_true, ite_false, ite_true, hx, hy] using hgood a n
  exact ⟨fun a n => by rw [hx,hy]; exact hv.views a n,
    fun rev _ _ hb he hp hl => mixture rev _ _ (hv.approxDP rev _ _ hb he hp hl),
    fun rev _ hb hp hl => mixture rev _ _ (hv.renyi rev _ hb hp hl),
    fun rev _ hb hp hl => mixture rev _ _ (hv.zcdp rev _ hb hp hl)⟩

/-- A built-in ordinary measurement samples once; its distinguished read
    returns that observation. Further reads only replay it. -/
def reveal [Domain D] [Metric K] [MetricSpace D K]
    (m : OpenDP.Measurement D K A Id Sampler)
    (nonempty : ∀ d, GuaranteeNonempty (m.map d)) (calibration : Metric.Distance K) :
    InteractiveMeasurement D K Unit A where
  inputDomain := m.inputDomain
  inputMetric := m.inputMetric
  inputCompatible := m.inputCompatible
  machine := {
    State := A
    init := fun x => m.eval x.val
    step := fun _ a _ => Sampler.pure (a,a)
    init_normalized := fun x => m.normalized x.val x.property
    step_normalized := fun _ _ _ => Sampler.pure_normalized _ }
  map d := some (m.map d)
  advertised d _ h := Option.some.inj h ▸ nonempty d
  calibrated := ⟨calibration, m.map calibration, rfl⟩
  private' x y d g close hm := by
    cases Option.some.inj hm
    have eq (z : ValidInput m.inputDomain) (a : Analyst Unit A) (n : Nat) :
        (viewSamplerProtocol (m.eval z.val) (fun s (_ : Unit) => Sampler.pure (s,s)) a n).law =
          (m.reveal Unit).protocol.view z a n :=
      viewSamplerProtocol_law (m.reveal Unit).protocol z (m.eval z.val)
        (fun s _ => Sampler.pure (s,s)) rfl (fun s _ => Sampler.pure_law_dirac (s,s)) a n
    exact InteractivePrivacy.of_views
      (fun a n => (Machine.view_law _ x a n).symm.trans (eq x a n))
      (fun a n => (Machine.view_law _ y a n).symm.trans (eq y a n))
      (m.reveal_rosterLeafPrivacy Unit x y d close)

/-- Evidence on the selected descriptors lives in the catalogue, not in
    the accounting state. Each position may have a different hidden state. -/
abbrev OnSpace [Domain D] [Metric K] [MetricSpace D K]
    (domain : D) (metric : K) (Q A : Type) :=
  { m : InteractiveMeasurement D K Q A // m.inputDomain = domain ∧ m.inputMetric = metric }

def OnSpace.machine [Domain D] [Metric K] [MetricSpace D K] {domain : D} {metric : K}
    (child : OnSpace domain metric Q A) : Machine (ValidInput domain) Q A :=
  child.property.1 ▸ child.val.machine

theorem OnSpace.private' [Domain D] [Metric K] [MetricSpace D K] {domain : D} {metric : K}
    (child : OnSpace domain metric Q A) (x y : ValidInput domain) (d : Metric.Distance K)
    (g : PrivacyGuarantee) (close : MetricSpace.close domain metric x.val y.val d)
    (mapped : child.val.map d = some g) : InteractivePrivacy child.machine.protocol x y g := by
  obtain ⟨m,hd,hm⟩ := child
  subst domain metric
  exact m.private' x y d g close mapped

end OpenDP.PureCore
