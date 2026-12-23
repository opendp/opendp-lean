module

public import OpenDP.PureCore.Measurement
public import OpenDP.PureCore.Clamp
public import OpenDP.PureCore.Transformation

@[expose] public section

open scoped ENNReal

namespace OpenDP.PureCore

set_option warningAsError true

/-! # Host-called measurements

A measurement whose release is computed by a host component. Its privacy
proof is real: it holds in every environment, and an environment's reply
laws meet each component's declared claim by definition. What is assumed
is outside Lean: that native execution realizes some environment. -/

/-- A one-shot release with law `reply x` satisfies the roster contract at
    any guarantee its laws satisfy. This is `Measurement.reveal_rosterLeafPrivacy`
    stated on laws, without a sampler. -/
theorem revealProtocol_rosterLeafPrivacy (Q : Type) (reply : X → Law A)
    (hp : ∀ x, (reply x).IsProbability) (x y : X) (g : PrivacyGuarantee)
    (hg : g.Holds (reply x) (reply y)) :
    RosterLeafPrivacy (revealProtocol Q reply hp) x y g := by
  have both := g.withPureZCDP_sound _ _ hg (hp x) (hp y)
  have directional (rev : Bool) : (renyiOperand g rev).Holds
      (reply (if rev then y else x)) (reply (if rev then x else y)) := by
    cases rev
    · exact both.1
    · exact both.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro analyst n
    rw [revealProtocol_view, revealProtocol_view]
    exact g.push_sound _ _ _ hg (hp x) (hp y)
  · intro rev b e hb he _ strict
    have h := (directional rev).1 b hb
    have eps := decode_epsilon _ _ he
    have nonneg := h.2.1
    rw [eps] at nonneg
    apply revealProtocol_strongDP Q _ hp _ _ e b.delta (by exact_mod_cast nonneg) h.2.2.1 strict
    exact h.2.2.2.2 (e : ℝ) eps.le
  · intro rev b hb _ strict
    have h := (directional rev).2.2.1 b hb
    apply revealProtocol_strongMixture Q _ hp _ _ b.delta _ _ h strict
    intro u v hu hv hc f
    let exactCurve : RenyiRepresentation := ⟨b.curve, 0, none⟩
    have exactH : exactCurve.Holds u v := by
      simpa [exactCurve, RenyiRepresentation.Holds, WithMixture] using hc
    simpa [exactCurve, RenyiRepresentation.Holds, WithMixture] using exactCurve.push u v hu hv f exactH
  · intro rev b hb _ strict
    have h := (directional rev).2.2.2.1 b hb
    apply revealProtocol_strongMixture Q _ hp _ _ b.delta _ _ h.2 strict
    intro u v hu hv hc f
    refine ⟨hc.1, fun a => ⟨ne_top_of_le_ne_top (by simp) (u.push_mass_le_one hu f a),
      ne_top_of_le_ne_top (by simp) (v.push_mass_le_one hv f a)⟩, ?_⟩
    intro a ha
    exact (renyiMoment_push u v hu hv f a ha).trans (hc.2.2 a ha)

variable [Domain D] [Metric K] [MetricSpace D K]

/-- What a host measurement declares: on inputs close at `d`, its reply
    laws, failures included, satisfy the guarantee its map gives for `d`. -/
def ForeignClaim (domain : D) (metric : K) (encode : ValidInput domain → Int)
    (map : Metric.Distance K → Option PrivacyGuarantee) (k : Int → Law (Option Int)) : Prop :=
  ∀ (x y : ValidInput domain) d g, MetricSpace.close domain metric x.val y.val d →
    map d = some g → g.Holds (k (encode x)) (k (encode y))

/-- A declared map with every bound clamped into its valid range. -/
def clampMap (map : Metric.Distance K → Option PrivacyGuarantee) :
    Metric.Distance K → Option PrivacyGuarantee :=
  fun d => (map d).map PrivacyGuarantee.clamp

/-- A clamped claim is met by a host that ignores its input. -/
theorem foreignClaim_realizable (domain : D) (metric : K) (encode : ValidInput domain → Int)
    (map : Metric.Distance K → Option PrivacyGuarantee) :
    ∃ k : Int → Law (Option Int), (∀ a, (k a).IsProbability) ∧
      ForeignClaim domain metric encode (clampMap map) k := by
  refine ⟨fun _ => Law.dirac none, fun _ => Law.dirac_probability none, fun x y d g _ hg => ?_⟩
  obtain ⟨g0, _, rfl⟩ := Option.map_eq_some_iff.mp hg
  exact g0.clamp_holds_self _ (Law.dirac_probability none)

/-- The component behind a host measurement. -/
def foreignComponent (name : String) (domain : D) (metric : K) (encode : ValidInput domain → Int)
    (map : Metric.Distance K → Option PrivacyGuarantee) : Component where
  name := name
  claim := ForeignClaim domain metric encode (clampMap map)
  realizable := foreignClaim_realizable domain metric encode map

/-- A measurement released by the host component `name` on the encoded
    input, with the declared map clamped into its valid range. No proof is
    asked of the caller: a clamped map is always satisfiable. The release
    is the host's reply, `none` if the host failed; the declared map covers
    failures as it covers every other reply.

    The host function must be stateless and draw fresh randomness on every
    call (see `Runtime.Host`). Each call is modelled as an independent draw
    from a fixed law, so the theorems say nothing about a host that keeps
    state or shares randomness with another component. -/
def Measurement.foreign (name : String) (domain : D) (metric : K)
    (compatible : MetricSpace.compatible domain metric) (encode : ValidInput domain → Int)
    (map : Metric.Distance K → Option PrivacyGuarantee) :
    Measurement D K (Option Int) where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := compatible
  function x := .call (foreignComponent name domain metric encode map) (encode x) .pure
  map := clampMap map
  normalized _ := fun _ => trivial
  private' E x y d g close hg := by
    let c := foreignComponent name domain metric encode map
    let reply : ValidInput domain → Law (Option Int) := fun z => E.reply c (encode z)
    have hp (z : ValidInput domain) : (reply z).IsProbability := E.probability c _
    have refine (z : ValidInput domain) :
        Protocol.StateRefinement (MeasurementProgram.world {
          inputDomain := domain, inputMetric := metric, inputCompatible := compatible,
          function := fun x => .call c (encode x) .pure, map := clampMap map,
          normalized := fun _ _ => trivial } E)
          (revealProtocol Unit reply hp) z z :=
      ⟨id, by
        change Law.push (Law.push ((E.reply c (encode z)).bind fun r => Law.dirac r) id) id =
          E.reply c (encode z)
        rw [Law.push_id, Law.push_id, Law.bind_dirac (A := Option Int)]
        exact Law.push_id _,
       fun s _ => by
        change Law.push ((Random.pure (s, s)).law E) (fun a => (id a.1, a.2)) = Law.dirac (s, s)
        rw [Random.pure_law, Law.dirac_push]
        rfl⟩
    exact RosterLeafPrivacy.of_refinement (refine x) (refine y)
      (revealProtocol_rosterLeafPrivacy Unit reply hp x y g (E.honest c x y d g close hg))

/-! ## Host-called transformations -/

/-- A clamp of output distances under which every member is close to
    itself. For `AbsoluteDistance Nat` it is the identity; a metric with
    signed or non-integral distances needs its own floor. -/
class DistanceClamp (D K : Type) [Domain D] [Metric K] [MetricSpace D K] where
  clamp : Metric.Distance K → Metric.Distance K
  close_self : ∀ (domain : D) (metric : K) x d, Domain.member domain x →
    MetricSpace.close domain metric x x (clamp d)

variable [Domain D'] [Metric K'] [MetricSpace D' K'] [DistanceClamp D' K']

/-- A declared stability map with every distance clamped. -/
def clampStability (map : Metric.Distance K → Option (Metric.Distance K')) :
    Metric.Distance K → Option (Metric.Distance K') :=
  fun d => (map d).map (DistanceClamp.clamp (D := D'))

/-- What a host transformation declares: it never fails, its reply is a
    function of its argument, the decoded reply is in the output domain,
    and replies on close inputs are close under its stability map. -/
def ForeignStability (domain : D) (metric : K) (outputDomain : D') (outputMetric : K')
    (encode : ValidInput domain → Int) (decode : Int → Domain.Carrier D')
    (map : Metric.Distance K → Option (Metric.Distance K')) (k : Int → Law (Option Int)) : Prop :=
  ∃ g : Int → Int, (∀ a, k a = Law.dirac (some (g a))) ∧
    (∀ x : ValidInput domain, Domain.member outputDomain (decode (g (encode x)))) ∧
    ∀ (x y : ValidInput domain) d d', MetricSpace.close domain metric x.val y.val d →
      map d = some d' →
      MetricSpace.close outputDomain outputMetric (decode (g (encode x))) (decode (g (encode y))) d'

/-- A clamped stability claim is met by a host that always replies with
    one member of the output domain. -/
theorem foreignStability_realizable (domain : D) (metric : K) (outputDomain : D')
    (outputMetric : K') (encode : ValidInput domain → Int) (decode : Int → Domain.Carrier D')
    (map : Metric.Distance K → Option (Metric.Distance K')) (sample : Int)
    (hs : Domain.member outputDomain (decode sample)) :
    ∃ k : Int → Law (Option Int), (∀ a, (k a).IsProbability) ∧
      ForeignStability domain metric outputDomain outputMetric encode decode
        (clampStability (D' := D') map) k := by
  refine ⟨fun _ => Law.dirac (some sample), fun _ => Law.dirac_probability _,
    fun _ => sample, fun _ => rfl, fun _ => hs, fun x y d d' _ h => ?_⟩
  obtain ⟨d0, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact DistanceClamp.close_self outputDomain outputMetric _ d0 hs

/-- The component behind a host transformation. It accepts a reply only
    if the host did not fail and the decoded value is in the output
    domain. -/
def foreignTransformationComponent (name : String) (domain : D) (metric : K)
    (outputDomain : D') (outputMetric : K') (encode : ValidInput domain → Int)
    (decode : Int → Domain.Carrier D') (member : DecidablePred (Domain.member outputDomain))
    (map : Metric.Distance K → Option (Metric.Distance K')) (sample : Int)
    (hs : Domain.member outputDomain (decode sample)) : Component where
  name := name
  claim := ForeignStability domain metric outputDomain outputMetric encode decode
    (clampStability (D' := D') map)
  realizable := foreignStability_realizable domain metric outputDomain outputMetric encode decode
    map sample hs
  accepts
    | some r => @decide _ (member (decode r))
    | none => false

/-- The program of a host transformation. A failure or a reply outside
    the output domain is replaced by `sample` here; the runtime rejects it
    instead. In every honest environment the replacement is never taken. -/
def foreignTransformationFunction (c : Component) (domain : D) (outputDomain : D')
    (encode : ValidInput domain → Int) (decode : Int → Domain.Carrier D')
    (member : DecidablePred (Domain.member outputDomain)) (sample : Int)
    (hs : Domain.member outputDomain (decode sample)) (x : ValidInput domain) :
    Random (ValidInput outputDomain) :=
  .call c (encode x) fun
    | some r => if h : Domain.member outputDomain (decode r) then .pure ⟨decode r, h⟩
      else .pure ⟨decode sample, hs⟩
    | none => .pure ⟨decode sample, hs⟩

/-- A transformation computed by the host component `name` on the encoded
    input, with the declared stability map clamped. `hs` says the sample
    reply decodes into the output domain; `Transformation.foreign` checks it.

    The host function must be deterministic: the same argument always gets
    the same reply, with no randomness, no state and no failure. At runtime
    a failure or a reply outside the output domain poisons the release. That check is a
    defence; the privacy theorems hold because the claim already rules
    such replies out. -/
def Transformation.foreignChecked (name : String) (domain : D) (metric : K)
    (compatible : MetricSpace.compatible domain metric) (outputDomain : D') (outputMetric : K')
    (outputCompatible : MetricSpace.compatible outputDomain outputMetric)
    (encode : ValidInput domain → Int) (decode : Int → Domain.Carrier D')
    (member : DecidablePred (Domain.member outputDomain))
    (map : Metric.Distance K → Option (Metric.Distance K')) (sample : Int)
    (hs : Domain.member outputDomain (decode sample)) : Transformation D K D' K' :=
  let c := foreignTransformationComponent name domain metric outputDomain outputMetric encode
    decode member map sample hs
  { inputDomain := domain
    inputMetric := metric
    outputDomain := outputDomain
    outputMetric := outputMetric
    inputCompatible := compatible
    outputCompatible := outputCompatible
    function := foreignTransformationFunction c domain outputDomain encode decode member sample hs
    map := clampStability (D' := D') map
    normalized := fun _ r => by
      cases r with
      | none => trivial
      | some r =>
        change Random.Normalized (dite _ _ _)
        split <;> trivial
    stable := fun E => by
      obtain ⟨g, hk, hmem, hst⟩ := E.honest c
      refine ⟨fun x => ⟨decode (g (encode x)), hmem x⟩, fun x => ?_, hst⟩
      simp only [foreignTransformationFunction, Random.law, hk, Law.dirac_bind, hmem x,
        ↓reduceDIte] }

/-- A host transformation, as `foreignChecked`. The caller gives one
    `sample` reply and no proof: the builder checks that it decodes into
    the output domain and returns `none` otherwise. -/
def Transformation.foreign (name : String) (domain : D) (metric : K)
    (compatible : MetricSpace.compatible domain metric) (outputDomain : D') (outputMetric : K')
    (outputCompatible : MetricSpace.compatible outputDomain outputMetric)
    (encode : ValidInput domain → Int) (decode : Int → Domain.Carrier D')
    (member : DecidablePred (Domain.member outputDomain))
    (map : Metric.Distance K → Option (Metric.Distance K')) (sample : Int) :
    Option (Transformation D K D' K') :=
  if hs : Domain.member outputDomain (decode sample) then
    some (.foreignChecked name domain metric compatible outputDomain outputMetric outputCompatible
      encode decode member map sample hs)
  else none

end OpenDP.PureCore
