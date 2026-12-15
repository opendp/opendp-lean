module

public import OpenDP.Core
public import OpenDP.Protocols

public import OpenDP.InteractiveMeasurement.Definitions

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Preprocessing changes only the fixed private input of a protocol. -/
def Protocol.contramap (p : Protocol Y Q A) (f : X → Y) : Protocol X Q A where
  State := p.State
  init x := p.init (f x)
  step x := p.step (f x)
  init_probability x := p.init_probability (f x)
  step_probability x := p.step_probability (f x)

theorem Protocol.contramap_view (p : Protocol Y Q A) (f : X → Y) (x : X)
    (analyst : Analyst Q A) (n : Nat) :
    (p.contramap f).view x analyst n = p.view (f x) analyst n := by
  apply Protocol.view_refinement (p.contramap f) p id x (f x)
  · exact Law.push_id _
  · intro s q
    change (p.step (f x) s q).push (fun a => (a.1,a.2)) = _
    have he : (fun a : p.State × A => (a.1,a.2)) = id := by
      funext a
      cases a
      rfl
    rw [he]
    exact Law.push_id _

theorem Protocol.contramap_strong (p : Protocol Y Q A) (f : X → Y) (x y : X)
    (delta : Rat) (H : Law (History Q A) → Law (History Q A) → Prop)
    (h : p.StrongMixture (f x) (f y) delta H) :
    (p.contramap f).StrongMixture x y delta H := by
  obtain ⟨hd,hd1,v,hv⟩ := h
  exact ⟨hd,hd1,v,fun analyst n => by
    simpa only [Protocol.contramap_view] using hv analyst n⟩

section
variable [Domain D] [Metric K] [MetricSpace D K]

/-- A transcript certificate at one input radius induces a partial privacy
    map on every distance covered by that radius. -/
def InteractiveMeasurement.atRadius (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (protocol : Protocol (ValidInput domain) Q A) (guarantee : PrivacyGuarantee)
    (map : Metric.Distance K → Option PrivacyGuarantee)
    (hmap : ∀ d, map d = if covers d then some guarantee else none)
    (hprivate : ∀ x y : ValidInput domain, MetricSpace.close domain metric x.val y.val dIn →
      protocol.TranscriptPrivate x y guarantee) : InteractiveMeasurement D K Q A where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  protocol := protocol
  map := map
  private' x y d g hxy hg := by
    rw [hmap d] at hg
    by_cases hd : covers d = true
    · have he : guarantee = g := by simpa [hd] using hg
      subst g
      exact hprivate x y (hcover d x.val y.val hd hxy)
    · simp [hd] at hg

end

section
variable [Domain DI] [Metric MI] [MetricSpace DI MI]
  [Domain DO] [Metric MO] [MetricSpace DO MO]

/-- The deterministic transformation is evaluated on the initial private
    input; the original child protocol and its privacy map are unchanged
    except for transport along the stability map. -/
def InteractiveMeasurement.preprocess (m : InteractiveMeasurement DO MO Q A)
    (f : VerifiedTransformation DI MI DO MO)
    (hd : f.outputDomain = m.inputDomain) (hm : f.outputMetric = m.inputMetric) :
    InteractiveMeasurement DI MI Q A where
  inputDomain := f.inputDomain
  inputMetric := f.inputMetric
  inputCompatible := f.inputCompatible
  protocol := m.protocol.contramap (fun x => ⟨f.eval x.val,hd ▸ f.valid x.val x.property⟩)
  map d := m.map (f.map d)
  private' x y d g hxy hg := by
    have h := f.stable x.val y.val d x.property y.property hxy
    rw [hd,hm] at h
    intro analyst n
    simpa only [Protocol.contramap_view] using
      m.private' ⟨f.eval x.val,hd ▸ f.valid x.val x.property⟩
        ⟨f.eval y.val,hd ▸ f.valid y.val y.property⟩ (f.map d) g h hg analyst n

end

end OpenDP
