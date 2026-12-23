module

public import OpenDP.PureCore.Measurement
public import OpenDP.Protocols.PublicTurns

@[expose] public section

open scoped ENNReal

namespace OpenDP.PureCore

set_option warningAsError true

/-! # Mixed output types

A compositor's queries share one output type. To admit children with
different outputs, as OpenDP's `AnyMeasurement` does, the output type is a
sum and each child is lifted into one side. A lifted release answers the
other side's queries with a fixed public default, so its observation is the
child's observation with public turns, relabelled. Privacy transfers along
both. -/

/-! ## Transport along simulations -/

private theorem renyiCore_push (curve : Curve) (u v : Law α) (hu : u.IsProbability)
    (hv : v.IsProbability) (hc : RenyiCoreHolds curve u v) (f : α → β) :
    RenyiCoreHolds curve (u.push f) (v.push f) := by
  let exactCurve : RenyiRepresentation := ⟨curve, 0, none⟩
  have exactH : exactCurve.Holds u v := by
    simpa [exactCurve, RenyiRepresentation.Holds, WithMixture] using hc
  simpa [exactCurve, RenyiRepresentation.Holds, WithMixture] using exactCurve.push u v hu hv f exactH

private theorem zcdpCore_push (rho : Rat) (u v : Law α) (hu : u.IsProbability)
    (hv : v.IsProbability) (hc : ZCDP.Holds rho u v) (f : α → β) :
    ZCDP.Holds rho (u.push f) (v.push f) := by
  refine ⟨hc.1, fun a => ⟨ne_top_of_le_ne_top (by simp) (u.push_mass_le_one hu f a),
    ne_top_of_le_ne_top (by simp) (v.push_mass_le_one hv f a)⟩, ?_⟩
  intro a ha
  exact (renyiMoment_push u v hu hv f a ha).trans (hc.2.2 a ha)

/-- If a transformation of protocols turns every view into a deterministic
    rendering of a view of the original under a translated analyst, the
    roster contract transfers. Witness protocols are transformed the same
    way, so they remain fixed before the analyst is chosen. -/
theorem RosterLeafPrivacy.of_simulation.{uq, us, uq', us'} {X A A' : Type} {Q : Type uq}
    {Q' : Type uq'}
    (T : ∀ {Z : Type}, Protocol.{uq, us} Z Q A → Protocol.{uq', us'} Z Q' A')
    (pull : Analyst Q' A' → Nat → Analyst Q A)
    (render : Analyst Q' A' → Nat → History Q A → History Q' A')
    (hview : ∀ {Z : Type} (p : Protocol.{uq, us} Z Q A) (z : Z) (a : Analyst Q' A') (n : Nat),
      (T p).view z a n = (p.view z (pull a n) n).push (render a n))
    {p : Protocol.{uq, us} X Q A} {x y : X} {g : PrivacyGuarantee}
    (h : RosterLeafPrivacy p x y g) : RosterLeafPrivacy (T p) x y g := by
  have mixture {x0 y0 : X} {d : Rat} (core : Law (History Q A) → Law (History Q A) → Prop)
      (core' : Law (History Q' A') → Law (History Q' A') → Prop)
      (closed : ∀ u v (f : History Q A → History Q' A'), u.IsProbability → v.IsProbability →
        core u v → core' (u.push f) (v.push f))
      (hm : p.StrongMixture x0 y0 d core) : (T p).StrongMixture x0 y0 d core' := by
    obtain ⟨h0, h1, v, hv⟩ := hm
    refine ⟨h0, h1, T v, fun a n => ?_⟩
    obtain ⟨hx, hy, hc⟩ := hv (pull a n) n
    rw [hview, hview, hview, hview]
    exact ⟨Law.weighted_push_le _ _ _ _ hx, Law.weighted_push_le _ _ _ _ hy,
      closed _ _ _ (v.view_probability false _ n) (v.view_probability true _ n) hc⟩
  refine ⟨fun a n => ?_, fun rev b e hb he hp hl => ?_, fun rev b hb hp hl => ?_,
    fun rev b hb hp hl => ?_⟩
  · rw [hview, hview]
    exact g.push_sound _ _ _ (h.views _ n) (p.view_probability x _ n) (p.view_probability y _ n)
  · exact mixture _ _ (fun u v f _ _ hh => PureRatioBound.push _ u v hh f)
      (h.approxDP rev b e hb he hp hl)
  · exact mixture _ _ (fun u v f hu hv hh => renyiCore_push _ u v hu hv hh f)
      (h.renyi rev b hb hp hl)
  · exact mixture _ _ (fun u v f hu hv hh => zcdpCore_push _ u v hu hv hh f)
      (h.zcdp rev b hb hp hl)

/-- The protocol extended with queries of a second kind, which get the
    fixed answer `b` and change nothing. It is `withPublicTurns` with a
    constant answer, without the history in its state, at any state
    universe. -/
noncomputable def _root_.OpenDP.Protocol.inlTurns.{uq, ur, us, us'} {X A B : Type} {Q : Type uq}
    (R : Type ur) (p : Protocol.{uq, us} X Q A) (b : B) :
    Protocol.{max uq ur, max us us'} X (Q ⊕ R) (A ⊕ B) where
  State := ULift.{us'} p.State
  init x := (p.init x).push ULift.up
  step x s
    | .inl q => (p.step x s.down q).push fun z => (ULift.up z.1, .inl z.2)
    | .inr _ => Law.dirac (s, .inr b)
  init_probability x := (p.init x).push_probability (p.init_probability x) _
  step_probability x s
    | .inl q => (p.step x s.down q).push_probability (p.step_probability x s.down q) _
    | .inr _ => Law.dirac_probability _

/-- `withPublicTurns` with a constant answer refines `inlTurns`. -/
noncomputable def _root_.OpenDP.Protocol.inlTurns_refinement.{uq, ur, us, us'} {X A B : Type}
    {Q : Type uq} (R : Type ur) (p : Protocol.{uq, us} X Q A) (b : B) (x : X) :
    (p.withPublicTurns fun _ (_ : R) => b).StateRefinement (p.inlTurns.{uq, ur, us, us'} R b) x x where
  project s := ULift.up s.2
  init_eq := by
    exact (Law.push_comp (p.init x) (fun s => (([] : History Q A), s))
      (fun s : History Q A × p.State => ULift.up.{us'} s.2)).trans rfl
  step_eq s q := by
    cases q with
    | inl q =>
      exact (Law.push_comp (p.step x s.2 q)
        (fun z => (((q, z.2) :: s.1, z.1), (Sum.inl z.2 : A ⊕ B)))
        (fun a : (History Q A × p.State) × (A ⊕ B) => (ULift.up.{us'} a.1.2, a.2))).trans rfl
    | inr r =>
      exact Law.dirac_push ((s : History Q A × p.State), (Sum.inr b : A ⊕ B))
        (fun a : (History Q A × p.State) × (A ⊕ B) => (ULift.up.{us'} a.1.2, a.2))

/-- Queries of a second kind with a constant answer preserve the roster
    contract. -/
theorem RosterLeafPrivacy.inlTurns.{uq, ur, us, us'} {X A B : Type} {Q : Type uq} (R : Type ur)
    {p : Protocol.{uq, us} X Q A} (b : B) {x y : X} {g : PrivacyGuarantee}
    (h : RosterLeafPrivacy p x y g) : RosterLeafPrivacy (p.inlTurns.{uq, ur, us, us'} R b) x y g :=
  RosterLeafPrivacy.of_simulation (fun p => p.inlTurns.{uq, ur, us, us'} R b)
    (fun a n h => (publicTurnReplay (fun _ (_ : R) => b) a n [] [] (h.reverse.map Prod.snd)).1)
    (fun a n h => (publicTurnReplay (fun _ (_ : R) => b) a n [] [] (h.reverse.map Prod.snd)).2)
    (fun p z a n => ((p.inlTurns_refinement R b z).view_eq a n).symm.trans
      (p.withPublicTurns_view _ z a n)) h

/-! ## Relabelling queries and answers -/

/-- The same protocol with queries and answers renamed by bijections. -/
noncomputable def _root_.OpenDP.Protocol.relabel {X A A' : Type} {Q : Type uq} {Q' : Type uq'}
    (p : Protocol.{uq, us} X Q A) (eq : Q ≃ Q') (ea : A ≃ A') : Protocol.{uq', us} X Q' A' where
  State := p.State
  init := p.init
  step x s q := (p.step x s (eq.symm q)).push fun z => (z.1, ea z.2)
  init_probability := p.init_probability
  step_probability x s q :=
    (p.step x s (eq.symm q)).push_probability (p.step_probability x s (eq.symm q)) _

def relabelHistory {A A' : Type} {Q : Type uq} {Q' : Type uq'} (eq : Q ≃ Q') (ea : A ≃ A') :
    History Q A → History Q' A' :=
  List.map fun z => (eq z.1, ea z.2)

def relabelAnalyst {A A' : Type} {Q : Type uq} {Q' : Type uq'} (eq : Q ≃ Q') (ea : A ≃ A')
    (analyst : Analyst Q' A') : Analyst Q A :=
  fun h => (analyst (relabelHistory eq ea h)).map eq.symm

theorem _root_.OpenDP.Protocol.relabel_run {X A A' : Type} {Q : Type uq} {Q' : Type uq'}
    (p : Protocol.{uq, us} X Q A) (eq : Q ≃ Q') (ea : A ≃ A') (x : X) (analyst : Analyst Q' A') :
    ∀ n (s : p.State) h, (p.relabel eq ea).run x analyst n s (relabelHistory eq ea h) =
      (p.run x (relabelAnalyst eq ea analyst) n s h).push (relabelHistory eq ea)
  | 0, s, h => by
    rw [Protocol.run.eq_1 (p.relabel eq ea) x analyst s, Protocol.run.eq_1 p x _ s h, Law.dirac_push]
  | n+1, s, h => by
    rw [Protocol.run.eq_2 (p.relabel eq ea) x analyst s _ n, Protocol.run.eq_2 p x _ s h n]
    simp only [relabelAnalyst]
    cases ha : analyst (relabelHistory eq ea h) with
    | none => exact (Law.dirac_push _ _).symm
    | some q =>
      simp only [Option.map_some]
      refine (Law.push_bind (p.step x s (eq.symm q)) (fun z => (z.1, ea z.2))
        (fun z : p.State × A' => (p.relabel eq ea).run x analyst n z.1
          ((q, z.2) :: relabelHistory eq ea h))).trans ?_
      rw [Law.push_bind_right]
      congr 1
      funext z
      obtain ⟨t, a⟩ := z
      have hq : (q, ea a) :: relabelHistory eq ea h = relabelHistory eq ea ((eq.symm q, a) :: h) := by
        simp [relabelHistory]
      simp only [Function.comp_apply]
      rw [hq]
      exact p.relabel_run eq ea x analyst n t _

theorem _root_.OpenDP.Protocol.relabel_view {X A A' : Type} {Q : Type uq} {Q' : Type uq'}
    (p : Protocol.{uq, us} X Q A) (eq : Q ≃ Q') (ea : A ≃ A') (x : X) (analyst : Analyst Q' A')
    (n : Nat) : (p.relabel eq ea).view x analyst n =
      (p.view x (relabelAnalyst eq ea analyst) n).push (relabelHistory eq ea) := by
  rw [Protocol.view, Protocol.view, Law.push_bind_right]
  congr 1
  funext s
  exact p.relabel_run eq ea x analyst n s []

theorem RosterLeafPrivacy.relabel {X A A' : Type} {Q : Type uq} {Q' : Type uq'}
    {p : Protocol.{uq, us} X Q A} (eq : Q ≃ Q') (ea : A ≃ A') {x y : X} {g : PrivacyGuarantee}
    (h : RosterLeafPrivacy p x y g) : RosterLeafPrivacy (p.relabel eq ea) x y g :=
  RosterLeafPrivacy.of_simulation (fun p => p.relabel eq ea)
    (fun a _ => relabelAnalyst eq ea a) (fun _ _ => relabelHistory eq ea)
    (fun p z a n => p.relabel_view eq ea z a n) h

/-! ## Sum outputs -/

section Sum

variable {A : Type ua} {B : Type ub} [Observable.{ua, va, wa} A] [Observable.{ub, vb, wb} B]
  [Inhabited (Observable.Answer A)] [Inhabited (Observable.Answer B)]

/-- One transition of a release that is on one side of a sum. A query for
    the other side gets that side's default answer and changes nothing. -/
def sumStep : Observable.State A ⊕ Observable.State B →
    Observable.Query A ⊕ Observable.Query B →
      Random ((Observable.State A ⊕ Observable.State B) × (Observable.Answer A ⊕ Observable.Answer B))
  | .inl s, .inl q => (Observable.step s q).map fun z => (.inl z.1, .inl z.2)
  | .inr s, .inr q => (Observable.step s q).map fun z => (.inr z.1, .inr z.2)
  | .inl s, .inr _ => Random.pure (.inl s, .inr default)
  | .inr s, .inl _ => Random.pure (.inr s, .inl default)

theorem sumStep_normalized (s : Observable.State A ⊕ Observable.State B)
    (q : Observable.Query A ⊕ Observable.Query B) : (sumStep s q).Normalized := by
  rcases s with s | s <;> rcases q with q | q
  · exact Random.map_normalized _ _ (Observable.normalized s q)
  · exact Random.pure_normalized _
  · exact Random.pure_normalized _
  · exact Random.map_normalized _ _ (Observable.normalized s q)

/-- An output on either side of a sum. -/
instance instObservableSum : Observable.{max ua ub, max va vb, max wa wb} (A ⊕ B) where
  Query := Observable.Query A ⊕ Observable.Query B
  Answer := Observable.Answer A ⊕ Observable.Answer B
  State := Observable.State A ⊕ Observable.State B
  start := Sum.map Observable.start Observable.start
  default := .inl Observable.default
  step := sumStep
  normalized := sumStep_normalized

instance : Inhabited (Observable.Answer (A ⊕ B)) :=
  ⟨(Sum.inl default : Observable.Answer A ⊕ Observable.Answer B)⟩

end Sum

/-! ## Lifting a measurement into a sum -/

section Lift

variable [Domain D] [Metric K] [MetricSpace D K]
variable {A : Type ua} {B : Type ub} [Observable.{ua, va, wa} A] [Observable.{ub, vb, wb} B]
  [Inhabited (Observable.Answer A)] [Inhabited (Observable.Answer B)]

def MeasurementProgram.inl (m : MeasurementProgram D K A) : MeasurementProgram D K (A ⊕ B) where
  inputDomain := m.inputDomain
  inputMetric := m.inputMetric
  inputCompatible := m.inputCompatible
  function x := (m.function x).map Sum.inl
  map := m.map
  normalized x := Random.map_normalized _ _ (m.normalized x)

def MeasurementProgram.inr (m : MeasurementProgram D K B) : MeasurementProgram D K (A ⊕ B) where
  inputDomain := m.inputDomain
  inputMetric := m.inputMetric
  inputCompatible := m.inputCompatible
  function x := (m.function x).map Sum.inr
  map := m.map
  normalized x := Random.map_normalized _ _ (m.normalized x)

/-- The release lifted to the left is observed as the release with
    constant-answer turns for the right. -/
noncomputable def MeasurementProgram.inl_refinement (m : MeasurementProgram D K A) (E : Env)
    (x : ValidInput m.inputDomain) :
    ((m.world E).inlTurns.{va, vb, wa, wb} (Observable.Query B)
      (default : Observable.Answer B)).StateRefinement ((m.inl (B := B)).world E) x x where
  project s := .inl s.down
  init_eq := by
    change Law.push (Law.push (Law.push ((m.function x).law E) Observable.start) ULift.up)
        (fun s => (Sum.inl s.down : Observable.State A ⊕ Observable.State B)) =
      Law.push (((m.function x).map Sum.inl).law E) (Sum.map Observable.start Observable.start)
    rw [Random.map_law, Law.push_comp, Law.push_comp, Law.push_comp]
    rfl
  step_eq s q := by
    cases q with
    | inl q =>
      change Law.push (Law.push ((Observable.step s.down q).law E)
          fun z => (ULift.up.{wb} z.1, (Sum.inl z.2 : Observable.Answer A ⊕ Observable.Answer B)))
          (fun a => ((Sum.inl a.1.down : Observable.State A ⊕ Observable.State B), a.2)) =
        ((Observable.step s.down q).map fun z =>
          ((Sum.inl z.1 : Observable.State A ⊕ Observable.State B),
            (Sum.inl z.2 : Observable.Answer A ⊕ Observable.Answer B))).law E
      rw [Random.map_law, Law.push_comp]
      rfl
    | inr r =>
      change Law.push (Law.dirac (s, (Sum.inr default : Observable.Answer A ⊕ Observable.Answer B)))
          (fun a => ((Sum.inl a.1.down : Observable.State A ⊕ Observable.State B), a.2)) =
        Law.dirac ((Sum.inl s.down : Observable.State A ⊕ Observable.State B),
          (Sum.inr default : Observable.Answer A ⊕ Observable.Answer B))
      rw [Law.dirac_push]

/-- The release lifted to the right is observed as the release with
    constant-answer turns for the left, with the sides swapped. -/
noncomputable def MeasurementProgram.inr_refinement (m : MeasurementProgram D K B) (E : Env)
    (x : ValidInput m.inputDomain) :
    (((m.world E).inlTurns.{vb, va, wb, wa} (Observable.Query A)
      (default : Observable.Answer A)).relabel (Equiv.sumComm _ _) (Equiv.sumComm _ _)).StateRefinement
      ((m.inr (A := A)).world E) x x where
  project s := .inr s.down
  init_eq := by
    change Law.push (Law.push (Law.push ((m.function x).law E) Observable.start) ULift.up)
        (fun s => (Sum.inr s.down : Observable.State A ⊕ Observable.State B)) =
      Law.push (((m.function x).map Sum.inr).law E) (Sum.map Observable.start Observable.start)
    rw [Random.map_law, Law.push_comp, Law.push_comp, Law.push_comp]
    rfl
  step_eq s q := by
    cases q with
    | inl r =>
      change Law.push (Law.push (Law.dirac (s, (Sum.inr default : Observable.Answer B ⊕ Observable.Answer A)))
          fun z => (z.1, Sum.swap z.2))
          (fun a => ((Sum.inr a.1.down : Observable.State A ⊕ Observable.State B), a.2)) =
        Law.dirac ((Sum.inr s.down : Observable.State A ⊕ Observable.State B),
          (Sum.inl default : Observable.Answer A ⊕ Observable.Answer B))
      rw [Law.dirac_push, Law.dirac_push]
      rfl
    | inr q =>
      change Law.push (Law.push (Law.push ((Observable.step s.down q).law E)
          fun z => (ULift.up.{wa} z.1, (Sum.inl z.2 : Observable.Answer B ⊕ Observable.Answer A)))
          fun z => (z.1, Sum.swap z.2))
          (fun a => ((Sum.inr a.1.down : Observable.State A ⊕ Observable.State B), a.2)) =
        ((Observable.step s.down q).map fun z =>
          ((Sum.inr z.1 : Observable.State A ⊕ Observable.State B),
            (Sum.inr z.2 : Observable.Answer A ⊕ Observable.Answer B))).law E
      rw [Random.map_law, Law.push_comp, Law.push_comp]
      rfl

/-- A measurement whose release is the left side of a sum, like `into_any`
    in OpenDP. Queries for the right side are answered with a default. -/
def Measurement.inl (m : Measurement D K A) : Measurement D K (A ⊕ B) :=
  { m.toMeasurementProgram.inl with
    private' := fun E x y d g close hg =>
      RosterLeafPrivacy.of_views
        (fun h n => ((m.toMeasurementProgram.inl_refinement E x).view_eq h n).symm)
        (fun h n => ((m.toMeasurementProgram.inl_refinement E y).view_eq h n).symm)
        (RosterLeafPrivacy.inlTurns _ _ (m.private' E x y d g close hg)) }

/-- A measurement whose release is the right side of a sum. -/
def Measurement.inr (m : Measurement D K B) : Measurement D K (A ⊕ B) :=
  { m.toMeasurementProgram.inr with
    private' := fun E x y d g close hg =>
      RosterLeafPrivacy.of_views
        (fun h n => ((m.toMeasurementProgram.inr_refinement E x).view_eq h n).symm)
        (fun h n => ((m.toMeasurementProgram.inr_refinement E y).view_eq h n).symm)
        (RosterLeafPrivacy.relabel _ _ (RosterLeafPrivacy.inlTurns _ _ (m.private' E x y d g close hg))) }

end Lift

end OpenDP.PureCore
