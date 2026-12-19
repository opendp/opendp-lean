module

public import OpenDP.Dynamic.PackedMixed
public import OpenDP.Dynamic.EntropyLaw
public import OpenDP.Dynamic.NativeMutex
import all Init.System.IO
import OpenDP.Probability.Push

@[expose] public section

open scoped ENNReal
open MeasureTheory

namespace OpenDP.Entropy

set_option warningAsError true

/-- A stream observation can be used under integration without putting a
    measurable structure on the observed states or native world tokens.
    Only its fibers need be measurable up to null sets, and almost every
    stream reaches one of a countable collection of fibers. -/
structure DiscreteObservation (observes : Stream → A → Prop) : Prop where
  unique : ∀ ω a b, observes ω a → observes ω b → a = b
  measurable : ∀ a, NullMeasurableSet {ω | observes ω a} iid
  countablyTotal : ∃ s : Set A, s.Countable ∧ ∀ᵐ ω ∂iid, ∃ a ∈ s, observes ω a

/-- Integrate the continuation *inside* the source experiment. It may
    depend on the exact return world, provided its value agrees with the
    continuation on the observed fiber almost surely. No measurable space
    or discrete probability on worlds or handles is used. -/
theorem DiscreteObservation.lintegral (observes : Stream → A → Prop) (obs : DiscreteObservation observes)
    (weight : A → ℝ≥0∞) (continued : Stream → ℝ≥0∞)
    (onFiber : ∀ᵐ ω ∂iid, ∀ a, observes ω a → continued ω = weight a) :
    ∫⁻ ω, continued ω ∂iid = ∑' a, iid {ω | observes ω a} * weight a := by
  classical
  obtain ⟨s,hs,total⟩ := obs.countablyTotal
  let _ : Countable s := hs.to_subtype
  let g (a : s) : Stream → ℝ≥0∞ := Set.indicator {ω | observes ω a.val} (fun _ => weight a.val)
  have eq : continued =ᵐ[iid] fun ω => ∑' a, g a ω := by
    filter_upwards [onFiber,total] with ω contract ⟨a,ha,here⟩
    rw [tsum_eq_single (⟨a,ha⟩ : s)]
    · simpa [g,here] using contract a here
    · intro b ne
      have other : ¬ observes ω b.val := fun hb => ne (Subtype.ext (obs.unique ω b.val a hb here))
      simp [g,other]
  have measurable (a : s) : AEMeasurable (g a) iid := aemeasurable_const.indicator₀ (obs.measurable a.val)
  rw [lintegral_congr_ae eq,lintegral_tsum measurable]
  simp only [g,lintegral_indicator_const₀ (obs.measurable _),mul_comm]
  apply tsum_subtype_eq_of_support_subset (s := s) (f := fun a => weight a * iid {ω | observes ω a})
  intro a nonzero
  by_contra absent
  apply nonzero
  have null : iid {ω | observes ω a} = 0 := by
    have none : ∀ᵐ ω ∂iid, ¬ observes ω a := by
      filter_upwards [total] with ω ⟨b,hb,there⟩
      exact fun here => absent (obs.unique ω a b here there ▸ hb)
    simpa only [ae_iff,not_not] using none
  show weight a * iid {ω | observes ω a} = 0
  rw [null,mul_zero]

/-- Discard zero-mass fibers simultaneously on almost every stream.
    The observation need not have a countable ambient codomain. -/
theorem DiscreteObservation.ae_positive (observes : Stream → A → Prop) (obs : DiscreteObservation observes) :
    ∀ᵐ ω ∂iid, ∀ a, observes ω a → iid {v | observes v a} ≠ 0 := by
  obtain ⟨s,hs,total⟩ := obs.countablyTotal
  let _ : Countable s := hs.to_subtype
  have exclude : ∀ a : s, ∀ᵐ ω ∂iid, observes ω a.val → iid {v | observes v a.val} ≠ 0 := by
    intro a
    by_cases mass : iid {v | observes v a.val} = 0
    · have no : ∀ᵐ ω ∂iid, ¬ observes ω a.val := by simpa only [ae_iff,not_not] using mass
      exact no.mono (fun _ h ha => (h ha).elim)
    · exact Filter.Eventually.of_forall (fun _ _ => mass)
  filter_upwards [total,ae_all_iff.mpr exclude] with ω ⟨a,ha,here⟩ all b other
  rw [obs.unique ω b a other here]
  exact all ⟨a,ha⟩ here

/-- A known projection determines the extra coordinate of a native
    observation, even when the witness producing that coordinate is
    available only almost surely. -/
theorem DiscreteObservation.graph (observes : Stream → A → Prop) (obs : DiscreteObservation observes)
    (f : A → B) (joint : Stream → A × B → Prop)
    (unique : ∀ ω a b, joint ω a → joint ω b → a = b)
    (graph : ∀ᵐ ω ∂iid, ∀ a b, joint ω (a,b) ↔ observes ω a ∧ f a = b) : DiscreteObservation joint := by
  obtain ⟨s,hs,total⟩ := obs.countablyTotal
  let tag (a : A) : A × B := (a,f a)
  refine ⟨unique,?_,⟨tag '' s,hs.image _,?_⟩⟩
  · rintro ⟨a,b⟩
    by_cases he : f a = b
    · apply (obs.measurable a).congr
      exact graph.mono (fun ω g => ((and_iff_left he).symm.trans (g a b).symm))
    · have empty : NullMeasurableSet (∅ : Set Stream) iid := MeasurableSet.empty.nullMeasurableSet
      apply empty.congr
      exact graph.mono (fun ω g => (by simpa [he] using (g a b).symm))
  · filter_upwards [graph,total] with ω g ⟨a,ha,ok⟩
    exact ⟨tag a,⟨a,ha,rfl⟩,(g a (f a)).mpr ⟨ok,rfl⟩⟩

/-- Injectively encode a countable observation, allowing unrelated
    outcomes in the target type to have null fibers. -/
theorem DiscreteObservation.encode (observes : Stream → A → Prop) (obs : DiscreteObservation observes)
    (f : A → B) (inj : Function.Injective f) (encoded : Stream → B → Prop)
    (unique : ∀ ω a b, encoded ω a → encoded ω b → a = b)
    (agrees : ∀ᵐ ω ∂iid, ∀ b, encoded ω b ↔ ∃ a, observes ω a ∧ f a = b) : DiscreteObservation encoded := by
  obtain ⟨s,hs,total⟩ := obs.countablyTotal
  refine ⟨unique,?_,⟨f '' s,hs.image _,?_⟩⟩
  · intro b
    by_cases range : ∃ a, f a = b
    · obtain ⟨a,rfl⟩ := range
      apply (obs.measurable a).congr
      filter_upwards [agrees] with ω h
      exact ⟨fun ha => (h _).mpr ⟨a,ha,rfl⟩,fun hb => by
        obtain ⟨c,hc,eq⟩ := (h _).mp hb
        rwa [inj eq] at hc⟩
    · have empty : NullMeasurableSet (∅ : Set Stream) iid := MeasurableSet.empty.nullMeasurableSet
      apply empty.congr
      filter_upwards [agrees] with ω h
      exact ⟨False.elim,fun hb => by
        obtain ⟨a,_,eq⟩ := (h _).mp hb
        exact range ⟨a,eq⟩⟩
  · filter_upwards [agrees,total] with ω h ⟨a,ha,ok⟩
    exact ⟨f a,⟨a,ha,rfl⟩,(h _).mpr ⟨a,ok,rfl⟩⟩

/-- A deterministic rendering need not be injective. Merge its fibers
    using countable support, not a countability assumption on the ABI type. -/
theorem DiscreteObservation.render (observes : Stream → A → Prop) (obs : DiscreteObservation observes)
    (f : A → B) (rendered : Stream → B → Prop)
    (unique : ∀ ω a b, rendered ω a → rendered ω b → a = b)
    (agrees : ∀ᵐ ω ∂iid, ∀ b, rendered ω b ↔ ∃ a, observes ω a ∧ f a = b) :
    DiscreteObservation rendered ∧
      (fun b => iid {ω | rendered ω b}) = Law.push (fun a => iid {ω | observes ω a}) f := by
  classical
  obtain ⟨s,hs,total⟩ := obs.countablyTotal
  let _ : Countable s := hs.to_subtype
  have measurable b : NullMeasurableSet {ω | rendered ω b} iid := by
    let cell (a : s) := {ω | observes ω a.val ∧ f a.val = b}
    have cells (a : s) : NullMeasurableSet (cell a) iid := by
      by_cases h : f a.val = b
      · simpa [cell,h] using obs.measurable a.val
      · simp [cell,h]
    apply (NullMeasurableSet.iUnion cells).congr
    filter_upwards [agrees,total] with ω eq ⟨a,ha,here⟩
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq,cell]
    constructor
    · rintro ⟨c,hc,hb⟩
      exact (eq b).mpr ⟨c.val,hc,hb⟩
    · intro renderedHere
      obtain ⟨c,hc,hb⟩ := (eq b).mp renderedHere
      exact ⟨⟨a,ha⟩,here,(congrArg f (obs.unique ω a c here hc)).trans hb⟩
  refine ⟨⟨unique,measurable,⟨f '' s,hs.image _,?_⟩⟩,?_⟩
  · filter_upwards [agrees,total] with ω eq ⟨a,ha,here⟩
    exact ⟨f a,⟨a,ha,rfl⟩,(eq _).mpr ⟨a,here,rfl⟩⟩
  · funext b
    let indicator := Set.indicator {ω | rendered ω b} (fun _ => (1 : ℝ≥0∞))
    have integral := DiscreteObservation.lintegral observes obs (fun a => if f a = b then 1 else 0) indicator (by
      filter_upwards [agrees] with ω eq a here
      have iff : rendered ω b ↔ f a = b := by
        rw [eq b]
        exact ⟨fun ⟨c,hc,hb⟩ => (congrArg f (obs.unique ω a c here hc)).trans hb,
          fun h => ⟨a,here,h⟩⟩
      simp [indicator,Set.indicator_apply,iff])
    rw [show (∫⁻ ω, indicator ω ∂iid) = iid {ω | rendered ω b} by
      simp only [indicator,lintegral_indicator_const₀ (measurable b),one_mul]] at integral
    rw [integral]
    unfold Law.push
    congr 1
    funext a
    by_cases h : f a = b <;> simp [h]

/-- Successful finite tapes supply the countable measurable fibers of a
    functional native observation. This retains the a.e. information that
    equality of point masses alone would lose. -/
theorem discreteObservation_of_realizes (p : Sampling.Tape A) (causal : Sampling.Causal p)
    (normalized : ∑' a, Sampling.denote p a = 1) (observes : Stream → A → Prop)
    (unique : ∀ ω a b, observes ω a → observes ω b → a = b)
    (realizes : ∀ᵐ ω ∂iid, ∀ a (t : Sampling.Trace p a), ω ∈ cylinder t.val → observes ω a) :
    DiscreteObservation observes := by
  let _ : Countable (Σ a, Sampling.Trace p a) := (Sampling.successfulEquiv p).injective.countable
  refine ⟨unique,?_,⟨Set.range (fun t : Σ a, Sampling.Trace p a => t.1),Set.countable_range _,?_⟩⟩
  · intro a
    let _ : Countable (Sampling.Trace p a) := Subtype.val_injective.countable
    have cells : MeasurableSet (⋃ t : Sampling.Trace p a, cylinder t.val) :=
      MeasurableSet.iUnion fun _ => measurableSet_prefix _
    apply cells.nullMeasurableSet.congr
    filter_upwards [realizes,ae_trace p causal normalized] with ω hr ⟨b,t,ht⟩
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨ta,hm⟩ => hr a ta hm,
      fun ha => by
        have eq := unique ω a b ha (hr b t ht)
        subst b
        exact ⟨t,ht⟩⟩
  · filter_upwards [realizes,ae_trace p causal normalized] with ω hr ⟨a,t,ht⟩
    exact ⟨a,⟨⟨a,t⟩,rfl⟩,hr a t ht⟩

/-- A certified native release has observable fibers before any
    finalization or projection of its world. -/
theorem runRelease_discrete {r : OpenDP.Dynamic.Release A} {p : Compact.Sampler A}
    (refines : OpenDP.Dynamic.Release.Refines r p) (normalized : p.Normalized) (s : Session)
    (source : ∀ᵐ ω ∂iid, Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω)) :
    DiscreteObservation (fun ω a => ∃ u, OpenDP.Dynamic.runRelease r (s.before ω) = .ok a u) := by
  apply discreteObservation_of_realizes p.logical p.logical_causal normalized
  · rintro ω a b ⟨u,first⟩ ⟨v,second⟩
    rw [first] at second
    cases second
    rfl
  · filter_upwards [source] with ω h a t ht
    obtain ⟨d,u,_,call,_,_,_⟩ := refines.follows _ _ _ h.2.1 0 0 (Compact.cursor []) (s.after ω)
      ⟨le_rfl,by simp⟩ h.2.2 a t ht
    exact ⟨u,by rw [OpenDP.Dynamic.runRelease_open r _ _ _ h.1,call]⟩

theorem runRelease_discreteWithin {r : OpenDP.Dynamic.Release A} {p : Compact.Sampler A} {cap : Nat}
    (follows : FollowsWithin r p.logical cap) (normalized : p.Normalized) (s : Session)
    (source : s.OpensFor p.logical cap) :
    DiscreteObservation (fun ω a => ∃ u, OpenDP.Dynamic.runRelease r (s.before ω) = .ok a u) := by
  apply discreteObservation_of_realizes p.logical p.logical_causal normalized
  · rintro ω a b ⟨u,first⟩ ⟨v,second⟩
    rw [first] at second
    cases second
    rfl
  · filter_upwards [source,OpenDP.Dynamic.release_realizesWithin follows s source] with ω h hr a t ht
    obtain ⟨d,u,call⟩ := hr a t ht
    exact ⟨u,by rw [OpenDP.Dynamic.runRelease_open r _ _ _ h.1,call]⟩

/-- A functional observation that realizes successful finite traces has
    their exact law. The observation can hide native handles while the
    execution witness retains them. No conditioning on success is used. -/
theorem law_of_realizes (p : Sampling.Tape A) (causal : Sampling.Causal p)
    (normalized : ∑' a, Sampling.denote p a = 1) (observes : Stream → A → Prop)
    (unique : ∀ ω a b, observes ω a → observes ω b → a = b)
    (realizes : ∀ᵐ ω ∂iid, ∀ a (t : Sampling.Trace p a), ω ∈ cylinder t.val → observes ω a) :
    (∀ᵐ ω ∂iid, ∃ a, observes ω a) ∧ ∀ a, iid {ω | observes ω a} = Sampling.denote p a := by
  have existsTrace := ae_trace p causal normalized
  refine ⟨?_,?_⟩
  · filter_upwards [realizes,existsTrace] with ω hr ⟨a,t,ht⟩
    exact ⟨a,hr a t ht⟩
  · intro a
    have he : {ω | observes ω a} =ᵐ[iid] ⋃ t : Sampling.Trace p a, cylinder (t.val ++ []) := by
      filter_upwards [realizes,existsTrace] with ω hr ⟨b,t,ht⟩
      rw [Set.mem_iUnion]
      constructor
      · intro ha
        have eq := unique ω a b ha (hr b t ht)
        subst b
        exact ⟨t,by simpa only [List.append_nil] using ht⟩
      · rintro ⟨ta,hta⟩
        exact hr a ta (by simpa only [List.append_nil] using hta)
    rw [measure_congr he,trace_suffix p causal a []]
    simp [Sampling.weight]

end OpenDP.Entropy

namespace OpenDP.Compact.Sampler

set_option warningAsError true

/-- Normalization of the startup traversal is inherited occurrence by
    occurrence; no joint normalization premise is needed from the caller. -/
theorem traverse_normalized (p : I → Sampler A) (ids : List I)
    (normalized : ∀ i ∈ ids, (p i).Normalized) : (traverse p ids).Normalized := by
  induction ids with
  | nil =>
    unfold Normalized
    rw [traverse_nil]
    exact pure_normalized _
  | cons i ids ih =>
    unfold Normalized
    rw [traverse_cons]
    exact map_normalized _ _ (pair_normalized _ _ (normalized i List.mem_cons_self)
      (ih (fun j hj => normalized j (List.mem_cons_of_mem _ hj))))

end OpenDP.Compact.Sampler

namespace OpenDP

set_option warningAsError true

/-- Reconstruct the abstract startup registry from observations aligned
    with the public roster. This function never inspects a host handle. -/
def rosterStartupSlots {child : I → Protocol X Q A}
    (slot : ∀ i, Option A → (child i).State) : List I → List (Option A) → List ((i : I) × (child i).State)
  | i::ids, b::bs => ⟨i,slot i b⟩ :: rosterStartupSlots slot ids bs
  | _, _ => []

/-- The visible native traversal supplies the entire abstract joint
    startup law when each abstract initial state is determined by the
    corresponding visible result. This applies to fixed-state live
    allocations and to ordinary releases that keep their original draw. -/
theorem rosterStartupLaw_of_traverse (child : I → Protocol X Q A) (x : X)
    (read : I → Option Q) (p : I → Compact.Sampler (Option A))
    (slot : ∀ i, Option A → (child i).State) (ids : List I)
    (localLaw : ∀ i ∈ ids, rosterStartupLeaf child x read i = Law.push (p i).law (fun b => (slot i b,b))) :
    rosterStartupLaw child x read ids = Law.push (Compact.Sampler.traverse p ids).law
      (fun bs => (bs,rosterStartupSlots slot ids bs)) := by
  induction ids with
  | nil =>
    rw [rosterStartupLaw,Compact.Sampler.traverse_nil]
    classical
    have pureLaw : (Compact.Sampler.pure ([] : List (Option A))).law = Law.dirac [] := by
      funext a
      simp [Compact.Sampler.law_pure,Law.dirac]
    rw [pureLaw,Law.dirac_push]
    rfl
  | cons i ids ih =>
    rw [rosterStartupLaw,localLaw i List.mem_cons_self,ih (fun k hk => localLaw k (List.mem_cons_of_mem _ hk)),
      Compact.Sampler.traverse_cons,Compact.Sampler.map_law_push,Compact.Sampler.pair_law_product,Law.push_comp,Law.push_bind]
    have prod (u : Law (Option A)) (v : Law (List (Option A))) : u.product v =
        u.bind (fun b => v.push (fun bs => (b,bs))) := by
      classical
      funext pair
      obtain ⟨b,bs⟩ := pair
      unfold Law.product Law.bind
      rw [tsum_eq_single b]
      · congr 1
        unfold Law.push
        dsimp only
        rw [tsum_eq_single bs]
        · simp
        · intro as ne
          exact ite_eq_right (fun h => ne (congrArg Prod.snd h))
      · intro a ne
        have zero : v.push (fun cs => (a,cs)) (b,bs) = 0 := by
          simp [Law.push,ne]
        exact (congrArg (u a * ·) zero).trans (mul_zero _)
    rw [prod,Law.push_bind_right]
    apply congrArg (Law.bind (p i).law)
    funext b
    simp only [Function.comp_def,Law.push_comp]
    rfl

/-- A fixed initial state and no public read is the constant native
    allocation observation. -/
theorem rosterStartupLeaf_constant (child : I → Protocol X Q A) (x : X)
    (read : I → Option Q) (i : I) (s : (child i).State)
    (hr : read i = none) (hi : (child i).init x = Law.dirac s) :
    rosterStartupLeaf child x read i = Law.push (Compact.Sampler.pure (none : Option A)).law (fun b => (s,b)) := by
  rw [rosterStartupLeaf,hr,hi,Law.dirac_push]
  classical
  have eq : (Compact.Sampler.pure (none : Option A)).law = Law.dirac none := by
    funext a
    simp [Compact.Sampler.law_pure,Law.dirac]
  rw [eq,Law.dirac_push]

/-- The read in an ordinary position returns the original reveal state,
    so the native one-shot sampler determines both components. -/
theorem revealProtocol_rosterStartupLeaf (Q : Type) (p : X → Compact.Sampler A)
    (prob : ∀ x, Law.IsProbability (p x).law) (child : I → Protocol X Q A) (i : I)
    (eq : child i = revealProtocol Q (fun x => (p x).law) prob)
    (x : X) (read : I → Option Q) (q : Q) (hr : read i = some q)
    (fallback : A) : rosterStartupLeaf child x read i =
      Law.push ((p x).map some).law (fun b => (cast (congrArg Protocol.State eq).symm (b.getD fallback),b)) := by
  rw [rosterStartupLeaf,hr,Compact.Sampler.map_law_push,Law.push_comp]
  have gen (c : Protocol X Q A) (hc : c = revealProtocol Q (fun x => (p x).law) prob) :
      (c.init x).bind (fun t => (c.step x t q).push fun (u,a) => (u,some a)) =
        Law.push (p x).law (fun a => (cast (congrArg Protocol.State hc).symm a,some a)) := by
    subst c
    change (Law.bind (p x).law fun t => (Law.dirac (t,t)).push (fun (u,a) => (u,some a))) = _
    simp only [Law.dirac_push,Law.bind_dirac]
    apply congrArg (Law.push (p x).law)
    funext a
    rfl
  exact gen (child i) eq

/-- The same startup law for a rendered ordinary draw. The native value
    encoding need not be injective or equal the model answer. It is
    enough that the public read agrees on the image of the encoder. -/
theorem revealProtocol_rosterStartupLeaf_encoded (Q : Type) (p : X → Compact.Sampler B)
    (encode : B → Value) (render : B → A) (visible : Value → Option A)
    (shows : ∀ b, visible (encode b) = some (render b))
    (prob : ∀ x, Law.IsProbability ((p x).map render).law) (child : I → Protocol X Q A) (i : I)
    (eq : child i = revealProtocol Q (fun x => ((p x).map render).law) prob)
    (x : X) (read : I → Option Q) (q : Q) (hr : read i = some q)
    (fallback : A) (slot : Option A → (child i).State)
    (state : ∀ b, slot (some (render b)) = cast (congrArg Protocol.State eq).symm (render b)) :
    rosterStartupLeaf child x read i =
      Law.push (((p x).map encode).map visible).law (fun b => (slot b,b)) := by
  rw [revealProtocol_rosterStartupLeaf Q (fun z => (p z).map render) prob child i eq x read q hr fallback]
  simp only [Compact.Sampler.map_law_push,Law.push_comp]
  apply congrArg (Law.push (p x).law)
  funext b
  simp only [Function.comp_apply,shows,state,Option.getD_some]

end OpenDP

namespace OpenDP.Dynamic

set_option warningAsError true

/-- Erasing allocation identities keeps the occurrence positions. -/
def startupPositions (xs : List (Option Value)) : List (Nat × Value) :=
  xs.zipIdx.filterMap fun (a,i) => a.map (i, ·)

theorem rosterInitial_eq_startupPositions (xs : List Value) :
    rosterInitial xs = startupPositions (xs.map rosterVisible) := by
  unfold rosterInitial startupPositions
  have eq (n : Nat) : (xs.map rosterVisible).zipIdx n =
      (xs.zipIdx n).map (fun (a,i) => (rosterVisible a,i)) := by
    induction xs generalizing n with
    | nil => rfl
    | cons a xs ih => rw [List.map_cons,List.zipIdx_cons,List.zipIdx_cons,List.map_cons,ih]
  rw [eq,List.filterMap_map]
  rfl

local instance startupDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance startupMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance startupSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- Ordinary roster accounting uses the actual native map, even when
    the model answer and the packed value have different encodings. The
    verified sampler supplies both the reveal and its common witnesses. -/
theorem MeasurementRefines.encoded_rosterLeafPrivacy {k : SpaceKey} {B A Q : Type}
    {r : k.Meas Value} {m : k.VerifiedMeas B} {encode : B → Value}
    (refines : k.MeasurementRefines r (m.postprocess encode)) (render : B → A)
    (x y : ValidInput m.inputDomain) (d : Metric.Distance k.M) (g : PrivacyGuarantee)
    (mapped : r.map d = .ok g) (near : MetricSpace.close m.inputDomain m.inputMetric x.val y.val d) :
    RosterLeafPrivacy ((m.postprocess render).reveal Q).protocol x y g := by
  have eq : m.map d = g := Except.ok.inj ((refines.map d).symm.trans mapped)
  subst g
  exact (m.postprocess render).reveal_rosterLeafPrivacy Q x y d near

/-- The local startup obligation in a shared entropy session. The frame
    describes the previously returned native results (in reverse order).
    Only `visible` is compared to the sampler; the full native output
    extends the frame and remains available to subsequent routing. -/
def Release.StartupStepBetween (r : Release A) (visible : A → B) (p : Compact.Sampler B)
    (h : IO.FS.Handle) (ω : Entropy.Stream) (atOffset : Nat → Void IO.RealWorld → Prop)
    (before after : List A → Void IO.RealWorld → Prop) : Prop :=
  ∀ past i j c w, Entropy.CursorAt ω i j c → atOffset j w → before past w →
    ∀ b (t : Sampling.Trace p.logical b), Entropy.slice ω i t.val.length = t.val →
    ∃ a d u k, r h c w = .ok (a,d) u ∧ visible a = b ∧ j ≤ k ∧
      Entropy.CursorAt ω (i + t.val.length) k d ∧ atOffset k u ∧ after (a::past) u

abbrev Release.StartupStep (r : Release A) (visible : A → B) (p : Compact.Sampler B)
    (h : IO.FS.Handle) (ω : Entropy.Stream) (atOffset : Nat → Void IO.RealWorld → Prop)
    (frame : List A → Void IO.RealWorld → Prop) : Prop :=
  r.StartupStepBetween visible p h ω atOffset frame frame

/-- Framed startup refinement composes in the exact native order. Both
    the logical cursor and the physical read head advance between leaves;
    the result includes the entire raw roster and its final world frame. -/
private theorem Release.Traverses.startupIndexedBudget {r : I → Release A} {p : I → Compact.Sampler B}
    (visible : A → B) (ids : List I) (h : IO.FS.Handle) (ω : Entropy.Stream)
    (atOffset : Nat → Void IO.RealWorld → Prop) (frame : List I → List A → Void IO.RealWorld → Prop)
    (enough : Nat → Nat → Nat → Prop) (spent : Nat → Nat → Nat → Nat → Prop)
    (headBudget : ∀ i j n m, enough i j (n+m) → enough i j n)
    (tailBudget : ∀ i j n m k, enough i j (n+m) → j ≤ k → spent i j n k → enough (i+n) k m)
    (idle : ∀ i j, spent i j 0 j)
    (combine : ∀ i j n k m l, j ≤ k → spent i j n k → spent (i+n) k m l → spent i j (n+m) l)
    (localStep : ∀ id ∈ ids, ∀ rest past i j c w, Entropy.CursorAt ω i j c → atOffset j w → frame (id::rest) past w →
      ∀ b (t : Sampling.Trace (p id).logical b), Entropy.slice ω i t.val.length = t.val → enough i j t.val.length →
      ∃ a d u k, r id h c w = .ok (a,d) u ∧ visible a = b ∧ j ≤ k ∧
        Entropy.CursorAt ω (i+t.val.length) k d ∧ atOffset k u ∧ frame rest (a::past) u ∧ spent i j t.val.length k)
    (past : List A) (i j : Nat) (c : Compact.Cursor) (w : Void IO.RealWorld)
    (cursor : Entropy.CursorAt ω i j c) (offset : atOffset j w) (before : frame ids past w)
    (bs : List B) (t : Sampling.Trace (Compact.Sampler.traverse p ids).logical bs)
    (tape : Entropy.slice ω i t.val.length = t.val) (budget : enough i j t.val.length) :
    ∃ as d u k, Release.Traverses h (ids.map r) as c w d u ∧ as.map visible = bs ∧ j ≤ k ∧
      Entropy.CursorAt ω (i + t.val.length) k d ∧ atOffset k u ∧ frame [] (as.reverse ++ past) u ∧ spent i j t.val.length k := by
  induction ids generalizing past i j c w bs with
  | nil =>
    have ht := t.property
    unfold Compact.Sampler.logical at ht
    rw [Compact.Sampler.traverse_run_nil] at ht
    change some ([],(Compact.cursor t.val).view) = some (bs,[]) at ht
    rw [Compact.view_cursor] at ht
    obtain ⟨rfl,nil⟩ := Prod.mk.inj (Option.some.inj ht)
    exact ⟨[],c,w,j,.nil,rfl,le_rfl,by simpa [nil] using cursor,offset,before,by simpa [nil] using idle i j⟩
  | cons id ids ih =>
    have logical : (Compact.Sampler.traverse p (id::ids)).logical =
        (Compact.Sampler.map (fun (b,bs) => b::bs)
          (Compact.Sampler.pair (p id) (Compact.Sampler.traverse p ids))).logical := by
      funext tape
      exact congrArg Compact.viewResult (Compact.Sampler.traverse_run_cons p id ids (Compact.cursor tape))
    have ht := (congrFun logical t.val).symm.trans t.property
    simp only [Compact.Sampler.map,Compact.Sampler.pair,Compact.Sampler.logical_bind] at ht
    change (((p id).logical t.val >>= fun (b,rest) =>
        ((Compact.Sampler.traverse p ids).logical rest >>= fun (ys,final) =>
          (Compact.Sampler.pure (b,ys)).logical final)) >>= fun (by',final) =>
            (Compact.Sampler.pure (by'.1::by'.2)).logical final) = some (bs,[]) at ht
    cases head : (p id).logical t.val with
    | none => rw [head] at ht; contradiction
    | some result =>
      obtain ⟨b,rest⟩ := result
      rw [head] at ht
      change (((Compact.Sampler.traverse p ids).logical rest >>= fun (ys,final) =>
          (Compact.Sampler.pure (b,ys)).logical final) >>= fun (by',final) =>
            (Compact.Sampler.pure (by'.1::by'.2)).logical final) = some (bs,[]) at ht
      cases tail : (Compact.Sampler.traverse p ids).logical rest with
      | none => rw [tail] at ht; contradiction
      | some result =>
        obtain ⟨ys,final⟩ := result
        rw [tail] at ht
        have pureTrace {T : Type} (a : T) (s : List Sampling.Byte) :
            (Compact.Sampler.pure a).logical s = some (a,s) := by
          change some (a,(Compact.cursor s).view) = _
          rw [Compact.view_cursor]
        change ((Compact.Sampler.pure (b,ys)).logical final >>= fun (by',s) =>
          (Compact.Sampler.pure (by'.1::by'.2)).logical s) = some (bs,[]) at ht
        rw [pureTrace] at ht
        change (Compact.Sampler.pure (b::ys)).logical final = some (bs,[]) at ht
        rw [pureTrace] at ht
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ht)
        obtain ⟨used,split,first⟩ := (p id).logical_causal _ _ _ head
        let aTrace : Sampling.Trace (p id).logical b := ⟨used,by simpa using first []⟩
        let tailTrace : Sampling.Trace (Compact.Sampler.traverse p ids).logical ys := ⟨rest,tail⟩
        have ts := tape
        rw [split,List.length_append,← Entropy.slice_append] at ts
        obtain ⟨matchHead,matchTail⟩ := List.append_inj ts (by simp)
        rw [split,List.length_append] at budget
        obtain ⟨a,d,u,k,runA,visA,hk,cd,ou,fu,sa⟩ := localStep id List.mem_cons_self ids past i j c w
          cursor offset before b aTrace matchHead (headBudget _ _ _ _ budget)
        obtain ⟨as,e,v,l,runTail,visTail,hl,ce,ov,fv,st⟩ := ih
          (fun id hm => localStep id (List.mem_cons_of_mem _ hm)) (a::past) (i+used.length) k d u cd ou fu
          ys tailTrace matchTail (tailBudget _ _ _ _ _ budget hk sa)
        exact ⟨a::as,e,v,l,.cons runA runTail,by simp [visA,visTail],hk.trans hl,
          by simpa [split,tailTrace,Nat.add_assoc] using ce,ov,by simpa [List.reverse_cons] using fv,
          by simpa [split] using combine i j used.length k rest.length l hk sa st⟩

theorem Release.Traverses.startupIndexed {r : I → Release A} {p : I → Compact.Sampler B}
    (visible : A → B) (ids : List I) (h : IO.FS.Handle) (ω : Entropy.Stream)
    (atOffset : Nat → Void IO.RealWorld → Prop) (frame : List I → List A → Void IO.RealWorld → Prop)
    (localStep : ∀ j ∈ ids, ∀ rest, (r j).StartupStepBetween visible (p j) h ω atOffset (frame (j::rest)) (frame rest))
    (past : List A) (i j : Nat) (c : Compact.Cursor) (w : Void IO.RealWorld)
    (cursor : Entropy.CursorAt ω i j c) (offset : atOffset j w) (before : frame ids past w)
    (bs : List B) (t : Sampling.Trace (Compact.Sampler.traverse p ids).logical bs)
    (tape : Entropy.slice ω i t.val.length = t.val) :
    ∃ as d u k, Release.Traverses h (ids.map r) as c w d u ∧ as.map visible = bs ∧ j ≤ k ∧
      Entropy.CursorAt ω (i + t.val.length) k d ∧ atOffset k u ∧ frame [] (as.reverse ++ past) u := by
  obtain ⟨as,d,u,k,run,vis,hk,hc,hu,f,_⟩ := startupIndexedBudget visible ids h ω atOffset frame
    (fun _ _ _ => True) (fun _ _ _ _ => True) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial) (by
      intro id mem rest past i j c w hc ho hf b t ht _
      obtain ⟨a,d,u,k,run,vis,hk,hc,hu,frame⟩ := localStep id mem rest past i j c w hc ho hf b t ht
      exact ⟨a,d,u,k,run,vis,hk,hc,hu,frame,trivial⟩) past i j c w cursor offset before bs t tape trivial
  exact ⟨as,d,u,k,run,vis,hk,hc,hu,f⟩

/-- A framed leaf startup stays within the shared logical endpoint and
    its final refill allowance. Allocation-only leaves spend zero. -/
def Release.StartupStepWithin (r : Release A) (visible : A → B) (p : Compact.Sampler B)
    (h : IO.FS.Handle) (ω : Entropy.Stream) (atOffset : Nat → Void IO.RealWorld → Prop)
    (before after : List A → Void IO.RealWorld → Prop) (cap limit : Nat) : Prop :=
  ∀ past i j c w, Entropy.CursorAt ω i j c → atOffset j w → before past w →
    ∀ b (t : Sampling.Trace p.logical b), Entropy.slice ω i t.val.length = t.val → Entropy.readHorizon cap (i+t.val.length) j ≤ limit →
    ∃ a d u k, r h c w = .ok (a,d) u ∧ visible a = b ∧ j ≤ k ∧
      Entropy.CursorAt ω (i+t.val.length) k d ∧ atOffset k u ∧ after (a::past) u ∧ k ≤ Entropy.readHorizon cap (i+t.val.length) j

/-- The shared prefix budget survives arbitrary leaf boundaries and
    prefetch, while retaining the actual native outputs and final frame. -/
theorem Release.Traverses.startupIndexedWithin {r : I → Release A} {p : I → Compact.Sampler B}
    (visible : A → B) (ids : List I) (h : IO.FS.Handle) (ω : Entropy.Stream)
    (atOffset : Nat → Void IO.RealWorld → Prop) (frame : List I → List A → Void IO.RealWorld → Prop)
    (cap limit : Nat)
    (localStep : ∀ id ∈ ids, ∀ rest, (r id).StartupStepWithin visible (p id) h ω atOffset
      (frame (id::rest)) (frame rest) cap limit)
    (past : List A) (i j : Nat) (c : Compact.Cursor) (w : Void IO.RealWorld)
    (cursor : Entropy.CursorAt ω i j c) (offset : atOffset j w) (before : frame ids past w)
    (bs : List B) (t : Sampling.Trace (Compact.Sampler.traverse p ids).logical bs)
    (tape : Entropy.slice ω i t.val.length = t.val) (budget : Entropy.readHorizon cap (i+t.val.length) j ≤ limit) :
    ∃ as d u k, Release.Traverses h (ids.map r) as c w d u ∧ as.map visible = bs ∧ j ≤ k ∧
      Entropy.CursorAt ω (i + t.val.length) k d ∧ atOffset k u ∧ frame [] (as.reverse ++ past) u ∧
        k ≤ Entropy.readHorizon cap (i+t.val.length) j := by
  apply startupIndexedBudget visible ids h ω atOffset frame (fun i j n => Entropy.readHorizon cap (i+n) j ≤ limit)
    (fun i j n k => k ≤ Entropy.readHorizon cap (i+n) j) _ _ _ _ localStep past i j c w cursor offset before bs t tape budget
  · intro i j n m h
    exact (Entropy.readHorizon_target_mono cap j (by omega)).trans h
  · intro i j n m k h forward hk
    rw [← Nat.add_assoc] at h
    exact (Entropy.readHorizon_chain (by omega) forward hk).trans h
  · intro i j
    exact Entropy.le_readHorizon ..
  · intro i j n k m l forward hk hl
    rw [← Nat.add_assoc]
    exact hl.trans (Entropy.readHorizon_chain (by omega) forward hk)

theorem Release.Traverses.startup {r : I → Release A} {p : I → Compact.Sampler B}
    (visible : A → B) (ids : List I) (h : IO.FS.Handle) (ω : Entropy.Stream)
    (atOffset : Nat → Void IO.RealWorld → Prop) (frame : List A → Void IO.RealWorld → Prop)
    (localStep : ∀ j ∈ ids, (r j).StartupStep visible (p j) h ω atOffset frame)
    (past : List A) (i j : Nat) (c : Compact.Cursor) (w : Void IO.RealWorld)
    (cursor : Entropy.CursorAt ω i j c) (offset : atOffset j w) (before : frame past w)
    (bs : List B) (t : Sampling.Trace (Compact.Sampler.traverse p ids).logical bs)
    (tape : Entropy.slice ω i t.val.length = t.val) :
    ∃ as d u k, Release.Traverses h (ids.map r) as c w d u ∧ as.map visible = bs ∧ j ≤ k ∧
      Entropy.CursorAt ω (i + t.val.length) k d ∧ atOffset k u ∧ frame (as.reverse ++ past) u :=
  Release.Traverses.startupIndexed visible ids h ω atOffset (fun _ => frame)
    (fun id hi _ => localStep id hi) past i j c w cursor offset before bs t tape

/-- The ordinary leaf keeps its heap frame across the actual successful
    reads inside the finite prefix. -/
theorem Release.startupStepWithin_readFrame {r : Release A} {p : Compact.Sampler A} {cap limit : Nat}
    (follows : Entropy.FollowsWithin r p.logical cap)
    (visible : A → B) (h : IO.FS.Handle) (ω : Entropy.Stream)
    (atOffset : Nat → Void IO.RealWorld → Prop) (before after : List A → Void IO.RealWorld → Prop)
    (reads : Entropy.RefillsWithin h ω atOffset cap limit)
    (framed : ∀ past w, before past w → ∃ P : Void IO.RealWorld → Prop,
      P w ∧ (∀ req v bytes u, h.read req v = .ok bytes u → P v → P u) ∧
        ∀ c a d u, r h c w = .ok (a,d) u → P u → after (a::past) u) :
    r.StartupStepWithin visible (Compact.Sampler.map visible p) h ω atOffset before after cap limit := by
  intro past i j c w cursor offset prior b t trace budget
  obtain ⟨P,start,preserve,finish⟩ := framed past w prior
  obtain ⟨d,u,k,run,hk,within,hc,hu,frame⟩ := (Release.followsWithin_bind follows
    (fun a => Release.followsWithin_pure (visible a) cap))
    h ω _ limit (reads.frame P preserve) i j c w cursor ⟨offset,start⟩ b t trace budget
  change (r >>= fun a => (Pure.pure (visible a) : Release B)) h c w = .ok (b,d) u at run
  rw [releaseBind_apply] at run
  cases raw : r h c w with
  | error err v => rw [raw] at run; contradiction
  | ok val v =>
    obtain ⟨a,e⟩ := val
    rw [raw] at run
    change (Pure.pure (visible a) : Release B) h e v = _ at run
    rw [releasePure_apply] at run
    cases run
    exact ⟨a,d,u,k,rfl,rfl,hk,hc,hu,finish c a d u raw frame,within⟩

/-- An ordinary sampler supplies the entropy part of a startup step.
    The caller supplies only the heap frame for its successful native
    action; the projected law is not an additional assumption. -/
theorem Release.Refines.startupStepBetween_readFrame {r : Release A} {p : Compact.Sampler A}
    (refines : Release.Refines r p) (visible : A → B) (h : IO.FS.Handle) (ω : Entropy.Stream)
    (atOffset : Nat → Void IO.RealWorld → Prop) (before after : List A → Void IO.RealWorld → Prop)
    (reads : Entropy.Reads h ω atOffset)
    (framed : ∀ past w, before past w → ∃ P : Void IO.RealWorld → Prop,
      P w ∧ (∀ req v bytes u, h.read req v = .ok bytes u → P v → P u) ∧
        ∀ c a d u, r h c w = .ok (a,d) u → P u → after (a::past) u) :
    r.StartupStepBetween visible (Compact.Sampler.map visible p) h ω atOffset before after := by
  intro past i j c w cursor offset before b t trace
  obtain ⟨P,prior,preserve,finish⟩ := framed past w before
  obtain ⟨d,u,k,run,hk,hc,hu,frame⟩ := (refines.map visible).follows
    h ω _ (reads.frame P preserve) i j c w cursor ⟨offset,prior⟩ b t trace
  rw [releaseBind_apply] at run
  cases raw : r h c w with
  | error err v => rw [raw] at run; contradiction
  | ok val v =>
    obtain ⟨a,e⟩ := val
    rw [raw] at run
    change (Pure.pure (visible a) : Release B) h e v = _ at run
    rw [releasePure_apply] at run
    cases run
    exact ⟨a,d,u,k,rfl,rfl,hk,hc,hu,finish c a d u raw frame⟩

theorem Release.Refines.startupStepBetween {r : Release A} {p : Compact.Sampler A}
    (refines : Release.Refines r p) (visible : A → B) (h : IO.FS.Handle) (ω : Entropy.Stream)
    (atOffset : Nat → Void IO.RealWorld → Prop) (before after : List A → Void IO.RealWorld → Prop)
    (reads : Entropy.Reads h ω atOffset)
    (framed : ∀ past c w a d u, before past w → r h c w = .ok (a,d) u → after (a::past) u) :
    r.StartupStepBetween visible (Compact.Sampler.map visible p) h ω atOffset before after :=
  refines.startupStepBetween_readFrame visible h ω atOffset before after reads
    (fun past w start => ⟨fun _ => True,trivial,(fun _ _ _ _ _ _ => trivial),
      fun c a d u call _ => framed past c w a d u start call⟩)

theorem Release.Refines.startupStep {r : Release A} {p : Compact.Sampler A}
    (refines : Release.Refines r p) (visible : A → B) (h : IO.FS.Handle) (ω : Entropy.Stream)
    (atOffset : Nat → Void IO.RealWorld → Prop) (frame : List A → Void IO.RealWorld → Prop)
    (reads : Entropy.Reads h ω atOffset)
    (framed : ∀ past c w a d u, frame past w → r h c w = .ok (a,d) u → frame (a::past) u) :
    r.StartupStep visible (Compact.Sampler.map visible p) h ω atOffset frame :=
  refines.startupStepBetween visible h ω atOffset frame frame reads framed

/-- A deterministic handle allocation need not have a deterministic
    native handle. Its observation is constant, so the only local
    obligations are successful allocation and preservation of the
    entropy read head and heap frame. -/
theorem Release.startupStepBetween_constant (r : Release A) (visible : A → B) (b : B)
    (h : IO.FS.Handle) (ω : Entropy.Stream) (atOffset : Nat → Void IO.RealWorld → Prop)
    (before after : List A → Void IO.RealWorld → Prop)
    (allocate : ∀ past j c w, atOffset j w → before past w →
      ∃ a u, r h c w = .ok (a,c) u ∧ visible a = b ∧ atOffset j u ∧ after (a::past) u) :
    r.StartupStepBetween visible (.pure b) h ω atOffset before after := by
  intro past i j c w cursor offset before a t _
  have ht := t.property
  change some (b,(Compact.cursor t.val).view) = some (a,[]) at ht
  rw [Compact.view_cursor] at ht
  obtain ⟨rfl,nil⟩ := Prod.mk.inj (Option.some.inj ht)
  obtain ⟨result,u,run,vis,hu,fr⟩ := allocate past j c w offset before
  exact ⟨result,c,u,j,run,vis,le_rfl,by simpa [nil] using cursor,hu,fr⟩

theorem Release.startupStepWithin_constant (r : Release A) (visible : A → B) (b : B)
    (h : IO.FS.Handle) (ω : Entropy.Stream) (atOffset : Nat → Void IO.RealWorld → Prop)
    (before after : List A → Void IO.RealWorld → Prop) (cap limit : Nat)
    (allocate : ∀ past j c w, atOffset j w → before past w →
      ∃ a u, r h c w = .ok (a,c) u ∧ visible a = b ∧ atOffset j u ∧ after (a::past) u) :
    r.StartupStepWithin visible (.pure b) h ω atOffset before after cap limit := by
  intro past i j c w cursor offset prior a t _ _
  have ht := t.property
  change some (b,(Compact.cursor t.val).view) = some (a,[]) at ht
  rw [Compact.view_cursor] at ht
  obtain ⟨rfl,nil⟩ := Prod.mk.inj (Option.some.inj ht)
  obtain ⟨result,u,run,vis,hu,fr⟩ := allocate past j c w offset prior
  exact ⟨result,c,u,j,run,vis,le_rfl,by simpa [nil] using cursor,hu,fr,Entropy.le_readHorizon ..⟩

/-- Allocation preserves the entropy read offset and extends the frame
    with the queryable bound to the returned mutex. -/
def StartupAllocationBetween (initial : S) (bind : Std.Mutex S → PackedQueryable)
    (atOffset : Nat → Void IO.RealWorld → Prop) (before after : List Value → Void IO.RealWorld → Prop) : Prop :=
  ∀ past j w, atOffset j w → before past w →
    match Std.Mutex.new initial w with
    | .mk cell u => atOffset j u ∧ after (.queryable (bind cell)::past) u

abbrev StartupAllocationFrame (initial : S) (bind : Std.Mutex S → PackedQueryable)
    (atOffset : Nat → Void IO.RealWorld → Prop) (frame : List Value → Void IO.RealWorld → Prop) : Prop :=
  StartupAllocationBetween initial bind atOffset frame frame

/-- Fixed budgets and capped filters share the same cursor-preserving
    startup proof, which retains the queryable bound to the actual mutex. -/
theorem SerialChildRequest.startupStepBetween {o : PackedOdometer} (q : SerialChildRequest o S)
    (x : ValidInput o.input.domain) (h : IO.FS.Handle) (ω : Entropy.Stream)
    (atOffset : Nat → Void IO.RealWorld → Prop) (before after : List Value → Void IO.RealWorld → Prop)
    (visible : Value → Option A) (hide : ∀ k, visible (.queryable k) = none)
    (framed : StartupAllocationBetween q.initial (q.bind x) atOffset before after) :
    ((q.key ▸ q.packed.value : o.input.kind.Meas Value).eval x.val).StartupStepBetween
      visible (.pure none) h ω atOffset before after := by
  apply Release.startupStepBetween_constant
  intro past j c w offset before
  have fr := framed past j w offset before
  rw [q.eval_allocated]
  cases hn : Std.Mutex.new q.initial w with
  | mk cell u =>
    rw [hn] at fr
    exact ⟨.queryable (q.bind x cell),u,rfl,hide _,fr⟩

theorem SerialChildRequest.startupStep {o : PackedOdometer} (q : SerialChildRequest o S)
    (x : ValidInput o.input.domain) (h : IO.FS.Handle) (ω : Entropy.Stream)
    (atOffset : Nat → Void IO.RealWorld → Prop) (frame : List Value → Void IO.RealWorld → Prop)
    (framed : StartupAllocationFrame q.initial (q.bind x) atOffset frame) :
    ((q.key ▸ q.packed.value : o.input.kind.Meas Value).eval x.val).StartupStep
      rosterVisible (.pure none) h ω atOffset frame :=
  q.startupStepBetween x h ω atOffset frame frame rosterVisible (fun _ => rfl) framed

/-- The shared law argument for each native encoding. The backend
    characterizes successful extraction of the raw roster; the projected
    observation forgets the world and only applies `visible` pointwise. -/
private theorem startupLaw_of_trace (ids : List I) (visible : A → B)
    (p : I → Compact.Sampler B) (normLeaf : ∀ i ∈ ids, (p i).Normalized)
    (frame : Entropy.Stream → List I → List A → Void IO.RealWorld → Prop)
    (ok : Entropy.Stream → List A → Void IO.RealWorld → Prop)
    (unique : ∀ ω xs ys u v, ok ω xs u → ok ω ys v → xs = ys)
    (realize : ∀ᵐ ω ∂Entropy.iid, ∀ bs (t : Sampling.Trace (Compact.Sampler.traverse p ids).logical bs),
      ω ∈ Entropy.cylinder t.val → ∃ xs u, ok ω xs u ∧ xs.map visible = bs ∧ frame ω [] xs.reverse u) :
    ((∀ᵐ ω ∂Entropy.iid, ∃ xs u, ok ω xs u ∧ frame ω [] xs.reverse u) ∧
      ∀ bs, Entropy.iid {ω | ∃ xs u, ok ω xs u ∧ xs.map visible = bs} = (Compact.Sampler.traverse p ids).law bs) ∧
    Entropy.DiscreteObservation (fun ω bs => ∃ xs u, ok ω xs u ∧ xs.map visible = bs) := by
  let ps := Compact.Sampler.traverse p ids
  have norm : ps.Normalized := Compact.Sampler.traverse_normalized p _ normLeaf
  let obs (ω : Entropy.Stream) (bs : List B) := ∃ xs u, ok ω xs u ∧ xs.map visible = bs
  have one : ∀ ω a b, obs ω a → obs ω b → a = b := by
    rintro ω a b ⟨xs,u,first,rfl⟩ ⟨ys,z,second,rfl⟩
    rw [unique ω xs ys u z first second]
  have follows : ∀ᵐ ω ∂Entropy.iid, ∀ bs (t : Sampling.Trace ps.logical bs), ω ∈ Entropy.cylinder t.val → obs ω bs :=
    realize.mono (fun ω hr bs t ht => by
      obtain ⟨xs,u,ok',proj,_⟩ := hr bs t ht
      exact ⟨xs,u,ok',proj⟩)
  refine ⟨⟨?_,(Entropy.law_of_realizes ps.logical ps.logical_causal norm obs one follows).2⟩,
    Entropy.discreteObservation_of_realizes ps.logical ps.logical_causal norm obs one follows⟩
  filter_upwards [realize,Entropy.ae_trace ps.logical ps.logical_causal norm] with ω hr ⟨bs,t,ht⟩
  obtain ⟨xs,u,ok',_,fr⟩ := hr bs t ht
  exact ⟨xs,u,ok',fr⟩

private theorem startupLaw (ids : List I) (r : I → Release A) (visible : A → B)
    (p : I → Compact.Sampler B) (normLeaf : ∀ i ∈ ids, (p i).Normalized)
    (s : Entropy.Session) (frame : Entropy.Stream → List I → List A → Void IO.RealWorld → Prop)
    (ok : Entropy.Stream → List A → Void IO.RealWorld → Prop)
    (unique : ∀ ω xs ys u v, ok ω xs u → ok ω ys v → xs = ys)
    (exec : ∀ ω xs c u, Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω) →
      Release.Traverses (s.handle ω) (ids.map r) xs (Compact.cursor []) (s.after ω) c u → ok ω xs u)
    (source : ∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω) ∧
      frame ω ids [] (s.after ω) ∧
      ∀ i ∈ ids, ∀ rest, (r i).StartupStepBetween visible (p i) (s.handle ω) ω (s.atOffset ω)
        (frame ω (i::rest)) (frame ω rest)) :
    ((∀ᵐ ω ∂Entropy.iid, ∃ xs u, ok ω xs u ∧ frame ω [] xs.reverse u) ∧
      ∀ bs, Entropy.iid {ω | ∃ xs u, ok ω xs u ∧ xs.map visible = bs} = (Compact.Sampler.traverse p ids).law bs) ∧
    Entropy.DiscreteObservation (fun ω bs => ∃ xs u, ok ω xs u ∧ xs.map visible = bs) := by
  apply startupLaw_of_trace ids visible p normLeaf frame ok unique
  filter_upwards [source] with ω h bs t ht
  obtain ⟨xs,c,u,_,steps,proj,_,_,_,fr⟩ := Release.Traverses.startupIndexed visible ids
    (s.handle ω) ω (s.atOffset ω) (frame ω) h.2.2 [] 0 0 (Compact.cursor []) (s.after ω)
    ⟨le_rfl,by simp⟩ h.1.2.2 h.2.1 bs t ht
  exact ⟨xs,u,exec ω xs c u h.1 steps,proj,by simpa only [List.append_nil] using fr⟩

/-- The visible projected observation of a successful native flat-list
    startup. The encoder is injective in the returned positional array,
    so a stream cannot give two different projected observations. -/
def PackedMeasurement.ListStartupObservation (r : PackedMeasurement) (v : Value)
    (s : Entropy.Session) (visible : Value → B) (ω : Entropy.Stream) (bs : List B) : Prop :=
  ∃ xs : List Value, ∃ u, ffiMeasureInvoke r v (s.before ω) = .ok (.list xs.toArray) u ∧
    xs.map visible = bs

/-- The distribution of the visible startup is exactly the traversal law,
    and almost every stream returns the full, unprojected roster with its
    final frame intact. The result is about the unchanged exported
    invocation, not a separately simulated allocation. -/
theorem PackedMeasurement.listStartup_indexedObservation (key : SpaceKey)
    (head : I) (tail : List I) (leaf : I → {p : PackedMeasurement // p.input = key})
    (r : PackedMeasurement)
    (made : PackedMeasurement.compose ((head::tail).map (Subtype.val ∘ leaf)) = .ok r)
    (x : Domain.Carrier key.D) (v : Value) (visible : Value → B)
    (p : I → Compact.Sampler B)
    (normLeaf : ∀ i ∈ head::tail, (p i).Normalized)
    (s : Entropy.Session) (frame : Entropy.Stream → List I → List Value → Void IO.RealWorld → Prop)
    (decoded : ∀ eq : r.input = key,
      r.inputSpace.readMember v = .ok (show Domain.Carrier r.input.D from eq.symm ▸ x))
    (source : ∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω) ∧
      frame ω (head::tail) [] (s.after ω) ∧
      ∀ i ∈ head::tail, ∀ rest,
        (((leaf i).property ▸ (leaf i).val.value : key.Meas Value).eval x).StartupStepBetween
          visible (p i) (s.handle ω) ω (s.atOffset ω) (frame ω (i::rest)) (frame ω rest)) :
    ((∀ᵐ ω ∂Entropy.iid, ∃ xs : List Value, ∃ u,
      ffiMeasureInvoke r v (s.before ω) = .ok (.list xs.toArray) u ∧ frame ω [] xs.reverse u) ∧
    ∀ bs, Entropy.iid {ω | r.ListStartupObservation v s visible ω bs} =
      (Compact.Sampler.traverse p (head::tail)).law bs) ∧
    Entropy.DiscreteObservation (r.ListStartupObservation v s visible) := by
  obtain ⟨eq,run⟩ := ordered_invoke key (leaf head) (tail.map leaf) r (by simpa using made)
  refine startupLaw (head::tail) (fun i => ((leaf i).property ▸ (leaf i).val.value : key.Meas Value).eval x)
    visible p normLeaf s frame (fun ω xs u => ffiMeasureInvoke r v (s.before ω) = .ok (.list xs.toArray) u)
    ?_ ?_ source
  · intro ω xs ys u z first second
    rw [first] at second
    cases second
    rfl
  · intro ω xs c u opened steps
    refine (run x v _ _ _ u _ (decoded eq) opened.1).mpr ⟨xs,c,?_,rfl⟩
    simpa only [List.map_cons,List.map_map,Function.comp_def] using steps

/-- Native flat startup with a shared finite prefix for each successful
    roster trace. The projected law and returned-world frame are unchanged. -/
theorem PackedMeasurement.listStartup_indexedObservationWithin (key : SpaceKey)
    (head : I) (tail : List I) (leaf : I → {p : PackedMeasurement // p.input = key})
    (r : PackedMeasurement)
    (made : PackedMeasurement.compose ((head::tail).map (Subtype.val ∘ leaf)) = .ok r)
    (x : Domain.Carrier key.D) (v : Value) (visible : Value → B)
    (p : I → Compact.Sampler B) (normLeaf : ∀ i ∈ head::tail, (p i).Normalized)
    (s : Entropy.Session) (frame : Entropy.Stream → List I → List Value → Void IO.RealWorld → Prop)
    (decoded : ∀ eq : r.input = key,
      r.inputSpace.readMember v = .ok (show Domain.Carrier r.input.D from eq.symm ▸ x))
    (cap : Nat)
    (source : ∀ᵐ ω ∂Entropy.iid,
      Entropy.openSource (s.before ω) = .ok (s.handle ω) (s.after ω) ∧
      s.atOffset ω 0 (s.after ω) ∧ frame ω (head::tail) [] (s.after ω) ∧
      ∀ bs (t : Sampling.Trace (Compact.Sampler.traverse p (head::tail)).logical bs), ω ∈ Entropy.cylinder t.val →
        ∀ i ∈ head::tail, ∀ rest,
          (((leaf i).property ▸ (leaf i).val.value : key.Meas Value).eval x).StartupStepWithin
            visible (p i) (s.handle ω) ω (s.atOffset ω) (frame ω (i::rest)) (frame ω rest) cap (Entropy.readHorizon cap t.val.length 0)) :
    ((∀ᵐ ω ∂Entropy.iid, ∃ xs : List Value, ∃ u,
      ffiMeasureInvoke r v (s.before ω) = .ok (.list xs.toArray) u ∧ frame ω [] xs.reverse u) ∧
    ∀ bs, Entropy.iid {ω | r.ListStartupObservation v s visible ω bs} =
      (Compact.Sampler.traverse p (head::tail)).law bs) ∧
    Entropy.DiscreteObservation (r.ListStartupObservation v s visible) := by
  obtain ⟨eq,run⟩ := ordered_invoke key (leaf head) (tail.map leaf) r (by simpa using made)
  apply startupLaw_of_trace (head::tail) visible p normLeaf frame
    (fun ω xs u => ffiMeasureInvoke r v (s.before ω) = .ok (.list xs.toArray) u)
  · intro ω xs ys u z first second
    rw [first] at second
    cases second
    rfl
  · filter_upwards [source] with ω h bs t ht
    obtain ⟨xs,c,u,_,steps,proj,_,_,_,fr,_⟩ := Release.Traverses.startupIndexedWithin visible (head::tail)
      (s.handle ω) ω (s.atOffset ω) (frame ω) cap (Entropy.readHorizon cap t.val.length 0) (h.2.2.2 bs t ht)
      [] 0 0 (Compact.cursor []) (s.after ω) ⟨le_rfl,by simp⟩ h.2.1 h.2.2.1 bs t ht (by simp)
    refine ⟨xs,u,(run x v _ _ _ u _ (decoded eq) h.1).mpr ⟨xs,c,?_,rfl⟩,proj,by simpa using fr⟩
    simpa only [List.map_cons,List.map_map,Function.comp_def] using steps

theorem PackedMeasurement.listStartup_indexedLaw (key : SpaceKey)
    (head : I) (tail : List I) (leaf : I → {p : PackedMeasurement // p.input = key})
    (r : PackedMeasurement)
    (made : PackedMeasurement.compose ((head::tail).map (Subtype.val ∘ leaf)) = .ok r)
    (x : Domain.Carrier key.D) (v : Value) (visible : Value → B)
    (p : I → Compact.Sampler B) (normLeaf : ∀ i ∈ head::tail, (p i).Normalized)
    (s : Entropy.Session) (frame : Entropy.Stream → List I → List Value → Void IO.RealWorld → Prop)
    (decoded : ∀ eq : r.input = key,
      r.inputSpace.readMember v = .ok (show Domain.Carrier r.input.D from eq.symm ▸ x))
    (source : ∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω) ∧
      frame ω (head::tail) [] (s.after ω) ∧
      ∀ i ∈ head::tail, ∀ rest,
        (((leaf i).property ▸ (leaf i).val.value : key.Meas Value).eval x).StartupStepBetween
          visible (p i) (s.handle ω) ω (s.atOffset ω) (frame ω (i::rest)) (frame ω rest)) :
    (∀ᵐ ω ∂Entropy.iid, ∃ xs : List Value, ∃ u,
      ffiMeasureInvoke r v (s.before ω) = .ok (.list xs.toArray) u ∧ frame ω [] xs.reverse u) ∧
    ∀ bs, Entropy.iid {ω | r.ListStartupObservation v s visible ω bs} =
      (Compact.Sampler.traverse p (head::tail)).law bs :=
  (r.listStartup_indexedObservation key head tail leaf made x v visible p normLeaf s frame decoded source).1

theorem PackedMeasurement.listStartup_law (key : SpaceKey)
    (head : I) (tail : List I) (leaf : I → {p : PackedMeasurement // p.input = key})
    (r : PackedMeasurement)
    (made : PackedMeasurement.compose ((head::tail).map (Subtype.val ∘ leaf)) = .ok r)
    (x : Domain.Carrier key.D) (v : Value) (visible : Value → B)
    (p : I → Compact.Sampler B)
    (normLeaf : ∀ i ∈ head::tail, (p i).Normalized)
    (s : Entropy.Session) (frame : Entropy.Stream → List Value → Void IO.RealWorld → Prop)
    (decoded : ∀ eq : r.input = key,
      r.inputSpace.readMember v = .ok (show Domain.Carrier r.input.D from eq.symm ▸ x))
    (source : ∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω) ∧
      frame ω [] (s.after ω) ∧
      ∀ i ∈ head::tail, (((leaf i).property ▸ (leaf i).val.value : key.Meas Value).eval x).StartupStep
        visible (p i) (s.handle ω) ω (s.atOffset ω) (frame ω)) :
    (∀ᵐ ω ∂Entropy.iid, ∃ xs : List Value, ∃ u,
      ffiMeasureInvoke r v (s.before ω) = .ok (.list xs.toArray) u ∧ frame ω xs.reverse u) ∧
    ∀ bs, Entropy.iid {ω | r.ListStartupObservation v s visible ω bs} =
      (Compact.Sampler.traverse p (head::tail)).law bs :=
  listStartup_indexedLaw key head tail leaf r made x v visible p normLeaf s (fun ω _ => frame ω) decoded
    (source.mono fun _ h => ⟨h.1,h.2.1,fun i hi _ => h.2.2 i hi⟩)

/-- Attach the initial abstract state to the native startup observation.
    The heap frame must establish that the projection of the actual raw
    roster is the prescribed initial state. The conclusion keeps the
    visible values and that state in a single law for continuation. -/
theorem PackedMeasurement.listStartup_jointLaw (r : PackedMeasurement) (v : Value)
    (s : Entropy.Session) (visible : Value → B)
    (frame : Entropy.Stream → List Value → Void IO.RealWorld → Prop)
    (p : Law (List B)) (project : List Value → S) (initial : List B → S)
    (run : ∀ᵐ ω ∂Entropy.iid, ∃ xs : List Value, ∃ u,
      ffiMeasureInvoke r v (s.before ω) = .ok (.list xs.toArray) u ∧ frame ω xs.reverse u)
    (law : ∀ bs, Entropy.iid {ω | r.ListStartupObservation v s visible ω bs} = p bs)
    (state : ∀ ω xs u, frame ω xs.reverse u → project xs = initial (xs.map visible)) :
    (fun (bs,b) => Entropy.iid {ω | ∃ xs : List Value, ∃ u,
      ffiMeasureInvoke r v (s.before ω) = .ok (.list xs.toArray) u ∧ xs.map visible = bs ∧ project xs = b}) =
      p.push (fun bs => (bs,initial bs)) := by
  classical
  funext pair
  obtain ⟨bs,b⟩ := pair
  have agree : {ω | ∃ xs : List Value, ∃ u,
      ffiMeasureInvoke r v (s.before ω) = .ok (.list xs.toArray) u ∧ xs.map visible = bs ∧ project xs = b} =ᵐ[Entropy.iid]
      {ω | r.ListStartupObservation v s visible ω bs ∧ initial bs = b} := by
    filter_upwards [run] with ω ⟨xs,u,ok,fr⟩
    have proj (ys : List Value) z (eq : ffiMeasureInvoke r v (s.before ω) = .ok (.list ys.toArray) z) :
        project ys = initial (ys.map visible) := by
      rw [ok] at eq
      cases eq
      exact state ω xs u fr
    constructor
    · rintro ⟨ys,z,eq,rfl,hb⟩
      exact ⟨⟨ys,z,eq,rfl⟩,(proj ys z eq).symm.trans hb⟩
    · rintro ⟨⟨ys,z,eq,rfl⟩,hb⟩
      exact ⟨ys,z,eq,rfl,(proj ys z eq).trans hb⟩
  change Entropy.iid _ = p.push _ (bs,b)
  rw [measure_congr agree]
  unfold Law.push
  rw [tsum_eq_single bs]
  · by_cases h : initial bs = b
    · simpa [h] using law bs
    · simp [h]
  · intro cs h
    apply ite_eq_right
    intro he
    exact h (congrArg Prod.fst he)

/-- A hidden startup witness (for example, the actual live registry)
    need not be recoverable from a returned value. The framed event
    retains that witness, while its projected state must be determined
    by the ordered visible results. -/
theorem PackedMeasurement.listStartup_framedLaw (r : PackedMeasurement) (v : Value)
    (session : Entropy.Session) (visible : Value → B)
    (owns : Entropy.Stream → List Value → Void IO.RealWorld → T → Prop)
    (p : Law (List B)) (project : T → S) (initial : List B → S)
    (run : ∀ᵐ ω ∂Entropy.iid, ∃ xs : List Value, ∃ u t,
      ffiMeasureInvoke r v (session.before ω) = .ok (.list xs.toArray) u ∧ owns ω xs u t)
    (law : ∀ bs, Entropy.iid {ω | r.ListStartupObservation v session visible ω bs} = p bs)
    (state : ∀ ω xs u t, owns ω xs u t → project t = initial (xs.map visible)) :
    (fun (bs,a) => Entropy.iid {ω | ∃ xs : List Value, ∃ u t,
      ffiMeasureInvoke r v (session.before ω) = .ok (.list xs.toArray) u ∧ owns ω xs u t ∧
      xs.map visible = bs ∧ project t = a}) = p.push (fun bs => (bs,initial bs)) := by
  classical
  funext pair
  obtain ⟨bs,a⟩ := pair
  have agree : {ω | ∃ xs : List Value, ∃ u t,
      ffiMeasureInvoke r v (session.before ω) = .ok (.list xs.toArray) u ∧ owns ω xs u t ∧
      xs.map visible = bs ∧ project t = a} =ᵐ[Entropy.iid]
      {ω | r.ListStartupObservation v session visible ω bs ∧ initial bs = a} := by
    filter_upwards [run] with ω ⟨xs,u,t,ok,owned⟩
    constructor
    · rintro ⟨ys,z,t',raw,fr,rfl,h⟩
      exact ⟨⟨ys,z,raw,rfl⟩,(state ω ys z t' fr).symm.trans h⟩
    · rintro ⟨⟨ys,z,raw,obs⟩,h⟩
      rw [ok] at raw
      cases raw
      exact ⟨xs,u,t,ok,owned,obs,(state ω xs u t owned).trans (obs.symm ▸ h)⟩
  change Entropy.iid _ = p.push _ (bs,a)
  rw [measure_congr agree]
  unfold Law.push
  rw [tsum_eq_single bs]
  · by_cases eq : initial bs = a
    · simpa [eq] using law bs
    · simp [eq]
  · intro cs ne
    exact ite_eq_right (fun eq => ne (congrArg Prod.fst eq))

/-- Raw ordered results of either native binary encoding. Retain the
    traversal witness because the binary encoder can combine typed data
    into a single packed value. -/
def binaryStartupReturnedInvoke (invoke : EIO UInt64 Value)
    (s : Entropy.Session) (left right : Release Value) (list : Bool)
    (ω : Entropy.Stream) (xs : List Value) (u : Void IO.RealWorld) : Prop :=
  ∃ a b c, xs = [a,b] ∧ Release.Traverses (s.handle ω) [left,right] xs
    (Compact.cursor []) (s.after ω) c u ∧ invoke (s.before ω) = .ok (binaryResult list a b) u

def PackedMeasurement.BinaryStartupReturned (r : PackedMeasurement) (v : Value)
    (s : Entropy.Session) (left right : Release Value) (list : Bool) :=
  binaryStartupReturnedInvoke (ffiMeasureInvoke r v) s left right list

/-- Pair and two-position list share the same startup law proof. The
    exact invocation equation comes from `binary_invoke`, while uniqueness
    comes from the same native traversal for either encoding. -/
theorem PackedMeasurement.binaryStartup_law (key : SpaceKey) (left right r : PackedMeasurement)
    (hl : left.input = key) (hr : right.input = key) (list : Bool)
    (made : (if list then PackedMeasurement.compose [left,right] else left.pair right) = .ok r)
    (x : Domain.Carrier key.D) (v : Value) (visible : Value → B)
    (p : Bool → Compact.Sampler B) (norm : ∀ i, (p i).Normalized)
    (s : Entropy.Session) (frame : Entropy.Stream → List Value → Void IO.RealWorld → Prop)
    (decoded : ∀ eq : r.input = key,
      r.inputSpace.readMember v = .ok (show Domain.Carrier r.input.D from eq.symm ▸ x))
    (source : ∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω) ∧
      frame ω [] (s.after ω) ∧
      ((hl ▸ left.value : key.Meas Value).eval x).StartupStep visible (p false)
        (s.handle ω) ω (s.atOffset ω) (frame ω) ∧
      ((hr ▸ right.value : key.Meas Value).eval x).StartupStep visible (p true)
        (s.handle ω) ω (s.atOffset ω) (frame ω)) :
    let ok := r.BinaryStartupReturned v s ((hl ▸ left.value : key.Meas Value).eval x)
      ((hr ▸ right.value : key.Meas Value).eval x) list
    (∀ᵐ ω ∂Entropy.iid, ∃ xs u, ok ω xs u ∧ frame ω xs.reverse u) ∧
    ∀ bs, Entropy.iid {ω | ∃ xs u, ok ω xs u ∧ xs.map visible = bs} =
      (Compact.Sampler.traverse p [false,true]).law bs := by
  obtain ⟨eq,run⟩ := binary_invoke left right r key hl hr list made
  let f : Bool → Release Value := fun i => if i then (hr ▸ right.value : key.Meas Value).eval x
    else (hl ▸ left.value : key.Meas Value).eval x
  refine (startupLaw [false,true] f visible p (fun i _ => norm i) s (fun ω _ => frame ω) _ ?_ ?_ ?_).1
  · rintro ω xs ys u z ⟨_,_,c,_,first,_⟩ ⟨_,_,d,_,second,_⟩
    have a := (Release.traverses_iff (s.handle ω) f [false,true] xs _ c _ u).mp first
    have b := (Release.traverses_iff (s.handle ω) f [false,true] ys _ d _ z).mp second
    rw [a] at b
    cases b
    rfl
  · intro ω xs c u opened steps
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp steps.length_eq
    exact ⟨a,b,c,rfl,steps,(run x v _ _ _ u _ (decoded eq) opened.1).mpr ⟨a,b,c,steps,rfl⟩⟩
  · filter_upwards [source] with ω h
    refine ⟨h.1,h.2.1,?_⟩
    intro i _ _
    cases i
    · exact h.2.2.1
    · exact h.2.2.2

/-- The live registry uses the returned roster's positions, including
    placeholders for ordinary releases. Bookkeeping may change, but a
    serial step does not replace the queryable at the position. -/
def LiveRegistry.AlignedRoster {I H : Type} {Slot : I → Type}
    (cs : LiveRegistry H Slot) (xs : List Value) : Prop :=
  cs.length = xs.length ∧ ∀ k, (cs[k]?.bind fun e => e.2.binding.map LiveBinding.queryable) = rosterChild xs k

theorem LiveRegistry.AlignedRoster.nil {I H : Type} {Slot : I → Type} :
    LiveRegistry.AlignedRoster ([] : LiveRegistry H Slot) [] :=
  ⟨rfl,fun _ => rfl⟩

theorem LiveRegistry.AlignedRoster.append {I H : Type} {Slot : I → Type}
    {cs ds : LiveRegistry H Slot} {xs ys : List Value}
    (left : cs.AlignedRoster xs) (right : ds.AlignedRoster ys) :
    LiveRegistry.AlignedRoster (cs ++ ds) (xs ++ ys) := by
  refine ⟨by simp only [List.length_append,left.1,right.1],?_⟩
  intro k
  by_cases hk : k < xs.length
  · have hc : k < cs.length := left.1.symm ▸ hk
    simpa only [rosterChild,List.getElem?_append,ite_eq_left hk,ite_eq_left hc] using left.2 k
  · have hc : ¬ k < cs.length := left.1.symm ▸ hk
    simpa only [rosterChild,List.getElem?_append,ite_eq_right hk,ite_eq_right hc,left.1] using right.2 (k-xs.length)

/-- A single startup occurrence records either the exact allocated
    child or an ordinary value that has no live binding. -/
theorem LiveRegistry.AlignedRoster.singleton {I H : Type} {Slot : I → Type}
    (i : I) (s : Slot i) (binding : Option (LiveBinding H (Slot i))) (a : Value)
    (eq : binding.map LiveBinding.queryable = rosterChild [a] 0) :
    LiveRegistry.AlignedRoster (Slot := Slot) [⟨i,⟨s,binding⟩⟩] [a] := by
  refine ⟨rfl,?_⟩
  intro k
  cases k
  · exact eq
  · rfl

theorem LiveRegistry.AlignedRoster.returned {I H : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {xs : List Value} (aligned : cs.AlignedRoster xs)
    {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) :
    ∃ hk : k < xs.length, xs[k] = .queryable b.queryable := by
  have hk : k < xs.length := by
    rw [← aligned.1]
    exact List.getElem?_eq_some_iff.mp entry |>.1
  have hit := aligned.2 k
  rw [entry] at hit
  change some b.queryable = rosterChild xs k at hit
  refine ⟨hk,?_⟩
  rw [rosterChild,List.getElem?_eq_getElem hk] at hit
  split at hit <;> simp_all

theorem LiveRegistry.AlignedRoster.setSlot {I H : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {xs : List Value} (aligned : cs.AlignedRoster xs)
    {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (t : Slot i) :
    LiveRegistry.AlignedRoster (cs.set k ⟨i,⟨t,some b⟩⟩) xs := by
  have hk : k < cs.length := (List.getElem?_eq_some_iff.mp entry).1
  refine ⟨(List.length_set ..).trans aligned.1,?_⟩
  intro j
  by_cases h : k = j
  · subst j
    simpa only [List.getElem?_set_self hk, Option.bind_some, Option.map_some, entry] using aligned.2 k
  · rw [List.getElem?_set_ne h]
    exact aligned.2 j

/-- Align each raw returned value with the typed slot initialized at
    the corresponding logical occurrence. `slot` reconstructs abstract
    state from the visible component, never from host identity. -/
inductive StartupRoster {I H A : Type} {Slot S : I → Type}
    (visible : Value → Option A) (project : ∀ i, Slot i → S i)
    (slot : ∀ i, Option A → S i) : List I → List Value → LiveRegistry H Slot → Prop where
  | nil : StartupRoster visible project slot [] [] []
  | cons {i ids a xs cs} (t : Slot i) (b : Option (LiveBinding H (Slot i)))
      (bound : b.map LiveBinding.queryable = rosterChild [a] 0)
      (state : project i t = slot i (visible a))
      (tail : StartupRoster visible project slot ids xs cs) :
      StartupRoster visible project slot (i::ids) (a::xs) (⟨i,⟨t,b⟩⟩::cs)

namespace StartupRoster

variable {I H A : Type} {Slot S : I → Type} {visible : Value → Option A}
  {project : ∀ i, Slot i → S i} {slot : ∀ i, Option A → S i}

theorem append {ids js xs ys cs ds} (l : StartupRoster (H := H) visible project slot ids xs cs)
    (r : StartupRoster visible project slot js ys ds) :
    StartupRoster visible project slot (ids++js) (xs++ys) (cs++ds) := by
  induction l with
  | nil => exact r
  | cons t b bound state _ ih => exact .cons t b bound state ih

theorem aligned {ids xs cs} (h : StartupRoster (H := H) visible project slot ids xs cs) : cs.AlignedRoster xs := by
  induction h with
  | nil => exact .nil
  | cons t b bound _ _ ih => exact (LiveRegistry.AlignedRoster.singleton _ t b _ bound).append ih

theorem projected {X Q : Type} {child : I → Protocol X Q A}
    {project : ∀ i, Slot i → (child i).State} {slot : ∀ i, Option A → (child i).State}
    {ids xs cs} (h : StartupRoster (H := H) visible project slot ids xs cs) :
    cs.project project = rosterStartupSlots slot ids (xs.map visible) := by
  induction h with
  | nil => rfl
  | cons t b _ state _ ih =>
    simp only [LiveRegistry.project,List.map_cons,rosterStartupSlots] at ih ⊢
    rw [state,ih]

theorem atWorld_append {cs : LiveRegistry H Slot} {w} (before : cs.atWorld w)
    (i : I) (t : Slot i) (b : Option (LiveBinding H (Slot i)))
    (atState : ∀ a, b = some a → a.mutex.atState t w) :
    (cs ++ [Sigma.mk i (LiveEntry.mk t b)]).atWorld w := by
  cases b with
  | some a => exact LiveRegistry.atWorld_append cs i t a w before (atState a rfl)
  | none =>
    intro e he a ha
    rcases List.mem_append.mp he with he | he
    · exact before e he a ha
    · obtain rfl := List.mem_singleton.mp he
      cases ha

/-- The mode invariant of each raw slot can require the exact returned
    closure and an idle budget slot, beyond positional alignment. -/
def LiveRegistrySlots (good : ∀ i, LiveEntry H (Slot i) → Prop) (cs : LiveRegistry H Slot) : Prop :=
  ∀ e ∈ cs, good e.1 e.2

/-- A prefix owns exactly the slots returned so far. The remaining
    public schedule is an index of the frame, not a runtime ledger. -/
def Frame [DecidableEq H] (visible : Value → Option A) (project : ∀ i, Slot i → S i)
    (slot : ∀ i, Option A → S i) (ids rest : List I) (past : List Value) (w : Void IO.RealWorld)
    (good : ∀ i, LiveEntry H (Slot i) → Prop := fun _ _ => True) : Prop :=
  ∃ done cs, done ++ rest = ids ∧ StartupRoster (H := H) visible project slot done past.reverse cs ∧
    cs.atWorld w ∧ DistinctLiveHandles cs.names ∧ LiveRegistrySlots good cs

theorem Frame.empty [DecidableEq H] (ids : List I) (w : Void IO.RealWorld)
    (good : ∀ i, LiveEntry H (Slot i) → Prop) :
    Frame (H := H) visible project slot ids ids [] w good :=
  ⟨[],[],rfl,.nil,by simp [LiveRegistry.atWorld],by simp [DistinctLiveHandles,LiveRegistry.names],
    by simp [LiveRegistrySlots]⟩

theorem Frame.push [DecidableEq H] {ids rest : List I} {i : I} {past : List Value} {u : Void IO.RealWorld}
    {good : ∀ i, LiveEntry H (Slot i) → Prop} {done cs} (schedule : done ++ i::rest = ids)
    (prior : StartupRoster (H := H) visible project slot done past.reverse cs)
    (old : cs.atWorld u) (valid : DistinctLiveHandles cs.names)
    (a : Value) (t : Slot i) (b : Option (LiveBinding H (Slot i)))
    (bound : b.map LiveBinding.queryable = rosterChild [a] 0) (state : project i t = slot i (visible a))
    (new : ∀ bind, b = some bind → bind.mutex.atState t u)
    (fresh : ∀ bind, b = some bind → ∀ k : Nat, cs.names[k]? ≠ some (some bind.name))
    (earlier : LiveRegistrySlots good cs) (goodSlot : good i ⟨t,b⟩) :
    Frame (H := H) visible project slot ids rest (a::past) u good := by
  refine ⟨done ++ [i],cs ++ [⟨i,⟨t,b⟩⟩],by simpa [List.append_assoc] using schedule,?_,
    atWorld_append old i t b new,?_,?_⟩
  · simpa only [List.reverse_cons] using prior.append (.cons t b bound state .nil)
  · cases b with
    | none => simpa [LiveRegistry.names] using distinctLiveHandles_append_none cs.names valid
    | some bind => simpa [LiveRegistry.names] using distinctLiveHandles_append cs.names valid bind.name (fresh bind rfl)
  · intro e mem
    rcases List.mem_append.mp mem with h | h
    · exact earlier e h
    · obtain rfl := List.mem_singleton.mp h
      exact goodSlot

theorem Frame.finished [DecidableEq H] {ids : List I} {xs : List Value} {w : Void IO.RealWorld}
    {good : ∀ i, LiveEntry H (Slot i) → Prop}
    (f : Frame (H := H) visible project slot ids [] xs.reverse w good) :
    ∃ cs : LiveRegistry H Slot, StartupRoster visible project slot ids xs cs ∧ cs.atWorld w ∧
      DistinctLiveHandles cs.names ∧ LiveRegistrySlots good cs := by
  obtain ⟨done,cs,hs,roster,world,valid,owned⟩ := f
  simp only [List.append_nil] at hs
  exact ⟨cs,by simpa only [List.reverse_reverse,hs] using roster,world,valid,owned⟩

/-- Allocation grows the startup frame with its actual native mutex and
    closure. The primitive preservation and freshness contracts are
    consumed here, independently of which bounded constructor allocated. -/
theorem allocationBetween_owned [DecidableEq H] {ids rest : List I} {i : I} (initial : Slot i)
    (bind : Std.Mutex (Slot i) → PackedQueryable) (atOffset : Nat → Void IO.RealWorld → Prop)
    (hide : ∀ q, visible (.queryable q) = none) (state : project i initial = slot i none)
    (good : ∀ i, LiveEntry H (Slot i) → Prop)
    (alloc : ∀ cs : LiveRegistry H Slot, FramedChildAllocation (Slot i) H cs.names initial
      (fun w => cs.atWorld w ∧ LiveRegistrySlots good cs))
    (preserve : ∀ (cs : LiveRegistry H Slot) n w u cell, LiveRegistrySlots good cs → cs.atWorld w → atOffset n w →
      Std.Mutex.new initial w = .mk cell u → cs.atWorld u ∧ atOffset n u)
    (certify : ∀ (cs : LiveRegistry H Slot) cell, good i ⟨initial,
      some ⟨(alloc cs).name cell,bind cell,cell,(alloc cs).mutex cell⟩⟩ := by intros; trivial) :
    StartupAllocationBetween initial bind atOffset (fun past w => Frame (H := H) visible project slot ids (i::rest) past w good)
      (fun past w => Frame (H := H) visible project slot ids rest past w good) := by
  intro past j w offset before
  obtain ⟨done,cs,schedule,prior,world,valid,owned⟩ := before
  cases hn : Std.Mutex.new initial w with
  | mk cell u =>
    obtain ⟨world',offset'⟩ := preserve cs j w u cell owned world offset hn
    let b : LiveBinding H (Slot i) := ⟨(alloc cs).name cell,bind cell,cell,(alloc cs).mutex cell⟩
    refine ⟨offset',Frame.push schedule prior world' valid (.queryable (bind cell)) initial (some b) rfl
      ((hide _).symm ▸ state) ?_ ?_ owned (certify cs cell)⟩
    · rintro _ ⟨⟩
      exact (alloc cs).initialized w u cell ⟨world,owned⟩ hn
    · rintro _ ⟨⟩
      exact (alloc cs).fresh w u cell ⟨world,owned⟩ hn

/-- An ordinary release adds an unbound slot for its actual draw. The
    frame law refers to the return world of the original release. -/
theorem ordinaryStep [DecidableEq H] {ids rest : List I} {i : I} {r : Release Value}
    {p : Compact.Sampler Value} (refines : Release.Refines r p)
    (h : IO.FS.Handle) (ω : Entropy.Stream) (atOffset : Nat → Void IO.RealWorld → Prop)
    (reads : Entropy.Reads h ω atOffset)
    (init : Value → Slot i) (state : ∀ a, project i (init a) = slot i (visible a))
    (preserve : ∀ (cs : LiveRegistry H Slot) c w a d u, cs.atWorld w → r h c w = .ok (a,d) u →
      cs.atWorld u ∧ rosterChild [a] 0 = none)
    (good : ∀ i, LiveEntry H (Slot i) → Prop := fun _ _ => True)
    (certify : ∀ a, good i ⟨init a,none⟩ := by intros; trivial) :
    r.StartupStepBetween visible (Compact.Sampler.map visible p) h ω atOffset
      (fun past w => Frame (H := H) visible project slot ids (i::rest) past w good)
      (fun past w => Frame (H := H) visible project slot ids rest past w good) := by
  apply refines.startupStepBetween _ _ _ _ _ _ reads
  intro past c w a d u fr ok
  obtain ⟨done,cs,schedule,prior,world,valid,owned⟩ := fr
  obtain ⟨world',ordinary⟩ := preserve cs c w a d u world ok
  exact Frame.push schedule prior world' valid a (init a) none ordinary.symm (state a) (by simp) (by simp) owned (certify a)

/-- For a certified ordinary sampler the backend only frames primitive
    reads. The native return's encoding and absence of a live binding
    follow from the constructor, separately from heap preservation. -/
theorem ordinaryStep_readFrame [DecidableEq H] {ids rest : List I} {i : I} {r : Release Value}
    {p : Compact.Sampler Value} (refines : Release.Refines r p)
    (h : IO.FS.Handle) (ω : Entropy.Stream) (atOffset : Nat → Void IO.RealWorld → Prop)
    (reads : Entropy.Reads h ω atOffset)
    (init : Value → Slot i) (state : ∀ a, project i (init a) = slot i (visible a))
    (ordinary : ∀ c w a d u, r h c w = .ok (a,d) u → rosterChild [a] 0 = none)
    (good : ∀ i, LiveEntry H (Slot i) → Prop)
    (preserve : ∀ (cs : LiveRegistry H Slot), LiveRegistrySlots good cs →
      ∀ req w bytes u, h.read req w = .ok bytes u → cs.atWorld w → cs.atWorld u)
    (certify : ∀ a, good i ⟨init a,none⟩ := by intros; trivial) :
    r.StartupStepBetween visible (Compact.Sampler.map visible p) h ω atOffset
      (fun past w => Frame (H := H) visible project slot ids (i::rest) past w good)
      (fun past w => Frame (H := H) visible project slot ids rest past w good) := by
  apply refines.startupStepBetween_readFrame _ _ _ _ _ _ reads
  rintro past w ⟨done,cs,schedule,prior,world,valid,owned⟩
  refine ⟨cs.atWorld,world,preserve cs owned,fun c a d u call world' => ?_⟩
  exact Frame.push schedule prior world' valid a (init a) none (ordinary c w a d u call).symm
    (state a) (by simp) (by simp) owned (certify a)

theorem ordinaryStepWithin_readFrame [DecidableEq H] {ids rest : List I} {i : I} {r : Release Value}
    {p : Compact.Sampler Value} {cap limit : Nat} (follows : Entropy.FollowsWithin r p.logical cap)
    (h : IO.FS.Handle) (ω : Entropy.Stream) (atOffset : Nat → Void IO.RealWorld → Prop)
    (reads : Entropy.RefillsWithin h ω atOffset cap limit)
    (init : Value → Slot i) (state : ∀ a, project i (init a) = slot i (visible a))
    (ordinary : ∀ c w a d u, r h c w = .ok (a,d) u → rosterChild [a] 0 = none)
    (good : ∀ i, LiveEntry H (Slot i) → Prop)
    (preserve : ∀ (cs : LiveRegistry H Slot), LiveRegistrySlots good cs →
      ∀ req w bytes u, h.read req w = .ok bytes u → cs.atWorld w → cs.atWorld u)
    (certify : ∀ a, good i ⟨init a,none⟩ := by intros; trivial) :
    r.StartupStepWithin visible (p.map visible) h ω atOffset
      (fun past w => Frame (H := H) visible project slot ids (i::rest) past w good)
      (fun past w => Frame (H := H) visible project slot ids rest past w good) cap limit := by
  apply Release.startupStepWithin_readFrame follows _ _ _ _ _ _ reads
  rintro past w ⟨done,cs,schedule,prior,world,valid,owned⟩
  refine ⟨cs.atWorld,world,preserve cs owned,fun c a d u call world' => ?_⟩
  exact Frame.push schedule prior world' valid a (init a) none (ordinary c w a d u call).symm
    (state a) (by simp) (by simp) owned (certify a)

/-- An encoded sampler's complete successful return is in the encoder's
    image, so a non-live encoder discharges the routing premise without
    reasoning about each release or record shape. -/
theorem ordinaryStep_encoded [DecidableEq H] {ids rest : List I} {i : I} {r : Release Value}
    {B : Type} {p : Compact.Sampler B} (encode : B → Value) (refines : Release.Refines r (p.map encode))
    (h : IO.FS.Handle) (ω : Entropy.Stream) (atOffset : Nat → Void IO.RealWorld → Prop)
    (reads : Entropy.Reads h ω atOffset)
    (init : Value → Slot i) (state : ∀ a, project i (init a) = slot i (visible a))
    (ordinary : ∀ b, rosterChild [encode b] 0 = none)
    (good : ∀ i, LiveEntry H (Slot i) → Prop)
    (preserve : ∀ (cs : LiveRegistry H Slot), LiveRegistrySlots good cs →
      ∀ req w bytes u, h.read req w = .ok bytes u → cs.atWorld w → cs.atWorld u)
    (certify : ∀ a, good i ⟨init a,none⟩ := by intros; trivial) :
    r.StartupStepBetween visible ((p.map encode).map visible) h ω atOffset
      (fun past w => Frame (H := H) visible project slot ids (i::rest) past w good)
      (fun past w => Frame (H := H) visible project slot ids rest past w good) := by
  apply ordinaryStep_readFrame refines h ω atOffset reads init state _ good preserve certify
  intro c w a d u done
  obtain ⟨b,rfl⟩ := refines.map_return h c w a d u done
  exact ordinary b

end StartupRoster

/-- The allocation step may use the startup invariant of the earlier
    entries when proving preservation. -/
theorem SerialChildRequest.startupRosterStep_owned {I H X Q A : Type} {Slot : I → Type} [DecidableEq H]
    {child : I → Protocol X Q A} {project : ∀ i, Slot i → (child i).State}
    {slot : ∀ i, Option A → (child i).State} {visible : Value → Option A}
    {ids rest : List I} {i : I} {o : PackedOdometer} (q : SerialChildRequest o (Slot i))
    (x : ValidInput o.input.domain) (h : IO.FS.Handle) (ω : Entropy.Stream)
    (offset : Nat → Void IO.RealWorld → Prop)
    (hide : ∀ v, visible (.queryable v) = none) (state : project i q.initial = slot i none)
    (good : ∀ i, LiveEntry H (Slot i) → Prop)
    (alloc : ∀ cs : LiveRegistry H Slot, FramedChildAllocation (Slot i) H cs.names q.initial
      (fun w => cs.atWorld w ∧ StartupRoster.LiveRegistrySlots good cs))
    (preserve : ∀ (cs : LiveRegistry H Slot) n w u cell, StartupRoster.LiveRegistrySlots good cs → cs.atWorld w → offset n w →
      Std.Mutex.new q.initial w = .mk cell u → cs.atWorld u ∧ offset n u)
    (certify : ∀ (cs : LiveRegistry H Slot) cell, good i ⟨q.initial,
      some ⟨(alloc cs).name cell,q.bind x cell,cell,(alloc cs).mutex cell⟩⟩) :
    ((q.key ▸ q.packed.value : o.input.kind.Meas Value).eval x.val).StartupStepBetween visible (.pure none) h ω offset
      (fun past w => StartupRoster.Frame visible project slot ids (i::rest) past w good)
      (fun past w => StartupRoster.Frame visible project slot ids rest past w good) :=
  q.startupStepBetween x h ω offset _ _ visible hide
    (StartupRoster.allocationBetween_owned q.initial (q.bind x) offset hide state good alloc preserve certify)

theorem SerialChildRequest.startupRosterStepWithin_owned {I H X Q A : Type} {Slot : I → Type} [DecidableEq H]
    {child : I → Protocol X Q A} {project : ∀ i, Slot i → (child i).State}
    {slot : ∀ i, Option A → (child i).State} {visible : Value → Option A}
    {ids rest : List I} {i : I} {o : PackedOdometer} (q : SerialChildRequest o (Slot i))
    (x : ValidInput o.input.domain) (h : IO.FS.Handle) (ω : Entropy.Stream)
    (offset : Nat → Void IO.RealWorld → Prop) (cap limit : Nat)
    (hide : ∀ v, visible (.queryable v) = none) (state : project i q.initial = slot i none)
    (good : ∀ i, LiveEntry H (Slot i) → Prop)
    (alloc : ∀ cs : LiveRegistry H Slot, FramedChildAllocation (Slot i) H cs.names q.initial
      (fun w => cs.atWorld w ∧ StartupRoster.LiveRegistrySlots good cs))
    (preserve : ∀ (cs : LiveRegistry H Slot) n w u cell, StartupRoster.LiveRegistrySlots good cs → cs.atWorld w → offset n w →
      Std.Mutex.new q.initial w = .mk cell u → cs.atWorld u ∧ offset n u)
    (certify : ∀ (cs : LiveRegistry H Slot) cell, good i ⟨q.initial,
      some ⟨(alloc cs).name cell,q.bind x cell,cell,(alloc cs).mutex cell⟩⟩) :
    ((q.key ▸ q.packed.value : o.input.kind.Meas Value).eval x.val).StartupStepWithin visible (.pure none) h ω offset
      (fun past w => StartupRoster.Frame visible project slot ids (i::rest) past w good)
      (fun past w => StartupRoster.Frame visible project slot ids rest past w good) cap limit := by
  apply Release.startupStepWithin_constant
  intro past j c w atJ prior
  have fr := StartupRoster.allocationBetween_owned q.initial (q.bind x) offset hide state good alloc preserve certify
    past j w atJ prior
  rw [q.eval_allocated]
  cases hn : Std.Mutex.new q.initial w with
  | mk cell u =>
    rw [hn] at fr
    exact ⟨.queryable (q.bind x cell),u,rfl,hide _,fr⟩

/-- Compatibility form for a startup backend that preserves any realizing
    registry, independently of its binding invariant. -/
theorem SerialChildRequest.startupRosterStep {I H X Q A : Type} {Slot : I → Type} [DecidableEq H]
    {child : I → Protocol X Q A} {project : ∀ i, Slot i → (child i).State}
    {slot : ∀ i, Option A → (child i).State} {visible : Value → Option A}
    {ids rest : List I} {i : I} {o : PackedOdometer} (q : SerialChildRequest o (Slot i))
    (x : ValidInput o.input.domain) (h : IO.FS.Handle) (ω : Entropy.Stream)
    (offset : Nat → Void IO.RealWorld → Prop)
    (hide : ∀ v, visible (.queryable v) = none) (state : project i q.initial = slot i none)
    (alloc : ∀ cs : LiveRegistry H Slot, FramedChildAllocation (Slot i) H cs.names q.initial cs.atWorld)
    (preserve : ∀ (cs : LiveRegistry H Slot) n w u cell, cs.atWorld w → offset n w →
      Std.Mutex.new q.initial w = .mk cell u → cs.atWorld u ∧ offset n u)
    (good : ∀ i, LiveEntry H (Slot i) → Prop)
    (certify : ∀ (cs : LiveRegistry H Slot) cell, good i ⟨q.initial,
      some ⟨(alloc cs).name cell,q.bind x cell,cell,(alloc cs).mutex cell⟩⟩) :
    ((q.key ▸ q.packed.value : o.input.kind.Meas Value).eval x.val).StartupStepBetween visible (.pure none) h ω offset
      (fun past w => StartupRoster.Frame visible project slot ids (i::rest) past w good)
      (fun past w => StartupRoster.Frame visible project slot ids rest past w good) :=
  q.startupRosterStep_owned x h ω offset hide state good (fun cs => (alloc cs).restrict fun _ h => h.1)
    (fun cs n w u cell _ => preserve cs n w u cell) certify

/-- The startup counterpart to the serial-call backend. It opens one
    stream for the entire invocation. Allocation preserves the same
    read offset even when earlier sampling prefetched bytes. -/
structure LiveRegistry.PrimitiveStartup {I : Type} (H : Type) [DecidableEq H] (Slot : I → Type) where
  session : Entropy.Session
  alloc : ∀ i (initial : Slot i) (cs : LiveRegistry H Slot),
    FramedChildAllocation (Slot i) H cs.names initial cs.atWorld
  source : ∀ᵐ ω ∂Entropy.iid,
    let offset := session.atOffset ω
    Entropy.Opens ω (session.before ω) (session.handle ω) (session.after ω) offset ∧
    (∀ (cs : LiveRegistry H Slot) req w bytes u,
      (session.handle ω).read req w = .ok bytes u → cs.atWorld w → cs.atWorld u) ∧
    (∀ i (initial : Slot i) (cs : LiveRegistry H Slot) n w u cell, cs.atWorld w → offset n w →
      Std.Mutex.new initial w = .mk cell u → cs.atWorld u ∧ offset n u)

/-- Lift native read/allocation frames for individual cells to a startup
    backend for the whole registry. The entropy offset is preserved by
    allocation independently of the mutex state of any carried binding. -/
def LiveRegistry.PrimitiveStartup.ofCellFrames {I H : Type} [DecidableEq H] {Slot : I → Type}
    (session : Entropy.Session)
    (alloc : ∀ i (initial : Slot i) (cs : LiveRegistry H Slot),
      FramedChildAllocation (Slot i) H cs.names initial cs.atWorld)
    (opens : ∀ᵐ ω ∂Entropy.iid,
      Entropy.Opens ω (session.before ω) (session.handle ω) (session.after ω) (session.atOffset ω))
    (readCell : ∀ᵐ ω ∂Entropy.iid,
      ∀ i (b : LiveBinding H (Slot i)) s req w bytes u,
        (session.handle ω).read req w = .ok bytes u → b.mutex.atState s w → b.mutex.atState s u)
    (allocCell : ∀ i (initial : Slot i) j (b : LiveBinding H (Slot j)) s w u cell,
      Std.Mutex.new initial w = .mk cell u → b.mutex.atState s w → b.mutex.atState s u)
    (allocOffset : ∀ᵐ ω ∂Entropy.iid, ∀ i (initial : Slot i) n w u cell,
      Std.Mutex.new initial w = .mk cell u → session.atOffset ω n w → session.atOffset ω n u) :
    LiveRegistry.PrimitiveStartup H Slot where
  session := session
  alloc := alloc
  source := by
    filter_upwards [opens,readCell,allocOffset] with ω hOpen hRead hOffset
    refine ⟨hOpen,?_,?_⟩
    · intro cs req w bytes u call world e mem b binding
      exact hRead e.1 b e.2.slot req w bytes u call (world e mem b binding)
    · intro i initial cs n w u cell world offset call
      exact ⟨fun e mem b binding => allocCell i initial e.1 b e.2.slot w u cell call (world e mem b binding),
        hOffset i initial n w u cell call offset⟩

/-- Build the startup frame directly from `IO.mkRef` and `BaseMutex.new`.
    Neither a whole-mutex allocation frame nor a roster-level frame is a
    premise. The allocated cell's own initialization and freshness are
    supplied by `alloc`, which can be built by `FramedChildAllocation.ofNative`. -/
def LiveRegistry.PrimitiveStartup.ofPrimitiveAllocation {I H : Type} [DecidableEq H] {Slot : I → Type}
    (session : Entropy.Session)
    (alloc : ∀ i (initial : Slot i) (cs : LiveRegistry H Slot),
      FramedChildAllocation (Slot i) H cs.names initial cs.atWorld)
    (opens : ∀ᵐ ω ∂Entropy.iid,
      Entropy.Opens ω (session.before ω) (session.handle ω) (session.after ω) (session.atOffset ω))
    (readCell : ∀ᵐ ω ∂Entropy.iid,
      ∀ i (b : LiveBinding H (Slot i)) s req w bytes u,
        (session.handle ω).read req w = .ok bytes u → b.mutex.atState s w → b.mutex.atState s u)
    (refCell : ∀ i (initial : Slot i) j (b : LiveBinding H (Slot j)) s r w u,
      IO.mkRef initial w = .mk r u → b.mutex.atState s w → b.mutex.atState s u)
    (lockCell : ∀ j (b : LiveBinding H (Slot j)) s l w u,
      Std.BaseMutex.new w = .mk l u → b.mutex.atState s w → b.mutex.atState s u)
    (refOffset : ∀ᵐ ω ∂Entropy.iid, ∀ i (initial : Slot i) n r w u,
      IO.mkRef initial w = .mk r u → session.atOffset ω n w → session.atOffset ω n u)
    (lockOffset : ∀ᵐ ω ∂Entropy.iid, ∀ n l w u,
      Std.BaseMutex.new w = .mk l u → session.atOffset ω n w → session.atOffset ω n u) :
    LiveRegistry.PrimitiveStartup H Slot :=
  ofCellFrames session alloc opens readCell
    (fun i initial j b s _ _ _ call prior => nativeMutexNew_frame initial (b.mutex.atState s)
      (fun h => refCell i initial j b s _ _ _ h) (fun h => lockCell j b s _ _ _ h) call prior)
    (by
      filter_upwards [refOffset,lockOffset] with ω frameRef frameLock
      intro i initial n w u cell call prior
      exact nativeMutexNew_frame initial (session.atOffset ω n)
        (fun h => frameRef i initial n _ _ _ h) (fun h => frameLock n _ _ _ h) call prior)

/-- A startup backend whose allocator chooses names from the actual
    reference returned by the native allocator. -/
abbrev LiveRegistry.ReferenceStartup {I H : Type} [DecidableEq H] {Slot : I → Type}
    (name : (U : Type) → IO.Ref U → H) :=
  {startup : LiveRegistry.PrimitiveStartup H Slot // ∀ i initial cs cell,
    (startup.alloc i initial cs).name cell = nativeMutexRefName name cell}

/-- Construct a named startup backend from primitive allocation. The
    proof-side naming invariant is a consequence of using the allocated
    reference, not a further contract of the runtime. -/
def LiveRegistry.ReferenceStartup.ofPrimitives {I H : Type} [DecidableEq H] {Slot : I → Type}
    (name : (U : Type) → IO.Ref U → H) (session : Entropy.Session)
    (heap : ∀ i (cell : Std.Mutex (Slot i)), NativeMutexPrimitives cell)
    (initialized : ∀ i initial (cs : LiveRegistry H Slot) w v u cell, cs.atWorld w →
      NativeMutexAllocation initial cell w v u → (heap i cell).idle initial u)
    (fresh : ∀ i (initial : Slot i) (cs : LiveRegistry H Slot) {w v ref}, cs.atWorld w →
      IO.mkRef initial w = .mk ref v → ∀ k : Nat, cs.names[k]? ≠ some (some (name (Slot i) ref)))
    (opens : ∀ᵐ ω ∂Entropy.iid,
      Entropy.Opens ω (session.before ω) (session.handle ω) (session.after ω) (session.atOffset ω))
    (readCell : ∀ᵐ ω ∂Entropy.iid, ∀ i (b : LiveBinding H (Slot i)) s req w bytes u,
      (session.handle ω).read req w = .ok bytes u → b.mutex.atState s w → b.mutex.atState s u)
    (refCell : ∀ i (initial : Slot i) j (b : LiveBinding H (Slot j)) s r w u,
      IO.mkRef initial w = .mk r u → b.mutex.atState s w → b.mutex.atState s u)
    (lockCell : ∀ j (b : LiveBinding H (Slot j)) s l w u,
      Std.BaseMutex.new w = .mk l u → b.mutex.atState s w → b.mutex.atState s u)
    (refOffset : ∀ᵐ ω ∂Entropy.iid, ∀ i (initial : Slot i) n r w u,
      IO.mkRef initial w = .mk r u → session.atOffset ω n w → session.atOffset ω n u)
    (lockOffset : ∀ᵐ ω ∂Entropy.iid, ∀ n l w u,
      Std.BaseMutex.new w = .mk l u → session.atOffset ω n w → session.atOffset ω n u) :
    LiveRegistry.ReferenceStartup (Slot := Slot) name :=
  ⟨.ofPrimitiveAllocation session
    (fun i initial cs => .ofReference cs.names initial cs.atWorld name (heap i)
      (initialized i initial cs) (fun h call => fresh i initial cs h call))
    opens readCell refCell lockCell refOffset lockOffset, fun _ _ _ _ => rfl⟩

/-- Effects of successful entropy I/O on the budget heap, independent
    of the byte law and of a particular startup or reservation session. -/
structure NativeEntropyHeap (Slot : I → Type) (view : NativeHeapView) : Prop where
  openMutex : ∀ i (cell : Std.Mutex (Slot i)) s w h u, Entropy.openSource w = .ok h u →
    view.atMutex cell false s w → view.atMutex cell false s u
  readMutex : ∀ i (cell : Std.Mutex (Slot i)) s (h : IO.FS.Handle) req w bytes u,
    h.read req w = .ok bytes u → view.atMutex cell false s w → view.atMutex cell false s u

/-- Startup assumptions for a shared heap view. The allocator and its
    frame are derived from the primitive heap steps. The entropy offset
    is a different observation, so its allocation frames remain here. -/
structure LiveRegistry.HeapStartup {I : Type} (Slot : I → Type) where
  session : Entropy.Session
  source : ∀ᵐ ω ∂Entropy.iid,
    let offset := session.atOffset ω
    Entropy.Opens ω (session.before ω) (session.handle ω) (session.after ω) offset ∧
    (∀ i (initial : Slot i) n r w u, IO.mkRef initial w = .mk r u → offset n w → offset n u) ∧
    (∀ n l w u, Std.BaseMutex.new w = .mk l u → offset n w → offset n u)

/-- Heap startup with a trace-dependent source prefix. Allocation must
    preserve the physical offset, even after an earlier leaf prefetched. -/
structure LiveRegistry.HeapStartupWithin {I A : Type} (Slot : I → Type) (p : Sampling.Tape A) (cap : Nat) where
  session : Entropy.Session
  source : ∀ᵐ ω ∂Entropy.iid,
    let offset := session.atOffset ω
    session.OpensForAt p cap ω ∧
    (∀ i (initial : Slot i) n r w u, IO.mkRef initial w = .mk r u → offset n w → offset n u) ∧
    (∀ n l w u, Std.BaseMutex.new w = .mk l u → offset n w → offset n u)

/-- Startup for a fixed 4096-byte refill needs a source only through the
    logical trace length rounded up to the next whole refill. -/
structure LiveRegistry.HeapStartupRounded4096 {I A : Type} (Slot : I → Type) (p : Sampling.Tape A) where
  session : Entropy.Session
  source : ∀ᵐ ω ∂Entropy.iid,
    let offset := session.atOffset ω
    session.OpensRounded4096At p ω ∧
    (∀ i (initial : Slot i) n r w u, IO.mkRef initial w = .mk r u → offset n w → offset n u) ∧
    (∀ n l w u, Std.BaseMutex.new w = .mk l u → offset n w → offset n u)

/-- The aligned offset invariant survives both allocations because
    neither changes the physical read position. -/
def LiveRegistry.HeapStartupWithin.ofRounded4096 {I A : Type} {Slot : I → Type}
    {p : Sampling.Tape A} (startup : LiveRegistry.HeapStartupRounded4096 Slot p) :
    LiveRegistry.HeapStartupWithin Slot p 4096 where
  session := startup.session.aligned4096
  source := startup.source.mono fun _ ⟨opens,refOffset,lockOffset⟩ =>
    ⟨opens.aligned,
      fun i initial n r w u call hw => ⟨refOffset i initial n r w u call hw.1,hw.2⟩,
      fun n l w u call hw => ⟨lockOffset n l w u call hw.1,hw.2⟩⟩

/-- Lift the visible ABI startup observation and its final frame to the
    joint observation of startup values and projected child states. -/
theorem PackedMeasurement.listStartup_rosterLaw_ofObservation {I H X Q A : Type} {Slot : I → Type} [DecidableEq H]
    (head : I) (tail : List I) (r : PackedMeasurement) (v : Value) (child : I → Protocol X Q A) (input : X)
    (read : I → Option Q) (visible : Value → Option A) (p : I → Compact.Sampler (Option A))
    (project : ∀ i, Slot i → (child i).State) (slot : ∀ i, Option A → (child i).State)
    (localLaw : ∀ i ∈ head::tail, rosterStartupLeaf child input read i = Law.push (p i).law (fun b => (slot i b,b)))
    (session : Entropy.Session) (good : ∀ i, LiveEntry H (Slot i) → Prop)
    (observation : ((∀ᵐ ω ∂Entropy.iid, ∃ xs : List Value, ∃ u,
      ffiMeasureInvoke r v (session.before ω) = .ok (.list xs.toArray) u ∧
        StartupRoster.Frame visible project slot (head::tail) [] xs.reverse u good) ∧
      ∀ bs, Entropy.iid {ω | r.ListStartupObservation v session visible ω bs} =
        (Compact.Sampler.traverse p (head::tail)).law bs) ∧
      Entropy.DiscreteObservation (r.ListStartupObservation v session visible)) :
    let owned := fun xs u (cs : LiveRegistry H Slot) =>
      StartupRoster visible project slot (head::tail) xs cs ∧ cs.atWorld u ∧ DistinctLiveHandles cs.names ∧
        StartupRoster.LiveRegistrySlots good cs
    (∀ᵐ ω ∂Entropy.iid, ∃ xs : List Value, ∃ u cs,
      ffiMeasureInvoke r v (session.before ω) = .ok (.list xs.toArray) u ∧ owned xs u cs) ∧
    let observed := fun ω (z : List (Option A) × List ((i : I) × (child i).State)) =>
      ∃ xs : List Value, ∃ u cs, ffiMeasureInvoke r v (session.before ω) = .ok (.list xs.toArray) u ∧ owned xs u cs ∧
      xs.map visible = z.1 ∧ cs.project project = z.2
    (fun z => Entropy.iid {ω | observed ω z}) = rosterStartupLaw child input read (head::tail) ∧
    Entropy.DiscreteObservation observed := by
  obtain ⟨⟨run,law⟩,discrete⟩ := observation
  dsimp only
  have active : ∀ᵐ ω ∂Entropy.iid, ∃ xs : List Value, ∃ u, ∃ cs : LiveRegistry H Slot,
      ffiMeasureInvoke r v (session.before ω) = .ok (.list xs.toArray) u ∧
      StartupRoster visible project slot (head::tail) xs cs ∧ cs.atWorld u ∧ DistinctLiveHandles cs.names ∧
        StartupRoster.LiveRegistrySlots good cs :=
    run.mono fun _ ⟨xs,u,ok,fr⟩ => by
      obtain ⟨cs,owned⟩ := fr.finished
      exact ⟨xs,u,cs,ok,owned⟩
  refine ⟨active,?_,?_⟩
  · rw [rosterStartupLaw_of_traverse child input read p slot _ localLaw]
    exact r.listStartup_framedLaw v session visible
      (fun _ xs u (cs : LiveRegistry H Slot) =>
        StartupRoster visible project slot (head::tail) xs cs ∧ cs.atWorld u ∧ DistinctLiveHandles cs.names ∧
          StartupRoster.LiveRegistrySlots good cs)
      _ (fun cs => cs.project project) (rosterStartupSlots slot (head::tail)) active law
      (fun _ _ _ _ h => h.1.projected)
  · apply discrete.graph _ (rosterStartupSlots slot (head::tail))
    · rintro ω ⟨a,b⟩ ⟨c,d⟩ ⟨xs,u,cs,first,hcs,rfl,rfl⟩ ⟨ys,z,ds,second,hds,rfl,rfl⟩
      rw [first] at second
      cases second
      rw [hcs.1.projected,hds.1.projected]
    · filter_upwards [active] with ω ⟨xs,u,cs,call,owned⟩ bs ss
      constructor
      · rintro ⟨ys,z,ds,ok,hds,rfl,rfl⟩
        exact ⟨⟨ys,z,ok,rfl⟩,hds.1.projected.symm⟩
      · rintro ⟨⟨ys,z,ok,hbs⟩,hss⟩
        rw [call] at ok
        cases ok
        exact ⟨xs,u,cs,call,owned,hbs,owned.1.projected.trans (hbs ▸ hss)⟩

theorem PackedMeasurement.listStartup_rosterLaw {I H X Q A : Type} {Slot : I → Type} [DecidableEq H]
    (key : SpaceKey) (head : I) (tail : List I) (leaf : I → {p : PackedMeasurement // p.input = key})
    (r : PackedMeasurement) (made : PackedMeasurement.compose ((head::tail).map (Subtype.val ∘ leaf)) = .ok r)
    (x : Domain.Carrier key.D) (v : Value) (child : I → Protocol X Q A) (input : X)
    (read : I → Option Q) (visible : Value → Option A) (p : I → Compact.Sampler (Option A))
    (project : ∀ i, Slot i → (child i).State) (slot : ∀ i, Option A → (child i).State)
    (localLaw : ∀ i ∈ head::tail, rosterStartupLeaf child input read i = Law.push (p i).law (fun b => (slot i b,b)))
    (normLeaf : ∀ i ∈ head::tail, (p i).Normalized) (session : Entropy.Session)
    (decoded : ∀ eq : r.input = key,
      r.inputSpace.readMember v = .ok (show Domain.Carrier r.input.D from eq.symm ▸ x))
    (good : ∀ i, LiveEntry H (Slot i) → Prop)
    (source : ∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (session.before ω) (session.handle ω) (session.after ω)
      (session.atOffset ω) ∧ ∀ i ∈ head::tail, ∀ rest,
        (((leaf i).property ▸ (leaf i).val.value : key.Meas Value).eval x).StartupStepBetween visible
          (p i) (session.handle ω) ω (session.atOffset ω)
          (fun past w => StartupRoster.Frame (H := H) visible project slot (head::tail) (i::rest) past w good)
          (fun past w => StartupRoster.Frame (H := H) visible project slot (head::tail) rest past w good)) :
    let owned := fun xs u (cs : LiveRegistry H Slot) =>
      StartupRoster visible project slot (head::tail) xs cs ∧ cs.atWorld u ∧ DistinctLiveHandles cs.names ∧
        StartupRoster.LiveRegistrySlots good cs
    (∀ᵐ ω ∂Entropy.iid, ∃ xs : List Value, ∃ u cs,
      ffiMeasureInvoke r v (session.before ω) = .ok (.list xs.toArray) u ∧ owned xs u cs) ∧
    let observed := fun ω (z : List (Option A) × List ((i : I) × (child i).State)) =>
      ∃ xs : List Value, ∃ u cs, ffiMeasureInvoke r v (session.before ω) = .ok (.list xs.toArray) u ∧ owned xs u cs ∧
      xs.map visible = z.1 ∧ cs.project project = z.2
    (fun z => Entropy.iid {ω | observed ω z}) = rosterStartupLaw child input read (head::tail) ∧
    Entropy.DiscreteObservation observed :=
  r.listStartup_rosterLaw_ofObservation head tail v child input read visible p project slot localLaw session good
    (r.listStartup_indexedObservation key head tail leaf made x v visible p normLeaf session
      (fun _ rest past w => StartupRoster.Frame (H := H) visible project slot (head::tail) rest past w good) decoded
      (source.mono fun ω h => ⟨h.1,StartupRoster.Frame.empty (head::tail) (session.after ω) good,h.2⟩))

/-- A binary startup uses the original pair/list invocation and retains
    the traversal at its exact return. No decoding of an encoded pair
    is used to recover the children or their registry ownership. -/
theorem PackedMeasurement.binaryStartup_rosterLaw {I H X Q A : Type} {Slot : I → Type} [DecidableEq H]
    (key : SpaceKey) (i j : I) (leaf : I → {p : PackedMeasurement // p.input = key})
    (r : PackedMeasurement) (list : Bool)
    (made : (if list then PackedMeasurement.compose [(leaf i).val,(leaf j).val] else (leaf i).val.pair (leaf j).val) = .ok r)
    (x : Domain.Carrier key.D) (v : Value) (child : I → Protocol X Q A) (input : X)
    (read : I → Option Q) (visible : Value → Option A) (p : I → Compact.Sampler (Option A))
    (project : ∀ i, Slot i → (child i).State) (slot : ∀ i, Option A → (child i).State)
    (localLaw : ∀ k ∈ [i,j], rosterStartupLeaf child input read k = Law.push (p k).law (fun b => (slot k b,b)))
    (normLeaf : ∀ k ∈ [i,j], (p k).Normalized) (session : Entropy.Session)
    (decoded : ∀ eq : r.input = key, r.inputSpace.readMember v = .ok (show Domain.Carrier r.input.D from eq.symm ▸ x))
    (good : ∀ i, LiveEntry H (Slot i) → Prop)
    (source : ∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (session.before ω) (session.handle ω) (session.after ω)
      (session.atOffset ω) ∧ ∀ k ∈ [i,j], ∀ rest,
        (((leaf k).property ▸ (leaf k).val.value : key.Meas Value).eval x).StartupStepBetween visible
          (p k) (session.handle ω) ω (session.atOffset ω)
          (fun past w => StartupRoster.Frame (H := H) visible project slot [i,j] (k::rest) past w good)
          (fun past w => StartupRoster.Frame (H := H) visible project slot [i,j] rest past w good)) :
    let eval k := ((leaf k).property ▸ (leaf k).val.value : key.Meas Value).eval x
    let returned := r.BinaryStartupReturned v session (eval i) (eval j) list
    let owns ω xs (cs : LiveRegistry H Slot) u := returned ω xs u ∧
      StartupRoster visible project slot [i,j] xs cs ∧ cs.atWorld u ∧ DistinctLiveHandles cs.names ∧
        StartupRoster.LiveRegistrySlots good cs
    let obs ω (z : List (Option A) × List ((k : I) × (child k).State)) :=
      ∃ xs u cs, owns ω xs cs u ∧ xs.map visible = z.1 ∧ cs.project project = z.2
    (fun z => Entropy.iid {ω | obs ω z}) = rosterStartupLaw child input read [i,j] ∧
      Entropy.DiscreteObservation obs := by
  let eval k := ((leaf k).property ▸ (leaf k).val.value : key.Meas Value).eval x
  let returned := r.BinaryStartupReturned v session (eval i) (eval j) list
  obtain ⟨eq,invoke⟩ := binary_invoke (leaf i).val (leaf j).val r key (leaf i).property (leaf j).property list made
  have unique ω xs ys u z (first : returned ω xs u) (second : returned ω ys z) : xs = ys ∧ u = z := by
    obtain ⟨_,_,c,_,first,_⟩ := first
    obtain ⟨_,_,d,_,second,_⟩ := second
    have a := (Release.traverses_iff (session.handle ω) eval [i,j] xs _ c _ u).mp first
    have b := (Release.traverses_iff (session.handle ω) eval [i,j] ys _ d _ z).mp second
    rw [a] at b
    cases b
    exact ⟨rfl,rfl⟩
  obtain ⟨⟨total,law⟩,discrete⟩ := startupLaw [i,j] eval visible p normLeaf session
    (fun _ rest past u => StartupRoster.Frame (H := H) visible project slot [i,j] rest past u good) returned
    (fun ω xs ys u z a b => (unique ω xs ys u z a b).1) (by
      intro ω xs c u opened steps
      obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp steps.length_eq
      exact ⟨a,b,c,rfl,steps,(invoke x v _ _ _ u _ (decoded eq) opened.1).mpr ⟨a,b,c,steps,rfl⟩⟩)
    (source.mono fun ω h => ⟨h.1,StartupRoster.Frame.empty [i,j] (session.after ω) good,h.2⟩)
  let observes ω bs := ∃ xs u, returned ω xs u ∧ xs.map visible = bs
  let joint ω (z : List (Option A) × List ((k : I) × (child k).State)) :=
    ∃ xs u, ∃ (cs : LiveRegistry H Slot), (returned ω xs u ∧ StartupRoster visible project slot [i,j] xs cs ∧
      cs.atWorld u ∧ DistinctLiveHandles cs.names ∧ StartupRoster.LiveRegistrySlots good cs) ∧
      xs.map visible = z.1 ∧ cs.project project = z.2
  let initial := rosterStartupSlots slot [i,j]
  have graph : ∀ᵐ ω ∂Entropy.iid, ∀ bs ss, joint ω (bs,ss) ↔ observes ω bs ∧ initial bs = ss := by
    filter_upwards [total] with ω ⟨xs,u,call,frame⟩ bs ss
    constructor
    · rintro ⟨ys,z,ds,h,proj,state⟩
      exact ⟨⟨ys,z,h.1,proj⟩,(proj ▸ h.2.1.projected.symm).trans state⟩
    · rintro ⟨⟨ys,z,ret,proj⟩,state⟩
      obtain ⟨rfl,rfl⟩ := unique ω xs ys u z call ret
      obtain ⟨cs,owned⟩ := frame.finished
      exact ⟨xs,u,cs,⟨call,owned⟩,proj,owned.1.projected.trans (proj ▸ state)⟩
  change (fun z => Entropy.iid {ω | joint ω z}) = _ ∧ Entropy.DiscreteObservation joint
  refine ⟨?_,discrete.graph observes initial joint ?_ graph⟩
  · rw [rosterStartupLaw_of_traverse child input read p slot _ localLaw]
    classical
    funext pair
    obtain ⟨bs,ss⟩ := pair
    rw [show Entropy.iid {ω | joint ω (bs,ss)} = Entropy.iid {ω | observes ω bs ∧ initial bs = ss} from
      measure_congr (graph.mono (fun _ h => h bs ss))]
    unfold Law.push
    rw [tsum_eq_single bs]
    · by_cases same : rosterStartupSlots slot [i,j] bs = ss
      · simpa [observes,initial,same] using law bs
      · simp [initial,same]
    · intro a ne
      exact ite_eq_right (fun eq => ne (congrArg Prod.fst eq))
  · rintro ω ⟨a,b⟩ ⟨c,d⟩ ⟨xs,u,cs,first,rfl,rfl⟩ ⟨ys,z,ds,second,rfl,rfl⟩
    rw [first.2.1.projected,second.2.1.projected,(unique ω xs ys u z first.1 second.1).1]

/-- Changing the selected slot's state preserves every allocated name. -/
theorem LiveRegistry.names_setSlot {I H : Type} {Slot : I → Type}
    (cs : LiveRegistry H Slot) (k : Nat) (i : I) (s t : Slot i) (b : Option (LiveBinding H (Slot i)))
    (entry : cs[k]? = some ⟨i,⟨s,b⟩⟩) : LiveRegistry.names (cs.set k ⟨i,⟨t,b⟩⟩) = cs.names := by
  have hh : cs.names[k]? = some (b.map LiveBinding.name) := by simp [LiveRegistry.names,List.getElem?_map,entry]
  have hk := (List.getElem?_eq_some_iff.mp hh).1
  have eq := (List.getElem?_eq_some_iff.mp hh).2
  simp only [LiveRegistry.names,List.map_set]
  change cs.names.set k (b.map LiveBinding.name) = cs.names
  rw [← eq,List.set_getElem_self hk]

/-- A roster binding's name comes from the actual reference used for its
    budget. Unbound ordinary releases need no reference name. -/
def LiveEntry.RefNamed {H S : Type} (name : (U : Type) → IO.Ref U → H) (e : LiveEntry H S) : Prop :=
  ∀ b, e.binding = some b → b.name = nativeMutexRefName name b.cell

/-- At startup the ownership conjunct is established by the very
    allocation used to bind the returned handle, not by any assumption
    about the analyst's choice of label. -/
theorem SerialChildRequest.startupRosterStep_refNamed {I H X Q A : Type} {Slot : I → Type} [DecidableEq H]
    {child : I → Protocol X Q A} {project : ∀ i, Slot i → (child i).State}
    {slot : ∀ i, Option A → (child i).State} {visible : Value → Option A}
    {ids rest : List I} {i : I} {o : PackedOdometer} (q : SerialChildRequest o (Slot i))
    (x : ValidInput o.input.domain) (h : IO.FS.Handle) (ω : Entropy.Stream)
    (offset : Nat → Void IO.RealWorld → Prop)
    (hide : ∀ v, visible (.queryable v) = none) (state : project i q.initial = slot i none)
    (name : (U : Type) → IO.Ref U → H)
    (alloc : ∀ cs : LiveRegistry H Slot, FramedChildAllocation (Slot i) H cs.names q.initial cs.atWorld)
    (allocatedName : ∀ cs cell, (alloc cs).name cell = nativeMutexRefName name cell)
    (preserve : ∀ (cs : LiveRegistry H Slot) n w u cell, cs.atWorld w → offset n w →
      Std.Mutex.new q.initial w = .mk cell u → cs.atWorld u ∧ offset n u)
    (good : ∀ i, LiveEntry H (Slot i) → Prop)
    (certify : ∀ (cs : LiveRegistry H Slot) cell, good i ⟨q.initial,
      some ⟨(alloc cs).name cell,q.bind x cell,cell,(alloc cs).mutex cell⟩⟩) :
    let owns j e := good j e ∧ e.RefNamed name
    ((q.key ▸ q.packed.value : o.input.kind.Meas Value).eval x.val).StartupStepBetween visible (.pure none) h ω offset
      (fun past w => StartupRoster.Frame visible project slot ids (i::rest) past w owns)
      (fun past w => StartupRoster.Frame visible project slot ids rest past w owns) := by
  dsimp only
  apply q.startupRosterStep x h ω offset hide state alloc preserve
  intro cs cell
  refine ⟨certify cs cell,?_⟩
  intro b bound
  cases Option.some.inj bound
  exact allocatedName cs cell

theorem StartupRoster.LiveRegistrySlots.refNamed {I H : Type} {Slot : I → Type} {cs : LiveRegistry H Slot}
    {name : (U : Type) → IO.Ref U → H} {good : ∀ i, LiveEntry H (Slot i) → Prop}
    (prior : StartupRoster.LiveRegistrySlots (fun i e => good i e ∧ e.RefNamed name) cs) :
    StartupRoster.LiveRegistrySlots (fun _ => LiveEntry.RefNamed name) cs :=
  fun e mem => (prior e mem).2

/-- Once startup uses canonical reference names, distinct names really do
    rule out two roster positions using the same typed budget reference.
    This conclusion is not valid for arbitrary labels. -/
theorem LiveRegistry.distinctRefs {I H : Type} {Slot : I → Type} {cs : LiveRegistry H Slot}
    (name : (U : Type) → IO.Ref U → H)
    (named : StartupRoster.LiveRegistrySlots (fun _ => LiveEntry.RefNamed name) cs)
    (distinct : DistinctLiveHandles cs.names) {k l : Nat} {i j : I} {s : Slot i} {t : Slot j}
    {b : LiveBinding H (Slot i)} {c : LiveBinding H (Slot j)}
    (left : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (right : cs[l]? = some ⟨j,⟨t,some c⟩⟩)
    (different : k ≠ l) : ¬ NativeMutexSameRef b.cell c.cell := by
  intro shared
  have a := named ⟨i,⟨s,some b⟩⟩ (List.mem_of_getElem? left) b rfl
  have d := named ⟨j,⟨t,some c⟩⟩ (List.mem_of_getElem? right) c rfl
  have eq : b.name = c.name := a.trans ((shared.name_eq name).trans d.symm)
  apply different (distinct k l b.name ?_ ?_)
  · simp [LiveRegistry.names,List.getElem?_map,left]
  · simp [LiveRegistry.names,List.getElem?_map,right,eq]

/-- Lift a local call-boundary frame to all the other children of a
    canonically named roster. The other entry is supplied so callers can
    also use its startup invariant. -/
theorem LiveRegistry.callFrames_ofDistinctRefs {I H : Type} {Slot : I → Type} {cs : LiveRegistry H Slot}
    (name : (U : Type) → IO.Ref U → H)
    (named : StartupRoster.LiveRegistrySlots (fun _ => LiveEntry.RefNamed name) cs)
    (distinct : DistinctLiveHandles cs.names) {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    (hit : cs[k]? = some ⟨i,⟨s,some b⟩⟩)
    (frame : ∀ j (c : LiveBinding H (Slot j)) t, (⟨j,⟨t,some c⟩⟩ : (j : I) × LiveEntry H (Slot j)) ∈ cs →
      ¬ NativeMutexSameRef b.cell c.cell → NativeMutexCallFrames b.cell (c.mutex.atState t)) :
    NativeMutexCallFrames b.cell (cs.forget k).atWorld := by
  have other (e : (j : I) × LiveEntry H (Slot j)) (mem : e ∈ cs.forget k)
      (c : LiveBinding H (Slot e.1)) (bound : e.2.binding = some c) :
      NativeMutexCallFrames b.cell (c.mutex.atState e.2.slot) := by
    obtain ⟨l,found⟩ := List.mem_iff_getElem?.mp mem
    rw [LiveRegistry.forget,hit] at found
    have ne : k ≠ l := by
      intro eq
      subst l
      rw [List.getElem?_set_self',hit] at found
      have same := Option.some.inj found
      subst e
      cases bound
    rw [List.getElem?_set_ne ne] at found
    cases e with
    | mk j e =>
      cases e with
      | mk t binding =>
        change LiveBinding H (Slot j) at c
        change binding = some c at bound
        rw [bound] at found
        exact frame j c t (List.mem_of_getElem? found) (cs.distinctRefs name named distinct hit found ne)
  constructor
  · intro A f w u a prior call e mem c bound
    exact (other e mem c bound).snapshot f (prior e mem c bound) call
  · intro A f w u a prior call e mem c bound
    exact (other e mem c bound).transition f (prior e mem c bound) call

/-- A direct submission updates a slot's state, not the reference behind
    its returned handle. Canonical reference naming survives that update. -/
theorem LiveRegistry.refNamed_setSlot {I H : Type} {Slot : I → Type} {cs : LiveRegistry H Slot}
    (name : (U : Type) → IO.Ref U → H)
    (named : StartupRoster.LiveRegistrySlots (fun _ => LiveEntry.RefNamed name) cs)
    {k : Nat} {i : I} {s t : Slot i} {b : Option (LiveBinding H (Slot i))}
    (hit : cs[k]? = some ⟨i,⟨s,b⟩⟩) :
    StartupRoster.LiveRegistrySlots (fun _ => LiveEntry.RefNamed name) (cs.set k ⟨i,⟨t,b⟩⟩) := by
  intro e mem
  rcases List.mem_or_eq_of_mem_set mem with old | changed
  · exact named e old
  · subst e
    exact named ⟨i,⟨s,b⟩⟩ (List.mem_of_getElem? hit)

/-- A position in the model selects the exact returned handle. With reference
    naming, a direct call needs only the primitive two-cell frame law.
    There is no additional native call through a parent dispatcher. -/
theorem LiveRegistry.directCall_frame {I H : Type} {Slot : I → Type} {cs : LiveRegistry H Slot}
    {xs : List Value} (aligned : cs.AlignedRoster xs)
    (name : (U : Type) → IO.Ref U → H)
    (named : StartupRoster.LiveRegistrySlots (fun _ => LiveEntry.RefNamed name) cs)
    (distinct : DistinctLiveHandles cs.names) {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    (hit : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (request : PackedMeasurement)
    (frame : ∀ j (c : LiveBinding H (Slot j)) t, ¬ NativeMutexSameRef b.cell c.cell →
      NativeMutexFrames b.cell (c.mutex.atState t)) :
    rosterCall xs k request = some (EIO.adapt Error.code (b.queryable.submit request)) ∧
      snapshotFrame b.cell (cs.forget k).atWorld ∧ transitionFrame b.cell (cs.forget k).atWorld := by
  obtain ⟨present,returned⟩ := aligned.returned hit
  have built := cs.callFrames_ofDistinctRefs name named distinct hit (fun j c t _ h => (frame j c t h).calls)
  exact ⟨rosterCall_at present returned request,built.snapshot,built.transition⟩

/-- A framed local law can be read directly as an ABI law on the updated
    registry. Frame proofs may be carried through the mutex primitives,
    so callers need not supply a separate law for the ABI result. -/
theorem LiveRegistry.rosterCall_framedLaw {I H : Type} {Slot : I → Type}
    (cs : LiveRegistry H Slot) (xs : List Value) (k : Nat) (i : I) (s : Slot i)
    (b : LiveBinding H (Slot i)) (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (aligned : cs.AlignedRoster xs)
    (p : PackedMeasurement) (before : Entropy.Stream → Void IO.RealWorld) (ambient : Void IO.RealWorld → Prop)
    (read : snapshotFrame b.cell (fun w => (cs.forget k).atWorld w ∧ ambient w))
    (write : transitionFrame b.cell (fun w => (cs.forget k).atWorld w ∧ ambient w)) :
    ∃ native : EIO UInt64 Value, rosterCall xs k p = some native ∧
      (fun ((t,a) : Slot i × Option Value) => Entropy.iid {ω | ∃ u,
        LiveRegistry.atWorld (cs.set k ⟨i,⟨t,some b⟩⟩) u ∧ ambient u ∧ native (before ω) = nativeSubmissionResponse a u}) =
      submissionStepLaw (b.mutex.withFrame _ read write) (b.queryable.submit p) before := by
  obtain ⟨hk,returned⟩ := aligned.returned entry
  refine ⟨_,rosterCall_at hk returned p,?_⟩
  funext pair
  obtain ⟨t,a⟩ := pair
  unfold submissionStepLaw observedSubmissionStepLaw
  simp only [SerialMutex.withFrame,adapt_submission_iff,cs.set_atWorld k i s t b entry, and_assoc]

/-- The local primitive observations needed at one reachable call. The
    tape is fresh conditional on the current history and raw registry;
    `before` is that boundary's input-world experiment. The frame is
    checked at release completion, before the mutex finalizer. -/
structure FramedCallExperiment {S R : Type} {cell : Std.Mutex S} (rt : SerialMutex cell)
    (ambient : Void IO.RealWorld → Prop) (s : S) (next : Option R) (pending : R → S)
    (reserved : Void IO.RealWorld → Void IO.RealWorld) (release : Release Value)
    (ready : Entropy.Session → Entropy.Stream → Prop := fun s ω =>
      Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω)) where
  before : Entropy.Stream → Void IO.RealWorld
  entropy : Entropy.Session
  read : snapshotFrame cell ambient
  write : transitionFrame cell ambient
  entry : ∀ᵐ ω ∂Entropy.iid, rt.atState s (before ω) ∧ ambient (before ω)
  source : ∀ t, next = some t → ∀ᵐ ω ∂Entropy.iid,
    entropy.before ω = reserved (before ω) ∧ ready entropy ω
  frame : ∀ t, next = some t → ∀ᵐ ω ∂Entropy.iid,
    let w := resultWorld (runRelease release (entropy.before ω))
    rt.atState (pending t) w ∧ ambient w

/-- Primitive entry and mutex frame evidence, before the budget
    constructor reserves anything. `anchor` can refer to the exact prior
    return, without imposing a law or measurable space on worlds. -/
structure FramedCallEntry {S : Type} {cell : Std.Mutex S} (rt : SerialMutex cell)
    (ambient : Void IO.RealWorld → Prop) (s : S) (anchor : Entropy.Stream → Void IO.RealWorld → Prop) where
  before : Entropy.Stream → Void IO.RealWorld
  read : snapshotFrame cell ambient
  write : transitionFrame cell ambient
  entry : ∀ᵐ ω ∂Entropy.iid, rt.atState s (before ω) ∧ ambient (before ω) ∧ anchor ω (before ω)

/-- The backend interprets a fresh entropy session opened at the reserved
    snapshot. Every read offset preserves the already reserved slot and
    the ambient frame. No premise mentions evaluating a release. -/
structure ReservedEntropy {S : Type} {cell : Std.Mutex S} (rt : SerialMutex cell)
    (ambient : Void IO.RealWorld → Prop) (before : Entropy.Stream → Void IO.RealWorld)
    (pending : S) where
  session : Entropy.Session
  source : ∀ᵐ ω ∂Entropy.iid, session.before ω = before ω ∧
    Entropy.Opens ω (session.before ω) (session.handle ω) (session.after ω) (session.atOffset ω) ∧
    ∀ n u, session.atOffset ω n u → rt.atState pending u ∧ ambient u

/-- Backend source contract at the input of the actual open. Neither
    reservation, sampling, finalization nor their output laws occur here. -/
structure PrimitiveEntropy {S : Type} {cell : Std.Mutex S} (rt : SerialMutex cell)
    (ambient : Void IO.RealWorld → Prop) (before : Entropy.Stream → Void IO.RealWorld) (pending : S) where
  session : Entropy.Session
  source : ∀ᵐ ω ∂Entropy.iid, session.before ω = before ω ∧
    Entropy.Opens ω (session.before ω) (session.handle ω) (session.after ω) (session.atOffset ω)
  openFrame : ∀ᵐ ω ∂Entropy.iid, ∀ h u, Entropy.openSource (before ω) = .ok h u →
    rt.atState pending (before ω) → ambient (before ω) → rt.atState pending u ∧ ambient u
  readFrame : ∀ᵐ ω ∂Entropy.iid, ∀ req w bytes u, (session.handle ω).read req w = .ok bytes u →
    rt.atState pending w → ambient w → rt.atState pending u ∧ ambient u

/-- Serial backend assumptions shared by all slots of a roster. A
    resume experiment starts from the preceding return, retains its
    live cells, and uses a fresh ideal stream at the next source open.
    The ideal `iid` law is on the stream only. `resume` is proof-side;
    it is not an additional operation in the native ABI. -/
structure LiveRegistry.ReservationEntropy (H : Type) (Slot : I → Type) where
  resume : Void IO.RealWorld → Entropy.Stream → Void IO.RealWorld
  /-- The remaining conditional entropy assumption, at the actual native
      reservation return. It says nothing about any outcome or heap frame. -/
  sessionAfterReserve : ∀ (cs : LiveRegistry H Slot) (k : Nat) (i : I) (s : Slot i) (b : LiveBinding H (Slot i)),
    DistinctLiveHandles cs.names → cs[k]? = some (Sigma.mk i ⟨s,some b⟩) →
    ∀ (w : Void IO.RealWorld), cs.atWorld w → ∀ {T : Type} (commit : Slot i → Slot i × T)
      (before : Entropy.Stream → Void IO.RealWorld),
    (∀ᵐ ω ∂Entropy.iid, ∃ v token, mutexSnapshot b.cell id (resume w ω) = .mk s v ∧
      mutexTransition b.cell commit v = .mk token (before ω)) →
    {session : Entropy.Session // ∀ᵐ ω ∂Entropy.iid, session.before ω = before ω ∧
      Entropy.Opens ω (session.before ω) (session.handle ω) (session.after ω) (session.atOffset ω)}
/-- Compatibility assumptions for registries with arbitrary observers. -/
structure LiveRegistry.PrimitiveEffects (H : Type) (Slot : I → Type)
    extends LiveRegistry.ReservationEntropy H Slot where
  carryCell : ∀ i (b : LiveBinding H (Slot i)) s w, b.mutex.atState s w →
    ∀ᵐ ω ∂Entropy.iid, b.mutex.atState s (resume w ω)
  openCell : ∀ i (b : LiveBinding H (Slot i)) s w h u, Entropy.openSource w = .ok h u →
    b.mutex.atState s w → b.mutex.atState s u
  readCell : ∀ i (b : LiveBinding H (Slot i)) s (h : IO.FS.Handle) req w bytes u,
    h.read req w = .ok bytes u → b.mutex.atState s w → b.mutex.atState s u

/-- A resume need only preserve each individual live cell almost surely.
    Since the roster is finite, the exceptional sets can be combined
    without requiring an all-cells coupling at every world and tape. -/
theorem LiveRegistry.carry_ofMembers {I H : Type} {Slot : I → Type}
    (resume : Void IO.RealWorld → Entropy.Stream → Void IO.RealWorld)
    (cs : LiveRegistry H Slot) (w : Void IO.RealWorld) (prior : cs.atWorld w)
    (carry : ∀ e ∈ cs, ∀ b, e.2.binding = some b → b.mutex.atState e.2.slot w →
      ∀ᵐ ω ∂Entropy.iid, b.mutex.atState e.2.slot (resume w ω)) :
    ∀ᵐ ω ∂Entropy.iid, cs.atWorld (resume w ω) := by
  induction cs with
  | nil => exact Filter.Eventually.of_forall fun _ _ h => nomatch h
  | cons e es ih =>
    have tail := ih (fun a mem b hit => prior a (List.mem_cons_of_mem _ mem) b hit)
      (fun a mem => carry a (List.mem_cons_of_mem _ mem))
    have head : ∀ᵐ ω ∂Entropy.iid, ∀ b, e.2.binding = some b → b.mutex.atState e.2.slot (resume w ω) := by
      cases h : e.2.binding with
      | none => exact Filter.Eventually.of_forall fun _ _ hit => by cases hit
      | some b =>
        exact (carry e (List.mem_cons_self ..) b h (prior _ (List.mem_cons_self ..) b h)).mono
          (fun _ after _ hit => Option.some.inj hit ▸ after)
    filter_upwards [head,tail] with ω head tail
    intro a mem b hit
    rcases List.mem_cons.mp mem with rfl | next
    · exact head b hit
    · exact tail a next b hit

/-- Special case of `carry_ofMembers` for arbitrary binding observers. -/
theorem LiveRegistry.carry_ofCells {I H : Type} {Slot : I → Type}
    (resume : Void IO.RealWorld → Entropy.Stream → Void IO.RealWorld)
    (carry : ∀ i (b : LiveBinding H (Slot i)) s w, b.mutex.atState s w →
      ∀ᵐ ω ∂Entropy.iid, b.mutex.atState s (resume w ω))
    (cs : LiveRegistry H Slot) (w : Void IO.RealWorld) (prior : cs.atWorld w) :
    ∀ᵐ ω ∂Entropy.iid, cs.atWorld (resume w ω) :=
  cs.carry_ofMembers resume w prior (fun e _ b _ => carry e.1 b e.2.slot w)

/-- A call backend can use an invariant established by startup and carried
    by subsequent calls. The default supports explicit whole-frame models;
    `ofDistinctRefs` builds the frame instead of assuming it. -/
structure LiveRegistry.PrimitiveBackend (H : Type) (Slot : I → Type)
    (owns : LiveRegistry H Slot → Prop := fun _ => True) extends LiveRegistry.ReservationEntropy H Slot where
  carry : ∀ cs : LiveRegistry H Slot, owns cs → ∀ w, cs.atWorld w → ∀ᵐ ω ∂Entropy.iid, cs.atWorld (resume w ω)
  openCell : ∀ (cs : LiveRegistry H Slot), owns cs →
    ∀ e ∈ cs, ∀ (b : LiveBinding H (Slot e.1)), e.2.binding = some b →
    ∀ s w h u, Entropy.openSource w = .ok h u → b.mutex.atState s w → b.mutex.atState s u
  readCell : ∀ (cs : LiveRegistry H Slot), owns cs →
    ∀ e ∈ cs, ∀ (b : LiveBinding H (Slot e.1)), e.2.binding = some b →
    ∀ s (h : IO.FS.Handle) req w bytes u, h.read req w = .ok bytes u → b.mutex.atState s w → b.mutex.atState s u
  callFrames : ∀ (cs : LiveRegistry H Slot) k i s (b : LiveBinding H (Slot i)),
    owns cs → DistinctLiveHandles cs.names → cs[k]? = some ⟨i,⟨s,some b⟩⟩ →
    NativeMutexCallFrames b.cell (cs.forget k).atWorld

/-- The native roster backend needs only primitive preservation of one
    other binding. The startup invariant and distinct names establish the
    non-aliasing premise separately for each other budget reference. -/
def LiveRegistry.PrimitiveBackend.ofDistinctRefs {I H : Type} {Slot : I → Type}
    (effects : LiveRegistry.PrimitiveEffects H Slot) (name : (U : Type) → IO.Ref U → H)
    (frame : ∀ i j (b : LiveBinding H (Slot i)) (c : LiveBinding H (Slot j)) t,
      ¬ NativeMutexSameRef b.cell c.cell → NativeMutexFrames b.cell (c.mutex.atState t)) :
    LiveRegistry.PrimitiveBackend H Slot (StartupRoster.LiveRegistrySlots (fun _ => LiveEntry.RefNamed name)) where
  toReservationEntropy := effects.toReservationEntropy
  carry cs _ := LiveRegistry.carry_ofCells effects.resume effects.carryCell cs
  openCell _ _ e _ b _ := effects.openCell e.1 b
  readCell _ _ e _ b _ := effects.readCell e.1 b
  callFrames cs _ i _ b named distinct hit :=
    cs.callFrames_ofDistinctRefs name named distinct hit (fun j c t _ h => (frame i j b c t h).calls)

/-- Bindings allocated using `NativeHeapSteps.mutex` observe precisely
    the shared heap view; this relates a stored proof to the view, not
    the values in any particular world. -/
def LiveEntry.HeapObserved {H S : Type} (view : NativeHeapView) (e : LiveEntry H S) : Prop :=
  ∀ b, e.binding = some b → b.mutex.atState = view.atMutex b.cell false

/-- Allocate with the canonical reference names and the common heap
    model. Freshness is derived from the allocator's primitive absence
    law and the observations of the earlier live references. -/
noncomputable def LiveRegistry.heapAlloc {I : Type} {Slot : I → Type} {view : NativeHeapView}
    (steps : NativeHeapSteps view) (i : I) (initial : Slot i)
    (cs : LiveRegistry (Option (NativeRefName Slot)) Slot)
    (good : ∀ i, LiveEntry (Option (NativeRefName Slot)) (Slot i) → Prop)
    (certified : ∀ j e, good j e → e.RefNamed (NativeRefName.name Slot) ∧ e.HeapObserved view) :
    FramedChildAllocation (Slot i) (Option (NativeRefName Slot)) cs.names initial
      (fun w => cs.atWorld w ∧ StartupRoster.LiveRegistrySlots good cs) :=
  .ofReference cs.names initial _ (NativeRefName.name Slot) steps.mutex
    (fun _ _ _ _ _ path => steps.initialized path) (by
      intro w u ref prior call k clash
      simp only [LiveRegistry.names,List.getElem?_map] at clash
      cases h : cs[k]? with
      | none => simp [h] at clash
      | some e =>
        obtain ⟨j,t,b⟩ := e
        cases b with
        | none => simp [h] at clash
        | some b =>
          have mem := List.mem_of_getElem? h
          have cert := certified j ⟨t,some b⟩ (prior.2 _ mem)
          have named := cert.1 b rfl
          have observed := cert.2 b rfl
          have live : view.atMutex b.cell false t w := observed ▸ prior.1 _ mem b rfl
          have same : b.name = NativeRefName.name Slot (Slot i) ref := by
            simpa only [h,Option.map_some,Option.some.injEq] using clash
          exact steps.refName_fresh call live (same.symm.trans named))

/-- Lift preservation of the heap view to the registry. This only uses
    the observation law of earlier bindings certified by startup. -/
theorem LiveRegistry.atWorld_ofHeapPreserved {I H : Type} {Slot : I → Type} {cs : LiveRegistry H Slot}
    {view : NativeHeapView} {w u : Void IO.RealWorld}
    (coherent : StartupRoster.LiveRegistrySlots (fun _ => LiveEntry.HeapObserved view) cs)
    (prior : cs.atWorld w)
    (preserve : ∀ i (b : LiveBinding H (Slot i)) t, view.atMutex b.cell false t w → view.atMutex b.cell false t u) :
    cs.atWorld u := by
  intro e mem b bound
  have eq := coherent e mem b bound
  rw [eq]
  exact preserve e.1 b e.2.slot (eq ▸ prior e mem b bound)

/-- Startup frames the already allocated children from their shared heap
    invariant and the two actual primitive allocations. No cell frame for
    allocation is an assumption here. -/
theorem LiveRegistry.heapAllocation_frame {I H S : Type} {Slot : I → Type} {cs : LiveRegistry H Slot}
    {view : NativeHeapView} (steps : NativeHeapSteps view)
    (coherent : StartupRoster.LiveRegistrySlots (fun _ => LiveEntry.HeapObserved view) cs)
    {initial : S} {cell : Std.Mutex S} {w u : Void IO.RealWorld}
    (call : Std.Mutex.new initial w = .mk cell u) (prior : cs.atWorld w) : cs.atWorld u :=
  cs.atWorld_ofHeapPreserved coherent prior (fun _ _ _ => steps.allocation_frame call)

/-- Allocate a child in bounded startup using the common heap. Name
    freshness and preservation of prior children are not premises. -/
theorem SerialChildRequest.startupHeapStepWithin {I X Q A : Type} {Slot : I → Type}
    {child : I → Protocol X Q A} {project : ∀ i, Slot i → (child i).State}
    {slot : ∀ i, Option A → (child i).State} {visible : Value → Option A}
    {ids rest : List I} {i : I} {o : PackedOdometer} (q : SerialChildRequest o (Slot i))
    (x : ValidInput o.input.domain) (h : IO.FS.Handle) (ω : Entropy.Stream)
    (offset : Nat → Void IO.RealWorld → Prop) (cap limit : Nat)
    (hide : ∀ v, visible (.queryable v) = none) (state : project i q.initial = slot i none)
    {view : NativeHeapView} (steps : NativeHeapSteps view)
    (good : ∀ i, LiveEntry (Option (NativeRefName Slot)) (Slot i) → Prop)
    (certified : ∀ j e, good j e → e.RefNamed (NativeRefName.name Slot) ∧ e.HeapObserved view)
    (accept : ∀ cell, good i ⟨q.initial,
      some ⟨nativeMutexRefName (NativeRefName.name Slot) cell,q.bind x cell,cell,(steps.mutex cell).serial⟩⟩)
    (refOffset : ∀ n r w u, IO.mkRef q.initial w = .mk r u → offset n w → offset n u)
    (lockOffset : ∀ n l w u, Std.BaseMutex.new w = .mk l u → offset n w → offset n u) :
    ((q.key ▸ q.packed.value : o.input.kind.Meas Value).eval x.val).StartupStepWithin visible (.pure none) h ω offset
      (fun past w => StartupRoster.Frame visible project slot ids (i::rest) past w good)
      (fun past w => StartupRoster.Frame visible project slot ids rest past w good) cap limit := by
  classical
  apply q.startupRosterStepWithin_owned x h ω offset cap limit hide state good
    (fun cs => cs.heapAlloc steps i q.initial good certified) ?_ (fun _ cell => accept cell)
  intro cs n w u cell owned prior atN call
  exact ⟨cs.heapAllocation_frame steps (fun e mem => (certified e.1 e.2 (owned e mem)).2) call prior,
    nativeMutexNew_frame q.initial (offset n) (fun h => refOffset n _ _ _ h)
      (fun h => lockOffset n _ _ _ h) call atN⟩

/-- An ordinary leaf in bounded startup preserves the owned children
    by the same primitive read law used by admitted direct calls. -/
theorem StartupRoster.ordinaryStepWithin_heap {I H X Q A : Type} {Slot : I → Type} [DecidableEq H]
    {child : I → Protocol X Q A} {project : ∀ i, Slot i → (child i).State}
    {slot : ∀ i, Option A → (child i).State} {visible : Value → Option A}
    {ids rest : List I} {i : I} {r : Release Value} {p : Compact.Sampler Value} {cap limit : Nat}
    (follows : Entropy.FollowsWithin r p.logical cap) (h : IO.FS.Handle) (ω : Entropy.Stream)
    (offset : Nat → Void IO.RealWorld → Prop) (reads : Entropy.RefillsWithin h ω offset cap limit)
    (init : Value → Slot i) (state : ∀ a, project i (init a) = slot i (visible a))
    (ordinary : ∀ c w a d u, r h c w = .ok (a,d) u → rosterChild [a] 0 = none)
    {view : NativeHeapView} (io : NativeEntropyHeap Slot view)
    (good : ∀ i, LiveEntry H (Slot i) → Prop)
    (certified : ∀ j e, good j e → e.HeapObserved view)
    (accept : ∀ a, good i ⟨init a,none⟩) :
    r.StartupStepWithin visible (p.map visible) h ω offset
      (fun past w => Frame visible project slot ids (i::rest) past w good)
      (fun past w => Frame visible project slot ids rest past w good) cap limit := by
  apply ordinaryStepWithin_readFrame follows h ω offset reads init state ordinary good ?_ accept
  intro cs owned req w bytes u call prior
  exact cs.atWorld_ofHeapPreserved (fun e mem => certified e.1 e.2 (owned e mem)) prior
    (fun j b t => io.readMutex j b.cell t h req w bytes u call)

/-- Construct the call backend from primitive heap and entropy effects. The
    reference naming and common heap observation are invariants of the
    bindings, and no pair-specific mutex frame is a premise. -/
def LiveRegistry.PrimitiveBackend.ofHeap {I H : Type} {Slot : I → Type}
    (entropy : LiveRegistry.ReservationEntropy H Slot) (name : (U : Type) → IO.Ref U → H)
    {view : NativeHeapView} (steps : NativeHeapSteps view) (io : NativeEntropyHeap Slot view)
    (resumeMutex : ∀ i (cell : Std.Mutex (Slot i)) s w, view.atMutex cell false s w →
      ∀ᵐ ω ∂Entropy.iid, view.atMutex cell false s (entropy.resume w ω)) :
    LiveRegistry.PrimitiveBackend H Slot
      (StartupRoster.LiveRegistrySlots (fun _ e => e.RefNamed name ∧ e.HeapObserved view)) where
  toReservationEntropy := entropy
  carry cs owned w prior := cs.carry_ofMembers entropy.resume w prior (by
    intro e mem b hit
    rw [(owned e mem).2 b hit]
    exact resumeMutex e.1 b.cell e.2.slot w)
  openCell _ owned e mem b hit := by
    rw [(owned e mem).2 b hit]
    exact io.openMutex e.1 b.cell
  readCell _ owned e mem b hit := by
    rw [(owned e mem).2 b hit]
    exact io.readMutex e.1 b.cell
  callFrames cs _ _ _ _ owned distinct hit :=
    cs.callFrames_ofDistinctRefs name (fun e mem => (owned e mem).1) distinct hit (by
      intro j c t mem apart
      rw [(owned ⟨j,⟨t,some c⟩⟩ mem).2 c rfl]
      exact steps.callFrames t apart)

/-- A successful public charge reaches the source through the actual
    snapshot and commit, with no intervening entropy read. This also
    certifies which paths the backend source contract may interpret. -/
theorem SerialMutex.reserve_path {R C : Type} {cell : Std.Mutex (BudgetSlot R)} (rt : SerialMutex cell)
    (charge : R → C → Option R) (cost : C) (s : BudgetSlot R) (idle : s.busy = false) (n : R)
    (grant : charge s.budget cost = some n) (w : Void IO.RealWorld) (state : rt.atState s w) :
    ∃ v token, mutexSnapshot cell id w = .mk s v ∧
      mutexTransition cell (fun slot => commitBudgetSlot slot s.generation n) v =
        .mk token (reserveBudgetQuery cell charge cost w).state := by
  obtain ⟨v,read,_⟩ := rt.snapshot id s w state
  have ready : s.ready.bind (charge · cost) = some n := by
    simpa [BudgetSlot.ready,idle] using grant
  cases h : mutexTransition cell (fun slot => commitBudgetSlot slot s.generation n) v with
  | mk a u =>
    refine ⟨v,a,read,?_⟩
    rw [reserveBudgetQuery_apply,read]
    simp only [id_eq,ready,h]

/-- Filter reservation has the same snapshot/commit path as fixed
    reservation, with the actual prepared map recorded in the ledger. -/
theorem SerialRequest.filter_reserve_path {R : Type} {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} (q : SerialRequest o (· d))
    (charge : R → PrivacyGuarantee → Option R) (s : SerialBudgetState o R)
    {cell : Std.Mutex (BudgetSlot (R × List o.ChildMap))} (rt : SerialMutex cell)
    (n : R) (grant : charge s.2.1 q.cost = some n) (w : Void IO.RealWorld)
    (state : rt.atState (serialSlot s) w) :
    ∃ v token, mutexSnapshot cell id w = .mk (serialSlot s) v ∧
      mutexTransition cell (fun t => commitBudgetSlot t s.1 (n,q.publicMap::s.2.2)) v =
        .mk token (resultWorld (o.reserve (· d) charge cell q.publicMap w)) := by
  let reserve := reserveBudgetQuery cell (recordBudgetCharge charge) (q.cost,q.publicMap)
  have same : resultWorld (o.reserve (· d) charge cell q.publicMap w) = (reserve w).state := by
    have prepared : q.publicMap d = .ok q.cost := q.prepared
    rw [o.reserve_apply,prepared]
    change (resultWorld (match reserve w with | .mk finish v => .ok finish v)) = (reserve w).state
    cases reserve w
    rfl
  rw [same]
  exact rt.reserve_path (recordBudgetCharge charge) (q.cost,q.publicMap) (serialSlot s) rfl
    (n,q.publicMap::s.2.2) (by simp only [recordBudgetCharge,serialSlot,grant,Option.map_some]) w state

/-- Slot and ambient entry facts follow from resuming the actual prior
    return, rather than reintroducing a different realizable world. -/
def LiveRegistry.PrimitiveBackend.entry {I H : Type} {Slot : I → Type} {cs : LiveRegistry H Slot}
    {owns : LiveRegistry H Slot → Prop} (backend : LiveRegistry.PrimitiveBackend H Slot owns)
    {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    (names : DistinctLiveHandles cs.names) (hit : cs[k]? = some ⟨i,⟨s,some b⟩⟩)
    (w : Void IO.RealWorld) (world : cs.atWorld w) (owned : owns cs := by trivial) :
    FramedCallEntry b.mutex (cs.forget k).atWorld s (fun ω v => v = backend.resume w ω) where
  before := backend.resume w
  read := (backend.callFrames cs k i s b owned names hit).snapshot
  write := (backend.callFrames cs k i s b owned names hit).transition
  entry := (backend.carry cs owned w world).mono fun ω atWorld =>
    ⟨atWorld _ (List.mem_of_getElem? hit) b rfl,cs.forget_atWorld k (backend.resume w ω) atWorld,rfl⟩

/-- Resume the exact previous return using only the common heap view;
    no entropy-open assumption is needed to construct an entry. -/
def LiveRegistry.heapEntry {I H : Type} {Slot : I → Type} {cs : LiveRegistry H Slot}
    {view : NativeHeapView} (steps : NativeHeapSteps view) (name : (U : Type) → IO.Ref U → H)
    (owned : StartupRoster.LiveRegistrySlots (fun _ e => e.RefNamed name ∧ e.HeapObserved view) cs)
    {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    (names : DistinctLiveHandles cs.names) (hit : cs[k]? = some ⟨i,⟨s,some b⟩⟩)
    (w : Void IO.RealWorld) (world : cs.atWorld w) (resume : Entropy.Stream → Void IO.RealWorld)
    (carry : ∀ i (cell : Std.Mutex (Slot i)) t, view.atMutex cell false t w →
      ∀ᵐ ω ∂Entropy.iid, view.atMutex cell false t (resume ω)) :
    FramedCallEntry b.mutex (cs.forget k).atWorld s (fun ω u => u = resume ω) := by
  let frames := cs.callFrames_ofDistinctRefs name (fun e mem => (owned e mem).1) names hit (by
    intro j c t mem apart
    rw [(owned ⟨j,⟨t,some c⟩⟩ mem).2 c rfl]
    exact steps.callFrames t apart)
  have kept := cs.carry_ofMembers (fun _ ω => resume ω) w world (by
    intro e mem c hb
    rw [(owned e mem).2 c hb]
    exact carry e.1 c.cell e.2.slot)
  exact ⟨resume,frames.snapshot,frames.transition,kept.mono fun ω atWorld =>
    ⟨atWorld _ (List.mem_of_getElem? hit) b rfl,cs.forget_atWorld k (resume ω) atWorld,rfl⟩⟩

/-- A primitive that preserves every heap observation preserves the
    selected pending slot and the other bindings simultaneously. -/
theorem LiveRegistry.heapFrame_selected {I H : Type} {Slot : I → Type} {cs : LiveRegistry H Slot}
    {view : NativeHeapView} (owned : StartupRoster.LiveRegistrySlots (fun _ => LiveEntry.HeapObserved view) cs)
    {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    (hit : cs[k]? = some ⟨i,⟨s,some b⟩⟩) {w u : Void IO.RealWorld}
    (preserved : ∀ i (cell : Std.Mutex (Slot i)) t, view.atMutex cell false t w → view.atMutex cell false t u)
    (pending : Slot i) (selected : b.mutex.atState pending w) (other : (cs.forget k).atWorld w) :
    b.mutex.atState pending u ∧ (cs.forget k).atWorld u := by
  have eq := owned _ (List.mem_of_getElem? hit) b rfl
  refine ⟨?_,?_⟩
  · rw [eq] at selected ⊢
    exact preserved i b.cell pending selected
  · intro e mem c bound
    have old : e ∈ cs := by
      unfold LiveRegistry.forget at mem
      rw [hit] at mem
      rcases List.mem_or_eq_of_mem_set mem with old | replaced
      · exact old
      · subst e
        cases bound
    have eq := owned e old c bound
    rw [eq]
    exact preserved e.1 c.cell e.2.slot (eq ▸ other e mem c bound)

/-- The reference experiment may start at any realizing world. The
    continuation experiment must use the specified prior return whenever
    it realizes the registry. Keep this distinction in the anchor. -/
noncomputable def LiveRegistry.PreferredWorld {I H : Type} {Slot : I → Type}
    (cs : LiveRegistry H Slot) (realizes : ∃ w, cs.atWorld w) (want : Option (Void IO.RealWorld)) :
    {w : Void IO.RealWorld // cs.atWorld w ∧ ∀ u, want = some u → cs.atWorld u → w = u} := by
  classical
  by_cases h : ∃ u, want = some u ∧ cs.atWorld u
  · exact ⟨h.choose,h.choose_spec.2,fun _ eq _ => Option.some.inj (h.choose_spec.1.symm.trans eq)⟩
  · exact ⟨realizes.choose,realizes.choose_spec,fun u eq world => False.elim (h ⟨u,eq,world⟩)⟩

/-- Change only the proof attached to the entry; keep its actual world
    function and the mutex frames definitionally unchanged. -/
def FramedCallEntry.mapAnchor {S : Type} {cell : Std.Mutex S} {rt : SerialMutex cell}
    {ambient s P R} (e : FramedCallEntry rt ambient s P)
    (imp : ∀ ω v, P ω v → R ω v) : FramedCallEntry rt ambient s R :=
  ⟨e.before,e.read,e.write,e.entry.mono (fun ω h => ⟨h.1,h.2.1,imp ω _ h.2.2⟩)⟩

/-- Anchor the chosen experiment to a predecessor when one was supplied
    and it satisfies the registry invariant. -/
def LiveRegistry.PrimitiveBackend.entryPreferred {I H : Type} {Slot : I → Type} {cs : LiveRegistry H Slot}
    {owns : LiveRegistry H Slot → Prop} (backend : LiveRegistry.PrimitiveBackend H Slot owns)
    {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    (names : DistinctLiveHandles cs.names) (hit : cs[k]? = some ⟨i,⟨s,some b⟩⟩)
    {want : Option (Void IO.RealWorld)}
    (w : {w : Void IO.RealWorld // cs.atWorld w ∧ ∀ u, want = some u → cs.atWorld u → w = u})
    (owned : owns cs := by trivial) :
    FramedCallEntry b.mutex (cs.forget k).atWorld s
      (fun ω v => ∀ u, want = some u → cs.atWorld u → v = backend.resume u ω) :=
  (backend.entry names hit w.val w.property.1 owned).mapAnchor (fun _ _ h u eq world => by
    rw [← w.property.2 u eq world]
    exact h)

/-- Turn a pointwise native reservation path into a primitive source
    at its actual return world. No reservation path is needed on denial. -/
def LiveRegistry.PrimitiveBackend.sourceAfter {I H : Type} {Slot : I → Type} {cs : LiveRegistry H Slot}
    {owns : LiveRegistry H Slot → Prop} (backend : LiveRegistry.PrimitiveBackend H Slot owns)
    {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    (names : DistinctLiveHandles cs.names) (hit : cs[k]? = some ⟨i,⟨s,some b⟩⟩)
    (w : Void IO.RealWorld) (world : cs.atWorld w) {T : Type} (commit : Slot i → Slot i × T)
    (reserve : Void IO.RealWorld → Void IO.RealWorld) (pending : Slot i)
    (path : ∀ u, b.mutex.atState s u → ∃ v token, mutexSnapshot b.cell id u = .mk s v ∧
      mutexTransition b.cell commit v = .mk token (reserve u))
    (owned : owns cs := by trivial) :
    PrimitiveEntropy b.mutex (cs.forget k).atWorld (fun ω => reserve (backend.resume w ω)) pending := by
  let src := backend.sessionAfterReserve cs k i s b names hit w world commit _
    ((backend.carry cs owned w world).mono (fun _ h => path _ (h _ (List.mem_of_getElem? hit) b rfl)))
  have selected := List.mem_of_getElem? hit
  have other : ∀ e ∈ cs.forget k, ∀ b, e.2.binding = some b → e ∈ cs := by
    unfold LiveRegistry.forget
    rw [hit]
    intro e mem b bound
    rcases List.mem_or_eq_of_mem_set mem with old | replaced
    · exact old
    · subst e
      cases bound
  refine ⟨src.val,src.property,Filter.Eventually.of_forall ?_,Filter.Eventually.of_forall ?_⟩
  · intro ω h u call state frame
    exact ⟨backend.openCell cs owned _ selected b rfl pending _ h u call state,
      fun e mem binding hb => backend.openCell cs owned e (other e mem binding hb) binding hb e.2.slot _ h u call (frame e mem binding hb)⟩
  · intro ω req v bytes u call state frame
    exact ⟨backend.readCell cs owned _ selected b rfl pending _ req v bytes u call state,
      fun e mem binding hb => backend.readCell cs owned e (other e mem binding hb) binding hb e.2.slot _ req v bytes u call (frame e mem binding hb)⟩

/-- At a fixed predecessor, an admitted call's fresh-stream experiment
    cannot reuse any countable collection of full resume worlds. The
    deterministic reservation would send those worlds to another countable
    collection of source-entry worlds. This does not impose any change to
    the live budget heap: that is preserved separately by the backend. -/
theorem LiveRegistry.PrimitiveBackend.ae_resume_not_mem {I H : Type} {Slot : I → Type}
    {owns : LiveRegistry H Slot → Prop} (backend : LiveRegistry.PrimitiveBackend H Slot owns)
    (w : Void IO.RealWorld) {worlds : Set (Void IO.RealWorld)} (small : worlds.Countable)
    {S : Type} {cell : Std.Mutex S} {rt : SerialMutex cell} {ambient pending}
    (reserve : Void IO.RealWorld → Void IO.RealWorld)
    (source : PrimitiveEntropy rt ambient (fun ω => reserve (backend.resume w ω)) pending) :
    ∀ᵐ ω ∂Entropy.iid, backend.resume w ω ∉ worlds := by
  filter_upwards [source.source,source.session.ae_not_opens_in (small.image reserve)] with ω h outside
  exact fun inside => outside ⟨⟨_,inside,h.1.symm⟩,h.2⟩

/-- Frame a backend session using just the open/read primitives. The
    original offset predicate need not already imply the slot invariant;
    only offsets along runs starting in the reserved frame are used. -/
def ReservedEntropy.ofPrimitives {S : Type} {cell : Std.Mutex S} (rt : SerialMutex cell)
    (ambient : Void IO.RealWorld → Prop) (before : Entropy.Stream → Void IO.RealWorld) (pending : S)
    (session : Entropy.Session)
    (entry : ∀ᵐ ω ∂Entropy.iid, session.before ω = before ω ∧ rt.atState pending (before ω) ∧ ambient (before ω))
    (source : ∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (session.before ω) (session.handle ω) (session.after ω) (session.atOffset ω))
    (openFrame : ∀ᵐ ω ∂Entropy.iid, ∀ h u, Entropy.openSource (before ω) = .ok h u →
      rt.atState pending (before ω) → ambient (before ω) → rt.atState pending u ∧ ambient u)
    (readFrame : ∀ᵐ ω ∂Entropy.iid, ∀ req w bytes u, (session.handle ω).read req w = .ok bytes u →
      rt.atState pending w → ambient w → rt.atState pending u ∧ ambient u) : ReservedEntropy rt ambient before pending where
  session := {session with atOffset := fun ω n w => session.atOffset ω n w ∧ rt.atState pending w ∧ ambient w}
  source := by
    filter_upwards [entry,source,openFrame,readFrame] with ω ⟨same,slot,amb⟩ ⟨opened,reads,zero⟩ hf hr
    have opens := opened
    rw [same] at opens
    refine ⟨same,⟨opened,?_,zero,hf _ _ opens slot amb⟩,fun _ _ h => h.2⟩
    exact reads.frame (fun w => rt.atState pending w ∧ ambient w)
      (fun req w bytes u call prior => hr req w bytes u call prior.1 prior.2)

def PrimitiveEntropy.reserved {S : Type} {cell : Std.Mutex S} {rt : SerialMutex cell}
    {ambient before pending} (p : PrimitiveEntropy rt ambient before pending)
    (entry : ∀ᵐ ω ∂Entropy.iid, rt.atState pending (before ω) ∧ ambient (before ω)) :
    ReservedEntropy rt ambient before pending :=
  ReservedEntropy.ofPrimitives rt ambient before pending p.session
    (p.source.and entry |>.mono fun _ h => ⟨h.1.1,h.2⟩)
    (p.source.mono fun _ h => h.2) p.openFrame p.readFrame

/-- At an admitted reservation, successful open and reads preserve the
    pending slot and the other handles through release completion. Only
    requests inside the terminating trace's physical budget are required. -/
theorem FramedCallEntry.releaseFrameWithin {S : Type} {cell : Std.Mutex S} {rt : SerialMutex cell}
    (ambient : Void IO.RealWorld → Prop) (before : Entropy.Stream → Void IO.RealWorld) (pending : S)
    {action : Release Value} {p : Compact.Sampler Value} {cap : Nat}
    (follows : Entropy.FollowsWithin action p.logical cap) (norm : p.Normalized)
    (session : Entropy.Session)
    (entry : ∀ᵐ ω ∂Entropy.iid, session.before ω = before ω ∧ rt.atState pending (before ω) ∧ ambient (before ω))
    (source : session.OpensFor p.logical cap)
    (openFrame : ∀ᵐ ω ∂Entropy.iid, ∀ h u, Entropy.openSource (before ω) = .ok h u →
      rt.atState pending (before ω) → ambient (before ω) → rt.atState pending u ∧ ambient u)
    (readFrame : ∀ᵐ ω ∂Entropy.iid, ∀ req w bytes u, (session.handle ω).read req w = .ok bytes u →
      rt.atState pending w → ambient w → rt.atState pending u ∧ ambient u) :
    ∀ᵐ ω ∂Entropy.iid, let w := resultWorld (runRelease action (session.before ω))
      rt.atState pending w ∧ ambient w := by
  filter_upwards [entry,source,openFrame,readFrame,Entropy.ae_trace p.logical p.logical_causal norm] with
    ω ⟨same,slot,amb⟩ ⟨opened,zero,reads⟩ hf hr ⟨a,t,ht⟩
  let P (w : Void IO.RealWorld) := rt.atState pending w ∧ ambient w
  have ready : P (session.after ω) := hf _ _ (same ▸ opened) slot amb
  obtain ⟨d,u,_,call,_,_,_,_,kept⟩ := follows _ _ _ _ ((reads a t ht).frame P
    (fun req w bytes u call prior => hr req w bytes u call prior.1 prior.2))
    0 0 (Compact.cursor []) (session.after ω) ⟨le_rfl,by simp⟩ ⟨zero,ready⟩ a t ht (by simp)
  dsimp only
  rw [runRelease_open _ _ _ _ opened,call]
  exact kept

noncomputable def FramedCallEntry.experimentWithin {S R : Type} {cell : Std.Mutex S} {rt : SerialMutex cell}
    {ambient s anchor} (entry : FramedCallEntry rt ambient s anchor)
    (grant : Option R) (pending : R → S) (reserve : Void IO.RealWorld → Void IO.RealWorld)
    {action : Release Value} {p : Compact.Sampler Value} {cap : Nat}
    (follows : Entropy.FollowsWithin action p.logical cap) (norm : p.Normalized) (unused : Entropy.Session)
    (source : ∀ n, grant = some n → {session : Entropy.Session //
      ∀ᵐ ω ∂Entropy.iid, session.before ω = reserve (entry.before ω) ∧ session.OpensForAt p.logical cap ω})
    (reserved : ∀ n, grant = some n → ∀ᵐ ω ∂Entropy.iid,
      rt.atState (pending n) (reserve (entry.before ω)) ∧ ambient (reserve (entry.before ω)))
    (openFrame : ∀ n w h u, Entropy.openSource w = .ok h u →
      rt.atState (pending n) w → ambient w → rt.atState (pending n) u ∧ ambient u)
    (readFrame : ∀ n (h : IO.FS.Handle) req w bytes u, h.read req w = .ok bytes u →
      rt.atState (pending n) w → ambient w → rt.atState (pending n) u ∧ ambient u) :
    {e : FramedCallExperiment rt ambient s grant pending reserve action
      (fun session ω => session.OpensForAt p.logical cap ω) //
      e.before = entry.before ∧ ∀ᵐ ω ∂Entropy.iid, anchor ω (e.before ω)} := by
  let session : Entropy.Session := match grant with
    | none => unused
    | some n => (source n rfl).val
  have source' (n : R) (hn : grant = some n) : ∀ᵐ ω ∂Entropy.iid, session.before ω = reserve (entry.before ω) ∧
      session.OpensForAt p.logical cap ω := by
    have hs : session = (source n hn).val := by subst grant; rfl
    rw [hs]
    exact (source n hn).property
  refine ⟨⟨entry.before,session,entry.read,entry.write,entry.entry.mono (fun _ h => ⟨h.1,h.2.1⟩),source',?_⟩,
    rfl,entry.entry.mono (fun _ h => h.2.2)⟩
  intro n hn
  exact FramedCallEntry.releaseFrameWithin ambient (fun ω => reserve (entry.before ω)) (pending n)
    follows norm session ((source' n hn).and (reserved n hn) |>.mono fun _ h => ⟨h.1.1,h.2⟩)
    ((source' n hn).mono fun _ h => h.2)
    (Filter.Eventually.of_forall fun _ => openFrame n _)
    (Filter.Eventually.of_forall fun _ => readFrame n _)

/-- Construct the finite-prefix call experiment from the shared heap
    primitives, an anchored entry, and the actual reservation path. The
    source is asked only about the sampler of this admitted request. -/
noncomputable def LiveRegistry.heapExperimentWithin {I H R T : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {view : NativeHeapView} (io : NativeEntropyHeap Slot view)
    (owned : StartupRoster.LiveRegistrySlots (fun _ => LiveEntry.HeapObserved view) cs)
    {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    (hit : cs[k]? = some ⟨i,⟨s,some b⟩⟩) {anchor}
    (entry : FramedCallEntry b.mutex (cs.forget k).atWorld s anchor)
    (grant : Option R) (pending : R → Slot i) (reserve : Void IO.RealWorld → Void IO.RealWorld)
    (commit : R → Slot i → Slot i × T)
    {action : Release Value} {p : Compact.Sampler Value} {cap : Nat}
    (follows : Entropy.FollowsWithin action p.logical cap) (norm : p.Normalized) (unused : Entropy.Session)
    (path : ∀ n, grant = some n → ∀ u, b.mutex.atState s u → ∃ v token,
      mutexSnapshot b.cell id u = .mk s v ∧ mutexTransition b.cell (commit n) v = .mk token (reserve u))
    (committed : ∀ n, grant = some n → (commit n s).1 = pending n)
    (source : ∀ n, grant = some n →
      (∀ᵐ ω ∂Entropy.iid, ∃ v token, mutexSnapshot b.cell id (entry.before ω) = .mk s v ∧
        mutexTransition b.cell (commit n) v = .mk token (reserve (entry.before ω))) →
      {session : Entropy.Session // ∀ᵐ ω ∂Entropy.iid,
        session.before ω = reserve (entry.before ω) ∧ session.OpensForAt p.logical cap ω}) :
    {e : FramedCallExperiment b.mutex (cs.forget k).atWorld s grant pending reserve action
      (fun session ω => session.OpensForAt p.logical cap ω) //
      e.before = entry.before ∧ ∀ᵐ ω ∂Entropy.iid, anchor ω (e.before ω)} := by
  refine entry.experimentWithin grant pending reserve follows norm unused
    (fun n hn => source n hn (entry.entry.mono fun ω h => path n hn (entry.before ω) h.1)) ?_ ?_ ?_
  · intro n hn
    filter_upwards [entry.entry] with ω ⟨slot,ambient,_⟩
    let rt := b.mutex.withFrame (cs.forget k).atWorld entry.read entry.write
    obtain ⟨v,token,read,write⟩ := path n hn (entry.before ω) slot
    obtain ⟨u,snap,atV⟩ := rt.snapshot id s (entry.before ω) ⟨slot,ambient⟩
    rw [read] at snap
    cases snap
    obtain ⟨u,step,atU⟩ := rt.transition (commit n) s v atV
    rw [write] at step
    cases step
    rw [committed n hn] at atU
    exact atU
  · intro n w h u call
    exact cs.heapFrame_selected owned hit (fun j cell t => io.openMutex j cell t w h u call) (pending n)
  · intro n h req w bytes u call
    exact cs.heapFrame_selected owned hit (fun j cell t => io.readMutex j cell t h req w bytes u call) (pending n)

/-- Derive the pre-finalizer frame by following the sampler at the
    read primitive. If the public charge denies the request, no source
    hypothesis is needed and the dummy session is never observed. -/
noncomputable def FramedCallEntry.experiment {S R : Type} {cell : Std.Mutex S} {rt : SerialMutex cell}
    {ambient s anchor} (entry : FramedCallEntry rt ambient s anchor)
    (grant : Option R) (pending : R → S) (reserve : Void IO.RealWorld → Void IO.RealWorld)
    {action : Release Value} {p : Compact.Sampler Value} (refines : action.Refines p) (norm : p.Normalized)
    (unused : Entropy.Session)
    (source : ∀ n, grant = some n → ReservedEntropy rt ambient (fun ω => reserve (entry.before ω)) (pending n)) :
    {e : FramedCallExperiment rt ambient s grant pending reserve action //
      e.before = entry.before ∧ ∀ᵐ ω ∂Entropy.iid, anchor ω (e.before ω)} := by
  let session : Entropy.Session := match grant with
    | none => unused
    | some n => (source n rfl).session
  refine ⟨⟨entry.before,session,entry.read,entry.write,entry.entry.mono (fun _ h => ⟨h.1,h.2.1⟩),?_,?_⟩,
    rfl,entry.entry.mono (fun _ h => h.2.2)⟩
  · intro n hn
    have hs : session = (source n hn).session := by subst grant; rfl
    rw [hs]
    exact (source n hn).source.mono (fun _ h => ⟨h.1,h.2.1⟩)
  · intro n hn
    have hs : session = (source n hn).session := by subst grant; rfl
    rw [hs]
    filter_upwards [(source n hn).source, Entropy.ae_trace p.logical p.logical_causal norm] with ω h ⟨a,t,ht⟩
    obtain ⟨d,u,k,call,_,_,atK⟩ := refines.follows _ _ _ h.2.1.2.1 0 0 (Compact.cursor [])
      ((source n hn).session.after ω) ⟨le_rfl,by simp⟩ h.2.1.2.2 a t ht
    dsimp only
    rw [runRelease_open _ _ _ _ h.2.1.1,call]
    exact h.2.2 k u atK

/-- Local experiment requested at the actual idle fixed-budget slot. -/
abbrev FramedCallExperiment.Fixed {H R : Type}
    {o : PackedOdometer} {d : Metric.Distance o.input.kind.M} (charge : R → PrivacyGuarantee → Option R)
    (x : ValidInput o.input.domain) (s : Nat × R) (q : SerialRequest o (· d))
    (b : LiveBinding H (BudgetSlot R)) (ambient : Void IO.RealWorld → Prop)
    (ready : Entropy.Session → Entropy.Stream → Prop := fun s ω =>
      Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω)) :=
  FramedCallExperiment b.mutex ambient ⟨s.1,false,s.2⟩ (charge s.2 q.cost)
    (fun n => ⟨s.1+1,true,n⟩) (fun w => (reserveBudgetQuery b.cell charge q.cost w).state)
    ((q.key ▸ q.packed.value : o.input.kind.Meas Value).eval x.val) ready

/-- Local experiment requested at the actual idle filter slot, including
    its native ledger before and after reservation. -/
abbrev FramedCallExperiment.Filter {H R : Type}
    {o : PackedOdometer} {d : Metric.Distance o.input.kind.M} (charge : R → PrivacyGuarantee → Option R)
    (x : ValidInput o.input.domain) (s : SerialBudgetState o R) (q : SerialRequest o (· d))
    (b : LiveBinding H (BudgetSlot (R × List o.ChildMap))) (ambient : Void IO.RealWorld → Prop)
    (ready : Entropy.Session → Entropy.Stream → Prop := fun s ω =>
      Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω)) :=
  FramedCallExperiment b.mutex ambient (serialSlot s) (charge s.2.1 q.cost)
    (fun n => ⟨s.1+1,true,(n,q.publicMap::s.2.2)⟩)
    (fun w => resultWorld (o.reserve (· d) charge b.cell q.publicMap w))
    ((q.key ▸ q.packed.value : o.input.kind.Meas Value).eval x.val) ready

/-- The fixed reservation itself establishes the snapshot at which a
    source session may open. -/
theorem FramedCallEntry.fixed_reserved {H R : Type}
    {o : PackedOdometer} {d : Metric.Distance o.input.kind.M} (charge : R → PrivacyGuarantee → Option R)
    (s : Nat × R) (q : SerialRequest o (· d)) (b : LiveBinding H (BudgetSlot R))
    {ambient anchor} (e : FramedCallEntry b.mutex ambient ⟨s.1,false,s.2⟩ anchor)
    (n : R) (grant : charge s.2 q.cost = some n) :
    ∀ᵐ ω ∂Entropy.iid, let w := (reserveBudgetQuery b.cell charge q.cost (e.before ω)).state
      b.mutex.atState ⟨s.1+1,true,n⟩ w ∧ ambient w := by
  filter_upwards [e.entry] with ω ⟨atSlot,amb,_⟩
  let rt := b.mutex.withFrame ambient e.read e.write
  have h : rt.atState ⟨s.1,false,s.2⟩ (e.before ω) := ⟨atSlot,amb⟩
  obtain ⟨w,hw⟩ := rt.reserve charge q.cost ⟨s.1,false,s.2⟩ rfl _ h
  change charge (BudgetSlot.budget ⟨s.1,false,s.2⟩) q.cost = some n at grant
  rw [grant] at hw
  obtain ⟨call,pending⟩ := hw
  dsimp only
  rw [call]
  exact pending

/-- The filter reservation establishes the snapshot with the exact
    native charged map added to the ledger. -/
theorem FramedCallEntry.filter_reserved {H R : Type}
    {o : PackedOdometer} {d : Metric.Distance o.input.kind.M} (charge : R → PrivacyGuarantee → Option R)
    (x : ValidInput o.input.domain) (s : SerialBudgetState o R) (q : SerialRequest o (· d))
    (b : LiveBinding H (BudgetSlot (R × List o.ChildMap)))
    {ambient anchor} (e : FramedCallEntry b.mutex ambient (serialSlot s) anchor)
    (n : R) (grant : charge s.2.1 q.cost = some n) :
    ∀ᵐ ω ∂Entropy.iid, let w := resultWorld (o.reserve (· d) charge b.cell q.publicMap (e.before ω))
      b.mutex.atState ⟨s.1+1,true,(n,q.publicMap::s.2.2)⟩ w ∧ ambient w := by
  filter_upwards [e.entry] with ω ⟨atSlot,amb,_⟩
  let rt := b.mutex.withFrame ambient e.read e.write
  have h : rt.atState (serialSlot s) (e.before ω) := ⟨atSlot,amb⟩
  obtain ⟨w,call,pending,_⟩ := o.serial_admit x.val x.property (· d) charge b.cell rt q.packed q.key q.checked
    (serialSlot s) rfl q.cost n q.prepared grant _ h
  dsimp only [SerialRequest.publicMap] at *
  rw [call]
  exact pending

/-- Fixed-slot experiment derived from an anchored entry and the
    primitive source at the actual reservation return. -/
noncomputable def FramedCallEntry.fixedExperiment {H R : Type}
    {o : PackedOdometer} {d : Metric.Distance o.input.kind.M} (charge : R → PrivacyGuarantee → Option R)
    (x : ValidInput o.input.domain) (s : Nat × R) (q : SerialRequest o (· d)) (b : LiveBinding H (BudgetSlot R))
    {ambient anchor} (e : FramedCallEntry b.mutex ambient ⟨s.1,false,s.2⟩ anchor) (unused : Entropy.Session)
    (source : ∀ n, charge s.2 q.cost = some n → PrimitiveEntropy b.mutex ambient
      (fun ω => (reserveBudgetQuery b.cell charge q.cost (e.before ω)).state) ⟨s.1+1,true,n⟩) :
    {f : FramedCallExperiment.Fixed charge x s q b ambient // ∀ᵐ ω ∂Entropy.iid, anchor ω (f.before ω)} :=
  let f := e.experiment (charge s.2 q.cost) (fun n => ⟨s.1+1,true,n⟩) _ (q.refines.eval x.val) (q.normalized x)
    unused (fun n h => (source n h).reserved (e.fixed_reserved charge s q b n h))
  ⟨f.val,f.property.2⟩

/-- Filter-slot experiment derived without assuming a frame at the end
    of the release. -/
noncomputable def FramedCallEntry.filterExperiment {H R : Type}
    {o : PackedOdometer} {d : Metric.Distance o.input.kind.M} (charge : R → PrivacyGuarantee → Option R)
    (x : ValidInput o.input.domain) (s : SerialBudgetState o R) (q : SerialRequest o (· d))
    (b : LiveBinding H (BudgetSlot (R × List o.ChildMap)))
    {ambient anchor} (e : FramedCallEntry b.mutex ambient (serialSlot s) anchor) (unused : Entropy.Session)
    (source : ∀ n, charge s.2.1 q.cost = some n → PrimitiveEntropy b.mutex ambient
      (fun ω => resultWorld (o.reserve (· d) charge b.cell q.publicMap (e.before ω))) ⟨s.1+1,true,(n,q.publicMap::s.2.2)⟩) :
    {f : FramedCallExperiment.Filter charge x s q b ambient // ∀ᵐ ω ∂Entropy.iid, anchor ω (f.before ω)} :=
  let f := e.experiment (charge s.2.1 q.cost) (fun n => ⟨s.1+1,true,(n,q.publicMap::s.2.2)⟩) _
    (q.refines.eval x.val) (q.normalized x) unused (fun n h => (source n h).reserved (e.filter_reserved charge x s q b n h))
  ⟨f.val,f.property.2⟩

/-- Fixed calls use the actual reservation and finalizer at the bound cell. -/
theorem FramedCallExperiment.fixedWrap {H R : Type} {ready : Entropy.Session → Entropy.Stream → Prop}
    {o : PackedOdometer} {d : Metric.Distance o.input.kind.M} (charge : R → PrivacyGuarantee → Option R)
    (x : ValidInput o.input.domain) (s : Nat × R) (q : SerialRequest o (· d))
    (b : LiveBinding H (BudgetSlot R)) (ambient : Void IO.RealWorld → Prop)
    (binding : b.queryable = bindBudgetState o.input d charge x.val x.property b.cell)
    (e : FramedCallExperiment.Fixed charge x s q b ambient ready) :
    SubmissionFrame (b.mutex.withFrame ambient e.read e.write) (b.queryable.submit q.packed) e.before
      ⟨s.1,false,s.2⟩ (charge s.2 q.cost) (fun n => ⟨s.1+1,false,n⟩)
      ((q.key ▸ q.packed.value : o.input.kind.Meas Value).eval x.val) e.entropy := by
  rw [binding]
  exact fixed_submission_frame charge x s q b.cell _ e.before e.entropy e.entry e.source e.frame

/-- Filter calls retain the exact charged map in the native ledger. -/
theorem FramedCallExperiment.filterWrap {H R : Type} {ready : Entropy.Session → Entropy.Stream → Prop}
    {o : PackedOdometer} {d : Metric.Distance o.input.kind.M} (charge : R → PrivacyGuarantee → Option R)
    (x : ValidInput o.input.domain) (s : SerialBudgetState o R) (q : SerialRequest o (· d))
    (b : LiveBinding H (BudgetSlot (R × List o.ChildMap))) (ambient : Void IO.RealWorld → Prop)
    (binding : b.queryable = o.bindFilterState d x.val x.property charge b.cell)
    (e : FramedCallExperiment.Filter charge x s q b ambient ready) :
    SubmissionFrame (b.mutex.withFrame ambient e.read e.write) (b.queryable.submit q.packed) e.before
      (serialSlot s) (charge s.2.1 q.cost) (fun n => serialSlot (s.1+1,n,q.publicMap::s.2.2))
      ((q.key ▸ q.packed.value : o.input.kind.Meas Value).eval x.val) e.entropy := by
  rw [binding,o.bindFilterState_submit d x.val x.property charge b.cell q.packed]
  exact serial_submission_frame (· d) charge x s q b.cell _ e.before e.entropy e.entry e.source e.frame

/-- The fixed-budget constructor supplies its framed law at a selected
    cell, without assuming a runtime experiment for hypothetical states. -/
theorem FramedCallExperiment.fixedLaw {H R : Type}
    {o : PackedOdometer} {d : Metric.Distance o.input.kind.M} (charge : R → PrivacyGuarantee → Option R)
    (x : ValidInput o.input.domain) (s : Nat × R) (q : SerialRequest o (· d))
    (b : LiveBinding H (BudgetSlot R)) (ambient : Void IO.RealWorld → Prop)
    (binding : b.queryable = bindBudgetState o.input d charge x.val x.property b.cell)
    (e : FramedCallExperiment.Fixed charge x s q b ambient) :
    submissionStepLaw (b.mutex.withFrame ambient e.read e.write) (b.queryable.submit q.packed) e.before =
      match charge s.2 q.cost with
      | none => Law.dirac (⟨s.1,false,s.2⟩,none)
      | some next => Law.push (q.sampler x).law (fun a => (⟨s.1+1,false,next⟩,some a)) := by
  rw [binding]
  exact fixed_submission_step_eq charge x s q b.cell _ e.before e.entropy e.entry e.source e.frame

/-- The filter uses the same conditional experiment, retaining the full
    native ledger in the finalized slot. -/
theorem FramedCallExperiment.filterLaw {H R : Type}
    {o : PackedOdometer} {d : Metric.Distance o.input.kind.M} (charge : R → PrivacyGuarantee → Option R)
    (x : ValidInput o.input.domain) (s : SerialBudgetState o R) (q : SerialRequest o (· d))
    (b : LiveBinding H (BudgetSlot (R × List o.ChildMap))) (ambient : Void IO.RealWorld → Prop)
    (binding : b.queryable = o.bindFilterState d x.val x.property charge b.cell)
    (e : FramedCallExperiment.Filter charge x s q b ambient) :
    submissionStepLaw (b.mutex.withFrame ambient e.read e.write) (b.queryable.submit q.packed) e.before =
      match charge s.2.1 q.cost with
      | none => Law.dirac (serialSlot s,none)
      | some next => Law.push (q.sampler x).law (fun a => (serialSlot (s.1+1,next,q.publicMap::s.2.2),some a)) := by
  rw [binding,o.bindFilterState_submit d x.val x.property charge b.cell q.packed]
  exact serial_submission_step_eq (· d) charge x s q b.cell _ e.before e.entropy e.entry e.source e.frame

/-- Project the framed ABI kernel onto the mathematical router. The
    local law already carries the untouched cells through the operation;
    no independent return-world frame assumption is needed. -/
theorem LiveRegistry.rosterCall_framedStep {I H X Q A R : Type} {Slot : I → Type}
    (cs : LiveRegistry H Slot) (xs : List Value) (k : Nat) (i : I) (s : Slot i)
    (b : LiveBinding H (Slot i)) (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (aligned : cs.AlignedRoster xs)
    (p : PackedMeasurement) (before : Entropy.Stream → Void IO.RealWorld) (ambient : Void IO.RealWorld → Prop)
    (read : snapshotFrame b.cell (fun w => (cs.forget k).atWorld w ∧ ambient w))
    (write : transitionFrame b.cell (fun w => (cs.forget k).atWorld w ∧ ambient w))
    (child : I → Protocol X Q A) (x : X) (q : Q) (project : ∀ j, Slot j → (child j).State)
    (answer : Option Value → A) (charge : R → I → Option R) (initial r : R)
    (localLaw : (submissionStepLaw (b.mutex.withFrame _ read write) (b.queryable.submit p) before).push
      (fun (t,a) => (project i t,answer a)) = (child i).step x (project i s) q) :
    ∃ native : EIO UInt64 Value, rosterCall xs k p = some native ∧
      Law.push (fun ((t,a) : Slot i × Option Value) => Entropy.iid {ω | ∃ u,
        LiveRegistry.atWorld (cs.set k ⟨i,⟨t,some b⟩⟩) u ∧ ambient u ∧ native (before ω) = nativeSubmissionResponse a u})
        (fun (t,a) => ((r,LiveRegistry.project (cs.set k ⟨i,⟨t,some b⟩⟩) project),some (.inr (answer a)))) =
        (concurrentProtocol child charge initial).step x (r,cs.project project) (.inr (k,q)) := by
  obtain ⟨native,called,law⟩ := cs.rosterCall_framedLaw xs k i s b entry aligned p before ambient read write
  refine ⟨native,called,?_⟩
  have hit : (cs.project project)[k]? = some ⟨i,project i s⟩ := by
    simp [LiveRegistry.project,List.getElem?_map,entry]
  rw [law]
  simp only [concurrentProtocol,concurrentStep,hit,← localLaw,Law.push_comp]
  simp only [LiveRegistry.project,List.map_set,Function.comp_def]

/-- All supported transitions of the framed ABI law keep the returned
    handles and name ownership, and realize the reply in the same world
    as the finalized registry. -/
theorem LiveRegistry.rosterCall_support {I H : Type} {Slot : I → Type}
    (cs : LiveRegistry H Slot) (xs : List Value) (k : Nat) (i : I) (s t : Slot i)
    (b : LiveBinding H (Slot i)) (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (aligned : cs.AlignedRoster xs)
    (before : Entropy.Stream → Void IO.RealWorld) (ambient : Void IO.RealWorld → Prop)
    (native : EIO UInt64 Value) (a : Option Value)
    (positive : Entropy.iid {ω | ∃ u, LiveRegistry.atWorld (cs.set k ⟨i,⟨t,some b⟩⟩) u ∧ ambient u ∧
      native (before ω) = nativeSubmissionResponse a u} ≠ 0) :
    LiveRegistry.AlignedRoster (cs.set k ⟨i,⟨t,some b⟩⟩) xs ∧
    LiveRegistry.names (cs.set k ⟨i,⟨t,some b⟩⟩) = cs.names ∧
    ∃ ω u, LiveRegistry.atWorld (cs.set k ⟨i,⟨t,some b⟩⟩) u ∧ ambient u ∧
      native (before ω) = nativeSubmissionResponse a u := by
  refine ⟨aligned.setSlot entry t,cs.names_setSlot k i s t (some b) entry,?_⟩
  by_contra h
  apply positive
  have empty : {ω | ∃ u, LiveRegistry.atWorld (cs.set k ⟨i,⟨t,some b⟩⟩) u ∧ ambient u ∧
      native (before ω) = nativeSubmissionResponse a u} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun ω hu => h ⟨ω,hu⟩)
  rw [empty,measure_empty]

/-- Lift the selected child's joint kernel to the actual ABI call on the
    exact queryable returned in the startup roster. The unchanged cells
    must be framed in the same return world. The continuation proof does
    not assume independence of replies or identify distinct positions
    by comparing their host handles. -/
theorem LiveRegistry.rosterCall_protocol_step {X Q A R I H : Type} {Slot : I → Type}
    (cs : LiveRegistry H Slot)
    (xs : List Value) (k : Nat) (i : I) (s : Slot i) (b : LiveBinding H (Slot i))
    (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (aligned : cs.AlignedRoster xs) (p : PackedMeasurement)
    (child : I → Protocol X Q A) (x : X) (q : Q) (project : ∀ j, Slot j → (child j).State)
    (answer : Option Value → A) (before : Entropy.Stream → Void IO.RealWorld)
    (charge : R → I → Option R) (initial r : R) (ambient : Void IO.RealWorld → Prop)
    (frame : ∀ᵐ ω ∂Entropy.iid, ∀ a u, b.queryable.submit p (before ω) = submissionResponse a u →
      (cs.forget k).atWorld u ∧ ambient u)
    (localLaw : (submissionStepLaw b.mutex (b.queryable.submit p) before).push (fun (t,a) => (project i t,answer a)) =
      (child i).step x (project i s) q) :
    ∃ native : EIO UInt64 Value, rosterCall xs k p = some native ∧
      Law.push (fun ((t,a) : Slot i × Option Value) => Entropy.iid {ω | ∃ u,
        LiveRegistry.atWorld (cs.set k (Sigma.mk i ⟨t,some b⟩)) u ∧ ambient u ∧
        native (before ω) = nativeSubmissionResponse a u})
        (fun (t,a) => ((r,LiveRegistry.project (cs.set k (Sigma.mk i ⟨t,some b⟩)) project),some (.inr (answer a)))) =
          (concurrentProtocol child charge initial).step x (r,cs.project project) (.inr (k,q)) := by
  obtain ⟨hk,returned⟩ := aligned.returned entry
  refine ⟨_,rosterCall_at hk returned p,?_⟩
  simp only [adapt_submission_iff,← and_assoc]
  exact cs.routed_protocol_step k i s b entry p child x q project answer before charge initial r ambient frame localLaw

/-- Startup has exhausted the public roster. Later start requests are
    denied by the proof-side router without invoking a measurement. -/
theorem LiveRegistry.rosterStep_startDenied {I H X Q A : Type} {Slot : I → Type} [DecidableEq I]
    (cs : LiveRegistry H Slot) (ids : List I) (child : I → Protocol X Q A)
    (project : ∀ j, Slot j → (child j).State) (x : X) (i : I) :
    (concurrentProtocol child fixedRosterCharge ids).step x ([],cs.project project) (.inl i) =
      Law.dirac (([],cs.project project),none) := rfl

/-- A nonexistent position produces public denial, not the internal
    budget denial of a live child. No ABI call is selected. -/
theorem LiveRegistry.rosterStep_missing {I H X Q A : Type} {Slot : I → Type} [DecidableEq I]
    (cs : LiveRegistry H Slot) (xs : List Value) (k : Nat) (q : Q) (ids : List I)
    (aligned : cs.AlignedRoster xs) (missing : cs[k]? = none)
    (child : I → Protocol X Q A) (project : ∀ j, Slot j → (child j).State) (x : X) :
    (∀ p, rosterCall xs k p = none) ∧
    (concurrentProtocol child fixedRosterCharge ids).step x ([],cs.project project) (.inr (k,q)) =
      Law.dirac (([],cs.project project),none) := by
  have noCall := aligned.2 k
  rw [missing] at noCall
  exact ⟨fun _ => by simp [rosterCall,← noCall],by simp [concurrentProtocol,concurrentStep,LiveRegistry.project,missing]⟩

/-- An ordinary occurrence can replay its startup answer from the same
    draw. This is a proof-side read of the public value, not a new ABI
    call and not an additional invocation of the original measurement. -/
theorem LiveRegistry.rosterStep_replay {I H X Q A : Type} {Slot : I → Type} [DecidableEq I]
    (cs : LiveRegistry H Slot) (xs : List Value) (k : Nat) (q : Q) (ids : List I)
    (i : I) (s : Slot i) (aligned : cs.AlignedRoster xs)
    (entry : cs[k]? = some ⟨i,⟨s,none⟩⟩)
    (child : I → Protocol X Q A) (project : ∀ j, Slot j → (child j).State) (x : X) (a : A)
    (reply : (child i).step x (project i s) q = Law.dirac (project i s,a)) :
    (∀ p, rosterCall xs k p = none) ∧
    (concurrentProtocol child fixedRosterCharge ids).step x ([],cs.project project) (.inr (k,q)) =
      Law.dirac (([],cs.project project),some (.inr a)) := by
  have noCall := aligned.2 k
  rw [entry] at noCall
  have hh : (cs.project project)[k]? = some ⟨i,project i s⟩ := by
    simp [LiveRegistry.project,List.getElem?_map,entry]
  have ⟨hk,he⟩ := List.getElem?_eq_some_iff.mp hh
  refine ⟨fun _ => by simp [rosterCall,← noCall],?_⟩
  simp only [concurrentProtocol,concurrentStep,hh,reply,Law.dirac_push]
  rw [← he,List.set_getElem_self hk]

/-- Assemble the native list map and the joint startup/continuation
    refinement. Only the reachable execution obligations and child
    contracts remain: no equality of maps or full transcript laws is an
    input. `startup` must be the joint native observation and state law,
    not a fresh draw conditioned just on the released startup values. -/
theorem PackedMeasurement.listRoster_nativeStartupPrivacy [DecidableEq I] (s : PackedSpace)
    (p : I → {p : PackedMeasurement // p.input = s.kind}) (i j : I) (ids : List I)
    (distinct : (i::j::ids).Nodup) (r : PackedMeasurement)
    (made : PackedMeasurement.compose ((i::j::ids).map fun k => (p k).val) = .ok r)
    (space : r.inputSpace = s) (builtin : s.kind.Builtin)
    (child : I → Protocol (ValidInput s.domain) Q A)
    (leaves : ∀ k ∈ i::j::ids, ∀ d g (x y : ValidInput s.domain),
      (show s.kind.Meas Value from (p k).property ▸ (p k).val.value).map d = .ok g →
      MetricSpace.close s.domain s.metric x.val y.val d → RosterLeafPrivacy (child k) x y g)
    (d : Value) (raw : r.input.distance.denote) (decoded : d.readDistance r.input = .ok raw)
    (g : PrivacyGuarantee) (mapped : ffiMeasureMap r d = .ok (.mk .guarantee g))
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val
      (cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) space) (cast r.input.distance_eq.symm raw)))
    (read : I → Option Q) (native : Protocol (ValidInput s.domain) (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (startup : ValidInput s.domain → Law (List (Option A) × native.State))
    (project : native.State → ConcurrentState child (List I))
    (start : ∀ z, (startup z).push (fun (b,t) => (b,project t)) =
      (rosterStartupLaw child z read (i::j::ids)).push (fun (bs,ss) => (bs,([],ss))))
    (valid : ValidInput s.domain → List (Option A) → native.State →
      History (ConcurrentQuery I Q) (ConcurrentAnswer A) → Prop)
    (live : ∀ z b t, startup z (b,t) ≠ 0 → valid z b t [])
    (step : ∀ z b t h q, valid z b t h → (native.step z t q).push (fun a => (project a.1,a.2)) =
      (concurrentProtocol child fixedRosterCharge (i::j::ids)).step z (project t) q)
    (closed : ∀ z b t h q a, valid z b t h → native.step z t q a ≠ 0 → valid z b a.1 ((q,a.2)::h))
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    let view z := (startup z).bind fun (b,t) => (native.run z (later b) n t []).push (b, ·)
    g.Holds (view x) (view y) := by
  let cfg := concurrentProtocol child fixedRosterCharge (i::j::ids)
  have refines := PackedMeasurement.listRoster_viewRefines s p i j ids distinct r made space builtin child
    cfg.view (fun _ _ _ => rfl) leaves
  let requests := rosterStartupRequests read 0 (i::j::ids)
  let initial := rosterStartupVisible (A := A) read (i::j::ids)
  have eq z : (startup z).bind (fun (b,t) => (native.run z (later b) n t []).push (b, ·)) =
      cfg.startupView z requests initial later n :=
    native.startupView_refinement cfg z z (startup z) project requests initial
      ((start z).trans (rosterStartupStateLaw_visible child z read (i::j::ids)).symm)
      (valid z) (live z) (step z) (closed z) later n
  dsimp only
  rw [eq x,eq y]
  exact refines.native_startup_privacy d raw decoded mapped x y close requests initial later n

end OpenDP.Dynamic
