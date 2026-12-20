module

public import OpenDP.Core.Combinators
public import OpenDP.Accounting
public import OpenDP.Samplers.Bulk

@[expose] public section

set_option warningAsError true

namespace OpenDP

open Compact (Sampler)

/-- Postprocessing preserves every certificate retained by the accountant,
    including domination by its internal PLD. -/
theorem MultiDPAccountant.postprocess_sound {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) (p q : Sampler A) (f : A → B)
    (h : a.Holds p.law q.law) (hp : p.Normalized) (hq : q.Normalized) :
    a.Holds (Sampler.map f p).law (Sampler.map f q).law := by
  refine ⟨a.baseRepresentation.postprocess_sound p q f h.1 hp hq,?_⟩
  intro s hs
  obtain ⟨hv,hd⟩ := h.2 s hs
  refine ⟨hv,?_⟩
  intro c hc
  apply hockeyStick_le _ _ (Sampler.map_normalized _ _ hq) _ _ hc
  intro event
  simpa only [Sampler.map,mass_bind_pure] using
    (PLD.hockeyStick_event_le p.law q.law c (event ∘ f)).trans
      (add_le_add le_rfl (hd c hc))

section

open FloatLib.Floats.Formats.BinaryInterchange

/-- Preserve singleton certificates; an empty traversal costs zero privacy. -/
def compositionGuaranteeM [Monad F] (g : X → F PrivacyGuarantee) :
    List X → F PrivacyGuarantee
  | [] => pure (PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64))
  | x::xs => match xs with
    | [] => g x
    | _::_ => do
      let a ← g x
      let b ← compositionGuaranteeM g xs
      pure (a.product b)

abbrev compositionGuarantee (g : X → PrivacyGuarantee) :=
  compositionGuaranteeM (F := Id) g

theorem compositionGuaranteeM_map [Monad F] (f : X → Y) (g : Y → F PrivacyGuarantee) (xs : List X) :
    compositionGuaranteeM g (xs.map f) = compositionGuaranteeM (g ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change (do
        let a ← g (f x)
        let b ← compositionGuaranteeM g ((y :: ys).map f)
        pure (a.product b)) = (do
        let a ← g (f x)
        let b ← compositionGuaranteeM (g ∘ f) (y :: ys)
        pure (a.product b))
      rw [ih]

/-- A successful checked fold reads a successful map at every occurrence
    and returns the exact pure right fold of those values. The default is
    only a total extension outside the successful positions. -/
theorem compositionGuaranteeM_ok_iff (f : X → Except E PrivacyGuarantee) (ids : List X)
    (out : PrivacyGuarantee) :
    let cost := fun i => match f i with
      | .ok g => g
      | .error _ => PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64)
    compositionGuaranteeM f ids = .ok out ↔
      (∀ i ∈ ids, f i = .ok (cost i)) ∧ compositionGuarantee cost ids = out := by
  let cost := fun i => match f i with
    | .ok g => g
    | .error _ => PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64)
  change compositionGuaranteeM f ids = .ok out ↔ _ ∧ compositionGuarantee cost ids = out
  induction ids generalizing out with
  | nil =>
    change Except.ok (PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64)) = .ok out ↔
      (∀ i ∈ ([] : List X), f i = .ok (cost i)) ∧ PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64) = out
    simp
  | cons i ids ih =>
    cases ids with
    | nil => cases he : f i <;> simp [compositionGuaranteeM,he,cost]
    | cons j js =>
      cases he : f i with
      | error e => simp [compositionGuaranteeM,he,cost,Bind.bind,Except.bind]
      | ok g =>
        have hg : cost i = g := by simp [cost,he]
        change (do let a ← f i; let b ← compositionGuaranteeM f (j::js); pure (a.product b)) = .ok out ↔
          (∀ k ∈ i::j::js, f k = .ok (cost k)) ∧ (cost i).product (compositionGuarantee cost (j::js)) = out
        rw [hg]
        conv_lhs => rw [he]
        simp only [Bind.bind,Except.bind]
        constructor
        · intro done
          cases hs : compositionGuaranteeM f (j::js) with
          | error e => simp [hs] at done
          | ok val =>
            rw [hs] at done
            have ⟨all,eq⟩ := (ih val).mp hs
            refine ⟨?_,eq.symm ▸ Except.ok.inj done⟩
            intro k hk
            rcases List.mem_cons.mp hk with rfl | hk
            · simpa only [hg] using he
            · exact all k hk
        · rintro ⟨all,eq⟩
          have ret := (ih (compositionGuarantee cost (j::js))).mpr ⟨fun k hk => all k (List.mem_cons_of_mem _ hk),rfl⟩
          rw [ret]
          exact congrArg Except.ok eq

theorem composition_normalized (p : X → Sampler A) (xs : List X)
    (h : ∀ x ∈ xs, (p x).Normalized) : (Sampler.traverse p xs).Normalized := by
  induction xs with
  | nil =>
    unfold Sampler.Normalized
    rw [Sampler.traverse_nil]
    exact Sampler.pure_normalized _
  | cons x xs ih =>
    unfold Sampler.Normalized
    rw [Sampler.traverse_cons]
    exact Sampler.map_normalized _ _ (Sampler.pair_normalized _ _
      (h x (by simp)) (ih (fun y hy => h y (by simp [hy]))))

set_option maxHeartbeats 1000000 in
private theorem compositionGuarantee_sound (g : X → PrivacyGuarantee)
    (p q : X → Sampler A) (xs : List X)
    (hp : ∀ x ∈ xs, (p x).Normalized) (hq : ∀ x ∈ xs, (q x).Normalized)
    (h : ∀ x ∈ xs, (g x).Holds (p x).law (q x).law) :
    (compositionGuarantee g xs).Holds (Sampler.traverse p xs).law
      (Sampler.traverse q xs).law := by
  induction xs with
  | nil =>
    rw [Sampler.traverse_nil,Sampler.traverse_nil]
    exact PrivacyGuarantee.pureDP_sound _ _ _
      (MaxDivergence.reflexive _) (MaxDivergence.reflexive _)
  | cons x xs ih =>
    have hpx := hp x (by simp)
    have hqx := hq x (by simp)
    have hx := h x (by simp)
    have hp' : ∀ y ∈ xs, (p y).Normalized := fun y hy => hp y (by simp [hy])
    have hq' : ∀ y ∈ xs, (q y).Normalized := fun y hy => hq y (by simp [hy])
    have h' : ∀ y ∈ xs, (g y).Holds (p y).law (q y).law :=
      fun y hy => h y (by simp [hy])
    cases xs with
    | nil =>
      rw [Sampler.traverse_singleton, Sampler.traverse_singleton]
      exact (g x).postprocess_sound _ _ _ hx hpx hqx
    | cons y ys =>
      let r := Sampler.traverse p (y::ys)
      let s := Sampler.traverse q (y::ys)
      let b := (g x).product (compositionGuarantee g (y::ys))
      have hr : r.Normalized := composition_normalized p _ hp'
      have hs : s.Normalized := composition_normalized q _ hq'
      have htail := ih hp' hq' h'
      have lawPair (u : Sampler A) (v : Sampler (List A)) :
          (Sampler.pair u v).law = Law.product u.law v.law := by
        funext ab
        obtain ⟨a,as⟩ := ab
        exact Sampler.pair_law u v a as
      have hprod : b.Holds (Sampler.pair (p x) r).law (Sampler.pair (q x) s).law := by
        rw [lawPair,lawPair]
        exact PrivacyGuarantee.product_sound _ _ _ _ _ _ hx htail hpx hqx hr hs
      have hpost := b.postprocess_sound (Sampler.pair (p x) r) (Sampler.pair (q x) s)
        (fun (a,as) => a::as) hprod
        (Sampler.pair_normalized (p x) r hpx hr)
        (Sampler.pair_normalized (q x) s hqx hs)
      rw [Sampler.traverse_cons,Sampler.traverse_cons]
      exact hpost

/-- Fixed public numerical configuration for an independent compositor.
    This is not a privacy guarantee or an adaptive filter. -/
structure CompositionAccounting where
  orders : Array Numerics.Binary64
  pld : Option PLD.Grid := none

/-- Accumulate certificates without repeatedly converting PLDs back to
    profiles. A singleton is tabulated once, and the empty product is free. -/
def compositionAccountantM [Monad F] (config : CompositionAccounting)
    (g : X → F PrivacyGuarantee) : List X → F (MultiDPAccountant config.orders)
  | [] => pure ((PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64)).accountant
      config.orders config.pld)
  | x::xs => do
    let a := (← g x).accountant config.orders config.pld
    match xs with
    | [] => pure a
    | _::_ => pure (a.product (← compositionAccountantM config g xs))

abbrev compositionAccountant (config : CompositionAccounting) (g : X → PrivacyGuarantee) :=
  compositionAccountantM (F := Id) config g

set_option maxHeartbeats 1000000 in
theorem compositionAccountant_sound (config : CompositionAccounting)
    (g : X → PrivacyGuarantee) (p q : X → Sampler A) (xs : List X)
    (hp : ∀ x ∈ xs, (p x).Normalized) (hq : ∀ x ∈ xs, (q x).Normalized)
    (h : ∀ x ∈ xs, (g x).Holds (p x).law (q x).law) :
    (compositionAccountant config g xs).Holds (Sampler.traverse p xs).law
      (Sampler.traverse q xs).law := by
  induction xs with
  | nil =>
    rw [Sampler.traverse_nil,Sampler.traverse_nil]
    exact PrivacyGuarantee.accountant_sound _ _ _ _
      (PrivacyGuarantee.pureDP_sound _ _ _
        (MaxDivergence.reflexive _) (MaxDivergence.reflexive _))
      (Sampler.pure_normalized _) (Sampler.pure_normalized _) config.pld
  | cons x xs ih =>
    have hpx := hp x (by simp)
    have hqx := hq x (by simp)
    have hx := h x (by simp)
    have ha := (g x).accountant_sound config.orders _ _ hx hpx hqx config.pld
    have hp' : ∀ y ∈ xs, (p y).Normalized := fun y hy => hp y (by simp [hy])
    have hq' : ∀ y ∈ xs, (q y).Normalized := fun y hy => hq y (by simp [hy])
    have h' : ∀ y ∈ xs, (g y).Holds (p y).law (q y).law :=
      fun y hy => h y (by simp [hy])
    cases xs with
    | nil =>
      rw [Sampler.traverse_singleton,Sampler.traverse_singleton]
      exact ((g x).accountant config.orders config.pld).postprocess_sound _ _ _ ha hpx hqx
    | cons y ys =>
      let r := Sampler.traverse p (y::ys)
      let s := Sampler.traverse q (y::ys)
      let b := ((g x).accountant config.orders config.pld).product
        (compositionAccountant config g (y::ys))
      have hr : r.Normalized := composition_normalized p _ hp'
      have hs : s.Normalized := composition_normalized q _ hq'
      have htail := ih hp' hq' h'
      have lawPair (u : Sampler A) (v : Sampler (List A)) :
          (Sampler.pair u v).law = Law.product u.law v.law := by
        funext ab
        obtain ⟨a,as⟩ := ab
        exact Sampler.pair_law u v a as
      have hprod : b.Holds (Sampler.pair (p x) r).law (Sampler.pair (q x) s).law := by
        rw [lawPair,lawPair]
        exact MultiDPAccountant.product_sound _ _ _ _ _ _ ha htail hpx hqx hr hs
      have hpost := b.postprocess_sound (Sampler.pair (p x) r) (Sampler.pair (q x) s)
        (fun (a,as) => a::as) hprod
        (Sampler.pair_normalized (p x) r hpx hr)
        (Sampler.pair_normalized (q x) s hqx hs)
      rw [Sampler.traverse_cons,Sampler.traverse_cons]
      exact hpost

def compositionGuaranteeConfiguredM [Monad F] (config : Option CompositionAccounting)
    (g : X → F PrivacyGuarantee) (xs : List X) : F PrivacyGuarantee :=
  match config with
  | none => compositionGuaranteeM g xs
  | some config =>
    match xs with
    | [] => compositionGuaranteeM g xs
    | [x] => g x
    | _::_::_ => do
      let a ← compositionAccountantM config g xs
      pure a.representation

abbrev compositionGuaranteeConfigured (config : Option CompositionAccounting)
    (g : X → PrivacyGuarantee) :=
  compositionGuaranteeConfiguredM (F := Id) config g

theorem compositionGuaranteeConfigured_sound (config : Option CompositionAccounting)
    (g : X → PrivacyGuarantee) (p q : X → Sampler A) (xs : List X)
    (hp : ∀ x ∈ xs, (p x).Normalized) (hq : ∀ x ∈ xs, (q x).Normalized)
    (h : ∀ x ∈ xs, (g x).Holds (p x).law (q x).law) :
    (compositionGuaranteeConfigured config g xs).Holds (Sampler.traverse p xs).law
      (Sampler.traverse q xs).law := by
  cases config with
  | none => exact compositionGuarantee_sound g p q xs hp hq h
  | some config =>
    cases xs with
    | nil => exact compositionGuarantee_sound g p q [] hp hq h
    | cons x xs =>
      cases xs with
      | nil => exact compositionGuarantee_sound g p q [x] hp hq h
      | cons y ys =>
        exact (compositionAccountant config g (x::y::ys)).representation_sound _ _
          (compositionAccountant_sound config g p q _ hp hq h)
          (composition_normalized p _ hp) (composition_normalized q _ hq)


end

/-- Independent composition retains a flat list of computations. The
    projection lets verified callers retain their proof-bearing views
    without copying the list or introducing another composition rule. -/
def Internal.MeasurementProgram.composeUnchecked [Domain D] [Metric K] [MetricSpace D K] [Monad F] [Monad S]
    (domain : D) (metric : K) (hc : MetricSpace.compatible domain metric)
    (ms : List X) (get : X → Internal.MeasurementProgram D K A F S)
    (config : Option CompositionAccounting := none)
    (traverse : (X → S A) → List X → S (List A) := fun p xs => xs.mapM p) : Internal.MeasurementProgram D K (List A) F S where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  eval x := traverse (fun m => (get m).eval x) ms
  map d := compositionGuaranteeConfiguredM config (fun m => (get m).map d) ms

@[inline] def Internal.MeasurementProgram.compose [Domain D] [Metric K] [MetricSpace D K] [Monad F] [Monad S]
    (domain : D) (metric : K) (hc : MetricSpace.compatible domain metric)
    (ms : List X) (get : X → Internal.MeasurementProgram D K A F S)
    (_h : ∀ m ∈ ms, domain = (get m).inputDomain ∧ metric = (get m).inputMetric)
    (config : Option CompositionAccounting := none)
    (traverse : (X → S A) → List X → S (List A) := fun p xs => xs.mapM p) :
    Internal.MeasurementProgram D K (List A) F S :=
  Internal.MeasurementProgram.composeUnchecked domain metric hc ms get config traverse

/-- Verified list composition is a proof-bearing view of the same operation. -/
def composeMeasurementsCompatible [Domain D] [Metric K] [MetricSpace D K]
    (domain : D) (metric : K) (hc : MetricSpace.compatible domain metric)
    (ms : List (Measurement D K A Id Compact.Sampler))
    (h : ∀ m ∈ ms, domain = m.inputDomain ∧ metric = m.inputMetric)
    (config : Option CompositionAccounting := none) :
    Measurement D K (List A) Id Compact.Sampler where
  toProgram := Internal.MeasurementProgram.compose domain metric hc ms (·.toProgram) h config Sampler.traverse
  checked := fun _ _ => {
    normalized x hx := by
      change (Sampler.traverse (fun (m : Measurement D K A Id Compact.Sampler) => m.eval x) ms).Normalized
      exact composition_normalized _ _ fun m hm => m.normalized x ((h m hm).1 ▸ hx)
    private' x y d hx hy hxy := by
      change (compositionGuaranteeConfigured config (fun (m : Measurement D K A Id Compact.Sampler) => m.map d) ms).Holds
        (Sampler.traverse (fun (m : Measurement D K A Id Compact.Sampler) => m.eval x) ms).law
        (Sampler.traverse (fun (m : Measurement D K A Id Compact.Sampler) => m.eval y) ms).law
      apply compositionGuaranteeConfigured_sound
      · intro m hm
        exact m.normalized x ((h m hm).1 ▸ hx)
      · intro m hm
        exact m.normalized y ((h m hm).1 ▸ hy)
      · intro m hm
        have he := h m hm
        change MetricSpace.close domain metric x y d at hxy
        rw [he.1,he.2] at hxy
        exact m.private' x y d (he.1 ▸ hx) (he.1 ▸ hy) hxy
  }

/-- The inferred input space must be shared by every measurement.
    Reject empty input rather than inventing a space. -/
def composeMeasurements [Domain D] [Metric K] [MetricSpace D K]
    [DecidableEq D] [DecidableEq K] (ms : List (Measurement D K A Id Compact.Sampler))
    (config : Option CompositionAccounting := none) :
    Option (Measurement D K (List A) Id Compact.Sampler) :=
  match ms with
  | [] => none
  | m::_ =>
    if h : ∀ n ∈ ms, m.inputDomain = n.inputDomain ∧ m.inputMetric = n.inputMetric then
      some (composeMeasurementsCompatible m.inputDomain m.inputMetric m.inputCompatible ms h config)
    else none

/-- Recover the verified evaluation plan of a checked list composition. -/
theorem composeMeasurements_eval [Domain D] [Metric K] [MetricSpace D K]
    [DecidableEq D] [DecidableEq K] (ms : List (Measurement D K A Id Compact.Sampler))
    (m : Measurement D K (List A) Id Compact.Sampler) (h : composeMeasurements ms = some m)
    (x : Domain.Carrier D) : m.eval x = Sampler.traverse (fun (q : Measurement D K A Id Compact.Sampler) => q.eval x) ms := by
  cases ms with
  | nil => contradiction
  | cons q qs =>
    change (if h : ∀ n ∈ q::qs, q.inputDomain = n.inputDomain ∧ q.inputMetric = n.inputMetric then
      some (composeMeasurementsCompatible q.inputDomain q.inputMetric q.inputCompatible (q::qs) h)
      else none) = some m at h
    split at h
    · cases h
      rfl
    · contradiction

end OpenDP
