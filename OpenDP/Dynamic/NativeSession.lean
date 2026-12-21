module

public import OpenDP.Dynamic.Release
public import OpenDP.Probability.Conditioning
public import OpenDP.Samplers.EntropyLaw
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import all Init.System.IO
import all Init.System.ST

@[expose] public section

/-! The contextual law for normalized discrete releases in a live buffered session.
The ideal streams are coupled to IO worlds by `Opened`; no probability measure on
worlds, OS entropy guarantee, or callback correctness is assumed implicitly. -/

open MeasureTheory Set OpenDP.Entropy
open scoped ENNReal

set_option warningAsError true

namespace OpenDP.Dynamic.NativeSession

variable {A B C Ω : Type}

theorem release_bind_assoc (r : Release A) (f : A → Release B) (g : B → Release C) :
    (r >>= f) >>= g = r >>= fun a => f a >>= g := by
  funext h c w
  change EST.bind (EST.bind (r h c) (fun z => f z.1 h z.2))
    (fun z => g z.1 h z.2) w =
    EST.bind (r h c) (fun z => EST.bind (f z.1 h z.2) (fun b => g b.1 h b.2)) w
  unfold EST.bind
  cases r h c w <;> rfl

theorem releaseLawfulMonad : LawfulMonad Release := .mk'
  (id_map := fun r => by
    funext h c w
    change EST.bind (r h c) (fun z => EST.pure (z.1, z.2)) w = _
    unfold EST.bind
    cases r h c w <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := release_bind_assoc)
  (map_const := fun _ _ => rfl)

noncomputable def normalized (p : Compact.Sampler A) (hp : p.Normalized) : PMF A :=
  ⟨p.law, CompleteLattice.summable.hasSum_iff.mpr hp⟩

theorem normalized_bind (p : Compact.Sampler A) (f : A → Compact.Sampler B)
    (hp : p.Normalized) (hf : ∀ a, (f a).Normalized) :
    normalized (p.bind f) (p.normalized_bind f hp hf) =
      (normalized p hp).bind (fun a => normalized (f a) (hf a)) := by
  apply Subtype.ext
  exact p.bind_law f

/-- O specifies a complete experiment, including allowed starting states.
    Realizes tests a fragment against all continuations that meet O. -/
abbrev Observer (M : Type → Type) := {T : Type} → M T → PMF T → Prop

def Realizes {M : Type → Type} [Monad M] (O : Observer M) (r : M A) (p : PMF A) : Prop :=
  ∀ {T : Type} (k : A → M T) (q : A → PMF T),
    (∀ a, O (k a) (q a)) → O (r >>= k) (p.bind q)

variable {O : Observer Release}
theorem seq {r : Release A} {p : PMF A} {f : A → Release B} {q : A → PMF B}
    (hr : Realizes O r p) (hf : ∀ a, Realizes O (f a) (q a)) :
    Realizes O (r >>= f) (p.bind q) := by
  intro T k l hk
  rw [release_bind_assoc, PMF.bind_bind]
  exact hr _ _ (fun a => hf a k l hk)

theorem ret (a : A) : Realizes O (pure a) (PMF.pure a) := by
  intro T k q hk
  rw [PMF.pure_bind]
  exact hk a

theorem Realizes.map {r : Release A} {p : PMF A} (hr : Realizes O r p) (f : A → B) :
    Realizes O (f <$> r) (p.map f) :=
  seq hr (fun a => ret (f a))

theorem close {r : Release A} {p : PMF A} (hr : Realizes O r p)
    (stop : ∀ a : A, O (pure a) (PMF.pure a)) : O r p := by
  have h := hr pure PMF.pure stop
  rw [PMF.bind_pure] at h
  have hid : (r >>= pure) = r := by
    funext h c w
    change EST.bind (r h c) (fun z => EST.pure (z.1,z.2)) w = _
    unfold EST.bind
    cases r h c w <;> rfl
  rwa [hid] at h

variable [MeasurableSpace Ω]

abbrev World := Void IO.RealWorld
abbrev Bytes := List Sampling.Byte
abbrev Guard := Stream → World → Prop

/-- Ghost state describes the native and external entropy remaining at a call.
    The logical position can lag the actual read head. -/
structure Frame where
  handle : IO.FS.Handle
  cursor : Compact.Cursor
  world : World
  src : Stream
  used : Nat
  fetched : Nat
  offset : Nat → World → Prop
  host : Stream

def Frame.ready (g : Guard) (s : Frame) : Prop :=
  Reads s.handle s.src (fun j w => s.offset j w ∧ g s.host w) ∧
  CursorAt s.src s.used s.fetched s.cursor ∧ s.offset s.fetched s.world ∧ g s.host s.world

def block (D : Set Ω) (s : Ω → Frame) (xs ys : Bytes) : Set Ω :=
  {z | z ∈ D ∧ slice (s z).src (s z).used xs.length = xs ∧
    slice (s z).host 0 ys.length = ys}

/-- D records a history. The joint cylinder law uses unnormalized mass,
    including when D has probability zero. -/
structure Good (μ : Measure Ω) (g : Guard) (D : Set Ω) (s : Ω → Frame) : Prop where
  measurable : MeasurableSet D
  ready : ∀ᵐ z ∂μ, z ∈ D → (s z).ready g
  law : ∀ xs ys, MeasurableSet (block D s xs ys) ∧
    μ (block D s xs ys) = μ D * Sampling.weight xs * Sampling.weight ys

/-- An effect that changes only the world and its offset witness leaves
    every residual-source cylinder intact. Its primitive frame proof must
    supply readiness at the new world, possibly under a new guard. -/
theorem Good.reworld {μ : Measure Ω} {g g' : Guard} {D : Set Ω} {s : Ω → Frame}
    (h : Good μ g D s) (world : Ω → World) (offset : Ω → Nat → World → Prop)
    (ready : ∀ᵐ z ∂μ, z ∈ D → Frame.ready g' {s z with world := world z, offset := offset z}) :
    Good μ g' D (fun z => {s z with world := world z, offset := offset z}) :=
  ⟨h.measurable,ready,h.law⟩

#print axioms Good.reworld

def passes (r : Release A) (s : Frame) (test : A → Bool) : Prop :=
  ∃ a d u, r s.handle s.cursor s.world = .ok (a,d) u ∧ test a = true

/-- Every observable event has a measurable representative and its
    unconditional mass. The constant true test also requires a.s. success. -/
def observe (μ : Measure Ω) (g : Guard) : Observer Release :=
  fun r p => ∀ D s, Good μ g D s → ∀ test,
    ∃ M : Set Ω, MeasurableSet M ∧ M ⊆ D ∧ μ M = μ D * (p.map test) true ∧
      ∀ᵐ z ∂μ, z ∈ D → (z ∈ M ↔ passes r (s z) test)

variable {μ : Measure Ω} {g : Guard} {D : Set Ω} {s : Ω → Frame}

theorem stop (a : A) : observe μ g (pure a) (PMF.pure a) := by
  intro D s good test
  have eq (z : Ω) : passes (pure a) (s z) test ↔ test a = true := by
    constructor
    · rintro ⟨b,d,u,he,hb⟩
      change EST.Out.ok (a,(s z).cursor) (s z).world = EST.Out.ok (b,d) u at he
      cases he
      exact hb
    · exact fun h => ⟨a,_,_,rfl,h⟩
  cases e : test a with
  | false =>
    refine ⟨∅, MeasurableSet.empty, empty_subset _, by simp [PMF.pure_map, e], ?_⟩
    exact Filter.Eventually.of_forall fun z _ => by simp [eq, e]
  | true =>
    refine ⟨D, good.measurable, Subset.rfl, by simp [PMF.pure_map, e], ?_⟩
    exact Filter.Eventually.of_forall fun z hz => by simp [eq, e, hz]

/-- A successful action threads exactly its returned cursor and world.
    The proof can update the ghost state, but cannot change the handle. -/
def goes (r : Release A) (s : Frame) (a : A) (t : Frame) : Prop :=
  t.handle = s.handle ∧ r s.handle s.cursor s.world = .ok (a,t.cursor) t.world

theorem passes_bind {r : Release A} {s t : Frame} {a : A} (h : goes r s a t)
    (k : A → Release B) (test : B → Bool) :
    passes (r >>= k) s test ↔ passes (k a) t test := by
  unfold passes
  change (∃ b d u, EST.bind (r s.handle s.cursor)
    (fun z => k z.1 s.handle z.2) s.world = .ok (b,d) u ∧ test b = true) ↔ _
  unfold EST.bind
  rw [h.2, h.1]

variable [IsProbabilityMeasure μ]

private theorem ae_cover {I : Type} [Countable I] (part : I → Set Ω)
    (sub : ∀ i, part i ⊆ D) (meas : ∀ i, MeasurableSet (part i))
    (total : μ (⋃ i, part i) = μ D) :
    ∀ᵐ z ∂μ, z ∈ D → ∃ i, z ∈ part i := by
  have hzero : μ (D \ ⋃ i, part i) = 0 := by
    rw [measure_sdiff (iUnion_subset sub) (MeasurableSet.iUnion meas).nullMeasurableSet
      (measure_ne_top _ _), total, tsub_self]
  rw [ae_iff]
  apply measure_mono_null _ hzero
  intro z hz
  simp only [mem_ofPred_eq, not_imp] at hz
  exact ⟨hz.1, fun h => hz.2 (mem_iUnion.mp h)⟩

#print axioms ae_cover

/-- Split only on the current operation. The branches contain no facts
    about the continuation. Native branches will be successful traces. -/
private theorem split_law {I : Type} [Countable I] (_good : Good μ g D s)
    {r : Release A} {p : PMF A}
    (val : I → A) (part : I → Set Ω) (sub : ∀ i, part i ⊆ D)
    (dis : Pairwise (fun i j => Disjoint (part i) (part j)))
    (mass : ∀ f : A → ℝ≥0∞, (∑' i, μ (part i) * f (val i)) =
      μ D * ∑' a, p a * f a)
    (next : ∀ i, ∃ t, Good μ g (part i) t ∧
      ∀ᵐ z ∂μ, z ∈ part i → goes r (s z) (val i) (t z))
    (k : A → Release B) (q : A → PMF B) (hk : ∀ i, observe μ g (k (val i)) (q (val i)))
    (test : B → Bool) :
    ∃ M : Set Ω, MeasurableSet M ∧ M ⊆ D ∧ μ M = μ D * ((p.bind q).map test) true ∧
      ∀ᵐ z ∂μ, z ∈ D → (z ∈ M ↔ passes (r >>= k) (s z) test) := by
  choose t gt step using next
  have meas : ∀ i, MeasurableSet (part i) := fun i => (gt i).measurable
  have total : μ (⋃ i, part i) = μ D := by
    rw [measure_iUnion dis meas]
    simpa only [mul_one, PMF.tsum_coe] using mass (fun _ => 1)
  have cover := ae_cover part sub meas total
  choose M hm sm prob event using fun i => hk i (part i) (t i) (gt i) test
  refine ⟨⋃ i, M i, MeasurableSet.iUnion hm, iUnion_subset fun i => (sm i).trans (sub i), ?_, ?_⟩
  · rw [measure_iUnion (fun i j h => (dis h).mono (sm i) (sm j)) hm,
      PMF.map_bind, PMF.bind_apply]
    exact (tsum_congr prob).trans (mass fun a => ((q a).map test) true)
  · filter_upwards [cover, ae_all_iff.mpr step, ae_all_iff.mpr event] with z hit go ev hz
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      exact (passes_bind (go i (sm i hi)) k test).mpr ((ev i (sm i hi)).mp hi)
    · intro he
      obtain ⟨i,hi⟩ := hit hz
      exact ⟨i,(ev i hi).mpr ((passes_bind (go i hi) k test).mp he)⟩

/-- The nth retry stage reports a value only if the first acceptance is at n.
    Exhausted stages are represented by `none`, not by a public runtime error. -/
noncomputable def retryStageLaw (p : PMF (Sum A Unit)) : Nat → PMF (Option A)
  | 0 => p.map (Sum.elim some (fun _ => none))
  | n+1 => p.bind (Sum.elim (fun _ => PMF.pure none) (fun _ => retryStageLaw p n))

theorem retryStageLaw_some (p : PMF (Sum A Unit)) (n : Nat) (a : A) :
    retryStageLaw p n (some a) = p (.inr ())^n * p (.inl a) := by
  classical
  induction n with
  | zero =>
    rw [retryStageLaw, PMF.map_apply, pow_zero, one_mul]
    rw [tsum_eq_single (.inl a)]
    · simp
    · intro b hb
      cases b with
      | inl b => simp_all [eq_comm]
      | inr b => simp
  | succ n ih =>
    rw [retryStageLaw, PMF.bind_apply, tsum_eq_single (.inr ())]
    · simp only [Sum.elim_inr, ih, pow_succ', mul_assoc]
    · intro b hb
      cases b with
      | inl b => simp [PMF.pure_apply]
      | inr b => cases b; exact (hb rfl).elim

/-- The shared conditioned law packaged as a PMF for continuation proofs. -/
noncomputable def retryLaw (p : PMF (Sum A Unit)) (hp : p (.inr ()) < 1) : PMF A :=
  ⟨conditionAccepted p, CompleteLattice.summable.hasSum_iff.mpr (conditionAccepted_probability p p.tsum_coe hp)⟩

theorem retryLaw_apply (p : PMF (Sum A Unit)) (hp : p (.inr ()) < 1) (a : A) :
    retryLaw p hp a = p (.inl a) * (1 - p (.inr ()))⁻¹ := rfl

private theorem retryLaw_eq_sum (p : PMF (Sum A Unit)) (hp : p (.inr ()) < 1) (a : A) :
    (∑' n, retryStageLaw p n (some a)) = retryLaw p hp a := by
  simp only [retryStageLaw_some]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric,retryLaw_apply,mul_comm]

private def stageContinuation (k : A → Release B) : Option A → Release (Option B)
  | none => pure none
  | some a => some <$> k a

private noncomputable def stageContinuationLaw (q : A → PMF B) : Option A → PMF (Option B)
  | none => PMF.pure none
  | some a => (q a).map some

private def stageTest (test : B → Bool) : Option B → Bool := fun b => b.any test

private theorem passes_map (r : Release A) (s : Frame) (f : A → B) (test : B → Bool) :
    passes (f <$> r) s test ↔ passes r s (test ∘ f) := by
  change (∃ b d u, EST.bind (r s.handle s.cursor) (fun ad => EST.pure (f ad.1,ad.2)) s.world =
      .ok (b,d) u ∧ test b = true) ↔ _
  unfold passes EST.bind
  cases r s.handle s.cursor s.world with
  | error e u => simp
  | ok ad u =>
    obtain ⟨a,d⟩ := ad
    constructor
    · rintro ⟨b,e,v,he,hb⟩
      cases he
      exact ⟨a,d,u,rfl,hb⟩
    · rintro ⟨b,e,v,he,hb⟩
      cases he
      exact ⟨f a,d,u,rfl,hb⟩

private theorem stagePasses_iff (r : Release (Option A)) (s : Frame) (k : A → Release B)
    (test : B → Bool) : passes (r >>= stageContinuation k) s (stageTest test) ↔
      ∃ a d u, r s.handle s.cursor s.world = .ok (some a,d) u ∧
        passes (k a) {s with cursor := d, world := u} test := by
  cases hr : r s.handle s.cursor s.world with
  | error e w => simp [passes,releaseBind_apply,hr]
  | ok z w =>
    obtain ⟨a,d⟩ := z
    let t := {s with cursor := d, world := w}
    rw [passes_bind (r := r) (s := s) (t := t) (a := a) ⟨rfl,hr⟩]
    cases a with
    | none => simp [stageContinuation,passes,releasePure_apply,stageTest]
    | some a =>
      rw [stageContinuation,passes_map]
      constructor
      · exact fun h => ⟨a,d,w,rfl,h⟩
      · rintro ⟨b,e,v,he,hb⟩
        cases he
        exact hb

private theorem stageEvent_mass (p : PMF (Sum A Unit)) (hp : p (.inr ()) < 1)
    (q : A → PMF B) (test : B → Bool) :
    (∑' n, ((retryStageLaw p n).bind (stageContinuationLaw q) |>.map (stageTest test)) true) =
      ((retryLaw p hp).bind q |>.map test) true := by
  simp only [PMF.map_bind, PMF.bind_apply]
  have h (n : Nat) :
      (∑' a, retryStageLaw p n a * ((stageContinuationLaw q a).map (stageTest test)) true) =
        ∑' a, retryStageLaw p n (some a) * ((q a).map test) true := by
    rw [← (Equiv.optionEquivSumPUnit.{0,0} A).symm.tsum_eq,
      Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
    simp [stageContinuationLaw,PMF.map_comp,Function.comp_def,stageTest,PMF.pure_map,PMF.pure_apply]
  simp only [h]
  rw [tsum_comm]
  apply tsum_congr
  intro a
  rw [ENNReal.tsum_mul_right,retryLaw_eq_sum]

omit [IsProbabilityMeasure μ] in
private theorem observe_map {r : Release A} {p : PMF A} (hr : observe μ g r p)
    (f : A → B) : observe μ g (f <$> r) (p.map f) := by
  intro D s good test
  obtain ⟨M,hm,sub,mass,ev⟩ := hr D s good (test ∘ f)
  refine ⟨M,hm,sub,by rw [PMF.map_comp]; exact mass,?_⟩
  filter_upwards [ev] with z hz hd
  exact (hz hd).trans (passes_map r (s z) f test).symm

omit [IsProbabilityMeasure μ] in
private theorem stageEvents (good : Good μ g D s)
    {p : PMF (Sum A Unit)} (hp : p (.inr ()) < 1) (stage : Nat → Release (Option A))
    (hs : ∀ n, Realizes (observe μ g) (stage n) (retryStageLaw p n))
    (hexcl : ∀ n m (f : Frame) a b d e w u,
      stage n f.handle f.cursor f.world = .ok (some a,d) w →
      stage m f.handle f.cursor f.world = .ok (some b,e) u → n = m)
    (k : A → Release B) (q : A → PMF B) (hk : ∀ a, observe μ g (k a) (q a)) (test : B → Bool) :
    ∃ M : Set Ω, MeasurableSet M ∧ M ⊆ D ∧ μ M = μ D * (((retryLaw p hp).bind q).map test) true ∧
      ∀ᵐ z ∂μ, z ∈ D → (z ∈ M ↔ ∃ n, passes (stage n >>= stageContinuation k) (s z) (stageTest test)) := by
  classical
  have cont : ∀ a, observe μ g (stageContinuation k a) (stageContinuationLaw q a) := by
    intro a
    cases a with
    | none => exact stop none
    | some a => exact observe_map (hk a) some
  choose M hm sub mass ev using fun n => hs n _ _ cont D s good (stageTest test)
  refine ⟨⋃ n, M n,MeasurableSet.iUnion hm,iUnion_subset sub,?_,?_⟩
  · rw [measure_iUnion₀ _ (fun n => (hm n).nullMeasurableSet)]
    · rw [tsum_congr mass,ENNReal.tsum_mul_left,stageEvent_mass]
    · intro n m hnm
      have hnull : ∀ᵐ z ∂μ, z ∉ M n ∩ M m := by
        filter_upwards [ev n,ev m] with z hn hm hz
        obtain ⟨a,d,u,ha,_⟩ := (stagePasses_iff ..).mp ((hn (sub n hz.1)).mp hz.1)
        obtain ⟨b,e,v,hb,_⟩ := (stagePasses_iff ..).mp ((hm (sub m hz.2)).mp hz.2)
        exact hnm (hexcl n m (s z) a b d e u v ha hb)
      change μ (M n ∩ M m) = 0
      simpa [not_not] using ae_iff.mp hnull
  · filter_upwards [ae_all_iff.mpr ev] with z hz hd
    simp only [mem_iUnion]
    exact exists_congr fun n => hz n hd

/-- Exact acceptance stages are disjoint and their masses sum to one. If the
    actual runner agrees on each successful stage, it realizes the normalized
    accepted law in every continuation. No bound on the number of retries is needed. -/
theorem retry_realizes {r : Release A} {p : PMF (Sum A Unit)} (hp : p (.inr ()) < 1)
    (stage : Nat → Release (Option A))
    (hs : ∀ n, Realizes (observe μ g) (stage n) (retryStageLaw p n))
    (hexcl : ∀ n m (f : Frame) a b d e w u,
      stage n f.handle f.cursor f.world = .ok (some a,d) w →
      stage m f.handle f.cursor f.world = .ok (some b,e) u → n = m)
    (hrun : ∀ n (f : Frame) a d u,
      stage n f.handle f.cursor f.world = .ok (some a,d) u →
      r f.handle f.cursor f.world = .ok (a,d) u) :
    Realizes (observe μ g) r (retryLaw p hp) := by
  intro B k q hk D s good test
  obtain ⟨C,hC,subC,massC,evC⟩ := stageEvents good hp stage hs hexcl pure PMF.pure stop (fun _ => true)
  have cover : ∀ᵐ z ∂μ, z ∈ D → z ∈ C := by
    have hm : μ C = μ D := by simpa [PMF.bind_pure,PMF.map_const,PMF.pure_apply] using massC
    exact (ae_eq_of_subset_of_measure_ge subC hm.ge hC.nullMeasurableSet (measure_ne_top _ _)).symm.mono
      fun _ h => h.mp
  obtain ⟨M,hM,sub,mass,ev⟩ := stageEvents good hp stage hs hexcl k q hk test
  refine ⟨M,hM,sub,mass,?_⟩
  filter_upwards [cover,evC,ev] with z hc ec e hd
  rw [e hd]
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨a,d,u,ha,hk'⟩ := (stagePasses_iff ..).mp hn
    have go : goes r (s z) a {s z with cursor := d, world := u} := ⟨rfl,hrun n (s z) a d u ha⟩
    exact (passes_bind go k test).mpr hk'
  · intro h
    obtain ⟨n,hn⟩ := (ec hd).mp (hc hd)
    obtain ⟨a,d,u,ha,_⟩ := (stagePasses_iff ..).mp hn
    have go : goes r (s z) a {s z with cursor := d, world := u} := ⟨rfl,hrun n (s z) a d u ha⟩
    exact ⟨n,(stagePasses_iff ..).mpr ⟨a,d,u,ha,(passes_bind go k test).mp h⟩⟩

private theorem slice_both (w : Stream) (j : Nat) (x y : Bytes) :
    slice w j (x ++ y).length = x ++ y ↔
    slice w j x.length = x ∧ slice w (j + x.length) y.length = y := by
  rw [List.length_append, ← slice_append]
  exact ⟨fun h => List.append_inj h (slice_length ..),
    fun ⟨h,k⟩ => by rw [h,k]⟩

private theorem prefix_of {w : Stream} {j : Nat} {x y : Bytes}
    (hx : slice w j x.length = x) (hy : slice w j y.length = y)
    (hle : x.length ≤ y.length) : x <+: y := by
  have len : x.length + (y.length - x.length) = y.length := by omega
  exact ⟨_, by simpa only [hx,hy,len] using slice_append w j x.length (y.length-x.length)⟩

omit [MeasurableSpace Ω] in
private theorem trace_disjoint (p : Compact.Sampler A) (D : Set Ω) (s : Ω → Frame) :
    Pairwise (fun i j : Σ a, Sampling.Trace p.logical a =>
      Disjoint (block D s i.2.val []) (block D s j.2.val [])) := by
  intro i j hne
  apply Set.disjoint_left.mpr
  intro z hi hj
  apply hne
  have free := Sampling.successful_prefixFree p.logical p.logical_causal
  apply (Sampling.successfulEquiv p.logical).injective
  apply Subtype.ext
  rcases le_total i.2.val.length j.2.val.length with h | h
  · exact free _ ⟨i.1,i.2.property⟩ _ ⟨j.1,j.2.property⟩ (prefix_of hi.2.1 hj.2.1 h)
  · exact (free _ ⟨j.1,j.2.property⟩ _ ⟨i.1,i.2.property⟩ (prefix_of hj.2.1 hi.2.1 h)).symm

omit [IsProbabilityMeasure μ] in
/-- Construct the new physical frame on a native trace. It keeps prefetched
    bytes. Only the logical cursor advances by exactly the trace length. -/
private theorem after_trace {r : Release A} {p : Compact.Sampler A}
    (follow : Follows r p.logical) (good : Good μ g D s)
    (a : A) (u : Sampling.Trace p.logical a) :
    ∃ t, Good μ g (block D s u.val []) t ∧
      ∀ᵐ z ∂μ, z ∈ block D s u.val [] → goes r (s z) a (t z) := by
  classical
  let P (z : Ω) := (s z).ready g ∧ z ∈ block D s u.val []
  let advance (z : Ω) (c : Compact.Cursor) (w : World) (k : Nat) : Frame :=
    {s z with cursor := c, world := w, fetched := k, used := (s z).used + u.val.length}
  have step (z : Ω) : ∃ c w k, P z → (advance z c w k).ready g ∧
      goes r (s z) a (advance z c w k) := by
    by_cases hz : P z
    · obtain ⟨reads,cur,off,host⟩ := hz.1
      obtain ⟨c,w,k,he,_,hc,hw⟩ := follow _ _ _ reads _ _ _ _ cur ⟨off,host⟩ a u hz.2.2.1
      exact ⟨c,w,k,fun _ => ⟨⟨reads,hc,hw⟩,rfl,he⟩⟩
    · exact ⟨(s z).cursor,(s z).world,0,fun h => (hz h).elim⟩
  choose c w k step using step
  let t (z : Ω) := advance z (c z) (w z) (k z)
  have action : ∀ᵐ z ∂μ, z ∈ block D s u.val [] → (t z).ready g ∧ goes r (s z) a (t z) :=
    good.ready.mono fun z hz h => step z ⟨hz h.1,h⟩
  refine ⟨t,⟨(good.law _ _).1,action.mono fun _ h hz => (h hz).1,?_⟩,
    action.mono fun _ h hz => (h hz).2⟩
  intro x y
  have eq : block (block D s u.val []) t x y = block D s (u.val ++ x) y := by
    ext z
    simp only [block, mem_ofPred_eq, t, advance, slice_both, List.length_nil, slice_zero]
    tauto
  rw [eq, (good.law u.val []).2, (good.law (u.val ++ x) y).2, Sampling.weight_append]
  exact ⟨(good.law _ _).1, by simp [Sampling.weight, mul_assoc]⟩

omit [IsProbabilityMeasure μ] in
/-- The successful native traces have the sampler's exact weighted mass,
    relative to any history carrying the joint residual law. -/
theorem trace_mass (p : Compact.Sampler A) (good : Good μ g D s) (f : A → ℝ≥0∞) :
    (∑' i : Σ a, Sampling.Trace p.logical a, μ (block D s i.2.val []) * f i.1) =
      μ D * ∑' a, p.law a * f a := by
  rw [tsum_sigma', ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro a
  change _ = μ D * ((∑' t : Sampling.Trace p.logical a, Sampling.weight t.val) * f a)
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro t
  rw [(good.law _ _).2]
  simp [Sampling.weight, mul_assoc]

/-- Normalization covers the history almost surely by disjoint native
    trace cylinders. No extra conditioning is needed, even at mass zero. -/
theorem trace_cover {p : Compact.Sampler A} (hp : p.Normalized) (good : Good μ g D s) :
    ∀ᵐ z ∂μ, z ∈ D → ∃ i : Σ a, Sampling.Trace p.logical a, z ∈ block D s i.2.val [] := by
  let I := Σ a, Sampling.Trace p.logical a
  let _ : Countable I := (Sampling.successfulEquiv p.logical).injective.countable
  let part (i : I) := block D s i.2.val []
  have total : μ (⋃ i, part i) = μ D := by
    rw [measure_iUnion (trace_disjoint p D s) (fun i => (good.law i.2.val []).1)]
    have mass := trace_mass p good (fun _ => 1)
    simp only [mul_one] at mass
    rw [mass,show (∑' a, p.law a) = 1 from hp,mul_one]
  exact ae_cover part (fun _ _ hz => hz.1) (fun i => (good.law i.2.val []).1) total

#print axioms trace_mass
#print axioms trace_cover

/-- Glue continuation events measured on the exact residual trace
    cylinders. The continuation's mass can depend on the observed outcome
    but does not depend on the physical trace used to realize it. The result
    supplies a measurable representative for another application upstream. -/
theorem trace_continue {p : Compact.Sampler A} (hp : p.Normalized) (good : Good μ g D s)
    (event : Set Ω) (tail : A → ℝ≥0∞)
    (agrees : ∀ a (u : Sampling.Trace p.logical a),
      ∃ M : Set Ω, MeasurableSet M ∧ M ⊆ block D s u.val [] ∧
        μ M = μ (block D s u.val []) * tail a ∧
        (∀ᵐ z ∂μ, z ∈ block D s u.val [] → (z ∈ event ↔ z ∈ M))) :
    ∃ M : Set Ω, MeasurableSet M ∧ M ⊆ D ∧
      μ M = μ D * (∑' a, p.law a * tail a) ∧ M =ᵐ[μ] D ∩ event := by
  let I := Σ a, Sampling.Trace p.logical a
  let _ : Countable I := (Sampling.successfulEquiv p.logical).injective.countable
  choose part meas sub mass eventEq using fun i : I => agrees i.1 i.2
  refine ⟨⋃ i, part i,MeasurableSet.iUnion meas,iUnion_subset fun i z h => (sub i h).1,?_,?_⟩
  · rw [measure_iUnion (fun i j hn => (trace_disjoint p D s hn).mono (sub i) (sub j)) meas]
    exact (tsum_congr mass).trans (trace_mass p good tail)
  · filter_upwards [trace_cover hp good,ae_all_iff.mpr eventEq] with z cover ok
    simp only [Set.mem_inter_iff,Set.mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨(sub i hi).1,(ok i (sub i hi)).mpr hi⟩
    · rintro ⟨hd,he⟩
      obtain ⟨i,hi⟩ := cover hd
      exact ⟨i,(ok i hi).mp he⟩

#print axioms trace_continue

/-- Transfer any event read from the actual return to the sampler law on
    the current history. The trace correspondence, not an independently
    chosen experiment, determines which return satisfies the event. -/
theorem trace_event {p : Compact.Sampler A} (hp : p.Normalized) (good : Good μ g D s)
    (event : Set Ω) (test : A → Prop) [DecidablePred test]
    (agrees : ∀ a (u : Sampling.Trace p.logical a),
      ∀ᵐ z ∂μ, z ∈ block D s u.val [] → (z ∈ event ↔ test a)) :
    μ (D ∩ event) = μ D * ∑' a, if test a then p.law a else 0 := by
  obtain ⟨M,_,_,mass,eq⟩ := trace_continue hp good event (fun a => if test a then 1 else 0) (by
    intro a tr
    by_cases h : test a
    · exact ⟨_,(good.law tr.val []).1,Subset.rfl,by simp [h],
        (agrees a tr).mono fun _ he hz => (he hz).trans (by simp [h,hz])⟩
    · exact ⟨∅,MeasurableSet.empty,empty_subset _,by simp [h],
        (agrees a tr).mono fun _ he hz => (he hz).trans (by simp [h])⟩)
  rw [← measure_congr eq,mass]
  congr 1
  apply tsum_congr
  intro a
  by_cases h : test a <;> simp [h]

#print axioms trace_event

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- Lift a deterministic, no-draw frame transition (such as denial or a
    report) into the trace interface without introducing an entropy read. -/
theorem pure_trace_frame (a b : A) (tr : Sampling.Trace (Compact.Sampler.pure a).logical b) :
    b = a ∧ block D s tr.val [] = D := by
  have ret := tr.property
  change some (a,(Compact.cursor tr.val).view) = some (b,[]) at ret
  rw [Compact.view_cursor] at ret
  have eq := Option.some.inj ret
  refine ⟨(congrArg Prod.fst eq).symm,?_⟩
  have empty := congrArg Prod.snd eq
  change tr.val = [] at empty
  rw [empty]
  ext z
  simp [block,slice_zero]

#print axioms pure_trace_frame

/-- Each successful trace provides a ready frame at the returned cursor
    and world. The normalized sampler covers the history almost surely. -/
theorem follows_ready {r : Release A} {p : Compact.Sampler A}
    (follow : Follows r p.logical) (hp : p.Normalized) (good : Good μ g D s) :
    ∀ᵐ z ∂μ, z ∈ D → ∃ a t, goes r (s z) a t ∧ t.ready g := by
  let I := Σ a, Sampling.Trace p.logical a
  let _ : Countable I := (Sampling.successfulEquiv p.logical).injective.countable
  let part (i : I) := block D s i.2.val []
  have cover := trace_cover hp good
  choose t rest step using fun i : I => after_trace (p := p) follow good i.1 i.2
  have ready : ∀ᵐ z ∂μ, ∀ i : I, z ∈ part i → (t i z).ready g :=
    ae_all_iff.mpr fun i => (rest i).ready
  filter_upwards [cover,ae_all_iff.mpr step,ready] with z pick run live hz
  obtain ⟨i,hi⟩ := pick hz
  exact ⟨i.1,t i z,run i hi,live i hi⟩

#print axioms follows_ready

private theorem follows_bind_on_support {r : Release A} {p : Compact.Sampler A}
    (follow : Follows r p.logical) (hp : p.Normalized) (k : A → Release B) (q : A → PMF B)
    (hk : ∀ a, a ∈ (normalized p hp).support → observe μ g (k a) (q a)) :
    observe μ g (r >>= k) ((normalized p hp).bind q) := by
  intro D s good test
  let I := Σ a, Sampling.Trace p.logical a
  let _ : Countable I := (Sampling.successfulEquiv p.logical).injective.countable
  refine split_law good (p := normalized p hp) (r := r) (fun i : I => i.1)
    (fun i => block D s i.2.val []) (fun _ _ h => h.1) (trace_disjoint p D s) ?_
    (fun i => after_trace (p := p) follow good i.1 i.2) k q (fun i => hk i.1 ?_) test
  swap
  · change (∑' t : Sampling.Trace p.logical i.1, Sampling.weight t.val) ≠ 0
    have pos : 0 < Sampling.weight i.2.val := by
      exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ne_of_gt (ENNReal.div_pos one_ne_zero (by norm_num))))
    exact ne_of_gt (pos.trans_le (le_tsum (fun t : Sampling.Trace p.logical i.1 => Sampling.weight t.val) i.2))
  exact trace_mass p good

/-- Every native refinement gets the contextual rule, at arbitrary live
    offsets, for all continuations satisfying the concrete observer. -/
theorem of_follows {r : Release A} {p : Compact.Sampler A}
    (follow : Follows r p.logical) (hp : p.Normalized) :
    Realizes (observe μ g) r (normalized p hp) := by
  intro T k q hk
  exact follows_bind_on_support follow hp k q (fun a _ => hk a)

/-- A native sampler reaches only its successful support. A contextual
    continuation is required there, not on inputs the sampler cannot return. -/
theorem sampler_seq_on_support (p : Compact.Sampler A) (hp : p.Normalized)
    (f : A → Release B) (q : A → PMF B)
    (hf : ∀ a, a ∈ (normalized p hp).support → Realizes (observe μ g) (f a) (q a)) :
    Realizes (observe μ g) (samplerRelease p >>= f) ((normalized p hp).bind q) := by
  intro T k l hk
  rw [release_bind_assoc, PMF.bind_bind]
  exact follows_bind_on_support (samplerRelease_refines p).follows hp _ _
    (fun a ha => hf a ha k l hk)

/-- Existing replay evidence implies the contextual law for a normalized sampler. -/
theorem of_refines {r : Release A} {p : Compact.Sampler A}
    (hr : Release.Refines r p) (hp : p.Normalized) :
    Realizes (observe μ g) r (normalized p hp) :=
  of_follows hr.follows hp

theorem sampler_realizes (p : Compact.Sampler A) (hp : p.Normalized) :
    Realizes (observe μ g) (samplerRelease p) (normalized p hp) :=
  of_refines (samplerRelease_refines p) hp

/-- General callback premise. On each branch of positive output support,
    the callback has its declared mass and restores the joint invariant.
    No sampler, continuation or full-chain law occurs in the premise. -/
def Local (μ : Measure Ω) (g : Guard) (r : Release A) (p : PMF A) : Prop :=
  ∀ D s, Good μ g D s → ∃ part : p.support → Set Ω,
    (∀ a, part a ⊆ D) ∧ (Pairwise fun i j => Disjoint (part i) (part j)) ∧
    (∀ a, μ (part a) = μ D * p a) ∧
    ∀ a, ∃ t, Good μ g (part a) t ∧
      ∀ᵐ z ∂μ, z ∈ part a → goes r (s z) a.val (t z)

omit [IsProbabilityMeasure μ] in
theorem local_pure (a : A) : Local μ g (pure a) (PMF.pure a) := by
  classical
  intro D s good
  have out (b : (PMF.pure a).support) : b.val = a := (PMF.mem_support_pure_iff _ _).mp b.property
  refine ⟨fun _ => D, fun _ => Subset.rfl, ?_, ?_, ?_⟩
  · intro b c h
    exact (h (Subtype.ext ((out b).trans (out c).symm))).elim
  · intro b
    simp [out b]
  · intro b
    refine ⟨s, good, Filter.Eventually.of_forall fun z _ => ⟨rfl, ?_⟩⟩
    rw [out b,releasePure_apply]

theorem of_local {r : Release A} {p : PMF A} (h : Local μ g r p) :
    Realizes (observe μ g) r p := by
  intro T k q hk D s good test
  obtain ⟨part,sub,dis,mass,next⟩ := h D s good
  let _ : Countable p.support := p.support_countable.to_subtype
  refine split_law good (p := p) Subtype.val part sub dis ?_ next k q (fun i => hk i.val) test
  intro f
  simp_rw [mass, mul_assoc]
  rw [ENNReal.tsum_mul_left]
  congr 1
  apply tsum_subtype_eq_of_support_subset (f := fun a => p a * f a)
  intro a ha
  change p a ≠ 0
  exact fun h0 => ha (by simp [h0])

/-- A concrete primitive contract for a host using a separate source.
    Only the next external byte and the frame after this call are specified.
    The offset relation can change when a host updates its private state. -/
def ExternalByte (g : Guard) (r : Release Sampling.Byte) : Prop :=
  ∀ s : Frame, s.ready g → ∃ u off,
    r s.handle s.cursor s.world = .ok (s.host 0,s.cursor) u ∧
    Frame.ready g {s with world := u, offset := off, host := fun n => s.host (1+n)}

theorem byte_norm : Compact.Sampler.byte.Normalized := by
  unfold Compact.Sampler.Normalized
  simp [Compact.Sampler.law_byte, tsum_fintype, Sampling.Byte]
  exact ENNReal.mul_inv_cancel (by norm_num) (by simp)

noncomputable def uniform : PMF Sampling.Byte := normalized Compact.Sampler.byte byte_norm

private theorem host_tail (ω : Stream) (b : Sampling.Byte) (ys : Bytes) :
    slice ω 0 (b :: ys).length = b :: ys ↔
      ω 0 = b ∧ slice (fun n => ω (1+n)) 0 ys.length = ys := by
  have shift : slice (fun n => ω (1+n)) 0 ys.length = slice ω 1 ys.length := by
    unfold slice
    rw [← show 1 + 0 = 1 from rfl, ← List.map_add_range', List.map_map]
    rfl
  rw [shift]
  exact (slice_both ω 0 [b] ys).trans (by simp [slice])

omit [IsProbabilityMeasure μ] in
theorem external_local {r : Release Sampling.Byte} (h : ExternalByte g r) :
    Local μ g r uniform := by
  classical
  intro D s good
  let part := fun i : uniform.support => block D s [] [i.val]
  refine ⟨part,fun _ _ hz => hz.1,?_,?_,?_⟩
  · intro i j hne
    apply Set.disjoint_left.mpr
    intro z hi hj
    exact hne (Subtype.ext (List.cons.inj (hi.2.2.symm.trans hj.2.2)).1)
  · intro i
    unfold part
    rw [(good.law [] [i.val]).2]
    change _ = μ D * Compact.Sampler.byte.law i.val
    simp [Sampling.weight, Compact.Sampler.law_byte]
  · intro i
    let upd (z : Ω) (u : World) (off : Nat → World → Prop) :=
      {s z with world := u, offset := off, host := fun n => (s z).host (1+n)}
    have step (z : Ω) : ∃ u off, (s z).ready g →
        (upd z u off).ready g ∧ goes r (s z) ((s z).host 0) (upd z u off) := by
      by_cases hz : (s z).ready g
      · obtain ⟨u,off,he,hr⟩ := h (s z) hz
        exact ⟨u,off,fun _ => ⟨hr,rfl,he⟩⟩
      · exact ⟨(s z).world,(s z).offset,fun hs => (hz hs).elim⟩
    choose u off step using step
    let t (z : Ω) := upd z (u z) (off z)
    refine ⟨t,⟨(good.law _ _).1,good.ready.mono fun z hz h₁ => (step z (hz h₁.1)).1,?_⟩,?_⟩
    · intro xs ys
      have eq : block (part i) t xs ys = block D s xs (i.val :: ys) := by
        ext z
        simp only [part, block, mem_ofPred_eq, t, upd, host_tail,
          List.length_nil, slice_zero]
        simp [and_assoc, and_left_comm]
      rw [eq, (good.law xs (i.val :: ys)).2, show part i = block D s [] [i.val] from rfl,
        (good.law [] [i.val]).2, show i.val :: ys = [i.val] ++ ys from rfl, Sampling.weight_append]
      refine ⟨(good.law _ _).1,?_⟩
      rw [show Sampling.weight [] = 1 by simp [Sampling.weight],mul_one]
      ac_rfl
    · filter_upwards [good.ready] with z ready hz
      have b := ((host_tail (s z).host i.val []).mp hz.2.2).1
      rw [← b]
      exact (step z (ready hz.1)).2

/-- A native draw, a host step and an adaptive native draw in one live session. -/
def sandwich (p : Compact.Sampler A)
    (f : A → Release B) (q : A → B → Compact.Sampler C) : Release (A × B × C) := do
  let a ← samplerRelease p
  let b ← f a
  let c ← samplerRelease (q a b)
  return (a,b,c)

noncomputable def joint (p : PMF A) (f : A → PMF B) (q : A → B → PMF C) :=
  p.bind fun a => (f a).bind fun b => (q a b).bind fun c => PMF.pure (a,b,c)

/-- Arbitrary adaptive second sampler. The only callback premise is local. -/
theorem sandwich_realizes (p : Compact.Sampler A) (hp : p.Normalized)
    (f : A → Release B) (law : A → PMF B) (hf : ∀ a, Local μ g (f a) (law a))
    (q : A → B → Compact.Sampler C) (hq : ∀ a b, (q a b).Normalized) :
    Realizes (observe μ g) (sandwich p f q)
      (joint (normalized p hp) law (fun a b => normalized (q a b) (hq a b))) :=
  seq (sampler_realizes p hp) fun a => seq (of_local (hf a)) fun b =>
    seq (sampler_realizes (q a b) (hq a b)) fun c => ret (a,b,c)

abbrev Sources := Stream × Stream
noncomputable def coins : Measure Sources := iid.prod iid
instance : IsProbabilityMeasure coins := by unfold coins; infer_instance

/-- Couple an existing Entropy.Session to each external stream.
    Only opening and reads, including preservation of the host resource,
    are required from the initial IO environment. -/
def Opened (g : Guard) (env : Stream → Session) : Prop :=
  ∀ᵐ z ∂coins, let s := env z.2
    Opens z.1 (s.before z.1) (s.handle z.1) (s.after z.1)
      (fun j w => s.atOffset z.1 j w ∧ g z.2 w)

def initial (env : Stream → Session) (z : Sources) : Frame :=
  let s := env z.2
  ⟨s.handle z.1, Compact.cursor [], s.after z.1, z.1, 0, 0, s.atOffset z.1, z.2⟩

theorem start {env : Stream → Session} (h : Opened g env) :
    Good coins g univ (initial env) := by
  refine ⟨MeasurableSet.univ,?_,?_⟩
  · filter_upwards [h] with z hz _
    exact ⟨hz.2.1, ⟨le_rfl,by simp [initial]⟩, hz.2.2⟩
  · intro x y
    have eq : block univ (initial env) x y = cylinder x ×ˢ cylinder y := by
      ext z
      simp [block, initial, Entropy.cylinder]
    rw [eq, measure_univ]
    exact ⟨(measurableSet_prefix x).prod (measurableSet_prefix y), by
      simp [coins, Measure.prod_prod]⟩

/-- Each test observes the actual successful return. Error worlds contribute
    no mass. Taking the constant true test forces almost-sure success. -/
def event (env : Stream → Session) (r : Release A) (test : A → Bool) :
    Set Sources :=
  {z | ∃ a u, runRelease r ((env z.2).before z.1) = .ok a u ∧ test a = true}

theorem actual_law {env : Stream → Session} (h : Opened g env)
    {r : Release A} {p : PMF A} (hr : Realizes (observe coins g) r p) (test : A → Bool) :
    coins (event env r test) = (p.map test) true := by
  have terminal := close hr (fun a => stop a)
  obtain ⟨M,_,_,mass,rep⟩ := terminal univ _ (start h) test
  rw [measure_univ, one_mul] at mass
  refine (measure_congr ?_).trans mass
  filter_upwards [h,rep] with z hz repr
  rw [repr (mem_univ _)]
  simp only [event, mem_ofPred_eq, runRelease_open r _ _ _ hz.1, passes, initial]
  cases he : r ((env z.2).handle z.1) (Compact.cursor []) ((env z.2).after z.1) with
  | error e u => simp
  | ok pair u => cases pair; simp

theorem successful {env : Stream → Session} (h : Opened g env)
    {r : Release A} {p : PMF A} (hr : Realizes (observe coins g) r p) :
    ∀ᵐ z ∂coins, ∃ a u, runRelease r ((env z.2).before z.1) = .ok a u := by
  obtain ⟨M,meas,_,mass,rep⟩ := close hr (fun a => stop a) univ _ (start h)
    (Function.const A true)
  rw [measure_univ, one_mul, PMF.map_const, PMF.pure_apply_self] at mass
  have full : ∀ᵐ z ∂coins, z ∈ M := by
    rw [ae_iff, show {z | z ∉ M} = Mᶜ from rfl, measure_compl meas (measure_ne_top _ _)]
    simp [mass]
  filter_upwards [h,rep,full] with z hz repr hzM
  obtain ⟨a,d,u,he,_⟩ := (repr (mem_univ _)).mp hzM
  exact ⟨a,u,by rw [runRelease_open r _ _ _ hz.1]; unfold initial at he; rw [he]⟩

/-- Both declared outcomes are observed at the actual invocation boundary.
    This does not model transport or entropy errors as declared outcomes:
    under the body contract the unencoded invocation returns a.s. -/
def outcomeEvent (env : Stream → Session) (body : Release (Except Error A))
    (test : Except Error A → Bool) : Set Sources :=
  {z | match runReleaseOutcome body ((env z.2).before z.1) with
    | .ok a _ => test (.ok a) = true
    | .error e _ => test (.error e) = true}

theorem actual_outcome_law {env : Stream → Session} (h : Opened g env)
    {body : Release (Except Error A)} {p : PMF (Except Error A)}
    (hr : Realizes (observe coins g) body p) (test : Except Error A → Bool) :
    coins (outcomeEvent env body test) = (p.map test) true := by
  refine (measure_congr ?_).trans (actual_law h hr test)
  filter_upwards [successful h hr] with z hz
  obtain ⟨a,u,run⟩ := hz
  cases a <;> simp [outcomeEvent,event,runReleaseOutcome_apply,run]

/-- On a body trace, exporting a declared outcome leaves the world
    of that very trace untouched, even when the result is an exception.
    The residual frame is ghost state: the exported result has no cursor. -/
theorem outcome_of_goes {body : Release (Except Error A)} {s t : Frame}
    {a : Except Error A} {s₀ : World}
    (opened : Entropy.openSource s₀ = .ok s.handle s.world)
    (fresh : s.cursor = Compact.cursor []) (step : goes body s a t) :
    runReleaseOutcome body s₀ = (match a with
      | .ok x => .ok x t.world
      | .error e => .error e t.world) := by
  have run := step.2
  rw [fresh] at run
  rw [runReleaseOutcome_apply,runRelease_open _ _ _ _ opened,run]
  cases a <;> rfl

omit [IsProbabilityMeasure μ] in
/-- Obtain each residual-source frame directly from the body sampler's
    traces, including traces whose declared outcome is an error. -/
theorem outcome_trace {body : Release (Except Error A)} {p : Compact.Sampler (Except Error A)}
    (follow : Follows body p.logical) (good : Good μ g D s)
    (before : Ω → World)
    (opened : ∀ᵐ z ∂μ, z ∈ D →
      Entropy.openSource (before z) = .ok (s z).handle (s z).world ∧
      (s z).cursor = Compact.cursor [])
    (a : Except Error A) (u : Sampling.Trace p.logical a) :
    ∃ t, Good μ g (block D s u.val []) t ∧
      ∀ᵐ z ∂μ, z ∈ block D s u.val [] →
        runReleaseOutcome body (before z) = (match a with
          | .ok x => .ok x (t z).world
          | .error e => .error e (t z).world) := by
  obtain ⟨t,rest,run⟩ := after_trace (p := p) follow good a u
  refine ⟨t,rest,?_⟩
  filter_upwards [opened,run] with z ho hr hz
  have actual := outcome_of_goes (ho hz.1).1 (ho hz.1).2 (hr hz)
  cases a <;> exact actual

omit [IsProbabilityMeasure μ] in
/-- Advance the exact residual frame of either declared outcome through
    an atomic finalizer. Its frame rule can change heap interpretation,
    but cannot change the cursor or either residual source. -/
theorem outcome_trace_finish {body : Release (Except Error A)} {p : Compact.Sampler (Except Error A)}
    (follow : Follows body p.logical) (good : Good μ g D s) (before : Ω → World)
    (opened : ∀ᵐ z ∂μ, z ∈ D →
      Entropy.openSource (before z) = .ok (s z).handle (s z).world ∧ (s z).cursor = Compact.cursor [])
    (a : Except Error A) (u : Sampling.Trace p.logical a)
    (finish : BaseIO Unit) (offset : Frame → Nat → World → Prop) {g' : Guard}
    (transport : ∀ t : Frame, t.ready g →
      Frame.ready g' {t with world := (finish t.world).state, offset := offset t}) :
    ∃ released final : Ω → Frame, Good μ g' (block D s u.val []) final ∧
      (∀ z, final z = {(released z) with world := (finish (released z).world).state, offset := offset (released z)}) ∧
      ∀ᵐ z ∂μ, z ∈ block D s u.val [] →
        runReleaseOutcome body (before z) = (match a with
          | .ok x => .ok x (released z).world
          | .error e => .error e (released z).world) := by
  obtain ⟨t,gt,run⟩ := outcome_trace follow good before opened a u
  exact ⟨t,_,gt.reworld _ _ (gt.ready.mono fun z hz hz' => transport (t z) (hz hz')),
    fun _ => rfl,by cases a <;> exact run⟩

#print axioms actual_outcome_law
#print axioms outcome_of_goes
#print axioms outcome_trace
#print axioms outcome_trace_finish

theorem sandwich_law {env : Stream → Session} (h : Opened g env)
    (p : Compact.Sampler A) (hp : p.Normalized)
    (f : A → Release B) (law : A → PMF B) (hf : ∀ a, Local coins g (f a) (law a))
    (q : A → B → Compact.Sampler C) (hq : ∀ a b, (q a b).Normalized)
    (test : A × B × C → Bool) :
    coins (event env (sandwich p f q) test) =
      ((joint (normalized p hp) law (fun a b => normalized (q a b) (hq a b))).map test) true :=
  actual_law h (sandwich_realizes p hp f law hf q hq) test

/-- One independent external byte suffices. This version requires no
    assumption on any callback output probability or residual distribution. -/
theorem external_byte_law {env : Stream → Session} (h : Opened g env)
    (p : Compact.Sampler A) (hp : p.Normalized)
    (f : A → Release Sampling.Byte) (hf : ∀ a, ExternalByte g (f a))
    (q : A → Sampling.Byte → Compact.Sampler C) (hq : ∀ a b, (q a b).Normalized)
    (test : A × Sampling.Byte × C → Bool) :
    coins (event env (sandwich p f q) test) =
      ((joint (normalized p hp) (fun _ => uniform)
        (fun a b => normalized (q a b) (hq a b))).map test) true :=
  sandwich_law h p hp f _ (fun a => external_local (hf a)) q hq test

/- Successful-return support is a separate, pointwise property. -/
def Supported (r : Release A) (p : PMF A) : Prop :=
  ∀ h c w a d u, r h c w = .ok (a,d) u → a ∈ p.support

theorem Supported.bind {r : Release A} {p : PMF A} {f : A → Release B} {q : A → PMF B}
    (hr : Supported r p) (hf : ∀ a, Supported (f a) (q a)) :
    Supported (r >>= f) (p.bind q) := by
  intro h c w b d u he
  change EST.bind (r h c) (fun z => f z.1 h z.2) w = _ at he
  unfold EST.bind at he
  cases e : r h c w with
  | error _ _ => rw [e] at he; contradiction
  | ok z v =>
    obtain ⟨a,l⟩ := z
    rw [e] at he
    exact (p.mem_support_bind_iff q b).mpr ⟨a,hr _ _ _ _ _ _ e,hf a _ _ _ _ _ _ he⟩

theorem Supported.ret (a : A) : Supported (pure a) (PMF.pure a) := by
  intro h c w b d u he
  change EST.Out.ok (a,c) w = EST.Out.ok (b,d) u at he
  cases he
  simp

theorem supported_of_refines {r : Release A} {p : Compact.Sampler A}
    (hr : Release.Refines r p) (hp : p.Normalized) : Supported r (normalized p hp) := by
  intro h c w a d u he
  obtain ⟨more,run⟩ := hr.support h c w a d u he
  obtain ⟨xs,_,ext⟩ := p.logical_causal _ _ _ run
  let tr : Sampling.Trace p.logical a := ⟨xs,by simpa using ext []⟩
  change (∑' t : Sampling.Trace p.logical a, Sampling.weight t.val) ≠ 0
  have le := le_tsum (fun t : Sampling.Trace p.logical a => Sampling.weight t.val) tr
  have pos : 0 < Sampling.weight tr.val := by
    unfold Sampling.weight
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.div_pos (by simp) (by simp)).ne')
  exact (pos.trans_le le).ne'

theorem supported_sandwich (p : Compact.Sampler A) (hp : p.Normalized)
    (f : A → Release B) (law : A → PMF B) (hf : ∀ a, Supported (f a) (law a))
    (q : A → B → Compact.Sampler C) (hq : ∀ a b, (q a b).Normalized) :
    Supported (sandwich p f q)
      (joint (normalized p hp) law (fun a b => normalized (q a b) (hq a b))) :=
  (supported_of_refines (samplerRelease_refines p) hp).bind fun a => (hf a).bind fun b =>
    (supported_of_refines (samplerRelease_refines (q a b)) (hq a b)).bind fun c => Supported.ret (a,b,c)

private theorem uniform_full (a : Sampling.Byte) : a ∈ uniform.support := by
  change Compact.Sampler.byte.law a ≠ 0
  rw [Compact.Sampler.law_byte]
  exact (ENNReal.div_pos (by simp) (by simp)).ne'

private theorem next_byte (s : Frame) (hs : s.ready g) :
    ∃ d u, samplerRelease Compact.Sampler.byte s.handle s.cursor s.world =
      .ok (s.src s.used,d) u := by
  let b := s.src s.used
  have he : Compact.Sampler.byte.logical [b] = some (b,[]) := by
    rw [Compact.Sampler.logical, Compact.Sampler.run_byte, Compact.read_refines,
      Compact.view_cursor]
    rfl
  obtain ⟨d,u,_,ok,_⟩ := Compact.Sampler.byte.runBuffered_follows _ _ _ hs.1
    _ _ _ _ hs.2.1 hs.2.2 b ⟨[b],he⟩ (by simp [slice,b])
  refine ⟨d,u,?_⟩
  change IO.toEIO Error.ofEntropyError (Compact.Sampler.byte.runBuffered s.handle s.cursor) s.world = _
  unfold IO.toEIO EIO.adapt
  rw [ok]

/-- A callback exposing the next native byte has the correct one-call
    marginal. It cannot satisfy Realizes. The very next byte is a witness. -/
theorem peek_fails {env : Stream → Session} (h : Opened g env)
    (r : Release Sampling.Byte)
    (peek : ∀ᵐ z ∂coins, let s := initial env z
      r s.handle s.cursor s.world = .ok (s.src s.used,s.cursor) s.world) :
    ¬ Realizes (observe coins g) r uniform := by
  intro hr
  let k (a : Sampling.Byte) : Release Bool := do
    let b ← samplerRelease Compact.Sampler.byte
    return a != b
  let l (a : Sampling.Byte) := uniform.bind fun b => PMF.pure (a != b)
  have hk (a) : Realizes (observe coins g) (k a) (l a) :=
    seq (sampler_realizes Compact.Sampler.byte byte_norm) fun b => ret (a != b)
  have all : Realizes (observe coins g) (r >>= k) (uniform.bind l) := seq hr hk
  obtain ⟨M,_,_,mass,rep⟩ := close all (fun a => stop a) univ _ (start h) id
  rw [measure_univ, one_mul, PMF.map_id] at mass
  have positive : true ∈ (uniform.bind l).support := by
    rw [PMF.mem_support_bind_iff]
    refine ⟨0,uniform_full _,?_⟩
    unfold l
    rw [PMF.mem_support_bind_iff]
    exact ⟨1,uniform_full _,by rw [PMF.mem_support_pure_iff]; decide⟩
  have zero : coins M = 0 := by
    have absent : ∀ᵐ z ∂coins, z ∉ M := by
      filter_upwards [peek,rep,(start h).ready] with z hp repr ready hz
      let s := initial env z
      have go : goes r s (s.src s.used) s := ⟨rfl,hp⟩
      have bad := (passes_bind go k id).mp ((repr (mem_univ _)).mp hz)
      obtain ⟨d,u,ok⟩ := next_byte s (ready (mem_univ _))
      let t := {s with cursor := d, world := u}
      have go' : goes (samplerRelease Compact.Sampler.byte) s (s.src s.used) t :=
        ⟨rfl,ok⟩
      have be := (passes_bind go' (fun b => pure (s.src s.used != b)) id).mp bad
      obtain ⟨b,c,v,hb,yes⟩ := be
      change EST.Out.ok ((s.src s.used != s.src s.used),t.cursor) t.world = EST.Out.ok (b,c) v at hb
      cases hb
      simp at yes
    simpa [ae_iff] using absent
  exact ((uniform.bind l).mem_support_iff true).mp positive (mass.symm.trans zero)

/-- This is the one-call law of exactly the bad callback from peek_fails.
    Even the probabilities of all individual returns agree. -/
theorem peek_marginal {env : Stream → Session}
    (r : Release Sampling.Byte)
    (peek : ∀ᵐ z ∂coins, let s := initial env z
      r s.handle s.cursor s.world = .ok (s.src s.used,s.cursor) s.world)
    (b : Sampling.Byte) :
    coins {z | let s := initial env z
      ∃ d u, r s.handle s.cursor s.world = .ok (b,d) u} = uniform b := by
  have mass : coins (Entropy.cylinder [b] ×ˢ (univ : Set Stream)) = uniform b := by
    change iid.prod iid _ = Compact.Sampler.byte.law b
    rw [Measure.prod_prod, iid_prefix, measure_univ, mul_one, Compact.Sampler.law_byte]
    simp [Sampling.weight]
  refine (measure_congr ?_).trans mass
  filter_upwards [peek] with z hz
  simp only [hz, mem_prod, mem_univ, and_true]
  simp [Entropy.cylinder, slice, initial]

end OpenDP.Dynamic.NativeSession
