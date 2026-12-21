module

public import OpenDP.Samplers
public import OpenDP.Samplers.EntropyLawDefinitions

@[expose] public section

set_option warningAsError true

open scoped ENNReal
open MeasureTheory Set

namespace OpenDP.Entropy

private theorem prefix_pi (xs : List Sampling.Byte) :
    cylinder xs = Set.pi (↑(Finset.range xs.length) : Set Nat) (fun i => {xs[i]?.getD 0}) := by
  ext ω
  simp only [cylinder, mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, mem_singleton_iff]
  constructor
  · intro h i hi
    have hi' : i < (slice ω 0 xs.length).length := by simpa using hi
    have he : (slice ω 0 xs.length)[i] = xs[i] := by grind only
    simpa [slice, List.getElem?_eq_getElem hi] using he
  · intro h
    apply List.ext_getElem (slice_length ..)
    intro i _ hi
    simpa [slice, List.getElem?_eq_getElem hi] using h i hi

theorem measurableSet_prefix (xs : List Sampling.Byte) : MeasurableSet (cylinder xs) := by
  rw [prefix_pi]
  exact MeasurableSet.pi (Finset.range _).countable_toSet (fun _ _ => measurableSet_singleton _)

@[simp] theorem iid_prefix (xs : List Sampling.Byte) : iid (cylinder xs) = Sampling.weight xs := by
  rw [prefix_pi, iid, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp [uniformByte, Sampling.weight, Sampling.Byte, one_div]

instance iid_nullSingleton : NullSingletonClass iid where
  measure_singleton ω := by
    apply le_antisymm _ bot_le
    have bound (n : Nat) : iid {ω} ≤ (1 / 256) ^ n := by
      have incl : {ω} ⊆ cylinder (slice ω 0 n) := by
        intro τ mem
        have eq : τ = ω := Set.mem_singleton_iff.mp mem
        subst τ
        change slice ω 0 (slice ω 0 n).length = slice ω 0 n
        rw [slice_length]
      simpa only [iid_prefix,Sampling.weight,slice_length] using measure_mono (μ := iid) incl
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) bound

/-- Under this ideal coupling, even a countable set of possible full
    entry worlds can support only a null set of successful streams.
    Heap state, in contrast, can stay fixed across the coupling. -/
theorem Session.ae_not_opens_in (session : Session) {worlds : Set (Void IO.RealWorld)}
    (small : worlds.Countable) : ∀ᵐ ω ∂iid, ¬ (session.before ω ∈ worlds ∧
      Opens ω (session.before ω) (session.handle ω) (session.after ω) (session.atOffset ω)) := by
  rw [ae_iff]
  simp only [not_not]
  apply Set.Countable.measure_zero _ iid
  let good := {ω | session.before ω ∈ worlds ∧
    Opens ω (session.before ω) (session.handle ω) (session.after ω) (session.atOffset ω)}
  have maps : Set.MapsTo session.before good worlds := fun _ h => h.1
  refine maps.countable_of_injOn ?_ small
  intro ω hω τ hτ same
  exact hω.2.stream_eq (same ▸ hτ.2)

/-- Reusing the exact same full entry world almost surely is impossible
    with the ideal fresh-stream law. The predecessor heap may instead be
    preserved while external entropy is coupled to the new experiment. -/
theorem Session.not_ae_opens_at (session : Session) (w : Void IO.RealWorld) :
    ¬ (∀ᵐ ω ∂iid, session.before ω = w ∧
      Opens ω (session.before ω) (session.handle ω) (session.after ω) (session.atOffset ω)) := by
  intro opens
  have impossible : ∀ᵐ ω ∂iid, False := by
    filter_upwards [opens,session.ae_not_opens_in (Set.countable_singleton w)] with ω h hn
    exact hn ⟨Set.mem_singleton_iff.mpr h.1,h.2⟩
  rw [ae_iff] at impossible
  have univ : iid Set.univ = 0 := by simpa only [not_false_eq_true,Set.ofPred_true] using impossible
  exact one_ne_zero ((measure_univ (μ := iid)).symm.trans univ)

/-- The part of an ideal session contract that guarantees successful
    reads within the first `n` bytes from its actual open. -/
def Session.PrefixAt (s : Session) (n : Nat) (ω : Stream) : Prop :=
  openSource (s.before ω) = .ok (s.handle ω) (s.after ω) ∧
    s.atOffset ω 0 (s.after ω) ∧ ReadsWithin (s.handle ω) ω (s.atOffset ω) n

private theorem iid_le_of_agreesOnPrefix {good : Set Stream} (n : Nat)
    (agree : ∀ ω ∈ good, ∀ τ ∈ good, slice ω 0 n = slice τ 0 n) : iid good ≤ (1 / 256) ^ n := by
  classical
  by_cases has : good.Nonempty
  · obtain ⟨τ,hτ⟩ := has
    have incl : good ⊆ cylinder (slice τ 0 n) := by
      intro ω hω
      change slice ω 0 (slice τ 0 n).length = slice τ 0 n
      rw [slice_length]
      exact agree ω hω τ hτ
    simpa only [iid_prefix,Sampling.weight,slice_length] using measure_mono (μ := iid) incl
  · rw [Set.not_nonempty_iff_eq_empty.mp has,measure_empty]
    exact bot_le

/-- An exact first refill after opening at `w`, optionally with a
    deterministic transition (such as allocating a mutex) before the read. -/
def RefillFrom (beforeRead : Void IO.RealWorld → Void IO.RealWorld) (n : Nat)
    (w : Void IO.RealWorld) (ω : Stream) : Prop :=
  ∃ h z u, openSource w = .ok h z ∧ RefillPath h n (beforeRead z) (slice ω 0 n) u

theorem RefillFrom.prefix_eq {beforeRead : Void IO.RealWorld → Void IO.RealWorld} {n : Nat}
    {w : Void IO.RealWorld} {ω τ : Stream} (left : RefillFrom beforeRead n w ω)
    (right : RefillFrom beforeRead n w τ) : slice ω 0 n = slice τ 0 n := by
  obtain ⟨h,z,u,openω,pathω⟩ := left
  obtain ⟨h',z',v,openτ,pathτ⟩ := right
  rw [openω] at openτ
  obtain ⟨rfl,rfl⟩ := EST.Out.ok.inj openτ
  exact (pathω.unique pathτ).1

theorem iid_refillFrom_le (beforeRead : Void IO.RealWorld → Void IO.RealWorld) (n : Nat)
    (w : Void IO.RealWorld) : iid {ω | RefillFrom beforeRead n w ω} ≤ (1 / 256) ^ n :=
  iid_le_of_agreesOnPrefix n (fun _ h _ k => RefillFrom.prefix_eq h k)

/-- A finite successful trace does not fix the rest of its physical refill.
    If the coupling works almost surely on that trace, every completion to
    the first refill has a linked world, and distinct completions require
    distinct full worlds. No measurable structure on worlds is needed. -/
theorem exists_injective_refillWorlds {beforeRead : Void IO.RealWorld → Void IO.RealWorld}
    (trace : List Sampling.Byte) (n : Nat) (fits : trace.length ≤ n)
    (entry : Stream → Void IO.RealWorld → Prop)
    (ready : ∀ᵐ ω ∂iid, ω ∈ cylinder trace → ∃ w, entry ω w ∧ RefillFrom beforeRead n w ω) :
    ∃ worlds : {tail : List Sampling.Byte // tail.length = n - trace.length} → Void IO.RealWorld,
      Function.Injective worlds ∧ ∀ tail, ∃ ω ∈ cylinder (trace ++ tail.val),
        entry ω (worlds tail) ∧ RefillFrom beforeRead n (worlds tail) ω := by
  classical
  have all (tail : {tail : List Sampling.Byte // tail.length = n - trace.length}) :
      ∃ w, ∃ ω ∈ cylinder (trace ++ tail.val), entry ω w ∧ RefillFrom beforeRead n w ω := by
    by_contra! absent
    have empty : ∀ᵐ ω ∂iid, ω ∉ cylinder (trace ++ tail.val) := by
      filter_upwards [ready] with ω h mem
      have pref : ω ∈ cylinder trace := by
        change slice ω 0 (trace ++ tail.val).length = trace ++ tail.val at mem
        rw [List.length_append, ← slice_append] at mem
        exact List.append_inj mem (slice_length ..)
          |>.1
      obtain ⟨w,linked,refill⟩ := h pref
      exact absent w ω mem linked refill
    rw [ae_iff] at empty
    have zero : iid (cylinder (trace ++ tail.val)) = 0 := by simpa using empty
    rw [iid_prefix,Sampling.weight] at zero
    exact (pow_ne_zero _ (by norm_num)) zero
  choose worlds witness using all
  refine ⟨worlds,?_,witness⟩
  intro left right same
  obtain ⟨ω,hω,_,fω⟩ := witness left
  obtain ⟨τ,hτ,_,fτ⟩ := witness right
  have size (tail : {tail : List Sampling.Byte // tail.length = n - trace.length}) :
      (trace ++ tail.val).length = n := by
    rw [List.length_append,tail.property,Nat.add_sub_of_le fits]
  change slice ω 0 (trace ++ left.val).length = trace ++ left.val at hω
  change slice τ 0 (trace ++ right.val).length = trace ++ right.val at hτ
  rw [size] at hω hτ
  have eq := (fω.prefix_eq (same.symm ▸ fτ))
  rw [hω,hτ] at eq
  exact Subtype.ext (List.append_cancel_left eq)

/-- A session can supply just the path for an exact request from its
    open world; no other request to that world is assumed successful. -/
def Session.RefillAt (s : Session) (n : Nat) (ω : Stream) : Prop :=
  openSource (s.before ω) = .ok (s.handle ω) (s.after ω) ∧
    ∃ u, RefillPath (s.handle ω) n (s.after ω) (slice ω 0 n) u

theorem Session.iid_refillAt_fixedWorld_le (s : Session) (n : Nat) (w : Void IO.RealWorld) :
    iid {ω | s.before ω = w ∧ s.RefillAt n ω} ≤ (1 / 256) ^ n := by
  refine (measure_mono (t := {ω | RefillFrom id n w ω}) ?_).trans (iid_refillFrom_le id n w)
  rintro ω ⟨atω,opened,u,path⟩
  exact ⟨s.handle ω,s.after ω,u,atω ▸ opened,path⟩

theorem Session.not_ae_refillAt_fixedWorld (s : Session) (n : Nat) (positive : 0 < n)
    (w : Void IO.RealWorld) : ¬ (∀ᵐ ω ∂iid, s.before ω = w ∧ s.RefillAt n ω) := by
  intro aeGood
  have all : {ω | s.before ω = w ∧ s.RefillAt n ω} =ᵐ[iid] Set.univ := by
    filter_upwards [aeGood] with ω h
    simp [h]
  have bound := s.iid_refillAt_fixedWorld_le n w
  rw [measure_congr all,measure_univ] at bound
  exact (not_le_of_gt (pow_lt_one₀ (by norm_num) (by norm_num) positive.ne')) bound

/-- Conditioning only on a fixed *full* entry world limits agreement
    with IID to at most the mass of one prefix, even for a bounded session.
    No measurability of the native world representation is required. -/
theorem Session.iid_prefixAt_fixedWorld_le (s : Session) (n : Nat) (w : Void IO.RealWorld) :
    iid {ω | s.before ω = w ∧ s.PrefixAt n ω} ≤ (1 / 256) ^ n := by
  apply iid_le_of_agreesOnPrefix n
  rintro ω ⟨atω,openω,startω,readsω⟩ τ ⟨atτ,openτ,startτ,readsτ⟩
  rw [atτ] at openτ
  rw [atω,openτ] at openω
  have hh := EST.Out.ok.inj openω
  exact ReadsWithin.slice_eq (hh.1.symm ▸ readsω) readsτ (hh.2.symm ▸ startω) startτ (by simp) (by simp)

private theorem iid_le_of_finiteWorlds (s : Session) (ok : Stream → Prop)
    (worlds : Finset (Void IO.RealWorld)) (bound : ℝ≥0∞)
    (single : ∀ w, iid {ω | s.before ω = w ∧ ok ω} ≤ bound) :
    iid {ω | s.before ω ∈ worlds ∧ ok ω} ≤ (worlds.card : ℝ≥0∞) * bound := by
  classical
  let good (w : Void IO.RealWorld) : Set Stream := {ω | s.before ω = w ∧ ok ω}
  have split : {ω | s.before ω ∈ worlds ∧ ok ω} = ⋃ w ∈ worlds, good w := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,good]
    exact ⟨fun ⟨mem,h⟩ => ⟨s.before ω,mem,rfl,h⟩,fun ⟨w,mem,eq,h⟩ => ⟨eq ▸ mem,h⟩⟩
  rw [split]
  calc
    _ ≤ ∑ w ∈ worlds, iid (good w) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _w ∈ worlds, bound := Finset.sum_le_sum (fun w _ => single w)
    _ = _ := by simp [nsmul_eq_mul]

/-- At most one length-`n` exact refill per allowed entry world; no
    one-byte probes or measurable world representation are required. -/
theorem Session.iid_refillAt_worlds_le (s : Session) (n : Nat) (worlds : Finset (Void IO.RealWorld)) :
    iid {ω | s.before ω ∈ worlds ∧ s.RefillAt n ω} ≤ (worlds.card : ℝ≥0∞) * (1 / 256) ^ n :=
  iid_le_of_finiteWorlds s _ worlds _ (s.iid_refillAt_fixedWorld_le n)

/-- At most one length-`n` prefix per allowed entry world. This finite
    bound needs neither a measure on worlds nor measurable native I/O. -/
theorem Session.iid_prefixAt_worlds_le (s : Session) (n : Nat) (worlds : Finset (Void IO.RealWorld)) :
    iid {ω | s.before ω ∈ worlds ∧ s.PrefixAt n ω} ≤ (worlds.card : ℝ≥0∞) * (1 / 256) ^ n :=
  iid_le_of_finiteWorlds s _ worlds _ (s.iid_prefixAt_fixedWorld_le n)

theorem Session.not_ae_prefixAt_fixedWorld (s : Session) (n : Nat) (positive : 0 < n)
    (w : Void IO.RealWorld) : ¬ (∀ᵐ ω ∂iid, s.before ω = w ∧ s.PrefixAt n ω) := by
  intro aeGood
  have all : {ω | s.before ω = w ∧ s.PrefixAt n ω} =ᵐ[iid] Set.univ := by
    filter_upwards [aeGood] with ω h
    simp [h]
  have bound := s.iid_prefixAt_fixedWorld_le n w
  rw [measure_congr all,measure_univ] at bound
  exact (not_le_of_gt (pow_lt_one₀ (by norm_num) (by norm_num) positive.ne')) bound

private theorem trace_prefix_disjoint {p : Sampling.Tape A} (hp : Sampling.Causal p)
    (tail : List Sampling.Byte) :
    Pairwise (fun (t u : Σ a, Sampling.Trace p a) =>
      Disjoint (cylinder (t.2.val ++ tail)) (cylinder (u.2.val ++ tail))) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ hne
  apply Set.disjoint_left.mpr
  intro ω hu hv
  apply hne
  have onStream (a : A) (t : Sampling.Trace p a) (h : ω ∈ cylinder (t.val ++ tail)) :
      slice ω 0 t.val.length = t.val := by
    change slice ω 0 (t.val ++ tail).length = _ at h
    rw [List.length_append, ← slice_append] at h
    exact List.append_inj h (by simp) |>.1
  have hu' := onStream a u hu
  have hv' := onStream b v hv
  have before {x y : List Sampling.Byte} (hx : slice ω 0 x.length = x)
      (hy : slice ω 0 y.length = y) (hle : x.length ≤ y.length) : x <+: y := by
    have hsum : x.length + (y.length-x.length) = y.length := by omega
    exact ⟨_, by simpa only [hx,hy,hsum] using slice_append ω 0 x.length (y.length-x.length)⟩
  have hfree := Sampling.successful_prefixFree p hp
  apply (Sampling.successfulEquiv p).injective
  apply Subtype.ext
  rcases le_total u.val.length v.val.length with h | h
  · exact hfree _ ⟨a,u.property⟩ _ ⟨b,v.property⟩ (before hu' hv' h)
  · exact (hfree _ ⟨b,v.property⟩ _ ⟨a,u.property⟩ (before hv' hu' h)).symm

/-- A stream realizes at most one successful trace of a causal tape. -/
theorem trace_unique {p : Sampling.Tape A} (hp : Sampling.Causal p) {ω : Stream}
    {a b : A} {t : Sampling.Trace p a} {u : Sampling.Trace p b}
    (ht : ω ∈ cylinder t.val) (hu : ω ∈ cylinder u.val) :
    (⟨a,t⟩ : Σ a, Sampling.Trace p a) = ⟨b,u⟩ := by
  by_contra different
  have disjoint := trace_prefix_disjoint hp [] different
  simp only [List.append_nil] at disjoint
  exact Set.disjoint_left.mp disjoint ht hu

/-- The probability of output `a` and a specified finite prefix of the
    *logically unused stream*. Prefetched bytes are part of this stream;
    the statement does not assert independence of the physical cursor. -/
theorem trace_suffix (p : Sampling.Tape A) (hp : Sampling.Causal p) (a : A)
    (tail : List Sampling.Byte) :
    iid (⋃ t : Sampling.Trace p a, cylinder (t.val ++ tail)) =
      Sampling.denote p a * Sampling.weight tail := by
  let _ : Countable (Sampling.Trace p a) := Subtype.val_injective.countable
  rw [measure_iUnion (fun x y hxy => trace_prefix_disjoint hp tail
    (show (⟨a,x⟩ : Σ a, Sampling.Trace p a) ≠ ⟨a,y⟩ from fun h => hxy (by cases h; rfl)))
    (fun _ => measurableSet_prefix _)]
  simp only [iid_prefix, Sampling.weight_append, Sampling.denote, ENNReal.tsum_mul_right]

private theorem cylinder_append_split (xs ys : List Sampling.Byte) {ω : Stream}
    (h : ω ∈ cylinder (xs ++ ys)) :
    ω ∈ cylinder xs ∧ (fun i => ω (xs.length + i)) ∈ cylinder ys := by
  change slice ω 0 (xs ++ ys).length = xs ++ ys at h
  rw [List.length_append, ← slice_append, Nat.zero_add] at h
  obtain ⟨left,right⟩ := List.append_inj h (by simp)
  refine ⟨left,?_⟩
  change slice (fun i => ω (xs.length + i)) 0 ys.length = ys
  simpa only [slice,List.range'_eq_map_range,List.map_map,Function.comp_def,Nat.zero_add] using right

/-- Sequential traces on one stream factor through the logically unused
    suffix. The second tape can be selected after observing `a`; no fresh
    buffer or equality of physical cursor representations is required. -/
theorem trace_resume (p : Sampling.Tape A) (hp : Sampling.Causal p) (a : A)
    (q : Sampling.Tape B) (hq : Sampling.Causal q) (b : B) (tail : List Sampling.Byte) :
    iid (⋃ t : Sampling.Trace p a, ⋃ u : Sampling.Trace q b, cylinder (t.val ++ (u.val ++ tail))) =
      Sampling.denote p a * (Sampling.denote q b * Sampling.weight tail) := by
  let _ : Countable (Sampling.Trace p a) := Subtype.val_injective.countable
  let _ : Countable (Sampling.Trace q b) := Subtype.val_injective.countable
  have outer : Pairwise (fun (t v : Sampling.Trace p a) => Disjoint
      (⋃ u : Sampling.Trace q b, cylinder (t.val ++ (u.val ++ tail)))
      (⋃ u : Sampling.Trace q b, cylinder (v.val ++ (u.val ++ tail)))) := by
    intro t v ne
    apply Set.disjoint_left.mpr
    intro ω ht hv
    obtain ⟨u,hu⟩ := Set.mem_iUnion.mp ht
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp hv
    have same := trace_unique hp (t := t) (u := v) (cylinder_append_split _ _ hu).1
      (cylinder_append_split _ _ hw).1
    exact ne (by cases same; rfl)
  rw [measure_iUnion outer (fun _ => MeasurableSet.iUnion fun _ => measurableSet_prefix _)]
  have inner (t : Sampling.Trace p a) :
      iid (⋃ u : Sampling.Trace q b, cylinder (t.val ++ (u.val ++ tail))) =
        Sampling.weight t.val * (Sampling.denote q b * Sampling.weight tail) := by
    rw [measure_iUnion ?_ (fun _ => measurableSet_prefix _)]
    · simp only [iid_prefix,Sampling.weight_append,Sampling.denote,ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
    · intro u v ne
      apply Set.disjoint_left.mpr
      intro ω hu hv
      have distinct : (⟨b,u⟩ : Σ x, Sampling.Trace q x) ≠ ⟨b,v⟩ := fun eq => ne (by cases eq; rfl)
      exact Set.disjoint_left.mp (trace_prefix_disjoint hq tail distinct)
        (cylinder_append_split _ _ hu).2 (cylinder_append_split _ _ hv).2
  simp only [inner,Sampling.denote,ENNReal.tsum_mul_right]

/-- On a set of full probability a normalized tape has a successful trace.
    This set is defined without referring to execution or to read outcomes. -/
theorem ae_trace (p : Sampling.Tape A) (hp : Sampling.Causal p)
    (hn : ∑' a, Sampling.denote p a = 1) :
    ∀ᵐ ω ∂iid, ∃ a, ∃ t : Sampling.Trace p a, ω ∈ cylinder t.val := by
  let _ : Countable (Σ a, Sampling.Trace p a) := (Sampling.successfulEquiv p).injective.countable
  let s := ⋃ t : Σ a, Sampling.Trace p a, cylinder t.2.val
  have hs : MeasurableSet s := MeasurableSet.iUnion fun _ => measurableSet_prefix _
  have hm : iid s = 1 := by
    rw [measure_iUnion (by simpa using trace_prefix_disjoint hp []) (fun _ => measurableSet_prefix _)]
    simpa only [iid_prefix, tsum_sigma', Sampling.denote] using hn
  have h : ∀ᵐ ω ∂iid, ω ∈ s := by
    rw [ae_iff, show {a | ¬a ∈ s} = sᶜ from rfl, measure_compl hs (by simp [hm])]
    simp [hm]
  filter_upwards [h] with ω hω
  rw [mem_iUnion] at hω
  obtain ⟨⟨a,t⟩,ht⟩ := hω
  exact ⟨a,t,ht⟩

/-- Return probabilities only need execution on successful trace
    cylinders, not a source contract beyond the corresponding runs. -/
theorem Follows.law_of_trace (r : IO.FS.Handle → Compact.Cursor → EIO E (A × Compact.Cursor))
    (p : Sampling.Tape A) (causal : Sampling.Causal p) (normalized : ∑' a, Sampling.denote p a = 1)
    (handle : Stream → IO.FS.Handle) (world : Stream → Void IO.RealWorld)
    (onTrace : ∀ᵐ ω ∂iid, ∀ a (t : Sampling.Trace p a), ω ∈ cylinder t.val →
      ∃ d u, r (handle ω) (Compact.cursor []) (world ω) = .ok (a,d) u) :
    (∀ᵐ ω ∂iid, ∃ a d u, r (handle ω) (Compact.cursor []) (world ω) = .ok (a,d) u) ∧
    ∀ a, iid {ω | ∃ d u, r (handle ω) (Compact.cursor []) (world ω) = .ok (a,d) u} =
      Sampling.denote p a := by
  have executes : ∀ᵐ ω ∂iid, ∃ a, ∃ (t : Sampling.Trace p a) (d : Compact.Cursor) (u : Void IO.RealWorld),
      ω ∈ cylinder t.val ∧ r (handle ω) (Compact.cursor []) (world ω) = .ok (a,d) u := by
    filter_upwards [onTrace, ae_trace p causal normalized] with ω hω htrace
    obtain ⟨a,t,ht⟩ := htrace
    obtain ⟨d,u,he⟩ := hω a t ht
    exact ⟨a,t,d,u,ht,he⟩
  refine ⟨executes.mono (fun ω ⟨a,_,d,u,_,he⟩ => ⟨a,d,u,he⟩),?_⟩
  intro a
  have heq : {ω | ∃ d u, r (handle ω) (Compact.cursor []) (world ω) = .ok (a,d) u}
      =ᵐ[iid] ⋃ t : Sampling.Trace p a, cylinder (t.val ++ []) := by
    filter_upwards [onTrace, executes] with ω hω hex
    obtain ⟨b,t,d,u,ht,he⟩ := hex
    rw [mem_iUnion]
    constructor
    · rintro ⟨e,v,hev⟩
      rw [he] at hev
      cases hev
      exact ⟨t,by simpa only [List.append_nil] using ht⟩
    · rintro ⟨ta,hta⟩
      exact hω a ta (by simpa only [List.append_nil] using hta)
  rw [measure_congr heq, trace_suffix p causal a []]
  simp [Sampling.weight]

/-- An ideal session with unrestricted reads is one way to supply the
    trace execution premise. -/
theorem Follows.law (r : IO.FS.Handle → Compact.Cursor → EIO E (A × Compact.Cursor))
    (p : Sampling.Tape A) (follow : Follows r p) (causal : Sampling.Causal p)
    (normalized : ∑' a, Sampling.denote p a = 1)
    (handle : Stream → IO.FS.Handle) (world : Stream → Void IO.RealWorld)
    (atOffset : Stream → Nat → Void IO.RealWorld → Prop)
    (source : ∀ᵐ ω ∂iid, Reads (handle ω) ω (atOffset ω) ∧ atOffset ω 0 (world ω)) :
    (∀ᵐ ω ∂iid, ∃ a d u, r (handle ω) (Compact.cursor []) (world ω) = .ok (a,d) u) ∧
    ∀ a, iid {ω | ∃ d u, r (handle ω) (Compact.cursor []) (world ω) = .ok (a,d) u} =
      Sampling.denote p a := by
  apply Follows.law_of_trace r p causal normalized handle world
  filter_upwards [source] with ω hω a t ht
  have start : CursorAt ω 0 0 (Compact.cursor []) := ⟨le_rfl, by simp⟩
  obtain ⟨d,u,_,he,_,_,_⟩ := follow _ _ _ hω.1 _ _ _ _ start hω.2 a t ht
  exact ⟨d,u,he⟩

end OpenDP.Entropy

namespace OpenDP.Compact.Sampler

/-- Normalization gives almost-sure completion of the executable IO driver,
    and its return probabilities are exactly the finite-tape law. -/
theorem runBuffered_law (p : Sampler A) (hp : p.Normalized) (s : Entropy.Session)
    (source : ∀ᵐ ω ∂Entropy.iid, Entropy.Reads (s.handle ω) ω (s.atOffset ω) ∧ s.atOffset ω 0 (s.after ω)) :
    (∀ᵐ ω ∂Entropy.iid, ∃ a d u, p.runBuffered (s.handle ω) (cursor []) (s.after ω) = .ok (a,d) u) ∧
    ∀ a, Entropy.iid {ω | ∃ d u, p.runBuffered (s.handle ω) (cursor []) (s.after ω) = .ok (a,d) u} = p.law a :=
  Entropy.Follows.law p.runBuffered p.logical p.runBuffered_follows p.logical_causal hp
    s.handle s.after s.atOffset source

/-- The same return law with only a trace-dependent finite prefix
    contract. There is no fixed bound on logical trace length and no
    requirement on source reads beyond the physical prefix for a trace. -/
theorem runBuffered_lawRefillsWithin (p : Sampler A) (hp : p.Normalized) {cap : Nat} (bound : p.RefillBound cap)
    (s : Entropy.Session)
    (source : ∀ᵐ ω ∂Entropy.iid, s.atOffset ω 0 (s.after ω) ∧
      ∀ a (t : Sampling.Trace p.logical a), ω ∈ Entropy.cylinder t.val →
        Entropy.RefillsWithin (s.handle ω) ω (s.atOffset ω) cap (Entropy.readHorizon cap t.val.length 0)) :
    (∀ᵐ ω ∂Entropy.iid, ∃ a d u, p.runBuffered (s.handle ω) (cursor []) (s.after ω) = .ok (a,d) u) ∧
    ∀ a, Entropy.iid {ω | ∃ d u, p.runBuffered (s.handle ω) (cursor []) (s.after ω) = .ok (a,d) u} = p.law a := by
  apply Entropy.Follows.law_of_trace p.runBuffered p.logical p.logical_causal hp s.handle s.after
  filter_upwards [source] with ω hω a t ht
  have start : Entropy.CursorAt ω 0 0 (cursor []) := ⟨le_rfl, by simp⟩
  obtain ⟨d,u,_,call,_,_,_,_⟩ := p.runBuffered_followsHorizon bound (hω.2 a t ht)
    0 0 _ _ start hω.1 a t ht (by simp)
  exact ⟨d,u,call⟩

theorem runBuffered_lawWithin (p : Sampler A) (hp : p.Normalized) {cap : Nat} (bound : p.RefillBound cap)
    (s : Entropy.Session)
    (source : ∀ᵐ ω ∂Entropy.iid, s.atOffset ω 0 (s.after ω) ∧
      ∀ a (t : Sampling.Trace p.logical a), ω ∈ Entropy.cylinder t.val →
        Entropy.ReadsWithin (s.handle ω) ω (s.atOffset ω) (t.val.length * cap)) :
    (∀ᵐ ω ∂Entropy.iid, ∃ a d u, p.runBuffered (s.handle ω) (cursor []) (s.after ω) = .ok (a,d) u) ∧
    ∀ a, Entropy.iid {ω | ∃ d u, p.runBuffered (s.handle ω) (cursor []) (s.after ω) = .ok (a,d) u} = p.law a :=
  by
    apply Entropy.Follows.law_of_trace p.runBuffered p.logical p.logical_causal hp s.handle s.after
    filter_upwards [source] with ω hω a t ht
    have start : Entropy.CursorAt ω 0 0 (cursor []) := ⟨le_rfl, by simp⟩
    obtain ⟨d,u,_,call,_,_,_,_⟩ := p.runBuffered_followsWithin bound (hω.2 a t ht)
      0 0 _ _ start hω.1 a t ht (by simp)
    exact ⟨d,u,call⟩

end OpenDP.Compact.Sampler
