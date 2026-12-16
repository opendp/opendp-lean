module

public import OpenDP.Samplers
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

@[expose] public section

set_option warningAsError true

open scoped ENNReal
open MeasureTheory Set

namespace OpenDP.Entropy

noncomputable def uniformByte : Measure Sampling.Byte := Measure.uniformOfFinset Finset.univ

private instance : IsProbabilityMeasure uniformByte := by
  constructor
  simp [uniformByte, Measure.uniformOfFinset_apply, Sampling.Byte, ENNReal.div_self]

/-- The ideal distribution on the source stream, not on sampler outputs. -/
noncomputable def iid : Measure Stream := Measure.infinitePi fun _ : Nat => uniformByte

instance : IsProbabilityMeasure iid := by
  unfold iid
  infer_instance

/-- A finite observation of an entropy stream. -/
def cylinder (xs : List Sampling.Byte) : Set Stream := {ω | slice ω 0 xs.length = xs}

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

/-- A sampler-level execution theorem. An ideal session assigns an initial
    handle and world to each stream and realizes that stream at the read
    primitive. The only random assumption is the law `iid` of the stream. -/
theorem Follows.law (r : IO.FS.Handle → Compact.Cursor → EIO E (A × Compact.Cursor))
    (p : Sampling.Tape A) (follow : Follows r p) (causal : Sampling.Causal p)
    (normalized : ∑' a, Sampling.denote p a = 1)
    (handle : Stream → IO.FS.Handle) (world : Stream → Void IO.RealWorld)
    (atOffset : Stream → Nat → Void IO.RealWorld → Prop)
    (source : ∀ᵐ ω ∂iid, Reads (handle ω) ω (atOffset ω) ∧ atOffset ω 0 (world ω)) :
    (∀ᵐ ω ∂iid, ∃ a d u, r (handle ω) (Compact.cursor []) (world ω) = .ok (a,d) u) ∧
    ∀ a, iid {ω | ∃ d u, r (handle ω) (Compact.cursor []) (world ω) = .ok (a,d) u} =
      Sampling.denote p a := by
  have start (ω : Stream) : CursorAt ω 0 0 (Compact.cursor []) := ⟨le_rfl, by simp⟩
  have executes : ∀ᵐ ω ∂iid, ∃ a, ∃ (t : Sampling.Trace p a) (d : Compact.Cursor) (u : Void IO.RealWorld),
      ω ∈ cylinder t.val ∧ r (handle ω) (Compact.cursor []) (world ω) = .ok (a,d) u := by
    filter_upwards [source, ae_trace p causal normalized] with ω hω htrace
    obtain ⟨a,t,ht⟩ := htrace
    obtain ⟨d,u,_,he,_,_,_⟩ := follow _ _ _ hω.1 _ _ _ _ (start ω) hω.2 a t ht
    exact ⟨a,t,d,u,ht,he⟩
  refine ⟨executes.mono (fun ω ⟨a,_,d,u,_,he⟩ => ⟨a,d,u,he⟩),?_⟩
  intro a
  have heq : {ω | ∃ d u, r (handle ω) (Compact.cursor []) (world ω) = .ok (a,d) u}
      =ᵐ[iid] ⋃ t : Sampling.Trace p a, cylinder (t.val ++ []) := by
    filter_upwards [source, executes] with ω hω hex
    obtain ⟨b,t,d,u,ht,he⟩ := hex
    rw [mem_iUnion]
    constructor
    · rintro ⟨e,v,hev⟩
      rw [he] at hev
      cases hev
      exact ⟨t,by simpa only [List.append_nil] using ht⟩
    · rintro ⟨ta,hta⟩
      obtain ⟨e,v,_,hev,_,_,_⟩ := follow _ _ _ hω.1 _ _ _ _ (start ω) hω.2 a ta
        (by simpa only [List.append_nil,cylinder,mem_ofPred_eq] using hta)
      exact ⟨e,v,hev⟩
  rw [measure_congr heq, trace_suffix p causal a []]
  simp [Sampling.weight]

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

end OpenDP.Compact.Sampler
