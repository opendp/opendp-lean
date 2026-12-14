module

public import OpenDP.Metrics
public import OpenDP.Measures
public meta import Mathlib.Tactic.Ring

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- Repeated affine event bounds. This is a proof-level operation; certified
    executable arithmetic can evaluate the equivalent geometric sum. -/
noncomputable def groupEventBound (c d : ℝ≥0∞) : Nat → ℝ≥0∞ → ℝ≥0∞
  | 0, v => v
  | n+1, v => c*groupEventBound c d n v+d

theorem groupEventBound_mono (c d : ℝ≥0∞) (n : Nat) {u v : ℝ≥0∞}
    (h : u ≤ v) : groupEventBound c d n u ≤ groupEventBound c d n v := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact add_le_add (mul_le_mul' le_rfl ih) le_rfl

theorem groupEventBound_add (c d : ℝ≥0∞) (n m : Nat) (v : ℝ≥0∞) :
    groupEventBound c d (n+m) v = groupEventBound c d n (groupEventBound c d m v) := by
  induction n with
  | zero => simp [groupEventBound]
  | succ n ih => rw [Nat.succ_add,groupEventBound,groupEventBound,ih]

theorem groupEventBound_weaken (c d : ℝ≥0∞) (hc : 1 ≤ c)
    {n m : Nat} (h : n ≤ m) (v : ℝ≥0∞) :
    groupEventBound c d n v ≤ groupEventBound c d m v := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    apply ih.trans
    rw [groupEventBound]
    calc
      _ = 1*groupEventBound c d m v := (one_mul _).symm
      _ ≤ c*groupEventBound c d m v := mul_le_mul' hc le_rfl
      _ ≤ _ := le_self_add

theorem groupEventBound_affine (c d : ℝ≥0∞) (n : Nat) (v : ℝ≥0∞) :
    groupEventBound c d n v = c^n*v+groupEventBound c d n 0 := by
  induction n with
  | zero => simp [groupEventBound]
  | succ n ih =>
    rw [groupEventBound,groupEventBound,ih,pow_succ']
    ring

private theorem prependGroupBound (ok : A → Prop) (f : List A → ℝ≥0∞)
    (c d : ℝ≥0∞)
    (hstep : ∀ x xs, ok x → (∀ a ∈ xs, ok a) →
      f (x::xs) ≤ c*f xs+d ∧ f xs ≤ c*f (x::xs)+d)
    (a b : List A) (ha : ∀ x ∈ a, ok x) (hb : ∀ x ∈ b, ok x) :
    f (a++b) ≤ groupEventBound c d a.length (f b) ∧
      f b ≤ groupEventBound c d a.length (f (a++b)) := by
  induction a with
  | nil => simp [groupEventBound]
  | cons x xs ih =>
    have hx := ha x (by simp)
    have ht : ∀ z ∈ xs, ok z := fun z hz => ha z (List.mem_cons_of_mem _ hz)
    have htail : ∀ z ∈ xs++b, ok z := by
      intro z hz
      rcases List.mem_append.mp hz with h | h
      · exact ht z h
      · exact hb z h
    have hs := hstep x (xs++b) hx htail
    have hi := ih ht
    simp only [List.cons_append,List.length_cons]
    constructor
    · rw [groupEventBound]
      exact hs.1.trans (add_le_add (mul_le_mul' le_rfl hi.1) le_rfl)
    · calc
        f b ≤ groupEventBound c d xs.length (f (xs++b)) := hi.2
        _ ≤ groupEventBound c d xs.length (c*f (x::(xs++b))+d) :=
          groupEventBound_mono c d _ hs.2
        _ = groupEventBound c d (xs.length+1) (f (x::(xs++b))) := by
          rw [groupEventBound_add]
          rfl

/-- Extend a neighboring event bound over the actual unordered metric.
    Intermediate populations contain only records from one original
    population, so element membership suffices. No equality or ordering
    on records is needed. -/
theorem symmetricGroupBound (ok : A → Prop) (f : List A → ℝ≥0∞)
    (c d : ℝ≥0∞) (hc : 1 ≤ c)
    (hperm : ∀ u v, u.Perm v → (∀ a ∈ u, ok a) → f u = f v)
    (hstep : ∀ x xs, ok x → (∀ a ∈ xs, ok a) →
      f (x::xs) ≤ c*f xs+d ∧ f xs ≤ c*f (x::xs)+d)
    (x y : List A) (n : Nat) (hx : ∀ a ∈ x, ok a)
    (hy : ∀ a ∈ y, ok a) (h : SymmetricClose x y n) :
    f x ≤ groupEventBound c d n (f y) := by
  obtain ⟨s,a,b,hx',hy',hn⟩ := h
  have hxa : x.Perm (a++s) := hx'.trans List.perm_append_comm
  have hyb : y.Perm (b++s) := hy'.trans List.perm_append_comm
  have ha : ∀ z ∈ a, ok z := by
    intro z hz
    exact hx z (hxa.mem_iff.mpr (List.mem_append.mpr (Or.inl hz)))
  have hb : ∀ z ∈ b, ok z := by
    intro z hz
    exact hy z (hyb.mem_iff.mpr (List.mem_append.mpr (Or.inl hz)))
  have hs : ∀ z ∈ s, ok z := by
    intro z hz
    exact hx z (hxa.mem_iff.mpr (List.mem_append.mpr (Or.inr hz)))
  rw [hperm x _ hxa hx,hperm y _ hyb hy]
  calc
    f (a++s) ≤ groupEventBound c d a.length (f s) :=
      (prependGroupBound ok f c d hstep a s ha hs).1
    _ ≤ groupEventBound c d a.length (groupEventBound c d b.length (f (b++s))) :=
      groupEventBound_mono c d _ (prependGroupBound ok f c d hstep b s hb hs).2
    _ = groupEventBound c d (a.length+b.length) (f (b++s)) :=
      (groupEventBound_add c d _ _ _).symm
    _ ≤ groupEventBound c d n (f (b++s)) :=
      groupEventBound_weaken c d hc hn _

end OpenDP
