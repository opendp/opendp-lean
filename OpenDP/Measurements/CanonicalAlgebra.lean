module

public import OpenDP.Measures
public meta import Mathlib.Tactic

@[expose] public section

set_option warningAsError true

namespace OpenDP.Canonical

/-! Exact rational reference semantics for OpenDP PR #2859,
    Rust reference head 85c8778093c314ab6ff80ff4bed2ea840f573312.
    This is the algebraic layer, not yet a certified sampler. -/

structure Line (K : Type := Rat) where
  a : K
  delta : K
  deriving DecidableEq, Repr

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Line.Valid (l : Line K) : Prop := 0 ≤ l.a ∧ 0 ≤ l.delta ∧ l.delta ≤ 1

def Line.eval (l : Line K) (u : K) : K := l.a * u + l.delta

def Line.cross (l : Line K) : K := (1 - l.delta) / (2 + l.a)

/-- Nonempty collection of constraints. -/
structure Constraints (K : Type := Rat) where
  head : Line K
  tail : List (Line K)
  deriving Repr

def Constraints.Valid (s : Constraints K) : Prop :=
  ∀ l ∈ s.head :: s.tail, l.Valid

def lower (u : K) (l : Line K) (ls : List (Line K)) : K :=
  match ls with
  | [] => l.eval u
  | m :: ms => min (l.eval u) (lower u m ms)

def crossing (l : Line K) (ls : List (Line K)) : K :=
  match ls with
  | [] => l.cross
  | m :: ms => max l.cross (crossing m ms)

def Constraints.drift (s : Constraints K) (u : K) : K :=
  lower u s.head s.tail

def Constraints.fixed (s : Constraints K) : K :=
  crossing s.head s.tail

def Constraints.width (s : Constraints K) : K := 1 - 2 * s.fixed

def Constraints.step (s : Constraints K) (u : K) : K := u + s.drift u

omit [IsStrictOrderedRing K] in
theorem lower_le (u : K) (l : Line K) (ls : List (Line K)) (m : Line K)
    (hm : m ∈ l :: ls) : lower u l ls ≤ m.eval u := by
  induction ls generalizing l with
  | nil =>
    simp at hm
    subst m
    exact le_rfl
  | cons k ks ih =>
    rw [lower]
    rcases List.mem_cons.mp hm with h | h
    · subst m
      exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih k h)

omit [IsStrictOrderedRing K] in
theorem le_lower (u b : K) (l : Line K) (ls : List (Line K))
    (h : ∀ m ∈ l :: ls, b ≤ m.eval u) : b ≤ lower u l ls := by
  induction ls generalizing l with
  | nil => exact h l (by simp)
  | cons k ks ih =>
    rw [lower]
    exact le_min (h l (by simp)) (ih k (fun m hm => h m (List.mem_cons.mpr (Or.inr hm))))

omit [IsStrictOrderedRing K] in
theorem cross_le_crossing (l : Line K) (ls : List (Line K)) (m : Line K)
    (hm : m ∈ l :: ls) : m.cross ≤ crossing l ls := by
  induction ls generalizing l with
  | nil =>
    simp at hm
    subst m
    exact le_rfl
  | cons k ks ih =>
    rw [crossing]
    rcases List.mem_cons.mp hm with h | h
    · subst m
      exact le_max_left _ _
    · exact (ih k h).trans (le_max_right _ _)

omit [IsStrictOrderedRing K] in
theorem crossing_attained (l : Line K) (ls : List (Line K)) :
    ∃ m ∈ l :: ls, crossing l ls = m.cross := by
  induction ls generalizing l with
  | nil => exact ⟨l, by simp, rfl⟩
  | cons k ks ih =>
    rw [crossing]
    by_cases h : crossing k ks ≤ l.cross
    · exact ⟨l, by simp, max_eq_left h⟩
    · obtain ⟨m, hm, he⟩ := ih k
      exact ⟨m, List.mem_cons.mpr (Or.inr hm), (max_eq_right (le_of_not_ge h)).trans he⟩

omit [IsStrictOrderedRing K] in
theorem Constraints.drift_le (s : Constraints K) (u : K) (l : Line K)
    (hl : l ∈ s.head :: s.tail) : s.drift u ≤ l.eval u :=
  lower_le u s.head s.tail l hl

omit [IsStrictOrderedRing K] in
theorem Constraints.le_drift (s : Constraints K) (u b : K)
    (h : ∀ l ∈ s.head :: s.tail, b ≤ l.eval u) : b ≤ s.drift u :=
  le_lower u b s.head s.tail h

theorem Constraints.drift_mono (s : Constraints K) (hs : s.Valid) : Monotone s.drift := by
  intro u v huv
  apply s.le_drift
  intro l hl
  exact (s.drift_le u l hl).trans (by
    unfold Line.eval
    exact add_le_add_left (mul_le_mul_of_nonneg_left huv (hs l hl).1) _)

theorem Constraints.line_fixed_bound (s : Constraints K) (hs : s.Valid)
    (l : Line K) (hl : l ∈ s.head :: s.tail) : s.width ≤ l.eval s.fixed := by
  have ha := (hs l hl).1
  have hc : l.cross ≤ s.fixed := cross_le_crossing s.head s.tail l hl
  have hden : 0 < 2 + l.a := by linarith
  unfold Line.cross at hc
  have hh := (div_le_iff₀ hden).mp hc
  unfold Constraints.width Line.eval
  linarith

theorem Constraints.drift_fixed (s : Constraints K) (hs : s.Valid) :
    s.drift s.fixed = s.width := by
  apply le_antisymm
  · obtain ⟨l, hl, he⟩ := crossing_attained s.head s.tail
    have hc : s.fixed = l.cross := he
    have hden : 0 < 2 + l.a := by linarith [(hs l hl).1]
    have hh : s.fixed * (2 + l.a) = 1 - l.delta := by
      rw [hc]
      exact div_mul_cancel₀ _ (ne_of_gt hden)
    apply (s.drift_le s.fixed l hl).trans
    unfold Line.eval Constraints.width
    linarith
  · exact s.le_drift _ _ (fun l hl => s.line_fixed_bound hs l hl)

/-- Lower bound on tail drift, independent of the envelope optimization. -/
theorem Constraints.drift_lower_bound (s : Constraints K) (hs : s.Valid)
    (hc : s.fixed < 1/2) (u : K) (hu : 0 ≤ u) (huc : u ≤ s.fixed) :
    2 * u * s.width ≤ s.drift u := by
  apply s.le_drift
  intro l hl
  obtain ⟨ha, hd, _⟩ := hs l hl
  have hw : 0 ≤ s.width := by unfold Constraints.width; linarith
  have hline := s.line_fixed_bound hs l hl
  unfold Line.eval at hline ⊢
  have h1 : l.a + 2*l.delta ≥ (2+l.a)*s.width := by
    unfold Constraints.width at *
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hu
  have h3 := mul_nonneg hd (show 0 ≤ 1-2*u by linarith)
  have h4 := mul_nonneg (mul_nonneg hu ha) hw
  linarith

theorem Constraints.drift_pos (s : Constraints K) (hs : s.Valid)
    (hc : s.fixed < 1/2) (u : K) (hu : 0 < u) (huc : u ≤ s.fixed) :
    0 < s.drift u := by
  have hw : 0 < s.width := by unfold Constraints.width; linarith
  exact (mul_pos (mul_pos (by norm_num) hu) hw).trans_le
    (s.drift_lower_bound hs hc u hu.le huc)

theorem Constraints.step_le (s : Constraints K) (hs : s.Valid) (u : K)
    (hu : u ≤ s.fixed) : s.step u ≤ 1 - s.fixed := by
  have h := s.drift_mono hs hu
  rw [s.drift_fixed hs] at h
  unfold Constraints.step Constraints.width at *
  linarith

/-- Exact reference recurrence with explicit fuel, used to specify jumps. -/
def advance (s : Constraints K) : Nat → K → K × Nat
  | 0, u => (u, 0)
  | n+1, u => if u < s.fixed then
      let r := advance s n (s.step u)
      (r.1, r.2 + 1)
    else (u, 0)

theorem advance_reaches (s : Constraints K) (hs : s.Valid) (hc : s.fixed < 1/2)
    (b : K) (hb : 0 < b) (n : Nat) (u : K) (hbu : b ≤ u)
    (hf : s.fixed ≤ u + (n : K) * (2*b*s.width)) :
    s.fixed ≤ (advance s n u).1 := by
  induction n generalizing u with
  | zero => simpa [advance] using hf
  | succ n ih =>
    by_cases h : u < s.fixed
    · have hu : 0 < u := hb.trans_le hbu
      have hd := s.drift_lower_bound hs hc u hu.le h.le
      have hw : 0 ≤ s.width := by unfold Constraints.width; linarith
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbu (by norm_num : (0 : K) ≤ 2)) hw
      have hinc : 2*b*s.width ≤ s.drift u := hmul.trans hd
      have hpos := s.drift_pos hs hc u hu h.le
      have hstep : b ≤ s.step u := by unfold Constraints.step; linarith
      have hnext : s.fixed ≤ s.step u + (n : K) * (2*b*s.width) := by
        push_cast at hf
        unfold Constraints.step
        linarith
      simpa [advance, h] using ih (s.step u) hstep hnext
    · simpa [advance, h] using (le_of_not_gt h)

theorem advance_upper (s : Constraints K) (hs : s.Valid) (n : Nat) (u : K)
    (hu : u ≤ 1 - s.fixed) : (advance s n u).1 ≤ 1 - s.fixed := by
  induction n generalizing u with
  | zero => exact hu
  | succ n ih =>
    by_cases h : u < s.fixed
    · simpa [advance, h] using ih (s.step u) (s.step_le hs u h.le)
    · simpa [advance, h] using hu

def geom (a : K) : Nat → K
  | 0 => 0
  | n+1 => 1 + (1+a)*geom a n

def affineStep (l : Line K) (u : K) : K := u + l.eval u

def affineIter (l : Line K) : Nat → K → K
  | 0, u => u
  | n+1, u => affineStep l (affineIter l n u)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem affineIter_eq (l : Line K) (n : Nat) (u : K) :
    affineIter l n u = u + l.eval u * geom l.a n := by
  induction n with
  | zero => simp [affineIter, geom]
  | succ n ih => rw [affineIter, ih, geom]; unfold affineStep Line.eval; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem geom_add (a : K) (n m : Nat) :
    geom a (n+m) = geom a n + geom a m + a*geom a n*geom a m := by
  induction m with
  | zero => simp [geom]
  | succ m ih => rw [Nat.add_succ, geom, geom, ih]; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem geom_double (a : K) (n : Nat) :
    geom a (n+n) = geom a n * (2 + a*geom a n) := by
  rw [geom_add]
  ring

theorem geom_nonneg (a : K) (ha : 0 ≤ a) (n : Nat) : 0 ≤ geom a n := by
  induction n with
  | zero => simp [geom]
  | succ n ih => rw [geom]; positivity

theorem double_mono (a lo hi : K) (ha : 0 ≤ a) (hl : 0 ≤ lo) (hh : lo ≤ hi) :
    lo*(2+a*lo) ≤ hi*(2+a*hi) := by
  have h1 : 0 ≤ 2+a*lo := by positivity
  have h2 : 2+a*lo ≤ 2+a*hi := by
    exact add_le_add_right (mul_le_mul_of_nonneg_left hh ha) _
  exact mul_le_mul hh h2 h1 (hl.trans hh)

end OpenDP.Canonical
