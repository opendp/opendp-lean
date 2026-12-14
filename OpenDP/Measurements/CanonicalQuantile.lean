module

public import OpenDP.Measurements.CanonicalTradeoff
public import Mathlib.Data.Rat.Floor

@[expose] public section

set_option warningAsError true

namespace OpenDP.Canonical

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

omit [FloorRing K] in
theorem Constraints.width_pos (s : Constraints K) (hc : s.fixed < 1/2) :
    0 < s.width := by
  unfold Constraints.width
  linarith

omit [FloorRing K] in
theorem Constraints.step_strictMono (s : Constraints K) (hs : s.Valid) :
    StrictMono s.step := by
  intro u v huv
  have hd := s.drift_mono hs huv.le
  unfold Constraints.step
  linarith

omit [FloorRing K] in
theorem Constraints.step_lt (s : Constraints K) (hs : s.Valid) (u : K)
    (hu : u < s.fixed) : s.step u < 1-s.fixed := by
  have hd := s.drift_mono hs hu.le
  rw [s.drift_fixed hs] at hd
  unfold Constraints.step Constraints.width at *
  linarith

omit [FloorRing K] in
theorem advance_upper_strict (s : Constraints K) (hs : s.Valid) (n : Nat) (u : K)
    (hu : u < 1-s.fixed) : (advance s n u).1 < 1-s.fixed := by
  induction n generalizing u with
  | zero => exact hu
  | succ n ih =>
    by_cases h : u < s.fixed
    · simpa [advance,h] using ih (s.step u) (s.step_lt hs u h)
    · simpa [advance,h] using hu

omit [FloorRing K] [IsStrictOrderedRing K] in
theorem advance_stable (s : Constraints K) (n m : Nat) (u : K)
    (h : s.fixed ≤ (advance s n u).1) :
    advance s (n+m) u = advance s n u := by
  induction n generalizing u with
  | zero =>
    change s.fixed ≤ u at h
    cases m <;> simp [advance,not_lt.mpr h]
  | succ n ih =>
    by_cases hu : u < s.fixed
    · have hn : s.fixed ≤ (advance s n (s.step u)).1 := by
        simpa [advance,hu] using h
      simp only [Nat.succ_add,advance,ite_eq_left hu]
      rw [ih (s.step u) hn]
    · simp [Nat.succ_add,advance,hu]

/-- This bound is used only for the exact reference recurrence. It is
    never an observable timeout or a bound on random bits. -/
def requiredFuel (s : Constraints K) (u : K) : Nat :=
  Nat.ceil ((s.fixed-u)/(2*u*s.width))

theorem requiredFuel_reaches (s : Constraints K) (hs : s.Valid) (hc : s.fixed < 1/2)
    (u : K) (hu : 0 < u) :
    s.fixed ≤ (advance s (requiredFuel s u) u).1 := by
  have hpos : 0 < 2*u*s.width :=
    mul_pos (mul_pos (by norm_num) hu) (s.width_pos hc)
  have h := (div_le_iff₀ hpos).mp (Nat.le_ceil ((s.fixed-u)/(2*u*s.width)))
  apply advance_reaches s hs hc u hu (requiredFuel s u) u le_rfl
  unfold requiredFuel
  linarith

def centralQuantile (s : Constraints K) (u : K) : K :=
  (u-1/2)/s.width

omit [FloorRing K] in
theorem centralQuantile_strictMono (s : Constraints K) (hc : s.fixed < 1/2) :
    StrictMono (centralQuantile s) := by
  intro u v huv
  exact div_lt_div_of_pos_right (sub_lt_sub_right huv _) (s.width_pos hc)

def quantileAt (s : Constraints K) (n : Nat) (u : K) : K :=
  centralQuantile s (advance s n u).1 - (advance s n u).2

omit [FloorRing K] [IsStrictOrderedRing K] in
theorem quantileAt_central (s : Constraints K) (n : Nat) (u : K)
    (hu : s.fixed ≤ u) : quantileAt s n u = centralQuantile s u := by
  cases n <;> simp [quantileAt,advance,not_lt.mpr hu]

omit [FloorRing K] [IsStrictOrderedRing K] in
theorem quantileAt_tail (s : Constraints K) (n : Nat) (u : K)
    (hu : u < s.fixed) :
    quantileAt s (n+1) u = quantileAt s n (s.step u)-1 := by
  simp only [quantileAt,advance,ite_eq_left hu,Nat.cast_add,Nat.cast_one]
  ring

omit [FloorRing K] [IsStrictOrderedRing K] in
theorem quantileAt_stable (s : Constraints K) (n m : Nat) (u : K)
    (h : s.fixed ≤ (advance s n u).1) :
    quantileAt s (n+m) u = quantileAt s n u := by
  simp only [quantileAt,advance_stable s n m u h]

omit [FloorRing K] in
theorem quantileAt_lt_half (s : Constraints K) (hs : s.Valid) (hc : s.fixed < 1/2)
    (n : Nat) (u : K) (hu : u < 1-s.fixed) : quantileAt s n u < 1/2 := by
  have h := advance_upper_strict s hs n u hu
  have hdiv : centralQuantile s (advance s n u).1 < 1/2 := by
    unfold centralQuantile
    apply (div_lt_iff₀ (s.width_pos hc)).mpr
    unfold Constraints.width
    linarith
  have hn : 0 ≤ ((advance s n u).2 : K) := by positivity
  unfold quantileAt
  linarith

omit [FloorRing K] in
theorem quantileAt_strict (s : Constraints K) (hs : s.Valid) (hc : s.fixed < 1/2)
    (n : Nat) (u v : K) (huv : u < v) (hv : v ≤ 1-s.fixed) :
    quantileAt s n u < quantileAt s n v := by
  induction n generalizing u v with
  | zero => simpa [quantileAt,advance] using centralQuantile_strictMono s hc huv
  | succ n ih =>
    by_cases hvc : v < s.fixed
    · have huc := huv.trans hvc
      rw [quantileAt_tail s n u huc,quantileAt_tail s n v hvc]
      have hh := ih (s.step u) (s.step v) (s.step_strictMono hs huv)
        (s.step_le hs v hvc.le)
      linarith
    · have hcv : s.fixed ≤ v := le_of_not_gt hvc
      rw [quantileAt_central s (n+1) v hcv]
      by_cases huc : u < s.fixed
      · rw [quantileAt_tail s n u huc]
        have hh := quantileAt_lt_half s hs hc n (s.step u) (s.step_lt hs u huc)
        have hcentral : -(1/2 : K) ≤ centralQuantile s v := by
          unfold centralQuantile
          apply (le_div_iff₀ (s.width_pos hc)).mpr
          unfold Constraints.width
          linarith
        linarith
      · rw [quantileAt_central s (n+1) u (le_of_not_gt huc)]
        exact centralQuantile_strictMono s hc huv

/-- Exact rational reference quantile on the lower half (and the central
    interval). The accelerated evaluator must agree with this definition. -/
def lowerQuantile (s : Constraints K) (u : K) : K :=
  quantileAt s (requiredFuel s u) u

theorem lowerQuantile_eq_at (s : Constraints K) (hs : s.Valid) (hc : s.fixed < 1/2)
    (u : K) (hu : 0 < u) (n : Nat) (hn : s.fixed ≤ (advance s n u).1) :
    lowerQuantile s u = quantileAt s n u := by
  let m := requiredFuel s u
  have hm : s.fixed ≤ (advance s m u).1 := requiredFuel_reaches s hs hc u hu
  change quantileAt s m u = quantileAt s n u
  calc
    _ = quantileAt s (m+n) u := (quantileAt_stable s m n u hm).symm
    _ = quantileAt s (n+m) u := by rw [Nat.add_comm m n]
    _ = _ := quantileAt_stable s n m u hn

omit [IsStrictOrderedRing K] in
theorem lowerQuantile_central (s : Constraints K) (u : K) (hu : s.fixed ≤ u) :
    lowerQuantile s u = centralQuantile s u :=
  quantileAt_central s _ u hu

theorem lowerQuantile_tail (s : Constraints K) (hs : s.Valid) (hc : s.fixed < 1/2)
    (u : K) (hu : 0 < u) (huc : u < s.fixed) :
    lowerQuantile s u = lowerQuantile s (s.step u)-1 := by
  have hpos : 0 < s.step u := by
    have hd := s.drift_pos hs hc u hu huc.le
    unfold Constraints.step
    linarith
  let n := requiredFuel s (s.step u)
  have hn : s.fixed ≤ (advance s n (s.step u)).1 :=
    requiredFuel_reaches s hs hc (s.step u) hpos
  have hr : s.fixed ≤ (advance s (n+1) u).1 := by
    simpa [advance,huc] using hn
  calc
    _ = quantileAt s (n+1) u := lowerQuantile_eq_at s hs hc u hu (n+1) hr
    _ = quantileAt s n (s.step u)-1 := quantileAt_tail s n u huc
    _ = _ := rfl

theorem lowerQuantile_strict (s : Constraints K) (hs : s.Valid) (hc : s.fixed < 1/2)
    (u v : K) (hu : 0 < u) (huv : u < v) (hv : v ≤ 1-s.fixed) :
    lowerQuantile s u < lowerQuantile s v := by
  let n := requiredFuel s u
  let m := requiredFuel s v
  have hn : s.fixed ≤ (advance s n u).1 := requiredFuel_reaches s hs hc u hu
  have hm : s.fixed ≤ (advance s m v).1 := requiredFuel_reaches s hs hc v (hu.trans huv)
  have hnu : s.fixed ≤ (advance s (n+m) u).1 := by
    rw [advance_stable s n m u hn]
    exact hn
  have hnv : s.fixed ≤ (advance s (n+m) v).1 := by
    rw [Nat.add_comm n m,advance_stable s m n v hm]
    exact hm
  rw [lowerQuantile_eq_at s hs hc u hu (n+m) hnu,
      lowerQuantile_eq_at s hs hc v (hu.trans huv) (n+m) hnv]
  exact quantileAt_strict s hs hc (n+m) u v huv hv

/-- The two tails share one reference traversal; the upper half reflects
    the lower quantile. Only interior probabilities are valid inputs. -/
def quantile (s : Constraints K) (u : K) : K :=
  if u ≤ 1/2 then lowerQuantile s u else -lowerQuantile s (1-u)

omit [IsStrictOrderedRing K] in
theorem quantile_midpoint (s : Constraints K) (hc : s.fixed < 1/2) :
    quantile s (1/2) = 0 := by
  rw [quantile,ite_eq_left le_rfl,lowerQuantile_central s _ hc.le]
  simp [centralQuantile]

theorem quantile_reflect (s : Constraints K) (hc : s.fixed < 1/2) (u : K) :
    quantile s (1-u) = -quantile s u := by
  rcases lt_trichotomy u (1/2) with h | h | h
  · rw [quantile,ite_eq_right (show ¬ 1-u ≤ 1/2 by linarith),
      quantile,ite_eq_left h.le,show 1-(1-u) = u by ring]
  · subst u
    rw [show (1 : K)-1/2 = 1/2 by norm_num,quantile_midpoint s hc,neg_zero]
  · rw [quantile,ite_eq_left (show 1-u ≤ 1/2 by linarith),
      quantile,ite_eq_right (not_le.mpr h),neg_neg]

theorem quantile_strict (s : Constraints K) (hs : s.Valid) (hc : s.fixed < 1/2)
    (u v : K) (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    quantile s u < quantile s v := by
  have hh : (1/2 : K) ≤ 1-s.fixed := by linarith
  by_cases hvc : v ≤ 1/2
  · rw [quantile,ite_eq_left (huv.le.trans hvc),quantile,ite_eq_left hvc]
    exact lowerQuantile_strict s hs hc u v hu huv (hvc.trans hh)
  · by_cases huc : u ≤ 1/2
    · rw [quantile,ite_eq_left huc,quantile,ite_eq_right hvc]
      have hz : lowerQuantile s (1/2) = 0 := by
        rw [lowerQuantile_central s _ hc.le]
        simp [centralQuantile]
      have hl : lowerQuantile s u ≤ 0 := by
        rcases lt_or_eq_of_le huc with h | h
        · exact (lowerQuantile_strict s hs hc u (1/2) hu h hh).le.trans (le_of_eq hz)
        · rw [h,hz]
      have hr := lowerQuantile_strict s hs hc (1-v) (1/2)
        (by linarith) (by linarith [lt_of_not_ge hvc]) hh
      linarith
    · rw [quantile,ite_eq_right huc,quantile,ite_eq_right hvc]
      have h := lowerQuantile_strict s hs hc (1-v) (1-u)
        (by linarith) (by linarith) (by linarith [lt_of_not_ge huc])
      linarith

end OpenDP.Canonical
