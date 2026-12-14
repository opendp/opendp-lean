module

public import OpenDP.Measurements.CanonicalQuantile
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace OpenDP.Canonical

set_option warningAsError true

noncomputable def Line.toReal (l : Line Rat) : Line ℝ :=
  ⟨l.a,l.delta⟩

noncomputable def Constraints.toReal (s : Constraints Rat) : Constraints ℝ :=
  ⟨s.head.toReal,s.tail.map Line.toReal⟩

@[simp] theorem Line.eval_toReal (l : Line Rat) (u : Rat) :
    l.toReal.eval (u : ℝ) = (l.eval u : ℝ) := by
  simp [Line.eval,Line.toReal]

@[simp] theorem Line.cross_toReal (l : Line Rat) :
    l.toReal.cross = (l.cross : ℝ) := by
  simp [Line.cross,Line.toReal]

theorem Line.valid_toReal (l : Line Rat) (h : l.Valid) : l.toReal.Valid := by
  obtain ⟨ha,hδ,h1⟩ := h
  change 0 ≤ (l.a : ℝ) ∧ 0 ≤ (l.delta : ℝ) ∧ (l.delta : ℝ) ≤ 1
  exact ⟨by exact_mod_cast ha,by exact_mod_cast hδ,by exact_mod_cast h1⟩

theorem Constraints.valid_toReal (s : Constraints Rat) (hs : s.Valid) :
    s.toReal.Valid := by
  intro l hl
  change l ∈ s.head.toReal :: s.tail.map Line.toReal at hl
  rcases List.mem_cons.mp hl with h | h
  · subst l
    exact s.head.valid_toReal (hs _ (by simp))
  · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
    exact m.valid_toReal (hs _ (List.mem_cons.mpr (Or.inr hm)))

private theorem lower_toReal (u : Rat) (l : Line Rat) (ls : List (Line Rat)) :
    lower (u : ℝ) l.toReal (ls.map Line.toReal) = ((lower u l ls : Rat) : ℝ) := by
  induction ls generalizing l with
  | nil => simp [lower]
  | cons m ms ih =>
    simp only [List.map_cons,lower,Line.eval_toReal,ih]
    by_cases h : l.eval u ≤ lower u m ms
    · rw [min_eq_left h,min_eq_left (show (l.eval u : ℝ) ≤ ((lower u m ms : Rat) : ℝ) by exact_mod_cast h)]
    · have h' := le_of_not_ge h
      rw [min_eq_right h',min_eq_right (show ((lower u m ms : Rat) : ℝ) ≤ (l.eval u : ℝ) by exact_mod_cast h')]

private theorem crossing_toReal (l : Line Rat) (ls : List (Line Rat)) :
    crossing l.toReal (ls.map Line.toReal) = ((crossing l ls : Rat) : ℝ) := by
  induction ls generalizing l with
  | nil => simp [crossing]
  | cons m ms ih =>
    simp only [List.map_cons,crossing,Line.cross_toReal,ih]
    by_cases h : l.cross ≤ crossing m ms
    · rw [max_eq_right h,max_eq_right (show (l.cross : ℝ) ≤ ((crossing m ms : Rat) : ℝ) by exact_mod_cast h)]
    · have h' := le_of_not_ge h
      rw [max_eq_left h',max_eq_left (show ((crossing m ms : Rat) : ℝ) ≤ (l.cross : ℝ) by exact_mod_cast h')]

@[simp] theorem Constraints.drift_toReal (s : Constraints Rat) (u : Rat) :
    s.toReal.drift (u : ℝ) = (s.drift u : ℝ) :=
  lower_toReal u s.head s.tail

@[simp] theorem Constraints.fixed_toReal (s : Constraints Rat) :
    s.toReal.fixed = (s.fixed : ℝ) :=
  crossing_toReal s.head s.tail

@[simp] theorem Constraints.width_toReal (s : Constraints Rat) :
    s.toReal.width = (s.width : ℝ) := by
  simp [Constraints.width]

@[simp] theorem Constraints.step_toReal (s : Constraints Rat) (u : Rat) :
    s.toReal.step (u : ℝ) = (s.step u : ℝ) := by
  simp [Constraints.step]

theorem advance_toReal (s : Constraints Rat) (n : Nat) (u : Rat) :
    advance s.toReal n (u : ℝ) = ((((advance s n u).1 : Rat) : ℝ), (advance s n u).2) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    by_cases h : u < s.fixed
    · have h' : (u : ℝ) < s.toReal.fixed := by rw [Constraints.fixed_toReal]; exact_mod_cast h
      simp only [advance,ite_eq_left h,ite_eq_left h',Constraints.step_toReal,ih]
    · simp [advance,h]

@[simp] theorem centralQuantile_toReal (s : Constraints Rat) (u : Rat) :
    centralQuantile s.toReal (u : ℝ) = ((centralQuantile s u : Rat) : ℝ) := by
  simp [centralQuantile]

theorem quantileAt_toReal (s : Constraints Rat) (n : Nat) (u : Rat) :
    quantileAt s.toReal n (u : ℝ) = ((quantileAt s n u : Rat) : ℝ) := by
  simp [quantileAt,advance_toReal]

/-- Agreement is proved with a common sufficient fuel, not by assuming
    that the two ceiling implementations agree. -/
theorem lowerQuantile_toReal (s : Constraints Rat) (hs : s.Valid)
    (hc : s.fixed < 1/2) (u : Rat) (hu : 0 < u) :
    lowerQuantile s.toReal (u : ℝ) = ((lowerQuantile s u : Rat) : ℝ) := by
  have hc' : s.toReal.fixed < 1/2 := by rw [Constraints.fixed_toReal]; have h := Rat.cast_lt (K := ℝ).mpr hc; norm_num at h; exact h
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hn := requiredFuel_reaches s hs hc u hu
  have hn' : s.toReal.fixed ≤ (advance s.toReal (requiredFuel s u) (u : ℝ)).1 := by
    rw [advance_toReal,Constraints.fixed_toReal]
    exact Rat.cast_le.mpr hn
  rw [lowerQuantile_eq_at s.toReal (s.valid_toReal hs) hc' _ hu' _ hn',quantileAt_toReal]
  rfl

theorem quantile_toReal (s : Constraints Rat) (hs : s.Valid)
    (hc : s.fixed < 1/2) (u : Rat) (hu : 0 < u) (hv : u < 1) :
    quantile s.toReal (u : ℝ) = ((quantile s u : Rat) : ℝ) := by
  by_cases h : u ≤ 1/2
  · have h' : (u : ℝ) ≤ 1/2 := by
      have he := Rat.cast_le (K := ℝ).mpr h
      norm_num at he
      exact he
    rw [quantile,ite_eq_left h',quantile,ite_eq_left h,lowerQuantile_toReal s hs hc u hu]
  · have h' : ¬ (u : ℝ) ≤ 1/2 := by
      have he := Rat.cast_lt (K := ℝ).mpr (lt_of_not_ge h)
      norm_num at he
      exact not_le.mpr he
    rw [quantile,ite_eq_right h',quantile,ite_eq_right h]
    have he : 1-(u : ℝ) = ((1-u : Rat) : ℝ) := by push_cast; rfl
    rw [he,lowerQuantile_toReal s hs hc _ (by linarith)]
    simp

end OpenDP.Canonical
