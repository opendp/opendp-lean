module

public import OpenDP.Measurements.CanonicalQuantile
public import Mathlib.Analysis.Convex.Function

@[expose] public section

namespace OpenDP.Canonical

set_option warningAsError true

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem Constraints.drift_concave (s : Constraints K) :
    ConcaveOn K Set.univ s.drift := by
  refine ⟨convex_univ,?_⟩
  intro u _ v _ a b ha hb hab
  apply s.le_drift
  intro l hl
  have h1 := mul_le_mul_of_nonneg_left (s.drift_le u l hl) ha
  have h2 := mul_le_mul_of_nonneg_left (s.drift_le v l hl) hb
  simp only [smul_eq_mul]
  unfold Line.eval at *
  have he := congrArg (fun x : K => x*l.delta) hab
  linarith

theorem Constraints.step_concave (s : Constraints K) :
    ConcaveOn K Set.univ s.step := by
  refine ⟨convex_univ,?_⟩
  intro u _ v _ a b ha hb hab
  have h := s.drift_concave.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  unfold Constraints.step
  linarith

theorem centralQuantile_concave (s : Constraints K) :
    ConcaveOn K Set.univ (centralQuantile s) := by
  refine ⟨convex_univ,?_⟩
  intro u _ v _ a b _ _ hab
  simp only [smul_eq_mul,centralQuantile,div_eq_mul_inv]
  have he := congrArg (fun x : K => x*(1/2)*s.width⁻¹) hab
  linarith

theorem quantileAt_le_central (s : Constraints K) (hs : s.Valid) (hc : s.fixed < 1/2)
    (n : Nat) (u : K) : quantileAt s n u ≤ centralQuantile s u := by
  induction n generalizing u with
  | zero => simp [quantileAt,advance]
  | succ n ih =>
    by_cases h : u < s.fixed
    · rw [quantileAt_tail s n u h]
      have hmono := s.drift_mono hs h.le
      rw [s.drift_fixed hs] at hmono
      have he : centralQuantile s (s.step u)-1 ≤ centralQuantile s u := by
        have hw := s.width_pos hc
        unfold centralQuantile Constraints.step
        have he : s.drift u/s.width ≤ 1 := (div_le_iff₀ hw).mpr (by simpa using hmono)
        rw [add_sub_right_comm,add_div]
        linarith
      exact (sub_le_sub_right (ih _) _).trans he
    · rw [quantileAt_central s _ u (le_of_not_gt h)]

/-- The piecewise recurrence equals a minimum of two globally concave
    functions. This also establishes continuity at the central boundary. -/
theorem quantileAt_succ_min (s : Constraints K) (hs : s.Valid) (hc : s.fixed < 1/2)
    (n : Nat) (u : K) :
    quantileAt s (n+1) u =
      min (centralQuantile s u) (quantileAt s n (s.step u)-1) := by
  by_cases h : u < s.fixed
  · rw [quantileAt_tail s n u h]
    exact (min_eq_right (by
      rw [← quantileAt_tail s n u h]
      exact quantileAt_le_central s hs hc _ _)).symm
  · have hu := le_of_not_gt h
    have hd := s.drift_mono hs hu
    rw [s.drift_fixed hs] at hd
    have hstep : s.fixed ≤ s.step u := by
      unfold Constraints.step
      linarith [s.width_pos hc]
    rw [quantileAt_central s (n+1) u hu,quantileAt_central s n _ hstep]
    apply (min_eq_left _).symm
    have hw := s.width_pos hc
    unfold centralQuantile Constraints.step
    have he : 1 ≤ s.drift u/s.width := (le_div_iff₀ hw).mpr (by simpa using hd)
    rw [add_sub_right_comm,add_div]
    linarith

theorem quantileAt_mono_concave (s : Constraints K) (hs : s.Valid) (hc : s.fixed < 1/2)
    (n : Nat) : Monotone (quantileAt s n) ∧ ConcaveOn K Set.univ (quantileAt s n) := by
  induction n with
  | zero =>
    have he : quantileAt s 0 = centralQuantile s := by funext u; simp [quantileAt,advance]
    rw [he]
    exact ⟨(centralQuantile_strictMono s hc).monotone,centralQuantile_concave s⟩
  | succ n ih =>
    have he : quantileAt s (n+1) = fun u =>
        min (centralQuantile s u) (quantileAt s n (s.step u)-1) :=
      funext (quantileAt_succ_min s hs hc n)
    rw [he]
    refine ⟨?_,?_⟩
    · intro u v huv
      have hstep : s.step u ≤ s.step v := (s.step_strictMono hs).monotone huv
      exact min_le_min ((centralQuantile_strictMono s hc).monotone huv)
        (sub_le_sub_right (ih.1 hstep) _)
    · refine (centralQuantile_concave s).inf ?_
      have hcomp : ConcaveOn K Set.univ (fun u => quantileAt s n (s.step u)) := by
        refine ⟨convex_univ,?_⟩
        intro u _ v _ a b ha hb hab
        have h := s.step_concave.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
        exact (ih.2.2 (Set.mem_univ (s.step u)) (Set.mem_univ (s.step v)) ha hb hab).trans (ih.1 h)
      exact hcomp.sub (convexOn_const _ convex_univ)

/-- Quantile increments dominate those of the central affine map.
    Consequently the inverse CDF is globally Lipschitz. -/
theorem quantileAt_increment (s : Constraints K) (hs : s.Valid) (hc : s.fixed < 1/2)
    (n : Nat) : Monotone (fun u => quantileAt s n u-centralQuantile s u) := by
  induction n with
  | zero => intro u v huv; simp [quantileAt,advance]
  | succ n ih =>
    intro u v huv
    change quantileAt s (n+1) u-centralQuantile s u ≤ quantileAt s (n+1) v-centralQuantile s v
    rw [quantileAt_succ_min s hs hc n u,quantileAt_succ_min s hs hc n v]
    have hstep : s.step u ≤ s.step v := (s.step_strictMono hs).monotone huv
    have h1 := ih hstep
    dsimp at h1
    have h2 : centralQuantile s (s.step u)-centralQuantile s u ≤
        centralQuantile s (s.step v)-centralQuantile s v := by
      have hd := s.drift_mono hs huv
      have he (x : K) : centralQuantile s (s.step x)-centralQuantile s x = s.drift x/s.width := by
        unfold centralQuantile Constraints.step
        ring
      rw [he,he]
      exact div_le_div_of_nonneg_right hd (s.width_pos hc).le
    have h3 : quantileAt s n (s.step u)-1-centralQuantile s u ≤
        quantileAt s n (s.step v)-1-centralQuantile s v := by linarith
    rw [← min_sub_sub_right,← min_sub_sub_right,sub_self,sub_self]
    exact min_le_min le_rfl h3

variable [FloorRing K]

theorem lowerQuantile_concave (s : Constraints K) (hs : s.Valid) (hc : s.fixed < 1/2) :
    ConcaveOn K (Set.Ioi 0) (lowerQuantile s) := by
  refine ⟨convex_Ioi _,?_⟩
  intro u hu v hv a b ha hb hab
  let w := a*u+b*v
  have hw : 0 < w := by
    change 0 < u at hu
    change 0 < v at hv
    dsimp [w]
    rcases lt_or_eq_of_le ha with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hv.le)
    · have hb' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hu.le) (mul_pos hb' hv)
  let nu := requiredFuel s u
  let nv := requiredFuel s v
  let nw := requiredFuel s w
  let n := nu+nv+nw
  have stable (x : K) (hx : 0 < x) (hn : requiredFuel s x ≤ n) :
      lowerQuantile s x = quantileAt s n x := by
    have h := requiredFuel_reaches s hs hc x hx
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
    rw [hk]
    exact (lowerQuantile_eq_at s hs hc x hx _ h).trans (quantileAt_stable s _ _ _ h).symm
  have h1 := stable u hu (by dsimp [n,nu]; omega)
  have h2 := stable v hv (by dsimp [n,nv]; omega)
  have h3 := stable w hw (by dsimp [n,nw]; omega)
  change a*lowerQuantile s u+b*lowerQuantile s v ≤ lowerQuantile s w
  rw [h1,h2,h3]
  exact (quantileAt_mono_concave s hs hc n).2.2
    (Set.mem_univ u) (Set.mem_univ v) ha hb hab

theorem lowerQuantile_increment (s : Constraints K) (hs : s.Valid) (hc : s.fixed < 1/2)
    (u v : K) (hu : 0 < u) (huv : u ≤ v) :
    centralQuantile s v-centralQuantile s u ≤ lowerQuantile s v-lowerQuantile s u := by
  let nu := requiredFuel s u
  let nv := requiredFuel s v
  have h1 := requiredFuel_reaches s hs hc u hu
  have h2 := requiredFuel_reaches s hs hc v (hu.trans_le huv)
  have he1 : lowerQuantile s u = quantileAt s (nu+nv) u :=
    (lowerQuantile_eq_at s hs hc u hu nu h1).trans (quantileAt_stable s nu nv u h1).symm
  have he2 : lowerQuantile s v = quantileAt s (nu+nv) v := by
    rw [Nat.add_comm nu nv]
    exact (lowerQuantile_eq_at s hs hc v (hu.trans_le huv) nv h2).trans
      (quantileAt_stable s nv nu v h2).symm
  rw [he1,he2]
  have h := quantileAt_increment s hs hc (nu+nv) huv
  dsimp at h
  linarith

end OpenDP.Canonical
