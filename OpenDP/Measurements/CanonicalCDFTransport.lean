module

public import OpenDP.Measurements.CanonicalCDF

@[expose] public section

namespace OpenDP.Canonical

open Set

set_option warningAsError true

theorem Line.tradeoff_continuous (l : Line ℝ) : Continuous l.tradeoff := by
  unfold Line.tradeoff
  fun_prop

theorem envelope_continuous (l : Line ℝ) (ls : List (Line ℝ)) :
    Continuous (fun u => envelope u l ls) := by
  induction ls generalizing l with
  | nil => exact l.tradeoff_continuous
  | cons k ks ih =>
    change Continuous (fun u => max (l.tradeoff u) (envelope u k ks))
    exact l.tradeoff_continuous.max (ih k)

theorem Constraints.tradeoff_continuous (s : Constraints ℝ) : Continuous s.tradeoff :=
  envelope_continuous s.head s.tail

theorem Constraints.tradeoff_convex (s : Constraints ℝ) (hs : s.Valid) :
    ConvexOn ℝ univ s.tradeoff := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  obtain ⟨hx,hxl⟩ := (s.tradeoff_le_iff hs x (s.tradeoff x)).mp le_rfl
  obtain ⟨hy,hyl⟩ := (s.tradeoff_le_iff hs y (s.tradeoff y)).mp le_rfl
  apply (s.tradeoff_le_iff hs _ _).mpr
  refine ⟨add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy),?_⟩
  intro l hl
  obtain ⟨h1,h2⟩ := hxl l hl
  obtain ⟨h3,h4⟩ := hyl l hl
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_left h3 hb,
      congrArg (fun t : ℝ => (1-l.delta)*t) hab]
  · nlinarith [mul_le_mul_of_nonneg_left h2 ha,mul_le_mul_of_nonneg_left h4 hb,
      congrArg (fun t : ℝ => (1-l.delta)*t) hab]

theorem cdf_quantile_add_one (s : Constraints ℝ) (hs : s.Valid)
    (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2) (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdf s (quantile s u+1) = 1-s.tradeoff u := by
  have h0 := s.tradeoff_nonneg hs u
  by_cases h : s.tradeoff u = 0
  · rw [h,sub_zero]
    apply le_antisymm (cdf_le_one s _) _
    by_contra! hn
    obtain ⟨v,hv,hv1⟩ := exists_between hn
    have hvi : v ∈ Ioo (0 : ℝ) 1 := ⟨(cdf_nonneg s _).trans_lt hv,hv1⟩
    exact (not_le_of_gt hv) (le_cdf s v _ hvi
      (quantile_transport_endpoint s hs hc0 hc u v hu.1 hu.2 hvi.1 hvi.2 h).le)
  · have hf : 0 < s.tradeoff u := lt_of_le_of_ne h0 (Ne.symm h)
    rw [← quantile_transport s hs hc0 hc u hu.1 hu.2 hf]
    exact cdf_quantile s hs hc _ ⟨by linarith [hu.1,s.tradeoff_le_diagonal hs u hu.1.le hu.2.le],
      by linarith⟩

/-- At the left support endpoint equality need not hold; the upper
    inequality suffices there. The proof uses interior probabilities
    and continuity of the tradeoff, not a quantile at zero or one. -/
theorem cdf_add_one_le (s : Constraints ℝ) (hs : s.Valid)
    (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2) (x : ℝ) :
    cdf s (x+1) ≤ 1-s.tradeoff (cdf s x) := by
  let p := cdf s x
  have hp0 : 0 ≤ p := cdf_nonneg s x
  have hp1 : p ≤ 1 := cdf_le_one s x
  by_cases hp : p = 1
  · change cdf s (x+1) ≤ 1-s.tradeoff p
    rw [hp]
    have ht : s.tradeoff 1 = 0 := le_antisymm
      (by simpa using s.tradeoff_le_diagonal hs 1 (by norm_num) le_rfl)
      (s.tradeoff_nonneg hs 1)
    rw [ht,sub_zero]
    exact cdf_le_one s _
  · change cdf s (x+1) ≤ 1-s.tradeoff p
    by_contra! h
    let e := cdf s (x+1)-(1-s.tradeoff p)
    have he : 0 < e := by dsimp [e]; linarith
    obtain ⟨d,hd,hcont⟩ := Metric.continuousAt_iff.mp
      s.tradeoff_continuous.continuousAt e he
    let v := p+min (d/2) ((1-p)/2)
    have hm : 0 < min (d/2) ((1-p)/2) := lt_min (by linarith)
      (by linarith [lt_of_le_of_ne hp1 hp])
    have hvp : p < v := by dsimp [v]; linarith
    have hvi : v ∈ Ioo (0 : ℝ) 1 := ⟨hp0.trans_lt hvp,
      by dsimp [v]; linarith [min_le_right (d/2) ((1-p)/2),lt_of_le_of_ne hp1 hp]⟩
    have hvd : dist v p < d := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hvp.le)]
      dsimp [v]
      linarith [min_le_left (d/2) ((1-p)/2)]
    have hh := hcont hvd
    rw [Real.dist_eq] at hh
    have hq := quantile_lt_of_cdf_lt s v x hvi hvp
    have hF := cdf_mono s (show x+1 ≤ quantile s v+1 by linarith)
    rw [cdf_quantile_add_one s hs hc0 hc v hvi] at hF
    have hh' := (abs_lt.mp hh).1
    dsimp [e] at hh'
    linarith

theorem cdf_add_one_eq (s : Constraints ℝ) (hs : s.Valid)
    (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2) (x : ℝ) (hx : 0 < cdf s x) :
    cdf s (x+1) = 1-s.tradeoff (cdf s x) := by
  apply le_antisymm (cdf_add_one_le s hs hc0 hc x) _
  let p := cdf s x
  change 1-s.tradeoff p ≤ cdf s (x+1)
  by_contra! h
  let e := 1-s.tradeoff p-cdf s (x+1)
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨d,hd,hcont⟩ := Metric.continuousAt_iff.mp
    s.tradeoff_continuous.continuousAt e he
  let v := p-min (d/2) (p/2)
  have hm : 0 < min (d/2) (p/2) := lt_min (by linarith) (by change 0 < p/2; linarith)
  have hvp : v < p := by dsimp [v]; linarith
  have hvi : v ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [v]; linarith [min_le_right (d/2) (p/2)],
      hvp.trans_le (cdf_le_one s x)⟩
  have hvd : dist v p < d := by
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hvp.le)]
    dsimp [v]
    linarith [min_le_left (d/2) (p/2)]
  have hh := hcont hvd
  rw [Real.dist_eq] at hh
  have hq := quantile_lt_of_lt_cdf s hs hc v x hvi hvp
  have hF := cdf_mono s (show quantile s v+1 ≤ x+1 by linarith)
  rw [cdf_quantile_add_one s hs hc0 hc v hvi] at hF
  have hh' := (abs_lt.mp hh).2
  dsimp [e] at hh'
  linarith

theorem objective_concave (s : Constraints ℝ) (hs : s.Valid) (r : ℝ) :
    ConcaveOn ℝ univ (fun u => 1-s.tradeoff u-r*u) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb hab
  have h := (s.tradeoff_convex hs).2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  linarith

theorem cdf_difference_unimodal (s : Constraints ℝ) (hs : s.Valid)
    (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2) (r x y z : ℝ) (hxy : x ≤ y) (hyz : y ≤ z) :
    min (cdf s (x+1)-r*cdf s x) (cdf s (z+1)-r*cdf s z) ≤
      cdf s (y+1)-r*cdf s y := by
  by_cases hy : cdf s y = 0
  · have hx : cdf s x = 0 := le_antisymm ((cdf_mono s hxy).trans hy.le) (cdf_nonneg s x)
    apply (min_le_left _ _).trans
    rw [hx,hy,mul_zero,sub_zero,sub_zero]
    exact cdf_mono s (by linarith)
  · have he := cdf_add_one_eq s hs hc0 hc y (lt_of_le_of_ne (cdf_nonneg s y) (Ne.symm hy))
    rw [he]
    have h := (objective_concave s hs r).ge_on_segment
      (mem_univ (cdf s x)) (mem_univ (cdf s z))
      (by rw [segment_eq_Icc (cdf_mono s (hxy.trans hyz))]; exact ⟨cdf_mono s hxy,cdf_mono s hyz⟩)
    apply le_trans (min_le_min _ _) h
    · linarith [cdf_add_one_le s hs hc0 hc x]
    · linarith [cdf_add_one_le s hs hc0 hc z]

end OpenDP.Canonical
