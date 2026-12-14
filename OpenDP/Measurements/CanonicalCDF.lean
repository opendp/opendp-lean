module

public import OpenDP.Measurements.CanonicalShape
public import OpenDP.Measurements.CanonicalTransport
public import Mathlib.MeasureTheory.Measure.Stieltjes

@[expose] public section

namespace OpenDP.Canonical

open Set

set_option warningAsError true

/-- The generalized inverse of the strictly increasing reference
    quantile. Including zero covers bounded support without assigning an
    arbitrary value to the quantile at probability zero. -/
noncomputable def cdfSet (s : Constraints ℝ) (x : ℝ) : Set ℝ :=
  insert 0 {u | u ∈ Ioo (0 : ℝ) 1 ∧ quantile s u ≤ x}

noncomputable def cdf (s : Constraints ℝ) (x : ℝ) : ℝ :=
  sSup (cdfSet s x)

theorem cdfSet_nonempty (s : Constraints ℝ) (x : ℝ) : (cdfSet s x).Nonempty :=
  ⟨0,mem_insert _ _⟩

theorem cdfSet_bdd (s : Constraints ℝ) (x : ℝ) : BddAbove (cdfSet s x) := by
  refine ⟨1,?_⟩
  intro u hu
  rcases mem_insert_iff.mp hu with h | h
  · rw [h]
    norm_num
  · exact h.1.2.le

theorem cdf_nonneg (s : Constraints ℝ) (x : ℝ) : 0 ≤ cdf s x :=
  le_csSup (cdfSet_bdd s x) (mem_insert _ _)

theorem cdf_le_one (s : Constraints ℝ) (x : ℝ) : cdf s x ≤ 1 :=
  csSup_le (cdfSet_nonempty s x) (by
    intro u hu
    rcases mem_insert_iff.mp hu with h | h
    · rw [h]; norm_num
    · exact h.1.2.le)

theorem cdf_mono (s : Constraints ℝ) : Monotone (cdf s) := by
  intro x y hxy
  apply csSup_le (cdfSet_nonempty s x)
  intro u hu
  apply le_csSup (cdfSet_bdd s y)
  rcases mem_insert_iff.mp hu with h | h
  · exact mem_insert_iff.mpr (Or.inl h)
  · exact mem_insert_iff.mpr (Or.inr ⟨h.1,h.2.trans hxy⟩)

theorem le_cdf (s : Constraints ℝ) (u x : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1)
    (h : quantile s u ≤ x) : u ≤ cdf s x :=
  le_csSup (cdfSet_bdd s x) (mem_insert_iff.mpr (Or.inr ⟨hu,h⟩))

theorem quantile_lt_of_lt_cdf (s : Constraints ℝ) (hs : s.Valid) (hc : s.fixed < 1/2)
    (u x : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) (h : u < cdf s x) :
    quantile s u < x := by
  obtain ⟨v,hv,huv⟩ := exists_lt_of_lt_csSup (cdfSet_nonempty s x) h
  rcases mem_insert_iff.mp hv with h0 | hv
  · rw [h0] at huv
    exact (not_lt_of_ge hu.1.le huv).elim
  · exact (quantile_strict s hs hc u v hu.1 huv hv.1.2).trans_le hv.2

theorem cdf_le_of_quantile_lt (s : Constraints ℝ) (hs : s.Valid) (hc : s.fixed < 1/2)
    (u x : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) (h : x < quantile s u) : cdf s x ≤ u := by
  by_contra! he
  exact (not_lt_of_ge h.le) (quantile_lt_of_lt_cdf s hs hc u x hu he)

theorem quantile_lt_of_cdf_lt (s : Constraints ℝ)
    (u x : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) (h : cdf s x < u) : x < quantile s u := by
  by_contra! he
  exact (not_lt_of_ge (le_cdf s u x hu he)) h

theorem cdf_quantile (s : Constraints ℝ) (hs : s.Valid) (hc : s.fixed < 1/2)
    (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : cdf s (quantile s u) = u := by
  apply le_antisymm _ (le_cdf s _ _ hu le_rfl)
  by_contra! h
  exact (lt_irrefl _) (quantile_lt_of_lt_cdf s hs hc u (quantile s u) hu h)

theorem cdf_reflect (s : Constraints ℝ) (hs : s.Valid) (hc : s.fixed < 1/2)
    (x : ℝ) : cdf s (-x) = 1-cdf s x := by
  have h1 := cdf_nonneg s x
  have h2 := cdf_le_one s x
  have h3 := cdf_nonneg s (-x)
  have h4 := cdf_le_one s (-x)
  apply le_antisymm
  · by_contra! h
    obtain ⟨u,hu,hv⟩ := exists_between h
    have hui : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
    have hvi : 1-u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hui.2],by linarith [hui.1]⟩
    have hq := quantile_lt_of_lt_cdf s hs hc u (-x) hui hv
    have hq' : x < quantile s (1-u) := by rw [quantile_reflect s hc u]; linarith
    have hle := cdf_le_of_quantile_lt s hs hc (1-u) x hvi hq'
    linarith
  · by_contra! h
    obtain ⟨u,hu,hv⟩ := exists_between h
    have hui : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
    have hvi : 1-u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hui.2],by linarith [hui.1]⟩
    have hq := quantile_lt_of_cdf_lt s u (-x) hui hu
    have hq' : quantile s (1-u) < x := by rw [quantile_reflect s hc u]; linarith
    have hle := le_cdf s (1-u) x hvi hq'.le
    linarith

theorem quantile_increment (s : Constraints ℝ) (hs : s.Valid) (hc : s.fixed < 1/2)
    (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) (hv : v < 1) :
    (v-u)/s.width ≤ quantile s v-quantile s u := by
  have hhalf : (1/2 : ℝ) ≤ 1-s.fixed := by linarith
  have lower (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1/2) :
      (y-x)/s.width ≤ quantile s y-quantile s x := by
    rw [quantile_lower_eq s hc y (hy.trans hhalf),
      quantile_lower_eq s hc x (hxy.trans (hy.trans hhalf))]
    have hh := lowerQuantile_increment s hs hc x y hx hxy
    unfold centralQuantile at hh
    rw [← sub_div] at hh
    convert hh using 1 ; ring
  by_cases h : v ≤ 1/2
  · exact lower u v hu huv h
  · by_cases h' : 1/2 ≤ u
    · have hh := lower (1-v) (1-u) (by linarith) (by linarith) (by linarith)
      rw [quantile_reflect s hc u,quantile_reflect s hc v] at hh
      convert hh using 1 <;> ring
    · have h1 := lower u (1/2) hu (by linarith) le_rfl
      have h2 := lower (1-v) (1/2) (by linarith) (by linarith) le_rfl
      rw [quantile_reflect s hc v] at h2
      rw [quantile_midpoint s hc] at h1 h2
      have he : (1/2-u)/s.width+(1/2-(1-v))/s.width = (v-u)/s.width := by ring
      linarith

theorem cdf_increment (s : Constraints ℝ) (hs : s.Valid) (hc : s.fixed < 1/2)
    (x y : ℝ) (hxy : x ≤ y) : cdf s y-cdf s x ≤ s.width*(y-x) := by
  by_contra! h
  let e := (cdf s y-cdf s x-s.width*(y-x))/3
  have he : 0 < e := by dsimp [e]; linarith
  have hw := s.width_pos hc
  have hnon := mul_nonneg hw.le (sub_nonneg.mpr hxy)
  let u := cdf s x+e
  let v := cdf s y-e
  have huv : u < v := by dsimp [u,v,e]; linarith
  have hu : u ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by dsimp [u]; linarith [cdf_nonneg s x],?_⟩
    have hv : v < 1 := by dsimp [v]; linarith [cdf_le_one s y]
    exact huv.trans hv
  have hv : v ∈ Ioo (0 : ℝ) 1 :=
    ⟨hu.1.trans huv,by dsimp [v]; linarith [cdf_le_one s y]⟩
  have hqu := quantile_lt_of_cdf_lt s u x hu (by dsimp [u]; linarith)
  have hqv := quantile_lt_of_lt_cdf s hs hc v y hv (by dsimp [v]; linarith)
  have hinc := (div_le_iff₀ hw).mp (quantile_increment s hs hc u v hu.1 huv.le hv.2)
  have hdist := mul_lt_mul_of_pos_right (show quantile s v-quantile s u < y-x by linarith) hw
  dsimp [u,v,e] at hinc
  linarith

theorem cdf_lipschitz (s : Constraints ℝ) (hs : s.Valid) (hc : s.fixed < 1/2) :
    ∀ x y : ℝ, |cdf s y-cdf s x| ≤ s.width*|y-x| := by
  intro x y
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (cdf_mono s h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact cdf_increment s hs hc x y h
  · rw [abs_of_nonpos (sub_nonpos.mpr (cdf_mono s h)),abs_of_nonpos (sub_nonpos.mpr h),
      neg_sub,neg_sub]
    exact cdf_increment s hs hc y x h

theorem cdf_continuous (s : Constraints ℝ) (hs : s.Valid) (hc : s.fixed < 1/2) :
    Continuous (cdf s) := by
  let k : NNReal := ⟨s.width,(s.width_pos hc).le⟩
  have h : LipschitzWith k (cdf s) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    exact cdf_lipschitz s hs hc y x
  exact h.continuous

theorem cdf_half (s : Constraints ℝ) (hs : s.Valid) (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2) :
    cdf s (1/2) = 1-s.fixed := by
  have hq : quantile s (1-s.fixed) = 1/2 := by
    rw [quantile_lower_eq s hc _ le_rfl,lowerQuantile_central s _ (by linarith),
      centralQuantile_one_sub_fixed s hc]
  rw [← hq,cdf_quantile s hs hc _ ⟨by linarith,by linarith⟩]

/-- The density is nondecreasing up to the right central boundary,
    expressed without differentiating the piecewise-affine quantile. -/
theorem cdf_convex_left (s : Constraints ℝ) (hs : s.Valid)
    (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2) : ConvexOn ℝ (Iic (1/2 : ℝ)) (cdf s) := by
  refine ⟨convex_Iic _,?_⟩
  intro x hx y hy a b ha hb hab
  change x ≤ 1/2 at hx
  change y ≤ 1/2 at hy
  change cdf s (a*x+b*y) ≤ a*cdf s x+b*cdf s y
  let z := a*x+b*y
  let t := a*cdf s x+b*cdf s y
  have hzh : z ≤ 1/2 := by
    dsimp [z]
    nlinarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]
  have hx1 := (cdf_mono s hx).trans (cdf_half s hs hc0 hc).le
  have hy1 := (cdf_mono s hy).trans (cdf_half s hs hc0 hc).le
  have hz1 := (cdf_mono s hzh).trans (cdf_half s hs hc0 hc).le
  have ht0 : 0 ≤ t := add_nonneg (mul_nonneg ha (cdf_nonneg s x)) (mul_nonneg hb (cdf_nonneg s y))
  change cdf s z ≤ t
  by_contra! h
  let e := min ((cdf s z-t)/2) (s.fixed/2)
  have he : 0 < e := lt_min (by linarith) (by linarith)
  have he1 := min_le_left ((cdf s z-t)/2) (s.fixed/2)
  have he2 := min_le_right ((cdf s z-t)/2) (s.fixed/2)
  let u := cdf s x+e
  let v := cdf s y+e
  let w := a*u+b*v
  have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [u]; linarith [cdf_nonneg s x],
    by dsimp [u]; linarith⟩
  have hv : v ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [v]; linarith [cdf_nonneg s y],
    by dsimp [v]; linarith⟩
  have hw : w = t+e := by dsimp [w,u,v,t]; nlinarith
  have hw0 : 0 < w := by rw [hw]; linarith
  have hwz : w < cdf s z := by rw [hw]; linarith
  have hwi : w ∈ Ioo (0 : ℝ) 1 := ⟨hw0,hwz.trans_le (cdf_le_one s z)⟩
  have hq (x u : ℝ) (hx : x ≤ 1/2) (hu : u ∈ Ioo (0 : ℝ) 1)
      (h : cdf s x < u) : x < lowerQuantile s u := by
    by_cases huc : u ≤ 1-s.fixed
    · rw [← quantile_lower_eq s hc u huc]
      exact quantile_lt_of_cdf_lt s u x hu h
    · rw [lowerQuantile_central s _ (by linarith [lt_of_not_ge huc])]
      have he := centralQuantile_strictMono s hc (lt_of_not_ge huc)
      rw [centralQuantile_one_sub_fixed s hc] at he
      exact hx.trans_lt he
  have hqu := hq x u hx hu (by dsimp [u]; linarith)
  have hqv := hq y v hy hv (by dsimp [v]; linarith)
  have hconc := (lowerQuantile_concave s hs hc).2 hu.1 hv.1 ha hb hab
  change a*lowerQuantile s u+b*lowerQuantile s v ≤ lowerQuantile s w at hconc
  have hlt : z < a*lowerQuantile s u+b*lowerQuantile s v := by
    dsimp [z]
    rcases lt_or_eq_of_le ha with ha' | ha'
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hqu ha')
        (mul_le_mul_of_nonneg_left hqv.le hb)
    · have hb' : 0 < b := by linarith
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hqu.le ha)
        (mul_lt_mul_of_pos_left hqv hb')
  have hqw := quantile_lt_of_lt_cdf s hs hc w z hwi hwz
  rw [quantile_lower_eq s hc w (hwz.le.trans hz1)] at hqw
  linarith

theorem cdf_concave_right (s : Constraints ℝ) (hs : s.Valid)
    (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2) :
    ConcaveOn ℝ (Ici (-(1/2 : ℝ))) (cdf s) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  change -(1/2 : ℝ) ≤ x at hx
  change -(1/2 : ℝ) ≤ y at hy
  have h := (cdf_convex_left s hs hc0 hc).2
    (show -x ∈ Iic (1/2 : ℝ) by change -x ≤ 1/2; linarith)
    (show -y ∈ Iic (1/2 : ℝ) by change -y ≤ 1/2; linarith) ha hb hab
  change cdf s (a*(-x)+b*(-y)) ≤ a*cdf s (-x)+b*cdf s (-y) at h
  rw [show a*(-x)+b*(-y) = -(a*x+b*y) by ring,cdf_reflect s hs hc,
    cdf_reflect s hs hc,cdf_reflect s hs hc] at h
  change a*cdf s x+b*cdf s y ≤ cdf s (a*x+b*y)
  linarith

end OpenDP.Canonical
