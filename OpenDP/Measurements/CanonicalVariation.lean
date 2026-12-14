module

public import OpenDP.Measurements.CanonicalAlgebra
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Analysis.Convex.Function

@[expose] public section

namespace OpenDP.Canonical

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

set_option warningAsError true

/-- Positive variation of a unimodal continuous CDF difference is bounded
    by its maximum, rather than by the sum of its oscillations. -/
noncomputable def runningMax (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup (h '' Iic x)

theorem runningMax_le (h : ℝ → ℝ) (D : ℝ) (hb : ∀ x, h x ≤ D) (x : ℝ) :
    runningMax h x ≤ D :=
  csSup_le ⟨h x,⟨x,le_rfl,rfl⟩⟩ (by rintro _ ⟨z,_,rfl⟩; exact hb z)

theorem le_runningMax (h : ℝ → ℝ) (D : ℝ) (hb : ∀ x, h x ≤ D)
    (x z : ℝ) (hz : z ≤ x) : h z ≤ runningMax h x :=
  le_csSup ⟨D,by rintro _ ⟨t,_,rfl⟩; exact hb t⟩ ⟨z,hz,rfl⟩

theorem runningMax_mono (h : ℝ → ℝ) (D : ℝ) (hb : ∀ x, h x ≤ D) :
    Monotone (runningMax h) := by
  intro x y hxy
  apply csSup_le (show (h '' Iic x).Nonempty from ⟨h x,⟨x,le_rfl,rfl⟩⟩)
  rintro _ ⟨z,hz,rfl⟩
  exact le_runningMax h D hb y z (hz.trans hxy)

theorem runningMax_nonneg (h : ℝ → ℝ) (D : ℝ) (hb : ∀ x, h x ≤ D)
    (hlim : Tendsto h atBot (𝓝 0)) (x : ℝ) : 0 ≤ runningMax h x := by
  apply le_of_tendsto hlim
  exact eventually_atBot.mpr ⟨x,fun z hz => le_runningMax h D hb x z hz⟩

theorem runningMax_increment (h : ℝ → ℝ) (D : ℝ) (hb : ∀ x, h x ≤ D)
    (L : ℝ) (hL : 0 ≤ L) (hlip : ∀ x y, x ≤ y → h y-h x ≤ L*(y-x))
    (x y : ℝ) (hxy : x ≤ y) :
    runningMax h y-runningMax h x ≤ L*(y-x) := by
  apply sub_le_iff_le_add.mpr
  apply csSup_le (show (h '' Iic y).Nonempty from ⟨h y,⟨y,le_rfl,rfl⟩⟩)
  rintro _ ⟨z,hzy,rfl⟩
  by_cases hzx : z ≤ x
  · have hz := le_runningMax h D hb x z hzx
    linarith [mul_nonneg hL (sub_nonneg.mpr hxy)]
  · have hz := hlip x z (le_of_not_ge hzx)
    have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right hzy x) hL
    linarith [le_runningMax h D hb x x le_rfl]

theorem runningMax_continuous (h : ℝ → ℝ) (D : ℝ) (hb : ∀ x, h x ≤ D)
    (L : ℝ) (hL : 0 ≤ L) (hlip : ∀ x y, x ≤ y → h y-h x ≤ L*(y-x)) :
    Continuous (runningMax h) := by
  let k : ℝ≥0 := ⟨L,hL⟩
  have hh : LipschitzWith k (runningMax h) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    change |runningMax h x-runningMax h y| ≤ L*|x-y|
    rcases le_total y x with hxy | hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr (runningMax_mono h D hb hxy)),
        abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact runningMax_increment h D hb L hL hlip y x hxy
    · rw [abs_of_nonpos (sub_nonpos.mpr (runningMax_mono h D hb hxy)),
        abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub,neg_sub]
      exact runningMax_increment h D hb L hL hlip x y hxy
  exact hh.continuous

theorem runningMax_sub_mono (h : ℝ → ℝ) (D : ℝ) (hb : ∀ x, h x ≤ D)
    (hshape : ∀ x y z, x ≤ y → y ≤ z → min (h x) (h z) ≤ h y) :
    Monotone (fun x => runningMax h x-h x) := by
  intro x y hxy
  have hx := le_runningMax h D hb x x le_rfl
  have hy := le_runningMax h D hb y y le_rfl
  by_cases he : runningMax h x = h x
  · change runningMax h x-h x ≤ runningMax h y-h y
    linarith
  · have hlt : h x < runningMax h x := lt_of_le_of_ne hx (Ne.symm he)
    obtain ⟨v,hv,hvlt⟩ := exists_lt_of_lt_csSup
      (show (h '' Iic x).Nonempty from ⟨h x,⟨x,le_rfl,rfl⟩⟩) hlt
    obtain ⟨z,hzx,rfl⟩ := hv
    have hhy : h y ≤ h x := by
      by_contra! hn
      exact (not_lt_of_ge (hshape z x y hzx hxy)) (lt_min hvlt hn)
    change runningMax h x-h x ≤ runningMax h y-h y
    linarith [runningMax_mono h D hb hxy]

/-- A bounded single-peaked CDF difference majorizes the signed measure
    difference on every measurable event, including disconnected events. -/
theorem stieltjes_unimodal_bound (f g : StieltjesFunction ℝ) (r : ℝ≥0) (D : ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hlim : Tendsto (fun x => f x-(r : ℝ)*g x) atBot (𝓝 0))
    (hb : ∀ x, f x-(r : ℝ)*g x ≤ D)
    (hshape : ∀ x y z, x ≤ y → y ≤ z →
      min (f x-(r : ℝ)*g x) (f z-(r : ℝ)*g z) ≤ f y-(r : ℝ)*g y)
    (L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ x y, x ≤ y → (f y-(r : ℝ)*g y)-(f x-(r : ℝ)*g x) ≤ L*(y-x))
    (E : Set ℝ) (_hE : MeasurableSet E) :
    f.measure E ≤ (r : ℝ≥0∞)*g.measure E+ENNReal.ofReal D := by
  let h : ℝ → ℝ := fun x => f x-(r : ℝ)*g x
  let p := runningMax h
  let n : ℝ → ℝ := fun x => p x-h x
  have hp : Continuous p := runningMax_continuous h D hb L hL hlip
  have hn : Continuous n := hp.sub (hf.sub (continuous_const.mul hg))
  let P : StieltjesFunction ℝ :=
    ⟨p,runningMax_mono h D hb,fun _ => hp.continuousAt.continuousWithinAt⟩
  let N : StieltjesFunction ℝ :=
    ⟨n,runningMax_sub_mono h D hb hshape,fun _ => hn.continuousAt.continuousWithinAt⟩
  have he : f+N = r • g+P := by
    ext x
    change f x+(p x-(f x-(r : ℝ)*g x)) = (r : ℝ)*g x+p x
    ring
  have hm : f.measure+N.measure = r • g.measure+P.measure := by
    calc
      _ = (f+N).measure := (StieltjesFunction.measure_add f N).symm
      _ = (r • g+P).measure := congrArg (fun k : StieltjesFunction ℝ => k.measure) he
      _ = _ := by rw [StieltjesFunction.measure_add,StieltjesFunction.measure_smul]
  have hpoint := congrArg (fun m : Measure ℝ => m E) hm
  simp only [add_apply,smul_apply] at hpoint
  have hp0 : ∀ x, 0 ≤ p x := runningMax_nonneg h D hb hlim
  have hpD : ∀ x, p x ≤ D := runningMax_le h D hb
  have hl : BddBelow (range p) := ⟨0,by rintro _ ⟨x,rfl⟩; exact hp0 x⟩
  have hu : BddAbove (range p) := ⟨D,by rintro _ ⟨x,rfl⟩; exact hpD x⟩
  have hP : P.measure univ ≤ ENNReal.ofReal D := by
    rw [StieltjesFunction.measure_univ P
      (tendsto_atBot_ciInf (runningMax_mono h D hb) hl)
      (tendsto_atTop_ciSup (runningMax_mono h D hb) hu)]
    apply ENNReal.ofReal_le_ofReal
    have h0 : 0 ≤ ⨅ x, p x := le_ciInf hp0
    have hD : (⨆ x, p x) ≤ D := ciSup_le hpD
    linarith
  calc
    f.measure E ≤ f.measure E+N.measure E := le_add_right le_rfl
    _ = (r : ℝ≥0∞)*g.measure E+P.measure E := hpoint
    _ ≤ _ := add_le_add_right ((measure_mono (subset_univ E)).trans hP) _

end OpenDP.Canonical
