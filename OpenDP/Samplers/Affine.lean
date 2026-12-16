module

public import OpenDP.Samplers.PrefixRefinement
public meta import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import OpenDP.Numerics.ReleaseRounding

@[expose] public section

open scoped ENNReal

namespace OpenDP.Compact.Sampler

open OpenDP.Numerics
open OpenDP.Sampling (Byte)
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Refine a single uniform prefix after an exact affine change of
    variables. A negative slope is used for negative deviates. -/
def affineLower (location scale : Rat) (p : UniformPrefix) : Rat :=
  min (location+scale*p.lower) (location+scale*p.upper)

def affineUpper (location scale : Rat) (p : UniformPrefix) : Rat :=
  max (location+scale*p.lower) (location+scale*p.upper)

theorem affineIntervalBounds (location scale lo hi : Rat) (w : ℝ)
    (h : (lo : ℝ) ≤ w ∧ w ≤ (hi : ℝ)) :
    ((min (location+scale*lo) (location+scale*hi) : Rat) : ℝ) ≤ (location : ℝ)+(scale : ℝ)*w ∧
      (location : ℝ)+(scale : ℝ)*w ≤ ((max (location+scale*lo) (location+scale*hi) : Rat) : ℝ) := by
  push_cast
  by_cases hs : 0 ≤ (scale : ℝ)
  · exact ⟨(min_le_left _ _).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left h.1 hs) _),
      (add_le_add_right (mul_le_mul_of_nonneg_left h.2 hs) _).trans (le_max_right _ _)⟩
  · have hs' := le_of_not_ge hs
    exact ⟨(min_le_right _ _).trans (add_le_add_right
        (mul_le_mul_of_nonpos_left h.2 hs') _),
      (add_le_add_right (mul_le_mul_of_nonpos_left h.1 hs') _).trans (le_max_left _ _)⟩

theorem affineBounds (location scale : Rat) (p : UniformPrefix)
    (w : ℝ) (hw : p.contains w) :
    (affineLower location scale p : ℝ) ≤ (location : ℝ)+(scale : ℝ)*w ∧
      (location : ℝ)+(scale : ℝ)*w ≤ (affineUpper location scale p : ℝ) := by
  have h := (p.contains_bounds w).1 hw
  exact affineIntervalBounds location scale p.lower p.upper w ⟨h.1,h.2.le⟩

def affineDecision (fmt : ReleaseFormat) (location scale : Rat) (p : UniformPrefix) : Option (Model fmt.val) :=
  roundReleaseInterval fmt (affineLower location scale p) (affineUpper location scale p)

theorem affineDecision_sound (fmt : ReleaseFormat) (location scale : Rat) (p : UniformPrefix)
    (w : ℝ) (hw : p.contains w) (r : (Model fmt.val))
    (hr : affineDecision fmt location scale p = some r) :
    Model.toReal r = releaseReal fmt ((location : ℝ)+(scale : ℝ)*w) := by
  obtain ⟨hl,hh⟩ := affineBounds location scale p w hw
  exact roundReleaseInterval_sound fmt _ _ _ r hl hh hr

def affineBody (fmt : ReleaseFormat) (location scale : Rat) (p : UniformPrefix) :
    Sampler (Sum ((Model fmt.val) × UniformPrefix) UniformPrefix) :=
  refineUntilBody (affineDecision fmt location scale) UniformPrefix.refine p

theorem affineProgress (fmt : ReleaseFormat) (location scale : Rat) : Progress (affineBody fmt location scale) :=
  refineUntilProgress (affineDecision fmt location scale) UniformPrefix.refine
    (fun q _ => q.refine_consumes)

def affinePrefix (fmt : ReleaseFormat) (location scale : Rat) (p : UniformPrefix) :
    Sampler ((Model fmt.val) × UniformPrefix) :=
  refinePrefix fmt (affineDecision fmt location scale) p

theorem affinePrefix_step (fmt : ReleaseFormat) (location scale : Rat) (p : UniformPrefix) (xs : List Byte) :
    (affinePrefix fmt location scale p).logical xs =
      match affineDecision fmt location scale p with
      | some r => some ((r,p),xs)
      | none => match xs with
        | a::rest => (affinePrefix fmt location scale (p.append a)).logical rest
        | _ => none :=
  refinePrefix_step fmt (affineDecision fmt location scale) p xs

theorem affinePrefix_trace (fmt : ReleaseFormat) (location scale : Rat) (p q : UniformPrefix)
    (xs : List Byte) (r : (Model fmt.val)) (w : ℝ)
    (hr : (affinePrefix fmt location scale p).logical xs = some ((r,q),[]))
    (hw : q.contains w) :
    p.contains w ∧ Model.toReal r = releaseReal fmt ((location : ℝ)+(scale : ℝ)*w) ∧
      p.length+xs.length = q.length :=
  refinePrefix_trace fmt (affineDecision fmt location scale) (fun w : ℝ => releaseReal fmt ((location : ℝ)+(scale : ℝ)*w))
    (fun p w r hw hr => affineDecision_sound fmt location scale p w hw r hr) p q xs r w hr hw

/-- Every rounded real belongs to a countable dyadic grid. Neither a
    enumeration of floating-point words nor a custom midpoint formula is needed. -/
theorem releaseReal_grid (fmt : ReleaseFormat) (x : ℝ) :
    ∃ m e : ℤ, releaseReal fmt x = (m : ℝ) * (2 : ℝ)^e := by
  let y := max (-(maxFiniteRat fmt : ℝ)) (min (maxFiniteRat fmt : ℝ) x)
  have h := Model.genericFormat_roundAt fmt.val y
  unfold FloatLib.Floats.Formats.Flocq.GenericRepresentable at h
  let m := ⌊FloatLib.Floats.Formats.Flocq.scaledMantissa FloatLib.Numerics.binaryRadix
    (Model.fexpOf fmt.val) (Model.roundAt fmt.val y)⌋
  let e := FloatLib.Floats.Formats.Flocq.cexp FloatLib.Numerics.binaryRadix
    (Model.fexpOf fmt.val) (Model.roundAt fmt.val y)
  refine ⟨m,e,?_⟩
  change Model.roundAt fmt.val y = (m : ℝ)*(2 : ℝ)^e
  change Model.roundAt fmt.val y =
    (m : ℝ)*FloatLib.Floats.Formats.Flocq.bpow FloatLib.Numerics.binaryRadix e at h
  rw [h]
  congr 1

/-- A point of a fiber, away from both of its endpoints, has witnesses
    on either side in the same fiber. -/
theorem fiber_interior (s : Set ℝ) (x : ℝ) (hx : x ∈ s)
    (hl : x ≠ sInf s) (hu : x ≠ sSup s) :
    ∃ l u : ℝ, l < x ∧ x < u ∧ l ∈ s ∧ u ∈ s := by
  have hleft : ∃ l : ℝ, l < x ∧ l ∈ s := by
    by_contra h
    exact hl (IsLeast.csInf_eq ⟨hx,fun l hl =>
      le_of_not_gt (fun hlt => h ⟨l,hlt,hl⟩)⟩).symm
  have hright : ∃ u : ℝ, x < u ∧ u ∈ s := by
    by_contra h
    exact hu (IsGreatest.csSup_eq ⟨hx,fun u hu =>
      le_of_not_gt (fun hlt => h ⟨u,hlt,hu⟩)⟩).symm
  obtain ⟨l,hl',hls⟩ := hleft
  obtain ⟨u,hu',hus⟩ := hright
  exact ⟨l,u,hl',hu',hls,hus⟩

/-- Each fiber of a monotone real-valued rounding function is an interval.
    Its finite endpoints, when present, belong to this countable set. -/
noncomputable def releaseBoundary (fmt : ReleaseFormat) : Set ℝ :=
  Set.range fun v : (ℤ × ℤ) × Bool =>
    let s := {x : ℝ | releaseReal fmt x = (v.1.1 : ℝ)*(2 : ℝ)^v.1.2}
    if v.2 then sSup s else sInf s

theorem releaseBoundary_countable (fmt : ReleaseFormat) : (releaseBoundary fmt).Countable :=
  Set.countable_range _

/-- Off the countable boundary set the reference rounding is constant
    on a neighborhood. This proof also covers saturated tails and zero. -/
theorem releaseReal_local (fmt : ReleaseFormat) (x : ℝ) (hx : x ∉ releaseBoundary fmt) :
    ∃ l u : ℝ, l < x ∧ x < u ∧ releaseReal fmt l = releaseReal fmt u := by
  obtain ⟨m,e,he⟩ := releaseReal_grid fmt x
  let s := {y : ℝ | releaseReal fmt y = (m : ℝ)*(2 : ℝ)^e}
  have hs : x ∈ s := he
  obtain ⟨l,u,hl,hu,hls,hus⟩ := fiber_interior s x hs
    (fun h => hx ⟨((m,e),false),h.symm⟩)
    (fun h => hx ⟨((m,e),true),h.symm⟩)
  exact ⟨l,u,hl,hu,hls.trans hus.symm⟩

theorem affineIntervalWidth (location scale lo hi : Rat) (hp : (lo : ℝ) ≤ hi) :
    ((max (location+scale*lo) (location+scale*hi) : Rat) : ℝ) -
      ((min (location+scale*lo) (location+scale*hi) : Rat) : ℝ) =
      |(scale : ℝ)| * ((hi : ℝ)-(lo : ℝ)) := by
  push_cast
  by_cases h : 0 ≤ (scale : ℝ)
  · have hle := add_le_add_right (mul_le_mul_of_nonneg_left hp h) (location : ℝ)
    rw [max_eq_right hle,min_eq_left hle,abs_of_nonneg h]
    ring
  · have hle := add_le_add_right (mul_le_mul_of_nonpos_left hp (le_of_not_ge h)) (location : ℝ)
    rw [max_eq_left hle,min_eq_right hle,abs_of_nonpos (le_of_not_ge h)]
    ring

theorem affineWidth (location scale : Rat) (p : UniformPrefix) :
    (affineUpper location scale p : ℝ) - (affineLower location scale p : ℝ) =
      |(scale : ℝ)| * ((p.upper : ℝ)-(p.lower : ℝ)) := by
  have hwidth := p.width
  have hp : (p.lower : ℝ) ≤ p.upper := by
    have hpos : 0 ≤ 1 / (blockSize p.length : ℝ) := by positivity
    linarith
  exact affineIntervalWidth location scale p.lower p.upper hp

/-- Any sufficiently narrow rational enclosure determines the rounding of
    a point outside the rounding boundaries.  The source of the enclosure
    is irrelevant. -/
theorem roundReleaseInterval_eventual (fmt : ReleaseFormat) (y : ℝ)
    (hy : y ∉ releaseBoundary fmt) :
    ∃ e : ℝ, 0 < e ∧ ∀ lo hi : Rat,
      (lo : ℝ) ≤ y → y ≤ (hi : ℝ) → (hi : ℝ)-(lo : ℝ) < e →
      roundReleaseInterval fmt lo hi ≠ none := by
  obtain ⟨l,u,hl,hu,he⟩ := releaseReal_local fmt y hy
  let e := min (y-l) (u-y)
  refine ⟨e,lt_min (sub_pos.mpr hl) (sub_pos.mpr hu),?_⟩
  intro lo hi hlo hhi hw
  have hleft : l ≤ (lo : ℝ) := by
    have h := min_le_left (y-l) (u-y)
    change (hi : ℝ)-(lo : ℝ) < min (y-l) (u-y) at hw
    linarith
  have hright : (hi : ℝ) ≤ u := by
    have h := min_le_right (y-l) (u-y)
    change (hi : ℝ)-(lo : ℝ) < min (y-l) (u-y) at hw
    linarith
  have heq : releaseReal fmt (lo : ℝ) = releaseReal fmt (hi : ℝ) :=
    le_antisymm (releaseReal_mono fmt (hlo.trans hhi))
      ((releaseReal_mono fmt hright).trans (he.symm.le.trans (releaseReal_mono fmt hleft)))
  have hword := roundRelease_eq_of_real_eq fmt lo hi heq
  simp [roundReleaseInterval,hword]

theorem affineDecision_eventual (fmt : ReleaseFormat) (location scale : Rat) (w : ℝ)
    (hw : (location : ℝ)+(scale : ℝ)*w ∉ releaseBoundary fmt) :
    ∃ n : Nat, ∀ p : UniformPrefix, p.contains w → n ≤ p.length →
      affineDecision fmt location scale p ≠ none := by
  obtain ⟨e,he,hdecide⟩ := roundReleaseInterval_eventual fmt _ hw
  let tol := e/(|(scale : ℝ)|+1)
  have ht : 0 < tol := div_pos he (by positivity)
  obtain ⟨n,hn⟩ := prefix_width_eventually tol ht
  refine ⟨n,fun p hp hlen => ?_⟩
  have h := affineBounds location scale p w hp
  have hwidth := affineWidth location scale p
  have hsmall := hn p hlen
  have heq : tol*(|(scale : ℝ)|+1) = e := div_mul_cancel₀ _ (by positivity)
  have hprod := mul_le_mul_of_nonneg_left hsmall.le (abs_nonneg (scale : ℝ))
  have hs : (affineUpper location scale p : ℝ) -
      (affineLower location scale p : ℝ) < e := by nlinarith [heq,ht]
  exact hdecide _ _ h.1 h.2 hs

/-- Every latent point away from the rounding boundaries has a finite
    successful entropy trace. The exceptional set has measure zero for
    every nonzero affine scale. -/
theorem affinePrefix_trace_exists (fmt : ReleaseFormat) (location scale : Rat) (p : UniformPrefix) (w : ℝ)
    (hp : p.contains w) (hw : (location : ℝ)+(scale : ℝ)*w ∉ releaseBoundary fmt) :
    ∃ (xs : List Byte) (r : (Model fmt.val)) (q : UniformPrefix),
      (affinePrefix fmt location scale p).logical xs = some ((r,q),[]) ∧ q.contains w :=
  refinePrefix_trace_exists fmt (affineDecision fmt location scale) p w hp (affineDecision_eventual fmt location scale w hw)

theorem affinePrefix_trace_unique (fmt : ReleaseFormat) (location scale : Rat) (p q q' : UniformPrefix)
    (xs ys : List Byte) (r r' : (Model fmt.val)) (w : ℝ)
    (hx : (affinePrefix fmt location scale p).logical xs = some ((r,q),[]))
    (hy : (affinePrefix fmt location scale p).logical ys = some ((r',q'),[]))
    (hw : q.contains w) (hw' : q'.contains w) : xs = ys :=
  refinePrefix_trace_unique fmt (affineDecision fmt location scale) (fun w : ℝ => releaseReal fmt ((location : ℝ)+(scale : ℝ)*w))
    (fun p w r hw hr => affineDecision_sound fmt location scale p w hw r hr) p q q' xs ys r r' w hx hy hw hw'

theorem affinePrefix_density (fmt : ReleaseFormat) (location scale : Rat) (p : UniformPrefix)
    (w : ℝ) (hw : (location : ℝ)+(scale : ℝ)*w ∉ releaseBoundary fmt)
    (g : ℝ → ℝ≥0∞) :
    (∑' z : (Model fmt.val) × UniformPrefix, (affinePrefix fmt location scale p).law z *
      z.2.density w * g (Model.toReal z.1)) =
      p.density w * g (releaseReal fmt ((location : ℝ)+(scale : ℝ)*w)) :=
  refinePrefix_density fmt (affineDecision fmt location scale) (fun w : ℝ => releaseReal fmt ((location : ℝ)+(scale : ℝ)*w))
    (fun p w r hw hr => affineDecision_sound fmt location scale p w hw r hr) p w (affineDecision_eventual fmt location scale w hw) g

theorem affinePrefix_integral (fmt : ReleaseFormat) (location scale : Rat) (hscale : scale ≠ 0)
    (p : UniformPrefix) (g : ℝ → ℝ≥0∞) :
    (∑' z : (Model fmt.val) × UniformPrefix, (affinePrefix fmt location scale p).law z *
      g (Model.toReal z.1)) =
      MeasureTheory.lintegral MeasureTheory.volume (fun w =>
        p.density w * g (releaseReal fmt ((location : ℝ)+(scale : ℝ)*w))) := by
  apply refinePrefix_integral fmt (affineDecision fmt location scale) (fun w : ℝ => releaseReal fmt ((location : ℝ)+(scale : ℝ)*w))
    (fun p w r hw hr => affineDecision_sound fmt location scale p w hw r hr)
  let f (w : ℝ) := (location : ℝ)+(scale : ℝ)*w
  have hn : (scale : ℝ) ≠ 0 := by exact_mod_cast hscale
  have hinj : Function.Injective f := by
    intro x y h
    change (location : ℝ)+(scale : ℝ)*x = (location : ℝ)+(scale : ℝ)*y at h
    exact mul_left_cancel₀ hn (add_left_cancel h)
  have hae : ∀ᵐ w : ℝ ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      f w ∉ releaseBoundary fmt :=
    ((releaseBoundary_countable fmt).preimage hinj).ae_notMem _
  filter_upwards [hae] with w hw
  exact affineDecision_eventual fmt location scale w hw

theorem affinePrefix_normalized (fmt : ReleaseFormat) (location scale : Rat) (hscale : scale ≠ 0)
    (p : UniformPrefix) : (affinePrefix fmt location scale p).Normalized := by
  have h := affinePrefix_integral fmt location scale hscale p (fun _ => 1)
  simpa [Normalized,p.density_integral] using h

end OpenDP.Compact.Sampler
