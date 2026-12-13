module

public import OpenDP.Samplers.LazyExponential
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

theorem affineBounds (location scale : Rat) (p : UniformPrefix)
    (w : ℝ) (hw : p.contains w) :
    (affineLower location scale p : ℝ) ≤ (location : ℝ)+(scale : ℝ)*w ∧
      (location : ℝ)+(scale : ℝ)*w ≤ (affineUpper location scale p : ℝ) := by
  have h := (p.contains_bounds w).1 hw
  unfold affineLower affineUpper
  push_cast
  by_cases hs : 0 ≤ (scale : ℝ)
  · exact ⟨(min_le_left _ _).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left h.1 hs) _),
      (add_le_add_right (mul_le_mul_of_nonneg_left h.2.le hs) _).trans (le_max_right _ _)⟩
  · have hs' := le_of_not_ge hs
    exact ⟨(min_le_right _ _).trans (add_le_add_right
        (mul_le_mul_of_nonpos_left h.2.le hs') _),
      (add_le_add_right (mul_le_mul_of_nonpos_left h.1 hs') _).trans (le_max_left _ _)⟩

def affineDecision (location scale : Rat) (p : UniformPrefix) : Option Binary64 :=
  roundReleaseInterval (affineLower location scale p) (affineUpper location scale p)

theorem affineDecision_sound (location scale : Rat) (p : UniformPrefix)
    (w : ℝ) (hw : p.contains w) (r : Binary64)
    (hr : affineDecision location scale p = some r) :
    Model.toReal r = releaseReal ((location : ℝ)+(scale : ℝ)*w) := by
  obtain ⟨hl,hh⟩ := affineBounds location scale p w hw
  exact roundReleaseInterval_sound _ _ _ r hl hh hr

def affineBody (location scale : Rat) (p : UniformPrefix) :
    Sampler (Sum (Binary64 × UniformPrefix) UniformPrefix) :=
  match affineDecision location scale p with
  | some r => pure (.inl (r,p))
  | none => map Sum.inr p.refine

theorem affineProgress (location scale : Rat) : Progress (affineBody location scale) := by
  intro p c q d h
  change (affineBody location scale p).run c = some (.inr q,d) at h
  cases hd : affineDecision location scale p with
  | some r => simp [affineBody,hd] at h
  | none =>
    simp only [affineBody,hd] at h
    exact bind_left_consumes p.refine
      (fun x => pure (Sum.inr x : Sum (Binary64 × UniformPrefix) UniformPrefix))
      p.refine_consumes c (.inr q) d h

/-- The final prefix is kept internally to express the exact law of
    stopped refinements. The public release discards it. -/
def affinePrefix (location scale : Rat) (p : UniformPrefix) :
    Sampler (Binary64 × UniformPrefix) :=
  loop (affineBody location scale) (affineProgress location scale) p

theorem affinePrefix_step (location scale : Rat) (p : UniformPrefix) (xs : List Byte) :
    (affinePrefix location scale p).logical xs =
      match affineDecision location scale p with
      | some r => some ((r,p),xs)
      | none => match xs with
        | a::rest => (affinePrefix location scale (p.append a)).logical rest
        | _ => none := by
  let next : Sum (Binary64 × UniformPrefix) UniformPrefix → Sampler (Binary64 × UniformPrefix) :=
    fun
    | .inl v => pure v
    | .inr q => affinePrefix location scale q
  have he : (affinePrefix location scale p).logical =
      ((affineBody location scale p).bind next).logical := by
    funext tape
    unfold logical
    rw [run_bind]
    change viewResult (loopRun (affineBody location scale) (affineProgress location scale) p
      (cursor tape)) = viewResult ((affineBody location scale p).run (cursor tape) >>= fun (z,d) =>
        (next z).run d)
    rw [loopRun_eq]
    cases hr : (affineBody location scale p).run (cursor tape) with
    | none => rfl
    | some r =>
      obtain ⟨z,d⟩ := r
      cases z <;> rfl
  have hpure {A : Type} (a : A) (tape : List Byte) :
      (pure a).logical tape = some (a,tape) := by
    change some (a,(cursor tape).view) = _
    rw [view_cursor]
  have hbyte : byte.logical = Sampling.readByte := by
    funext tape
    unfold logical
    rw [run_byte,read_refines,view_cursor]
  rw [he,logical_bind]
  cases hd : affineDecision location scale p with
  | some r =>
    rw [show affineBody location scale p = pure (.inl (r,p)) by simp [affineBody,hd]]
    change ((pure (.inl (r,p)) : Sampler (Sum (Binary64 × UniformPrefix) UniformPrefix)).logical xs >>=
      fun (z,rest) => (next z).logical rest) = _
    rw [hpure]
    exact hpure _ _
  | none =>
    rw [show affineBody location scale p =
      map Sum.inr (map p.append byte) by simp [affineBody,hd,UniformPrefix.refine]]
    simp only [map,logical_bind,hbyte]
    cases xs with
    | nil => rfl
    | cons a rest =>
      change ((pure (p.append a)).logical rest >>= fun (q,tail) =>
        (pure (Sum.inr q : Sum (Binary64 × UniformPrefix) UniformPrefix)).logical tail) >>= (fun (z,tail) =>
          (next z).logical tail) = _
      rw [hpure]
      change ((pure (Sum.inr (p.append a) : Sum (Binary64 × UniformPrefix) UniformPrefix)).logical rest >>=
        fun (z,tail) => (next z).logical tail) = _
      rw [hpure]
      rfl

/-- Every compatible successful trace produces the reference rounding
    and reads exactly the additional uniform digits. -/
theorem affinePrefix_trace (location scale : Rat) (p q : UniformPrefix)
    (xs : List Byte) (r : Binary64) (w : ℝ)
    (hr : (affinePrefix location scale p).logical xs = some ((r,q),[]))
    (hw : q.contains w) :
    p.contains w ∧ Model.toReal r = releaseReal ((location : ℝ)+(scale : ℝ)*w) ∧
      p.length+xs.length = q.length := by
  cases hd : affineDecision location scale p with
  | some a =>
    rw [affinePrefix_step,hd] at hr
    have he := Option.some.inj hr
    have ha : a = r := congrArg (fun z => z.1.1) he
    have hq : p = q := congrArg (fun z => z.1.2) he
    have hxs : xs = [] := congrArg Prod.snd he
    subst q
    subst a
    subst xs
    exact ⟨hw,affineDecision_sound location scale p w hw r hd,by simp⟩
  | none =>
    rw [affinePrefix_step,hd] at hr
    cases xs with
    | nil => contradiction
    | cons b rest =>
      obtain ⟨hp,hr',hlen⟩ := affinePrefix_trace location scale (p.append b) q rest r w hr hw
      refine ⟨p.parent_contains b w hp,hr',?_⟩
      simp only [UniformPrefix.append,List.length_cons] at hlen ⊢
      omega
termination_by xs.length

/-- Every rounded real belongs to a countable dyadic grid. Neither a
    enumeration of binary64 words nor a custom midpoint formula is needed. -/
private theorem releaseReal_grid (x : ℝ) :
    ∃ m e : ℤ, releaseReal x = (m : ℝ) * (2 : ℝ)^e := by
  let y := max (-(maxFiniteRat : ℝ)) (min (maxFiniteRat : ℝ) x)
  have h := Model.genericFormat_roundAt FloatFormat.binary64 y
  unfold FloatLib.Floats.Formats.Flocq.GenericRepresentable at h
  let m := ⌊FloatLib.Floats.Formats.Flocq.scaledMantissa FloatLib.Numerics.binaryRadix
    (Model.fexpOf FloatFormat.binary64) (Model.roundAt FloatFormat.binary64 y)⌋
  let e := FloatLib.Floats.Formats.Flocq.cexp FloatLib.Numerics.binaryRadix
    (Model.fexpOf FloatFormat.binary64) (Model.roundAt FloatFormat.binary64 y)
  refine ⟨m,e,?_⟩
  change Model.roundAt FloatFormat.binary64 y = (m : ℝ)*(2 : ℝ)^e
  change Model.roundAt FloatFormat.binary64 y =
    (m : ℝ)*FloatLib.Floats.Formats.Flocq.bpow FloatLib.Numerics.binaryRadix e at h
  rw [h]
  congr 1

/-- Each fiber of a monotone real-valued rounding function is an interval.
    Its finite endpoints, when present, belong to this countable set. -/
noncomputable def releaseBoundary : Set ℝ :=
  Set.range fun v : (ℤ × ℤ) × Bool =>
    let s := {x : ℝ | releaseReal x = (v.1.1 : ℝ)*(2 : ℝ)^v.1.2}
    if v.2 then sSup s else sInf s

theorem releaseBoundary_countable : releaseBoundary.Countable :=
  Set.countable_range _

/-- Off the countable boundary set the reference rounding is constant
    on a neighborhood. This proof also covers saturated tails and zero. -/
theorem releaseReal_local (x : ℝ) (hx : x ∉ releaseBoundary) :
    ∃ l u : ℝ, l < x ∧ x < u ∧ releaseReal l = releaseReal u := by
  obtain ⟨m,e,he⟩ := releaseReal_grid x
  let s := {y : ℝ | releaseReal y = (m : ℝ)*(2 : ℝ)^e}
  have hs : x ∈ s := he
  have hl : ∃ l : ℝ, l < x ∧ l ∈ s := by
    by_contra h
    have hmin : IsLeast s x := ⟨hs,fun l hl =>
      le_of_not_gt (fun hlt => h ⟨l,hlt,hl⟩)⟩
    exact hx ⟨((m,e),false),hmin.csInf_eq⟩
  have hu : ∃ u : ℝ, x < u ∧ u ∈ s := by
    by_contra h
    have hmax : IsGreatest s x := ⟨hs,fun u hu =>
      le_of_not_gt (fun hlt => h ⟨u,hlt,hu⟩)⟩
    exact hx ⟨((m,e),true),hmax.csSup_eq⟩
  obtain ⟨l,hl,hl'⟩ := hl
  obtain ⟨u,hu,hu'⟩ := hu
  exact ⟨l,u,hl,hu,hl'.trans hu'.symm⟩

theorem affineWidth (location scale : Rat) (p : UniformPrefix) :
    (affineUpper location scale p : ℝ) - (affineLower location scale p : ℝ) =
      |(scale : ℝ)| * ((p.upper : ℝ)-(p.lower : ℝ)) := by
  have hwidth := p.width
  have hp : (p.lower : ℝ) ≤ p.upper := by
    have hpos : 0 ≤ 1 / (blockSize p.length : ℝ) := by positivity
    linarith
  unfold affineUpper affineLower
  push_cast
  by_cases h : 0 ≤ (scale : ℝ)
  · have hle := add_le_add_right (mul_le_mul_of_nonneg_left hp h) (location : ℝ)
    rw [max_eq_right hle,min_eq_left hle,abs_of_nonneg h]
    ring
  · have hle := add_le_add_right (mul_le_mul_of_nonpos_left hp (le_of_not_ge h)) (location : ℝ)
    rw [max_eq_left hle,min_eq_right hle,abs_of_nonpos (le_of_not_ge h)]
    ring

theorem affineDecision_eventual (location scale : Rat) (w : ℝ)
    (hw : (location : ℝ)+(scale : ℝ)*w ∉ releaseBoundary) :
    ∃ n : Nat, ∀ p : UniformPrefix, p.contains w → n ≤ p.length →
      affineDecision location scale p ≠ none := by
  let y := (location : ℝ)+(scale : ℝ)*w
  obtain ⟨l,u,hl,hu,he⟩ := releaseReal_local y hw
  let e := min (y-l) (u-y)
  have he0 : 0 < e := lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)
  let tol := e/(|(scale : ℝ)|+1)
  have ht : 0 < tol := div_pos he0 (by positivity)
  obtain ⟨n,hn⟩ := prefix_width_eventually tol ht
  refine ⟨n,fun p hp hlen hnone => ?_⟩
  have h := affineBounds location scale p w hp
  have hwidth := affineWidth location scale p
  have hsmall := hn p hlen
  have heq : tol*(|(scale : ℝ)|+1) = e := div_mul_cancel₀ _ (by positivity)
  have hprod := mul_le_mul_of_nonneg_left hsmall.le (abs_nonneg (scale : ℝ))
  have hs : (affineUpper location scale p : ℝ) -
      (affineLower location scale p : ℝ) < e := by nlinarith [heq,ht]
  have hleft : l ≤ (affineLower location scale p : ℝ) := by
    have := min_le_left (y-l) (u-y)
    change (affineLower location scale p : ℝ) ≤ y ∧ y ≤ (affineUpper location scale p : ℝ) at h
    linarith
  have hright : (affineUpper location scale p : ℝ) ≤ u := by
    have := min_le_right (y-l) (u-y)
    change (affineLower location scale p : ℝ) ≤ y ∧ y ≤ (affineUpper location scale p : ℝ) at h
    linarith
  have heq' : releaseReal (affineLower location scale p : ℝ) =
      releaseReal (affineUpper location scale p : ℝ) :=
    le_antisymm (releaseReal_mono (h.1.trans h.2))
      ((releaseReal_mono hright).trans (he.symm.le.trans (releaseReal_mono hleft)))
  have hword := roundRelease_eq_of_real_eq _ _ heq'
  unfold affineDecision roundReleaseInterval at hnone
  change (if roundRelease (affineLower location scale p) =
      roundRelease (affineUpper location scale p) then
      some (roundRelease (affineLower location scale p)) else none) = none at hnone
  rw [ite_eq_left hword] at hnone
  contradiction

/-- Every latent point away from the rounding boundaries has a finite
    successful entropy trace. The exceptional set has measure zero for
    every nonzero affine scale. -/
theorem affinePrefix_trace_exists (location scale : Rat) (p : UniformPrefix) (w : ℝ)
    (hp : p.contains w) (hw : (location : ℝ)+(scale : ℝ)*w ∉ releaseBoundary) :
    ∃ (xs : List Byte) (r : Binary64) (q : UniformPrefix),
      (affinePrefix location scale p).logical xs = some ((r,q),[]) ∧ q.contains w := by
  obtain ⟨n,hn⟩ := affineDecision_eventual location scale w hw
  have hb (fuel : Nat) (p : UniformPrefix) (hp : p.contains w)
      (hlen : n ≤ p.length+fuel) :
      ∃ (xs : List Byte) (r : Binary64) (q : UniformPrefix),
        (affinePrefix location scale p).logical xs = some ((r,q),[]) ∧ q.contains w := by
    induction fuel generalizing p with
    | zero =>
      cases hd : affineDecision location scale p with
      | none => exact (hn p hp (by simpa using hlen) hd).elim
      | some r => exact ⟨[],r,p,by rw [affinePrefix_step,hd],hp⟩
    | succ fuel ih =>
      cases hd : affineDecision location scale p with
      | some r => exact ⟨[],r,p,by rw [affinePrefix_step,hd],hp⟩
      | none =>
        obtain ⟨b,hb,_⟩ := p.unique_child w hp
        obtain ⟨xs,r,q,hr,hq⟩ := ih (p.append b) hb
          (by change n ≤ p.length+1+fuel; omega)
        exact ⟨b::xs,r,q,by rw [affinePrefix_step,hd]; exact hr,hq⟩
  exact hb n p hp (by omega)

/-- The unique compatible successful trace follows the digits of the
    same real throughout refinement. -/
theorem affinePrefix_trace_unique (location scale : Rat) (p q q' : UniformPrefix)
    (xs ys : List Byte) (r r' : Binary64) (w : ℝ)
    (hx : (affinePrefix location scale p).logical xs = some ((r,q),[]))
    (hy : (affinePrefix location scale p).logical ys = some ((r',q'),[]))
    (hw : q.contains w) (hw' : q'.contains w) : xs = ys := by
  cases hd : affineDecision location scale p with
  | some a =>
    rw [affinePrefix_step,hd] at hx hy
    exact (congrArg Prod.snd (Option.some.inj hx)).trans
      (congrArg Prod.snd (Option.some.inj hy)).symm
  | none =>
    rw [affinePrefix_step,hd] at hx hy
    cases xs with
    | nil => contradiction
    | cons a rest =>
      cases ys with
      | nil => contradiction
      | cons b rest' =>
        have ha := (affinePrefix_trace location scale (p.append a) q rest r w hx hw).1
        have hb := (affinePrefix_trace location scale (p.append b) q' rest' r' w hy hw').1
        obtain ⟨d,_,hu⟩ := p.unique_child w (p.parent_contains a w ha)
        have he := (hu a ha).trans (hu b hb).symm
        subst b
        rw [affinePrefix_trace_unique location scale (p.append a) q q'
          rest rest' r r' w hx hy hw hw']
termination_by xs.length

private theorem affinePrefix_trace_weight (location scale : Rat) (p q : UniformPrefix)
    (xs : List Byte) (r : Binary64) (w : ℝ)
    (hr : (affinePrefix location scale p).logical xs = some ((r,q),[]))
    (hw : q.contains w) :
    Sampling.weight xs * q.density w = p.density w := by
  obtain ⟨hp,_,hlen⟩ := affinePrefix_trace location scale p q xs r w hr hw
  simp only [UniformPrefix.density,ite_eq_left hp,ite_eq_left hw,
    Sampling.weight,blockSize_eq_pow,Nat.cast_pow,Nat.cast_ofNat,one_div]
  rw [← hlen,pow_add]
  calc
    _ = ((256 : ℝ≥0∞)⁻¹)^xs.length * 256^xs.length * 256^p.length := by ac_rfl
    _ = _ := by
      rw [← mul_pow,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_pow,one_mul]

/-- Pointwise pushforward identity for any nonnegative observation of
    the rounded real. In particular, the constant observation proves
    normalization and singleton indicators recover output probabilities. -/
theorem affinePrefix_density (location scale : Rat) (p : UniformPrefix)
    (w : ℝ) (hw : (location : ℝ)+(scale : ℝ)*w ∉ releaseBoundary)
    (g : ℝ → ℝ≥0∞) :
    (∑' z : Binary64 × UniformPrefix, (affinePrefix location scale p).law z *
      z.2.density w * g (Model.toReal z.1)) =
      p.density w * g (releaseReal ((location : ℝ)+(scale : ℝ)*w)) := by
  classical
  let a := affinePrefix location scale p
  let T := Σ z : Binary64 × UniformPrefix, Sampling.Trace a.logical z
  let f (z : T) := Sampling.weight z.2.val * z.1.2.density w * g (Model.toReal z.1.1)
  have he : (∑' z : Binary64 × UniformPrefix, a.law z *
      z.2.density w * g (Model.toReal z.1)) = ∑' z : T, f z := by
    rw [tsum_sigma']
    apply tsum_congr
    intro z
    simp only [f,law,Sampling.denote,ENNReal.tsum_mul_right]
  change (∑' z : Binary64 × UniformPrefix, a.law z *
      z.2.density w * g (Model.toReal z.1)) = _
  rw [he]
  by_cases hp : p.contains w
  · obtain ⟨xs,r,q,hr,hq⟩ := affinePrefix_trace_exists location scale p w hp hw
    let t : T := ⟨(r,q),⟨xs,hr⟩⟩
    rw [tsum_eq_single t]
    · change Sampling.weight xs * q.density w * g (Model.toReal r) = _
      rw [affinePrefix_trace_weight location scale p q xs r w hr hq,
        (affinePrefix_trace location scale p q xs r w hr hq).2.1]
    · rintro ⟨⟨r',q'⟩,tr⟩ hn
      by_cases hq' : q'.contains w
      · have hx : tr.val = xs := affinePrefix_trace_unique location scale p q' q
          tr.val xs r' r w tr.property hr hq' hq
        have hrun := tr.property
        change a.logical tr.val = some ((r',q'),[]) at hrun
        rw [hx,hr] at hrun
        have heq : (r',q') = (r,q) :=
          (congrArg Prod.fst (Option.some.inj hrun)).symm
        have hr' : r' = r := congrArg Prod.fst heq
        have hq'' : q' = q := congrArg Prod.snd heq
        subst r'
        subst q'
        have htape : tr = (⟨xs,hr⟩ : Sampling.Trace a.logical (r,q)) := Subtype.ext hx
        subst tr
        exact (hn rfl).elim
      · simp [f,UniformPrefix.density,hq']
  · have hz (z : T) : f z = 0 := by
      by_cases hq : z.1.2.contains w
      · exact (hp (affinePrefix_trace location scale p z.1.2 z.2.val z.1.1 w
          z.2.property hq).1).elim
      · simp [f,UniformPrefix.density,hq]
    simp [hz,UniformPrefix.density,hp]

/-- The executable refinement has the reference pushforward law. The
    exceptional inputs are the affine preimage of a countable set, so
    no probability is lost at ties or at saturation thresholds. -/
theorem affinePrefix_integral (location scale : Rat) (hscale : scale ≠ 0)
    (p : UniformPrefix) (g : ℝ → ℝ≥0∞) :
    (∑' z : Binary64 × UniformPrefix, (affinePrefix location scale p).law z *
      g (Model.toReal z.1)) =
      MeasureTheory.lintegral MeasureTheory.volume (fun w =>
        p.density w * g (releaseReal ((location : ℝ)+(scale : ℝ)*w))) := by
  let _ : Countable Binary64 := Function.Injective.countable Model.toNatBits_injective
  let a := affinePrefix location scale p
  let f (w : ℝ) := (location : ℝ)+(scale : ℝ)*w
  have hn : (scale : ℝ) ≠ 0 := by exact_mod_cast hscale
  have hinj : Function.Injective f := by
    intro x y h
    change (location : ℝ)+(scale : ℝ)*x = (location : ℝ)+(scale : ℝ)*y at h
    exact mul_left_cancel₀ hn (add_left_cancel h)
  have hae : ∀ᵐ w : ℝ ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      f w ∉ releaseBoundary :=
    (releaseBoundary_countable.preimage hinj).ae_notMem _
  calc
    _ = ∑' z : Binary64 × UniformPrefix, MeasureTheory.lintegral MeasureTheory.volume
        (fun w => a.law z * z.2.density w * g (Model.toReal z.1)) := by
      apply tsum_congr
      intro z
      calc
        _ = a.law z * MeasureTheory.lintegral MeasureTheory.volume z.2.density *
            g (Model.toReal z.1) := by rw [z.2.density_integral,mul_one]
        _ = MeasureTheory.lintegral MeasureTheory.volume
            ((fun _ : ℝ => a.law z) * z.2.density) * g (Model.toReal z.1) :=
          congrArg (fun b : ℝ≥0∞ => b*g (Model.toReal z.1))
            (MeasureTheory.lintegral_const_mul _ z.2.measurable_density).symm
        _ = _ := (MeasureTheory.lintegral_mul_const _
          (measurable_const.mul z.2.measurable_density)).symm
    _ = MeasureTheory.lintegral MeasureTheory.volume
        (fun w => ∑' z : Binary64 × UniformPrefix,
          a.law z * z.2.density w * g (Model.toReal z.1)) := by
      symm
      exact MeasureTheory.lintegral_tsum (fun z =>
        ((measurable_const.mul z.2.measurable_density).mul measurable_const).aemeasurable)
    _ = _ := by
      apply MeasureTheory.lintegral_congr_ae
      filter_upwards [hae] with w hw
      exact affinePrefix_density location scale p w hw g

theorem affinePrefix_normalized (location scale : Rat) (hscale : scale ≠ 0)
    (p : UniformPrefix) : (affinePrefix location scale p).Normalized := by
  have h := affinePrefix_integral location scale hscale p (fun _ => 1)
  simpa [Normalized,p.density_integral] using h

end OpenDP.Compact.Sampler
