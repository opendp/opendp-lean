module

public import OpenDP.Samplers.LazyExponential
public import OpenDP.Samplers.Geometric

@[expose] public section

open scoped ENNReal

namespace OpenDP.Compact.Sampler

set_option warningAsError true

/-- An accepted latent fractional value. Rejected prefixes need not be retained. -/
abbrev FractionProposal := Sampler (Sum UniformPrefix Unit)

def acceptAfter (coin : Sampler (Bool × UniformPrefix))
    (next : UniformPrefix → FractionProposal) : FractionProposal :=
  coin.bind fun (b,p) => if b then next p else pure (.inr ())

noncomputable def acceptedDensity (p : FractionProposal) (w : ℝ) : ℝ≥0∞ :=
  ∑' x : UniformPrefix, p.law (.inl x)*x.density w

theorem acceptAfter_law (coin : Sampler (Bool × UniformPrefix))
    (next : UniformPrefix → FractionProposal) (x : UniformPrefix) :
    (acceptAfter coin next).law (.inl x) =
      ∑' p : UniformPrefix, coin.law (true,p)*(next p).law (.inl x) := by
  unfold acceptAfter
  rw [law_bind,tsum_prod',tsum_fintype,Fintype.sum_bool]
  simp [law_pure]

/-- Compose conditional densities, retaining the same latent real rather
    than restarting its uniform prefix after a successful coin. -/
theorem acceptAfter_density (coin : Sampler (Bool × UniformPrefix))
    (next : UniformPrefix → FractionProposal) (w : ℝ) :
    acceptedDensity (acceptAfter coin next) w =
      ∑' p : UniformPrefix, coin.law (true,p)*acceptedDensity (next p) w := by
  unfold acceptedDensity
  simp_rw [acceptAfter_law,← ENNReal.tsum_mul_right,mul_assoc]
  rw [tsum_comm]
  apply tsum_congr
  intro p
  rw [ENNReal.tsum_mul_left]

theorem acceptedDensity_pure (x : UniformPrefix) (w : ℝ) :
    acceptedDensity (pure (.inl x)) w = x.density w := by
  unfold acceptedDensity
  rw [tsum_eq_single x]
  · simp [law_pure]
  · intro p hp
    simp [law_pure,hp]

/-- Apply k linear exponential coins, followed by one linear or quadratic
    coin. Each failure stops immediately. -/
def fractionProposal (square : Bool) : Nat → UniformPrefix → FractionProposal
  | 0, x => acceptAfter (lazyExpCoin square x) (fun p => pure (.inl p))
  | k+1, x => acceptAfter (lazyExpCoin false x) (fractionProposal square k)

theorem fractionProposal_density (square : Bool) (k : Nat) (x : UniformPrefix)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    acceptedDensity (fractionProposal square k x) w =
      ENNReal.ofReal (Real.exp (-(k : ℝ)*w-lazyParameter square w))*x.density w := by
  induction k generalizing x with
  | zero =>
    rw [fractionProposal,acceptAfter_density]
    simp_rw [acceptedDensity_pure]
    rw [lazyExpCoin_density square x true w hw0 hw1]
    simp
  | succ k ih =>
    rw [fractionProposal,acceptAfter_density]
    simp_rw [ih]
    let c := ENNReal.ofReal (Real.exp (-(k : ℝ)*w-lazyParameter square w))
    calc
      _ = c * (∑' p : UniformPrefix, (lazyExpCoin false x).law (true,p)*p.density w) := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro p
        dsimp only [c]
        rw [← mul_assoc,mul_comm ((lazyExpCoin false x).law (true,p)) _,mul_assoc]
      _ = _ := by
        rw [lazyExpCoin_density false x true w hw0 hw1]
        change c * (ENNReal.ofReal (Real.exp (-w)) * x.density w) = _
        dsimp [c]
        rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
        congr 3
        push_cast
        ring

abbrev Magnitude := Nat × UniformPrefix

/-- The common geometric proposal has mass proportional to exp(-k).
    For Gaussian noise, a rational exponential coin removes the integer
    part of the Gaussian tilt before any fractional digits are drawn. -/
def magnitudeGate (gaussian : Bool) (k : Nat) : Sampler Bool :=
  let d := ((k : Int)-1).natAbs
  if gaussian then expCoin (d*d) 2 (by decide)
  else pure true

def magnitudeAt (gaussian : Bool) (k : Nat) : Sampler (Sum Magnitude Unit) :=
  (magnitudeGate gaussian k).bind fun accepted =>
    if accepted then
      map (fun z => match z with
        | .inl p => .inl (k,p)
        | .inr _ => .inr ())
        (fractionProposal gaussian (if gaussian then k else 0) UniformPrefix.empty)
    else pure (.inr ())

def magnitudeProposal (gaussian : Bool) : Sampler (Sum Magnitude Unit) :=
  (geometricExp 1 1 (by decide) (by decide)).bind (magnitudeAt gaussian)

theorem magnitudeProposal_progress (gaussian : Bool) :
    Progress (fun _ : Unit => magnitudeProposal gaussian) := by
  intro _ c t d h
  apply bind_left_consumes (geometricExp 1 1 (by decide) (by decide))
    (magnitudeAt gaussian) ?_ c (.inr t) d h
  intro c n d h
  let coin := expCoin 1 1 (by decide)
  let hc := expCoin_consumes 1 1 (by decide) (by decide)
  change (loop (geometricBody coin) (geometricProgress coin hc) 0).run c = some (n,d) at h
  exact loop_consumes (geometricBody coin) (geometricProgress coin hc)
    (fun k c z d h => bind_left_consumes coin
      (fun b => pure (if b then Sum.inr (k+1) else Sum.inl k : Sum Nat Nat))
      hc c z d h) 0 c n d h

def continuousMagnitude (gaussian : Bool) : Sampler Magnitude :=
  retry (magnitudeProposal gaussian) (magnitudeProposal_progress gaussian)

structure LazyDeviate where
  negative : Bool
  magnitude : Magnitude
  deriving DecidableEq

/-- Continuous magnitudes have no atom at zero, so the independent
    sign requires no duplicate-zero rejection. -/
def continuousDeviate (gaussian : Bool) : Sampler LazyDeviate :=
  (continuousMagnitude gaussian).bind fun m =>
    map (fun b => ⟨b,m⟩) (expTrial 1 2 (by decide) 0)

def LazyDeviate.lower (z : LazyDeviate) : Rat :=
  let k : Rat := z.magnitude.1
  if z.negative then -(k+z.magnitude.2.upper) else k+z.magnitude.2.lower

def LazyDeviate.upper (z : LazyDeviate) : Rat :=
  let k : Rat := z.magnitude.1
  if z.negative then -(k+z.magnitude.2.lower) else k+z.magnitude.2.upper

def LazyDeviate.refine (z : LazyDeviate) : Sampler LazyDeviate :=
  map (fun p => ⟨z.negative,(z.magnitude.1,p)⟩) z.magnitude.2.refine

/-- Algebraic identity for the Gaussian proposal. The executable gate
    and both fractional factors sum to the target exponent plus 1/2. -/
theorem gaussianExponent (k : Nat) (w : ℝ) :
    -(k : ℝ)-((k : ℝ)-1)^2/2-(k : ℝ)*w-w*w/2 =
      -((k : ℝ)+w)^2/2-1/2 := by ring

theorem magnitudeAt_accept (gaussian : Bool) (k : Nat) (a : Magnitude) :
    (magnitudeAt gaussian k).law (.inl a) =
      if a.1 = k then (magnitudeGate gaussian k).law true *
        (fractionProposal gaussian (if gaussian then k else 0) UniformPrefix.empty).law (.inl a.2)
      else 0 := by
  classical
  let p := fractionProposal gaussian (if gaussian then k else 0) UniformPrefix.empty
  let f : Sum UniformPrefix Unit → Sum Magnitude Unit := fun
    | .inl q => .inl (k,q)
    | .inr _ => .inr ()
  have hm : (map f p).law (.inl a) =
      if a.1 = k then p.law (.inl a.2) else 0 := by
    unfold map
    rw [law_bind,Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
    simp [f,law_pure]
    by_cases h : a.1 = k
    · rw [ite_eq_left h,tsum_eq_single a.2]
      · have he : a = (k,a.2) := Prod.ext h rfl
        rw [ite_eq_left he]
      · intro q hq
        have he : a ≠ (k,q) := fun he => hq (congrArg Prod.snd he).symm
        simp [he]
    · have he (q : UniformPrefix) : a ≠ (k,q) :=
        fun he => h (congrArg Prod.fst he)
      simp [h,he]
  unfold magnitudeAt
  rw [law_bind,tsum_fintype,Fintype.sum_bool]
  change (magnitudeGate gaussian k).law true * (map f p).law (.inl a) +
    (magnitudeGate gaussian k).law false * (pure (.inr ()) : Sampler (Sum Magnitude Unit)).law (.inl a) = _
  rw [hm]
  simp [law_pure,p,mul_ite]

theorem magnitudeProposal_accept (gaussian : Bool) (a : Magnitude) :
    (magnitudeProposal gaussian).law (.inl a) =
      (geometricExp 1 1 (by decide) (by decide)).law a.1 *
        (magnitudeGate gaussian a.1).law true *
        (fractionProposal gaussian (if gaussian then a.1 else 0) UniformPrefix.empty).law (.inl a.2) := by
  unfold magnitudeProposal
  rw [law_bind,tsum_eq_single a.1]
  · rw [magnitudeAt_accept,ite_eq_left rfl,mul_assoc]
  · intro k hk
    rw [magnitudeAt_accept,ite_eq_right (Ne.symm hk),mul_zero]

/-- Accepted density before the shared retry normalizer. On each integer
    cell the geometric proposal cancels the corresponding exponential tilt. -/
theorem magnitudeProposal_density (gaussian : Bool) (k : Nat)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    (∑' p : UniformPrefix, (magnitudeProposal gaussian).law (.inl (k,p))*p.density w) =
      (expCoin 1 1 (by decide)).law false *
        ENNReal.ofReal (Real.exp (if gaussian then -((k : ℝ)+w)^2/2-1/2
          else -((k : ℝ)+w))) := by
  simp_rw [magnitudeProposal_accept,mul_assoc]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_left]
  change (geometricExp 1 1 (by decide) (by decide)).law k *
    ((magnitudeGate gaussian k).law true *
      acceptedDensity (fractionProposal gaussian (if gaussian then k else 0) UniformPrefix.empty) w) = _
  rw [fractionProposal_density gaussian _ _ w hw0 hw1.le,geometricExp_law,
    ← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
  have hd : UniformPrefix.empty.density w = 1 := by
    have hcell : UniformPrefix.empty.contains w := by
      simp [UniformPrefix.contains,UniformPrefix.empty,blockSize,hw0,hw1]
    rw [UniformPrefix.density,ite_eq_left hcell]
    norm_num [UniformPrefix.empty,blockSize]
  rw [hd,mul_one]
  have hexp (a b : ℝ) : ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp b) =
      ENNReal.ofReal (Real.exp (a+b)) := by
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  cases gaussian
  · simp [magnitudeGate,lazyParameter,law_pure]
    rw [mul_assoc,hexp]
    congr 3
    ring
  · simp [magnitudeGate,lazyParameter]
    rw [expCoin_true]
    have hab : (((((k : Int)-1).natAbs * ((k : Int)-1).natAbs : Nat) : ℝ)) =
        ((k : ℝ)-1)^2 := by
      have h := congrArg (fun i : Int => (i : ℝ)) (Int.natAbs_pow_two ((k : Int)-1))
      simpa only [pow_two,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_one] using h
    rw [hab,mul_assoc,hexp,hexp]
    congr 3
    push_cast
    nlinarith [gaussianExponent k w]

theorem acceptAfter_normalized (coin : Sampler (Bool × UniformPrefix))
    (next : UniformPrefix → FractionProposal) (hc : coin.Normalized)
    (hn : ∀ p, (next p).Normalized) : (acceptAfter coin next).Normalized := by
  unfold acceptAfter
  apply normalized_bind _ _ hc
  rintro ⟨b,p⟩
  cases b
  · exact pure_normalized _
  · exact hn p

theorem fractionProposal_normalized (square : Bool) (k : Nat) (p : UniformPrefix) :
    (fractionProposal square k p).Normalized := by
  induction k generalizing p with
  | zero =>
    exact acceptAfter_normalized _ _ (lazyExpCoin_normalized square p) (fun _ => pure_normalized _)
  | succ k ih =>
    exact acceptAfter_normalized _ _ (lazyExpCoin_normalized false p) ih

theorem magnitudeProposal_normalized (gaussian : Bool) :
    (magnitudeProposal gaussian).Normalized := by
  unfold magnitudeProposal magnitudeAt
  apply normalized_bind _ _ (geometricExp_normalized _ _ _ _)
  intro k
  apply normalized_bind
  · cases gaussian
    · exact pure_normalized _
    · exact expCoin_normalized _ _ _
  · intro b
    cases b
    · exact pure_normalized _
    · simpa using map_normalized _ _ (fractionProposal_normalized gaussian (if gaussian then k else 0) UniformPrefix.empty)

theorem magnitudeProposal_reject_lt (gaussian : Bool) :
    (magnitudeProposal gaussian).law (.inr ()) < 1 := by
  let p := magnitudeProposal gaussian
  let c := expCoin 1 1 (by decide)
  have hsum : c.law true + c.law false = 1 := by
    have h := expCoin_normalized 1 1 (by decide)
    change (∑' b, c.law b) = 1 at h
    rwa [tsum_fintype,Fintype.sum_bool] at h
  have hc : 0 < c.law false := by
    by_contra! h
    have hz : c.law false = 0 := le_antisymm h bot_le
    rw [hz,add_zero] at hsum
    exact (ne_of_lt (expCoin_lt_one 1 1 (by decide) (by decide))) hsum
  have ha : ∃ a : Magnitude, 0 < p.law (.inl a) := by
    by_contra! h
    have hz (x : UniformPrefix) : p.law (.inl (0,x)) = 0 :=
      le_antisymm (h (0,x)) bot_le
    have he := magnitudeProposal_density gaussian 0 0 (by norm_num) (by norm_num)
    change (∑' x : UniformPrefix, p.law (.inl (0,x))*x.density 0) = _ at he
    simp only [hz,zero_mul,tsum_zero] at he
    have hp : 0 < ENNReal.ofReal (Real.exp (if gaussian then
        -((0 : ℝ)+0)^2/2-1/2 else -((0 : ℝ)+0))) :=
      ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    apply (mul_ne_zero (ne_of_gt hc) (ne_of_gt hp))
    simpa using he.symm
  obtain ⟨a,ha⟩ := ha
  have hs := magnitudeProposal_normalized gaussian
  change (∑' z, p.law z) = 1 at hs
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable] at hs
  have hb : p.law (.inl a) + p.law (.inr ()) ≤ 1 := by
    calc
      _ ≤ (∑' z : Magnitude, p.law (.inl z)) + (∑' u : Unit, p.law (.inr u)) :=
        add_le_add (le_tsum _ a) (le_tsum _ ())
      _ = 1 := hs
  have hf (a : Sum Magnitude Unit) : p.law a ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  have hr := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hb
  rw [ENNReal.toReal_add (hf _) (hf _),ENNReal.toReal_one] at hr
  have hap := ENNReal.toReal_pos (ne_of_gt ha) (hf _)
  apply (ENNReal.toReal_lt_toReal (hf _) (by simp)).1
  simp only [ENNReal.toReal_one]
  linarith

theorem continuousMagnitude_normalized (gaussian : Bool) :
    (continuousMagnitude gaussian).Normalized :=
  retry_normalized _ _ (magnitudeProposal_normalized _) (magnitudeProposal_reject_lt _)

theorem continuousDeviate_normalized (gaussian : Bool) :
    (continuousDeviate gaussian).Normalized :=
  normalized_bind _ _ (continuousMagnitude_normalized _) (fun _ =>
    map_normalized _ _ (expTrial_normalized 1 2 (by decide) (by decide) 0))

/-- A shared normalizer, independent of the accepted magnitude and of its
    refinement state. This avoids numerical integration in the executable. -/
noncomputable def magnitudeAcceptance (gaussian : Bool) : ℝ :=
  1-((magnitudeProposal gaussian).law (.inr ())).toReal

theorem magnitudeAcceptance_pos (gaussian : Bool) : 0 < magnitudeAcceptance gaussian := by
  unfold magnitudeAcceptance
  apply sub_pos.mpr
  have h := magnitudeProposal_reject_lt gaussian
  simpa using (ENNReal.toReal_lt_toReal
    (ne_top_of_le_ne_top (by simp) h.le) (by simp)).2 h

theorem continuousMagnitude_law (gaussian : Bool) (a : Magnitude) :
    (continuousMagnitude gaussian).law a =
      (magnitudeProposal gaussian).law (.inl a) /
        ENNReal.ofReal (magnitudeAcceptance gaussian) := by
  have h := retry_law (magnitudeProposal gaussian) (magnitudeProposal_progress gaussian)
    (magnitudeProposal_reject_lt gaussian) a
  change ((continuousMagnitude gaussian).law a).toReal =
    _ / magnitudeAcceptance gaussian at h
  have hq := ne_top_of_le_ne_top (by simp) (law_le_one (continuousMagnitude gaussian) a)
  have hp := ne_top_of_le_ne_top (by simp) (law_le_one (magnitudeProposal gaussian) (.inl a))
  rw [← ENNReal.ofReal_toReal hq,h,
    ENNReal.ofReal_div_of_pos (magnitudeAcceptance_pos gaussian),ENNReal.ofReal_toReal hp]

/-- Exact density on each unit cell of the positive half-line. Its
    constant is fixed by normalization, not a floating-point approximation. -/
theorem continuousMagnitude_density (gaussian : Bool) (k : Nat) (w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w < 1) :
    (∑' p : UniformPrefix, (continuousMagnitude gaussian).law (k,p)*p.density w) =
      ((expCoin 1 1 (by decide)).law false /
        ENNReal.ofReal (magnitudeAcceptance gaussian)) *
        ENNReal.ofReal (Real.exp (if gaussian then -((k : ℝ)+w)^2/2-1/2
          else -((k : ℝ)+w))) := by
  simp_rw [continuousMagnitude_law,div_eq_mul_inv]
  calc
    _ = (∑' p : UniformPrefix, (magnitudeProposal gaussian).law (.inl (k,p))*p.density w) *
        (ENNReal.ofReal (magnitudeAcceptance gaussian))⁻¹ := by
      rw [← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro p
      ac_rfl
    _ = _ := by
      rw [magnitudeProposal_density gaussian k w hw0 hw1]
      rw [div_eq_mul_inv,mul_right_comm]
      simp only [one_div,one_mul]

end OpenDP.Compact.Sampler
