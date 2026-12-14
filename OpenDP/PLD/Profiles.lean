module

public import OpenDP.PLD.Certification
public import OpenDP.Reporting

@[expose] public section

open scoped ENNReal
open FloatLib.Floats.Formats.BinaryInterchange

namespace OpenDP.PLD

/-- Query the profile only at nonnegative epsilon. Rounding epsilon
    downward makes its delta an upper bound at the desired threshold.
    Reuse one logarithm enclosure for the whole geometric grid. -/
def Grid.epsilon (g : Grid) (n : Nat) : Numerics.Binary64 :=
  Model.ofRat FloatFormat.binary64 (max 0 (Numerics.logLower g.base)*(n : Rat)) (mode := .down)

def Grid.epsilons (g : Grid) : Array Numerics.Binary64 :=
  let step := max 0 (Numerics.logLower g.base)
  Array.ofFn fun i : Fin (g.radius+1) =>
    Model.ofRat FloatFormat.binary64 (step*(i.val : Rat)) (mode := .down)

theorem Grid.epsilons_size (g : Grid) : g.epsilons.size = g.radius+1 := by
  simp [Grid.epsilons]

theorem Grid.epsilon_bound (g : Grid) (n : Nat) (e : Rat)
    (he : Model.toRat? (g.epsilon n) = some e) :
    Real.exp (e : ℝ) ≤ ((g.base^n : Rat) : ℝ) := by
  have hb : 0 < g.base := by linarith [g.base_gt]
  have hstep : Real.exp ((max 0 (Numerics.logLower g.base) : Rat) : ℝ) ≤ (g.base : ℝ) := by
    by_cases h : 0 ≤ Numerics.logLower g.base
    · rw [max_eq_right h]
      exact Numerics.logLower_sound g.base hb
    · rw [max_eq_left (le_of_not_ge h),Rat.cast_zero,Real.exp_zero]
      exact_mod_cast g.base_gt.le
  have hh := Model.toEReal_ofRat_down_le FloatFormat.binary64
    (max 0 (Numerics.logLower g.base)*(n : Rat)) (by decide)
  change Model.toEReal (g.epsilon n) ≤ _ at hh
  rw [decode_epsilon _ _ he] at hh
  have hh' : (e : ℝ) ≤ ((max 0 (Numerics.logLower g.base)*(n : Rat) : Rat) : ℝ) := by
    exact_mod_cast hh
  calc
    _ ≤ Real.exp ((max 0 (Numerics.logLower g.base)*(n : Rat) : Rat) : ℝ) := Real.exp_le_exp.mpr hh'
    _ = (Real.exp ((max 0 (Numerics.logLower g.base) : Rat) : ℝ))^n := by
      push_cast
      rw [mul_comm,Real.exp_nat_mul]
    _ ≤ _ := by
      rw [Rat.cast_pow]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) hstep n

def deltaUpper (logDelta : Numerics.Binary64) : Rat :=
  match Model.toRat? logDelta with
  | some l => if l ≤ 0 then min 1 (Numerics.shiftedExpUpper l) else 1
  | none =>
    if logDelta = Model.negInf FloatFormat.binary64 then Numerics.shiftedExpUpper (-80)
    else 1

theorem deltaUpper_sound (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (e : Rat) (v : Numerics.Binary64) (h : LogDeltaHolds e v p q) (t : Rat)
    (ht : Real.exp (e : ℝ) ≤ (t : ℝ)) :
    (∑' x,(p x-slack t*q x)) ≤ slack (deltaUpper v) := by
  have htriv : (∑' x,(p x-slack t*q x)) ≤ slack 1 := by
    rw [show slack 1 = 1 by norm_num [slack],← hp]
    exact tsum_le_tsum fun _ => tsub_le_self
  have hbound (l : Rat) (hl : Model.toEReal v ≤ ((l : ℝ) : EReal)) :
      (∑' x,(p x-slack t*q x)) ≤ slack (Numerics.shiftedExpUpper l) := by
    apply hockeyStick_le p q hq _ _ (by simp [slack])
    intro event
    exact (h.2 (l : ℝ) hl event).trans (add_le_add
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ht) le_rfl)
      (ENNReal.ofReal_le_ofReal (Numerics.shiftedExpUpper_sound l)))
  unfold deltaUpper
  cases hv : Model.toRat? v with
  | some l =>
    by_cases hl : l ≤ 0
    · simp only [ite_eq_left hl]
      rcases le_total (Numerics.shiftedExpUpper l) 1 with hle | hge
      · rw [min_eq_right hle]
        exact hbound l (decode_epsilon v l hv).le
      · rw [min_eq_left hge]
        exact htriv
    · simp only [ite_eq_right hl]
      exact htriv
  | none =>
    by_cases hn : v = Model.negInf FloatFormat.binary64
    · simp only [ite_eq_left hn]
      apply hbound (-80)
      rw [hn,Model.toEReal_negInf _ (by decide)]
      exact bot_le
    · simp only [ite_eq_right hn]
      exact htriv

/-- Reverse the direction at a threshold below one. The overlap scales
    exactly, so only a nonnegative-epsilon profile evaluation is needed. -/
theorem reverse_threshold_bound (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (t d : Rat) (ht : 0 < t) (ht1 : t ≤ 1) (hd : 0 ≤ d)
    (h : (∑' x,(q x-slack (t⁻¹)*p x)) ≤ slack d) :
    (∑' x,(p x-slack t*q x)) ≤ slack (1-t+t*d) := by
  let c := slack t
  have hc0 : c ≠ 0 := by
    unfold c slack
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by exact_mod_cast ht))
  have hcf : c ≠ ∞ := by simp [c,slack]
  have hc1 : c ≤ 1 := by
    unfold c slack
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast ht1)
  have hinv : slack t⁻¹ = c⁻¹ := by
    unfold c slack
    rw [Rat.cast_inv,ENNReal.ofReal_inv_of_pos (by exact_mod_cast ht)]
  have hfactor : c*c⁻¹ = 1 := ENNReal.mul_inv_cancel hc0 hcf
  have hscale : overlap p q c = c*overlap q p c⁻¹ := by
    unfold overlap
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro x
    rw [← min_mul_mul_left,← mul_assoc,hfactor,one_mul,min_comm]
  have hrev : 1-overlap q p c⁻¹ ≤ slack d := by
    unfold overlap
    rw [← hockeyStick_eq_overlap q p hq,← hinv]
    exact h
  have hsum : (1-overlap q p c⁻¹)+overlap q p c⁻¹ = 1 :=
    tsub_add_cancel_of_le (overlap_le_one q p hq _)
  have hprod : c*(1-overlap q p c⁻¹)+c*overlap q p c⁻¹ = c := by
    rw [← mul_add,hsum,mul_one]
  have heq : (1-c+c*(1-overlap q p c⁻¹))+overlap p q c = 1 := by
    rw [hscale,add_assoc,hprod,tsub_add_cancel_of_le hc1]
  rw [hockeyStick_eq_overlap _ _ hp]
  change 1-overlap p q c ≤ _
  have he := ENNReal.eq_sub_of_add_eq' (by simp) heq
  rw [← he]
  apply (add_le_add le_rfl (mul_le_mul' le_rfl hrev)).trans
  unfold c slack
  rw [Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_mul,
    ENNReal.ofReal_add (by exact_mod_cast sub_nonneg.mpr ht1)
      (by exact_mod_cast mul_nonneg ht.le hd),ENNReal.ofReal_sub _ (by exact_mod_cast ht.le),
    ENNReal.ofReal_one,ENNReal.ofReal_mul (by exact_mod_cast ht.le)]

/-- An invalid decoded query contributes the trivial bound, not a
    numerical assumption about the profile implementation. -/
def Grid.positiveSample (g : Grid) (xs : Array Numerics.Binary64)
    (hxs : xs = g.epsilons) (ys : Vector Numerics.Binary64 g.epsilons.size)
    (n : Fin (g.radius+1)) : Rat :=
  let i : Fin g.epsilons.size := ⟨n.val,by rw [g.epsilons_size]; exact n.isLt⟩
  match Model.toRat? (xs[i.val]'(by rw [hxs]; exact i.isLt)) with
  | some e => if 0 ≤ e then deltaUpper ys[i.val] else 1
  | none => 1

theorem Grid.positiveSample_sound (g : Grid) (d : DirectionalGuarantee)
    (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability) (hd : d.Holds p q)
    (ys : Vector Numerics.Binary64 g.epsilons.size) (hy : d.logDeltaBatch g.epsilons = some ys)
    (n : Fin (g.radius+1)) :
    (∑' x,(p x-slack (g.base^n.val)*q x)) ≤ slack (g.positiveSample g.epsilons rfl ys n) := by
  let i : Fin g.epsilons.size := ⟨n.val,by rw [g.epsilons_size]; exact n.isLt⟩
  have htriv : (∑' x,(p x-slack (g.base^n.val)*q x)) ≤ slack 1 := by
    rw [show slack 1 = 1 by norm_num [slack],← hp]
    exact tsum_le_tsum fun _ => tsub_le_self
  unfold Grid.positiveSample
  change _ ≤ slack (match Model.toRat? g.epsilons[i.val] with
    | some e => if 0 ≤ e then deltaUpper ys[i.val] else 1
    | none => 1)
  cases he : Model.toRat? g.epsilons[i.val] with
  | none => exact htriv
  | some e =>
    by_cases he0 : 0 ≤ e
    · simp only [ite_eq_left he0]
      apply deltaUpper_sound p q hp hq e _ (d.logDeltaBatch_sound p q hd hp hq _ ys hy i e he he0)
      apply g.epsilon_bound n.val e
      have hindex : g.epsilons[i.val] = g.epsilon n.val := by
        simp [Grid.epsilons,Grid.epsilon,i]
      rwa [hindex] at he
    · simp only [ite_eq_right he0]
      exact htriv

/-- Reconstruct the negative-epsilon half using the reverse profile.
    No mechanism-specific PLD construction is needed. -/
def Grid.samples (g : Grid) (f r : Vector Numerics.Binary64 g.epsilons.size) : Array Rat :=
  let xs := g.epsilons
  Array.ofFn fun i : Fin g.size =>
    if h : i.val < g.radius then
      let t := g.ratio i.val
      1-t+t*g.positiveSample xs rfl r ⟨g.radius-i.val,by omega⟩
    else
      g.positiveSample xs rfl f ⟨i.val-g.radius,by
        have hi := i.isLt
        unfold Grid.size at hi
        omega⟩

def Grid.sampleGuarantee (g : Grid) (p : PrivacyGuarantee) : Option (Array Rat) :=
  let xs := g.epsilons
  match p.forward.logDeltaBatch xs,p.reverse.logDeltaBatch xs with
  | some f,some r => some (g.samples f r)
  | _,_ => none

/-- Convert the existing MultiDP profile bounds into a checked PLD. -/
def State.ofGuarantee (g : Grid) (p : PrivacyGuarantee) : Option (State g) := do
  let samples ← g.sampleGuarantee p
  State.ofCertifiedSamples g samples

theorem deltaUpper_nonneg (v : Numerics.Binary64) : 0 ≤ deltaUpper v := by
  have hx (l : Rat) : 0 ≤ Numerics.shiftedExpUpper l := by
    exact_mod_cast (Real.exp_nonneg (l : ℝ)).trans (Numerics.shiftedExpUpper_sound l)
  unfold deltaUpper
  split
  · split
    · exact le_min zero_le_one (hx _)
    · exact zero_le_one
  · split
    · exact hx _
    · exact zero_le_one

theorem Grid.positiveSample_nonneg (g : Grid) (ys : Vector Numerics.Binary64 g.epsilons.size)
    (n : Fin (g.radius+1)) : 0 ≤ g.positiveSample g.epsilons rfl ys n := by
  unfold Grid.positiveSample
  dsimp only
  split
  · split
    · exact deltaUpper_nonneg _
    · exact zero_le_one
  · exact zero_le_one

theorem Grid.ratio_left (g : Grid) (i : Nat) (hi : i ≤ g.radius) :
    g.ratio i = (g.base^(g.radius-i))⁻¹ := by
  unfold Grid.ratio
  rw [← zpow_natCast,← zpow_neg]
  congr 1
  omega

theorem Grid.ratio_right (g : Grid) (i : Nat) (hi : g.radius ≤ i) :
    g.ratio i = g.base^(i-g.radius) := by
  unfold Grid.ratio
  rw [← zpow_natCast]
  congr 1
  omega

theorem Grid.samples_sound (g : Grid) (d : PrivacyGuarantee)
    (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability) (hd : d.Holds p q)
    (f r : Vector Numerics.Binary64 g.epsilons.size)
    (hf : d.forward.logDeltaBatch g.epsilons = some f)
    (hr : d.reverse.logDeltaBatch g.epsilons = some r)
    (i : Fin g.size) :
    (∑' x,(p x-slack (g.ratio i.val)*q x)) ≤ slack (g.samples f r)[i.val]! := by
  have hi : i.val < (g.samples f r).size := by simpa [Grid.samples] using i.isLt
  rw [getElem!_pos (g.samples f r) i.val hi]
  simp only [Grid.samples,Array.getElem_ofFn]
  split
  next h =>
    let n : Fin (g.radius+1) := ⟨g.radius-i.val,by omega⟩
    have hleft := g.ratio_left i.val h.le
    have hpos := g.ratio_pos i.val
    have hpow : (1 : Rat) ≤ g.base^n.val := one_le_pow₀ g.base_gt.le
    have ht1 : g.ratio i.val ≤ 1 := by
      rw [hleft]
      exact inv_le_one_of_one_le₀ hpow
    have hh := g.positiveSample_sound d.reverse q p hq hp hd.2 r hr n
    apply reverse_threshold_bound p q hp hq _ _ hpos ht1 (g.positiveSample_nonneg r n)
    rw [hleft,inv_inv]
    exact hh
  next h =>
    let n : Fin (g.radius+1) := ⟨i.val-g.radius,by
      have hi := i.isLt
      unfold Grid.size at hi
      omega⟩
    rw [g.ratio_right i.val (Nat.le_of_not_gt h)]
    exact g.positiveSample_sound d.forward p q hp hq hd.1 f hf n

theorem Grid.sampleGuarantee_sound (g : Grid) (d : PrivacyGuarantee)
    (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability) (hd : d.Holds p q)
    (samples : Array Rat) (hs : g.sampleGuarantee d = some samples)
    (i : Fin g.size) :
    (∑' x,(p x-slack (g.ratio i.val)*q x)) ≤ slack samples[i.val]! := by
  unfold Grid.sampleGuarantee at hs
  cases hf : d.forward.logDeltaBatch g.epsilons with
  | none => simp [hf] at hs
  | some f =>
    cases hr : d.reverse.logDeltaBatch g.epsilons with
    | none => simp [hf,hr] at hs
    | some r =>
      have he : g.samples f r = samples := by simpa [hf,hr] using hs
      subst samples
      exact g.samples_sound d p q hp hq hd f r hf hr i

theorem State.ofGuarantee_sound {g : Grid} (d : PrivacyGuarantee) (a : State g)
    (ha : State.ofGuarantee g d = some a)
    (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability) (hd : d.Holds p q) :
    a.Valid ∧ Law.HockeyStickLE p q (a.law false) (a.law true) := by
  unfold State.ofGuarantee at ha
  cases hs : g.sampleGuarantee d with
  | none => simp [hs] at ha
  | some samples =>
    have hcert : State.ofCertifiedSamples g samples = some a := by simpa [hs] using ha
    exact ⟨(State.ofCertifiedSamples_certificate g samples a hcert).1,
      State.ofCertifiedSamples_sound samples a hcert p q hp
        (g.sampleGuarantee_sound d p q hp hq hd samples hs)⟩

/-- A fixed allocation can admit a query if its certified privacy
    bounds lie below the allocation's PLD at every occupied knot.
    This test is independent of the private input and previous releases. -/
def State.dominatesGuarantee {g : Grid} (a : State g) (p : PrivacyGuarantee) : Bool :=
  match g.sampleGuarantee p with
  | none => false
  | some samples => a.checkCertificate samples

theorem State.dominatesGuarantee_sound {g : Grid} (a : State g)
    (d : PrivacyGuarantee) (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (hd : d.Holds p q) (h : a.dominatesGuarantee d = true) :
    a.Valid ∧ Law.HockeyStickLE p q (a.law false) (a.law true) := by
  unfold State.dominatesGuarantee at h
  cases hs : g.sampleGuarantee d with
  | none => simp [hs] at h
  | some samples =>
    have hc := a.checkCertificate_sound samples (by simpa [hs] using h)
    exact ⟨hc.1,State.Certifies.sound a samples hc p q hp
      (g.sampleGuarantee_sound d p q hp hq hd samples hs)⟩

end OpenDP.PLD
