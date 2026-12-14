module

public import OpenDP.Samplers.Staircase
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

open scoped ENNReal BigOperators

namespace OpenDP.Compact.Sampler

set_option warningAsError true

/-- Sum n+1 independent geometric magnitudes. The parameter n is the
    dimension of the ball, not a probability parameter. -/
def magnitudeSum (p : Sampler Nat) : Nat → Sampler Nat
  | 0 => p
  | n+1 => (magnitudeSum p n).bind fun a => map (a+·) p

theorem magnitudeSum_normalized (p : Sampler Nat) (hp : p.Normalized)
    (n : Nat) : (magnitudeSum p n).Normalized := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    exact normalized_bind _ _ ih fun a => map_normalized (a+·) p hp

private theorem magnitudeSum_consumes (p : Sampler Nat)
    (hp : ∀ c a d, p.run c = some (a,d) → d.view.length < c.view.length)
    (n : Nat) (c : Cursor) (t : Nat) (d : Cursor)
    (h : (magnitudeSum p n).run c = some (t,d)) : d.view.length < c.view.length := by
  induction n generalizing c t d with
  | zero => exact hp c t d h
  | succ n ih =>
    exact bind_left_consumes (magnitudeSum p n) (fun a => map (a+·) p) ih c t d h

private theorem mapNatAdd_law (p : Sampler Nat) (a t : Nat) :
    (map (a+·) p).law t = if a ≤ t then p.law (t-a) else 0 := by
  unfold map
  rw [law_bind]
  by_cases h : a ≤ t
  · rw [ite_eq_left h,tsum_eq_single (t-a)]
    · rw [law_pure,ite_eq_left (by omega : t = a+(t-a)),mul_one]
    · intro b hb
      have he : t ≠ a+b := by omega
      simp [law_pure,he]
  · rw [ite_eq_right h]
    apply tsum_eq_zero_iff.mpr
    intro b
    simp [law_pure,show t ≠ a+b by omega]

/-- Negative-binomial law of a sum of independent geometric magnitudes.
    The hockey-stick identity accounts for all ways to split the sum. -/
theorem magnitudeSum_law (p : Sampler Nat) (q : ℝ≥0∞)
    (h : ∀ k, p.law k = p.law 0*q^k) (n t : Nat) :
    (magnitudeSum p n).law t =
      ((t+n).choose n : ℝ≥0∞) * (p.law 0)^(n+1) * q^t := by
  induction n generalizing t with
  | zero => simpa [magnitudeSum] using h t
  | succ n ih =>
    rw [magnitudeSum,law_bind]
    simp_rw [mapNatAdd_law]
    rw [tsum_eq_sum (s := Finset.range (t+1))]
    · calc
        _ = ∑ a ∈ Finset.range (t+1),
            ((a+n).choose n : ℝ≥0∞) * ((p.law 0)^(n+2)*q^t) := by
          apply Finset.sum_congr rfl
          intro a ha
          have hal : a ≤ t := by
            have := Finset.mem_range.mp ha
            omega
          rw [ite_eq_left hal,ih,h (t-a)]
          calc
            _ = ((a+n).choose n : ℝ≥0∞) *
                (((p.law 0)^(n+1)*p.law 0)*(q^a*q^(t-a))) := by ac_rfl
            _ = _ := by rw [← pow_succ,← pow_add,show a+(t-a) = t by omega]
        _ = _ := by
          rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_add_choose]
          ac_rfl
    · intro a ha
      have he : ¬ a ≤ t := by
        intro hle
        exact ha (Finset.mem_range.mpr (by omega))
      simp [he]

private theorem laplaceMagnitude_pow (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (k : Nat) :
    (laplaceMagnitude num den hn hd).law k =
      (laplaceMagnitude num den hn hd).law 0 *
        ENNReal.ofReal (Real.exp (-(den : ℝ)/num)) ^ k := by
  rw [laplaceMagnitude_law,← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
  congr 2
  ring

private theorem laplaceMagnitude_zero_pos (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    0 < (laplaceMagnitude num den hn hd).law 0 := by
  let p := laplaceMagnitude num den hn hd
  by_contra! h
  have hz : p.law 0 = 0 := le_antisymm h bot_le
  have hall (k : Nat) : p.law k = 0 := by
    rw [show p.law k = p.law 0 * _ from laplaceMagnitude_law num den hn hd k,hz,zero_mul]
  have hs := laplaceMagnitude_normalized num den hn hd
  change (∑' k, p.law k) = 1 at hs
  simp [hall] at hs

private theorem laplaceMagnitude_consumes (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (c : Cursor) (a : Nat) (d : Cursor)
    (h : (laplaceMagnitude num den hn hd).run c = some (a,d)) :
    d.view.length < c.view.length := by
  unfold laplaceMagnitude at h
  apply bind_left_consumes _ _ ?_ c a d h
  intro c b d h
  unfold pair at h
  apply bind_left_consumes _ _ ?_ c b d h
  intro c b d h
  unfold geometricExp geometric geometricFrom at h
  exact loop_consumes _ _ (fun k c z d hz =>
    bind_left_consumes _ _ (expCoin_consumes _ _ hn
      (Nat.mul_pos hd (Nat.succ_pos _))) c z d hz) 0 c b d h

/-- The fine-grid proposal has rate epsilon/m. The block Laplace
    magnitude sampler avoids a loop of expected length m/epsilon. -/
def radiusFine (n m en ed : Nat) (hm : 0 < m) (he : 0 < en) (hed : 0 < ed) :
    Sampler Nat :=
  magnitudeSum (laplaceMagnitude (ed*m) en (Nat.mul_pos hed hm) he) n

theorem radiusFine_normalized (n m en ed : Nat) (hm : 0 < m) (he : 0 < en)
    (hed : 0 < ed) : (radiusFine n m en ed hm he hed).Normalized :=
  magnitudeSum_normalized _ (laplaceMagnitude_normalized _ _ _ _) _

theorem radiusFine_law (n m en ed : Nat) (hm : 0 < m) (he : 0 < en)
    (hed : 0 < ed) (t : Nat) :
    ((radiusFine n m en ed hm he hed).law t).toReal =
      ((t+n).choose n : ℝ) *
        (((laplaceMagnitude (ed*m) en (Nat.mul_pos hed hm) he).law 0).toReal)^(n+1) *
        Real.exp (-(en : ℝ)*(t : ℝ)/(ed*m)) := by
  unfold radiusFine
  rw [magnitudeSum_law _ _ (laplaceMagnitude_pow _ _ _ _)]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.exp_nonneg _),← Real.exp_nat_mul]
  push_cast
  congr 2
  ring

/-- A proposed fine-grid index t in the k-th cell corresponds to the
    radius s+m*k. Its rising factorial is the binomial coefficient
    from the proposal law, multiplied by n!. -/
def radiusBase (s m t : Nat) : Nat := s+m*((t-s)/m)

theorem radiusBase_le (s m t : Nat) (ht : s ≤ t) :
    radiusBase s m t ≤ t := by
  unfold radiusBase
  have h := Nat.div_add_mod (t-s) m
  omega

theorem pow_le_ascFactorial (a t n : Nat) (h : a ≤ t) :
    a^n ≤ (t+1).ascFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.ascFactorial_succ]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul (show a ≤ t+1+n by omega) ih

/-- Thin the negative-binomial proposal by a single rational coin.
    Within each cell the remaining geometric weight sums to the same
    factor, so no correction of the within-cell tilt is necessary. -/
def radiusCoin (n s m t : Nat) : Sampler Bool :=
  if ht : s ≤ t then
    bernoulli ((radiusBase s m t)^n) ((t+1).ascFactorial n)
      (Nat.ascFactorial_pos t n) (pow_le_ascFactorial _ _ _ (radiusBase_le s m t ht))
  else pure false

theorem radiusCoin_normalized (n s m t : Nat) :
    (radiusCoin n s m t).Normalized := by
  unfold radiusCoin
  split
  · exact bernoulli_normalized _ _ _ _
  · exact pure_normalized _

theorem radiusCoin_true (n s m t : Nat) (ht : s ≤ t) :
    ((radiusCoin n s m t).law true).toReal =
      (radiusBase s m t : ℝ)^n / ((t+1).ascFactorial n : ℝ) := by
  unfold radiusCoin
  rw [dite_eq_left ht,bernoulli_true,ENNReal.toReal_div,ENNReal.toReal_natCast,
    ENNReal.toReal_natCast,Nat.cast_pow]

def radiusProposal (n s m en ed : Nat) (hm : 0 < m) (he : 0 < en)
    (hed : 0 < ed) : Sampler (Sum Nat Unit) :=
  (radiusFine n m en ed hm he hed).bind fun t =>
    map (fun b => if b then Sum.inl t else Sum.inr ()) (radiusCoin n s m t)

theorem radiusProposal_normalized (n s m en ed : Nat) (hm : 0 < m)
    (he : 0 < en) (hed : 0 < ed) :
    (radiusProposal n s m en ed hm he hed).Normalized :=
  normalized_bind _ _ (radiusFine_normalized _ _ _ _ _ _ _) fun _ =>
    map_normalized _ _ (radiusCoin_normalized _ _ _ _)

theorem radiusProposal_progress (n s m en ed : Nat) (hm : 0 < m)
    (he : 0 < en) (hed : 0 < ed) :
    Progress (fun _ : Unit => radiusProposal n s m en ed hm he hed) := by
  intro _ c t d h
  unfold radiusProposal radiusFine at h
  exact bind_left_consumes _ _ (magnitudeSum_consumes _
    (laplaceMagnitude_consumes _ _ _ _) n) c (.inr t : Sum Nat Unit) d h

theorem radiusProposal_accept (n s m en ed : Nat) (hm : 0 < m)
    (he : 0 < en) (hed : 0 < ed) (t : Nat) :
    (radiusProposal n s m en ed hm he hed).law (.inl t) =
      (radiusFine n m en ed hm he hed).law t * (radiusCoin n s m t).law true := by
  unfold radiusProposal
  rw [law_bind,tsum_eq_single t]
  · congr 1
    unfold map
    rw [law_bind,tsum_fintype,Fintype.sum_bool]
    simp [law_pure]
  · intro a ha
    unfold map
    rw [law_bind,tsum_fintype,Fintype.sum_bool]
    simp [law_pure,Ne.symm ha]

theorem radiusProposal_accept_real (n s m en ed : Nat) (hm : 0 < m)
    (he : 0 < en) (hed : 0 < ed) (t : Nat) (ht : s ≤ t) :
    ((radiusProposal n s m en ed hm he hed).law (.inl t)).toReal =
      (((laplaceMagnitude (ed*m) en (Nat.mul_pos hed hm) he).law 0).toReal)^(n+1) /
        (n.factorial : ℝ) *
        (radiusBase s m t : ℝ)^n *
        Real.exp (-(en : ℝ)*(t : ℝ)/(ed*m)) := by
  rw [radiusProposal_accept,ENNReal.toReal_mul,radiusFine_law,radiusCoin_true _ _ _ _ ht,
    Nat.ascFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have hchoose : 0 < (t+n).choose n := Nat.choose_pos (by omega)
  have hc : ((t+n).choose n : ℝ) ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem radiusProposal_reject_lt (n s m en ed : Nat) (hs : 0 < s) (hm : 0 < m)
    (he : 0 < en) (hed : 0 < ed) :
    (radiusProposal n s m en ed hm he hed).law (.inr ()) < 1 := by
  let p := radiusProposal n s m en ed hm he hed
  have hf (a : Sum Nat Unit) : p.law a ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  have ha : 0 < (p.law (.inl s)).toReal := by
    change 0 < ((radiusProposal n s m en ed hm he hed).law (.inl s)).toReal
    rw [radiusProposal_accept_real _ _ _ _ _ _ _ _ _ (le_refl _)]
    have hp := laplaceMagnitude_zero_pos (ed*m) en (Nat.mul_pos hed hm) he
    have hf0 : (laplaceMagnitude (ed*m) en (Nat.mul_pos hed hm) he).law 0 ≠ ∞ :=
      ne_top_of_le_ne_top (by simp) (law_le_one _ _)
    have hp0 := ENNReal.toReal_pos (ne_of_gt hp) hf0
    have hb : radiusBase s m s = s := by simp [radiusBase]
    rw [hb]
    positivity
  have hsum := radiusProposal_normalized n s m en ed hm he hed
  change (∑' a, p.law a) = 1 at hsum
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable] at hsum
  have hb : p.law (.inl s) + p.law (.inr ()) ≤ 1 := by
    calc
      _ ≤ (∑' a : Nat, p.law (.inl a)) + (∑' u : Unit, p.law (.inr u)) :=
        add_le_add (le_tsum _ s) (le_tsum _ ())
      _ = 1 := hsum
  have hreal := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hb
  rw [ENNReal.toReal_add (hf _) (hf _),ENNReal.toReal_one] at hreal
  apply (ENNReal.toReal_lt_toReal (hf _) (by simp)).1
  simp only [ENNReal.toReal_one]
  linarith

def radiusAccepted (n s m en ed : Nat) (hm : 0 < m) (he : 0 < en)
    (hed : 0 < ed) : Sampler Nat :=
  retry (radiusProposal n s m en ed hm he hed) (radiusProposal_progress n s m en ed hm he hed)

theorem radiusAccepted_normalized (n s m en ed : Nat) (hs : 0 < s) (hm : 0 < m)
    (he : 0 < en) (hed : 0 < ed) :
    (radiusAccepted n s m en ed hm he hed).Normalized :=
  retry_normalized _ _ (radiusProposal_normalized _ _ _ _ _ _ _ _)
    (radiusProposal_reject_lt _ _ _ _ _ hs hm he hed)

theorem radiusAccepted_law (n s m en ed : Nat) (hs : 0 < s) (hm : 0 < m)
    (he : 0 < en) (hed : 0 < ed) :
    ∃ c : ℝ≥0∞, ∀ t : Nat,
      (radiusAccepted n s m en ed hm he hed).law t =
        if s ≤ t then c * (radiusBase s m t : ℝ≥0∞)^n *
          ENNReal.ofReal (Real.exp (-(en : ℝ)/(ed*m)))^t else 0 := by
  let p := radiusProposal n s m en ed hm he hed
  let a := 1 - (p.law (.inr ())).toReal
  let b := ((laplaceMagnitude (ed*m) en (Nat.mul_pos hed hm) he).law 0).toReal^(n+1) /
    (n.factorial : ℝ)
  have ha : 0 ≤ a := by
    dsimp [a]
    have h := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) (law_le_one p (.inr ()))
    simpa using sub_nonneg.mpr h
  have hb : 0 ≤ b := by positivity
  let q := ENNReal.ofReal (Real.exp (-(en : ℝ)/(ed*m)))
  refine ⟨ENNReal.ofReal (b/a),?_⟩
  intro t
  let r := radiusAccepted n s m en ed hm he hed
  have hf : r.law t ≠ ∞ := ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  have hr := retry_law p (radiusProposal_progress n s m en ed hm he hed)
    (radiusProposal_reject_lt n s m en ed hs hm he hed) t
  change (r.law t).toReal = (p.law (.inl t)).toReal/a at hr
  change r.law t = if s ≤ t then ENNReal.ofReal (b/a) * (radiusBase s m t : ℝ≥0∞)^n * q^t else 0
  by_cases ht : s ≤ t
  · rw [ite_eq_left ht]
    apply (ENNReal.toReal_eq_toReal_iff' hf
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)) (by simp [q]))).mp
    rw [hr,show (p.law (.inl t)).toReal = b*(radiusBase s m t : ℝ)^n*
        Real.exp (-(en : ℝ)*(t : ℝ)/(ed*m)) from
      radiusProposal_accept_real n s m en ed hm he hed t ht]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (div_nonneg hb ha)]
    dsimp [q]
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _),← Real.exp_nat_mul]
    have hexp : (t : ℝ)*(-(en : ℝ)/(ed*m)) = -(en : ℝ)*(t : ℝ)/(ed*m) := by ring
    rw [hexp]
    ring
  · rw [ite_eq_right ht,← ENNReal.ofReal_toReal hf,hr]
    have hz : p.law (.inl t) = 0 := by
      change (radiusProposal n s m en ed hm he hed).law (.inl t) = 0
      rw [radiusProposal_accept]
      simp [radiusCoin,ht,law_pure]
    simp [hz]

/-- The radius index has weight (s+m*k)^n exp(-epsilon*k).
    Scaling both s and m by the same positive integer changes neither
    the normalized law nor the physical radius. -/
def radiusIndex (n s m en ed : Nat) (hm : 0 < m) (he : 0 < en)
    (hed : 0 < ed) : Sampler Nat :=
  map (fun t => (t-s)/m) (radiusAccepted n s m en ed hm he hed)

theorem radiusIndex_normalized (n s m en ed : Nat) (hs : 0 < s) (hm : 0 < m)
    (he : 0 < en) (hed : 0 < ed) :
    (radiusIndex n s m en ed hm he hed).Normalized :=
  map_normalized _ _ (radiusAccepted_normalized n s m en ed hs hm he hed)

theorem radiusIndex_law (n s m en ed : Nat) (hs : 0 < s) (hm : 0 < m)
    (he : 0 < en) (hed : 0 < ed) :
    ∃ c : ℝ≥0∞, ∀ k : Nat,
      (radiusIndex n s m en ed hm he hed).law k =
        c * ((s+m*k : Nat) : ℝ≥0∞)^n * ENNReal.ofReal (Real.exp (-(en : ℝ)*(k : ℝ)/ed)) := by
  let q := ENNReal.ofReal (Real.exp (-(en : ℝ)/(ed*m)))
  obtain ⟨c,hc⟩ := radiusAccepted_law n s m en ed hs hm he hed
  change ∀ t : Nat, (radiusAccepted n s m en ed hm he hed).law t =
    if s ≤ t then c * (radiusBase s m t : ℝ≥0∞)^n*q^t else 0 at hc
  refine ⟨c*q^s*(∑ j ∈ Finset.range m, q^j),?_⟩
  intro k
  let e : Nat ↪ Nat := ⟨fun j => s+m*k+j,by intro a b h; dsimp at h; omega⟩
  let S := (Finset.range m).map e
  have hindex (j : Nat) (hj : j < m) : (s+m*k+j-s)/m = k := by
    rw [show s+m*k+j-s = j+m*k by omega,Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_of_lt hj,Nat.zero_add]
  have hS (t : Nat) : t ∈ S ↔ s ≤ t ∧ (t-s)/m = k := by
    change t ∈ (Finset.range m).map e ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨by change s ≤ s+m*k+j; omega,hindex j (Finset.mem_range.mp hj)⟩
    · rintro ⟨ht,hk⟩
      refine ⟨(t-s)%m,Finset.mem_range.mpr (Nat.mod_lt _ hm),?_⟩
      have h := Nat.div_add_mod (t-s) m
      rw [hk] at h
      change s+m*k+(t-s)%m = t
      omega
  unfold radiusIndex map
  rw [law_bind,tsum_eq_sum (s := S)]
  · rw [show S = (Finset.range m).map e from rfl,Finset.sum_map]
    calc
      _ = ∑ j ∈ Finset.range m,
          (c*q^s*((s+m*k : Nat) : ℝ≥0∞)^n*q^(m*k))*q^j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have ht : s ≤ s+m*k+j := by omega
        have hk := hindex j hj'
        change (radiusAccepted n s m en ed hm he hed).law (s+m*k+j) *
          (pure ((s+m*k+j-s)/m)).law k = _
        rw [law_pure,ite_eq_left hk.symm,mul_one,hc,ite_eq_left ht,radiusBase,hk,
          pow_add,pow_add]
        ac_rfl
      _ = _ := by
        rw [← Finset.mul_sum]
        have hq : q^(m*k) = ENNReal.ofReal (Real.exp (-(en : ℝ)*(k : ℝ)/ed)) := by
          dsimp [q]
          rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
          congr 2
          push_cast
          have hm' : (m : ℝ) ≠ 0 := by positivity
          field_simp
        rw [hq]
        ac_rfl
  · intro t ht
    by_cases h : s ≤ t
    · have heq : k ≠ (t-s)/m := fun h' => ht ((hS t).2 ⟨h,h'.symm⟩)
      simp [law_pure,heq]
    · rw [hc,ite_eq_right h,zero_mul]

#print axioms radiusIndex_law
#print axioms radiusIndex_normalized

end OpenDP.Compact.Sampler
