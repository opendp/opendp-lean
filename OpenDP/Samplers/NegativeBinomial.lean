module

public import OpenDP.Samplers.Laplace

@[expose] public section

open scoped ENNReal

namespace OpenDP.Compact.Sampler

set_option warningAsError true

/-- The shape is represented by eta = shift / den - 1.
    The range 0 < shift ≤ 2*den is exactly -1 < eta ≤ 1.
    At index n+1 the acceptance factor is (n+1+eta)/(n+2). -/
def negativeBinomialFactor (shift den n : Nat) (hd : 0 < den) : Sampler Bool :=
  bernoulliConsuming (n*den+shift) ((n+2)*den) (Nat.mul_pos (by omega) hd)

theorem negativeBinomialFactor_le (shift den n : Nat) (hs : shift ≤ 2*den) :
    n*den+shift ≤ (n+2)*den := by
  rw [Nat.add_mul]
  exact Nat.add_le_add_left hs _

/-- A bounded sequence of consuming Bernoulli trials. Return the
    one-based index of the first failure, or unit on exhaustion.
    Both rejection envelopes use this constant-state loop. -/
def firstFailureCoin (coin : Nat → Sampler Bool) : Nat × Nat → Sampler Bool
  | (_,0) => pure true
  | (i,_+1) => coin i

def firstFailureNext : Nat × Nat → Bool → Sum (Sum Nat Unit) (Nat × Nat)
  | (_,0),_ => .inl (.inr ())
  | (i,n+1),b => if b then .inr (i+1,n) else .inl (.inl (i+1))

theorem firstFailureProgress (coin : Nat → Sampler Bool)
    (hc : ∀ i c b d, (coin i).run c = some (b,d) → d.view.length < c.view.length) :
    Progress (fun s => map (firstFailureNext s) (firstFailureCoin coin s)) := by
  intro s c t d h
  obtain ⟨i,n⟩ := s
  cases n with
  | zero =>
    change (map (firstFailureNext (i,0)) (pure true)).run c = some (.inr t,d) at h
    simp [map,run_bind,firstFailureNext] at h
  | succ n =>
    exact bind_left_consumes (coin i)
      (fun b => pure (firstFailureNext (i,n+1) b)) (hc i) c (.inr t) d h

def firstFailureFrom (coin : Nat → Sampler Bool)
    (hc : ∀ i c b d, (coin i).run c = some (b,d) → d.view.length < c.view.length)
    (i n : Nat) : Sampler (Sum Nat Unit) :=
  loop (fun s => map (firstFailureNext s) (firstFailureCoin coin s))
    (firstFailureProgress coin hc) (i,n)

theorem firstFailure_zero (coin : Nat → Sampler Bool) (hc) (i : Nat) :
    (firstFailureFrom coin hc i 0).law = (pure (.inr ())).law := by
  funext z
  unfold firstFailureFrom
  rw [loop_map_law,tsum_fintype,Fintype.sum_bool]
  simp [firstFailureCoin,firstFailureNext,law_pure]

theorem firstFailure_succ (coin : Nat → Sampler Bool) (hc) (i n : Nat) :
    (firstFailureFrom coin hc i (n+1)).law =
      ((coin i).bind fun b => if b then firstFailureFrom coin hc (i+1) n
        else pure (.inl (i+1))).law := by
  funext z
  unfold firstFailureFrom
  rw [loop_map_law,law_bind]
  apply tsum_congr
  intro b
  cases b <;> rfl

theorem firstFailure_normalized (coin : Nat → Sampler Bool) (hc)
    (hn : ∀ i, (coin i).Normalized) (i n : Nat) :
    (firstFailureFrom coin hc i n).Normalized := by
  induction n generalizing i with
  | zero =>
    change (∑' b,(firstFailureFrom coin hc i 0).law b) = 1
    rw [firstFailure_zero]
    exact pure_normalized _
  | succ n ih =>
    change (∑' b,(firstFailureFrom coin hc i (n+1)).law b) = 1
    rw [firstFailure_succ]
    exact normalized_bind _ _ (hn i) (fun b => by cases b; exact pure_normalized _; exact ih _)

theorem firstFailure_step (coin : Nat → Sampler Bool) (hc) (i n : Nat)
    (z : Sum Nat Unit) :
    (firstFailureFrom coin hc i (n+1)).law z =
      (coin i).law true * (firstFailureFrom coin hc (i+1) n).law z +
      (coin i).law false * (pure (.inl (i+1))).law z := by
  rw [firstFailure_succ,law_bind,tsum_fintype,Fintype.sum_bool]
  simp

theorem firstFailure_exhausted (coin : Nat → Sampler Bool) (hc) (i n : Nat) :
    (firstFailureFrom coin hc i n).law (.inr ()) =
      ∏ j ∈ Finset.range n, (coin (i+j)).law true := by
  induction n generalizing i with
  | zero => rw [firstFailure_zero]; simp [law_pure]
  | succ n ih =>
    rw [firstFailure_step,ih,Finset.prod_range_succ',Nat.add_zero]
    have h0 : (pure (.inl (i+1) : Sum Nat Unit)).law (.inr ()) = 0 := by simp [law_pure]
    rw [h0,mul_zero,add_zero]
    have h : (∏ j ∈ Finset.range n, (coin (i+1+j)).law true) =
        ∏ j ∈ Finset.range n, (coin (i+(j+1))).law true := by
      apply Finset.prod_congr rfl
      intro j _
      rw [show i+1+j = i+(j+1) by omega]
    rw [h]
    ac_rfl

theorem firstFailure_below (coin : Nat → Sampler Bool) (hc) (i n k : Nat)
    (hk : k ≤ i) : (firstFailureFrom coin hc i n).law (.inl k) = 0 := by
  induction n generalizing i with
  | zero => simp [firstFailure_zero,law_pure]
  | succ n ih =>
    rw [firstFailure_step,ih (i+1) (by omega)]
    simp [law_pure,show k ≠ i+1 by omega]

noncomputable def firstFailureWeight (coin : Nat → Sampler Bool) (i j : Nat) : ℝ≥0∞ :=
  (∏ l ∈ Finset.range j, (coin (i+l)).law true) * (coin (i+j)).law false

theorem firstFailureWeight_succ (coin : Nat → Sampler Bool) (i j : Nat) :
    firstFailureWeight coin i (j+1) =
      (coin i).law true * firstFailureWeight coin (i+1) j := by
  unfold firstFailureWeight
  rw [Finset.prod_range_succ',Nat.add_zero]
  simp only [Nat.add_assoc,Nat.add_comm 1]
  ac_rfl

theorem firstFailure_hit (coin : Nat → Sampler Bool) (hc) (i n j : Nat) :
    (firstFailureFrom coin hc i n).law (.inl (i+j+1)) =
      if j < n then firstFailureWeight coin i j else 0 := by
  induction j generalizing i n with
  | zero =>
    cases n with
    | zero => simp [firstFailure_zero,law_pure]
    | succ n =>
      rw [Nat.add_zero,firstFailure_step,firstFailure_below coin hc (i+1) n (i+1) le_rfl]
      simp [law_pure,firstFailureWeight]
  | succ j ih =>
    cases n with
    | zero => simp [firstFailure_zero,law_pure]
    | succ n =>
      rw [firstFailure_step,firstFailureWeight_succ]
      have hnext := ih (i+1) n
      rw [show i+1+j+1 = i+(j+1)+1 by omega] at hnext
      rw [hnext]
      by_cases h : j < n
      · simp [law_pure,h]
      · simp [law_pure,h]

theorem negativeBinomialFactor_consumes (shift den : Nat) (hd : 0 < den) :
    ∀ i c b d, (negativeBinomialFactor shift den i hd).run c = some (b,d) →
      d.view.length < c.view.length :=
  fun _ => bernoulliConsuming_consumes _ _ _

def factorAccept (shift den : Nat) (hd : 0 < den) (n : Nat) : Sampler Bool :=
  map (fun z => match z with | .inr _ => true | .inl _ => false)
    (firstFailureFrom (fun i => negativeBinomialFactor shift den i hd)
      (negativeBinomialFactor_consumes shift den hd) 0 n)

noncomputable def negativeBinomialWeight (shift den : Nat) : Nat → ℝ≥0∞
  | 0 => 1
  | n+1 => ((n*den+shift : Nat) : ℝ≥0∞)/((n+2)*den : Nat) *
      negativeBinomialWeight shift den n

theorem factorAccept_normalized (shift den : Nat) (hd : 0 < den)
    (hs : shift ≤ 2*den) (n : Nat) :
    (factorAccept shift den hd n).Normalized :=
  map_normalized _ _ (firstFailure_normalized _ _
    (fun i => bernoulliConsuming_normalized _ _ _ (negativeBinomialFactor_le shift den i hs)) _ _)

theorem factorAccept_true (shift den : Nat) (hd : 0 < den)
    (hs : shift ≤ 2*den) (n : Nat) :
    (factorAccept shift den hd n).law true = negativeBinomialWeight shift den n := by
  classical
  unfold factorAccept map
  rw [law_bind,tsum_eq_single (.inr ())]
  · simp only [law_pure,ite_true,mul_one]
    rw [firstFailure_exhausted]
    simp only [Nat.zero_add]
    induction n with
    | zero => simp [negativeBinomialWeight]
    | succ n ih =>
      rw [Finset.prod_range_succ_comm,ih,negativeBinomialWeight,negativeBinomialFactor,
        bernoulliConsuming_true _ _ _ (negativeBinomialFactor_le shift den n hs)]
  · intro z hz
    cases z with
    | inl k => simp [law_pure]
    | inr u => cases u; contradiction

/-- The logarithmic acceptance product telescopes to one rational coin. -/
theorem negativeBinomialWeight_zeroShape (den : Nat) (hd : 0 < den) (n : Nat) :
    (negativeBinomialWeight den den n).toReal = 1/(n+1 : ℝ) := by
  have hd' : (den : ℝ) ≠ 0 := by positivity
  induction n with
  | zero => simp [negativeBinomialWeight]
  | succ n ih =>
    rw [negativeBinomialWeight,ENNReal.toReal_mul,ENNReal.toReal_div,
      ENNReal.toReal_natCast,ENNReal.toReal_natCast,ih]
    push_cast
    field_simp; ring

theorem negativeBinomialWeight_oneShape (den : Nat) (hd : 0 < den) (n : Nat) :
    negativeBinomialWeight (2*den) den n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [negativeBinomialWeight,ih,mul_one,
      show n*den+2*den = (n+2)*den by rw [Nat.add_mul]]
    exact ENNReal.div_self (by exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (by omega) hd))
      (ENNReal.natCast_ne_top _)

/-- No factor loop is needed at the geometric or logarithmic shapes. -/
def negativeBinomialAccept (shift den : Nat) (hd : 0 < den) (n : Nat) : Sampler Bool :=
  if shift = 2*den then pure true
  else if shift = den then bernoulli 1 (n+1) (by omega) (by omega)
  else factorAccept shift den hd n

theorem negativeBinomialAccept_normalized (shift den : Nat) (hd : 0 < den)
    (hs : shift ≤ 2*den) (n : Nat) :
    (negativeBinomialAccept shift den hd n).Normalized := by
  unfold negativeBinomialAccept
  split
  · exact pure_normalized _
  · split
    · exact bernoulli_normalized _ _ _ _
    · exact factorAccept_normalized shift den hd hs n

theorem negativeBinomialAccept_true (shift den : Nat) (hd : 0 < den)
    (hs : shift ≤ 2*den) (n : Nat) :
    (negativeBinomialAccept shift den hd n).law true = negativeBinomialWeight shift den n := by
  unfold negativeBinomialAccept
  split
  next h => subst shift; simp [law_pure,negativeBinomialWeight_oneShape den hd n]
  next =>
    split
    next h =>
      subst shift
      have hf : negativeBinomialWeight den den n ≠ ∞ := by
        rw [← factorAccept_true den den hd (by omega) n]
        exact ne_top_of_le_ne_top (by simp) (law_le_one _ _)
      apply (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top (by simp) (law_le_one _ _)) hf).mp
      rw [bernoulli_true,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
        negativeBinomialWeight_zeroShape den hd n]
      push_cast
      rfl
    next => exact factorAccept_true shift den hd hs n

/-- A positive geometric count with a shape-dependent acceptance coin.
    Rejected proposals never invoke the private measurement. -/
def negativeBinomialTrial (draw : Sampler Nat) (shift den : Nat) (hd : 0 < den) :
    Sampler (Sum Nat Unit) :=
  draw.bind fun n => map (fun b => if b then .inl (n+1) else .inr ())
    (negativeBinomialAccept shift den hd n)

theorem negativeBinomialTrial_normalized (draw : Sampler Nat) (shift den : Nat)
    (hd : 0 < den) (hs : shift ≤ 2*den) (hp : draw.Normalized) :
    (negativeBinomialTrial draw shift den hd).Normalized :=
  normalized_bind _ _ hp fun n => map_normalized _ _
    (negativeBinomialAccept_normalized shift den hd hs n)

theorem negativeBinomialTrial_law (draw : Sampler Nat) (shift den : Nat)
    (hd : 0 < den) (hs : shift ≤ 2*den) (n : Nat) :
    (negativeBinomialTrial draw shift den hd).law (.inl (n+1)) =
      draw.law n * negativeBinomialWeight shift den n := by
  classical
  unfold negativeBinomialTrial
  rw [law_bind,tsum_eq_single n]
  · rw [map,law_bind,tsum_fintype,Fintype.sum_bool]
    simp [law_pure,negativeBinomialAccept_true shift den hd hs n]
  · intro k hk
    rw [map,law_bind,tsum_fintype,Fintype.sum_bool]
    simp [law_pure,Ne.symm hk]

theorem negativeBinomialTrial_zero (draw : Sampler Nat) (shift den : Nat)
    (hd : 0 < den) :
    (negativeBinomialTrial draw shift den hd).law (.inl 0) = 0 := by
  classical
  unfold negativeBinomialTrial
  rw [law_bind]
  calc
    _ = ∑' n : Nat, (0 : ℝ≥0∞) := by
      apply tsum_congr
      intro n
      rw [map,law_bind,tsum_fintype,Fintype.sum_bool]
      simp [law_pure]
    _ = 0 := by simp

theorem negativeBinomialProgress (draw : Sampler Nat) (shift den : Nat)
    (hd : 0 < den)
    (hc : ∀ c n d, draw.run c = some (n,d) → d.view.length < c.view.length) :
    Progress (fun _ : Unit => negativeBinomialTrial draw shift den hd) :=
  by
  intro _ c t d h
  exact bind_left_consumes draw
    (fun n => map (fun b : Bool => (if b then Sum.inl (n+1) else Sum.inr () : Sum Nat Unit))
      (negativeBinomialAccept shift den hd n)) hc c (Sum.inr t) d h

/-- A proposal with positive accepted mass cannot reject with probability one. -/
theorem countProposal_reject_lt_one (p : Sampler (Sum Nat Unit)) (n : Nat)
    (hpos : 0 < p.law (.inl n)) : p.law (.inr ()) < 1 := by
  have hsum := p.subprobability
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable] at hsum
  have hs' : (∑' k : Nat, p.law (.inl k)) + p.law (.inr ()) ≤ 1 := by
    simpa using hsum
  have ha : 0 < ∑' k : Nat, p.law (.inl k) :=
    hpos.trans_le (le_tsum (fun k : Nat => p.law (.inl k)) n)
  by_contra! hr
  have he : p.law (.inr ()) = 1 := le_antisymm (law_le_one _ _) hr
  rw [he] at hs'
  have hf : (∑' k : Nat, p.law (.inl k)) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (le_self_add.trans hs')
  have hh := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hs'
  rw [ENNReal.toReal_add hf (by simp),ENNReal.toReal_one] at hh
  have hap := ENNReal.toReal_pos (ne_of_gt ha) hf
  linarith

theorem negativeBinomialTrial_reject_lt_one (draw : Sampler Nat) (shift den : Nat)
    (hd : 0 < den) (hs : shift ≤ 2*den) (h0 : 0 < draw.law 0) :
    (negativeBinomialTrial draw shift den hd).law (.inr ()) < 1 := by
  apply countProposal_reject_lt_one _ 1
  simpa [negativeBinomialTrial_law draw shift den hd hs 0,negativeBinomialWeight] using h0

def negativeBinomialFrom (draw : Sampler Nat) (shift den : Nat) (hd : 0 < den)
    (hc : ∀ c n d, draw.run c = some (n,d) → d.view.length < c.view.length) : Sampler Nat :=
  retry (negativeBinomialTrial draw shift den hd) (negativeBinomialProgress draw shift den hd hc)

theorem negativeBinomialFrom_normalized (draw : Sampler Nat) (shift den : Nat)
    (hd : 0 < den) (hs : shift ≤ 2*den)
    (hc : ∀ c n d, draw.run c = some (n,d) → d.view.length < c.view.length)
    (hp : draw.Normalized) (h0 : 0 < draw.law 0) :
    (negativeBinomialFrom draw shift den hd hc).Normalized :=
  retry_normalized _ _ (negativeBinomialTrial_normalized draw shift den hd hs hp)
    (negativeBinomialTrial_reject_lt_one draw shift den hd hs h0)

theorem negativeBinomialFrom_law (draw : Sampler Nat) (shift den : Nat)
    (hd : 0 < den) (hs : shift ≤ 2*den)
    (hc : ∀ c n d, draw.run c = some (n,d) → d.view.length < c.view.length)
    (h0 : 0 < draw.law 0) (n : Nat) :
    ((negativeBinomialFrom draw shift den hd hc).law (n+1)).toReal =
      (draw.law n * negativeBinomialWeight shift den n).toReal /
        (1-((negativeBinomialTrial draw shift den hd).law (.inr ())).toReal) := by
  unfold negativeBinomialFrom
  rw [retry_law _ _ (negativeBinomialTrial_reject_lt_one draw shift den hd hs h0),
    negativeBinomialTrial_law draw shift den hd hs n]


/-- Every successful geometric proposal consumes entropy, including the
    zero-failure outcome. -/
theorem geometricExp_consumes (num den : Nat) (hd : 0 < den) (hn : 0 < num) :
    ∀ c k d, (geometricExp num den hd hn).run c = some (k,d) →
      d.view.length < c.view.length := by
  intro c k d h
  exact loop_consumes (geometricBody (expCoin num den hd))
    (geometricProgress _ (expCoin_consumes num den hd hn))
    (fun i c z d h => bind_left_consumes (expCoin num den hd)
      (fun b => pure (if b then Sum.inr (i+1) else Sum.inl i : Sum Nat Nat))
      (expCoin_consumes num den hd hn) c z d h) 0 c k d h

theorem geometricExp_zero_pos (num den : Nat) (hd : 0 < den) (hn : 0 < num) :
    0 < (geometricExp num den hd hn).law 0 := by
  rw [geometricExp_law]
  simp only [pow_zero,mul_one]
  have hsum := expCoin_normalized num den hd
  change (∑' b, (expCoin num den hd).law b) = 1 at hsum
  rw [tsum_fintype,Fintype.sum_bool] at hsum
  have hr := expCoin_lt_one num den hd hn
  rw [ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top (by simp) hr.le) (by
    rwa [add_comm] : (expCoin num den hd).law false + (expCoin num den hd).law true = 1)]
  exact tsub_pos_of_lt hr

/-- The existing block/residue Laplace magnitude has the geometric law
    and avoids work linear in the inverse exponential rate. -/
theorem magnitude_consumes (num den : Nat) (hd : 0 < den) (hn : 0 < num)
    (c : Cursor) (k : Nat) (d : Cursor)
    (h : (laplaceMagnitude den num hd hn).run c = some (k,d)) :
    d.view.length < c.view.length := by
  let w := laplaceBlockWidth den num
  have hw : 0 < w := Nat.succ_pos _
  let p := geometricExp (num*w) den hd (Nat.mul_pos hn hw)
  let q := laplaceResidue w den num hw hd
  exact bind_left_consumes (pair p q) (fun (a,b) => pure (a*w+b.val))
    (fun c z d h => bind_left_consumes p (fun a => q.bind fun b => pure (a,b))
      (geometricExp_consumes _ _ _ _) c z d h) c k d h

private theorem magnitude_zero_pos (num den : Nat) (hd : 0 < den) (hn : 0 < num) :
    0 < (laplaceMagnitude den num hd hn).law 0 := by
  by_contra! h
  have hz : (laplaceMagnitude den num hd hn).law 0 = 0 := le_antisymm h bot_le
  have hzero (k : Nat) : (laplaceMagnitude den num hd hn).law k = 0 := by
    rw [laplaceMagnitude_law,hz,zero_mul]
  have hnorm := laplaceMagnitude_normalized den num hd hn
  change (∑' k,(laplaceMagnitude den num hd hn).law k) = 1 at hnorm
  simp only [hzero,tsum_zero] at hnorm
  exact zero_ne_one hnorm

private theorem magnitude_power (num den : Nat) (hd : 0 < den) (hn : 0 < num) (n : Nat) :
    (laplaceMagnitude den num hd hn).law n =
      (laplaceMagnitude den num hd hn).law 0 *
        (ENNReal.ofReal (Real.exp (-(num : ℝ)/den)))^n := by
  rw [laplaceMagnitude_law,← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
  rw [show -(num : ℝ)*(n : ℝ)/den = (n : ℝ)*(-(num : ℝ)/den) by ring]

/-- When eta is negative, survival to index i has probability
    (i+1+eta)/(i+1). A geometric cutoff exponentially tilts the first
    failure of these Sibuya hazards. -/
def sibuyaSurvival (shift den : Nat) (hd : 0 < den) (i : Nat) : Sampler Bool :=
  bernoulliConsuming (i*den+shift) ((i+1)*den) (Nat.mul_pos (by omega) hd)

theorem sibuyaSurvival_le (shift den i : Nat) (hs : shift ≤ den) :
    i*den+shift ≤ (i+1)*den := by
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem sibuyaSurvival_consumes (shift den : Nat) (hd : 0 < den) :
    ∀ i c b d, (sibuyaSurvival shift den hd i).run c = some (b,d) →
      d.view.length < c.view.length :=
  fun _ => bernoulliConsuming_consumes _ _ _

/-- The Sibuya failure weight and the geometric-envelope acceptance
    weight differ only by the public factor -eta. -/
theorem sibuyaWeight_real (shift den : Nat) (hd : 0 < den) (hs : shift < den) (n : Nat) :
    (firstFailureWeight (sibuyaSurvival shift den hd) 0 n).toReal =
      ((den-shift : Nat) : ℝ)/den*(negativeBinomialWeight shift den n).toReal := by
  let coin := sibuyaSurvival shift den hd
  have hden : (den : ℝ) ≠ 0 := by positivity
  have hprod (n : Nat) : (∏ i ∈ Finset.range n, (coin i).law true).toReal =
      (n+1 : ℝ)*(negativeBinomialWeight shift den n).toReal := by
    induction n with
    | zero => simp [negativeBinomialWeight]
    | succ n ih =>
      rw [Finset.prod_range_succ,ENNReal.toReal_mul,ih,negativeBinomialWeight,ENNReal.toReal_mul]
      dsimp only [coin,sibuyaSurvival]
      rw [bernoulliConsuming_true _ _ _ (sibuyaSurvival_le shift den n hs.le),
        ENNReal.toReal_div,ENNReal.toReal_div]
      simp only [ENNReal.toReal_natCast]
      push_cast
      field_simp; ring
  have hsub : (n+1)*den-(n*den+shift) = den-shift := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  unfold firstFailureWeight
  simp only [Nat.zero_add]
  change ((∏ i ∈ Finset.range n, (coin i).law true)*(coin n).law false).toReal = _
  rw [ENNReal.toReal_mul,hprod]
  dsimp only [coin,sibuyaSurvival]
  rw [bernoulliConsuming_false _ _ _ (sibuyaSurvival_le shift den n hs.le),
    hsub,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  push_cast
  field_simp

/-- Draw the public cutoff before trying the survival coins. Exhausting
    the cutoff rejects; every rejected execution consumes entropy. -/
def sibuyaTrial (draw : Sampler Nat) (shift den : Nat) (hd : 0 < den) :
    Sampler (Sum Nat Unit) :=
  draw.bind fun n => firstFailureFrom (sibuyaSurvival shift den hd)
    (sibuyaSurvival_consumes shift den hd) 0 (n+1)

theorem sibuyaTrial_normalized (draw : Sampler Nat) (shift den : Nat)
    (hd : 0 < den) (hs : shift < den) (hp : draw.Normalized) :
    (sibuyaTrial draw shift den hd).Normalized :=
  normalized_bind _ _ hp fun _ => firstFailure_normalized _ _
    (fun i => bernoulliConsuming_normalized _ _ _ (sibuyaSurvival_le shift den i hs.le)) _ _

theorem sibuyaProgress (draw : Sampler Nat) (shift den : Nat) (hd : 0 < den)
    (hc : ∀ c n d, draw.run c = some (n,d) → d.view.length < c.view.length) :
    Progress (fun _ : Unit => sibuyaTrial draw shift den hd) :=
  fun _ c t d h => bind_left_consumes draw
    (fun n => firstFailureFrom (sibuyaSurvival shift den hd)
      (sibuyaSurvival_consumes shift den hd) 0 (n+1)) hc c (Sum.inr t) d h

theorem sibuyaTrial_zero (draw : Sampler Nat) (shift den : Nat) (hd : 0 < den) :
    (sibuyaTrial draw shift den hd).law (.inl 0) = 0 := by
  unfold sibuyaTrial
  rw [law_bind]
  simp only [firstFailure_below _ _ 0 _ 0 le_rfl,mul_zero,tsum_zero]

/-- A geometric cutoff survives to n with probability q^n. Conditional
    on surviving, the Sibuya failure weight is independent of the cutoff. -/
theorem sibuyaTrial_law (draw : Sampler Nat) (shift den : Nat) (hd : 0 < den)
    (q : ℝ≥0∞) (hp : draw.Normalized)
    (hshift : ∀ n k, draw.law (n+k) = q^n*draw.law k) (n : Nat) :
    (sibuyaTrial draw shift den hd).law (.inl (n+1)) =
      q^n*firstFailureWeight (sibuyaSurvival shift den hd) 0 n := by
  classical
  let w := firstFailureWeight (sibuyaSurvival shift den hd) 0 n
  let f : Nat → ℝ≥0∞ := fun k => draw.law k * (if n < k+1 then w else 0)
  have hs : Function.support f ⊆ Set.range (fun k : Nat => n+k) := by
    intro k hk
    by_cases h : n ≤ k
    · exact ⟨k-n,by change n+(k-n) = k; omega⟩
    · exfalso
      exact hk (by simp [f,h])
  have hi : Function.Injective (fun k : Nat => n+k) := by
    intro a b hab
    change n+a = n+b at hab
    omega
  unfold sibuyaTrial
  rw [law_bind]
  have hpoint (k : Nat) : (firstFailureFrom (sibuyaSurvival shift den hd)
      (sibuyaSurvival_consumes shift den hd) 0 (k+1)).law (.inl (n+1)) =
        if n < k+1 then w else 0 := by
    simpa only [Nat.zero_add,w] using firstFailure_hit (sibuyaSurvival shift den hd)
      (sibuyaSurvival_consumes shift den hd) 0 (k+1) n
  simp_rw [hpoint]
  change (∑' k, f k) = q^n*w
  rw [← hi.tsum_eq hs]
  calc
    _ = ∑' k, (q^n*w)*draw.law k := by
      apply tsum_congr
      intro k
      dsimp only [f]
      rw [ite_eq_left (by omega : n < n+k+1),hshift]
      ac_rfl
    _ = _ := by rw [ENNReal.tsum_mul_left,hp,mul_one]

def tiltedSibuya (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen) : Sampler Nat :=
  retry (sibuyaTrial (laplaceMagnitude rateDen num hr hn) shift shapeDen hs)
    (sibuyaProgress _ _ _ _ (magnitude_consumes num rateDen hr hn))

theorem sibuyaMagnitude_law (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen) (n : Nat) :
    (sibuyaTrial (laplaceMagnitude rateDen num hr hn) shift shapeDen hs).law (.inl (n+1)) =
      (ENNReal.ofReal (Real.exp (-(num : ℝ)/rateDen)))^n *
        firstFailureWeight (sibuyaSurvival shift shapeDen hs) 0 n := by
  apply sibuyaTrial_law _ _ _ _ _ (laplaceMagnitude_normalized _ _ _ _)
  intro j k
  rw [magnitude_power num rateDen hr hn (j+k),magnitude_power num rateDen hr hn k,pow_add]
  ac_rfl

theorem sibuyaMagnitude_reject_lt (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen) (hle : shift < shapeDen) :
    (sibuyaTrial (laplaceMagnitude rateDen num hr hn) shift shapeDen hs).law (.inr ()) < 1 := by
  apply countProposal_reject_lt_one _ 1
  rw [sibuyaMagnitude_law num rateDen shift shapeDen hr hn hs 0,pow_zero,one_mul]
  have h := sibuyaWeight_real shift shapeDen hs hle 0
  rw [negativeBinomialWeight,ENNReal.toReal_one,mul_one] at h
  have hp : 0 < ((shapeDen-shift : Nat) : ℝ)/shapeDen :=
    div_pos (by exact_mod_cast Nat.sub_pos_of_lt hle) (by positivity)
  rw [← h] at hp
  by_contra! hz
  have hz' : firstFailureWeight (sibuyaSurvival shift shapeDen hs) 0 0 = 0 := le_antisymm hz bot_le
  simp [hz'] at hp

theorem tiltedSibuya_normalized (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen) (hle : shift < shapeDen) :
    (tiltedSibuya num rateDen shift shapeDen hr hn hs).Normalized :=
  retry_normalized _ _ (sibuyaTrial_normalized _ _ _ _ hle
    (laplaceMagnitude_normalized _ _ _ _)) (sibuyaMagnitude_reject_lt _ _ _ _ _ _ _ hle)

theorem tiltedSibuya_zero (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen) (hle : shift < shapeDen) :
    (tiltedSibuya num rateDen shift shapeDen hr hn hs).law 0 = 0 := by
  have h := retry_law (sibuyaTrial (laplaceMagnitude rateDen num hr hn) shift shapeDen hs)
    (sibuyaProgress _ _ _ _ (magnitude_consumes num rateDen hr hn))
    (sibuyaMagnitude_reject_lt _ _ _ _ _ _ _ hle) 0
  rw [sibuyaTrial_zero,ENNReal.toReal_zero,zero_div] at h
  have hf : (tiltedSibuya num rateDen shift shapeDen hr hn hs).law 0 ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  change ((tiltedSibuya num rateDen shift shapeDen hr hn hs).law 0).toReal = 0 at h
  rw [← ENNReal.ofReal_toReal hf,h,ENNReal.ofReal_zero]

theorem tiltedSibuya_proportional (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen) (hle : shift < shapeDen) :
    ∃ c : ℝ, ∀ n : Nat, ((tiltedSibuya num rateDen shift shapeDen hr hn hs).law (n+1)).toReal =
      c*((negativeBinomialWeight shift shapeDen n).toReal *
        (Real.exp (-(num : ℝ)/rateDen))^n) := by
  refine ⟨(((shapeDen-shift : Nat) : ℝ)/shapeDen) /
    (1-((sibuyaTrial (laplaceMagnitude rateDen num hr hn) shift shapeDen hs).law (.inr ())).toReal),?_⟩
  intro n
  unfold tiltedSibuya
  rw [retry_law _ _ (sibuyaMagnitude_reject_lt _ _ _ _ _ _ _ hle),
    sibuyaMagnitude_law,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.exp_nonneg _),sibuyaWeight_real _ _ hs hle]
  ring

/-- Public heuristic for choosing the exact envelope. The rate-based
    bit length approximates log2(1/gamma); neither branch relies on the
    accuracy of this decision for its law. -/
def preferSibuya (num rateDen shift shapeDen : Nat) : Bool :=
  decide (shift < shapeDen ∧ shapeDen ≤ (shapeDen-shift)*(rateDen/num).log2)

/-- Positive truncated negative-binomial counts at rational exponential
    rate num/rateDen. The exact shape is shift/shapeDen - 1. -/
def negativeBinomialExp (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen) : Sampler Nat :=
  if preferSibuya num rateDen shift shapeDen then tiltedSibuya num rateDen shift shapeDen hr hn hs
  else negativeBinomialFrom (laplaceMagnitude rateDen num hr hn) shift shapeDen hs
    (magnitude_consumes num rateDen hr hn)

theorem negativeBinomialExp_normalized (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen) (hle : shift ≤ 2*shapeDen) :
    (negativeBinomialExp num rateDen shift shapeDen hr hn hs).Normalized := by
  unfold negativeBinomialExp
  split
  next h =>
    have hh : shift < shapeDen ∧ shapeDen ≤ (shapeDen-shift)*(rateDen/num).log2 := by
      simpa [preferSibuya] using h
    exact tiltedSibuya_normalized _ _ _ _ _ _ _ hh.1
  next =>
    exact negativeBinomialFrom_normalized _ _ _ _ hle _
      (laplaceMagnitude_normalized rateDen num hr hn) (magnitude_zero_pos num rateDen hr hn)

theorem negativeBinomialFrom_zero (draw : Sampler Nat) (shift den : Nat)
    (hd : 0 < den) (hs : shift ≤ 2*den)
    (hc : ∀ c n d, draw.run c = some (n,d) → d.view.length < c.view.length)
    (h0 : 0 < draw.law 0) :
    (negativeBinomialFrom draw shift den hd hc).law 0 = 0 := by
  have h := retry_law (negativeBinomialTrial draw shift den hd)
    (negativeBinomialProgress draw shift den hd hc)
    (negativeBinomialTrial_reject_lt_one draw shift den hd hs h0) 0
  rw [negativeBinomialTrial_zero] at h
  simp only [ENNReal.toReal_zero,zero_div] at h
  have hf : (negativeBinomialFrom draw shift den hd hc).law 0 ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  change ((negativeBinomialFrom draw shift den hd hc).law 0).toReal = 0 at h
  rw [← ENNReal.ofReal_toReal hf,h,ENNReal.ofReal_zero]

theorem negativeBinomialExp_zero (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen) (hle : shift ≤ 2*shapeDen) :
    (negativeBinomialExp num rateDen shift shapeDen hr hn hs).law 0 = 0 := by
  unfold negativeBinomialExp
  split
  next h =>
    have hh : shift < shapeDen ∧ shapeDen ≤ (shapeDen-shift)*(rateDen/num).log2 := by
      simpa [preferSibuya] using h
    exact tiltedSibuya_zero _ _ _ _ _ _ _ hh.1
  next => exact negativeBinomialFrom_zero _ _ _ _ hle _ (magnitude_zero_pos num rateDen hr hn)

/-- Both proposals have the same proportional law, with a common
    normalizer independent of the count. All accounting uses this
    interface, rather than a particular rejection envelope. -/
theorem negativeBinomialExp_proportional (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen) (hle : shift ≤ 2*shapeDen) :
    ∃ c : ℝ, ∀ n : Nat,
      ((negativeBinomialExp num rateDen shift shapeDen hr hn hs).law (n+1)).toReal =
        c*((negativeBinomialWeight shift shapeDen n).toReal*
          (Real.exp (-(num : ℝ)/(rateDen : ℝ)))^n) := by
  unfold negativeBinomialExp
  split
  next h =>
    have hh : shift < shapeDen ∧ shapeDen ≤ (shapeDen-shift)*(rateDen/num).log2 := by
      simpa [preferSibuya] using h
    exact tiltedSibuya_proportional _ _ _ _ _ _ _ hh.1
  next =>
    refine ⟨((laplaceMagnitude rateDen num hr hn).law 0).toReal /
      (1-((negativeBinomialTrial (laplaceMagnitude rateDen num hr hn) shift shapeDen hs).law
        (.inr ())).toReal),?_⟩
    intro n
    rw [negativeBinomialFrom_law _ _ _ _ hle _ (magnitude_zero_pos num rateDen hr hn),
      magnitude_power,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    ring

end OpenDP.Compact.Sampler
