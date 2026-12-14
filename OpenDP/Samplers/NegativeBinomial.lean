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

/-- Check the factors in increasing order, so the least likely factors
    reject first. The remaining count and index are the whole loop state. -/
def acceptCoin (shift den : Nat) (hd : 0 < den) : Nat × Nat → Sampler Bool
  | (_,0) => pure true
  | (i,_+1) => negativeBinomialFactor shift den i hd

def acceptNext : Nat × Nat → Bool → Sum Bool (Nat × Nat)
  | (_,0),_ => .inl true
  | (i,n+1),b => if b then .inr (i+1,n) else .inl false

theorem acceptProgress (shift den : Nat) (hd : 0 < den) :
    Progress (fun s => map (acceptNext s) (acceptCoin shift den hd s)) := by
  intro s c t d h
  obtain ⟨i,n⟩ := s
  cases n with
  | zero =>
    change (map (acceptNext (i,0)) (pure true)).run c = some (.inr t,d) at h
    simp [map,run_bind,acceptNext] at h
  | succ n =>
    exact bind_left_consumes (negativeBinomialFactor shift den i hd)
      (fun b => pure (acceptNext (i,n+1) b))
      (bernoulliConsuming_consumes _ _ _) c (.inr t) d h

def acceptFrom (shift den : Nat) (hd : 0 < den) (i n : Nat) : Sampler Bool :=
  loop (fun s => map (acceptNext s) (acceptCoin shift den hd s))
    (acceptProgress shift den hd) (i,n)

private theorem acceptFrom_zero (shift den : Nat) (hd : 0 < den) (i : Nat) :
    (acceptFrom shift den hd i 0).law = (pure true).law := by
  funext b
  unfold acceptFrom
  rw [loop_map_law,tsum_fintype,Fintype.sum_bool]
  simp [acceptCoin,acceptNext,law_pure]

private theorem acceptFrom_succ (shift den : Nat) (hd : 0 < den) (i n : Nat) :
    (acceptFrom shift den hd i (n+1)).law =
      (andThen (negativeBinomialFactor shift den i hd)
        (acceptFrom shift den hd (i+1) n)).law := by
  funext a
  unfold acceptFrom
  rw [loop_map_law,andThen,law_bind]
  apply tsum_congr
  intro b
  cases b <;> rfl

private theorem acceptFrom_normalized (shift den : Nat) (hd : 0 < den)
    (hs : shift ≤ 2*den) (i n : Nat) : (acceptFrom shift den hd i n).Normalized := by
  induction n generalizing i with
  | zero =>
    change (∑' b,(acceptFrom shift den hd i 0).law b) = 1
    rw [acceptFrom_zero]
    exact pure_normalized _
  | succ n ih =>
    change (∑' b,(acceptFrom shift den hd i (n+1)).law b) = 1
    rw [acceptFrom_succ]
    exact andThen_normalized _ _
      (bernoulliConsuming_normalized _ _ _ (negativeBinomialFactor_le shift den i hs)) (ih (i+1))

private theorem acceptFrom_true (shift den : Nat) (hd : 0 < den) (i n : Nat) :
    (acceptFrom shift den hd i n).law true =
      ∏ j ∈ Finset.range n, (negativeBinomialFactor shift den (i+j) hd).law true := by
  induction n generalizing i with
  | zero => rw [acceptFrom_zero]; simp [law_pure]
  | succ n ih =>
    rw [acceptFrom_succ,andThen_true,ih,Finset.prod_range_succ',Nat.add_zero]
    have h : (∏ j ∈ Finset.range n, (negativeBinomialFactor shift den (i+1+j) hd).law true) =
        ∏ j ∈ Finset.range n, (negativeBinomialFactor shift den (i+(j+1)) hd).law true := by
      apply Finset.prod_congr rfl
      intro j _
      rw [show i+1+j = i+(j+1) by omega]
    rw [h]
    ac_rfl

def negativeBinomialAccept (shift den : Nat) (hd : 0 < den) (n : Nat) : Sampler Bool :=
  acceptFrom shift den hd 0 n

noncomputable def negativeBinomialWeight (shift den : Nat) : Nat → ℝ≥0∞
  | 0 => 1
  | n+1 => ((n*den+shift : Nat) : ℝ≥0∞)/((n+2)*den : Nat) *
      negativeBinomialWeight shift den n

theorem negativeBinomialAccept_normalized (shift den : Nat) (hd : 0 < den)
    (hs : shift ≤ 2*den) (n : Nat) :
    (negativeBinomialAccept shift den hd n).Normalized :=
  acceptFrom_normalized shift den hd hs 0 n

theorem negativeBinomialAccept_true (shift den : Nat) (hd : 0 < den)
    (hs : shift ≤ 2*den) (n : Nat) :
    (negativeBinomialAccept shift den hd n).law true = negativeBinomialWeight shift den n := by
  rw [negativeBinomialAccept,acceptFrom_true]
  simp only [Nat.zero_add]
  induction n with
  | zero => simp [negativeBinomialWeight]
  | succ n ih =>
    rw [Finset.prod_range_succ_comm,ih,negativeBinomialWeight,negativeBinomialFactor,
      bernoulliConsuming_true _ _ _ (negativeBinomialFactor_le shift den n hs)]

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

/-- The smallest count is accepted unconditionally. Its positive mass
    supplies almost-sure termination of the rejection loop. -/
theorem negativeBinomialTrial_reject_lt_one (draw : Sampler Nat) (shift den : Nat)
    (hd : 0 < den) (hs : shift ≤ 2*den) (h0 : 0 < draw.law 0) :
    (negativeBinomialTrial draw shift den hd).law (.inr ()) < 1 := by
  let p := negativeBinomialTrial draw shift den hd
  have hsum := p.subprobability
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable] at hsum
  have hs' : (∑' k : Nat, p.law (.inl k)) + p.law (.inr ()) ≤ 1 := by
    simpa using hsum
  have ha : 0 < ∑' k : Nat, p.law (.inl k) := by
    apply lt_of_lt_of_le h0
    have h := le_tsum (fun k : Nat => p.law (.inl k)) 1
    rwa [show p.law (.inl 1) = draw.law 0 by
      simpa [p,negativeBinomialWeight] using negativeBinomialTrial_law draw shift den hd hs 0] at h
  by_contra! hr
  have hle : p.law (.inr ()) ≤ 1 := law_le_one _ _
  have he : p.law (.inr ()) = 1 := le_antisymm hle hr
  rw [he] at hs'
  have hf : (∑' k : Nat, p.law (.inl k)) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (le_self_add.trans hs')
  have hh := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hs'
  rw [ENNReal.toReal_add hf (by simp),ENNReal.toReal_one] at hh
  have hap := ENNReal.toReal_pos (ne_of_gt ha) hf
  linarith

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

/-- Positive truncated negative-binomial counts at rational exponential
    rate num/rateDen. The exact shape is shift/shapeDen - 1. -/
def negativeBinomialExp (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen) : Sampler Nat :=
  negativeBinomialFrom (laplaceMagnitude rateDen num hr hn) shift shapeDen hs
    (magnitude_consumes num rateDen hr hn)

theorem negativeBinomialExp_normalized (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen) (hle : shift ≤ 2*shapeDen) :
    (negativeBinomialExp num rateDen shift shapeDen hr hn hs).Normalized :=
  negativeBinomialFrom_normalized _ _ _ _ hle _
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
    (negativeBinomialExp num rateDen shift shapeDen hr hn hs).law 0 = 0 :=
  negativeBinomialFrom_zero _ _ _ _ hle _ (magnitude_zero_pos num rateDen hr hn)

/-- The positive masses have a common normalizer independent of the
    proposed count. This exposes the product weights directly for the
    generating-function analysis without enumerating execution traces. -/
theorem negativeBinomialExp_law (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen) (hle : shift ≤ 2*shapeDen)
    (n : Nat) :
    ((negativeBinomialExp num rateDen shift shapeDen hr hn hs).law (n+1)).toReal =
      (((laplaceMagnitude rateDen num hr hn).law 0 *
        (ENNReal.ofReal (Real.exp (-(num : ℝ)/(rateDen : ℝ))))^n) *
        negativeBinomialWeight shift shapeDen n).toReal /
      (1-((negativeBinomialTrial (laplaceMagnitude rateDen num hr hn) shift shapeDen hs).law
        (.inr ())).toReal) := by
  unfold negativeBinomialExp
  rw [negativeBinomialFrom_law _ _ _ _ hle _ (magnitude_zero_pos num rateDen hr hn),
    magnitude_power]

end OpenDP.Compact.Sampler
