module

public import OpenDP.Samplers.Geometric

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

/-- The proposal is k=n+1, so its acceptance probability is the product
    of the first n factors. Short-circuit at the first failed coin. -/
def negativeBinomialAccept (shift den : Nat) (hd : 0 < den) : Nat → Sampler Bool
  | 0 => pure true
  | n+1 => andThen (negativeBinomialFactor shift den n hd)
      (negativeBinomialAccept shift den hd n)

noncomputable def negativeBinomialWeight (shift den : Nat) : Nat → ℝ≥0∞
  | 0 => 1
  | n+1 => ((n*den+shift : Nat) : ℝ≥0∞)/((n+2)*den : Nat) *
      negativeBinomialWeight shift den n

theorem negativeBinomialAccept_normalized (shift den : Nat) (hd : 0 < den)
    (hs : shift ≤ 2*den) (n : Nat) :
    (negativeBinomialAccept shift den hd n).Normalized := by
  induction n with
  | zero => exact pure_normalized _
  | succ n ih =>
    exact andThen_normalized _ _
      (bernoulliConsuming_normalized _ _ _ (negativeBinomialFactor_le shift den n hs)) ih

theorem negativeBinomialAccept_true (shift den : Nat) (hd : 0 < den)
    (hs : shift ≤ 2*den) (n : Nat) :
    (negativeBinomialAccept shift den hd n).law true = negativeBinomialWeight shift den n := by
  induction n with
  | zero => simp [negativeBinomialAccept,negativeBinomialWeight,law_pure]
  | succ n ih =>
    rw [negativeBinomialAccept,andThen_true,ih,negativeBinomialFactor,
      bernoulliConsuming_true _ _ _ (negativeBinomialFactor_le shift den n hs)]
    rfl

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

/-- Positive truncated negative-binomial counts at rational exponential
    rate num/rateDen. The exact shape is shift/shapeDen - 1. -/
def negativeBinomialExp (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen) : Sampler Nat :=
  negativeBinomialFrom (geometricExp num rateDen hr hn) shift shapeDen hs
    (geometricExp_consumes num rateDen hr hn)

theorem negativeBinomialExp_normalized (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen) (hle : shift ≤ 2*shapeDen) :
    (negativeBinomialExp num rateDen shift shapeDen hr hn hs).Normalized :=
  negativeBinomialFrom_normalized _ _ _ _ hle _
    (geometricExp_normalized num rateDen hr hn) (geometricExp_zero_pos num rateDen hr hn)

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
  negativeBinomialFrom_zero _ _ _ _ hle _ (geometricExp_zero_pos num rateDen hr hn)

/-- The positive masses have a common normalizer independent of the
    proposed count. This exposes the product weights directly for the
    generating-function analysis without enumerating execution traces. -/
theorem negativeBinomialExp_law (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen) (hle : shift ≤ 2*shapeDen)
    (n : Nat) :
    ((negativeBinomialExp num rateDen shift shapeDen hr hn hs).law (n+1)).toReal =
      (((expCoin num rateDen hr).law false *
        (ENNReal.ofReal (Real.exp (-(num : ℝ)/(rateDen : ℝ))))^n) *
        negativeBinomialWeight shift shapeDen n).toReal /
      (1-((negativeBinomialTrial (geometricExp num rateDen hr hn) shift shapeDen hs).law
        (.inr ())).toReal) := by
  unfold negativeBinomialExp
  rw [negativeBinomialFrom_law _ _ _ _ hle _ (geometricExp_zero_pos num rateDen hr hn),
    geometricExp_law]

end OpenDP.Compact.Sampler
