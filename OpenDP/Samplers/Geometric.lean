module

public import OpenDP.Samplers.CKS20
public meta import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open scoped ENNReal Topology

namespace OpenDP.Compact.Sampler

set_option warningAsError true

/-- Count successes before the first failure of a public, independent coin.
    The loop needs only the consuming property, not the coin's specific law. -/
abbrev geometricBody (p : Sampler Bool) (k : Nat) : Sampler (Sum Nat Nat) :=
  map (fun b => if b then .inr (k+1) else .inl k) p

theorem geometricProgress (p : Sampler Bool)
    (hp : ∀ c b d, p.run c = some (b,d) → d.view.length < c.view.length) :
    Progress (geometricBody p) :=
  fun k c t d h => bind_left_consumes p
    (fun b => pure (if b then Sum.inr (k+1) else Sum.inl k : Sum Nat Nat)) hp c (.inr t) d
    h

def geometricFrom (p : Sampler Bool)
    (hp : ∀ c b d, p.run c = some (b,d) → d.view.length < c.view.length)
    (k : Nat) : Sampler Nat :=
  loop (geometricBody p) (geometricProgress p hp) k

theorem geometricFrom_step (p : Sampler Bool)
    (hp : ∀ c b d, p.run c = some (b,d) → d.view.length < c.view.length)
    (k n : Nat) :
    (geometricFrom p hp k).law n =
      (if n = k then p.law false else 0) + p.law true * (geometricFrom p hp (k+1)).law n := by
  have he := loop_map_law (fun _ : Nat => p)
    (fun (k : Nat) (b : Bool) => (if b then Sum.inr (k+1) else Sum.inl k : Sum Nat Nat))
    (geometricProgress p hp) k n
  change (geometricFrom p hp k).law n = _ at he
  rw [tsum_fintype,Fintype.sum_bool] at he
  by_cases h : n = k <;> simpa [law_pure,h,add_comm,geometricFrom] using he

theorem geometricFrom_below (p : Sampler Bool)
    (hp : ∀ c b d, p.run c = some (b,d) → d.view.length < c.view.length)
    (hr : p.law true < 1) (k n : Nat) (hn : n < k) :
    (geometricFrom p hp k).law n = 0 := by
  have hb (j k : Nat) (hk : n < k) :
      (geometricFrom p hp k).law n ≤ (p.law true)^j := by
    induction j generalizing k with
    | zero => simpa using law_le_one (geometricFrom p hp k) n
    | succ j ih =>
      rw [geometricFrom_step,ite_eq_right (Nat.ne_of_lt hk),zero_add,pow_succ']
      exact mul_le_mul' le_rfl (ih (k+1) (by omega))
  have hzero : (geometricFrom p hp k).law n ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr) (fun j => hb j k hn)
  exact le_antisymm hzero bot_le

theorem geometricFrom_law (p : Sampler Bool)
    (hp : ∀ c b d, p.run c = some (b,d) → d.view.length < c.view.length)
    (hr : p.law true < 1) (k n : Nat) :
    (geometricFrom p hp k).law (k+n) = p.law false * (p.law true)^n := by
  induction n generalizing k with
  | zero =>
    rw [Nat.add_zero,geometricFrom_step,geometricFrom_below p hp hr (k+1) k (by omega)]
    simp
  | succ n ih =>
    rw [geometricFrom_step,ite_eq_right (by omega : k+(n+1) ≠ k),zero_add,
      show k+(n+1) = k+1+n by omega,ih,pow_succ']
    ac_rfl

def geometric (p : Sampler Bool)
    (hp : ∀ c b d, p.run c = some (b,d) → d.view.length < c.view.length) : Sampler Nat :=
  geometricFrom p hp 0

theorem geometric_law (p : Sampler Bool)
    (hp : ∀ c b d, p.run c = some (b,d) → d.view.length < c.view.length)
    (hr : p.law true < 1) (n : Nat) :
    (geometric p hp).law n = p.law false * (p.law true)^n := by
  simpa [geometric] using geometricFrom_law p hp hr 0 n

theorem geometric_normalized (p : Sampler Bool)
    (hp : ∀ c b d, p.run c = some (b,d) → d.view.length < c.view.length)
    (hn : p.Normalized) (hr : p.law true < 1) : (geometric p hp).Normalized := by
  have hsum : p.law true + p.law false = 1 := by
    change (∑' b, p.law b) = 1 at hn
    rwa [tsum_fintype,Fintype.sum_bool] at hn
  have hf : p.law false = 1 - p.law true :=
    ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top (by simp) hr.le) (by rwa [add_comm])
  change (∑' n, (geometric p hp).law n) = 1
  simp only [geometric_law p hp hr,ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  rw [hf]
  exact ENNReal.mul_inv_cancel (ne_of_gt (tsub_pos_of_lt hr)) (ENNReal.sub_ne_top (by simp))

/-- A geometric distribution with success probability exp(-num/den). -/
def geometricExp (num den : Nat) (hd : 0 < den) (hn : 0 < num) : Sampler Nat :=
  geometric (expCoin num den hd) (expCoin_consumes num den hd hn)

theorem geometricExp_refillBound (num den : Nat) (hd : 0 < den) (hn : 0 < num) :
    (geometricExp num den hd hn).RefillBound 4096 :=
  RefillBound.loop (fun _ => (expCoin_refillBound num den hd).map _)
    (geometricProgress _ (expCoin_consumes num den hd hn)) 0

theorem expCoin_lt_one (num den : Nat) (hd : 0 < den) (hn : 0 < num) :
    (expCoin num den hd).law true < 1 := by
  rw [expCoin_true,← ENNReal.ofReal_one]
  apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr
  rw [← Real.exp_zero]
  apply Real.exp_lt_exp.mpr
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hn)) (by positivity)

theorem geometricExp_normalized (num den : Nat) (hd : 0 < den) (hn : 0 < num) :
    (geometricExp num den hd hn).Normalized :=
  geometric_normalized _ _ (expCoin_normalized _ _ _) (expCoin_lt_one _ _ hd hn)

theorem geometricExp_law (num den : Nat) (hd : 0 < den) (hn : 0 < num) (k : Nat) :
    (geometricExp num den hd hn).law k =
      (expCoin num den hd).law false *
        (ENNReal.ofReal (Real.exp (-(num : ℝ)/(den : ℝ))))^k := by
  unfold geometricExp
  rw [geometric_law _ _ (expCoin_lt_one _ _ hd hn),expCoin_true]

end OpenDP.Compact.Sampler
