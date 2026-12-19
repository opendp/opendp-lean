module

public import OpenDP.Samplers
public meta import Mathlib.Logic.Equiv.Fin.Basic
public meta import Mathlib.Data.Fintype.Fin
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.FieldSimp
public meta import Mathlib.Tactic.NormNum

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP.Compact.Sampler

open OpenDP.Sampling (Byte)

/-- Append a uniform byte to the least significant end of the prefix.
    The executable implementation uses only natural-number arithmetic. -/
def appendByte (p : Fin n × Byte) : Fin (n * 256) :=
  ⟨p.2.val + 256 * p.1.val, by
    have h := Nat.mul_le_mul_left 256 (Nat.succ_le_of_lt p.1.isLt)
    rw [Nat.mul_succ] at h
    omega⟩

/-- Use core natural arithmetic, not the proof-only Mathlib power instance. -/
@[reducible] def blockSize : Nat → Nat
  | 0 => 1
  | k+1 => blockSize k * 256

theorem blockSize_eq_pow (k : Nat) : blockSize k = 256 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [blockSize, pow_succ, ih]

/-- Exactly k independent bytes, interpreted in big-endian order. -/
def uniformBlock : (k : Nat) → Sampler (Fin (blockSize k))
  | 0 => pure ⟨0, by decide⟩
  | k+1 => map appendByte (pair (uniformBlock k) byte)

/-- A wide block is consumed byte by byte by the native driver. Its
    logical width does not increase the maximum size of a single refill. -/
theorem uniformBlock_refillBound (k : Nat) : (uniformBlock k).RefillBound 4096 := by
  induction k with
  | zero => exact pure_refillBound _ _
  | succ k ih => exact (ih.pair byte_refillBound).map appendByte

theorem uniformBlock_law (k : Nat) (a : Fin (blockSize k)) :
    (uniformBlock k).law a = (↑(blockSize k : Nat) : ℝ≥0∞)⁻¹ := by
  induction k with
  | zero =>
    have he : a = (0 : Fin 1) := by
      apply Fin.ext
      change a.val = 0
      have hv : a.val < 1 := a.isLt
      omega
    subst a
    simp [uniformBlock, law_pure]
  | succ k ih =>
    change (map appendByte (pair (uniformBlock k) byte)).law a = (↑(blockSize k * 256 : Nat) : ℝ≥0∞)⁻¹
    have hfun : (appendByte : Fin (blockSize k) × Byte → Fin (blockSize k * 256)) =
        (finProdFinEquiv : Fin (blockSize k) × Fin 256 ≃ Fin (blockSize k * 256)) := by
      funext p
      apply Fin.ext
      rfl
    rw [hfun, map_equiv_law, pair_law, ih, law_byte, Nat.cast_mul, one_div]
    rw [ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inr (by norm_num))]
    norm_num

theorem uniformBlock_normalized (k : Nat) : (uniformBlock k).Normalized := by
  induction k with
  | zero => exact pure_normalized _
  | succ k ih =>
    apply map_normalized
    apply pair_normalized _ _ ih
    change (∑' b : Byte, byte.law b) = 1
    simp only [law_byte, tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- The last byte is consumed on every successful nonempty block. -/
theorem uniformBlock_progress (k : Nat) (c d : Cursor)
    (a : Fin (blockSize (k+1))) (h : (uniformBlock (k+1)).run c = some (a,d)) :
    d.view.length < c.view.length := by
  rw [uniformBlock] at h
  unfold map pair at h
  simp only [run_bind,run_pure,run_byte] at h
  cases hb : (uniformBlock k).run c with
  | none => simp [hb] at h
  | some r =>
    obtain ⟨b,e⟩ := r
    obtain ⟨used,hu,_⟩ := (uniformBlock k).causal c b e hb
    have hlen : e.view.length ≤ c.view.length := by simp [hu]
    cases hz : e.read with
    | none => simp [hb,hz] at h
    | some r =>
      obtain ⟨z,f⟩ := r
      have hd : f = d := by
        exact (show appendByte (b,z) = a ∧ f = d from by simpa [hb,hz] using h).2
      subst d
      exact (Cursor.read_progress hz).trans_le hlen

/-- A threshold test on a uniform finite range. This is also the fixed-width
    Bernoulli used by randomized response (one eight-byte block, no retries). -/
def threshold (num : Nat) (p : Sampler (Fin den)) : Sampler Bool :=
  map (fun x : Fin den => decide (x.val < num)) p

theorem threshold_true (num den : Nat) (p : Sampler (Fin den))
    (hnum : num ≤ den) (hp : ∀ a, p.law a = (den : ℝ≥0∞)⁻¹) :
    (threshold num p).law true = (num : ℝ≥0∞) / (den : ℝ≥0∞) := by
  unfold threshold map
  rw [law_bind]
  have h (x : Fin den) :
      (pure (decide (x.val < num))).law true = if x.val < num then 1 else 0 := by
    by_cases hx : x.val < num <;> simp [law_pure,hx]
  simp only [hp, h, tsum_fintype, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
    Fin.card_filter_val_lt, Nat.min_eq_right hnum, div_eq_mul_inv]

theorem threshold_false (num den : Nat) (p : Sampler (Fin den))
    (hden : 0 < den) (hnum : num ≤ den) (hp : ∀ a, p.law a = (den : ℝ≥0∞)⁻¹)
    (hnorm : p.Normalized) :
    (threshold num p).law false = ((den-num : Nat) : ℝ≥0∞) / (den : ℝ≥0∞) := by
  let q := threshold num p
  have ht : q.law true ≠ ∞ := ne_top_of_le_ne_top (by simp) (law_le_one q true)
  have hf : q.law false ≠ ∞ := ne_top_of_le_ne_top (by simp) (law_le_one q false)
  have hn : q.law true + q.law false = 1 := by
    have h := map_normalized (fun x : Fin den => decide (x.val < num)) p hnorm
    change (∑' b, q.law b) = 1 at h
    simpa [tsum_fintype, Fintype.sum_bool, add_comm] using h
  have he := congrArg ENNReal.toReal hn
  rw [ENNReal.toReal_add ht hf, ENNReal.toReal_one] at he
  change ((threshold num p).law true).toReal + (q.law false).toReal = 1 at he
  rw [threshold_true num den p hnum hp, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast] at he
  have hd : (den : ℝ) ≠ 0 := by positivity
  have hreal : (q.law false).toReal =
      (((den-num : Nat) : ℝ≥0∞) / (den : ℝ≥0∞)).toReal := by
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_sub hnum]
    apply (eq_div_iff hd).2
    have hm := congrArg (fun z : ℝ => z * (den : ℝ)) he
    field_simp at hm
    nlinarith
  have hg : ((den-num : Nat) : ℝ≥0∞) / (den : ℝ≥0∞) ≠ ∞ := by
    simp [ENNReal.div_eq_top, Nat.ne_of_gt hden]
  change q.law false = _
  rw [← ENNReal.ofReal_toReal hf, hreal, ENNReal.ofReal_toReal hg]

abbrev bernoulliGrid : Nat := blockSize 8

/-- A threshold in [0,2^64], including both endpoints, consumes exactly
    eight bytes. Nat represents the full threshold 2^64 without overflow. -/
def bernoulli64 (num : Nat) : Sampler Bool := threshold num (uniformBlock 8)

theorem bernoulli64_normalized (num : Nat) : (bernoulli64 num).Normalized :=
  map_normalized (fun x : Fin bernoulliGrid => decide (x.val < num)) _ (uniformBlock_normalized 8)

theorem bernoulli64_true (num : Nat) (hnum : num ≤ bernoulliGrid) :
    (bernoulli64 num).law true = (num : ℝ≥0∞) / (bernoulliGrid : ℝ≥0∞) :=
  threshold_true _ _ _ hnum (uniformBlock_law 8)

theorem bernoulli64_false (num : Nat) (hnum : num ≤ bernoulliGrid) :
    (bernoulli64 num).law false =
      ((bernoulliGrid-num : Nat) : ℝ≥0∞) / (bernoulliGrid : ℝ≥0∞) :=
  threshold_false _ _ _ (by decide) hnum (uniformBlock_law 8) (uniformBlock_normalized 8)

end OpenDP.Compact.Sampler
