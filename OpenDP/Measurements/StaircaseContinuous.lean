module

public import OpenDP.Measurements.Vector
public import OpenDP.Samplers.StaircaseRadius
public import Mathlib.Data.Rat.Floor

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

def continuousStaircaseGroups (delta rd : Nat) (d : Rat) : Nat :=
  (d*rd/delta).ceil.toNat

theorem continuousStaircaseGroups_covers (delta rd : Nat) (d : Rat)
    (hd : 0 < delta) (hrd : 0 < rd) (h : 0 ≤ d) :
    d ≤ (delta : Rat)*continuousStaircaseGroups delta rd d/rd := by
  unfold continuousStaircaseGroups
  let q := d*rd/delta
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hc : q ≤ (q.ceil : Rat) := Rat.le_ceil
  have hi : 0 ≤ q.ceil := by
    have hc' := hq.trans hc
    exact_mod_cast hc'
  have hn : ((q.ceil.toNat : Nat) : Rat) = (q.ceil : Rat) := by
    exact_mod_cast Int.toNat_of_nonneg hi
  change d ≤ (delta : Rat)*(q.ceil.toNat : Rat)/rd
  rw [hn]
  have hd' : 0 < (delta : Rat) := by positivity
  have hr' : 0 < (rd : Rat) := by positivity
  dsimp [q] at hc
  apply (le_div_iff₀ hr').2
  have hc' := (div_le_iff₀ hd').1 hc
  linarith

def continuousStaircaseMap [ExactRatCast Q] (delta rd en ed : Nat) (d : Q) :
    PrivacyGuarantee :=
  match ExactRatCast.toRat? d with
  | none => .symmetric {}
  | some q => .pureDP (Numerics.roundUp
      ((en : Rat)*(continuousStaircaseGroups delta rd q : Rat)/ed))

/-- Exact rational radius of the k-th norm ball. Parameters r and delta share
    a positive denominator rd; r is strictly positive. -/
def continuousStaircaseRadius (delta r rd k : Nat) : Rat :=
  ((r+delta*k : Nat) : Rat)/rd

theorem continuousStaircaseRadius_pos (delta r rd k : Nat) (hr : 0 < r) (hrd : 0 < rd) :
    0 < continuousStaircaseRadius delta r rd k := by
  unfold continuousStaircaseRadius
  positivity

theorem continuousStaircaseRadius_shift (delta r rd k g : Nat) :
    continuousStaircaseRadius delta r rd (k+g) =
      continuousStaircaseRadius delta r rd k + (delta : Rat)*g/rd := by
  unfold continuousStaircaseRadius
  push_cast
  ring

/-- The radial mixture argument requires only a conditional ball-law
    comparison. The norm and the representation of rounded outputs are irrelevant. -/
theorem continuousStaircaseMixture_point (delta r rd en ed n g : Nat)
    (hd : 0 < delta) (hr : 0 < r) (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed)
    (left right : Rat → Sampler B) (z : B)
    (bound : ∀ k : Nat,
      (left (continuousStaircaseRadius delta r rd k)).law z ≤
        (ENNReal.ofReal ((continuousStaircaseRadius delta r rd (k+g) : ℝ) /
          (continuousStaircaseRadius delta r rd k : ℝ)))^n *
          (right (continuousStaircaseRadius delta r rd (k+g))).law z) :
    ((Sampler.radiusIndex n ((n+1)*r) ((n+1)*delta) en ed (by positivity) he hed).bind
      (left ∘ continuousStaircaseRadius delta r rd)).law z ≤
      ENNReal.ofReal (Real.exp ((en : ℝ)*g/ed)) *
      ((Sampler.radiusIndex n ((n+1)*r) ((n+1)*delta) en ed (by positivity) he hed).bind
        (right ∘ continuousStaircaseRadius delta r rd)).law z := by
  let p := Sampler.radiusIndex n ((n+1)*r) ((n+1)*delta) en ed (by positivity) he hed
  let R := continuousStaircaseRadius delta r rd
  let E := ENNReal.ofReal (Real.exp ((en : ℝ)*g/ed))
  obtain ⟨a,ha⟩ := Sampler.radiusIndex_law n ((n+1)*r) ((n+1)*delta) en ed
    (by positivity) (by positivity) he hed
  have hp (k : Nat) : p.law k =
      a*(ENNReal.ofReal ((R k : Rat) : ℝ))^n *
      (ENNReal.ofReal ((n+1 : Nat) : ℝ) * ENNReal.ofReal (rd : ℝ))^n *
      ENNReal.ofReal (Real.exp (-(en : ℝ)*(k : ℝ)/ed)) := by
    dsimp [p]
    rw [ha]
    have hw : (((n+1)*r+(n+1)*delta*k : Nat) : ℝ≥0∞) =
        ENNReal.ofReal ((R k : Rat) : ℝ) *
        (ENNReal.ofReal ((n+1 : Nat) : ℝ) * ENNReal.ofReal (rd : ℝ)) := by
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by
        exact_mod_cast (continuousStaircaseRadius_pos delta r rd k hr hrd).le),
        ← ENNReal.ofReal_natCast]
      congr 1
      dsimp [R,continuousStaircaseRadius]
      push_cast
      have hrd' : (rd : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hw,mul_pow]
    ac_rfl
  have hweight (k : Nat) :
      p.law k * (ENNReal.ofReal ((R (k+g) : ℝ)/(R k : ℝ)))^n =
        E*p.law (k+g) := by
    have hR := continuousStaircaseRadius_pos delta r rd k hr hrd
    have hR' : 0 < (R k : ℝ) := by exact_mod_cast hR
    have hmul : ENNReal.ofReal (R k : ℝ) *
        ENNReal.ofReal ((R (k+g) : ℝ)/(R k : ℝ)) =
          ENNReal.ofReal (R (k+g) : ℝ) := by
      rw [← ENNReal.ofReal_mul hR'.le]
      congr 1
      field_simp
    have hexp : E * ENNReal.ofReal (Real.exp (-(en : ℝ)*((k+g : Nat) : ℝ)/ed)) =
        ENNReal.ofReal (Real.exp (-(en : ℝ)*(k : ℝ)/ed)) := by
      dsimp [E]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      congr 2
      push_cast
      ring
    rw [hp k,hp (k+g)]
    calc
      _ = a*(ENNReal.ofReal (R k : ℝ) *
          ENNReal.ofReal ((R (k+g) : ℝ)/(R k : ℝ)))^n *
          (ENNReal.ofReal ((n+1 : Nat) : ℝ)*ENNReal.ofReal (rd : ℝ))^n *
          ENNReal.ofReal (Real.exp (-(en : ℝ)*(k : ℝ)/ed)) := by
        simp only [mul_pow]
        ac_rfl
      _ = _ := by rw [hmul,← hexp]; ac_rfl
  change (p.bind fun k => left (R k)).law z ≤
    E*(p.bind fun k => right (R k)).law z
  rw [Sampler.law_bind,Sampler.law_bind]
  rw [← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' k, E*(p.law (k+g) * (right (R (k+g))).law z) := by
      apply tsum_le_tsum
      intro k
      calc
        _ ≤ p.law k * ((ENNReal.ofReal ((R (k+g) : ℝ)/(R k : ℝ)))^n *
            (right (R (k+g))).law z) :=
          mul_le_mul' le_rfl (bound k)
        _ = _ := by rw [← mul_assoc,hweight,mul_assoc]
    _ ≤ _ := by
      let f := fun k : Nat => E*(p.law k * (right (R k)).law z)
      change (∑' k, f (k+g)) ≤ ∑' k, f k
      have ht (j : Nat) : (∑' k, f (k+j)) ≤ ∑' k, f k := by
        induction j with
        | zero => simp
        | succ j ih =>
          calc
            _ = ∑' k, f ((k+1)+j) := by
              apply tsum_congr
              intro k
              congr 1
              omega
            _ ≤ ∑' k, f (k+j) := by
              have hsplit : (∑' k : Nat, f (k+j)) = f (0+j) + ∑' k : Nat, f ((k+1)+j) :=
                tsum_eq_zero_add' CompleteLattice.summable
              rw [hsplit]
              exact le_add_self
            _ ≤ _ := ih
      exact ht g

end OpenDP
