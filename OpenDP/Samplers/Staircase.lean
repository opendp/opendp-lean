module

public import OpenDP.Core
public import OpenDP.Samplers.Laplace
public import OpenDP.Samplers.Bulk
public meta import Mathlib.Tactic.Ring
public meta import Mathlib.Tactic.FieldSimp

@[expose] public section

open scoped ENNReal

namespace OpenDP.Compact.Sampler

set_option warningAsError true

/-- For integer radii, the first step is [0,r), with r in [1,delta].
    All subsequent steps have width delta. -/
def staircaseLevel (delta r radius : Nat) : Nat :=
  (radius + (delta-r)) / delta

/-- The rejection exponent is bounded by delta-1, independently of
    dimension. Width one requires no rejection. -/
def staircaseResidual (delta r radius : Nat) : Nat :=
  delta - 1 - (radius + (delta-r)) % delta

theorem staircaseResidual_le (delta r radius : Nat) :
    staircaseResidual delta r radius ≤ delta :=
  (Nat.sub_le _ _).trans (Nat.sub_le _ _)

theorem staircaseResidual_identity (delta r radius : Nat) (hd : 0 < delta)
    (hr : r ≤ delta) :
    radius + staircaseResidual delta r radius + 1 = delta * staircaseLevel delta r radius + r := by
  unfold staircaseResidual staircaseLevel
  have h := Nat.div_add_mod (radius + (delta-r)) delta
  have hm := Nat.mod_lt (radius + (delta-r)) hd
  omega

/-- A shift by at most k staircase widths changes the level by at most k. -/
theorem staircaseLevel_bound (delta r u v k : Nat) (hd : 0 < delta)
    (h : u ≤ v + delta*k) :
    staircaseLevel delta r u ≤ staircaseLevel delta r v + k := by
  unfold staircaseLevel
  calc
    _ ≤ ((v + (delta-r)) + delta*k) / delta :=
      Nat.div_le_div_right (by omega)
    _ = _ := Nat.add_mul_div_left _ _ hd

/-- Reweight a proposal by a nonnegative rational exponential cost.
    Rejected draws have strictly positive cost and consume entropy. -/
def expTiltProposal (p : Sampler A) (num : A → Nat) (den : Nat)
    (hd : 0 < den) : Sampler (Sum A Unit) :=
  p.bind fun a => map (fun b => if b then Sum.inl a else Sum.inr ())
    (expCoin (num a) den hd)

theorem expTiltProposal_progress (p : Sampler A) (num : A → Nat) (den : Nat)
    (hd : 0 < den) :
    Progress (fun _ : Unit => expTiltProposal p num den hd) := by
  intro _ c t d h
  change (p.bind fun a => map (fun b => if b then Sum.inl a else Sum.inr ())
    (expCoin (num a) den hd)).run c = some (.inr t,d) at h
  rw [run_bind] at h
  cases hp : p.run c with
  | none => simp [hp] at h
  | some q =>
    obtain ⟨a,e⟩ := q
    have he : (map (fun b => if b then Sum.inl a else Sum.inr ())
        (expCoin (num a) den hd)).run e = some (Sum.inr t,d) := by
      simpa [hp] using h
    have hpos : 0 < num a := by
      by_contra! hn
      have hz : num a = 0 := by omega
      simp [hz,map,run_bind,expCoin,repeatCoin,expUnit,run_pure] at he
    have hc := bind_left_consumes (expCoin (num a) den hd)
      (fun b => pure (if b then Sum.inl a else Sum.inr () : Sum A Unit))
      (expCoin_consumes _ _ hd hpos) e (.inr t) d
      (by simpa only [map] using he)
    obtain ⟨used,hu,_⟩ := p.causal c a e hp
    have hle : e.view.length ≤ c.view.length := by rw [hu,List.length_append]; omega
    exact hc.trans_le hle

theorem expTiltProposal_normalized (p : Sampler A) (num : A → Nat) (den : Nat)
    (hd : 0 < den) (hp : p.Normalized) :
    (expTiltProposal p num den hd).Normalized :=
  normalized_bind _ _ hp fun _ => map_normalized _ _ (expCoin_normalized _ _ _)

theorem expTiltProposal_accept (p : Sampler A) (num : A → Nat) (den : Nat)
    (hd : 0 < den) (a : A) :
    (expTiltProposal p num den hd).law (.inl a) =
      p.law a * ENNReal.ofReal (Real.exp (-(num a : ℝ)/den)) := by
  classical
  unfold expTiltProposal
  rw [law_bind,tsum_eq_single a]
  · congr 1
    unfold map
    rw [law_bind,tsum_fintype,Fintype.sum_bool]
    simp [law_pure,expCoin_true]
  · intro b hb
    unfold map
    rw [law_bind,tsum_fintype,Fintype.sum_bool]
    simp [law_pure,Ne.symm hb]

theorem expTiltProposal_reject_lt (p : Sampler A) (num : A → Nat) (den : Nat)
    (hd : 0 < den) (hp : p.Normalized) :
    (expTiltProposal p num den hd).law (.inr ()) < 1 := by
  obtain ⟨a,ha⟩ : ∃ a, 0 < p.law a := by
    by_contra! h
    have hz (a : A) : p.law a = 0 := le_antisymm (h a) bot_le
    change (∑' a, p.law a) = 1 at hp
    simp [hz] at hp
  let q := expTiltProposal p num den hd
  have ha' : 0 < q.law (.inl a) := by
    rw [expTiltProposal_accept]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (ne_of_gt ha)
      (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))))
  have hs := expTiltProposal_normalized p num den hd hp
  change (∑' z, q.law z) = 1 at hs
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable] at hs
  have hb : q.law (.inl a) + q.law (.inr ()) ≤ 1 := by
    calc
      _ ≤ (∑' z : A, q.law (.inl z)) + (∑' u : Unit, q.law (.inr u)) :=
        add_le_add (le_tsum _ a) (le_tsum _ ())
      _ = 1 := hs
  have hf (z : Sum A Unit) : q.law z ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  have hreal := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hb
  rw [ENNReal.toReal_add (hf _) (hf _),ENNReal.toReal_one] at hreal
  have hap := ENNReal.toReal_pos (ne_of_gt ha') (hf _)
  apply (ENNReal.toReal_lt_toReal (hf _) (by simp)).1
  simp only [ENNReal.toReal_one]
  linarith

def expTilt (p : Sampler A) (num : A → Nat) (den : Nat)
    (hd : 0 < den) : Sampler A :=
  retry (expTiltProposal p num den hd) (expTiltProposal_progress p num den hd)

theorem expTilt_normalized (p : Sampler A) (num : A → Nat) (den : Nat)
    (hd : 0 < den) (hp : p.Normalized) :
    (expTilt p num den hd).Normalized :=
  retry_normalized _ _ (expTiltProposal_normalized p num den hd hp)
    (expTiltProposal_reject_lt p num den hd hp)

/-- Exact accepted law with a common, input-independent normalization. -/
theorem expTilt_law (p : Sampler A) (num : A → Nat) (den : Nat)
    (hd : 0 < den) (hp : p.Normalized) (a : A) :
    ((expTilt p num den hd).law a).toReal =
      (p.law a).toReal * Real.exp (-(num a : ℝ)/den) /
        (1 - ((expTiltProposal p num den hd).law (.inr ())).toReal) := by
  unfold expTilt
  rw [retry_law _ _ (expTiltProposal_reject_lt p num den hd hp),
    expTiltProposal_accept,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- The accepted law expressed directly in nonnegative extended reals,
    for integration against conditional densities. -/
theorem expTilt_law_ennreal (p : Sampler A) (num : A → Nat) (den : Nat)
    (hd : 0 < den) (hp : p.Normalized) (a : A) :
    (expTilt p num den hd).law a =
      p.law a * ENNReal.ofReal (Real.exp (-(num a : ℝ)/den)) /
        ENNReal.ofReal (1 - ((expTiltProposal p num den hd).law (.inr ())).toReal) := by
  have hlt := expTiltProposal_reject_lt p num den hd hp
  have hf : (expTiltProposal p num den hd).law (.inr ()) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  have ha : 0 < 1 - ((expTiltProposal p num den hd).law (.inr ())).toReal := by
    have h := (ENNReal.toReal_lt_toReal hf (by simp : (1 : ℝ≥0∞) ≠ ∞)).2 hlt
    rw [ENNReal.toReal_one] at h
    linarith
  have he : (expTilt p num den hd).law a ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  have hpa : p.law a ≠ ∞ := ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  rw [← ENNReal.ofReal_toReal he,expTilt_law _ _ _ _ hp,
    ENNReal.ofReal_div_of_pos ha,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hpa]

/-- The L1 norm on the integer lattice. -/
def l1Radius (z : List Int) : Nat := (z.map Int.natAbs).sum

private theorem l1Radius_cons (a : Int) (zs : List Int) :
    l1Radius (a::zs) = a.natAbs + l1Radius zs := rfl

/-- Product discrete Laplace, with scale num/den, on a public dimension. -/
def l1Laplace (n num den : Nat) (hn : 0 < num) (hd : 0 < den) : Sampler (List Int) :=
  traverse (fun _ : Unit => discreteLaplace num den hn hd) (List.replicate n ())

theorem l1Laplace_normalized (n num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    (l1Laplace n num den hn hd).Normalized :=
  OpenDP.composition_normalized _ _ (fun _ _ => discreteLaplace_normalized _ _ _ _)

theorem l1Laplace_law (n num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (z : List Int) :
    (l1Laplace n num den hn hd).law z =
      if z.length = n then (discreteLaplace num den hn hd).law 0 ^ n *
        ENNReal.ofReal (Real.exp (-(den : ℝ)*(l1Radius z : ℝ)/num)) else 0 := by
  classical
  induction n generalizing z with
  | zero =>
    cases z <;> simp [l1Laplace,traverse_nil,law_pure,l1Radius]
  | succ n ih =>
    unfold l1Laplace
    rw [List.replicate_succ,traverse_cons]
    cases z with
    | nil => simp [map,law_bind,law_pure]
    | cons a zs =>
      unfold map
      rw [law_bind,tsum_eq_single (a,zs)]
      · rw [law_pure,ite_eq_left rfl,mul_one,pair_law]
        change (discreteLaplace num den hn hd).law a * (l1Laplace n num den hn hd).law zs = _
        rw [ih,discreteLaplace_law_relative num den hn hd a]
        by_cases h : zs.length = n
        · simp only [List.length_cons,h,ite_true,l1Radius_cons]
          rw [pow_succ]
          push_cast
          have he : -(den : ℝ)*(a.natAbs : ℝ)/num +
              -(den : ℝ)*(l1Radius zs : ℝ)/num =
              -(den : ℝ)*((a.natAbs : ℝ)+(l1Radius zs : ℝ))/num := by ring
          change _ = _ * ENNReal.ofReal (Real.exp
            (-(den : ℝ)*((a.natAbs : ℝ)+(l1Radius zs : ℝ))/num))
          rw [← he,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
          ac_rfl
        · simp [h]
      · rintro ⟨b,bs⟩ h
        have he : a::zs ≠ b::bs := by
          intro he
          simp only [List.cons.injEq] at he
          exact h (Prod.ext he.1.symm he.2.symm)
        simp [law_pure,he]

/-- L1 staircase by one product-Laplace draw followed by one exact coin.
    Unlike a radius-shell enumeration, setup and proposals do not depend
    on the sensitivity width. epsilon = en/ed. -/
def discreteL1Staircase (n delta r en ed : Nat)
    (hd : 0 < delta) (he : 0 < en) (hed : 0 < ed) : Sampler (List Int) :=
  expTilt (l1Laplace n (ed*delta) en (Nat.mul_pos hed hd) he)
    (fun z => en * staircaseResidual delta r (l1Radius z)) (ed*delta)
    (Nat.mul_pos hed hd)

theorem discreteL1Staircase_normalized (n delta r en ed : Nat)
    (hd : 0 < delta) (he : 0 < en) (hed : 0 < ed) :
    (discreteL1Staircase n delta r en ed hd he hed).Normalized :=
  expTilt_normalized _ _ _ _ (l1Laplace_normalized _ _ _ _ _)

/-- The rejection exponent cancels the radial Laplace tilt exactly. -/
theorem staircase_tilt_identity (delta r radius en ed : Nat)
    (hd : 0 < delta) (hed : 0 < ed) (hr : r ≤ delta) :
    -(en : ℝ)*(radius : ℝ)/(ed*delta) +
      -(en : ℝ)*(staircaseResidual delta r radius : ℝ)/(ed*delta) =
    -(en : ℝ)*((r : ℝ)-1)/(ed*delta) -
      (en : ℝ)*(staircaseLevel delta r radius : ℝ)/ed := by
  have h := congrArg (fun k : Nat => (k : ℝ))
    (staircaseResidual_identity delta r radius hd hr)
  push_cast at h
  have hd' : (delta : ℝ) ≠ 0 := by positivity
  have he' : (ed : ℝ) ≠ 0 := by positivity
  field_simp; nlinarith [congrArg (fun x : ℝ => -(en : ℝ)*x) h]

/-- Exact normalized PMF, using a common constant rather than evaluating
    the partition function. The length test also covers the empty vector. -/
theorem discreteL1Staircase_law (n delta r en ed : Nat)
    (hd : 0 < delta) (he : 0 < en) (hed : 0 < ed) (hr : r ≤ delta) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z : List Int,
      ((discreteL1Staircase n delta r en ed hd he hed).law z).toReal =
        if z.length = n then
          c * Real.exp (-(en : ℝ)*(staircaseLevel delta r (l1Radius z) : ℝ)/ed)
        else 0 := by
  let p := l1Laplace n (ed*delta) en (Nat.mul_pos hed hd) he
  let num (z : List Int) := en * staircaseResidual delta r (l1Radius z)
  let den := ed*delta
  have hden : 0 < den := Nat.mul_pos hed hd
  let a := 1 - ((expTiltProposal p num den hden).law (.inr ())).toReal
  let b := ((discreteLaplace (ed*delta) en (Nat.mul_pos hed hd) he).law 0 ^ n).toReal
  have ha : 0 ≤ a := by
    dsimp [a]
    have h := law_le_one (expTiltProposal p num den hden) (.inr ())
    have h' := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) h
    simpa using sub_nonneg.mpr h'
  refine ⟨b * Real.exp (-(en : ℝ)*((r : ℝ)-1)/(ed*delta))/a, by positivity, ?_⟩
  intro z
  change ((expTilt p num den hden).law z).toReal = _
  rw [expTilt_law _ _ _ _ (l1Laplace_normalized n (ed*delta) en (Nat.mul_pos hed hd) he)]
  change (p.law z).toReal * Real.exp (-(num z : ℝ)/den)/a = _
  rw [show p.law z = _ from l1Laplace_law n (ed*delta) en (Nat.mul_pos hed hd) he z]
  by_cases h : z.length = n
  · rw [ite_eq_left h,ite_eq_left h,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    change b * Real.exp (-(en : ℝ)*(l1Radius z : ℝ)/((ed*delta : Nat) : ℝ)) *
      Real.exp (-((en*staircaseResidual delta r (l1Radius z) : Nat) : ℝ)/((ed*delta : Nat) : ℝ))/a = _
    push_cast
    calc
      _ = b * Real.exp (-(en : ℝ)*(l1Radius z : ℝ)/(ed*delta) +
          -(en : ℝ)*(staircaseResidual delta r (l1Radius z) : ℝ)/(ed*delta))/a := by
        rw [Real.exp_add]
        ring
      _ = _ := by
        rw [staircase_tilt_identity delta r (l1Radius z) en ed hd hed hr,sub_eq_add_neg,
          Real.exp_add]
        ring
  · simp [h]

#print axioms discreteL1Staircase_normalized
#print axioms discreteL1Staircase_law

end OpenDP.Compact.Sampler
