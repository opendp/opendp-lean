module

public import OpenDP.Core
public import OpenDP.Probability.Conditioning
public import OpenDP.Samplers.Uniform

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

open Compact (Sampler Cursor)

/-- The same stopping decision can be used for native effectful releases.
    A passing candidate takes precedence over the independent stopping bit. -/
def candidateTrial (keep : A → Bool) (stop : Bool) (a : A) : Sum (Option A) Unit :=
  if keep a then .inl (some a)
  else if stop then .inl none
  else .inr ()

/-- Draw the independent stopping bit before the candidate. The order of
    these independent draws does not affect the output law. -/
def geometricCandidateBody (draw : Sampler A) (keep : A → Bool)
    (coin : Sampler Bool) : Sampler (Sum (Option A) Unit) :=
  coin.bind fun stop => Sampler.map (candidateTrial keep stop) draw

theorem geometricCandidateProgress (draw : Sampler A) (keep : A → Bool)
    (coin : Sampler Bool)
    (hc : ∀ c b d, coin.run c = some (b,d) → d.view.length < c.view.length) :
    Sampler.Progress (fun _ : Unit => geometricCandidateBody draw keep coin) :=
  fun _ c t d h => Sampler.bind_left_consumes coin
    (fun stop => Sampler.map (candidateTrial keep stop) draw) hc c (.inr t) d h

/-- Unbounded repetition uses the canonical resumable rejection loop. -/
def geometricCandidate (draw : Sampler A) (keep : A → Bool) (coin : Sampler Bool)
    (hc : ∀ c b d, coin.run c = some (b,d) → d.view.length < c.view.length) :
    Sampler (Option A) :=
  Sampler.retry (geometricCandidateBody draw keep coin)
    (geometricCandidateProgress draw keep coin hc)

theorem geometricCandidateBody_normalized (draw : Sampler A) (keep : A → Bool)
    (coin : Sampler Bool) (hd : draw.Normalized) (hc : coin.Normalized) :
    (geometricCandidateBody draw keep coin).Normalized :=
  Sampler.normalized_bind _ _ hc fun stop => Sampler.map_normalized
    (candidateTrial keep stop) draw hd

/-- Only a false stopping bit can cause another invocation. -/
theorem geometricCandidateBody_reject (draw : Sampler A) (keep : A → Bool)
    (coin : Sampler Bool) :
    (geometricCandidateBody draw keep coin).law (.inr ()) ≤ coin.law false := by
  classical
  have ht : (Sampler.map (candidateTrial keep true) draw).law (.inr ()) = 0 := by
    unfold Sampler.map
    rw [Sampler.law_bind]
    calc
      _ = ∑' a : A, (0 : ℝ≥0∞) := by
        apply tsum_congr
        intro a
        by_cases h : keep a = true <;> simp [candidateTrial,h,Sampler.law_pure]
      _ = 0 := by simp
  rw [geometricCandidateBody,Sampler.law_bind,tsum_fintype,Fintype.sum_bool,ht]
  simp only [mul_zero,zero_add]
  calc
    _ ≤ coin.law false * 1 :=
      mul_le_mul' le_rfl (Sampler.law_le_one _ _)
    _ = _ := mul_one _

theorem geometricCandidate_normalized (draw : Sampler A) (keep : A → Bool)
    (coin : Sampler Bool)
    (hc : ∀ c b d, coin.run c = some (b,d) → d.view.length < c.view.length)
    (hd : draw.Normalized) (hn : coin.Normalized) (hr : coin.law false < 1) :
    (geometricCandidate draw keep coin hc).Normalized :=
  Sampler.retry_normalized _ _ (geometricCandidateBody_normalized draw keep coin hd hn)
    ((geometricCandidateBody_reject draw keep coin).trans_lt hr)

/-- The stopped law is the accepted one-step law, normalized by the
    success probability. No additional trace enumeration is needed. -/
theorem geometricCandidate_law (draw : Sampler A) (keep : A → Bool)
    (coin : Sampler Bool)
    (hc : ∀ c b d, coin.run c = some (b,d) → d.view.length < c.view.length)
    (hr : coin.law false < 1) (a : Option A) :
    ((geometricCandidate draw keep coin hc).law a).toReal =
      ((geometricCandidateBody draw keep coin).law (.inl a)).toReal /
        (1-((geometricCandidateBody draw keep coin).law (.inr ())).toReal) :=
  Sampler.retry_law _ _ ((geometricCandidateBody_reject draw keep coin).trans_lt hr) a

theorem stoppingCoin_false_lt_one (num den : Nat) (hd : 0 < den)
    (hn : 0 < num ∧ num ≤ den) :
    (Sampler.bernoulliConsuming num den hd).law false < 1 := by
  let c := Sampler.bernoulliConsuming num den hd
  have hf : c.law false ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (Sampler.law_le_one c false)
  apply (ENNReal.toReal_lt_toReal hf (by simp)).1
  rw [Sampler.bernoulliConsuming_false num den hd hn.2,ENNReal.toReal_div,
    ENNReal.toReal_natCast,ENNReal.toReal_natCast,ENNReal.toReal_one]
  exact (div_lt_one (by exact_mod_cast hd)).2
    (by exact_mod_cast (show den-num < den by omega))

/-- The expectation is the sum of the survival probabilities: another
    invocation occurs after each initial string of rejected trials.
    Independence gives the nth survival probability as the nth power
    of the one-step rejection mass. -/
theorem geometricCandidate_expected_bound (draw : Sampler A) (keep : A → Bool)
    (num den : Nat) (hd : 0 < den) (hn : 0 < num ∧ num ≤ den) :
    (∑' n : Nat,
      ((geometricCandidateBody draw keep (Sampler.bernoulliConsuming num den hd)).law
        (.inr ()))^n) ≤ (den : ℝ≥0∞)/(num : ℝ≥0∞) := by
  let coin := Sampler.bernoulliConsuming num den hd
  have hc := Sampler.bernoulliConsuming_normalized num den hd hn.2
  have hsum : coin.law true + coin.law false = 1 := by
    change (∑' b, coin.law b) = 1 at hc
    rwa [tsum_fintype,Fintype.sum_bool] at hc
  have ht : coin.law true = 1-coin.law false :=
    ENNReal.eq_sub_of_add_eq
      (ne_top_of_le_ne_top (by simp) (Sampler.law_le_one coin false)) hsum
  calc
    _ ≤ ∑' n : Nat, (coin.law false)^n := by
      apply tsum_le_tsum
      intro n
      exact pow_le_pow_left' (geometricCandidateBody_reject draw keep coin) n
    _ = (1-coin.law false)⁻¹ := ENNReal.tsum_geometric _
    _ = _ := by
      rw [← ht,Sampler.bernoulliConsuming_true num den hd hn.2]
      exact ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top den))
        (Or.inl (by exact_mod_cast Nat.ne_of_gt hd))

/-- The public coin is independent of the child, followed by the actual
    deterministic stopping decision. -/
noncomputable def geometricTrialLaw (p : Law A) (coin : Law Bool) (keep : A → Bool) :
    Law (Sum (Option A) Unit) :=
  (Law.product coin p).push (fun ba => candidateTrial keep ba.1 ba.2)

theorem geometricCandidateBody_law (p : Sampler A) (coin : Sampler Bool) (keep : A → Bool) :
    (geometricCandidateBody p keep coin).law = geometricTrialLaw p.law coin.law keep := by
  classical
  funext z
  rw [geometricCandidateBody,Sampler.law_bind,geometricTrialLaw,Law.push,tsum_prod']
  apply tsum_congr
  intro b
  rw [Sampler.map,Sampler.law_bind,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  by_cases he : candidateTrial keep b x = z
  · simp [Law.product,Sampler.law_pure,he]
  · simp [Sampler.law_pure,he,Ne.symm he]

theorem geometricTrialLaw_probability {p : Law A} {coin : Law Bool} (hp : p.IsProbability)
    (hc : coin.IsProbability) (keep : A → Bool) : (geometricTrialLaw p coin keep).IsProbability :=
  Law.push_probability _ (Law.product_probability _ _ hc hp) _

theorem geometricTrialLaw_reject {p : Law A} (hp : p.IsProbability) (coin : Law Bool)
    (keep : A → Bool) : geometricTrialLaw p coin keep (.inr ()) ≤ coin false := by
  classical
  rw [geometricTrialLaw,Law.push,tsum_prod',tsum_fintype,Fintype.sum_bool]
  calc
    _ ≤ (∑' _ : A, (0 : ℝ≥0∞)) + ∑' a, Law.product coin p (false,a) := by
      apply add_le_add <;> apply tsum_le_tsum <;> intro a
      · cases ha : keep a <;> simp [candidateTrial,ha]
      · dsimp only
        split <;> simp
    _ = coin false := by
      change (∑' a, p a) = 1 at hp
      simp only [tsum_zero,zero_add,Law.product, ENNReal.tsum_mul_left,hp,mul_one]

noncomputable def geometricCandidateLaw (p : Law A) (coin : Law Bool) (keep : A → Bool) :
    Law (Option A) := conditionAccepted (geometricTrialLaw p coin keep)

/-- Rejection conditioning costs the forward likelihood bound on accepted
    points and the reverse bound on total acceptance. -/
theorem conditionAccepted_dom (p q : Law (Sum A Unit)) (hp : p.IsProbability) (hq : q.IsProbability)
    (hrp : p (.inr ()) < 1) (hrq : q (.inr ()) < 1) (c e : ℝ≥0∞)
    (h : ∀ a, p (.inl a) ≤ c*q (.inl a)) (hr : ∀ a, q (.inl a) ≤ e*p (.inl a)) (a : A) :
    conditionAccepted p a ≤ (c*e)*conditionAccepted q a := by
  let P := 1-p (.inr ())
  let Q := 1-q (.inr ())
  have hsum : Q ≤ e*P := by
    dsimp [P,Q]
    rw [← acceptedMass q hq hrq,← acceptedMass p hp hrp,← ENNReal.tsum_mul_left]
    exact tsum_le_tsum hr
  have cancelP : P * P⁻¹ = 1 := ENNReal.mul_inv_cancel (ne_of_gt (tsub_pos_of_lt hrp))
    (ENNReal.sub_ne_top (by simp))
  have cancelQ : Q * Q⁻¹ = 1 := ENNReal.mul_inv_cancel (ne_of_gt (tsub_pos_of_lt hrq))
    (ENNReal.sub_ne_top (by simp))
  change p (.inl a)*P⁻¹ ≤ (c*e)*(q (.inl a)*Q⁻¹)
  calc
    _ ≤ (c*q (.inl a))*P⁻¹ := mul_le_mul' (h a) le_rfl
    _ = (c*q (.inl a)*Q⁻¹)*(Q*P⁻¹) := by
      rw [show (c*q (.inl a)*Q⁻¹)*(Q*P⁻¹) = (c*q (.inl a))*P⁻¹*(Q*Q⁻¹) by ac_rfl,cancelQ,mul_one]
    _ ≤ (c*q (.inl a)*Q⁻¹)*((e*P)*P⁻¹) := mul_le_mul' le_rfl (mul_le_mul' hsum le_rfl)
    _ = _ := by rw [mul_assoc e,cancelP,mul_one]; ac_rfl

private theorem geometricTrialLaw_dom (p q : Law A) (coin : Law Bool) (keep : A → Bool)
    (c : ℝ≥0∞) (h : ∀ a, p a ≤ c*q a) (z : Sum (Option A) Unit) :
    geometricTrialLaw p coin keep z ≤ c*geometricTrialLaw q coin keep z := by
  classical
  rw [geometricTrialLaw,geometricTrialLaw,Law.push,Law.push,← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro ba
  dsimp only
  split
  · exact (mul_le_mul' le_rfl (h ba.2)).trans_eq (by unfold Law.product; ac_rfl)
  · simp

theorem geometricCandidateLaw_pure (p q : Law A) (keep : A → Bool) (coin : Law Bool)
    (hp : p.IsProbability) (hq : q.IsProbability) (hn : coin.IsProbability)
    (hr : coin false < 1) (e f : Rat)
    (he : ∀ event, Law.mass p event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*Law.mass q event)
    (hf : ∀ event, Law.mass q event ≤ ENNReal.ofReal (Real.exp (f : ℝ))*Law.mass p event)
    (event : Option A → Bool) :
    Law.mass (geometricCandidateLaw p coin keep) event ≤
      ENNReal.ofReal (Real.exp ((e+f : Rat) : ℝ))* Law.mass (geometricCandidateLaw q coin keep) event := by
  apply Law.mass_le_mul
  intro a
  push_cast
  rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact conditionAccepted_dom _ _ (geometricTrialLaw_probability hp hn keep)
    (geometricTrialLaw_probability hq hn keep)
    ((geometricTrialLaw_reject hp coin keep).trans_lt hr)
    ((geometricTrialLaw_reject hq coin keep).trans_lt hr) _ _
    (fun a => geometricTrialLaw_dom p q coin keep _ (Law.point_le_mul _ _ _ he) (.inl a))
    (fun a => geometricTrialLaw_dom q p coin keep _ (Law.point_le_mul _ _ _ hf) (.inl a)) a

/-- Conditioning needs both directions. Unsupported base certificates
    contribute no finite pure-DP bound. -/
def geometricCandidateGuarantee (g : PrivacyGuarantee) : PrivacyGuarantee :=
  match g.forward.pureBound,g.reverse.pureBound with
  | some e,some f => .pureDP (Numerics.roundUp (e+f))
  | _,_ => .symmetric {}

theorem geometricCandidateGuarantee_sound (g : PrivacyGuarantee)
    (p q : Law A) (keep : A → Bool) (coin : Law Bool)
    (hp : p.IsProbability) (hq : q.IsProbability) (hn : coin.IsProbability)
    (hr : coin false < 1) (hg : g.Holds p q) :
    (geometricCandidateGuarantee g).Holds (geometricCandidateLaw p coin keep)
      (geometricCandidateLaw q coin keep) := by
  unfold geometricCandidateGuarantee
  cases he : g.forward.pureBound <;> cases hf : g.reverse.pureBound
  case some.some e f =>
    obtain ⟨he0,hevent⟩ := g.forward.pureBound_sound p q hg.1 e he
    obtain ⟨hf0,hfevent⟩ := g.reverse.pureBound_sound q p hg.2 f hf
    apply PrivacyGuarantee.pureDP_sound
    · exact MaxDivergence.of_exp_bound _ (add_nonneg he0 hf0) _ _
        (geometricCandidateLaw_pure p q keep coin hp hq hn hr e f hevent hfevent)
    · rw [add_comm e f]
      exact MaxDivergence.of_exp_bound _ (add_nonneg hf0 he0) _ _
        (geometricCandidateLaw_pure q p keep coin hq hp hn hr f e hfevent hevent)
  all_goals
    constructor <;> repeat' first | constructor | intro b hb; contradiction

end OpenDP
