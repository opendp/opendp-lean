module

public import OpenDP.Core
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

/-- Independent public coins and deterministic trial decisions preserve
    directional pointwise domination of the base releases. -/
theorem geometricCandidateBody_dom (p q : Sampler A) (keep : A → Bool)
    (coin : Sampler Bool) (c : ℝ≥0∞) (h : ∀ a, p.law a ≤ c*q.law a)
    (z : Sum (Option A) Unit) :
    (geometricCandidateBody p keep coin).law z ≤
      c*(geometricCandidateBody q keep coin).law z := by
  classical
  simp only [geometricCandidateBody,Sampler.map,Sampler.law_bind]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro b
  dsimp only
  rw [mul_left_comm c]
  apply mul_le_mul' le_rfl
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro a
  dsimp only
  calc
    _ ≤ (c*q.law a)*(Sampler.pure (candidateTrial keep b a)).law z :=
      mul_le_mul' (h a) le_rfl
    _ = _ := by ac_rfl

/-- Total accepted mass of a normalized one-step proposal. -/
theorem acceptedMass (p : Sampler (Sum A Unit)) (hp : p.Normalized)
    (hr : p.law (.inr ()) < 1) :
    (∑' a : A, p.law (.inl a)) = 1-p.law (.inr ()) := by
  change (∑' z, p.law z) = 1 at hp
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable] at hp
  have hs : (∑' a : A, p.law (.inl a)) + p.law (.inr ()) = 1 := by
    simpa using hp
  exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top (by simp) hr.le) hs

/-- Rejection conditioning costs the forward likelihood bound on the
    accepted points and the reverse bound on total acceptance. -/
theorem retry_directional_dom (p q : Sampler (Sum A Unit))
    (pp : Sampler.Progress (fun _ : Unit => p))
    (pq : Sampler.Progress (fun _ : Unit => q))
    (hp : p.Normalized) (hq : q.Normalized)
    (hrp : p.law (.inr ()) < 1) (hrq : q.law (.inr ()) < 1)
    (e f : ℝ) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h : ∀ a : A, p.law (.inl a) ≤ ENNReal.ofReal e*q.law (.inl a))
    (hrev : ∀ a : A, q.law (.inl a) ≤ ENNReal.ofReal f*p.law (.inl a))
    (a : A) :
    (Sampler.retry p pp).law a ≤ ENNReal.ofReal (e*f)*(Sampler.retry q pq).law a := by
  have finite {T : Type} (s : Sampler T) (b : T) : s.law b ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (Sampler.law_le_one s b)
  have hsum : 1-q.law (.inr ()) ≤ ENNReal.ofReal f*(1-p.law (.inr ())) := by
    rw [← acceptedMass q hq hrq,← acceptedMass p hp hrp,← ENNReal.tsum_mul_left]
    exact tsum_le_tsum hrev
  have hsum' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) (ENNReal.sub_ne_top (by simp))) hsum
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hf,
    ENNReal.toReal_sub_of_le hrp.le (by simp),ENNReal.toReal_sub_of_le hrq.le (by simp),
    ENNReal.toReal_one] at hsum'
  have hp' : 0 < 1-(p.law (.inr ())).toReal := by
    have hlt := (ENNReal.toReal_lt_toReal (finite p _) (by simp)).2 hrp
    simpa using sub_pos.mpr hlt
  have hq' : 0 < 1-(q.law (.inr ())).toReal := by
    have hlt := (ENNReal.toReal_lt_toReal (finite q _) (by simp)).2 hrq
    simpa using sub_pos.mpr hlt
  have hpoint := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (finite q _)) (h a)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal he] at hpoint
  have hout : ((Sampler.retry p pp).law a).toReal ≤
      (e*f)*((Sampler.retry q pq).law a).toReal := by
    rw [Sampler.retry_law p pp hrp,Sampler.retry_law q pq hrq]
    calc
      _ ≤ (e*(q.law (.inl a)).toReal)/(1-(p.law (.inr ())).toReal) :=
        div_le_div_of_nonneg_right hpoint hp'.le
      _ = (e*((q.law (.inl a)).toReal/(1-(q.law (.inr ())).toReal)))*
          ((1-(q.law (.inr ())).toReal)/(1-(p.law (.inr ())).toReal)) := by
        field_simp [ne_of_gt hp',ne_of_gt hq']
      _ ≤ (e*((q.law (.inl a)).toReal/(1-(q.law (.inr ())).toReal)))*f :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hp').2 hsum') (by positivity)
      _ = _ := by ring
  have hh := ENNReal.ofReal_le_ofReal hout
  rw [ENNReal.ofReal_toReal (finite _ _),ENNReal.ofReal_mul (mul_nonneg he hf),
    ENNReal.ofReal_toReal (finite _ _)] at hh
  exact hh

theorem geometricCandidate_pure (p q : Sampler A) (keep : A → Bool)
    (coin : Sampler Bool)
    (hc : ∀ c b d, coin.run c = some (b,d) → d.view.length < c.view.length)
    (hp : p.Normalized) (hq : q.Normalized) (hn : coin.Normalized)
    (hr : coin.law false < 1) (e f : Rat)
    (he : ∀ event, Law.mass p.law event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*Law.mass q.law event)
    (hf : ∀ event, Law.mass q.law event ≤ ENNReal.ofReal (Real.exp (f : ℝ))*Law.mass p.law event)
    (event : Option A → Bool) :
    Law.mass (geometricCandidate p keep coin hc).law event ≤
      ENNReal.ofReal (Real.exp ((e+f : Rat) : ℝ))*
        Law.mass (geometricCandidate q keep coin hc).law event := by
  apply Law.mass_le_mul
  intro a
  push_cast
  rw [Real.exp_add]
  exact retry_directional_dom _ _ _ _
    (geometricCandidateBody_normalized p keep coin hp hn)
    (geometricCandidateBody_normalized q keep coin hq hn)
    ((geometricCandidateBody_reject p keep coin).trans_lt hr)
    ((geometricCandidateBody_reject q keep coin).trans_lt hr)
    _ _ (Real.exp_nonneg _) (Real.exp_nonneg _)
    (fun a => geometricCandidateBody_dom p q keep coin _ (Law.point_le_mul _ _ _ he) (.inl a))
    (fun a => geometricCandidateBody_dom q p keep coin _ (Law.point_le_mul _ _ _ hf) (.inl a)) a

/-- Conditioning needs both directions. Unsupported base certificates
    contribute no finite pure-DP bound. -/
def geometricCandidateGuarantee (g : PrivacyGuarantee) : PrivacyGuarantee :=
  match g.forward.pureBound,g.reverse.pureBound with
  | some e,some f => .pureDP (Numerics.roundUp (e+f))
  | _,_ => .symmetric {}

theorem geometricCandidateGuarantee_sound (g : PrivacyGuarantee)
    (p q : Sampler A) (keep : A → Bool) (coin : Sampler Bool)
    (hc : ∀ c b d, coin.run c = some (b,d) → d.view.length < c.view.length)
    (hp : p.Normalized) (hq : q.Normalized) (hn : coin.Normalized)
    (hr : coin.law false < 1) (hg : g.Holds p.law q.law) :
    (geometricCandidateGuarantee g).Holds (geometricCandidate p keep coin hc).law
      (geometricCandidate q keep coin hc).law := by
  unfold geometricCandidateGuarantee
  cases he : g.forward.pureBound <;> cases hf : g.reverse.pureBound
  case some.some e f =>
    obtain ⟨he0,hevent⟩ := g.forward.pureBound_sound p.law q.law hg.1 e he
    obtain ⟨hf0,hfevent⟩ := g.reverse.pureBound_sound q.law p.law hg.2 f hf
    apply PrivacyGuarantee.pureDP_sound
    · exact MaxDivergence.of_exp_bound _ (add_nonneg he0 hf0) _ _
        (geometricCandidate_pure p q keep coin hc hp hq hn hr e f hevent hfevent)
    · rw [add_comm e f]
      exact MaxDivergence.of_exp_bound _ (add_nonneg hf0 he0) _ _
        (geometricCandidate_pure q p keep coin hc hq hp hn hr f e hfevent hevent)
  all_goals
    constructor <;> repeat' first | constructor | intro b hb; contradiction

/-- The public stopping probability is represented exactly as a ratio.
    At one repetition retain every original certificate by postprocessing. -/
def makeGeometricCandidate [Domain D] [Metric M] [MetricSpace D M]
    (m : VerifiedMeasurement D M A) (keep : A → Bool)
    (num den : Nat) (hd : 0 < den) (hn : 0 < num ∧ num ≤ den) :
    VerifiedMeasurement D M (Option A) :=
  if num = den then m.postprocess (fun a => if keep a then some a else none)
  else
    let coin := Sampler.bernoulliConsuming num den hd
    let hc := Sampler.bernoulliConsuming_consumes num den hd
    let hr := stoppingCoin_false_lt_one num den hd hn
    let hnorm := Sampler.bernoulliConsuming_normalized num den hd hn.2
    { inputDomain := m.inputDomain
      inputMetric := m.inputMetric
      inputCompatible := m.inputCompatible
      eval := fun x => geometricCandidate (m.eval x) keep coin hc
      map := fun d => geometricCandidateGuarantee (m.map d)
      normalized := fun x hx => geometricCandidate_normalized _ _ _ _
        (m.normalized x hx) hnorm hr
      private' := fun x y d hx hy hxy => geometricCandidateGuarantee_sound _ _ _ _ _ _
        (m.normalized x hx) (m.normalized y hy) hnorm hr
        (m.private' x y d hx hy hxy) }

open FloatLib.Floats.Formats.BinaryInterchange

/-- Geometric threshold selection for scored, otherwise arbitrary releases.
    The mean is an upper bound, never a deterministic invocation cap. -/
def makeSelectPrivateCandidateAtLeast [Domain D] [Metric M] [MetricSpace D M]
    (m : VerifiedMeasurement D M (Float × A)) (mean minScore : Float) :
    Option (VerifiedMeasurement D M (Option (Float × A))) :=
  match Model.toRat? (Numerics.ofFloat mean), Model.toRat? (Numerics.ofFloat minScore) with
  | some r,some _ =>
    if r < 1 then none else
      if h : 0 < r.num.toNat ∧ 0 < r.den ∧ r.den ≤ r.num.toNat then
        some (makeGeometricCandidate m (fun a => !a.1.isNaN && decide (minScore ≤ a.1))
          r.den r.num.toNat h.1 h.2)
      else none
  | _,_ => none

end OpenDP
