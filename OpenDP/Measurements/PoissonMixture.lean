module

public import OpenDP.Measurements.PoissonRenyi
public import OpenDP.Protocols
public meta import Mathlib.Tactic.Linarith

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Conditional inclusion probability given the good latent event:
    the omitted-record branch never spends mixture slack. -/
def poissonGoodRate (q d : Rat) : Rat :=
  q*(1-d)/(1-q*d)

private theorem poissonGoodRate_bounds (q d : Rat) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (hd : 0 ≤ d) (hd1 : d < 1) :
    0 ≤ poissonGoodRate q d ∧ poissonGoodRate q d ≤ 1 := by
  have hden : 0 < 1-q*d := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hq1)]
  refine ⟨div_nonneg (mul_nonneg hq (sub_nonneg.mpr hd1.le)) hden.le,?_⟩
  unfold poissonGoodRate
  exact (div_le_one hden).mpr (by linarith)

private theorem slack_le_one (q : Rat) (hq : q ≤ 1) : slack q ≤ 1 := by
  unfold slack
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hq)

private theorem slack_one_sub (q : Rat) (hq : 0 ≤ q) :
    slack (1-q) = 1-slack q := by
  unfold slack
  rw [Rat.cast_sub,Rat.cast_one,ENNReal.ofReal_sub _ (by exact_mod_cast hq),ENNReal.ofReal_one]

private theorem slack_mul (a b : Rat) (ha : 0 ≤ a) :
    slack (a*b) = slack a*slack b := by
  unfold slack
  rw [Rat.cast_mul,ENNReal.ofReal_mul (by exact_mod_cast ha)]

private theorem poissonGoodRate_weights (q d : Rat) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (hd : 0 ≤ d) (hd1 : d < 1) :
    (1-slack (q*d))*(1-slack (poissonGoodRate q d)) = 1-slack q ∧
      (1-slack (q*d))*slack (poissonGoodRate q d) = slack q*(1-slack d) := by
  have hden : 0 < 1-q*d := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hq1)]
  have hb := poissonGoodRate_bounds q d hq hq1 hd hd1
  rw [← slack_one_sub (q*d) (mul_nonneg hq hd),← slack_one_sub _ hb.1,
    ← slack_one_sub q hq,← slack_one_sub d hd,
    ← slack_mul _ _ hden.le,← slack_mul _ _ hden.le,← slack_mul _ _ hq]
  constructor
  · congr 1
    unfold poissonGoodRate
    field_simp [ne_of_gt hden]
    ring
  · congr 1
    unfold poissonGoodRate
    field_simp [ne_of_gt hden]
    ring

/-- A convex mixture of two normalized laws is normalized. -/
private theorem mixture_probability (q : Rat) (p r : Law B) (hq : q ≤ 1)
    (hp : p.IsProbability) (hr : r.IsProbability) :
    (Law.mixture q p r).IsProbability := by
  change (∑' x, (1-slack q)*p x+slack q*r x) = 1
  rw [tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,
    show (∑' x,p x)=1 from hp,show (∑' x,r x)=1 from hr,mul_one,mul_one]
  exact tsub_add_cancel_of_le (slack_le_one q hq)

/-- A common branch consumes no mixture slack. Conditioning the
    entire latent draw on the good event leaves a single pair of good
    laws for every Rényi order. In particular, no independent choice
    of witnesses at each order is needed. -/
theorem poissonRenyiMixture_common (q d : Rat) (c : Curve)
    (p r s : Law B) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hd1 : d < 1)
    (hp : p.IsProbability) (hr : r.IsProbability) (hs : s.IsProbability)
    (h : WithMixture d r s (RenyiCoreHolds c)) :
    WithMixture (q*d) (Law.mixture q p r) (Law.mixture q p s)
      (RenyiCoreHolds (poissonRenyiCurveWithRate (fun _ => poissonGoodRate q d) c)) := by
  let b := poissonGoodRate q d
  have hb := poissonGoodRate_bounds q d hq hq1 h.1 hd1
  have hweights := poissonGoodRate_weights q d hq hq1 h.1 hd1
  obtain ⟨rg,sg,hrg,hsg,hcore,hrd,hsd⟩ :=
    WithMixture.good d r s (RenyiCoreHolds c) h hr hs hd1
  let u := Law.mixture b p rg
  let v := Law.mixture b p sg
  have hu : u.IsProbability := mixture_probability b p rg hb.2 hp hrg
  have hv : v.IsProbability := mixture_probability b p sg hb.2 hp hsg
  have hdom (t tg : Law B) (ht : ∀ x, (1-slack d)*tg x ≤ t x) (x : B) :
      (1-slack (q*d))*Law.mixture b p tg x ≤ Law.mixture q p t x := by
    change (1-slack (q*d))*((1-slack b)*p x+slack b*tg x) ≤ _
    unfold Law.mixture
    rw [mul_add,← mul_assoc,← mul_assoc,hweights.1,hweights.2]
    exact add_le_add le_rfl (by rw [mul_assoc]; exact mul_le_mul' le_rfl (ht x))
  apply WithMixture.of_dominated _ _ _ u v _
    (mul_nonneg hq h.1) (by nlinarith [mul_nonneg h.1 (sub_nonneg.mpr hq1)])
    (mixture_probability q p r hq1 hp hr) (mixture_probability q p s hq1 hp hs)
    hu hv (hdom r rg hrd) (hdom s sg hsd)
  apply poissonRenyiCurveWithRate_sound _ _ _ _ hu hv (fun _ _ => hb)
  intro inputs ys hy i a ha ha1 g hg _
  have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hm := (hcore.2 inputs ys hy i a ha ha1).2.2 (g : ℝ) (decode_epsilon _ _ hg).le
  have hmix := renyiMoment_mixture b p rg p sg hb.1 hb.2 hp hrg hp hsg (a : ℝ) ha'
  rw [poissonMoment_refl p hp _ ha',mul_one] at hmix
  exact hmix.trans (add_le_add le_rfl (mul_le_mul' le_rfl hm))

end OpenDP
