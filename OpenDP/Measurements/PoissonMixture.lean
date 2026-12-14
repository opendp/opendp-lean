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

/-- A convex mixture of two normalized laws is normalized. -/
private theorem mixture_probability (q : Rat) (p r : Law B) (hq : q ≤ 1)
    (hp : p.IsProbability) (hr : r.IsProbability) :
    (Law.mixture q p r).IsProbability := by
  change (∑' x, ((1-slack q)*p x+slack q*r x)) = 1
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

private theorem bind_probability_support (w : Law A) (f : A → Law B)
    (hw : w.IsProbability) (hf : ∀ x, w x ≠ 0 → (f x).IsProbability) :
    (w.bind f).IsProbability := by
  change (∑' y, ∑' x, w x*f x y) = 1
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_left]
  calc
    _ = ∑' x, w x := by
      apply tsum_congr
      intro x
      by_cases hx : w x = 0
      · simp [hx]
      · rw [show (∑' y, f x y)=1 from hf x hx,mul_one]
    _ = 1 := hw

/-- The same conditional curve on all reachable latent values gives a
    curve for the marginal laws. No per-order witness selection. -/
theorem renyiCoreHolds_commonWeights (w : Law A) (f g : A → Law B)
    (hw : w.IsProbability)
    (hf : ∀ x, w x ≠ 0 → (f x).IsProbability)
    (hg : ∀ x, w x ≠ 0 → (g x).IsProbability)
    (c : Curve) (hc : ∀ x, w x ≠ 0 → RenyiCoreHolds c (f x) (g x)) :
    RenyiCoreHolds c (w.bind f) (w.bind g) := by
  have hp := bind_probability_support w f hw hf
  have hq := bind_probability_support w g hw hg
  refine ⟨fun z => ⟨(w.bind f).point_ne_top hp z,(w.bind g).point_ne_top hq z⟩,?_⟩
  obtain ⟨x,hx⟩ : ∃ x, w x ≠ 0 := by
    by_contra! h
    have he : (∑' x,w x) = 0 := tsum_eq_zero_iff.mpr h
    rw [show (∑' x,w x)=1 from hw] at he
    simp at he
  intro inputs ys hy i a ha ha1
  have h := (hc x hx).2 inputs ys hy i a ha ha1
  refine ⟨h.1,h.2.1,?_⟩
  intro b hb
  let M := ENNReal.ofReal (Real.exp (((a : ℝ)-1)*b))
  have hm : (∑' z, (w.bind f) z^(a : ℝ)*(w.bind g) z^(1-(a : ℝ))) ≤
      ∑' x,w x*(∑' z, f x z^(a : ℝ)*g x z^(1-(a : ℝ))) :=
    renyiMoment_commonWeights w f g hw hf hg (a : ℝ) (by exact_mod_cast ha1)
  apply hm.trans
  calc
    _ ≤ ∑' x,w x*M := by
      apply tsum_le_tsum
      intro u
      by_cases hu : w u = 0
      · simp [hu]
      · exact mul_le_mul' le_rfl (((hc u hu).2 inputs ys hy i a ha ha1).2.2 b hb)
    _ = M := by rw [ENNReal.tsum_mul_right,show (∑' x,w x)=1 from hw,one_mul]

/-- Integrating a common latent draw preserves the mixture slack:
    choose the conditional good laws once, then marginalize them. -/
theorem renyiMixture_bind_common (w : Law A) (f g : A → Law B)
    (hw : w.IsProbability)
    (hf : ∀ x, w x ≠ 0 → (f x).IsProbability)
    (hg : ∀ x, w x ≠ 0 → (g x).IsProbability)
    (d : Rat) (hd : 0 ≤ d) (hd1 : d < 1)
    (c : Curve) (hc : ∀ x, w x ≠ 0 → WithMixture d (f x) (g x) (RenyiCoreHolds c)) :
    WithMixture d (w.bind f) (w.bind g) (RenyiCoreHolds c) := by
  classical
  have hex (x : A) : ∃ u v : Law B, w x ≠ 0 →
      u.IsProbability ∧ v.IsProbability ∧ RenyiCoreHolds c u v ∧
      (∀ z, (1-slack d)*u z ≤ f x z) ∧ (∀ z, (1-slack d)*v z ≤ g x z) := by
    by_cases hx : w x = 0
    · exact ⟨f x,g x,by simp [hx]⟩
    · obtain ⟨u,v,hu,hv,hcore,hud,hvd⟩ :=
        WithMixture.good d (f x) (g x) (RenyiCoreHolds c) (hc x hx) (hf x hx) (hg x hx) hd1
      exact ⟨u,v,fun _ => ⟨hu,hv,hcore,hud,hvd⟩⟩
  choose u v huv using hex
  have hu (x : A) (hx : w x ≠ 0) := (huv x hx).1
  have hv (x : A) (hx : w x ≠ 0) := (huv x hx).2.1
  have dom (t tg : A → Law B)
      (ht : ∀ x, w x ≠ 0 → ∀ y, (1-slack d)*tg x y ≤ t x y) (z : B) :
      (1-slack d)*(w.bind tg) z ≤ (w.bind t) z := by
    change (1-slack d)*(∑' x,w x*tg x z) ≤ ∑' x,w x*t x z
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro x
    by_cases hx : w x = 0
    · simp [hx]
    · calc
        _ = w x*((1-slack d)*tg x z) := by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (ht x hx z)
  exact WithMixture.of_dominated _ _ _ (w.bind u) (w.bind v) _ hd hd1.le
    (bind_probability_support w f hw hf) (bind_probability_support w g hw hg)
    (bind_probability_support w u hw hu) (bind_probability_support w v hw hv)
    (dom f u (fun x hx => (huv x hx).2.2.2.1))
    (dom g v (fun x hx => (huv x hx).2.2.2.2))
    (renyiCoreHolds_commonWeights w u v hw hu hv c (fun x hx => (huv x hx).2.2.1))

private theorem mixture_self (q : Rat) (p : Law B) (hq : q ≤ 1) :
    Law.mixture q p p = p := by
  funext z
  unfold Law.mixture
  rw [← add_mul,tsub_add_cancel_of_le (slack_le_one q hq),one_mul]

/-- Approximate Rényi and zCDP can use their common latent mixture
    semantics. The certificate is unit-distance, with slack q*d and
    the conditional inclusion rate on the good event. -/
theorem poissonRelease_approxRenyi [Domain D]
    (m : VerifiedMeasurement (VectorDomain D) SymmetricDistance B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hzero : (m.map (0 : Nat)).forward.zeroBound = true)
    (b : RenyiRepresentation) (hb : (m.map (1 : Nat)).forward.compositionRenyi = some b)
    (hb0 : 0 ≤ b.delta) (hb1 : b.delta < 1)
    (xs ys : List (Domain.Carrier D))
    (hx : Domain.member m.inputDomain xs) (hy : Domain.member m.inputDomain ys)
    (hxy : SymmetricClose xs ys 1) :
    WithMixture (((num : Rat)/den)*b.delta)
      ((poissonSample num den hd hn xs).bind m.eval).law
      ((poissonSample num den hd hn ys).bind m.eval).law
      (RenyiCoreHolds (poissonRenyiCurveWithRate
        (fun _ => poissonGoodRate ((num : Rat)/den) b.delta) b.curve)) := by
  let q : Rat := (num : Rat)/den
  let d := b.delta
  let rate := poissonGoodRate q d
  let c := poissonRenyiCurveWithRate (fun _ => rate) b.curve
  have hq : 0 ≤ q := div_nonneg (by positivity) (by positivity)
  have hq1 : q ≤ 1 :=
    (div_le_one (by exact_mod_cast hd : (0 : Rat) < den)).mpr (by exact_mod_cast hn)
  have hrate := poissonGoodRate_bounds q d hq hq1 hb0 hb1
  have hqd : 0 ≤ q*d := mul_nonneg hq hb0
  have hqd1 : q*d ≤ 1 := by nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hq1)]
  change WithMixture (q*d) _ _ (RenyiCoreHolds c)
  apply poissonRelease_unit_relation m hsize num den hd hn hzero
    (fun p r => WithMixture (q*d) p r (RenyiCoreHolds c)) ?_ ?_ xs ys hx hy hxy
  · intro p hp
    apply WithMixture.of_dominated _ _ _ p p _ hqd hqd1 hp hp hp hp
      (fun z => by simpa using mul_le_mul' (tsub_le_self : 1-slack (q*d) ≤ 1) (le_rfl : p z ≤ p z))
      (fun z => by simpa using mul_le_mul' (tsub_le_self : 1-slack (q*d) ≤ 1) (le_rfl : p z ≤ p z))
    apply poissonRenyiCurveWithRate_sound _ _ _ _ hp hp (fun _ _ => hrate)
    intro inputs out hout i a ha ha1 g hg hg0
    have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hg' : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg0
    rw [poissonMoment_refl p hp _ ha']
    have hM : 1 ≤ ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(g : ℝ))) := by
      calc
        1 = ENNReal.ofReal (Real.exp 0) := by simp
        _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_nonneg (sub_nonneg.mpr ha'.le) hg'))
    calc
      _ = 1-slack rate+slack rate := (tsub_add_cancel_of_le (slack_le_one rate hrate.2)).symm
      _ ≤ _ := add_le_add le_rfl (by simpa using mul_le_mul' (le_rfl : slack rate ≤ slack rate) hM)
  · intro x population hx' hpop
    let w : Law (List (Domain.Carrier D)) := (poissonSample num den hd hn population).law
    let f (u : List (Domain.Carrier D)) : Law B := (m.eval u).law
    let g (u : List (Domain.Carrier D)) : Law B := (m.eval (x::u)).law
    have hw : w.IsProbability := poissonSample_normalized num den hd hn population
    have hbase (u : List (Domain.Carrier D)) (hu : w u ≠ 0) :
        Domain.member m.inputDomain u :=
      poissonSample_member _ hsize _ _ hd hn population u hpop hu
    have hcons (u : List (Domain.Carrier D)) (hu : w u ≠ 0) :
        Domain.member m.inputDomain (x::u) := by
      refine ⟨by simp [hsize],?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with h | h
      · simpa [h] using hx'
      · exact (hbase u hu).2 z h
    have hf (u : List (Domain.Carrier D)) (hu : w u ≠ 0) : (f u).IsProbability :=
      m.normalized _ (hbase u hu)
    have hg (u : List (Domain.Carrier D)) (hu : w u ≠ 0) : (g u).IsProbability :=
      m.normalized _ (hcons u hu)
    have hpair (u : List (Domain.Carrier D)) (hu : w u ≠ 0) :
        WithMixture d (f u) (g u) (RenyiCoreHolds b.curve) ∧
          WithMixture d (g u) (f u) (RenyiCoreHolds b.curve) := by
      have hc : SymmetricClose u (x::u) 1 :=
        ⟨u,[],[x],by simp,by simpa using (List.perm_append_comm : ([x]++u).Perm (u++[x])),by simp⟩
      have hr : SymmetricClose (x::u) u 1 :=
        ⟨u,[x],[],by simpa using (List.perm_append_comm : ([x]++u).Perm (u++[x])),by simp,by simp⟩
      exact ⟨(m.map (1 : Nat)).forward.compositionRenyi_sound _ _
          (m.private' u (x::u) (1 : Nat) (hbase u hu) (hcons u hu) hc).1 (hf u hu) (hg u hu) b hb,
        (m.map (1 : Nat)).forward.compositionRenyi_sound _ _
          (m.private' (x::u) u (1 : Nat) (hcons u hu) (hbase u hu) hr).1 (hg u hu) (hf u hu) b hb⟩
    let p := w.bind f
    let r := w.bind g
    have hp : p.IsProbability := bind_probability_support w f hw hf
    have hr : r.IsProbability := bind_probability_support w g hw hg
    have hp' : ((poissonSample num den hd hn population).bind m.eval).law = p := by
      funext y
      rw [Sampler.law_bind]
      rfl
    have hr' : ((poissonSample num den hd hn population).bind (fun u => m.eval (x::u))).law = r := by
      funext y
      rw [Sampler.law_bind]
      rfl
    have hpr := renyiMixture_bind_common w f g hw hf hg d hb0 hb1 b.curve
      (fun u hu => (hpair u hu).1)
    have hrp := renyiMixture_bind_common w g f hw hg hf d hb0 hb1 b.curve
      (fun u hu => (hpair u hu).2)
    dsimp only
    rw [poissonRelease_cons_mixture,hp',hr']
    have hforward := poissonRenyiMixture_common q d b.curve p r p hq hq1 hb1 hp hr hp hrp
    have hreverse := poissonRenyiMixture_common q d b.curve p p r hq hq1 hb1 hp hp hr hpr
    rw [mixture_self q p hq1] at hforward hreverse
    exact ⟨hforward,hreverse⟩

end OpenDP
