module

public import OpenDP.Measurements.PrivateCandidate
public import OpenDP.Measurements.PrivateCandidateMaximum

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

open Compact (Sampler)

/-- Express the stopped law in ENNReal, retaining the positive acceptance
    probability rather than converting each output moment to real numbers. -/
theorem retry_law_div (p : Sampler (Sum A Unit))
    (h : Sampler.Progress (fun _ : Unit => p))
    (hr : p.law (.inr ()) < 1) (a : A) :
    (Sampler.retry p h).law a = p.law (.inl a)/(1-p.law (.inr ())) := by
  have hf : (Sampler.retry p h).law a ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _)
  have hp : p.law (.inl a) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _)
  have hd : 1-p.law (.inr ()) ≠ 0 := ne_of_gt (tsub_pos_of_lt hr)
  have hg := ENNReal.div_ne_top hp hd
  have he := Sampler.retry_law p h hr a
  rw [← ENNReal.ofReal_toReal hf,← ENNReal.ofReal_toReal hg]
  congr 1
  rw [ENNReal.toReal_div,ENNReal.toReal_sub_of_le hr.le (by simp),ENNReal.toReal_one]
  exact he

/-- Restricting the moment sum to accepted outcomes cannot increase it.
    The multiplicative factor is exactly the normalization of the two
    stopped laws. -/
theorem retry_renyiMoment (p q : Sampler (Sum A Unit))
    (pp : Sampler.Progress (fun _ : Unit => p))
    (pq : Sampler.Progress (fun _ : Unit => q))
    (hp : p.law (.inr ()) < 1) (hq : q.law (.inr ()) < 1) (a : ℝ) :
    (∑' z : A, (Sampler.retry p pp).law z^a*(Sampler.retry q pq).law z^(1-a)) ≤
      ((1-p.law (.inr ()))⁻¹^a*(1-q.law (.inr ()))⁻¹^(1-a)) *
        (∑' z : Sum A Unit, p.law z^a*q.law z^(1-a)) := by
  let P : ℝ≥0∞ := 1-p.law (.inr ())
  let Q : ℝ≥0∞ := 1-q.law (.inr ())
  have hP : P⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hp))
  have hQ : Q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hq))
  have finite (s : Sampler (Sum A Unit)) (z : Sum A Unit) : s.law z ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (Sampler.law_le_one s z)
  change _ ≤ (P⁻¹^a*Q⁻¹^(1-a))*_
  calc
    _ = ∑' z : A, (P⁻¹^a*Q⁻¹^(1-a))*(p.law (.inl z)^a*q.law (.inl z)^(1-a)) := by
      apply tsum_congr
      intro z
      rw [retry_law_div p pp hp, retry_law_div q pq hq]
      change (p.law (.inl z)/P)^a*(q.law (.inl z)/Q)^(1-a) = _
      rw [div_eq_mul_inv,div_eq_mul_inv,
        ENNReal.mul_rpow_of_ne_top (finite p _) hP,
        ENNReal.mul_rpow_of_ne_top (finite q _) hQ]
      ac_rfl
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      apply mul_le_mul' le_rfl
      rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
      exact le_self_add

/-- Reverse-direction Hölder on accepted outcomes. This controls the
    ratio of acceptance probabilities independently of the requested
    output Rényi order. -/
theorem accepted_renyiMoment (p q : Sampler (Sum A Unit))
    (hp : p.Normalized) (hq : q.Normalized)
    (hrp : p.law (.inr ()) < 1) (hrq : q.law (.inr ()) < 1)
    (b : ℝ) (hb : 1 < b) :
    (1-q.law (.inr ()))^b*(1-p.law (.inr ()))^(1-b) ≤
      ∑' z : Sum A Unit, q.law z^b*p.law z^(1-b) := by
  have hf : (∑' z : A, p.law (.inl z)) ≠ ∞ := by
    rw [acceptedMass p hp hrp]
    exact ENNReal.sub_ne_top (by simp)
  rw [← acceptedMass p hp hrp,← acceptedMass q hq hrq]
  calc
    _ ≤ ∑' z : A, q.law (.inl z)^b*p.law (.inl z)^(1-b) :=
      renyiMoment_coarsen (fun z : A => q.law (.inl z))
        (fun z : A => p.law (.inl z)) b hb hf
    _ ≤ _ := by
      rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
      exact le_self_add

/-- Separate the forward moment and the reverse acceptance cost.
    Gamma is a public lower bound on the acceptance probability. -/
theorem conditioningFactor_le (P Q gamma M : ℝ≥0∞)
    (hP : P ≠ 0) (hPf : P ≠ ∞) (hQ : Q ≠ 0) (hQf : Q ≠ ∞)
    (hg : gamma ≤ P) (a b : ℝ) (ha : 1 < a) (hb : 1 < b)
    (hm : Q^b*P^(1-b) ≤ M) :
    P⁻¹^a*Q⁻¹^(1-a) ≤
      gamma⁻¹^(1+(a-1)/b)*M^((a-1)/b) := by
  let t : ℝ := (a-1)/b
  have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have hbt : b*t = a-1 := by
    dsimp [t]
    field_simp
  change _ ≤ gamma⁻¹^(1+t)*M^t
  calc
    _ = P⁻¹^(1+t)*(Q^b*P^(1-b))^t := by
      rw [ENNReal.inv_rpow,← ENNReal.rpow_neg,ENNReal.inv_rpow,
        ← ENNReal.rpow_neg,ENNReal.inv_rpow,← ENNReal.rpow_neg,
        ENNReal.mul_rpow_of_ne_top
          (ENNReal.rpow_ne_top_of_ne_zero hQ hQf)
          (ENNReal.rpow_ne_top_of_ne_zero hP hPf),
        ← ENNReal.rpow_mul,← ENNReal.rpow_mul,hbt]
      rw [show -(1-a) = a-1 by ring]
      rw [mul_left_comm (P^(-(1+t))) (Q^(a-1)),
        ← ENNReal.rpow_add _ _ hP hPf,
        show -(1+t)+(1-b)*t = -a by linarith [hbt],mul_comm]
    _ ≤ _ :=
      mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr hg) (by linarith))
        (ENNReal.rpow_le_rpow hm ht)

/-- Conditional Rényi accounting for arbitrary normalized one-step laws.
    The reverse moment may be queried at an independently chosen order. -/
theorem retry_renyi_bound (p q : Sampler (Sum A Unit))
    (pp : Sampler.Progress (fun _ : Unit => p))
    (pq : Sampler.Progress (fun _ : Unit => q))
    (hp : p.Normalized) (hq : q.Normalized)
    (hrp : p.law (.inr ()) < 1) (hrq : q.law (.inr ()) < 1)
    (gamma F R : ℝ≥0∞) (hg : gamma ≤ 1-p.law (.inr ()))
    (a b : ℝ) (ha : 1 < a) (hb : 1 < b)
    (hf : (∑' z, p.law z^a*q.law z^(1-a)) ≤ F)
    (hr : (∑' z, q.law z^b*p.law z^(1-b)) ≤ R) :
    (∑' z : A, (Sampler.retry p pp).law z^a*(Sampler.retry q pq).law z^(1-a)) ≤
      gamma⁻¹^(1+(a-1)/b)*R^((a-1)/b)*F := by
  apply (retry_renyiMoment p q pp pq hrp hrq a).trans
  apply mul_le_mul' _ hf
  exact conditioningFactor_le _ _ _ _
    (ne_of_gt (tsub_pos_of_lt hrp)) (ENNReal.sub_ne_top (by simp))
    (ne_of_gt (tsub_pos_of_lt hrq)) (ENNReal.sub_ne_top (by simp))
    hg a b ha hb ((accepted_renyiMoment p q hp hq hrp hrq b hb).trans hr)

/-- The one-step public coin and deterministic decision have no Rényi
    cost, even though the final conditioned release can amplify loss. -/
theorem geometricCandidateBody_renyiMoment (p q : Sampler A) (keep : A → Bool)
    (coin : Sampler Bool) (hp : p.Normalized) (hq : q.Normalized)
    (hc : coin.Normalized) (a : ℝ) (ha : 1 < a) :
    (∑' z, (geometricCandidateBody p keep coin).law z^a*
      (geometricCandidateBody q keep coin).law z^(1-a)) ≤
      ∑' z, p.law z^a*q.law z^(1-a) := by
  classical
  let f : Bool × A → Sum (Option A) Unit := fun ba => candidateTrial keep ba.1 ba.2
  have law_eq (s : Sampler A) :
      (geometricCandidateBody s keep coin).law = (Law.product coin.law s.law).push f := by
    funext z
    rw [geometricCandidateBody,Sampler.law_bind,Law.push,tsum_prod']
    apply tsum_congr
    intro b
    rw [Sampler.map,Sampler.law_bind,← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro x
    by_cases he : candidateTrial keep b x = z
    · simp [Law.product,f,Sampler.law_pure,he]
    · simp [f,Sampler.law_pure,he,Ne.symm he]
  rw [law_eq p,law_eq q]
  apply (renyiMoment_push _ _ (Law.product_probability _ _ hc hp)
    (Law.product_probability _ _ hc hq) f a ha).trans
  rw [renyiMoment_product _ _ _ _ a
    (fun z => ⟨ne_top_of_le_ne_top (by simp) (Sampler.law_le_one coin z),
      ne_top_of_le_ne_top (by simp) (Sampler.law_le_one coin z)⟩)
    (fun z => ⟨ne_top_of_le_ne_top (by simp) (Sampler.law_le_one p z),
      ne_top_of_le_ne_top (by simp) (Sampler.law_le_one q z)⟩)]
  have he : (∑' z, coin.law z^a*coin.law z^(1-a)) = 1 := by
    calc
      _ = ∑' z, coin.law z := by
        apply tsum_congr
        intro z
        by_cases hz : coin.law z = 0
        · simp [hz,ENNReal.zero_rpow_of_pos (show 0 < a by linarith)]
        · rw [← ENNReal.rpow_add _ _ hz
            (ne_top_of_le_ne_top (by simp) (Sampler.law_le_one coin z)),
            show a+(1-a) = 1 by ring,ENNReal.rpow_one]
      _ = 1 := hc
  rw [he,one_mul]

theorem geometricCandidate_renyi_bound (p q : Sampler A) (keep : A → Bool)
    (coin : Sampler Bool)
    (hc : ∀ c b d, coin.run c = some (b,d) → d.view.length < c.view.length)
    (hp : p.Normalized) (hq : q.Normalized) (hn : coin.Normalized)
    (hstop : coin.law false < 1)
    (F R : ℝ≥0∞) (a b : ℝ) (ha : 1 < a) (hb : 1 < b)
    (hf : (∑' z, p.law z^a*q.law z^(1-a)) ≤ F)
    (hr : (∑' z, q.law z^b*p.law z^(1-b)) ≤ R) :
    (∑' z, (geometricCandidate p keep coin hc).law z^a*
      (geometricCandidate q keep coin hc).law z^(1-a)) ≤
      (1-coin.law false)⁻¹^(1+(a-1)/b)*R^((a-1)/b)*F := by
  apply retry_renyi_bound _ _ _ _
    (geometricCandidateBody_normalized p keep coin hp hn)
    (geometricCandidateBody_normalized q keep coin hq hn)
    ((geometricCandidateBody_reject p keep coin).trans_lt hstop)
    ((geometricCandidateBody_reject q keep coin).trans_lt hstop)
    _ _ _ (tsub_le_tsub_left (geometricCandidateBody_reject p keep coin) 1) a b ha hb
  · exact (geometricCandidateBody_renyiMoment p q keep coin hp hq hn a ha).trans hf
  · exact (geometricCandidateBody_renyiMoment q p keep coin hq hp hn b hb).trans hr

/-- The reverse order optimization is independent of the output order.
    One search serves the entire forward batch. The returned witness
    retains the actual callback batch used to certify the chosen bound. -/
def conditionalReverseCandidate (b : RenyiRepresentation) (L : Rat) :
    Option (RenyiCandidate b) :=
  let l := Numerics.toFloat (Numerics.roundUp L)
  let score := fun (beta eps : Float) => ((beta-1)*eps+l)/beta
  bestRenyiCandidate (searchRenyi b #[score]) score

/-- Compute with rational arithmetic until the final directed conversion.
    L is a certified upper bound on log(mean). -/
def conditionalRenyiCost (L a b e f : Rat) : Rat :=
  max 0 (e+L/(a-1)+((b-1)*f+L)/b)

theorem conditionalRenyiCost_sound (mean L a b e f : Rat)
    (hL : (mean : ℝ) ≤ Real.exp (L : ℝ)) (ha : 1 < a) (hb : 1 < b) :
    (ENNReal.ofReal (mean : ℝ))^(1+((a : ℝ)-1)/(b : ℝ)) *
      (ENNReal.ofReal (Real.exp (((b : ℝ)-1)*(f : ℝ))))^(((a : ℝ)-1)/(b : ℝ)) *
      ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(e : ℝ))) ≤
      ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(conditionalRenyiCost L a b e f : ℝ))) := by
  let t : ℝ := ((a : ℝ)-1)/(b : ℝ)
  have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb' : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have hraw : (e : ℝ)+(L : ℝ)/((a : ℝ)-1)+
      (((b : ℝ)-1)*(f : ℝ)+(L : ℝ))/(b : ℝ) ≤
        (conditionalRenyiCost L a b e f : ℝ) := by
    exact_mod_cast (le_max_right (0 : Rat) (e+L/(a-1)+((b-1)*f+L)/b))
  calc
    _ ≤ (ENNReal.ofReal (Real.exp (L : ℝ)))^(1+t) *
        (ENNReal.ofReal (Real.exp (((b : ℝ)-1)*(f : ℝ))))^t *
        ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(e : ℝ))) :=
      mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hL)
        (by linarith)) le_rfl) le_rfl
    _ = ENNReal.ofReal (Real.exp ((L : ℝ)*(1+t) +
          (((b : ℝ)-1)*(f : ℝ))*t+((a : ℝ)-1)*(e : ℝ))) := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),← Real.exp_mul,← Real.exp_mul,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have he : (L : ℝ)*(1+t)+(((b : ℝ)-1)*(f : ℝ))*t+((a : ℝ)-1)*(e : ℝ) =
          ((a : ℝ)-1)*((e : ℝ)+(L : ℝ)/((a : ℝ)-1)+
            (((b : ℝ)-1)*(f : ℝ)+(L : ℝ))/(b : ℝ)) := by
        dsimp [t]
        field_simp [ne_of_gt (sub_pos.mpr ha'),ne_of_gt (show (0 : ℝ) < (b : ℝ) by linarith)]
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_left hraw (by linarith)

open FloatLib.Floats.Formats.BinaryInterchange

/-- A missing coordinate or reverse witness must never become a finite
    cost. The chosen reverse sample is reused across the forward batch. -/
def conditionalRenyiCurve (forward reverse : Curve) (mean : Rat) : Curve := fun xs =>
  let L := Numerics.logUpper mean
  let b : RenyiRepresentation := ⟨reverse,0,none⟩
  match forward xs, conditionalReverseCandidate b L with
  | some fs, some c =>
    match Model.toRat? c.sample.orders[c.index.val], Model.toRat? c.sample.values[c.index.val] with
    | some beta, some f =>
      if 1 < beta then
        some (Vector.ofFn fun i =>
          match Model.toRat? xs[i.val], Model.toRat? fs[i.val] with
          | some a, some e => Numerics.roundUp (conditionalRenyiCost L a beta e f)
          | _,_ => Model.posInf FloatFormat.binary64)
      else none
    | _,_ => none
  | _,_ => none

theorem conditionalRenyiCurve_sound (forward reverse : Curve) (mean : Rat)
    (p q : Sampler A) (keep : A → Bool) (coin : Sampler Bool)
    (hc : ∀ c b d, coin.run c = some (b,d) → d.view.length < c.view.length)
    (hp : p.Normalized) (hq : q.Normalized) (hn : coin.Normalized)
    (hstop : coin.law false < 1) (hm : 0 < mean)
    (hmean : (1-coin.law false)⁻¹ ≤ ENNReal.ofReal (mean : ℝ))
    (hf : RenyiCoreHolds forward p.law q.law)
    (hr : RenyiCoreHolds reverse q.law p.law) :
    RenyiCoreHolds (conditionalRenyiCurve forward reverse mean)
      (geometricCandidate p keep coin hc).law (geometricCandidate q keep coin hc).law := by
  refine ⟨fun z => ⟨ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ z),
    ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ z)⟩,?_⟩
  intro xs ys hy i a ha ha1
  let L := Numerics.logUpper mean
  let b : RenyiRepresentation := ⟨reverse,0,none⟩
  change (match forward xs, conditionalReverseCandidate b L with
    | some fs, some c =>
      match Model.toRat? c.sample.orders[c.index.val], Model.toRat? c.sample.values[c.index.val] with
      | some beta, some f =>
        if 1 < beta then some (Vector.ofFn fun j : Fin xs.size =>
          match Model.toRat? xs[j.val], Model.toRat? fs[j.val] with
          | some a, some e => Numerics.roundUp (conditionalRenyiCost L a beta e f)
          | _,_ => Model.posInf FloatFormat.binary64)
        else none
      | _,_ => none
    | _,_ => none) = some ys at hy
  cases hfs : forward xs with
  | none => simp [hfs] at hy
  | some fs =>
    cases hcs : conditionalReverseCandidate b L with
    | none => simp [hfs,hcs] at hy
    | some c =>
      cases hbeta : Model.toRat? c.sample.orders[c.index.val] with
      | none => simp [hfs,hcs,hbeta] at hy
      | some beta =>
        cases hfr : Model.toRat? c.sample.values[c.index.val] with
        | none => simp [hfs,hcs,hbeta,hfr] at hy
        | some f =>
          by_cases hb : 1 < beta
          · have hys : (Vector.ofFn fun j : Fin xs.size =>
                match Model.toRat? xs[j.val], Model.toRat? fs[j.val] with
                | some a, some e => Numerics.roundUp (conditionalRenyiCost L a beta e f)
                | _,_ => Model.posInf FloatFormat.binary64) = ys := by
              simpa [hfs,hcs,hbeta,hfr,hb] using hy
            have hyi : ys[i.val] = (match Model.toRat? fs[i.val] with
                | some e => Numerics.roundUp (conditionalRenyiCost L a beta e f)
                | none => Model.posInf FloatFormat.binary64) := by
              rw [← hys,Vector.getElem_ofFn,show Model.toRat? xs[i.val] = some a from ha]
              cases Model.toRat? fs[i.val] <;> rfl
            dsimp only
            rw [hyi]
            cases he : Model.toRat? fs[i.val] with
            | none =>
              refine ⟨Model.isNaN_posInf _,?_,?_⟩
              · rw [Model.toEReal_posInf _ (by decide)]
                exact le_top
              · intro g hg
                rw [Model.toEReal_posInf _ (by decide)] at hg
                simp at hg
            | some e =>
              let cost := conditionalRenyiCost L a beta e f
              refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),?_,?_⟩
              · exact (show (0 : EReal) ≤ ((cost : ℝ) : EReal) by
                  exact_mod_cast (le_max_left (0 : Rat) (e+L/(a-1)+((beta-1)*f+L)/beta))).trans
                    (Numerics.roundUp_sound cost)
              · intro g hg
                have hcost : (cost : ℝ) ≤ g := by
                  exact_mod_cast (Numerics.roundUp_sound cost).trans hg
                have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
                have hb' : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hb
                have hF := (hf.2 xs fs hfs i a ha ha1).2.2 (e : ℝ)
                  (decode_epsilon _ _ he).le
                have hR := (hr.2 c.sample.orders c.sample.values c.sample.evaluated
                  c.index beta hbeta hb).2.2 (f : ℝ) (decode_epsilon _ _ hfr).le
                calc
                  _ ≤ (1-coin.law false)⁻¹^(1+((a : ℝ)-1)/(beta : ℝ)) *
                      (ENNReal.ofReal (Real.exp (((beta : ℝ)-1)*(f : ℝ))))^(((a : ℝ)-1)/(beta : ℝ)) *
                      ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(e : ℝ))) :=
                    geometricCandidate_renyi_bound p q keep coin hc hp hq hn hstop
                      _ _ _ _ ha' hb' hF hR
                  _ ≤ _ := (mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow hmean
                    (by positivity)) le_rfl) le_rfl).trans
                      ((conditionalRenyiCost_sound mean L a beta e f
                        (Numerics.logUpper_sound mean hm) ha1 hb).trans
                          (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
                            (mul_le_mul_of_nonneg_left hcost (by linarith)))))
          · simp [hfs,hcs,hbeta,hfr,hb] at hy

/-- Preserve the existing pure certificate and add exact directional
    Rényi curves when both input directions support them. -/
theorem geometricCandidate_congr (p q : Sampler A) (keep : A → Bool) (coin : Sampler Bool)
    (hc : ∀ c b d, coin.run c = some (b,d) → d.view.length < c.view.length)
    (hstop : coin.law false < 1) (h : p.law = q.law) :
    (geometricCandidate p keep coin hc).law = (geometricCandidate q keep coin hc).law := by
  have hb : (geometricCandidateBody p keep coin).law = (geometricCandidateBody q keep coin).law := by
    funext z
    simp only [geometricCandidateBody,Sampler.map,Sampler.law_bind,h]
  funext z
  have he : ((geometricCandidate p keep coin hc).law z).toReal =
      ((geometricCandidate q keep coin hc).law z).toReal := by
    rw [geometricCandidate_law p keep coin hc hstop,
      geometricCandidate_law q keep coin hc hstop,hb]
  exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _))).symm.trans
    ((congrArg ENNReal.ofReal he).trans
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _))))

def geometricCandidateFullGuarantee (g : PrivacyGuarantee) (mean : Rat) : PrivacyGuarantee :=
  selectionPreserveZero g (
    let pure := geometricCandidateGuarantee g
    match g.forward.exactRenyi,g.reverse.exactRenyi with
    | some f,some r =>
      ⟨{ pure.forward with renyi := some ⟨conditionalRenyiCurve f r mean,0,none⟩ },
       { pure.reverse with renyi := some ⟨conditionalRenyiCurve r f mean,0,none⟩ }⟩
    | _,_ => pure)

theorem geometricCandidateFullGuarantee_sound (g : PrivacyGuarantee) (mean : Rat)
    (p q : Sampler A) (keep : A → Bool) (coin : Sampler Bool)
    (hc : ∀ c b d, coin.run c = some (b,d) → d.view.length < c.view.length)
    (hp : p.Normalized) (hq : q.Normalized) (hn : coin.Normalized)
    (hstop : coin.law false < 1) (hm : 0 < mean)
    (hmean : (1-coin.law false)⁻¹ ≤ ENNReal.ofReal (mean : ℝ))
    (hg : g.Holds p.law q.law) :
    (geometricCandidateFullGuarantee g mean).Holds
      (geometricCandidate p keep coin hc).law (geometricCandidate q keep coin hc).law := by
  have h := geometricCandidateGuarantee_sound g p q keep coin hc hp hq hn hstop hg
  unfold geometricCandidateFullGuarantee
  apply selectionPreserveZero_sound g _ p q _ _ hp hq hg (geometricCandidate_congr p q keep coin hc hstop)
  cases hf : g.forward.exactRenyi <;> cases hr : g.reverse.exactRenyi
  case some.some f r =>
    have hF := g.forward.exactRenyi_sound p.law q.law hg.1 hp hq f hf
    have hR := g.reverse.exactRenyi_sound q.law p.law hg.2 hq hp r hr
    refine ⟨⟨h.1.1,h.1.2.1,?_,h.1.2.2.2.1,h.1.2.2.2.2⟩,
      ⟨h.2.1,h.2.2.1,?_,h.2.2.2.2.1,h.2.2.2.2.2⟩⟩
    · intro b hb
      have he := Option.some.inj hb
      subst b
      simpa [RenyiRepresentation.Holds,WithMixture] using
        conditionalRenyiCurve_sound f r mean p q keep coin hc hp hq hn hstop hm hmean hF hR
    · intro b hb
      have he := Option.some.inj hb
      subst b
      simpa [RenyiRepresentation.Holds,WithMixture] using
        conditionalRenyiCurve_sound r f mean q p keep coin hc hq hp hn hstop hm hmean hR hF
  all_goals exact h

/-- Use exactly the reciprocal of the probability used by the sampler.
    No independently rounded mean is supplied to the accountant. -/
theorem stoppingCoin_mean (num den : Nat) (hd : 0 < den)
    (hn : 0 < num ∧ num ≤ den) :
    (1-(Sampler.bernoulliConsuming num den hd).law false)⁻¹ =
      ENNReal.ofReal (((den : Rat)/(num : Rat) : Rat) : ℝ) := by
  let coin := Sampler.bernoulliConsuming num den hd
  have hc := Sampler.bernoulliConsuming_normalized num den hd hn.2
  have hsum : coin.law true + coin.law false = 1 := by
    change (∑' b, coin.law b) = 1 at hc
    rwa [tsum_fintype,Fintype.sum_bool] at hc
  have ht : coin.law true = 1-coin.law false :=
    ENNReal.eq_sub_of_add_eq
      (ne_top_of_le_ne_top (by simp) (Sampler.law_le_one coin false)) hsum
  change (1-coin.law false)⁻¹ = _
  rw [← ht,Sampler.bernoulliConsuming_true num den hd hn.2,
    ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top den))
      (Or.inl (by exact_mod_cast Nat.ne_of_gt hd))]
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hn.1),
    ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]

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
    let mean : Rat := (den : Rat)/(num : Rat)
    have hm : 0 < mean := div_pos (by exact_mod_cast hd) (by exact_mod_cast hn.1)
    have hmean := stoppingCoin_mean num den hd hn
    { inputDomain := m.inputDomain
      inputMetric := m.inputMetric
      inputCompatible := m.inputCompatible
      eval := fun x => geometricCandidate (m.eval x) keep coin hc
      map := fun d => geometricCandidateFullGuarantee (m.map d) mean
      normalized := fun x hx => geometricCandidate_normalized _ _ _ _
        (m.normalized x hx) hnorm hr
      private' := fun x y d hx hy hxy => geometricCandidateFullGuarantee_sound _ mean _ _ _ _ _
        (m.normalized x hx) (m.normalized y hy) hnorm hr hm hmean.le
        (m.private' x y d hx hy hxy) }

open FloatLib.Floats.Formats.BinaryInterchange

/-- Resolve the exact geometric stop probability from a rational mean. -/
def makeGeometricCandidateAtMean [Domain D] [Metric M] [MetricSpace D M]
    (m : VerifiedMeasurement D M A) (keep : A → Bool) (mean : Rat) :
    Option (VerifiedMeasurement D M (Option A)) :=
  if mean < 1 then none else
    if h : 0 < mean.num.toNat ∧ 0 < mean.den ∧ mean.den ≤ mean.num.toNat then
      some (makeGeometricCandidate m keep mean.den mean.num.toNat h.1 h.2)
    else none

def candidatePasses (minScore score : Float) : Bool :=
  !score.isNaN && decide (minScore ≤ score)

/-- Geometric threshold selection for scored, otherwise arbitrary releases.
    The mean is an upper bound, never a deterministic invocation cap. -/
def makeSelectPrivateCandidateAtLeast [Domain D] [Metric M] [MetricSpace D M]
    (m : VerifiedMeasurement D M (Float × A)) (mean minScore : Float) :
    Option (VerifiedMeasurement D M (Option (Float × A))) :=
  match Model.toRat? (Numerics.ofFloat mean), Model.toRat? (Numerics.ofFloat minScore) with
  | some r,some _ => makeGeometricCandidateAtMean m (fun a => candidatePasses minScore a.1) r
  | _,_ => none

end OpenDP
