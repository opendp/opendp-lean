module

public import OpenDP.Protocols

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP

/-- The residual mass after subtracting a dominated good protocol, before
    dividing by the positive mixture weight. -/
noncomputable def Protocol.residualWeight (p : Protocol X Q A) (x : X)
    (v : Protocol Y Q A) (y : Y) (delta : Rat) (h : History Q A) : ℝ≥0∞ :=
  p.prefixWeight x h - (1-slack delta)*v.prefixWeight y h

/-- Subtraction preserves prefix consistency under pointwise domination.
    This works for infinite discrete response spaces by cancellation of
    finite nonnegative mass, rather than subtraction of infinite sums. -/
theorem Protocol.residualWeight_sum (p : Protocol X Q A) (x : X)
    (v : Protocol Y Q A) (y : Y) (delta : Rat)
    (hdom : ∀ h, (1-slack delta)*v.prefixWeight y h ≤ p.prefixWeight x h)
    (h : History Q A) (q : Q) :
    (∑' a, p.residualWeight x v y delta ((q,a)::h)) =
      p.residualWeight x v y delta h := by
  let c := 1-slack delta
  have hg : (∑' a, c*v.prefixWeight y ((q,a)::h)) = c*v.prefixWeight y h := by
    rw [ENNReal.tsum_mul_left,v.prefixWeight_sum]
  have hf : c*v.prefixWeight y h ≠ ∞ :=
    ne_top_of_le_ne_top (ne_top_of_le_ne_top (by simp) (p.prefixWeight_le_one x h)) (hdom h)
  change (∑' a, (p.prefixWeight x ((q,a)::h)-c*v.prefixWeight y ((q,a)::h))) =
    p.prefixWeight x h-c*v.prefixWeight y h
  rw [sum_dominated_residual _ _ (by rw [hg]; exact hf) (fun a => hdom ((q,a)::h)),
    p.prefixWeight_sum,hg]

/-- Normalize residual weights using the original mixture probability. -/
theorem Protocol.residualWeight_nil (p : Protocol X Q A) (x : X)
    (v : Protocol Y Q A) (y : Y) (delta : Rat) (hd1 : delta ≤ 1) :
    p.residualWeight x v y delta [] = slack delta := by
  have hs : slack delta ≤ 1 := by
    unfold slack
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hd1)
  have hfin : 1-slack delta ≠ ∞ := ne_top_of_le_ne_top (by simp) tsub_le_self
  have hsum : (1-slack delta)+slack delta = 1 := tsub_add_cancel_of_le hs
  have hsum' : (1-slack delta)+(1-(1-slack delta)) = 1 := by
    rw [add_comm]
    exact tsub_add_cancel_of_le tsub_le_self
  have he := (ENNReal.add_right_inj hfin).mp (hsum'.trans hsum.symm)
  simpa [Protocol.residualWeight,p.prefixWeight_nil,v.prefixWeight_nil] using he

/-- Conditional response distribution obtained from consistent prefix
    weights. At unreachable histories the response is arbitrary. -/
noncomputable def prefixKernel (w : History Q A → ℝ≥0∞) (fallback : A)
    (h : History Q A) (q : Q) : Law A :=
  if w h = 0 then Law.dirac fallback else
    fun a => (w h)⁻¹*w ((q,a)::h)

theorem prefixKernel_probability (w : History Q A → ℝ≥0∞) (fallback : A)
    (hs : ∀ h q, (∑' a, w ((q,a)::h)) = w h)
    (hf : ∀ h, w h ≠ ∞) (h : History Q A) (q : Q) :
    (prefixKernel w fallback h q).IsProbability := by
  by_cases hz : w h = 0
  · rw [prefixKernel,ite_eq_left hz]
    exact Law.dirac_probability _
  · rw [prefixKernel,ite_eq_right hz]
    change (∑' a, (w h)⁻¹*w ((q,a)::h)) = 1
    rw [ENNReal.tsum_mul_left,hs h q,ENNReal.inv_mul_cancel hz (hf h)]

theorem prefixKernel_weight (w : History Q A → ℝ≥0∞) (fallback : A)
    (hs : ∀ h q, (∑' a, w ((q,a)::h)) = w h)
    (hf : ∀ h, w h ≠ ∞) (h : History Q A) (q : Q) (a : A) :
    w h * prefixKernel w fallback h q a = w ((q,a)::h) := by
  by_cases hz : w h = 0
  · have he : w ((q,a)::h) ≤ w h := by
      exact (le_tsum (fun b : A => w ((q,b)::h)) a).trans_eq (hs h q)
    rw [hz] at he
    rw [hz,zero_mul,nonpos_iff_eq_zero.mp he]
  · rw [prefixKernel,ite_eq_right hz]
    exact ENNReal.mul_inv_cancel_left hz (hf h)

/-- Realize consistent normalized prefix weights by retaining the public
    history as the hidden protocol state. No finite support is required. -/
noncomputable def Protocol.ofPrefixWeights (w : X → History Q A → ℝ≥0∞)
    (fallback : A) (hs : ∀ x h q, (∑' a, w x ((q,a)::h)) = w x h)
    (hf : ∀ x h, w x h ≠ ∞) : Protocol X Q A where
  State := History Q A
  init _ := Law.dirac []
  step x h q := (prefixKernel (w x) fallback h q).push fun a => ((q,a)::h,a)
  init_probability _ := Law.dirac_probability _
  step_probability x h q := Law.push_probability _
    (prefixKernel_probability (w x) fallback (hs x) (hf x) h q) _

private theorem prefixStep_point (w : History Q A → ℝ≥0∞) (fallback : A)
    (h t : History Q A) (q : Q) (a : A) :
    (prefixKernel w fallback h q).push (fun b => ((q,b)::h,b)) (t,a) =
      Law.dirac ((q,a)::h) t * prefixKernel w fallback h q a := by
  classical
  unfold Law.push
  rw [tsum_eq_single a]
  · by_cases ht : t = (q,a)::h
    · subst t
      simp [Law.dirac]
    · have ht' : (q,a)::h ≠ t := Ne.symm ht
      simp [Law.dirac,ht,ht']
  · intro b hb
    simp [hb]

/-- The realized state is the prescribed history, with exactly its
    prescribed weight. -/
theorem Protocol.ofPrefixWeights_state (w : X → History Q A → ℝ≥0∞)
    (fallback : A) (hs : ∀ x h q, (∑' a, w x ((q,a)::h)) = w x h)
    (hf : ∀ x h, w x h ≠ ∞) (h0 : ∀ x, w x [] = 1)
    (x : X) (h t : History Q A) :
    (Protocol.ofPrefixWeights w fallback hs hf).prefixState x h t =
      Law.dirac h t * w x h := by
  classical
  induction h generalizing t with
  | nil =>
    change Law.dirac [] t = Law.dirac [] t * w x []
    rw [h0,mul_one]
  | cons qa h ih =>
    obtain ⟨q,a⟩ := qa
    change (∑' s : History Q A,
      (Protocol.ofPrefixWeights w fallback hs hf).prefixState x h s *
        (prefixKernel (w x) fallback s q).push (fun b => ((q,b)::s,b)) (t,a)) = _
    calc
      _ = ∑' s : History Q A, (Law.dirac h s * w x h) *
          (prefixKernel (w x) fallback s q).push (fun b => ((q,b)::s,b)) (t,a) := by
        apply tsum_congr
        intro s
        rw [ih s]
      _ = _ := by
        rw [tsum_eq_single h]
        · rw [prefixStep_point]
          have hd : Law.dirac h h = 1 := by simp [Law.dirac]
          rw [hd,one_mul,← mul_assoc,mul_comm (w x h),mul_assoc,
            prefixKernel_weight (w x) fallback (hs x) (hf x)]
        · intro s hne
          simp [Law.dirac,hne]

theorem Protocol.ofPrefixWeights_weight (w : X → History Q A → ℝ≥0∞)
    (fallback : A) (hs : ∀ x h q, (∑' a, w x ((q,a)::h)) = w x h)
    (hf : ∀ x h, w x h ≠ ∞) (h0 : ∀ x, w x [] = 1)
    (x : X) (h : History Q A) :
    (Protocol.ofPrefixWeights w fallback hs hf).prefixWeight x h = w x h := by
  change (∑' t : History Q A,
    (Protocol.ofPrefixWeights w fallback hs hf).prefixState x h t) = _
  calc
    _ = ∑' t : History Q A, Law.dirac h t * w x h :=
      tsum_congr (Protocol.ofPrefixWeights_state w fallback hs hf h0 x h)
    _ = _ := by
      rw [ENNReal.tsum_mul_right,
        show (∑' t : History Q A, Law.dirac h t) = 1 from Law.dirac_probability h,
        one_mul]

/-- Linear relations between prefix weights hold for the views of every
    analyst at every finite horizon. -/
theorem Protocol.prefixRun_linear (p : Protocol X Q A) (x : X)
    (v : Protocol Y Q A) (y : Y) (w : Protocol Z Q A) (z : Z)
    (c d : ℝ≥0∞)
    (he : ∀ h, p.prefixWeight x h = c*v.prefixWeight y h+d*w.prefixWeight z h)
    (analyst : Analyst Q A) (n : Nat) (h out : History Q A) :
    p.prefixRun x analyst n h out =
      c*v.prefixRun y analyst n h out+d*w.prefixRun z analyst n h out := by
  classical
  rw [p.prefixRun_leaf,v.prefixRun_leaf,w.prefixRun_leaf]
  by_cases hl : transcriptLeaf analyst n h out
  · simpa only [hl,ite_true] using he out
  · simp [hl]

theorem Protocol.view_linear (p : Protocol X Q A) (x : X)
    (v : Protocol Y Q A) (y : Y) (w : Protocol Z Q A) (z : Z)
    (c d : ℝ≥0∞)
    (he : ∀ h, p.prefixWeight x h = c*v.prefixWeight y h+d*w.prefixWeight z h)
    (analyst : Analyst Q A) (n : Nat) (out : History Q A) :
    p.view x analyst n out =
      c*v.view y analyst n out+d*w.view z analyst n out :=
  p.prefixRun_linear x v y w z c d he analyst n [] out

/-- Explicit good and residual protocols, fixed for every analyst and
    horizon. The residual protocol need not be constructed for composition. -/
def Protocol.ExplicitMixture.{uq, us} {Q : Type uq} (p : Protocol.{uq, us} X Q A) (x y : X) (delta : Rat)
    (core : Law (History Q A) → Law (History Q A) → Prop) : Prop :=
  0 ≤ delta ∧ delta < 1 ∧
    ∃ (v : Protocol.{uq, us} Bool Q A) (w : Protocol.{uq, uq} Bool Q A), ∀ analyst n,
      p.view x analyst n = Law.mixture delta (v.view false analyst n) (w.view false analyst n) ∧
      p.view y analyst n = Law.mixture delta (v.view true analyst n) (w.view true analyst n) ∧
      core (v.view false analyst n) (v.view true analyst n)

/-- Dominated normalized protocols have identical prefix weights. This
    handles zero slack without dividing by zero. -/
theorem Protocol.prefixWeight_eq_of_dominated (p : Protocol X Q A) (x : X)
    (v : Protocol Y Q A) (y : Y)
    (hdom : ∀ h, v.prefixWeight y h ≤ p.prefixWeight x h)
    (h : History Q A) : p.prefixWeight x h = v.prefixWeight y h := by
  have hd : ∀ h, (1-slack 0)*v.prefixWeight y h ≤ p.prefixWeight x h := by
    intro h
    simpa [slack] using hdom h
  have hz : ∀ h, p.residualWeight x v y 0 h = 0 := by
    intro h
    induction h with
    | nil => rw [p.residualWeight_nil x v y 0 (by decide)]; simp [slack]
    | cons qa h ih =>
      obtain ⟨q,a⟩ := qa
      have hle := (le_tsum (fun b : A => p.residualWeight x v y 0 ((q,b)::h)) a).trans_eq
        (p.residualWeight_sum x v y 0 hd h q)
      rw [ih] at hle
      exact nonpos_iff_eq_zero.mp hle
  have he : p.prefixWeight x h - v.prefixWeight y h = 0 := by
    simpa [Protocol.residualWeight,slack] using hz h
  exact le_antisymm (tsub_eq_zero_iff_le.mp he) (hdom h)

/-- The manuscript's sufficient condition for a mixture decomposition.
    One residual protocol works for both inputs and every analyst. -/
theorem Protocol.explicitMixture_of_prefixDomination {X A : Type} {Q : Type} (p : Protocol.{0, 0} X Q A) (x y : X)
    (v : Protocol.{0, 0} Bool Q A) (delta : Rat) (fallback : A)
    (core : Law (History Q A) → Law (History Q A) → Prop)
    (hd : 0 ≤ delta) (hd1 : delta < 1)
    (hx : ∀ h, (1-slack delta)*v.prefixWeight false h ≤ p.prefixWeight x h)
    (hy : ∀ h, (1-slack delta)*v.prefixWeight true h ≤ p.prefixWeight y h)
    (hc : ∀ analyst n, core (v.view false analyst n) (v.view true analyst n)) :
    p.ExplicitMixture x y delta core := by
  refine ⟨hd,hd1,v,?_⟩
  by_cases hz : delta = 0
  · have h₀ := p.prefixWeight_eq_of_dominated x v false
        (fun h => by simpa [hz,slack] using hx h)
    have h₁ := p.prefixWeight_eq_of_dominated y v true
        (fun h => by simpa [hz,slack] using hy h)
    refine ⟨v,fun analyst n => ⟨?_,?_,hc analyst n⟩⟩
    · funext out
      exact p.view_linear x v false v false (1-slack delta) (slack delta)
        (fun h => by rw [h₀ h]; simp [hz,slack]) analyst n out
    · funext out
      exact p.view_linear y v true v true (1-slack delta) (slack delta)
        (fun h => by rw [h₁ h]; simp [hz,slack]) analyst n out
  have hs0 : slack delta ≠ 0 := by
    unfold slack
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by exact_mod_cast (lt_of_le_of_ne hd (Ne.symm hz))))
  have hsf : slack delta ≠ ∞ := by simp [slack]
  let input : Bool → X := fun b => if b then y else x
  have hdom : ∀ b h, (1-slack delta)*v.prefixWeight b h ≤ p.prefixWeight (input b) h := by
    intro b h
    cases b
    · exact hx h
    · exact hy h
  let w : Bool → History Q A → ℝ≥0∞ := fun b h =>
    (slack delta)⁻¹*p.residualWeight (input b) v b delta h
  have hsum : ∀ b h q, (∑' a, w b ((q,a)::h)) = w b h := by
    intro b h q
    change (∑' a, (slack delta)⁻¹*p.residualWeight (input b) v b delta ((q,a)::h)) = _
    rw [ENNReal.tsum_mul_left,p.residualWeight_sum (input b) v b delta (hdom b)]
  have hf : ∀ b h, w b h ≠ ∞ := by
    intro b h
    apply ENNReal.mul_ne_top (by simp [hs0])
    exact ne_top_of_le_ne_top (by simp)
      (le_trans tsub_le_self (p.prefixWeight_le_one (input b) h))
  have h0 : ∀ b, w b [] = 1 := by
    intro b
    change (slack delta)⁻¹*p.residualWeight (input b) v b delta [] = 1
    rw [p.residualWeight_nil (input b) v b delta hd1.le,ENNReal.inv_mul_cancel hs0 hsf]
  let bad := Protocol.ofPrefixWeights w fallback hsum hf
  have he : ∀ b h, p.prefixWeight (input b) h =
      (1-slack delta)*v.prefixWeight b h+slack delta*bad.prefixWeight b h := by
    intro b h
    rw [Protocol.ofPrefixWeights_weight w fallback hsum hf h0]
    change _ = (1-slack delta)*v.prefixWeight b h+
      slack delta*((slack delta)⁻¹*p.residualWeight (input b) v b delta h)
    rw [ENNReal.mul_inv_cancel_left hs0 hsf]
    unfold Protocol.residualWeight
    rw [add_comm]
    exact (tsub_add_cancel_of_le (hdom b h)).symm
  refine ⟨bad,fun analyst n => ⟨?_,?_,hc analyst n⟩⟩
  · funext out
    exact p.view_linear x v false bad false (1-slack delta) (slack delta)
      (he false) analyst n out
  · funext out
    exact p.view_linear y v true bad true (1-slack delta) (slack delta)
      (he true) analyst n out

/-- The primary certificate is equivalent to a full mechanism-level
    mixture on inhabited answer types. Residual reconstruction is only
    needed for this equivalence, not for composing certificates. -/
theorem Protocol.strongMixture_iff_explicit {Q : Type} (p : Protocol.{0, 0} X Q A)
    (x y : X) (delta : Rat) (fallback : A)
    (core : Law (History Q A) → Law (History Q A) → Prop) :
    p.StrongMixture x y delta core ↔ p.ExplicitMixture x y delta core := by
  constructor
  · intro h
    obtain ⟨v,hx,hy,hc⟩ := Protocol.StrongMixture.prefixDomination p x y delta core h
    exact p.explicitMixture_of_prefixDomination x y v delta fallback core h.1 h.2.1 hx hy hc
  · rintro ⟨hd,hd1,v,w,hvw⟩
    refine ⟨hd,hd1,v,fun analyst n => ?_⟩
    obtain ⟨hx,hy,hc⟩ := hvw analyst n
    refine ⟨?_,?_,hc⟩
    · intro out
      rw [hx]
      exact le_add_right le_rfl
    · intro out
      rw [hy]
      exact le_add_right le_rfl

end OpenDP
