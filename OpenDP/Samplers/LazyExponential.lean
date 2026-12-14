module

public import OpenDP.Samplers.LazyUniform
public import OpenDP.Samplers.CKS20

@[expose] public section

open scoped ENNReal
namespace OpenDP.Compact.Sampler

set_option warningAsError true

/-- A fresh comparison uniform necessarily needs at least one byte:
    its initial interval is [0,1), and the target lies in [0,1]. -/
theorem lazyFresh_consumes (m : Nat) (hm : 0 < m) (square : Bool)
    (x : UniformPrefix) (c : Cursor) (z : Bool × TrialState) (d : Cursor)
    (h : (lazyTrial m square UniformPrefix.empty x).run c = some (z,d)) :
    d.view.length < c.view.length := by
  have hl : x.lower < 1 := by
    have hd := x.den_pos
    unfold UniformPrefix.lower
    apply (div_lt_iff₀ (by exact_mod_cast hd : (0 : Rat) < blockSize x.length)).2
    rw [one_mul]
    exact_mod_cast x.digits.isLt
  have h0 : 0 ≤ x.lower := by unfold UniformPrefix.lower; positivity
  have hu : 0 < x.upper := by
    unfold UniformPrefix.upper
    have hd : (0 : Rat) < blockSize x.length := by exact_mod_cast x.den_pos
    exact div_pos (by positivity) hd
  have hnone : lazyTrialDecision m square UniformPrefix.empty x = none := by
    have he0 : UniformPrefix.empty.lower = 0 := by
      change (0 : Rat)/1 = 0
      norm_num
    have he1 : UniformPrefix.empty.upper = 1 := by
      change ((0 : Rat)+1)/1 = 1
      norm_num
    have hm1 : (1 : Rat) ≤ m := by exact_mod_cast hm
    unfold lazyTrialDecision
    rw [he0,he1,mul_one,mul_zero]
    have hlo : (if square then x.lower*x.lower else x.lower) < (m : Rat) := by
      cases square
      · exact hl.trans_le hm1
      · have hs : x.lower*x.lower ≤ x.lower := by
          simpa using mul_le_mul_of_nonneg_right hl.le h0
        exact (hs.trans_lt hl).trans_le hm1
    have hhi : 0 < (if square then x.upper*x.upper else x.upper) := by
      cases square
      · exact hu
      · exact mul_pos hu hu
    rw [ite_eq_right (not_le_of_gt hlo),ite_eq_right (not_le_of_gt hhi)]
  change loopRun (lazyTrialBody m square) (lazyTrialProgress m square)
    (UniformPrefix.empty,x) c = some (z,d) at h
  rw [loopRun_eq] at h
  have hb : ∀ a e, (lazyTrialBody m square (UniformPrefix.empty,x)).run c =
      some (a,e) → e.view.length < c.view.length := by
    intro a e he
    simp only [lazyTrialBody,hnone] at he
    exact bind_left_consumes (pair byte byte)
      (fun t => pure (Sum.inr (UniformPrefix.empty.append t.1,x.append t.2) :
        Sum (Bool × TrialState) TrialState))
      (fun c z d h => bind_left_consumes byte (fun a => byte.bind fun b => pure (a,b))
        (fun _ _ _ h => Cursor.read_progress (by simpa only [run_byte] using h)) c z d h) c a e he
  split at h
  next => contradiction
  next a e he =>
    cases h
    exact hb _ _ he
  next t e he =>
    obtain ⟨used,hu,_⟩ := (lazyTrial m square t.1 t.2).causal e z d h
    have hle : d.view.length ≤ e.view.length := by rw [hu,List.length_append]; omega
    exact hle.trans_lt (hb _ _ he)

/-- Return the failure counter and the updated latent prefix. Retaining
    the counter internally makes its distribution a finite product;
    parity is only a deterministic map afterwards. -/
abbrev LazyCountState := Nat × UniformPrefix

def lazyCountTrial (square : Bool) (s : LazyCountState) : Sampler (Bool × TrialState) :=
  lazyTrial (if square then 2*(s.1+1) else s.1+1) square UniformPrefix.empty s.2

def lazyCountNext (s : LazyCountState) (z : Bool × TrialState) :
    Sum LazyCountState LazyCountState :=
  if z.1 then .inr (s.1+1,z.2.2) else .inl (s.1,z.2.2)

def lazyCountBody (square : Bool) (s : LazyCountState) : Sampler (Sum LazyCountState LazyCountState) :=
  map (lazyCountNext s) (lazyCountTrial square s)

theorem lazyCountProgress (square : Bool) : Progress (lazyCountBody square) := by
  intro s c t d h
  exact bind_left_consumes (lazyCountTrial square s)
    (fun z => pure (lazyCountNext s z))
    (lazyFresh_consumes _ (by cases square <;> simp) square s.2) c (.inr t) d h

def lazyCountFrom (square : Bool) (s : LazyCountState) : Sampler LazyCountState :=
  loop (lazyCountBody square) (lazyCountProgress square) s

theorem lazyCountFrom_step (square : Bool) (s : LazyCountState) (c : Cursor) :
    (lazyCountFrom square s).run c =
      ((lazyCountTrial square s).run c >>= fun (z,d) =>
        if z.1 then (lazyCountFrom square (s.1+1,z.2.2)).run d
        else some ((s.1,z.2.2),d)) := by
  change loopRun _ (lazyCountProgress square) s c = _
  rw [loopRun_eq]
  cases hr : (lazyCountTrial square s).run c with
  | none =>
    have hb : (lazyCountBody square s).run c = none := by
      unfold lazyCountBody map
      simp only [run_bind,run_pure]
      simp [hr]
    rw [hb]
    rfl
  | some r =>
    obtain ⟨⟨b,t⟩,d⟩ := r
    have hb : (lazyCountBody square s).run c = some (lazyCountNext s (b,t),d) := by
      unfold lazyCountBody map
      simp only [run_bind,run_pure]
      simp [hr]
    cases b <;> rw [hb] <;> rfl

theorem lazyCountFrom_ge (square : Bool) (s : LazyCountState) (c : Cursor)
    (a : LazyCountState) (d : Cursor)
    (h : (lazyCountFrom square s).run c = some (a,d)) : s.1 ≤ a.1 := by
  rw [lazyCountFrom_step] at h
  cases hr : (lazyCountTrial square s).run c with
  | none => simp [hr] at h
  | some r =>
    obtain ⟨⟨b,t⟩,e⟩ := r
    cases b
    · have he : (s.1,t.2) = a ∧ e = d := by simpa [hr] using h
      have hfirst := congrArg (fun a : LazyCountState => a.1) he.1
      exact le_of_eq hfirst
    · have he : (lazyCountFrom square (s.1+1,t.2)).run e = some (a,d) := by
        simpa [hr] using h
      exact (Nat.le_succ _).trans (lazyCountFrom_ge square (s.1+1,t.2) e a d he)
termination_by c.view.length
decreasing_by
  exact lazyFresh_consumes _ (by cases square <;> simp) square s.2 c (true,t) e hr

theorem lazyCountFrom_below (square : Bool) (s a : LazyCountState)
    (h : a.1 < s.1) : (lazyCountFrom square s).law a = 0 := by
  unfold law Sampling.denote
  apply tsum_eq_zero_iff.mpr
  intro u
  exfalso
  have hu := u.property
  change viewResult ((lazyCountFrom square s).run (cursor u.val)) = some (a,[]) at hu
  cases hr : (lazyCountFrom square s).run (cursor u.val) with
  | none => simp [hr,viewResult] at hu
  | some r =>
    obtain ⟨v,d⟩ := r
    simp only [hr,viewResult,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hu
    exact (not_lt_of_ge (lazyCountFrom_ge square s (cursor u.val) v d hr))
      (hu.1.symm ▸ h)

/-- Density of the terminal prefix, with a specified failure counter. -/
noncomputable def lazyCountDensity (square : Bool) (s : LazyCountState) (n : Nat) (w : ℝ) :
    ℝ≥0∞ :=
  ∑' p : UniformPrefix, (lazyCountFrom square s).law (n,p) * p.density w

/-- The real parameter to the shared exponential factory. -/
noncomputable def lazyParameter (square : Bool) (w : ℝ) : ℝ :=
  if square then w*w/2 else w

theorem lazyCountDensity_step (square : Bool) (s : LazyCountState) (n : Nat)
    (w : ℝ) :
    lazyCountDensity square s n w =
      (if n = s.1 then ∑' t : TrialState,
        (lazyCountTrial square s).law (false,t)*t.2.density w else 0) +
      ∑' t : TrialState, (lazyCountTrial square s).law (true,t) *
        lazyCountDensity square (s.1+1,t.2) n w := by
  classical
  let coin := lazyCountTrial square s
  let next (t : TrialState) := lazyCountFrom square (s.1+1,t.2)
  have hpoint (p : UniformPrefix) :
      (lazyCountFrom square s).law (n,p) =
        (∑' t : TrialState, coin.law (false,t)*(pure (s.1,t.2)).law (n,p)) +
        ∑' t : TrialState, coin.law (true,t)*(next t).law (n,p) := by
    have he := loop_map_law (lazyCountTrial square) lazyCountNext
      (lazyCountProgress square) s (n,p)
    change (lazyCountFrom square s).law (n,p) = _ at he
    rw [he,tsum_prod',tsum_fintype,Fintype.sum_bool]
    change (∑' t : TrialState, coin.law (true,t)*(next t).law (n,p)) +
      (∑' t : TrialState, coin.law (false,t)*(pure (s.1,t.2)).law (n,p)) = _
    exact add_comm _ _
  unfold lazyCountDensity
  simp_rw [hpoint,add_mul,tsum_add]
  congr 1
  · simp_rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    by_cases hn : n = s.1
    · subst n
      rw [ite_eq_left rfl]
      apply tsum_congr
      intro t
      rw [tsum_eq_single t.2]
      · simp [law_pure,coin]
      · intro p hp
        simp [law_pure,hp]
    · rw [ite_eq_right hn]
      simp [law_pure,hn]
  · simp_rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    apply tsum_congr
    intro t
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro p
    exact mul_assoc _ _ _

/-- Integrate the fresh comparison variable in either branch of the
    recurrence. This coefficient is independent of the prefix length. -/
theorem lazyCountTrial_density (square : Bool) (s : LazyCountState) (b : Bool)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (∑' t : TrialState, (lazyCountTrial square s).law (b,t)*t.2.density w) =
      ENNReal.ofReal (if b then lazyParameter square w/(s.1+1)
        else 1-lazyParameter square w/(s.1+1))*s.2.density w := by
  have h := lazyTrial_marginal (if square then 2*(s.1+1) else s.1+1)
    (by cases square <;> simp) square s.2 b w hw0 hw1
  unfold lazyCountTrial
  rw [h]
  cases square <;> cases b <;> simp [lazyParameter,div_div,mul_comm]

/-- Probability of exactly j successes, conditional on a fixed latent
    real. Written as a finite product instead of a recursive law. -/
noncomputable def lazyStopWeight (a : ℝ) (k : Nat) : Nat → ℝ≥0∞
  | 0 => ENNReal.ofReal (1-a/(k+1))
  | j+1 => ENNReal.ofReal (a/(k+1)) * lazyStopWeight a (k+1) j

theorem lazyCountDensity_exact (square : Bool) (s : LazyCountState) (j : Nat)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    lazyCountDensity square s (s.1+j) w =
      lazyStopWeight (lazyParameter square w) s.1 j * s.2.density w := by
  induction j generalizing s with
  | zero =>
    rw [Nat.add_zero,lazyCountDensity_step,ite_eq_left rfl,
      lazyCountTrial_density square s false w hw0 hw1,lazyStopWeight]
    have hz (t : TrialState) :
        lazyCountDensity square (s.1+1,t.2) s.1 w = 0 := by
      unfold lazyCountDensity
      have hz' (p : UniformPrefix) :
          (lazyCountFrom square (s.1+1,t.2)).law (s.1,p) = 0 :=
        lazyCountFrom_below square (s.1+1,t.2) (s.1,p) (by omega)
      simp [hz']
    simp [hz]
  | succ j ih =>
    rw [lazyCountDensity_step,ite_eq_right (by omega : s.1+(j+1) ≠ s.1),
      zero_add,lazyStopWeight]
    have he (t : TrialState) :
        lazyCountDensity square (s.1+1,t.2) (s.1+(j+1)) w =
          lazyStopWeight (lazyParameter square w) (s.1+1) j * t.2.density w := by
      rw [show s.1+(j+1) = s.1+1+j by omega]
      exact ih (s.1+1,t.2)
    simp_rw [he]
    calc
      _ = (∑' t : TrialState, (lazyCountTrial square s).law (true,t)*t.2.density w) *
          lazyStopWeight (lazyParameter square w) (s.1+1) j := by
        rw [← ENNReal.tsum_mul_right]
        apply tsum_congr
        intro t
        ac_rfl
      _ = _ := by
        rw [lazyCountTrial_density square s true w hw0 hw1]
        ac_rfl

/-- Closed form for the probability of stopping after exactly j
    successful trials. All dependence on the prefix was eliminated in
    lazyCountDensity_exact. -/
theorem lazyStopWeight_formula (a : ℝ) (ha : 0 ≤ a) (_ha' : a ≤ 1)
    (k j : Nat) :
    lazyStopWeight a k j = ENNReal.ofReal
      (a^j * (k.factorial : ℝ) / ((k+j).factorial : ℝ) *
        (1-a/((k+j : Nat)+1 : ℝ))) := by
  induction j generalizing k with
  | zero => simp [lazyStopWeight,ne_of_gt (show (0 : ℝ) < k.factorial by positivity)]
  | succ j ih =>
    rw [lazyStopWeight,ih,← ENNReal.ofReal_mul (by positivity : 0 ≤ a/((k : ℝ)+1))]
    congr 1
    have hk : (k : ℝ)+1 ≠ 0 := by positivity
    have he : k+1+j = k+(j+1) := by omega
    rw [he,Nat.factorial_succ]
    push_cast
    rw [pow_succ]
    field_simp

/-- Specialize the stopping-count identity at the first trial. This is
    the difference of consecutive exponential-series terms. -/
theorem lazyStopWeight_zero (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (j : Nat) :
    lazyStopWeight a 0 j =
      ENNReal.ofReal (a^j/(j.factorial : ℝ) - a^(j+1)/((j+1).factorial : ℝ)) := by
  rw [lazyStopWeight_formula a ha ha',Nat.zero_add]
  congr 1
  simp only [Nat.factorial_zero,Nat.cast_one,mul_one,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,pow_succ]
  have hj : (j : ℝ)+1 ≠ 0 := by positivity
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The lazy exponential Bernoulli factory for exp(-X) or exp(-X²/2).
    Every continuation keeps the same latent variable. -/
def lazyExpCoin (square : Bool) (x : UniformPrefix) : Sampler (Bool × UniformPrefix) :=
  map (fun (k,p) => (k % 2 == 0,p)) (lazyCountFrom square (0,x))

/-- The nonnegative stopping probabilities telescope to one, while
    summing the even stopping probabilities gives the alternating
    exponential series. -/
theorem lazyStopWeight_sums (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∑' j : Nat, lazyStopWeight a 0 j) = 1 ∧
    (∑' j : Nat, lazyStopWeight a 0 (2*j)) =
      ENNReal.ofReal (Real.exp (-a)) := by
  let t (j : Nat) : ℝ := a^j/(j.factorial : ℝ)
  let d (j : Nat) := t j - t (j+1)
  let u (j : Nat) : ℝ := (-a)^j/(j.factorial : ℝ)
  have ht : HasSum t (Real.exp a) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp a
  have hu : HasSum u (Real.exp (-a)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-a)
  have ht' : Summable (fun j => t (j+1)) :=
    ht.summable.comp_injective (by intro m n h; dsimp at h; omega)
  have hd : Summable d := ht.summable.sub ht'
  have hnonneg (j : Nat) : 0 ≤ d j := by
    have hden : 0 < (j.factorial : ℝ) := by positivity
    have hj : 0 < (j : ℝ)+1 := by positivity
    have hratio : a/((j : ℝ)+1) ≤ 1 :=
      (div_le_iff₀ hj).2 (by linarith)
    have he : t (j+1) = t j * (a/((j : ℝ)+1)) := by
      dsimp [t]
      rw [pow_succ,Nat.factorial_succ]
      push_cast
      rw [div_mul_div_comm]
      ring
    dsimp [d]
    rw [he]
    exact sub_nonneg.mpr (by
      simpa using mul_le_mul_of_nonneg_left hratio (show 0 ≤ t j by dsimp [t]; positivity))
  have hw (j : Nat) : lazyStopWeight a 0 j = ENNReal.ofReal (d j) :=
    lazyStopWeight_zero a ha ha' j
  constructor
  · simp_rw [hw]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hd]
    change ENNReal.ofReal (∑' j : Nat, (t j - t (j+1))) = 1
    have hsub : (∑' j : Nat, (t j - t (j+1))) = (∑' j, t j) - (∑' j, t (j+1)) :=
      ht.summable.tsum_sub ht'
    rw [hsub]
    have he := tsum_eq_zero_add' ht'
    have ht0 : t 0 = 1 := by simp [t]
    rw [he,ht0,add_sub_cancel_right,ENNReal.ofReal_one]
  · simp_rw [hw]
    have hinj : Function.Injective (fun j : Nat => 2*j) := by intro m n h; dsimp at h; omega
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => hnonneg (2*j))
      (hd.comp_injective hinj)]
    congr 1
    have hpair (j : Nat) : d (2*j) = u (2*j) + u (2*j+1) := by
      dsimp [d,u,t]
      have hp : (-a)^(2*j) = a^(2*j) := by rw [pow_mul,pow_mul,neg_sq]
      have hp' : (-a)^(2*j+1) = -(a^(2*j+1)) := by
        rw [pow_succ,pow_succ,hp]
        ring
      rw [hp,hp']
      ring
    have hEven := hu.summable.comp_injective hinj
    have hOdd := hu.summable.comp_injective
      (show Function.Injective (fun j : Nat => 2*j+1) by intro m n h; dsimp at h; omega)
    simp_rw [hpair]
    calc
      _ = (∑' j, u (2*j)) + (∑' j, u (2*j+1)) := hEven.tsum_add hOdd
      _ = ∑' j, u j := tsum_even_add_odd hEven hOdd
      _ = _ := hu.tsum_eq

/-- The failure parity is a deterministic map of the stopping counter;
    the latent prefix density is unchanged by this map. -/
theorem lazyExpCoin_density (square : Bool) (x : UniformPrefix)
    (b : Bool) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (∑' p : UniformPrefix, (lazyExpCoin square x).law (b,p)*p.density w) =
      (if b then ENNReal.ofReal (Real.exp (-lazyParameter square w))
        else 1-ENNReal.ofReal (Real.exp (-lazyParameter square w))) * x.density w := by
  classical
  let a := lazyParameter square w
  have ha : 0 ≤ a := by cases square <;> dsimp [a,lazyParameter] <;> positivity
  have ha' : a ≤ 1 := by
    cases square
    · exact hw1
    · change w*w/2 ≤ 1
      nlinarith [mul_nonneg hw0 (sub_nonneg.mpr hw1)]
  obtain ⟨htotal,heven⟩ := lazyStopWeight_sums a ha ha'
  let q (k : Nat) := lazyStopWeight a 0 k
  have hodd : (∑' k : Nat, q (2*k+1)) = 1-ENNReal.ofReal (Real.exp (-a)) := by
    have he := tsum_even_add_odd
      (f := q) CompleteLattice.summable CompleteLattice.summable
    change (∑' k, q (2*k)) = _ at heven
    change (∑' k, q k) = 1 at htotal
    rw [htotal,heven] at he
    exact ENNReal.eq_sub_of_add_eq (by simp) (by rwa [add_comm])
  have hcount (k : Nat) :
      lazyCountDensity square (0,x) k w = q k*x.density w := by
    simpa [q,a] using lazyCountDensity_exact square (0,x) k w hw0 hw1
  calc
    _ = ∑' k : Nat, (if b = (k % 2 == 0) then 1 else 0) *
        lazyCountDensity square (0,x) k w := by
      simp only [lazyExpCoin,map,law_bind,law_pure]
      simp_rw [← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      rw [tsum_prod']
      apply tsum_congr
      intro k
      unfold lazyCountDensity
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro t
      rw [tsum_eq_single t]
      · by_cases hb : b = (k % 2 == 0) <;> simp [hb]
      · intro p hp
        simp [hp]
    _ = (∑' k : Nat, if b = (k % 2 == 0) then q k else 0)*x.density w := by
      rw [← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro k
      rw [hcount]
      by_cases hb : b = (k % 2 == 0) <;> simp [hb]
    _ = _ := by
      have he := tsum_even_add_odd
        (f := fun k : Nat => if b = (k % 2 == 0) then q k else 0)
        CompleteLattice.summable CompleteLattice.summable
      rw [← he]
      have h0 (k : Nat) : (2*k)%2 = 0 := by omega
      have h1 (k : Nat) : (2*k+1)%2 = 1 := by omega
      change (∑' k, q (2*k)) = _ at heven
      cases b <;> simp [h0,h1,heven,hodd,a]

/-- Integrating a mixture of prefix densities recovers its total mass. -/
theorem prefixDensity_integral (q : UniformPrefix → ℝ≥0∞) :
    MeasureTheory.lintegral MeasureTheory.volume (fun w => ∑' p, q p*p.density w) =
      ∑' p, q p := by
  have hm (p : UniformPrefix) :
      AEMeasurable (fun w : ℝ => q p*p.density w) MeasureTheory.volume :=
    (measurable_const.mul p.measurable_density).aemeasurable
  rw [MeasureTheory.lintegral_tsum hm]
  apply tsum_congr
  intro p
  rw [MeasureTheory.lintegral_const_mul (q p) p.measurable_density,p.density_integral,mul_one]

theorem UniformPrefix.density_outside (p : UniformPrefix) (w : ℝ)
    (h : ¬ (0 ≤ w ∧ w ≤ 1)) : p.density w = 0 := by
  have hn : ¬ p.contains w := by
    intro hc
    have hb := (p.contains_bounds w).1 hc
    exact h ⟨p.lower_nonneg.trans hb.1,hb.2.le.trans p.upper_le_one⟩
  simp [UniformPrefix.density,hn]

/-- The exponential coin terminates almost surely, including when its
    input prefix was selected by earlier comparisons. -/
theorem lazyExpCoin_normalized (square : Bool) (x : UniformPrefix) :
    (lazyExpCoin square x).Normalized := by
  let q := lazyExpCoin square x
  have he (w : ℝ) :
      (∑' p : UniformPrefix, (q.law (true,p)+q.law (false,p))*p.density w) =
        x.density w := by
    by_cases h : 0 ≤ w ∧ w ≤ 1
    · simp_rw [add_mul,tsum_add]
      rw [show (∑' p : UniformPrefix, q.law (true,p)*p.density w) =
          ENNReal.ofReal (Real.exp (-lazyParameter square w))*x.density w from
          lazyExpCoin_density square x true w h.1 h.2,
        show (∑' p : UniformPrefix, q.law (false,p)*p.density w) =
          (1-ENNReal.ofReal (Real.exp (-lazyParameter square w)))*x.density w from
          lazyExpCoin_density square x false w h.1 h.2,← add_mul]
      have ha : 0 ≤ lazyParameter square w := by
        cases square
        · exact h.1
        · change 0 ≤ w*w/2
          exact div_nonneg (mul_nonneg h.1 h.1) (by norm_num)
      have hb : ENNReal.ofReal (Real.exp (-lazyParameter square w)) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith))
      rw [add_comm,tsub_add_cancel_of_le hb,one_mul]
    · simp [UniformPrefix.density_outside _ _ h]
  change (∑' z, q.law z) = 1
  rw [tsum_prod',tsum_fintype,Fintype.sum_bool,← tsum_add]
  have hi := congrArg (MeasureTheory.lintegral MeasureTheory.volume) (funext he)
  rw [prefixDensity_integral,x.density_integral] at hi
  exact hi

end OpenDP.Compact.Sampler
