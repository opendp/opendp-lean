module

public import OpenDP.PLD.Grid

@[expose] public section

open scoped ENNReal

namespace OpenDP.PLD

noncomputable def overlap (p q : Law A) (c : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x,min (p x) (c*q x)

theorem overlap_le_one (p q : Law A) (hp : p.IsProbability) (c : ℝ≥0∞) :
    overlap p q c ≤ 1 := by
  rw [← hp]
  exact tsum_le_tsum fun _ => min_le_left _ _

theorem overlap_mono (p q : Law A) (a b : ℝ≥0∞) (h : a ≤ b) :
    overlap p q a ≤ overlap p q b :=
  tsum_le_tsum fun _ => min_le_min le_rfl (mul_le_mul' h le_rfl)

theorem overlap_concave (p q : Law A) (lo hi a b : ℝ≥0∞) (hab : a+b=1) :
    a*overlap p q lo+b*overlap p q hi ≤ overlap p q (a*lo+b*hi) := by
  unfold overlap
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← tsum_add]
  apply tsum_le_tsum
  intro x
  apply le_min
  · calc
      _ ≤ a*p x+b*p x := add_le_add (mul_le_mul' le_rfl (min_le_left _ _))
        (mul_le_mul' le_rfl (min_le_left _ _))
      _ = _ := by rw [← add_mul,hab,one_mul]
  · calc
      _ ≤ a*(lo*q x)+b*(hi*q x) := add_le_add (mul_le_mul' le_rfl (min_le_right _ _))
        (mul_le_mul' le_rfl (min_le_right _ _))
      _ = _ := by rw [add_mul,mul_assoc,mul_assoc]

/-- The finite candidate's overlap is affine between adjacent positive
    likelihood ratios. Singular atoms have zero overlap. -/
theorem overlap_affine (u v : Law B) (lo hi a b : ℝ≥0∞)
    (hlohi : lo ≤ hi) (hab : a+b=1)
    (hcut : ∀ y, u y ≤ lo*v y ∨ hi*v y ≤ u y) :
    overlap u v (a*lo+b*hi) = a*overlap u v lo+b*overlap u v hi := by
  have hlow : lo ≤ a*lo+b*hi := by
    calc
      lo = a*lo+b*lo := by rw [← add_mul,hab,one_mul]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl hlohi)
  have hhigh : a*lo+b*hi ≤ hi := by
    calc
      _ ≤ a*hi+b*hi := add_le_add (mul_le_mul' le_rfl hlohi) le_rfl
      _ = _ := by rw [← add_mul,hab,one_mul]
  unfold overlap
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← tsum_add]
  apply tsum_congr
  intro y
  rcases hcut y with h | h
  · rw [min_eq_left h,min_eq_left (h.trans (mul_le_mul' hlohi le_rfl)),
      min_eq_left (h.trans (mul_le_mul' hlow le_rfl)),← add_mul,hab,one_mul]
  · rw [min_eq_right h,min_eq_right ((mul_le_mul' hlohi le_rfl).trans h),
      min_eq_right ((mul_le_mul' hhigh le_rfl).trans h),add_mul,mul_assoc,mul_assoc]

/-- A finite threshold inside an interval is a convex combination of its
    endpoints. Express the coefficients in real arithmetic to avoid
    extended-real subtraction corner cases. -/
theorem interpolateThreshold (lo c hi : ℝ≥0∞)
    (hlo : lo ≤ c) (hhi : c ≤ hi) (hlt : lo < hi) (hf : hi ≠ ∞) :
    ∃ a b : ℝ≥0∞, a+b=1 ∧ c=a*lo+b*hi := by
  have hlf := ne_top_of_le_ne_top hf (hlo.trans hhi)
  have hcf := ne_top_of_le_ne_top hf hhi
  have h1 := (ENNReal.toReal_le_toReal hlf hcf).2 hlo
  have h2 := (ENNReal.toReal_le_toReal hcf hf).2 hhi
  have h3 := (ENNReal.toReal_lt_toReal hlf hf).2 hlt
  let a := (hi.toReal-c.toReal)/(hi.toReal-lo.toReal)
  let b := (c.toReal-lo.toReal)/(hi.toReal-lo.toReal)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3.le)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h3.le)
  have hsum : a+b=1 := by dsimp [a,b]; field_simp; ring
  have hmix : c.toReal=a*lo.toReal+b*hi.toReal := by
    dsimp [a,b]
    field_simp
    ring
  refine ⟨ENNReal.ofReal a,ENNReal.ofReal b,?_,?_⟩
  · rw [← ENNReal.ofReal_add ha hb,hsum,ENNReal.ofReal_one]
  · calc
      c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hcf).symm
      _ = ENNReal.ofReal (a*lo.toReal+b*hi.toReal) := by rw [hmix]
      _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg ha ENNReal.toReal_nonneg)
          (mul_nonneg hb ENNReal.toReal_nonneg),ENNReal.ofReal_mul ha,
          ENNReal.ofReal_mul hb,ENNReal.ofReal_toReal hlf,ENNReal.ofReal_toReal hf]

/-- Checking a finite pair at its own likelihood-ratio knots suffices
    for domination at all real thresholds. There is no assumption on how
    the candidate was computed (e.g. hull or numerical optimization). -/
theorem dominates_of_knots [Fintype B] (p q : Law A) (u v : Law B)
    (hp : p.IsProbability) (hu : u.IsProbability) (hv : v.IsProbability)
    (h : ∀ y, v y ≠ 0 →
      (∑' x,(p x-(u y/v y)*q x)) ≤ ∑' z,(u z-(u y/v y)*v z)) :
    Law.HockeyStickLE p q u v := by
  classical
  let knots : Finset ℝ≥0∞ := insert 0
    ((Finset.univ.filter fun y : B => v y ≠ 0).image fun y => u y/v y)
  have huf (y : B) : u y ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) ((le_tsum u y).trans_eq hu)
  have hvf (y : B) : v y ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) ((le_tsum v y).trans_eq hv)
  have hmem (y : B) (hy : v y ≠ 0) : u y/v y ∈ knots := by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,rfl⟩
  have hfinite (k : ℝ≥0∞) (hk : k ∈ knots) : k ≠ ∞ := by
    rcases Finset.mem_insert.mp hk with rfl | hk
    · simp
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hk
      exact ENNReal.div_ne_top (huf y) (Finset.mem_filter.mp hy).2
  have hendpoint (k : ℝ≥0∞) (hk : k ∈ knots) : overlap u v k ≤ overlap p q k := by
    rcases Finset.mem_insert.mp hk with rfl | hk
    · simp [overlap]
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hk
      have hh := h y (Finset.mem_filter.mp hy).2
      rw [hockeyStick_eq_overlap _ _ hp,hockeyStick_eq_overlap _ _ hu] at hh
      exact (ENNReal.sub_le_sub_iff_left (overlap_le_one _ _ hu _) (by simp)).mp hh
  intro c hc
  rw [hockeyStick_eq_overlap _ _ hp,hockeyStick_eq_overlap _ _ hu]
  apply tsub_le_tsub_left
  change overlap u v c ≤ overlap p q c
  let lower := knots.filter fun k => k ≤ c
  have hlne : lower.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,bot_le⟩⟩
  let lo := lower.max' hlne
  have hlmem := Finset.mem_filter.mp (Finset.max'_mem lower hlne)
  let upper := knots.filter fun k => c < k
  by_cases hupper : upper.Nonempty
  · let hi := upper.min' hupper
    have hhmem := Finset.mem_filter.mp (Finset.min'_mem upper hupper)
    have hcut (y : B) : u y ≤ lo*v y ∨ hi*v y ≤ u y := by
      by_cases hy : v y = 0
      · right; simp [hy]
      have hk := hmem y hy
      by_cases hr : u y/v y ≤ c
      · left
        exact (ENNReal.div_le_iff hy (hvf y)).mp
          (Finset.le_max' lower _ (Finset.mem_filter.mpr ⟨hk,hr⟩))
      · right
        exact (ENNReal.le_div_iff_mul_le (Or.inl hy) (Or.inl (hvf y))).mp
          (Finset.min'_le upper _ (Finset.mem_filter.mpr ⟨hk,lt_of_not_ge hr⟩))
    obtain ⟨a,b,hab,he⟩ := interpolateThreshold lo c hi hlmem.2 hhmem.2.le
      (hlmem.2.trans_lt hhmem.2) (hfinite hi hhmem.1)
    rw [he,overlap_affine _ _ _ _ _ _ (hlmem.2.trans hhmem.2.le) hab hcut]
    exact (add_le_add (mul_le_mul' le_rfl (hendpoint lo hlmem.1))
      (mul_le_mul' le_rfl (hendpoint hi hhmem.1))).trans
      (overlap_concave _ _ _ _ _ _ hab)
  · have he : overlap u v c = overlap u v lo := by
      apply tsum_congr
      intro y
      by_cases hy : v y = 0
      · simp [hy]
      have hk := hmem y hy
      have hle : u y/v y ≤ c := by
        by_contra hn
        exact hupper ⟨_,Finset.mem_filter.mpr ⟨hk,lt_of_not_ge hn⟩⟩
      have hl := (ENNReal.div_le_iff hy (hvf y)).mp
        (Finset.le_max' lower _ (Finset.mem_filter.mpr ⟨hk,hle⟩))
      rw [min_eq_left hl,min_eq_left (hl.trans (mul_le_mul' hlmem.2 le_rfl))]
    exact he.le.trans ((hendpoint lo hlmem.1).trans (overlap_mono _ _ _ _ hlmem.2))

/-- Check only occupied bins. The exact reference checker is independent
    of the hull algorithm. It can be replaced by a verified prefix/suffix
    sweep without changing the certificate. -/
def State.Certifies {g : Grid} (a : State g) (samples : Array Rat) : Prop :=
  a.Valid ∧ samples.size = g.size ∧
  ∀ i : Fin g.size, a.masses[i.val]! ≠ 0 →
    min 1 samples[i.val]! ≤ a.deltaAt false (g.ratio i.val)

instance {g : Grid} (a : State g) (samples : Array Rat) : Decidable (a.Certifies samples) :=
  inferInstanceAs (Decidable (a.Valid ∧ samples.size = g.size ∧
    ∀ i : Fin g.size, a.masses[i.val]! ≠ 0 →
      min 1 samples[i.val]! ≤ a.deltaAt false (g.ratio i.val)))

/-- Natural indices for the prefix/suffix sweep. -/
def State.massAt {g : Grid} (a : State g) (reverse : Bool) (i : Nat) : Rat :=
  let p : Rat := (a.masses[i]! : Rat)/g.scale
  if reverse then p/g.ratio i else p

def State.prefixMass {g : Grid} (a : State g) (reverse : Bool) (n : Nat) : Rat :=
  ∑ i ∈ Finset.range n, a.massAt reverse i

theorem State.prefixMass_size {g : Grid} (a : State g) (reverse : Bool) :
    a.prefixMass reverse g.size = a.total reverse := by
  unfold State.prefixMass State.total
  exact (Fin.sum_univ_eq_sum_range (a.massAt reverse) g.size).symm

theorem Grid.ratio_mono (g : Grid) {i j : Nat} (h : i ≤ j) :
    g.ratio i ≤ g.ratio j := by
  unfold Grid.ratio
  apply zpow_le_zpow_right₀ g.base_gt.le
  omega

theorem State.massAt_nonneg {g : Grid} (a : State g) (r : Bool) (i : Nat) :
    0 ≤ a.massAt r i := by
  unfold State.massAt
  split
  · exact div_nonneg (by positivity) (g.ratio_pos _).le
  · positivity

/-- At a grid knot the common overlap is a P prefix plus a scaled Q
    suffix. The equality includes zero-mass bins and both end knots. -/
theorem State.deltaAt_knot {g : Grid} (a : State g) (i : Fin g.size) :
    a.deltaAt false (g.ratio i.val) =
      max 0 (1-a.prefixMass false (i.val+1) -
        g.ratio i.val*(a.total true-a.prefixMass true (i.val+1))) := by
  let k := i.val+1
  let t := g.ratio i.val
  let p := a.massAt false
  let q := a.massAt true
  have hq (j : Nat) : q j = p j/g.ratio j := rfl
  have hp (j : Nat) : 0 ≤ p j := a.massAt_nonneg false j
  have he (j : Nat) (hj : j ≤ i.val) : min (p j) (t*q j) = p j := by
    rw [min_eq_left]
    rw [hq, ← mul_div_assoc]
    apply (le_div_iff₀ (g.ratio_pos j)).mpr
    rw [mul_comm (p j)]
    exact mul_le_mul_of_nonneg_right (g.ratio_mono hj) (hp j)
  have hl (j : Nat) (hj : i.val ≤ j) : min (p j) (t*q j) = t*q j := by
    rw [min_eq_right]
    rw [hq,← mul_div_assoc]
    apply (div_le_iff₀ (g.ratio_pos j)).mpr
    rw [mul_comm (p j)]
    exact mul_le_mul_of_nonneg_right (g.ratio_mono hj) (hp j)
  have hk : k ≤ g.size := i.isLt
  have hs : k+(g.size-k) = g.size := Nat.add_sub_of_le hk
  have htotal : a.total true =
      a.prefixMass true k + ∑ j ∈ Finset.range (g.size-k), q (k+j) := by
    rw [← a.prefixMass_size true]
    unfold State.prefixMass
    change (∑ j ∈ Finset.range g.size,q j) = _
    conv_lhs => rw [← hs,Finset.sum_range_add]
  have hsum : (∑ j : Fin g.size,min (a.finiteMass false j)
        (t*a.finiteMass true j)) =
      a.prefixMass false k+t*(a.total true-a.prefixMass true k) := by
    change (∑ j : Fin g.size,min (p j.val) (t*q j.val)) = _
    rw [Fin.sum_univ_eq_sum_range (fun j => min (p j) (t*q j))]
    conv_lhs => rw [← hs,Finset.sum_range_add]
    rw [htotal,add_sub_cancel_left,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      exact he j (by have := Finset.mem_range.mp hj; dsimp [k] at *; omega)
    · apply Finset.sum_congr rfl
      intro j _
      exact hl _ (by dsimp [k]; omega)
  unfold State.deltaAt
  change max 0 (1-∑ j : Fin g.size,min (a.finiteMass false j)
    (t*a.finiteMass true j)) = _
  rw [hsum]
  congr 1
  ring

/-- A tail-recursive sweep; update the two partial masses once per bin.
    Only the arithmetic operation count is linear: exact rational
    operand sizes still depend on the grid. -/
def State.checkFrom {g : Grid} (a : State g) (samples : Array Rat)
    (i : Nat) (p q : Rat) : Nat → Bool
  | 0 => true
  | n+1 =>
    let p' := p+a.massAt false i
    let q' := q-a.massAt true i
    if a.masses[i]! = 0 ∨ min 1 samples[i]! ≤ max 0 (1-p'-g.ratio i*q') then
      a.checkFrom samples (i+1) p' q' n
    else false

theorem State.checkFrom_sound {g : Grid} (a : State g) (samples : Array Rat)
    (n i : Nat) (hi : i+n ≤ g.size)
    (h : a.checkFrom samples i (a.prefixMass false i)
      (a.total true-a.prefixMass true i) n = true) :
    ∀ j : Fin g.size, i ≤ j.val → j.val < i+n →
      a.masses[j.val]! ≠ 0 → min 1 samples[j.val]! ≤ a.deltaAt false (g.ratio j.val) := by
  induction n generalizing i with
  | zero => intro j hj hj' _; omega
  | succ n ih =>
    have hp : a.prefixMass false (i+1) = a.prefixMass false i+a.massAt false i :=
      Finset.sum_range_succ _ _
    have hq : a.prefixMass true (i+1) = a.prefixMass true i+a.massAt true i :=
      Finset.sum_range_succ _ _
    have hq' : a.total true-a.prefixMass true i-a.massAt true i =
        a.total true-a.prefixMass true (i+1) := by rw [hq]; ring
    simp only [State.checkFrom,← hp,hq'] at h
    split at h
    next hc =>
      intro j hj hj' hm
      by_cases he : j.val = i
      · rw [a.deltaAt_knot,he]
        exact hc.resolve_left (by simpa [he] using hm)
      · exact ih (i+1) (by omega) h j (by omega) (by omega) hm
    next => contradiction

def State.checkKnots {g : Grid} (a : State g) (samples : Array Rat) : Bool :=
  a.checkFrom samples 0 0 (a.total true) g.size

theorem State.checkKnots_sound {g : Grid} (a : State g) (samples : Array Rat)
    (h : a.checkKnots samples = true) :
    ∀ i : Fin g.size, a.masses[i.val]! ≠ 0 →
      min 1 samples[i.val]! ≤ a.deltaAt false (g.ratio i.val) := by
  have h' : a.checkFrom samples 0 (a.prefixMass false 0)
      (a.total true-a.prefixMass true 0) g.size = true := by
    simpa [State.prefixMass,State.checkKnots] using h
  intro i hm
  exact a.checkFrom_sound samples g.size 0 (by simp) h' i (Nat.zero_le _) (by simpa using i.isLt) hm

/-- The same certificate check is used to construct PLDs and to test
    whether an existing PLD dominates a new source profile. -/
def State.checkCertificate {g : Grid} (a : State g) (samples : Array Rat) : Bool :=
  decide (a.Valid ∧ samples.size = g.size ∧ a.checkKnots samples = true)

theorem State.checkCertificate_sound {g : Grid} (a : State g) (samples : Array Rat)
    (h : a.checkCertificate samples = true) : a.Certifies samples := by
  have hc := of_decide_eq_true h
  exact ⟨hc.1,hc.2.1,a.checkKnots_sound samples hc.2.2⟩

def State.ofCertifiedSamples (g : Grid) (samples : Array Rat) : Option (State g) := do
  let a ← State.ofSamples g samples
  if a.checkCertificate samples then some a else none

theorem State.ofCertifiedSamples_certificate (g : Grid) (samples : Array Rat) (a : State g)
    (h : State.ofCertifiedSamples g samples = some a) : a.Certifies samples := by
  unfold State.ofCertifiedSamples at h
  cases he : State.ofSamples g samples with
  | none => simp [he] at h
  | some b =>
    simp only [he,Option.bind_some] at h
    by_cases hb : b.checkCertificate samples = true
    · simp [hb] at h
      subst a
      exact b.checkCertificate_sound samples hb
    · simp [hb] at h

/-- The checked candidate dominates the source pair, regardless of the
    numerical method that selected its hull. The only trusted inputs are
    the certified upper bounds at the requested grid thresholds. -/
theorem State.dominates_of_grid {g : Grid} (a : State g)
    (ha : a.Valid) (p q : Law A) (hp : p.IsProbability)
    (hs : ∀ i : Fin g.size, a.masses[i.val]! ≠ 0 →
      (∑' x,(p x-slack (g.ratio i.val)*q x)) ≤
        ∑' y,((a.law false) y-slack (g.ratio i.val)*(a.law true) y)) :
    Law.HockeyStickLE p q (a.law false) (a.law true) := by
  apply dominates_of_knots p q (a.law false) (a.law true) hp
    (a.law_probability ha false) (a.law_probability ha true)
  intro y hy
  have hz : ∀ y : Fin g.size ⊕ Bool, (a.law false) y = 0 →
      (∑' x,(p x-((a.law false) y/(a.law true) y)*q x)) ≤
        ∑' z,((a.law false) z-((a.law false) y/(a.law true) y)*(a.law true) z) := by
    intro y h
    simp only [h,ENNReal.zero_div,zero_mul,tsub_zero]
    exact hp.le.trans_eq (a.law_probability ha false).symm
  cases y with
  | inl i =>
    have hm : a.masses[i.val]! ≠ 0 := by
      intro h
      apply hy
      simp [State.law,State.finiteMass,h,slack]
    let m : Rat := (a.masses[i.val]! : Rat)/g.scale
    let t := g.ratio i.val
    have ht : 0 < t := g.ratio_pos _
    have hmpos : 0 < m := by
      unfold m
      exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hm) (by exact_mod_cast g.scale_pos)
    have hrat : (a.law false) (.inl i)/(a.law true) (.inl i) = slack t := by
      change slack m / slack (m/t) = slack t
      unfold slack
      rw [← ENNReal.ofReal_div_of_pos (by exact_mod_cast div_pos hmpos ht)]
      push_cast
      congr 1
      have hm' : (m : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hmpos)
      have ht' : (t : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast ht)
      field_simp
    rw [hrat]
    exact hs i hm
  | inr b =>
    cases b
    · exact False.elim (hy (by simp [State.law]))
    · exact hz _ (by simp [State.law])

theorem State.Certifies.sound {g : Grid} (a : State g) (samples : Array Rat)
    (ha : a.Certifies samples) (p q : Law A) (hp : p.IsProbability)
    (hs : ∀ i : Fin g.size,
      (∑' x,(p x-slack (g.ratio i.val)*q x)) ≤ slack samples[i.val]!) :
    Law.HockeyStickLE p q (a.law false) (a.law true) := by
  apply a.dominates_of_grid ha.1 p q hp
  intro i hm
  let t := g.ratio i.val
  have ht : 0 < t := g.ratio_pos _
  have hdelta := State.deltaAt_sound a ha.1 false t ht.le
  change (∑' x : Fin g.size ⊕ Bool, ((a.law false) x-slack t*(a.law true) x)) = _ at hdelta
  rw [hdelta]
  have hb := ha.2.2 i hm
  have hd : (∑' x,(p x-slack t*q x)) ≤ 1 := by
    rw [← hp]
    exact tsum_le_tsum fun _ => tsub_le_self
  have hc : slack (min 1 samples[i.val]!) = min 1 (slack samples[i.val]!) := by
    unfold slack
    rw [Rat.cast_min,Rat.cast_one]
    rcases le_total (samples[i.val]! : ℝ) 1 with h | h
    · rw [min_eq_right h,min_eq_right (by simpa using ENNReal.ofReal_le_ofReal h)]
    · rw [min_eq_left h,min_eq_left (by simpa using ENNReal.ofReal_le_ofReal h),ENNReal.ofReal_one]
  apply (le_min hd (hs i)).trans
  rw [← hc]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hb)
theorem State.ofCertifiedSamples_sound {g : Grid} (samples : Array Rat) (a : State g)
    (ha : State.ofCertifiedSamples g samples = some a)
    (p q : Law A) (hp : p.IsProbability)
    (hs : ∀ i : Fin g.size,
      (∑' x,(p x-slack (g.ratio i.val)*q x)) ≤ slack samples[i.val]!) :
    Law.HockeyStickLE p q (a.law false) (a.law true) :=
  State.Certifies.sound a samples (State.ofCertifiedSamples_certificate g samples a ha) p q hp hs

/-- The rational and extended-real overlap operations agree on
    nonnegative masses. -/
theorem slack_mul (x y : Rat) (hx : 0 ≤ x) :
    slack (x*y) = slack x*slack y := by
  unfold slack
  rw [Rat.cast_mul,ENNReal.ofReal_mul (by exact_mod_cast hx)]

theorem slack_min (x y : Rat) : slack (min x y) = min (slack x) (slack y) := by
  have mono (a b : Rat) (h : a ≤ b) : slack a ≤ slack b :=
    ENNReal.ofReal_le_ofReal (by exact_mod_cast h)
  rcases le_total x y with h | h
  · rw [min_eq_left h,min_eq_left (mono _ _ h)]
  · rw [min_eq_right h,min_eq_right (mono _ _ h)]

theorem slack_sum {I : Type} [Fintype I] (f : I → Rat) (hf : ∀ i, 0 ≤ f i) :
    (∑ i,slack (f i)) = slack (∑ i,f i) := by
  unfold slack
  push_cast
  rw [ENNReal.ofReal_sum_of_nonneg]
  intro i _
  exact_mod_cast hf i

/-- Interpret a product pair's overlap using only its nonsingular bins.
    All discarded mass lies on mutually singular atoms. -/
theorem State.product_overlap {g : Grid} (a b : State g) (t : Rat) (ht : 0 ≤ t) :
    overlap ((a.law false).product (b.law false)) ((a.law true).product (b.law true)) (slack t) =
      slack (∑ i : Fin g.size,∑ j : Fin g.size,
        min (a.finiteMass false i*b.finiteMass false j)
          (t*(a.finiteMass true i*b.finiteMass true j))) := by
  let f (i j : Fin g.size) : Rat :=
    min (a.finiteMass false i*b.finiteMass false j) (t*(a.finiteMass true i*b.finiteMass true j))
  have hf (i j : Fin g.size) : 0 ≤ f i j :=
    le_min (mul_nonneg (a.finiteMass_nonneg _ _) (b.finiteMass_nonneg _ _))
      (mul_nonneg ht (mul_nonneg (a.finiteMass_nonneg _ _) (b.finiteMass_nonneg _ _)))
  have hpoint (i j : Fin g.size) :
      min (slack (a.finiteMass false i)*slack (b.finiteMass false j))
        (slack t*(slack (a.finiteMass true i)*slack (b.finiteMass true j))) = slack (f i j) := by
    unfold f
    rw [slack_min,slack_mul _ _ (a.finiteMass_nonneg false i),slack_mul _ _ ht,
      slack_mul _ _ (a.finiteMass_nonneg true i)]
  let term (x y : Fin g.size ⊕ Bool) :=
    min ((a.law false) x*(b.law false) y) (slack t*((a.law true) x*(b.law true) y))
  have hright (x : Fin g.size ⊕ Bool) (y : Bool) : term x (.inr y) = 0 := by
    cases y <;> simp [term,State.law]
  have hleft (x : Bool) (y : Fin g.size ⊕ Bool) : term (.inr x) y = 0 := by
    cases x <;> simp [term,State.law]
  have hfinite (i j : Fin g.size) : term (.inl i) (.inl j) = slack (f i j) := hpoint i j
  unfold overlap Law.product
  rw [tsum_prod']
  simp only [tsum_fintype]
  change (∑ x : Fin g.size ⊕ Bool,∑ y : Fin g.size ⊕ Bool,term x y) = _
  simp only [Fintype.sum_sum_type,Function.comp_def,hright,hleft,Finset.sum_const_zero,
    add_zero,hfinite]
  simp_rw [slack_sum (f _) (hf _)]
  rw [slack_sum _ (fun i => Finset.sum_nonneg fun j _ => hf i j)]

/-- Composition of two valid states dominates their independent product.
    Exact integer convolution is followed only by deletion of common mass. -/
theorem State.compose_sound {g : Grid} (a b : State g) (ha : a.Valid) (hb : b.Valid) :
    Law.HockeyStickLE ((a.law false).product (b.law false))
      ((a.law true).product (b.law true)) ((a.compose b).law false) ((a.compose b).law true) := by
  have hp := Law.product_probability _ _ (a.law_probability ha false) (b.law_probability hb false)
  have hc := a.compose_valid b ha hb
  apply (a.compose b).dominates_of_grid hc _ _ hp
  intro i _
  let t := g.ratio i.val
  have ht := (g.ratio_pos i.val).le
  rw [hockeyStick_eq_overlap _ _ hp,hockeyStick_eq_overlap _ _ ((a.compose b).law_probability hc false)]
  apply tsub_le_tsub_left
  change overlap ((a.compose b).law false) ((a.compose b).law true) (slack t) ≤
    overlap ((a.law false).product (b.law false)) ((a.law true).product (b.law true)) (slack t)
  rw [State.product_overlap a b t ht]
  have hbound := a.compose_overlap_le b t ht
  have hleft : overlap ((a.compose b).law false) ((a.compose b).law true) (slack t) =
      slack (∑ i : Fin g.size,min ((a.compose b).finiteMass false i) (t*(a.compose b).finiteMass true i)) := by
    unfold overlap
    rw [tsum_fintype,Fintype.sum_sum_type]
    simp only [Function.comp_def,State.law,Fintype.sum_bool]
    simp only [Bool.true_eq_false,Bool.false_eq_true,ite_false,ite_true,
      mul_zero,zero_add,add_zero]
    simp only [min_eq_left (show (0 : ℝ≥0∞) ≤ _ from bot_le),
      min_eq_right (show (0 : ℝ≥0∞) ≤ _ from bot_le),zero_add,add_zero]
    rw [← slack_sum _ (fun j => le_min ((a.compose b).finiteMass_nonneg false j)
      (mul_nonneg ht ((a.compose b).finiteMass_nonneg true j)))]
    apply Finset.sum_congr rfl
    intro j _
    rw [slack_min,slack_mul _ _ ht]
  rw [hleft]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hbound)

end OpenDP.PLD
