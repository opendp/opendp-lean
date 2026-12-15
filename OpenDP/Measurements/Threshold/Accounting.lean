module

public import OpenDP.Measurements.Threshold.Core

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

open Compact (Sampler)
open FloatLib.Floats.Formats.BinaryInterchange

/-- Support sizes corresponding to the four excess-budget candidates. -/
def thresholdSupportCandidates (s b n : Nat) : List Nat :=
  let lo := (s+b-1)/b
  let hi := min n s
  (majorizingCandidates (b-1) (s-hi) (s-lo)).map (fun v => s-v)

/-- Worst allocation at a fixed positive support size: reserve one
    contribution for each key, then concentrate the remainder. The
    callback is indexed by contribution magnitude, not tail offset. -/
def thresholdCandidateSlack (p : Nat → Rat) (s b m : Nat) : Rat :=
  let q := (s-m)/(b-1)
  let r := (s-m)%(b-1)
  let extra := if r = 0 then 0 else p (r+1)
  let ones := m-q-(if r = 0 then 0 else 1)
  productSlackUpper
    (productSlackUpper (repeatedSlackUpper (p b) q) extra)
    (repeatedSlackUpper (p 1) ones)

/-- Rounded products of certified suppression factors remain conservative. -/
theorem thresholdRepeatBound (p : Rat) (f : ℝ) (n : Nat)
    (hp : 0 ≤ p ∧ p ≤ 1) (hf : 1-(p : ℝ) ≤ f) :
    0 ≤ repeatedSlackUpper p n ∧ repeatedSlackUpper p n ≤ 1 ∧
      1-(repeatedSlackUpper p n : ℝ) ≤ f^n := by
  have h := repeatedSlackUpper_sound p n hp.1 hp.2
  have h0 : 0 ≤ 1-(1-p)^n := sub_nonneg.mpr
    (pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1]))
  have hcast : 1-(1-(p : ℝ))^n ≤ (repeatedSlackUpper p n : ℝ) := by
    exact_mod_cast h.1
  have hpow : (1-(p : ℝ))^n ≤ f^n :=
    pow_le_pow_left₀ (sub_nonneg.mpr (by exact_mod_cast hp.2)) hf _
  exact ⟨h0.trans h.1,h.2,by linarith⟩

theorem thresholdCombineBound (a b : Rat) (u v : ℝ)
    (ha : 0 ≤ a ∧ a ≤ 1 ∧ 1-(a : ℝ) ≤ u)
    (hb : 0 ≤ b ∧ b ≤ 1 ∧ 1-(b : ℝ) ≤ v) :
    0 ≤ productSlackUpper a b ∧ productSlackUpper a b ≤ 1 ∧
      1-(productSlackUpper a b : ℝ) ≤ u*v := by
  have h := productSlackUpper_sound a b ha.1 ha.2.1 hb.1 hb.2.1
  have h0 := (productSlack_bounds a b ha.1 ha.2.1 hb.1 hb.2.1).1
  have hcast : (productSlack a b : ℝ) ≤ (productSlackUpper a b : ℝ) := by
    exact_mod_cast h.1
  unfold productSlack at hcast
  push_cast at hcast
  have hna : 0 ≤ 1-(a : ℝ) := sub_nonneg.mpr (by exact_mod_cast ha.2.1)
  have hnb : 0 ≤ 1-(b : ℝ) := sub_nonneg.mpr (by exact_mod_cast hb.2.1)
  have hm := mul_le_mul ha.2.2 hb.2.2 hnb (hna.trans ha.2.2)
  exact ⟨h0.trans h.1,h.2,by linarith⟩

/-- The rounded evaluation of a candidate is conservative even when
    its tail bounds are not themselves log-concave. Convexity is needed
    only for the exact suppression law, not the numerical enclosure. -/
theorem thresholdCandidateSlack_sound (p : Nat → Rat) (f : Nat → ℝ)
    (s b m : Nat) (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (hf : ∀ a, 1-(p a : ℝ) ≤ f a) :
    let q := (s-m)/(b-1)
    let r := (s-m)%(b-1)
    let ones := m-q-(if r = 0 then 0 else 1)
    let d := thresholdCandidateSlack p s b m
    0 ≤ d ∧ d ≤ 1 ∧
      1-(d : ℝ) ≤ f b^q*(if r = 0 then 1 else f (r+1))*f 1^ones := by
  let q := (s-m)/(b-1)
  let r := (s-m)%(b-1)
  let ones := m-q-(if r = 0 then 0 else 1)
  let extra := if r = 0 then (0 : Rat) else p (r+1)
  let w := if r = 0 then (1 : ℝ) else f (r+1)
  have repeatBound (a n : Nat) := thresholdRepeatBound (p a) (f a) n (hp a) (hf a)
  have he : 0 ≤ extra ∧ extra ≤ 1 ∧ 1-(extra : ℝ) ≤ w := by
    by_cases hr : r = 0
    · simp [extra,w,hr]
    · simpa [extra,w,hr] using
        (show 0 ≤ p (r+1) ∧ p (r+1) ≤ 1 ∧ 1-(p (r+1) : ℝ) ≤ f (r+1) from
          ⟨(hp _).1,(hp _).2,hf _⟩)
  have hcap := repeatBound b q
  have hones := repeatBound 1 ones
  have hfirst := thresholdCombineBound (repeatedSlackUpper (p b) q) extra (f b^q) w hcap he
  exact thresholdCombineBound _ _ (f b^q*w) (f 1^ones) hfirst hones

/-- The exact suppression product of a feasible concentrated candidate
    is the exponential of the negative majorizing objective. This uses
    the true suppression probabilities, independently of their numerical
    upper bounds on retention. -/
theorem thresholdCandidateSlack_log_sound (p : Nat → Rat) (f : Nat → ℝ)
    (s b m : Nat) (hb : 1 < b) (hcap : s-m ≤ m*(b-1))
    (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (hf : ∀ a, 1-(p a : ℝ) ≤ f a)
    (hpos : ∀ a, 0 < f a) :
    let h := fun a => -Real.log (f a)
    let d := thresholdCandidateSlack p s b m
    0 ≤ d ∧ d ≤ 1 ∧
      1-(d : ℝ) ≤ Real.exp (-((m : ℝ)*h 1+
        majorizingCost (fun a => h (a+1)-h 1) (b-1) (s-m))) := by
  let q := (s-m)/(b-1)
  let r := (s-m)%(b-1)
  let ones := m-q-(if r = 0 then 0 else 1)
  let w : ℝ := if r = 0 then 1 else f (r+1)
  let P := f b^q*w*f 1^ones
  have hw : 0 < w := by
    dsimp [w]
    split
    · norm_num
    · exact hpos _
  have hP : 0 < P := mul_pos (mul_pos (pow_pos (hpos _) _) hw) (pow_pos (hpos _) _)
  have hc : 0 < b-1 := by omega
  have hqm : q ≤ m := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hcap)
  have hrm : r ≠ 0 → q < m := by
    intro hr
    by_contra hn
    have he : q = m := by omega
    have hqr : (b-1)*q+r = s-m := Nat.div_add_mod _ _
    rw [he,Nat.mul_comm (b-1) m] at hqr
    omega
  have hcount : q+(if r = 0 then 0 else 1)+ones = m := by
    by_cases hr : r = 0
    · simp only [ones,hr,ite_true,Nat.sub_zero,Nat.add_zero]
      omega
    · have hlt := hrm hr
      simp only [ones,hr,ite_false]
      omega
  have hcountR : (q : ℝ)+((if r = 0 then 0 else 1 : Nat) : ℝ)+(ones : ℝ) = m := by
    exact_mod_cast hcount
  have hlog : Real.log P =
      (q : ℝ)*Real.log (f b)+Real.log w+(ones : ℝ)*Real.log (f 1) := by
    unfold P
    rw [Real.log_mul (ne_of_gt (mul_pos (pow_pos (hpos _) _) hw))
      (ne_of_gt (pow_pos (hpos _) _)),
      Real.log_mul (ne_of_gt (pow_pos (hpos _) _)) (ne_of_gt hw),
      Real.log_pow,Real.log_pow]
  let H (a : Nat) := -Real.log (f a)
  have hq : (b-1)+1 = b := by omega
  have he : Real.log P = -((m : ℝ)*H 1+
      majorizingCost (fun a => H (a+1)-H 1) (b-1) (s-m)) := by
    rw [hlog]
    unfold majorizingCost
    change (q : ℝ)*Real.log (f b)+Real.log w+(ones : ℝ)*Real.log (f 1) =
      -((m : ℝ)*H 1+((q : ℝ)*(H (b-1+1)-H 1)+(H (r+1)-H 1)))
    rw [hq]
    by_cases hr : r = 0
    · simp only [hr,ite_true,Nat.cast_zero,add_zero] at hcountR
      simp only [w,hr,ite_true,Real.log_one,Nat.zero_add,H]
      nlinarith only [congrArg (fun x : ℝ => x*Real.log (f 1)) hcountR]
    · simp only [hr,ite_false,Nat.cast_one] at hcountR
      simp only [w,hr,ite_false,H]
      nlinarith only [congrArg (fun x : ℝ => x*Real.log (f 1)) hcountR]
  have hP' : P = Real.exp (-((m : ℝ)*H 1+
      majorizingCost (fun a => H (a+1)-H 1) (b-1) (s-m))) := by
    rw [← he,Real.exp_log hP]
  obtain ⟨hd,hd1,hbound⟩ := thresholdCandidateSlack_sound p f s b m hp hf
  exact ⟨hd,hd1,hbound.trans hP'.le⟩

/-- Candidate evaluation for integer contribution bounds, as in the
    Rust threshold privacy map. The soundness theorem below applies to log-concave suppression laws. -/
def discreteThresholdSlackCandidate (p : Nat → Rat) (l0 l1 linf : Nat) : Rat :=
  let s := min l1 (l0*linf)
  let b := min linf s
  if s = 0 then 0
  else if b ≤ 1 then repeatedSlackUpper (p 1) s
  else (thresholdSupportCandidates s b l0).foldl
    (fun d m => max d (thresholdCandidateSlack p s b m)) 0

/-- The four-candidate privacy map bounds the independent suppression
    product of every feasible positive allocation. Only the exact
    negative-log suppression function needs discrete convexity. -/
theorem discreteThresholdSlackCandidate_sound (p : Nat → Rat) (f : Nat → ℝ)
    (xs : List Nat) (l0 l1 linf : Nat)
    (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (hf : ∀ a, 1-(p a : ℝ) ≤ f a)
    (hpos : ∀ a, 0 < f a) (hf1 : ∀ a, f a ≤ 1)
    (hmono : ∀ a, 1 ≤ a → a ≤ linf → -Real.log (f 1) ≤ -Real.log (f a))
    (hconv : ∀ i j, 1 ≤ i → i ≤ j → j < linf →
      -Real.log (f (i+1))+Real.log (f i) ≤
        -Real.log (f (j+1))+Real.log (f j))
    (hcap : ∀ a ∈ xs, 0 < a ∧ a ≤ linf)
    (hlen : xs.length ≤ l0) (hsum : xs.sum ≤ l1) :
    let d := discreteThresholdSlackCandidate p l0 l1 linf
    0 ≤ d ∧ d ≤ 1 ∧ 1-(d : ℝ) ≤ (xs.map f).prod := by
  let s := min l1 (l0*linf)
  let b := min linf s
  have hbounds (ys : List Nat) (hy : ∀ a ∈ ys, 0 < a ∧ a ≤ linf) :
      ys.length ≤ ys.sum ∧ ys.sum ≤ ys.length*linf ∧
        ∀ a ∈ ys, a ≤ ys.sum := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have ha := hy a (by simp)
      have ht := ih (fun v hv => hy v (List.mem_cons_of_mem _ hv))
      simp only [List.length_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
      refine ⟨by omega,by omega,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · omega
      · have hh := ht.2.2 v hv
        omega
  have hbxs := hbounds xs hcap
  have hsxs : xs.sum ≤ s := le_min hsum
    (hbxs.2.1.trans (Nat.mul_le_mul_right linf hlen))
  have hls : xs.length ≤ s := hbxs.1.trans hsxs
  have hcap' : ∀ a ∈ xs, 0 < a ∧ a ≤ b := by
    intro a ha
    exact ⟨(hcap a ha).1,le_min (hcap a ha).2 ((hbxs.2.2 a ha).trans hsxs)⟩
  have hsbl : s ≤ l0*linf := min_le_right _ _
  have hsb : s ≤ l0*b := by
    by_cases h : linf ≤ s
    · simpa [b,min_eq_left h] using hsbl
    · have he : b = s := min_eq_right (by omega)
      rw [he]
      by_cases hz : l0 = 0
      · simp [hz] at hsbl ⊢
        exact hsbl
      · simpa using Nat.mul_le_mul_right s (show 1 ≤ l0 by omega)
  have hlogprod (ys : List Nat) :
      (ys.map f).prod = Real.exp (-((ys.map (fun a => -Real.log (f a))).sum)) := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      simp only [List.map_cons,List.prod_cons,List.sum_cons]
      rw [ih,neg_add,Real.exp_add,neg_neg,Real.exp_log (hpos a)]
  by_cases hz : s = 0
  · have hnil : xs = [] := by
      cases xs with
      | nil => rfl
      | cons a ys => simp at hls; omega
    simp only [discreteThresholdSlackCandidate,show min l1 (l0*linf) = s from rfl,
      hz,ite_true,hnil,List.map_nil,List.prod_nil]
    norm_num
  by_cases hb : b ≤ 1
  · have hone (ys : List Nat) (hy : ∀ a ∈ ys, 0 < a ∧ a ≤ b) :
        (ys.map f).prod = f 1^ys.length := by
      induction ys with
      | nil => simp
      | cons a ys ih =>
        have ha := hy a (by simp)
        have he : a = 1 := by omega
        simp only [List.map_cons,List.prod_cons,List.length_cons,he,pow_succ']
        rw [ih (fun v hv => hy v (List.mem_cons_of_mem _ hv))]
    have hd := repeatedSlackUpper_sound (p 1) s (hp 1).1 (hp 1).2
    have hd0 : 0 ≤ repeatedSlackUpper (p 1) s :=
      (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (hp 1).2)
        (by linarith [(hp 1).1]))).trans hd.1
    have hdR : 1-(1-(p 1 : ℝ))^s ≤ (repeatedSlackUpper (p 1) s : ℝ) := by
      exact_mod_cast hd.1
    have hpow : (1-(p 1 : ℝ))^s ≤ f 1^s :=
      pow_le_pow_left₀ (sub_nonneg.mpr (by exact_mod_cast (hp 1).2)) (hf 1) _
    have hpow' : f 1^s ≤ f 1^xs.length := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hls
      rw [hk,pow_add]
      exact mul_le_of_le_one_right (pow_nonneg (hpos 1).le _)
        (pow_le_one₀ (hpos 1).le (hf1 1))
    have hprod := hone xs hcap'
    have hfinal : 1-(repeatedSlackUpper (p 1) s : ℝ) ≤ (xs.map f).prod := by
      rw [hprod]
      linarith only [hdR,hpow,hpow']
    change 0 ≤ discreteThresholdSlackCandidate p l0 l1 linf ∧
      discreteThresholdSlackCandidate p l0 l1 linf ≤ 1 ∧
      1-(discreteThresholdSlackCandidate p l0 l1 linf : ℝ) ≤ _
    simpa only [discreteThresholdSlackCandidate,show min l1 (l0*linf) = s from rfl,
      show min linf s = b from rfl,ite_eq_right hz,ite_eq_left hb] using
        (show 0 ≤ repeatedSlackUpper (p 1) s ∧ repeatedSlackUpper (p 1) s ≤ 1 ∧
          1-(repeatedSlackUpper (p 1) s : ℝ) ≤ (xs.map f).prod from ⟨hd0,hd.2,hfinal⟩)
  have hb' : 1 < b := by omega
  let H (a : Nat) := -Real.log (f a)
  have hH1 : 0 ≤ H 1 := by
    have h := Real.log_nonpos (hpos 1).le (hf1 1)
    dsimp [H]
    linarith
  have hbl : b ≤ linf := min_le_left _ _
  obtain ⟨v,hv,hvbudget,hdom⟩ := majorizingPositiveCost_candidates H xs b s l0 hb'
    hsb hcap' hsxs hlen hH1
    (fun a ha hab => hmono a ha (hab.trans hbl))
    (fun i j hi hij hj => by
      have hh := hconv i j hi hij (hj.trans_le hbl)
      dsimp [H]
      linarith)
  let lo := (s+b-1)/b
  let hi := min l0 s
  have hvS : v ≤ s := by
    change v ∈ majorizingCandidates (b-1) (s-hi) (s-lo) at hv
    have hfloor := Nat.div_mul_le_self (s-lo) (b-1)
    have hlo : s-lo ≤ s := Nat.sub_le _ _
    have hhi : s-hi ≤ s := Nat.sub_le _ _
    simp only [majorizingCandidates,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with he | he | he | he
    · omega
    · omega
    · rw [he]
      exact (min_le_left _ _).trans hlo
    · rw [he]
      exact max_le hhi (hfloor.trans hlo)
  let m := s-v
  have hmv : s-m = v := by dsimp [m]; omega
  have hmb : s-m ≤ m*(b-1) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_one]
    change s ≤ m*b at hvbudget
    omega
  have hm : m ∈ thresholdSupportCandidates s b l0 :=
    List.mem_map.mpr ⟨v,hv,rfl⟩
  obtain ⟨hd0,hd1,hd⟩ := thresholdCandidateSlack_log_sound p f s b m hb' hmb hp hf hpos
  rw [hmv] at hd
  have hproduct : 1-(thresholdCandidateSlack p s b m : ℝ) ≤ (xs.map f).prod := by
    rw [hlogprod]
    exact hd.trans (Real.exp_le_exp.mpr (neg_le_neg hdom))
  let C := thresholdCandidateSlack p s b
  have hC (k : Nat) : 0 ≤ C k ∧ C k ≤ 1 := by
    obtain ⟨h0,h1,_⟩ := thresholdCandidateSlack_sound p f s b k hp hf
    exact ⟨h0,h1⟩
  have hfold (ys : List Nat) (d : Rat) (hd : 0 ≤ d ∧ d ≤ 1) :
      let D := ys.foldl (fun e k => max e (C k)) d
      0 ≤ D ∧ D ≤ 1 ∧ d ≤ D ∧ ∀ k ∈ ys, C k ≤ D := by
    induction ys generalizing d with
    | nil => simp [hd.1,hd.2]
    | cons a ys ih =>
      let e := max d (C a)
      have he : 0 ≤ e ∧ e ≤ 1 :=
        ⟨hd.1.trans (le_max_left _ _),max_le hd.2 (hC a).2⟩
      have hh := ih e he
      refine ⟨hh.1,hh.2.1,(le_max_left _ _).trans hh.2.2.1,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact (le_max_right _ _).trans hh.2.2.1
      · exact hh.2.2.2 k hk
  let D := (thresholdSupportCandidates s b l0).foldl (fun e k => max e (C k)) 0
  have hD := hfold (thresholdSupportCandidates s b l0) 0 (by norm_num)
  have hle : C m ≤ D := hD.2.2.2 m hm
  have hleR : (C m : ℝ) ≤ (D : ℝ) := by exact_mod_cast hle
  have hfinal : 1-(D : ℝ) ≤ (xs.map f).prod := by
    change 1-(C m : ℝ) ≤ _ at hproduct
    linarith only [hleR,hproduct]
  change 0 ≤ discreteThresholdSlackCandidate p l0 l1 linf ∧
    discreteThresholdSlackCandidate p l0 l1 linf ≤ 1 ∧
    1-(discreteThresholdSlackCandidate p l0 l1 linf : ℝ) ≤ _
  have he : discreteThresholdSlackCandidate p l0 l1 linf = D := by
    simp only [discreteThresholdSlackCandidate,show min l1 (l0*linf) = s from rfl,
      show min linf s = b from rfl,ite_eq_right hz,ite_eq_right hb]
    rfl
  rw [he]
  exact ⟨hD.1,hD.2.1,hfinal⟩

/-- Scalar shared-key releases are ordinary postprocessing of Laplace.
    Suppressing a coordinate on both sides costs no privacy. -/
private theorem threshold_zip_self (xs : List A) (a b : A) (h : (a,b) ∈ xs.zip xs) :
    a = b ∧ a ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons c ys ih =>
    simp only [List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at h
    rcases h with ⟨ha,hb⟩ | h
    · exact ⟨ha.trans hb.symm,by simp [ha]⟩
    · obtain ⟨he,hm⟩ := ih h
      exact ⟨he,List.mem_cons_of_mem _ hm⟩

private theorem threshold_zip_sum [AddMonoid C] (cost : A → C) (xs : List A) :
    (List.zipWith (fun a _ => cost a) xs xs).sum = (xs.map cost).sum := by
  induction xs with
  | nil => rfl
  | cons a ys ih => simp only [List.zipWith,List.map_cons,List.sum_cons,ih]

/-- Compose pure-DP costs on the common support. Nonshared coordinates
    release a constant and therefore require no additional privacy loss. -/
theorem thresholdSharedDP_bound (p q : A → Sampler (Option B))
    (shared : A → Bool) (xs : List A) (cost : A → ℝ) (epsilon : ℝ)
    (hc : ∀ a ∈ xs, 0 ≤ cost a) (hcost : (xs.map cost).sum ≤ epsilon)
    (hpoint : ∀ a ∈ xs, shared a = true → ∀ z,
      (p a).law z ≤ ENNReal.ofReal (Real.exp (cost a))*(q a).law z) :
    ∀ event, Law.mass (vectorNoise (fun a => if shared a then p a else Sampler.pure none) xs).law event ≤
      ENNReal.ofReal (Real.exp epsilon) *
        Law.mass (vectorNoise (fun a => if shared a then q a else Sampler.pure none) xs).law event := by
  intro event
  apply Law.mass_le_mul
  intro z
  have h := vectorPointBoundWith
    (fun a => if shared a then p a else Sampler.pure none)
    (fun a => if shared a then q a else Sampler.pure none)
    (fun a _ => cost a) xs xs rfl (by
      intro a b hab v
      obtain ⟨he,hm⟩ := threshold_zip_self xs a b hab
      subst b
      cases hs : shared a with
      | true => simpa only [hs,ite_true] using hpoint a hm hs v
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        have hfac : 1 ≤ ENNReal.ofReal (Real.exp (cost a)) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (hc a hm))
        simpa only [one_mul] using mul_le_mul' hfac
          (le_refl ((Sampler.pure (none : Option B)).law v))) z
  rw [threshold_zip_sum] at h
  exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hcost)) le_rfl)

/-- Compose shared-coordinate zCDP costs; excluded coordinates release
    a constant. The coordinate sampler and cost need not be integer-valued. -/
theorem thresholdSharedZCDP_bound (p q : A → Sampler (Option B))
    (shared : A → Bool) (xs : List A) (cost : A → Rat) (rho : Rat)
    (hc : ∀ a ∈ xs, 0 ≤ cost a)
    (hcost : (xs.map cost).sum ≤ rho)
    (hpoint : ∀ a ∈ xs, shared a = true →
      ZCDP.Holds (cost a) (p a).law (q a).law) :
    ZCDP.Holds rho
      (vectorNoise (fun a => if shared a then p a else Sampler.pure none) xs).law
      (vectorNoise (fun a => if shared a then q a else Sampler.pure none) xs).law := by
  classical
  refine ZCDP.weaken ((List.zipWith (fun a _ => cost a) xs xs).sum) rho _ _ ?_
    (by rw [threshold_zip_sum]; exact hcost)
  refine vectorZCDPWith (fun a => if shared a then p a else Sampler.pure none)
    (fun a => if shared a then q a else Sampler.pure none) (fun a _ => cost a)
    (fun u v => (List.zipWith (fun a _ => cost a) u v).sum) rfl (fun _ _ _ _ => rfl)
    xs xs rfl ?_
  intro a b hab
  obtain ⟨he,hm⟩ := threshold_zip_self xs a b hab
  subst b
  cases hs : shared a with
  | false =>
    simpa only [hs,Bool.false_eq_true,ite_false] using
      (ZCDP.pure_self (none : Option B) (cost a) (hc a hm))
  | true => simpa only [hs,ite_true] using hpoint a hm hs

/-- A geometric upper envelope for retention yields an increasing,
    discretely convex negative-log suppression cost. The amplitude is
    the tail bound at the cap, and rate controls the decay below it. -/
noncomputable def geometricThresholdSuppression (amplitude rate : ℝ) (cap a : Nat) : ℝ :=
  1-amplitude*Real.exp (-rate*((cap-a : Nat) : ℝ))

/-- The rational geometric envelope is log-concave. The exchange
    inequality is expressed directly in terms of the two endpoints. -/
noncomputable def rationalThresholdSuppression (A rate b a : ℝ) : ℝ :=
  1-A*Real.exp (rate*(a-b))

/-- Outward-rounded retention for a geometric suppression envelope. -/
def geometricRetentionUpper (amplitude exponent : Rat) : Rat :=
  min 1 (max 0 (amplitude*Numerics.shiftedExpUpper exponent))

theorem geometricRetentionUpper_bounds (amplitude exponent : Rat) :
    0 ≤ geometricRetentionUpper amplitude exponent ∧
      geometricRetentionUpper amplitude exponent ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem geometricRetentionUpper_sound (amplitude exponent : Rat)
    (ha : 0 ≤ amplitude) (ha1 : amplitude ≤ 1) (he : exponent ≤ 0) :
    (amplitude : ℝ)*Real.exp (exponent : ℝ) ≤ (geometricRetentionUpper amplitude exponent : ℝ) := by
  have ha' : 0 ≤ (amplitude : ℝ) := by exact_mod_cast ha
  have hE : Real.exp (exponent : ℝ) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by exact_mod_cast he)
  unfold geometricRetentionUpper
  push_cast
  exact le_min ((mul_le_mul_of_nonneg_left hE ha').trans_eq (mul_one _)
    |>.trans (by exact_mod_cast ha1))
    ((mul_le_mul_of_nonneg_left (Numerics.shiftedExpUpper_sound exponent) ha').trans
      (le_max_right _ _))

theorem rationalThresholdSuppression_bounds (A rate b a : ℝ)
    (hA : 0 ≤ A) (hA1 : A < 1) (hr : 0 ≤ rate) (ha : a ≤ b) :
    0 < rationalThresholdSuppression A rate b a ∧
      rationalThresholdSuppression A rate b a ≤ 1 := by
  have he : Real.exp (rate*(a-b)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr ha))
  have h := mul_le_mul_of_nonneg_left he hA
  have h0 := mul_nonneg hA (Real.exp_nonneg (rate*(a-b)))
  unfold rationalThresholdSuppression
  constructor <;> linarith

theorem rationalThresholdSuppression_exchange (A rate b x a c : ℝ)
    (hA : 0 ≤ A) (hA1 : A < 1) (hr : 0 ≤ rate)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : x+a+c ≤ b) :
    let f := rationalThresholdSuppression A rate b
    Real.log (f x)+Real.log (f (x+a+c)) ≤
      Real.log (f (x+a))+Real.log (f (x+c)) := by
  let f := rationalThresholdSuppression A rate b
  let v := A*Real.exp (rate*(x-b))
  let p := Real.exp (rate*a)
  let q := Real.exp (rate*c)
  have he (t : ℝ) : f (x+t) = 1-v*Real.exp (rate*t) := by
    unfold f rationalThresholdSuppression v
    rw [show rate*(x+t-b) = rate*(x-b)+rate*t by ring,Real.exp_add]
    ring
  have hx : f x = 1-v := rfl
  have hxa : f (x+a) = 1-v*p := he a
  have hxc : f (x+c) = 1-v*q := he c
  have hxac : f (x+a+c) = 1-v*(p*q) := by
    rw [add_assoc,he,mul_add,Real.exp_add]
  have hv : 0 ≤ v := mul_nonneg hA (Real.exp_nonneg _)
  have hp : 1 ≤ p := by
    unfold p
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hr ha)
  have hq : 1 ≤ q := by
    unfold q
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hr hc)
  have hprod : f x*f (x+a+c) ≤ f (x+a)*f (x+c) := by
    rw [hx,hxa,hxc,hxac]
    apply sub_nonneg.mp
    calc
      0 ≤ v*(p-1)*(q-1) := mul_nonneg (mul_nonneg hv (sub_nonneg.mpr hp)) (sub_nonneg.mpr hq)
      _ = _ := by ring
  have hpos (z : ℝ) (hz : z ≤ b) : 0 < f z :=
    (rationalThresholdSuppression_bounds A rate b z hA hA1 hr hz).1
  have h0 := hpos x (by linarith)
  have h1 := hpos (x+a+c) hb
  have h2 := hpos (x+a) (by linarith)
  have h3 := hpos (x+c) (by linarith)
  have hlog := Real.log_le_log (mul_pos h0 h1) hprod
  rw [Real.log_mul h0.ne' h1.ne',Real.log_mul h2.ne' h3.ne'] at hlog
  exact hlog

theorem geometricThresholdSuppression_bounds (amplitude rate : ℝ) (cap a : Nat)
    (ha : 0 ≤ amplitude) (ha1 : amplitude < 1) (hr : 0 ≤ rate) :
    0 < geometricThresholdSuppression amplitude rate cap a ∧
      geometricThresholdSuppression amplitude rate cap a ≤ 1 := by
  have h := rationalThresholdSuppression_bounds amplitude rate 0
    (-((cap-a : Nat) : ℝ)) ha ha1 hr (neg_nonpos.mpr (by positivity))
  unfold rationalThresholdSuppression at h
  simpa only [sub_zero,mul_neg,neg_mul,geometricThresholdSuppression] using h

theorem geometricThresholdSuppression_antitone (amplitude rate : ℝ) (cap i j : Nat)
    (ha : 0 ≤ amplitude) (hr : 0 ≤ rate) (hij : i ≤ j) :
    geometricThresholdSuppression amplitude rate cap j ≤
      geometricThresholdSuppression amplitude rate cap i := by
  have hk : ((cap-j : Nat) : ℝ) ≤ ((cap-i : Nat) : ℝ) := by
    exact_mod_cast (show cap-j ≤ cap-i by omega)
  unfold geometricThresholdSuppression
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ ha
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hk (neg_nonpos.mpr hr))

theorem geometricThresholdSuppression_convex (amplitude rate : ℝ) (cap i j : Nat)
    (ha : 0 ≤ amplitude) (ha1 : amplitude < 1) (hrate : 0 ≤ rate)
    (hij : i ≤ j) (hj : j < cap) :
    let f := geometricThresholdSuppression amplitude rate cap
    ; -Real.log (f (i+1))+Real.log (f i) ≤
      -Real.log (f (j+1))+Real.log (f j) := by
  have hEq (k : Nat) (hk : k ≤ cap) :
      geometricThresholdSuppression amplitude rate cap k =
        rationalThresholdSuppression amplitude rate cap k := by
    unfold geometricThresholdSuppression rationalThresholdSuppression
    rw [Nat.cast_sub hk,show -rate*((cap : ℝ)-(k : ℝ)) =
      rate*((k : ℝ)-(cap : ℝ)) by ring]
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hj' : ((j+1 : Nat) : ℝ) ≤ cap := by exact_mod_cast (show j+1 ≤ cap by omega)
  have h1 : (i : ℝ)+1+((j : ℝ)-i) = ((j+1 : Nat) : ℝ) := by push_cast; ring
  have h2 : (i : ℝ)+1 = ((i+1 : Nat) : ℝ) := by push_cast; rfl
  have h3 : (i : ℝ)+((j : ℝ)-i) = j := by ring
  have h := rationalThresholdSuppression_exchange amplitude rate cap i 1 ((j : ℝ)-i)
    ha ha1 hrate (by norm_num) (sub_nonneg.mpr hij') (by rw [h1]; exact hj')
  change Real.log (rationalThresholdSuppression amplitude rate cap i) +
      Real.log (rationalThresholdSuppression amplitude rate cap ((i : ℝ)+1+((j : ℝ)-i))) ≤
    Real.log (rationalThresholdSuppression amplitude rate cap ((i : ℝ)+1)) +
      Real.log (rationalThresholdSuppression amplitude rate cap ((i : ℝ)+((j : ℝ)-i))) at h
  rw [h1,h2,h3,← hEq i (by omega),← hEq (j+1) (by omega),
    ← hEq (i+1) (by omega),← hEq j (by omega)] at h
  linarith only [h]

/-- Rational packing of excess negative-log suppression costs. The
    baseline at zero is charged separately for the support-size bound. -/
theorem rationalThresholdPacking (A rate : ℝ) (b s : Rat) (xs : List Rat)
    (hA : 0 ≤ A) (hA1 : A < 1) (hr : 0 ≤ rate) (hb : 0 < b) (hs : 0 ≤ s)
    (hcap : ∀ a ∈ xs, 0 ≤ a ∧ a ≤ b) (hsum : xs.sum ≤ s) :
    let f (a : Rat) := rationalThresholdSuppression A rate b a
    let g (a : Rat) := Real.log (f 0)-Real.log (f a)
    (xs.map g).sum ≤ (⌊s/b⌋ : ℤ)*g b+g (s-(⌊s/b⌋ : ℤ)*b) := by
  let f (a : Rat) := rationalThresholdSuppression A rate b a
  let g (a : Rat) := Real.log (f 0)-Real.log (f a)
  apply rationalMajorizingCost_bound g xs b s hb hs _ _ _ hcap hsum
  · intro a ha hab
    have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast ha
    have hb' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have h0 := (rationalThresholdSuppression_bounds A rate b a hA hA1 hr hb').1
    have hle : f a ≤ f 0 := by
      unfold f rationalThresholdSuppression
      push_cast
      apply sub_le_sub_left
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith) hr)) hA
    exact sub_nonneg.mpr (Real.log_le_log h0 hle)
  · intro a r ha har hrb
    have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast ha
    have hc' : 0 ≤ (r : ℝ)-(a : ℝ) := by exact_mod_cast sub_nonneg.mpr har
    have hrb' : (r : ℝ) ≤ b := by exact_mod_cast hrb
    have h := rationalThresholdSuppression_exchange A rate b 0 a ((r : ℝ)-a)
      hA hA1 hr ha' hc' (by linarith)
    have he : (0 : ℝ)+(a : ℝ)+((r : ℝ)-a) = r := by ring
    rw [he,zero_add,zero_add] at h
    dsimp [g,f]
    push_cast
    linarith
  · intro a r hr0 hra hab
    have h1 : 0 ≤ (a : ℝ)-(r : ℝ) := by exact_mod_cast sub_nonneg.mpr hra
    have h2 : 0 ≤ (b : ℝ)-(a : ℝ) := by exact_mod_cast sub_nonneg.mpr hab
    have h := rationalThresholdSuppression_exchange A rate b r ((a : ℝ)-r) ((b : ℝ)-a)
      hA hA1 hr h1 h2 (by linarith)
    have he1 : (r : ℝ)+(a-r) = a := by ring
    have he2 : (r : ℝ)+(a-r)+(b-a) = b := by ring
    have he3 : (r : ℝ)+(b-a) = r+b-a := by ring
    rw [he2,he1,he3] at h
    dsimp [g,f]
    push_cast
    linarith

/-- Evaluate a packed rational allocation with at most one remainder.
    Zero-sized coordinates are charged the limiting retention probability. -/
def rationalThresholdSlack (p : Rat → Rat) (s b : Rat) (n : Nat) : Rat :=
  let q := ⌊s/b⌋₊
  let r := s-(q : Rat)*b
  let extra := if r = 0 then 0 else p r
  let zeros := n-q-(if r = 0 then 0 else 1)
  productSlackUpper (productSlackUpper (repeatedSlackUpper (p b) q) extra)
    (repeatedSlackUpper (p 0) zeros)

theorem rationalThresholdSlack_sound (p : Rat → Rat) (A rate : ℝ)
    (s b : Rat) (n : Nat) (xs : List Rat)
    (hA : 0 ≤ A) (hA1 : A < 1) (hrate : 0 ≤ rate) (hb : 0 < b)
    (hs : 0 ≤ s) (hsn : s ≤ n*b)
    (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (hf : ∀ a, 0 ≤ a → a ≤ b →
      1-(p a : ℝ) ≤ rationalThresholdSuppression A rate b a)
    (hcap : ∀ a ∈ xs, 0 ≤ a ∧ a ≤ b) (hsum : xs.sum ≤ s)
    (hlen : xs.length ≤ n) :
    let f (a : Rat) := rationalThresholdSuppression A rate b a
    let d := rationalThresholdSlack p s b n
    0 ≤ d ∧ d ≤ 1 ∧ 1-(d : ℝ) ≤ (xs.map f).prod := by
  let f (a : Rat) := rationalThresholdSuppression A rate b a
  let q : Nat := ⌊s/b⌋₊
  let r : Rat := s-(q : Rat)*b
  let extra := if r = 0 then (0 : Rat) else p r
  let zeros := n-q-(if r = 0 then 0 else 1)
  let w := if r = 0 then (1 : ℝ) else f r
  have hqint : (q : Int) = ⌊s/b⌋ := Int.toNat_of_nonneg
    (Int.le_floor.mpr (by simpa using div_nonneg hs hb.le))
  have hqrat : (q : Rat) = (⌊s/b⌋ : Int) := by exact_mod_cast hqint
  have hr0 : 0 ≤ r := by
    unfold r
    rw [hqrat]
    exact sub_nonneg.mpr ((le_div_iff₀ hb).mp (Int.floor_le (s/b)))
  have hrb : r < b := by
    have h := (div_lt_iff₀ hb).mp (Int.lt_floor_add_one (s/b))
    unfold r
    rw [hqrat]
    nlinarith
  have hq : q ≤ n := Nat.floor_le_of_le ((div_le_iff₀ hb).mpr (by simpa [mul_comm] using hsn))
  have hrq : r ≠ 0 → q < n := by
    intro hne
    by_contra! hh
    have he : q = n := le_antisymm hq hh
    have hrle : r ≤ 0 := by unfold r; rw [he]; linarith
    exact hne (le_antisymm hrle hr0)
  have hcount : q+(if r = 0 then 0 else 1)+zeros = n := by
    by_cases hz : r = 0
    · simp only [zeros,hz,ite_true,Nat.sub_zero,Nat.add_zero]
      omega
    · have hh := hrq hz
      simp only [zeros,hz,ite_false]
      omega
  have hcountR : (q : ℝ)+((if r = 0 then 0 else 1 : Nat) : ℝ)+(zeros : ℝ) = n := by
    exact_mod_cast hcount
  have hpos (a : Rat) (ha : a ≤ b) : 0 < f a :=
    (rationalThresholdSuppression_bounds A rate b a hA hA1 hrate (by exact_mod_cast ha)).1
  have hf1 (a : Rat) (ha : a ≤ b) : f a ≤ 1 :=
    (rationalThresholdSuppression_bounds A rate b a hA hA1 hrate (by exact_mod_cast ha)).2
  have hfb := hpos b le_rfl
  have hf0 := hpos 0 hb.le
  have hfr := hpos r hrb.le
  have hwp : 0 < w := by
    unfold w
    split
    · norm_num
    · exact hfr
  let P := f b^q*w*f 0^zeros
  have hP : 0 < P := mul_pos (mul_pos (pow_pos hfb _) hwp) (pow_pos hf0 _)
  have hprod (ys : List Rat) (hy : ∀ a ∈ ys, 0 ≤ a ∧ a ≤ b) :
      0 < (ys.map f).prod ∧ Real.log ((ys.map f).prod) =
        (ys.map (fun a => Real.log (f a))).sum := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have ha := hpos a (hy a (by simp)).2
      obtain ⟨h1,h2⟩ := ih (fun x hx => hy x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons,List.prod_cons,List.sum_cons]
      exact ⟨mul_pos ha h1,by rw [Real.log_mul ha.ne' h1.ne',h2]⟩
  let g (a : Rat) := Real.log (f 0)-Real.log (f a)
  have hpack : (xs.map g).sum ≤ (q : ℝ)*g b+g r := by
    have hh := rationalThresholdPacking A rate b s xs hA hA1 hrate hb hs hcap hsum
    change _ ≤ (⌊s/b⌋ : ℤ)*g b+g (s-(⌊s/b⌋ : ℤ)*b) at hh
    rw [← hqint] at hh
    push_cast at hh
    simpa only [g,f,r,Rat.cast_zero] using hh
  have hsumlog (ys : List Rat) : (ys.map g).sum =
      (ys.length : ℝ)*Real.log (f 0)-(ys.map (fun a => Real.log (f a))).sum := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih,g]
      ring
  have hlength : (xs.length : ℝ) ≤ n := by exact_mod_cast hlen
  have hlog0 : Real.log (f 0) ≤ 0 := Real.log_nonpos hf0.le (hf1 0 hb.le)
  have hN := mul_le_mul_of_nonpos_right hlength hlog0
  have hlogP : Real.log P =
      (q : ℝ)*Real.log (f b)+Real.log w+(zeros : ℝ)*Real.log (f 0) := by
    unfold P
    rw [Real.log_mul (mul_pos (pow_pos hfb _) hwp).ne' (pow_pos hf0 _).ne',
      Real.log_mul (pow_pos hfb _).ne' hwp.ne',Real.log_pow,Real.log_pow]
  have hPbound : P ≤ (xs.map f).prod := by
    apply (Real.strictMonoOn_log.le_iff_le (Set.mem_Ioi.mpr hP)
      (Set.mem_Ioi.mpr (hprod xs hcap).1)).mp
    rw [hlogP,(hprod xs hcap).2]
    rw [hsumlog] at hpack
    unfold g at hpack
    by_cases hz : r = 0
    · simp only [hz,sub_self,add_zero] at hpack
      simp only [w,hz,ite_true,Real.log_one,add_zero]
      simp only [hz,ite_true,Nat.cast_zero,add_zero] at hcountR
      nlinarith only [hpack,hN,congrArg (fun z : ℝ => z*Real.log (f 0)) hcountR]
    · simp only [w,hz,ite_false]
      simp only [hz,ite_false,Nat.cast_one] at hcountR
      nlinarith only [hpack,hN,congrArg (fun z : ℝ => z*Real.log (f 0)) hcountR]
  have repeatBound (a : Rat) (m : Nat) (ha : 0 ≤ a) (hab : a ≤ b) :=
    thresholdRepeatBound (p a) (f a) m (hp a) (hf a ha hab)
  have he : 0 ≤ extra ∧ extra ≤ 1 ∧ 1-(extra : ℝ) ≤ w := by
    by_cases hz : r = 0
    · simp [extra,w,hz]
    · simpa [extra,w,hz] using
        (show 0 ≤ p r ∧ p r ≤ 1 ∧ 1-(p r : ℝ) ≤ f r from
          ⟨(hp _).1,(hp _).2,hf _ hr0 hrb.le⟩)
  have hfirst := thresholdCombineBound (repeatedSlackUpper (p b) q) extra (f b^q) w
    (repeatBound b q hb.le le_rfl) he
  have hfinal := thresholdCombineBound _ _ (f b^q*w) (f 0^zeros) hfirst
    (repeatBound 0 zeros le_rfl hb.le)
  exact ⟨hfinal.1,hfinal.2.1,hfinal.2.2.trans hPbound⟩

/-- Only nonzero, nonshared keys on the specified side consume its
    exclusive-key retention budget. -/
def exclusiveMagnitudes [DecidableEq C] [Zero C] (shared : A → Bool)
    (value : A → C) (mag : C → M) (xs : List A) : List M :=
  (xs.filter (fun a => !shared a && decide (value a ≠ 0))).map (mag ∘ value)

/-- The optimized retention slack lower bounds the product of actual
    suppression probabilities. Absent keys contribute exactly one. -/
theorem exclusive_product [DecidableEq C] [Zero C] [Zero M] [LinearOrder M]
    (noise : C → Sampler (Option B)) (mag : C → M)
    (shared : A → Bool) (value : A → C) (xs : List A)
    (f : M → ℝ) (d : Rat) (linf : M)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hpos : ∀ a, a ≤ linf → 0 ≤ f a)
    (hz0 : (noise 0).law none = 1)
    (hsuppress : ∀ x : C, mag x ≤ linf →
      ENNReal.ofReal (f (mag x)) ≤ (noise x).law none)
    (hcap : ∀ a ∈ exclusiveMagnitudes shared value mag xs, 0 < a ∧ a ≤ linf)
    (hbound : 1-(d : ℝ) ≤ ((exclusiveMagnitudes shared value mag xs).map f).prod) :
    0 ≤ d ∧ d ≤ 1 ∧
    1-slack d ≤ (xs.map (fun a => if shared a then 1 else
      (noise (value a)).law none)).prod := by
  let w (a : A) : ℝ≥0∞ := (noise (value a)).law none
  have hprod (ys : List A)
      (hc : ∀ a ∈ exclusiveMagnitudes shared value mag ys, 0 < a ∧ a ≤ linf) :
      ENNReal.ofReal ((exclusiveMagnitudes shared value mag ys).map f).prod ≤
        (ys.map (fun a => if shared a then 1 else w a)).prod := by
    induction ys with
    | nil => simp [exclusiveMagnitudes]
    | cons a ys ih =>
      have htail : ∀ v ∈ exclusiveMagnitudes shared value mag ys, 0 < v ∧ v ≤ linf := by
        intro v hv
        apply hc v
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
        have h := List.mem_filter.mp hk
        exact List.mem_map.mpr ⟨k,List.mem_filter.mpr
          ⟨List.mem_cons_of_mem _ h.1,h.2⟩,rfl⟩
      have hrest := ih htail
      cases hsh : shared a with
      | true =>
        simpa [exclusiveMagnitudes,hsh] using hrest
      | false =>
        by_cases hz : value a = 0
        · simpa [exclusiveMagnitudes,hsh,hz,w,hz0] using hrest
        · have hm : mag (value a) ∈ exclusiveMagnitudes shared value mag (a::ys) := by
            simp [exclusiveMagnitudes,hsh,hz,Function.comp_def]
          have hmag := (hc _ hm).2
          have hhead : ENNReal.ofReal (f (mag (value a))) ≤ w a :=
            hsuppress (value a) hmag
          have hf : 0 ≤ f (mag (value a)) :=
            hpos _ hmag
          simp only [exclusiveMagnitudes,List.filter_cons,hsh,Bool.not_false,hz,
            ne_eq,not_false_eq_true,decide_true,Bool.and_true,ite_true,List.map_cons,
            List.prod_cons,Bool.false_eq_true,ite_false,Function.comp_apply] at hrest ⊢
          rw [ENNReal.ofReal_mul hf]
          exact mul_le_mul' hhead hrest
  refine ⟨hd0,hd1,?_⟩
  have hreal : 1-slack d = ENNReal.ofReal (1-(d : ℝ)) := by
    unfold slack
    rw [ENNReal.ofReal_sub _ (by exact_mod_cast hd0),ENNReal.ofReal_one]
  rw [hreal]
  exact (ENNReal.ofReal_le_ofReal hbound).trans (hprod xs hcap)

/-- Compare aligned independent releases using a common set of shared
    coordinates. The good laws suppress all exclusive coordinates. Each
    side has its own suppression weights: absent keys cost nothing.
    The coordinate index is proof-side only. -/
theorem thresholdAligned_mixture (p q : A → Sampler (Option B))
    (shared : A → Bool) (xs : List A) (wp wq : A → ℝ≥0∞) (d : Rat)
    (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hp : ∀ x, (p x).Normalized) (hq : ∀ x, (q x).Normalized)
    (hsp : ∀ x ∈ xs, shared x = false → wp x ≤ (p x).law none)
    (hsq : ∀ x ∈ xs, shared x = false → wq x ≤ (q x).law none)
    (hwp : 1-slack d ≤ (xs.map (fun x => if shared x then 1 else wp x)).prod)
    (hwq : 1-slack d ≤ (xs.map (fun x => if shared x then 1 else wq x)).prod)
    (H : Law (List (Option B)) → Law (List (Option B)) → Prop)
    (hcore : H
      (vectorNoise (fun x => if shared x then p x else Sampler.pure none) xs).law
      (vectorNoise (fun x => if shared x then q x else Sampler.pure none) xs).law) :
    WithMixture d (vectorNoise p xs).law (vectorNoise q xs).law H := by
  classical
  let good (f : A → Sampler (Option B)) (x : A) :=
    if shared x then f x else Sampler.pure none
  let weight (w : A → ℝ≥0∞) (x : A) : ℝ≥0∞ := if shared x then 1 else w x
  have hnorm (f : A → Sampler (Option B)) (hf : ∀ x, (f x).Normalized) :
      ∀ x, (good f x).Normalized := by
    intro x
    unfold good
    split
    · exact hf x
    · exact Sampler.pure_normalized _
  have hdom (f : A → Sampler (Option B)) (w : A → ℝ≥0∞)
      (hs : ∀ x ∈ xs, shared x = false → w x ≤ (f x).law none) :
      ∀ x ∈ xs, ∀ z, weight w x * (good f x).law z ≤ (f x).law z := by
    intro x hx z
    cases h : shared x with
    | true => simp [weight,good,h]
    | false =>
      cases z with
      | none => simpa [weight,good,h,Sampler.law_pure] using hs x hx h
      | some z => simp [weight,good,h,Sampler.law_pure]
  apply WithMixture.of_dominated d _ _
    (vectorNoise (good p) xs).law (vectorNoise (good q) xs).law H hd hd1
    (vectorNoise_normalized p hp xs) (vectorNoise_normalized q hq xs)
    (vectorNoise_normalized (good p) (hnorm p hp) xs)
    (vectorNoise_normalized (good q) (hnorm q hq) xs) _ _ hcore
  · intro z
    exact (mul_le_mul' hwp le_rfl).trans (vectorNoise_dominated p (good p) (weight wp) xs (hdom p wp hsp) z)
  · intro z
    exact (mul_le_mul' hwq le_rfl).trans (vectorNoise_dominated q (good q) (weight wq) xs (hdom q wq hsq) z)

/-- Separate the private shared-support release from the exceptional
    exclusive-key release using joint contribution sensitivities. -/
theorem thresholdAlignedMajorized_mixture [DecidableEq C] [Zero C]
    [AddCommMonoid M] [LinearOrder M] [IsOrderedAddMonoid M]
    (noise : C → Sampler (Option B)) (mag : C → M) (dist : C → C → M) (cost : M → M)
    (hdist0 : ∀ x, dist x 0 = mag x) (hdistcomm : ∀ x y, dist x y = dist y x)
    (hcostnonneg : ∀ x y, 0 ≤ cost (dist x y)) (hmagpos : ∀ x, x ≠ 0 → 0 < mag x)
    (xs : List A) (left right : A → C) (l0 : Nat) (l1 linf : M)
    (suppression : M → ℝ) (d : Rat)
    (hnorm : ∀ x, (noise x).Normalized) (hz : (noise 0).law none = 1)
    (hpos : ∀ a, a ≤ linf → 0 ≤ suppression a)
    (hsuppress : ∀ x : C, mag x ≤ linf →
      ENNReal.ofReal (suppression (mag x)) ≤ (noise x).law none)
    (hslack : ∀ mags : List M, (∀ a ∈ mags, 0 < a ∧ a ≤ linf) →
      mags.length ≤ l0 → (mags.map cost).sum ≤ l1 →
      0 ≤ d ∧ d ≤ 1 ∧ 1-(d : ℝ) ≤ (mags.map suppression).prod)
    (hcost : (xs.map (fun a => cost (dist (left a) (right a)))).sum ≤ l1)
    (hcount : (xs.filter (fun a => decide (left a ≠ right a))).length ≤ l0)
    (hcap : ∀ a ∈ xs, dist (left a) (right a) ≤ linf)
    (H : Law (List (Option B)) → Law (List (Option B)) → Prop)
    (hcore : H
      (vectorNoise (fun a => if decide (left a ≠ 0 ∧ right a ≠ 0)
        then noise (left a) else Sampler.pure none) xs).law
      (vectorNoise (fun a => if decide (left a ≠ 0 ∧ right a ≠ 0)
        then noise (right a) else Sampler.pure none) xs).law) :
    WithMixture d (vectorNoise (noise ∘ left) xs).law
      (vectorNoise (noise ∘ right) xs).law H := by
  classical
  let shared (a : A) := decide (left a ≠ 0 ∧ right a ≠ 0)
  have hside (f g : A → C)
      (hshared : ∀ a, shared a = decide (f a ≠ 0 ∧ g a ≠ 0))
      (hc : (xs.map (fun a => cost (dist (f a) (g a)))).sum ≤ l1)
      (hcnt : (xs.filter (fun a => decide (f a ≠ g a))).length ≤ l0)
      (hm : ∀ a ∈ xs, dist (f a) (g a) ≤ linf) :
      0 ≤ d ∧ d ≤ 1 ∧
      1-slack d ≤ (xs.map (fun a => if shared a then 1 else (noise (f a)).law none)).prod := by
    have hactive (a : A)
        (ha : (!shared a && decide (f a ≠ 0)) = true) :
        f a ≠ 0 ∧ g a = 0 := by
      by_cases hf : f a = 0
      · simp [hf] at ha
      · by_cases hg : g a = 0
        · exact ⟨hf,hg⟩
        · simp [hshared a,hf,hg] at ha
    have hmag : ∀ n ∈ exclusiveMagnitudes shared f mag xs, 0 < n ∧ n ≤ linf := by
      intro n h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      obtain ⟨hin,hact⟩ := List.mem_filter.mp ha
      obtain ⟨hf,hg⟩ := hactive a hact
      have hp : 0 < mag (f a) := hmagpos _ hf
      exact ⟨hp,by simpa only [hg,hdist0,Function.comp_apply] using hm a hin⟩
    have hlist (ys : List A) :
        (exclusiveMagnitudes shared f mag ys).length ≤
          (ys.filter (fun a => decide (f a ≠ g a))).length ∧
        ((exclusiveMagnitudes shared f mag ys).map cost).sum ≤
          (ys.map (fun a => cost (dist (f a) (g a)))).sum := by
      induction ys with
      | nil => simp [exclusiveMagnitudes]
      | cons a ys ih =>
        let act (a : A) := !shared a && decide (f a ≠ 0)
        let diff (a : A) := decide (f a ≠ g a)
        have hex : exclusiveMagnitudes shared f mag (a::ys) =
            (if act a then mag (f a) :: exclusiveMagnitudes shared f mag ys
              else exclusiveMagnitudes shared f mag ys) := by
          unfold exclusiveMagnitudes
          rw [List.filter_cons]
          change (List.map _ (if act a then a :: ys.filter act else ys.filter act)) = _
          cases hh : act a with
          | false => simp only [Bool.false_eq_true,ite_false]; rfl
          | true => simp only [ite_true,List.map_cons]; rfl
        have hdiff : (List.filter diff (a::ys)) =
            if diff a then a :: ys.filter diff else ys.filter diff := List.filter_cons
        change (exclusiveMagnitudes shared f mag (a::ys)).length ≤
          (List.filter diff (a::ys)).length ∧
          ((exclusiveMagnitudes shared f mag (a::ys)).map cost).sum ≤
            ((a::ys).map (fun a => cost (dist (f a) (g a)))).sum
        rw [hex,hdiff,List.map_cons,List.sum_cons]
        change (exclusiveMagnitudes shared f mag ys).length ≤ (ys.filter diff).length ∧ _ at ih
        cases ha : act a with
        | true =>
          obtain ⟨hf,hg⟩ := hactive a ha
          have he : diff a = true := by
            unfold diff
            exact decide_eq_true (by simpa [hg] using hf)
          rw [he]
          simp only [ite_true,List.length_cons,List.map_cons,List.sum_cons,hg,hdist0]
          exact ⟨Nat.succ_le_succ ih.1,add_le_add_right ih.2 _⟩
        | false =>
          simp only [Bool.false_eq_true,ite_false]
          have hlen : (exclusiveMagnitudes shared f mag ys).length ≤
              (if diff a then a :: ys.filter diff else ys.filter diff).length := by
            cases hh : diff a with
            | false => simpa only [Bool.false_eq_true,ite_false] using ih.1
            | true =>
              simp only [ite_true,List.length_cons]
              exact ih.1.trans (Nat.le_succ _)
          exact ⟨hlen,ih.2.trans (by simpa only [zero_add] using add_le_add_left (hcostnonneg (f a) (g a)) _)⟩
    have hb := hlist xs
    obtain ⟨hd0,hd1,hbound⟩ := hslack (exclusiveMagnitudes shared f mag xs)
      hmag (hb.1.trans hcnt) (hb.2.trans hc)
    exact exclusive_product noise mag shared f xs suppression d linf
      hd0 hd1 hpos hz hsuppress hmag hbound
  have hleft := hside left right (fun _ => rfl) hcost hcount hcap
  have hdist (a : A) : dist (right a) (left a) = dist (left a) (right a) := hdistcomm _ _
  have hright := hside right left (fun a => by simp [shared,and_comm])
    (by simpa only [hdist] using hcost)
    (by simpa [ne_comm] using hcount)
    (fun a ha => by simpa only [hdist] using hcap a ha)
  exact thresholdAligned_mixture (noise ∘ left) (noise ∘ right) shared xs
    (fun a => (noise (left a)).law none) (fun a => (noise (right a)).law none)
    d hleft.1 hleft.2.1
    (fun _ => hnorm _)
    (fun _ => hnorm _)
    (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    hleft.2.2 hright.2.2 _
    hcore

end OpenDP
