module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Floor
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Positivity
public meta import Mathlib.Tactic.Ring

@[expose] public section

set_option warningAsError true

namespace OpenDP

/-- The cost of concentrating an integer budget into saturated coordinates
    and one remainder. Used for norm bounds and discrete threshold tails. -/
noncomputable def majorizingCost (g : Nat → ℝ) (b s : Nat) : ℝ :=
  (s/b : Nat)*g b+g (s%b)

/-- Discrete convexity (increasing one-step increments) implies increasing
    differences over any interval contained in the contribution cap. -/
theorem discreteConvex_increment (g : Nat → ℝ) (b : Nat)
    (h : ∀ i j, i ≤ j → j < b → g (i+1)-g i ≤ g (j+1)-g j)
    (i j k : Nat) (hij : i ≤ j) (hk : j+k ≤ b) :
    g (i+k)-g i ≤ g (j+k)-g j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := h (i+k) (j+k) (by omega) (by omega)
    have hi := ih (by omega)
    rw [Nat.add_succ,Nat.add_succ]
    linarith

private theorem majorizingCost_of_le (g : Nat → ℝ) (b a : Nat)
    (hg : g 0 = 0) (hb : 0 < b) (ha : a ≤ b) :
    majorizingCost g b a = g a := by
  rcases lt_or_eq_of_le ha with h | rfl
  · simp [majorizingCost,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
  · simp [majorizingCost,Nat.div_self hb,hg]

private theorem majorizingCost_superadditive (g : Nat → ℝ) (b x y : Nat)
    (hg : g 0 = 0) (hb : 0 < b)
    (hconv : ∀ i j, i ≤ j → j < b → g (i+1)-g i ≤ g (j+1)-g j) :
    majorizingCost g b x+majorizingCost g b y ≤ majorizingCost g b (x+y) := by
  have hr := Nat.mod_lt x hb
  have hs := Nat.mod_lt y hb
  unfold majorizingCost
  rw [Nat.add_div hb,Nat.add_mod_eq_sub]
  by_cases h : b ≤ x%b+y%b
  · simp only [ite_eq_left h,ite_eq_right (not_lt_of_ge h)]
    have hd := discreteConvex_increment g b hconv (x%b+y%b-b) (x%b) (b-x%b)
      (by omega) (by omega)
    have h1 : x%b+y%b-b+(b-x%b) = y%b := by omega
    have h2 : x%b+(b-x%b) = b := by omega
    rw [h1,h2] at hd
    push_cast
    nlinarith only [hd]
  · simp only [ite_eq_right h,ite_eq_left (lt_of_not_ge h),Nat.sub_zero,Nat.add_zero]
    have hd := discreteConvex_increment g b hconv 0 (x%b) (y%b)
      (Nat.zero_le _) (by omega)
    simp only [Nat.zero_add,hg,sub_zero] at hd
    push_cast
    nlinarith only [hd]

theorem majorizingCost_mono (g : Nat → ℝ) (b x y : Nat)
    (hg : g 0 = 0) (hb : 0 < b)
    (hconv : ∀ i j, i ≤ j → j < b → g (i+1)-g i ≤ g (j+1)-g j)
    (hn : ∀ a ≤ b, 0 ≤ g a) (h : x ≤ y) :
    majorizingCost g b x ≤ majorizingCost g b y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have hk : 0 ≤ majorizingCost g b k := by
    unfold majorizingCost
    exact add_nonneg (mul_nonneg (by positivity) (hn b le_rfl))
      (hn _ (Nat.mod_lt _ hb).le)
  exact (le_add_of_nonneg_right hk).trans (majorizingCost_superadditive g b x k hg hb hconv)

/-- Maximally concentrating a finite budget bounds any discretely convex
    additive objective with zero origin, not just the squared norm. -/
theorem majorizingCost_bound (g : Nat → ℝ) (xs : List Nat) (b : Nat)
    (hg : g 0 = 0) (hb : 0 < b)
    (hconv : ∀ i j, i ≤ j → j < b → g (i+1)-g i ≤ g (j+1)-g j)
    (hcap : ∀ a ∈ xs, a ≤ b) :
    (xs.map g).sum ≤ majorizingCost g b xs.sum := by
  induction xs with
  | nil => simp [majorizingCost,hg]
  | cons a xs ih =>
    have ha := hcap a (by simp)
    have htail := ih (fun v hv => hcap v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons,List.sum_cons]
    calc
      _ ≤ majorizingCost g b a+majorizingCost g b xs.sum := by
        rw [majorizingCost_of_le g b a hg hb ha]
        exact add_le_add_right htail _
      _ ≤ _ := majorizingCost_superadditive g b a xs.sum hg hb hconv

/-- A discretely convex function attains an interval maximum at an endpoint. -/
private theorem discreteConvex_endpoint (g : Nat → ℝ) (b a x z : Nat)
    (h : ∀ i j, i ≤ j → j < b → g (i+1)-g i ≤ g (j+1)-g j)
    (ha : a ≤ x) (hz : x ≤ z) (hb : z ≤ b) :
    g x ≤ max (g a) (g z) := by
  by_cases he : x = z
  · rw [he]
    exact le_max_right _ _
  have hx : x < b := by omega
  by_cases hd : 0 ≤ g (x+1)-g x
  · have hm (k : Nat) (hk : x+k ≤ z) : g x ≤ g (x+k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hi := ih (by omega)
        have hh := h x (x+k) (by omega) (by omega)
        rw [Nat.add_succ]
        linarith
    have hh := hm (z-x) (by omega)
    rw [show x+(z-x) = z by omega] at hh
    exact hh.trans (le_max_right _ _)
  · have hm (k : Nat) (hk : a+k ≤ x) : g (a+k) ≤ g a := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hi := ih (by omega)
        have hh := h (a+k) x (by omega) hx
        rw [Nat.add_succ]
        linarith
    have hh := hm (x-a) (by omega)
    rw [show a+(x-a) = x by omega] at hh
    exact hh.trans (le_max_left _ _)

/-- Interval endpoints and its first and last cap multiples, clamped
    to the interval when it has no feasible multiple. -/
def majorizingCandidates (b a z : Nat) : List Nat :=
  [a,z,min z ((a/b+(if a%b = 0 then 0 else 1))*b),max a ((z/b)*b)]

/-- The cost of a concentrated allocation plus a linear support term
    attains its maximum at one of four explicitly computed candidates.
    This holds because the remainder cost is convex within each block
    and the costs at block boundaries are affine in the quotient. -/
theorem majorizingCost_candidates (g : Nat → ℝ) (t : ℝ) (b a v z : Nat)
    (hg : g 0 = 0) (hb : 0 < b)
    (hconv : ∀ i j, i ≤ j → j < b → g (i+1)-g i ≤ g (j+1)-g j)
    (ha : a ≤ v) (hz : v ≤ z) :
    ∃ w ∈ majorizingCandidates b a z,
      majorizingCost g b v-(v : ℝ)*t ≤ majorizingCost g b w-(w : ℝ)*t := by
  let F (u : Nat) := majorizingCost g b u-(u : ℝ)*t
  let qlo := a/b+(if a%b = 0 then 0 else 1)
  let qhi := z/b
  let first := min z (qlo*b)
  let last := max a (qhi*b)
  let M := max (max (F a) (F z)) (max (F first) (F last))
  let f (u : Nat) := g u-(u : ℝ)*t
  let slope := g b-(b : ℝ)*t
  have hmul (q : Nat) : F (q*b) = (q : ℝ)*slope := by
    unfold F majorizingCost slope
    rw [Nat.mul_div_cancel _ hb,show q*b%b = 0 by simp,hg]
    push_cast
    ring
  have hblock (q u : Nat) (hu : u ≤ b) :
      F (q*b+u) = (q : ℝ)*slope+f u := by
    rcases lt_or_eq_of_le hu with hu | he
    · unfold F majorizingCost slope f
      rw [Nat.add_comm (q*b) u,Nat.add_mul_div_right _ _ hb,
        Nat.add_mul_mod_self_right,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu,Nat.zero_add]
      push_cast
      ring
    · subst u
      rw [← Nat.succ_mul,hmul]
      change ((q+1 : Nat) : ℝ)*slope = (q : ℝ)*slope+f b
      unfold slope f
      push_cast
      ring
  have hfa : F a ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hfz : F z ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hff : F first ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hfl : F last ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hmultiple (q : Nat) (hqa : a ≤ q*b) (hqz : q*b ≤ z) :
      F (q*b) ≤ M := by
    have hlow : a/b ≤ q := by
      have hh := Nat.div_le_div_right (c := b) hqa
      simpa [Nat.mul_div_cancel _ hb] using hh
    have hhigh : q ≤ qhi := by
      have hh := Nat.div_le_div_right (c := b) hqz
      simpa [qhi,Nat.mul_div_cancel _ hb] using hh
    have hlo : qlo ≤ q := by
      by_cases hr : a%b = 0
      · simp [qlo,hr,hlow]
      · have hne : a/b ≠ q := by
          intro he
          have hh := Nat.div_add_mod a b
          rw [he,Nat.mul_comm b q] at hh
          omega
        simp only [qlo,hr,ite_false]
        omega
    have hfirst : first = qlo*b :=
      min_eq_right ((Nat.mul_le_mul_right b hlo).trans hqz)
    have hlast : last = qhi*b :=
      max_eq_right (hqa.trans (Nat.mul_le_mul_right b hhigh))
    by_cases hs : 0 ≤ slope
    · have hh : (q : ℝ)*slope ≤ (qhi : ℝ)*slope :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hhigh) hs
      have he : F (q*b) ≤ F (qhi*b) := by simpa only [hmul] using hh
      rw [← hlast] at he
      exact he.trans hfl
    · have hh : (q : ℝ)*slope ≤ (qlo : ℝ)*slope :=
        mul_le_mul_of_nonpos_right (by exact_mod_cast hlo) (le_of_not_ge hs)
      have he : F (q*b) ≤ F (qlo*b) := by simpa only [hmul] using hh
      rw [← hfirst] at he
      exact he.trans hff
  let q := v/b
  let base := q*b
  have hvbase : base+v%b = v := by
    simpa [base,q,Nat.mul_comm] using Nat.div_add_mod v b
  have hvlo : base ≤ v := by omega
  have hvhi : v ≤ base+b := by have := Nat.mod_lt v hb; omega
  let l := max a base
  let u := min z (base+b)
  have hlv : l ≤ v := max_le ha hvlo
  have hvu : v ≤ u := le_min hz hvhi
  have hbase : base ≤ l := le_max_right _ _
  have huend : u ≤ base+b := min_le_right _ _
  have hlM : F l ≤ M := by
    by_cases hl : a ≤ base
    · rw [show l = base from max_eq_right hl]
      exact hmultiple q hl (hvlo.trans hz)
    · rw [show l = a from max_eq_left (le_of_not_ge hl)]
      exact hfa
  have huM : F u ≤ M := by
    by_cases hu : base+b ≤ z
    · rw [show u = base+b from min_eq_right hu]
      change F (q*b+b) ≤ M
      rw [← Nat.succ_mul]
      exact hmultiple (q+1) (by simpa [Nat.succ_mul,base] using ha.trans hvhi)
        (by simpa [Nat.succ_mul,base] using hu)
    · rw [show u = z from min_eq_left (le_of_not_ge hu)]
      exact hfz
  have hfconv : ∀ i j, i ≤ j → j < b → f (i+1)-f i ≤ f (j+1)-f j := by
    intro i j hij hj
    have hh := hconv i j hij hj
    unfold f
    push_cast
    linarith
  have hd := discreteConvex_endpoint f b (l-base) (v-base) (u-base) hfconv
    (by omega) (by omega) (by omega)
  have he (x : Nat) (hx : base ≤ x) (hx' : x ≤ base+b) :
      F x = (q : ℝ)*slope+f (x-base) := by
    have hh := hblock q (x-base) (by omega)
    change F (base+(x-base)) = _ at hh
    rwa [show base+(x-base) = x by omega] at hh
  have hvM : F v ≤ M := by
    rcases le_max_iff.mp hd with hd | hd
    · have hh : F v ≤ F l := by
        rw [he v hvlo hvhi,he l hbase (hlv.trans hvhi)]
        linarith
      exact hh.trans hlM
    · have hh : F v ≤ F u := by
        rw [he v hvlo hvhi,he u (hvlo.trans hvu) huend]
        linarith
      exact hh.trans huM
  change F v ≤ max (max (F a) (F z)) (max (F first) (F last)) at hvM
  rcases le_max_iff.mp hvM with h | h
  · rcases le_max_iff.mp h with h | h
    · exact ⟨a,by simp [majorizingCandidates],h⟩
    · exact ⟨z,by simp [majorizingCandidates],h⟩
  · rcases le_max_iff.mp h with h | h
    · exact ⟨first,by simp [majorizingCandidates,first,qlo],h⟩
    · exact ⟨last,by simp [majorizingCandidates,last,qhi],h⟩

/-- At fixed positive support size, reserve one unit per coordinate,
    then majorize the excess. The cost at zero need not be continuous
    with the costs on positive coordinates. -/
theorem majorizingPositiveCost_bound (h : Nat → ℝ) (xs : List Nat) (b s : Nat)
    (hb : 1 < b) (hpos : ∀ a ∈ xs, 0 < a ∧ a ≤ b)
    (hs : xs.sum ≤ s)
    (hmono : ∀ a, 1 ≤ a → a ≤ b → h 1 ≤ h a)
    (hconv : ∀ i j, 1 ≤ i → i ≤ j → j < b →
      h (i+1)-h i ≤ h (j+1)-h j) :
    (xs.map h).sum ≤ (xs.length : ℝ)*h 1+
      majorizingCost (fun a => h (a+1)-h 1) (b-1) (s-xs.length) := by
  let g (a : Nat) : ℝ := h (a+1)-h 1
  let ys := xs.map (fun a => a-1)
  have hg : g 0 = 0 := by simp [g]
  have hc : ∀ i j : Nat, i ≤ j → j < b-1 → g (i+1)-g i ≤ g (j+1)-g j := by
    intro i j hij hj
    have hh := hconv (i+1) (j+1) (by omega) (by omega) (by omega)
    dsimp [g]
    linarith
  have hn : ∀ a : Nat, a ≤ b-1 → 0 ≤ g a := by
    intro a ha
    exact sub_nonneg.mpr (hmono (a+1) (by omega) (by omega))
  have hcap : ∀ a ∈ ys, a ≤ b-1 := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    have hh := hpos v hv
    omega
  have he (zs : List Nat) (hz : ∀ a ∈ zs, 0 < a) :
      (zs.map (fun a => a-1)).sum+zs.length = zs.sum ∧
      (zs.map h).sum = (zs.length : ℝ)*h 1+
        ((zs.map (fun a => a-1)).map g).sum := by
    induction zs with
    | nil => simp
    | cons a zs ih =>
      have ha := hz a (by simp)
      have hi := ih (fun v hv => hz v (List.mem_cons_of_mem _ hv))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      refine ⟨by omega,?_⟩
      have hh : a-1+1 = a := by omega
      simp only [g,hh,hi.2]
      ring
  have hall := he xs (fun a ha => (hpos a ha).1)
  have hsum : ys.sum ≤ s-xs.length := by
    have hs' : ys.sum+xs.length = xs.sum := hall.1
    omega
  rw [hall.2]
  apply add_le_add_right
  exact (majorizingCost_bound g ys (b-1) hg (by omega) hc hcap).trans
    (majorizingCost_mono g (b-1) ys.sum (s-xs.length) hg (by omega) hc hn hsum)

/-- All four clamped candidates lie in the feasible interval. -/
theorem majorizingCandidates_mem (b a z w : Nat) (hb : 0 < b) (haz : a ≤ z)
    (hw : w ∈ majorizingCandidates b a z) : a ≤ w ∧ w ≤ z := by
  have hceil : a ≤ (a/b+(if a%b = 0 then 0 else 1))*b := by
    have hd : a/b*b+a%b = a := by
      simpa [Nat.mul_comm] using Nat.div_add_mod a b
    have hm := Nat.mod_lt a hb
    by_cases hr : a%b = 0
    · simp [hr] at hd ⊢
      omega
    · simp only [hr,ite_false,Nat.add_mul,Nat.one_mul]
      omega
  have hfloor := Nat.div_mul_le_self z b
  simp only [majorizingCandidates,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨le_rfl,haz⟩
  · exact ⟨haz,le_rfl⟩
  · exact ⟨le_min haz hceil,min_le_left _ _⟩
  · exact ⟨le_max_left _ _,max_le haz hfloor⟩

/-- Any positive integer allocation within the joint bounds is dominated
    by one of the four concentrated candidates. If its support is too
    small to spend the full budget, pad it with positive unit entries
    before applying the fixed-support theorem. -/
theorem majorizingPositiveCost_candidates (h : Nat → ℝ) (xs : List Nat)
    (b s n : Nat) (hb : 1 < b) (hsn : s ≤ n*b)
    (hpos : ∀ a ∈ xs, 0 < a ∧ a ≤ b)
    (hs : xs.sum ≤ s) (hn : xs.length ≤ n)
    (h1 : 0 ≤ h 1)
    (hmono : ∀ a, 1 ≤ a → a ≤ b → h 1 ≤ h a)
    (hconv : ∀ i j, 1 ≤ i → i ≤ j → j < b →
      h (i+1)-h i ≤ h (j+1)-h j) :
    let lo := (s+b-1)/b
    let hi := min n s
    ∃ v ∈ majorizingCandidates (b-1) (s-hi) (s-lo),
      s ≤ (s-v)*b ∧
      (xs.map h).sum ≤ ((s-v : Nat) : ℝ)*h 1+
        majorizingCost (fun a => h (a+1)-h 1) (b-1) v := by
  let lo := (s+b-1)/b
  let hi := min n s
  have hbp : 0 < b := by omega
  have hdiv : lo*b+(s+b-1)%b = s+b-1 := by
    simpa [lo,Nat.mul_comm] using Nat.div_add_mod (s+b-1) b
  have hrem := Nat.mod_lt (s+b-1) hbp
  have hslo : s ≤ lo*b := by omega
  have hlo_le (k : Nat) (hk : s ≤ k*b) : lo ≤ k := by
    have hlt : s+b-1 < (k+1)*b := by
      rw [Nat.add_mul,Nat.one_mul]
      omega
    have hd := (Nat.div_lt_iff_lt_mul hbp).2 hlt
    change lo < k+1 at hd
    omega
  have hlo_n := hlo_le n hsn
  have hsb : s ≤ s*b := by
    simpa using Nat.mul_le_mul_left s (show 1 ≤ b by omega)
  have hlo_s := hlo_le s hsb
  have hsumBounds (ys : List Nat) (hy : ∀ a ∈ ys, 0 < a ∧ a ≤ b) :
      ys.length ≤ ys.sum ∧ ys.sum ≤ ys.length*b := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have ha := hy a (by simp)
      have ht := ih (fun v hv => hy v (List.mem_cons_of_mem _ hv))
      simp only [List.length_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
      omega
  have hxs := hsumBounds xs hpos
  let m := max lo xs.length
  have hmlo : lo ≤ m := le_max_left _ _
  have hmxs : xs.length ≤ m := le_max_right _ _
  have hmhi : m ≤ hi := by
    exact le_min (max_le hlo_n hn) (max_le hlo_s (hxs.1.trans hs))
  have hbudget : xs.sum+(m-xs.length) ≤ s := by
    by_cases hl : lo ≤ xs.length
    · simp [m,max_eq_right hl,hs]
    · have hlt : xs.length < lo := by omega
      have hx : xs.length*b < s := by
        by_contra hnot
        have hh := hlo_le xs.length (by omega)
        omega
      have hmul : (lo-1)*b = lo*b-b := by
        rw [Nat.sub_mul,Nat.one_mul]
      have hprev : (lo-1)*b < s := by
        have hlo_pos : 0 < lo := by omega
        have hh := Nat.mul_le_mul_right b (show 1 ≤ lo by omega)
        simp only [Nat.one_mul] at hh
        omega
      have hle : xs.length ≤ lo-1 := by omega
      have he : (lo-1-xs.length)*b+xs.length*b = (lo-1)*b := by
        rw [← Nat.add_mul,Nat.sub_add_cancel hle]
      have hle' : lo-1-xs.length ≤ (lo-1-xs.length)*b := by
        simpa using Nat.mul_le_mul_left (lo-1-xs.length) (show 1 ≤ b by omega)
      have hm_eq : m = lo := max_eq_left (by omega)
      omega
  let ys := xs ++ List.replicate (m-xs.length) 1
  have hylen : ys.length = m := by
    simp [ys,Nat.add_sub_of_le hmxs]
  have hysum : ys.sum ≤ s := by
    simpa [ys,List.sum_append,List.sum_replicate] using hbudget
  have hypos : ∀ a ∈ ys, 0 < a ∧ a ≤ b := by
    intro a ha
    rcases List.mem_append.mp ha with hx | hr
    · exact hpos a hx
    · have he : a = 1 := List.eq_of_mem_replicate hr
      omega
  have hcost (k : Nat) : ((List.replicate k 1).map h).sum = (k : ℝ)*h 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ,List.map_cons,List.sum_cons,ih,Nat.cast_succ]
      ring
  have hpad : (xs.map h).sum ≤ (ys.map h).sum := by
    simp only [ys,List.map_append,List.sum_append,hcost]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) h1)
  have hfixed := majorizingPositiveCost_bound h ys b s hb hypos hysum hmono hconv
  rw [hylen] at hfixed
  let g (a : Nat) := h (a+1)-h 1
  have hg : g 0 = 0 := by simp [g]
  have hc : ∀ i j : Nat, i ≤ j → j < b-1 → g (i+1)-g i ≤ g (j+1)-g j := by
    intro i j hij hj
    have hh := hconv (i+1) (j+1) (by omega) (by omega) (by omega)
    dsimp [g]
    linarith
  obtain ⟨v,hv,hdom⟩ := majorizingCost_candidates g (h 1) (b-1)
    (s-hi) (s-m) (s-lo) hg (by omega) hc (by omega) (by omega)
  have hinterval := majorizingCandidates_mem (b-1) (s-hi) (s-lo) v
    (by omega) (by omega) hv
  have hms : m ≤ s := hmhi.trans (min_le_right _ _)
  have hvs : v ≤ s := hinterval.2.trans (Nat.sub_le _ _)
  have hmv : lo ≤ s-v := by omega
  have hbudget' : s ≤ (s-v)*b := hslo.trans (Nat.mul_le_mul_right b hmv)
  have hcastm : ((s-m : Nat) : ℝ) = (s : ℝ)-m := by rw [Nat.cast_sub hms]
  have hcastv : ((s-v : Nat) : ℝ) = (s : ℝ)-v := by rw [Nat.cast_sub hvs]
  rw [hcastm] at hdom
  refine ⟨v,hv,hbudget',?_⟩
  apply hpad.trans
  apply hfixed.trans
  change (m : ℝ)*h 1+majorizingCost g (b-1) (s-m) ≤ _
  rw [hcastv]
  linarith only [hdom]

/-- Exact squared L2 bound, without a square root or numerical enclosure. -/
def majorizingSquare (b s : Nat) : Nat := (s/b)*b^2+(s%b)^2

theorem majorizingSquare_bound (xs : List Nat) (b s : Nat) (hb : 0 < b)
    (hcap : ∀ a ∈ xs, a ≤ b) (hs : xs.sum ≤ s) :
    (xs.map (fun a => a^2)).sum ≤ majorizingSquare b s := by
  let g (a : Nat) : ℝ := (a : ℝ)^2
  have hg : g 0 = 0 := by simp [g]
  have hc : ∀ i j : Nat, i ≤ j → j < b → g (i+1)-g i ≤ g (j+1)-g j := by
    intro i j hij _
    have h : (i : ℝ) ≤ j := by exact_mod_cast hij
    simp only [g,Nat.cast_add,Nat.cast_one]
    nlinarith only [h]
  have hn : ∀ a : Nat, a ≤ b → 0 ≤ g a := by
    intro a _
    exact sq_nonneg _
  have h := (majorizingCost_bound g xs b hg hb hc hcap).trans
    (majorizingCost_mono g b xs.sum s hg hb hc hn hs)
  have he (ys : List Nat) : (((ys.map (fun a => a^2)).sum : Nat) : ℝ) =
      (ys.map g).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_pow,g]
      rw [ih]
  have hm : (majorizingSquare b s : ℝ) = majorizingCost g b s := by
    unfold majorizingSquare majorizingCost g
    push_cast
    rfl
  rw [← he,← hm] at h
  exact_mod_cast h

/-- Rational contributions pack at the cap with one remainder whenever
    moving mass toward the cap cannot decrease the additive cost. The two
    exchange inequalities cover the cases without and with a saturated
    coordinate. Zero-valued padding does not contribute to this cost. -/
theorem rationalMajorizingCost_bound (g : Rat → ℝ) (xs : List Rat) (b s : Rat)
    (hb : 0 < b) (hs : 0 ≤ s)
    (hg : ∀ a, 0 ≤ a → a ≤ b → 0 ≤ g a)
    (hmerge : ∀ a r, 0 ≤ a → a ≤ r → r ≤ b →
      g a+g (r-a) ≤ g r)
    (hfill : ∀ a r, 0 ≤ r → r ≤ a → a ≤ b →
      g a+g (r+b-a) ≤ g b+g r)
    (hcap : ∀ a ∈ xs, 0 ≤ a ∧ a ≤ b) (hsum : xs.sum ≤ s) :
    (xs.map g).sum ≤ (⌊s/b⌋ : ℤ)*g b+g (s-(⌊s/b⌋ : ℤ)*b) := by
  have hnonneg (ys : List Rat) (hy : ∀ a ∈ ys, 0 ≤ a ∧ a ≤ b) : 0 ≤ ys.sum := by
    apply List.sum_nonneg
    exact fun a ha => (hy a ha).1
  have packed (ys : List Rat) (q : Int) (r : Rat)
      (hq : 0 ≤ q) (hr : 0 ≤ r) (hrb : r < b)
      (hy : ∀ a ∈ ys, 0 ≤ a ∧ a ≤ b)
      (ht : ys.sum ≤ (q : Rat)*b+r) :
      (ys.map g).sum ≤ (q : ℝ)*g b+g r := by
    induction ys generalizing q r with
    | nil =>
      simp only [List.map_nil,List.sum_nil]
      exact add_nonneg (mul_nonneg (by exact_mod_cast hq) (hg b hb.le le_rfl))
        (hg r hr hrb.le)
    | cons a ys ih =>
      obtain ⟨ha,hab⟩ := hy a (by simp)
      have hy' (x : Rat) (hx : x ∈ ys) := hy x (List.mem_cons_of_mem _ hx)
      simp only [List.sum_cons] at ht
      simp only [List.map_cons,List.sum_cons]
      by_cases h : a ≤ r
      · have hh := ih q (r-a) hq (sub_nonneg.mpr h) (by linarith)
          hy' (by linarith)
        linarith only [hh,hmerge a r ha h hrb.le]
      · have hq' : 0 < q := by
          by_contra! hq'
          have he : q = 0 := le_antisymm hq' hq
          subst q
          simp at ht
          linarith [hnonneg ys hy']
        have hh := ih (q-1) (r+b-a) (by omega) (by linarith) (by linarith)
          hy' (by push_cast; linarith)
        push_cast at hh
        linarith only [hh,hfill a r hr (le_of_lt (lt_of_not_ge h)) hab]
  let q := ⌊s/b⌋
  let r := s-(q : Rat)*b
  have hq : 0 ≤ q := Int.le_floor.mpr (by simpa using div_nonneg hs hb.le)
  have hr : 0 ≤ r := sub_nonneg.mpr ((le_div_iff₀ hb).mp (Int.floor_le (s/b)))
  have hrb : r < b := by
    have h := (div_lt_iff₀ hb).mp (Int.lt_floor_add_one (s/b))
    dsimp [r,q]
    nlinarith
  exact packed xs q r hq hr hrb hcap (by dsimp [r]; linarith)

/-- Exact squared L2 bound under nonnegative L1 and coordinate-cap
    constraints. The quotient and remainder are in rational units. -/
def rationalMajorizingSquare (b s : Rat) : Rat :=
  if b = 0 then 0 else
    let q := ⌊s/b⌋
    (q : Rat)*b^2+(s-(q : Rat)*b)^2

theorem rationalMajorizingSquare_sound (xs : List Rat) (b s : Rat)
    (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hcap : ∀ a ∈ xs, 0 ≤ a ∧ a ≤ b) (hsum : xs.sum ≤ s) :
    (xs.map (fun a => a^2)).sum ≤ rationalMajorizingSquare b s := by
  by_cases hb0 : b = 0
  · subst b
    simp only [rationalMajorizingSquare,ite_true]
    induction xs with
    | nil => simp
    | cons a ys ih =>
      obtain ⟨ha,hb⟩ := hcap a (by simp)
      have he : a = 0 := le_antisymm hb ha
      subst a
      simp only [List.sum_cons,zero_add] at hsum
      have hh : (ys.map (fun x => x^2)).sum ≤ 0 := by
        apply ih
        · exact hsum
        · exact fun x hx => hcap x (List.mem_cons_of_mem _ hx)
      simpa using hh
  · have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    let g (a : Rat) : ℝ := (a : ℝ)^2
    have h := rationalMajorizingCost_bound g xs b s hb' hs
      (fun _ _ _ => sq_nonneg _)
      (by
        intro a r ha har hr
        dsimp [g]
        push_cast
        have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast ha
        have har' : (a : ℝ) ≤ r := by exact_mod_cast har
        nlinarith only [mul_nonneg ha' (sub_nonneg.mpr har')])
      (by
        intro a r hr hra hab
        dsimp [g]
        push_cast
        have hra' : (r : ℝ) ≤ a := by exact_mod_cast hra
        have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
        nlinarith only [mul_nonneg (sub_nonneg.mpr hab') (sub_nonneg.mpr hra')])
      hcap hsum
    have hcast (ys : List Rat) :
        (((ys.map (fun a : Rat => a^2)).sum : Rat) : ℝ) = (ys.map g).sum := by
      induction ys with
      | nil => simp
      | cons a ys ih =>
        simp only [List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_pow,g,ih]
    simp only [rationalMajorizingSquare,hb0,ite_false]
    apply (Rat.cast_le (K := ℝ)).mp
    rw [hcast]
    refine h.trans_eq ?_
    dsimp [g]
    push_cast
    rfl

end OpenDP
