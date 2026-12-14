module

public import OpenDP.PLD.Convolution
public import OpenDP.Measures
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Data.List.GetD

@[expose] public section

open scoped ENNReal

namespace OpenDP.PLD

/-- Connect the packed integer kernel to the usual coefficient formula.
    This is used to interpret convolution as a product law. -/
theorem convolve_coeff (xs ys : List Nat) (k : Nat) :
    (convolve xs ys).getD k 0 =
      ∑ ij ∈ Finset.antidiagonal k,xs.getD ij.1 0*ys.getD ij.2 0 := by
  have hadd (a b : List Nat) : Polynomial.ofCoeffList (addCoeffs a b) =
      Polynomial.ofCoeffList a+Polynomial.ofCoeffList b := by
    induction a generalizing b with
    | nil => simp [addCoeffs]
    | cons x xs ih =>
      cases b with
      | nil => simp [addCoeffs]
      | cons y ys =>
        simp only [addCoeffs,Polynomial.ofCoeffList_cons,map_add,ih,mul_add]
        ac_rfl
  have hzero (n : Nat) : Polynomial.ofCoeffList (List.replicate n (0 : Nat)) = 0 := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ,ih]
  have hmul : Polynomial.ofCoeffList (directConvolve xs ys) =
      Polynomial.ofCoeffList xs*Polynomial.ofCoeffList ys := by
    induction xs with
    | nil => simp [directConvolve,hzero]
    | cons x xs ih =>
      simp only [directConvolve,hadd,Polynomial.ofCoeffList_map_mul,
        ih,Polynomial.ofCoeffList_cons,add_mul,mul_assoc,map_zero,zero_add]
  rw [convolve_eq,← Polynomial.coeff_ofCoeffList,hmul,Polynomial.coeff_mul]
  simp only [Polynomial.coeff_ofCoeffList]

/-- Sum a weighted convolution by grouping pairs of indices with the
    same sum. This lets a product-law proof use the executable convolution
    without depending on its packing algorithm. -/
theorem convolve_weighted (xs ys : List Nat) (w : Nat → Rat) :
    (∑ k ∈ Finset.range (xs.length+ys.length),
        ((convolve xs ys).getD k 0 : Rat)*w k) =
      ∑ i ∈ Finset.range xs.length,∑ j ∈ Finset.range ys.length,
        (xs.getD i 0 : Rat)*(ys.getD j 0 : Rat)*w (i+j) := by
  let pairs := (Finset.range xs.length) ×ˢ (Finset.range ys.length)
  let f (ij : Nat × Nat) : Rat :=
    (xs.getD ij.1 0 : Rat)*(ys.getD ij.2 0 : Rat)*w (ij.1+ij.2)
  have hmap : ∀ ij ∈ pairs, ij.1+ij.2 ∈ Finset.range (xs.length+ys.length) := by
    intro ij hij
    have h := Finset.mem_product.mp hij
    have h1 := Finset.mem_range.mp h.1
    have h2 := Finset.mem_range.mp h.2
    exact Finset.mem_range.mpr (by omega)
  calc
    _ = ∑ k ∈ Finset.range (xs.length+ys.length),
          ∑ ij ∈ pairs.filter (fun ij => ij.1+ij.2=k), f ij := by
      apply Finset.sum_congr rfl
      intro k _
      rw [convolve_coeff,Nat.cast_sum,Finset.sum_mul]
      have hsub : pairs.filter (fun ij => ij.1+ij.2=k) ⊆ Finset.antidiagonal k := by
        intro ij hij
        exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hij).2
      calc
        _ = ∑ ij ∈ Finset.antidiagonal k,f ij := by
          apply Finset.sum_congr rfl
          intro ij hij
          simp only [f,Nat.cast_mul,Finset.mem_antidiagonal.mp hij]
        _ = _ := by
          symm
          apply Finset.sum_subset hsub
          intro ij hij hn
          have hs := Finset.mem_antidiagonal.mp hij
          have hout : ¬ (ij.1 < xs.length ∧ ij.2 < ys.length) := by
            intro hh
            exact hn (Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hh.1,Finset.mem_range.mpr hh.2⟩,hs⟩)
          rcases not_and_or.mp hout with h | h
          · dsimp only [f]
            rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
            simp
          · dsimp only [f]
            rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
            simp
    _ = ∑ ij ∈ pairs,f ij := Finset.sum_fiberwise_of_maps_to hmap f
    _ = _ := by rw [Finset.sum_product]

/-- A symmetric range of logarithmic grid indices. The likelihood ratio
    of bin i is base^(i-radius), not a separately stored floating value. -/
structure Grid where
  base : Rat
  radius : Nat
  scale : Nat
  base_gt : 1 < base
  scale_pos : 0 < scale
  deriving DecidableEq

def Grid.size (g : Grid) : Nat := 2*g.radius+1

/-- Fixed-point P masses. Finite Q masses are determined by the likelihood
    ratios. All missing mass is assigned to the corresponding singular
    atom; the two singular masses need not be stored. -/
structure State (g : Grid) where
  masses : Array Nat
  length_eq : masses.size = g.size

def Grid.ratio (g : Grid) (i : Nat) : Rat :=
  g.base ^ ((i : Int)-(g.radius : Int))

def State.identity (g : Grid) : State g :=
  ⟨Array.ofFn (fun i : Fin g.size => if i.val = g.radius then g.scale else 0), by simp⟩

/-- Convolve without intermediate rounding. Keep the configured range and
    round each surviving coefficient down once. Both discarded tails and
    the rounding residual go to singular mass in the pair semantics. -/
def State.compose {g : Grid} (a b : State g) : State g :=
  let raw := convolve a.masses.toList b.masses.toList
  let out := ((raw.drop g.radius).take g.size).map (· / g.scale)
  ⟨out.toArray,by
    have h : raw.length = g.size+g.size := by
      simp [raw,convolve_eq,directConvolve_length,a.length_eq,b.length_eq]
    simp only [List.size_toArray,out,List.length_map,List.length_take,List.length_drop,h]
    unfold Grid.size
    omega⟩

theorem Grid.ratio_pos (g : Grid) (i : Nat) : 0 < g.ratio i := by
  unfold Grid.ratio
  exact zpow_pos (by linarith [g.base_gt]) _

/-- Use the same fixed-point finite mass in the executable evaluator and
    the mathematical pair. Only the denominator and the grid are shared. -/
def State.finiteMass {g : Grid} (a : State g) (reverse : Bool) (i : Fin g.size) : Rat :=
  let p : Rat := (a.masses[i.val]! : Rat)/g.scale
  if reverse then p/g.ratio i.val else p

theorem State.finiteMass_nonneg {g : Grid} (a : State g) (reverse : Bool) (i : Fin g.size) :
    0 ≤ a.finiteMass reverse i := by
  unfold State.finiteMass
  dsimp only
  have hp : 0 ≤ (a.masses[i.val]! : Rat)/g.scale := by positivity
  split
  · exact div_nonneg hp (g.ratio_pos _).le
  · exact hp

def State.total {g : Grid} (a : State g) (reverse : Bool) : Rat :=
  ∑ i : Fin g.size,a.finiteMass reverse i

def State.Valid {g : Grid} (a : State g) : Prop :=
  a.total false ≤ 1 ∧ a.total true ≤ 1

theorem State.identity_finiteMass (g : Grid) (r : Bool) (i : Fin g.size) :
    (State.identity g).finiteMass r i = if i.val = g.radius then 1 else 0 := by
  have hi : i.val < (State.identity g).masses.size := by
    rw [(State.identity g).length_eq]
    exact i.isLt
  rw [State.finiteMass,getElem!_pos (State.identity g).masses i.val hi]
  simp only [State.identity,Array.getElem_ofFn]
  by_cases h : i.val = g.radius
  · have hscale : (g.scale : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt g.scale_pos)
    simp [h,Grid.ratio,hscale]
  · simp [h]

theorem State.identity_total (g : Grid) (r : Bool) :
    (State.identity g).total r = 1 := by
  let k : Fin g.size := ⟨g.radius,by unfold Grid.size; omega⟩
  unfold State.total
  rw [Finset.sum_eq_single k]
  · simp [State.identity_finiteMass,k]
  · intro i _ hi
    have h : i.val ≠ g.radius := fun he => hi (Fin.ext he)
    simp [State.identity_finiteMass,h]
  · simp

theorem State.identity_valid (g : Grid) : (State.identity g).Valid := by
  simp [State.Valid,State.identity_total]

instance {g : Grid} (a : State g) : Decidable a.Valid :=
  inferInstanceAs (Decidable (a.total false ≤ 1 ∧ a.total true ≤ 1))

/-- A nonnegative weight on the full product grid gives an upper bound
    on the weighted mass retained by the rounded, truncated convolution.
    This one inequality covers normalization and hockey-stick overlap. -/
theorem State.compose_weighted_le {g : Grid} (a b : State g)
    (w : Nat → Rat) (hw : ∀ k, 0 ≤ w k) :
    (∑ i : Fin g.size,(a.compose b).finiteMass false i*w (i.val+g.radius)) ≤
      ∑ i : Fin g.size,∑ j : Fin g.size,
        a.finiteMass false i*b.finiteMass false j*w (i.val+j.val) := by
  let xs := a.masses.toList
  let ys := b.masses.toList
  let raw := convolve xs ys
  let S : Rat := g.scale
  have hS : 0 < S := by
    dsimp [S]
    exact_mod_cast g.scale_pos
  have hlen : raw.length = 2*g.size := by
    simp [raw,xs,ys,convolve_eq,directConvolve_length,a.length_eq,b.length_eq,two_mul]
  have hraw (i : Fin g.size) :
      (a.compose b).finiteMass false i ≤
        (raw.getD (i.val+g.radius) 0 : Rat)/(S*S) := by
    have hi : i.val < g.size := i.isLt
    have hk : i.val+g.radius < raw.length := by
      rw [hlen]
      unfold Grid.size at *
      omega
    have hd : i.val < (raw.drop g.radius).length := by
      simp only [List.length_drop,hlen]
      unfold Grid.size at *
      omega
    have ht : i.val < ((raw.drop g.radius).take g.size).length := by
      simp only [List.length_take]
      omega
    have hc : (a.compose b).masses[i.val]! =
        raw.getD (i.val+g.radius) 0 / g.scale := by
      unfold State.compose
      simp only [List.getElem!_toArray]
      rw [getElem!_pos _ _ (by simp only [List.length_map]; exact ht),
        List.getElem_map,List.getElem_take,List.getElem_drop,
        List.getD_eq_getElem _ _ hk]
      congr 2
      omega
    have hdiv : raw.getD (i.val+g.radius) 0 / g.scale*g.scale ≤ raw.getD (i.val+g.radius) 0 :=
      Nat.div_mul_le_self _ _
    have hcast : ((raw.getD (i.val+g.radius) 0 / g.scale : Nat) : Rat)*S ≤
        (raw.getD (i.val+g.radius) 0 : Rat) := by
      dsimp [S]
      exact_mod_cast hdiv
    simp only [State.finiteMass,if_false,hc]
    change ((raw.getD (i.val+g.radius) 0 / g.scale : Nat) : Rat)/S ≤ _ 
    apply (le_div_iff₀ (mul_pos hS hS)).mpr
    calc
      _ = ((raw.getD (i.val+g.radius) 0 / g.scale : Nat) : Rat)*S := by
        field_simp
      _ ≤ _ := hcast
  let f (k : Nat) : Rat := (raw.getD k 0 : Rat)/(S*S)*w k
  have hf (k : Nat) : 0 ≤ f k :=
    mul_nonneg (div_nonneg (by positivity) (mul_nonneg hS.le hS.le)) (hw k)
  calc
    _ ≤ ∑ i : Fin g.size,f (i.val+g.radius) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hraw i) (hw _)
    _ ≤ ∑ k ∈ Finset.range (xs.length+ys.length),f k := by
      rw [Fin.sum_univ_eq_sum_range (fun i => f (i+g.radius))]
      let emb : Nat ↪ Nat := ⟨fun i => i+g.radius,by intro x y h; exact Nat.add_right_cancel h⟩
      change (∑ i ∈ Finset.range g.size, f (emb i)) ≤ _
      rw [← Finset.sum_map]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hk
        have hi' := Finset.mem_range.mp hi
        change i+g.radius ∈ Finset.range (xs.length+ys.length)
        simp only [Finset.mem_range,xs,ys,Array.length_toList,a.length_eq,b.length_eq]
        unfold Grid.size at *
        omega
      · intro k _ _
        exact hf k
    _ = ∑ i : Fin g.size,∑ j : Fin g.size,
        a.finiteMass false i*b.finiteMass false j*w (i.val+j.val) := by
      have hh := convolve_weighted xs ys (fun k => w k/(S*S))
      let F (i j : Nat) : Rat :=
        ((a.masses[i]! : Rat)/S)*((b.masses[j]! : Rat)/S)*w (i+j)
      change _ = ∑ i : Fin g.size,∑ j : Fin g.size,F i.val j.val
      simp_rw [Fin.sum_univ_eq_sum_range (F _)]
      rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range g.size,F i j)]
      simp only [xs,ys,Array.length_toList,a.length_eq,b.length_eq] at hh
      calc
        _ = ∑ k ∈ Finset.range (g.size+g.size),
            (raw.getD k 0 : Rat)*(w k/(S*S)) := by
          simp only [xs,ys,Array.length_toList,a.length_eq,b.length_eq]
          apply Finset.sum_congr rfl
          intro k _
          dsimp [f]
          ring
        _ = ∑ i ∈ Finset.range g.size,∑ j ∈ Finset.range g.size,
            (xs.getD i 0 : Rat)*(ys.getD j 0 : Rat)*(w (i+j)/(S*S)) := hh
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          have hi' : i < g.size := Finset.mem_range.mp hi
          have hj' : j < g.size := Finset.mem_range.mp hj
          simp [F,xs,ys,List.getD_eq_getElem,hi',hj',a.length_eq,b.length_eq,S]
          ring

def Grid.productRatio (g : Grid) (k : Nat) : Rat :=
  g.base ^ ((k : Int)-2*(g.radius : Int))

theorem Grid.productRatio_pos (g : Grid) (k : Nat) : 0 < g.productRatio k :=
  zpow_pos (by linarith [g.base_gt]) _

theorem Grid.productRatio_shift (g : Grid) (k : Nat) :
    g.productRatio (k+g.radius) = g.ratio k := by
  unfold Grid.productRatio Grid.ratio
  push_cast
  congr 1
  ring

theorem Grid.productRatio_add (g : Grid) (i j : Nat) :
    g.productRatio (i+j) = g.ratio i*g.ratio j := by
  unfold Grid.productRatio Grid.ratio
  rw [← zpow_add₀ (show g.base ≠ 0 by linarith [g.base_gt])]
  push_cast
  congr 1
  ring

theorem State.compose_valid {g : Grid} (a b : State g) (ha : a.Valid) (hb : b.Valid) :
    (a.compose b).Valid := by
  constructor
  · have h := a.compose_weighted_le b (fun _ => 1) (fun _ => zero_le_one)
    simp only [mul_one] at h
    simp_rw [← Finset.mul_sum] at h
    rw [← Finset.sum_mul] at h
    change (a.compose b).total false ≤ a.total false*b.total false at h
    exact h.trans (mul_le_one₀ ha.1
      (Finset.sum_nonneg fun i _ => b.finiteMass_nonneg false i) hb.1)
  · have h := a.compose_weighted_le b (fun k => (g.productRatio k)⁻¹)
      (fun k => inv_nonneg.mpr (g.productRatio_pos k).le)
    have he (c : State g) (i : Fin g.size) :
        c.finiteMass true i = c.finiteMass false i*(g.ratio i.val)⁻¹ := by
      simp [State.finiteMass,div_eq_mul_inv]
    simp_rw [g.productRatio_shift,g.productRatio_add,mul_inv] at h
    simp_rw [show ∀ i j : Fin g.size,
      a.finiteMass false i*b.finiteMass false j*((g.ratio i.val)⁻¹*(g.ratio j.val)⁻¹) =
        (a.finiteMass false i*(g.ratio i.val)⁻¹)*
          (b.finiteMass false j*(g.ratio j.val)⁻¹) from fun _ _ => by ring] at h
    simp_rw [← he,← Finset.mul_sum] at h
    rw [← Finset.sum_mul] at h
    change (a.compose b).total true ≤ a.total true*b.total true at h
    exact h.trans (mul_le_one₀ ha.2
      (Finset.sum_nonneg fun i _ => b.finiteMass_nonneg true i) hb.2)

/-- The overlap of the rounded output is at most the overlap of the
    independent product, at every finite rational threshold. -/
private theorem min_scale (m x : Rat) (hm : 0 ≤ m) :
    min m (m*x) = m*min 1 x := by
  by_cases h : x ≤ 1
  · rw [min_eq_right h,min_eq_right]
    simpa using mul_le_mul_of_nonneg_left h hm
  · have h' : 1 ≤ x := le_of_not_ge h
    rw [min_eq_left h',mul_one,min_eq_left]
    simpa using mul_le_mul_of_nonneg_left h' hm

theorem State.compose_overlap_le {g : Grid} (a b : State g) (t : Rat) (ht : 0 ≤ t) :
    (∑ i : Fin g.size,min ((a.compose b).finiteMass false i)
      (t*(a.compose b).finiteMass true i)) ≤
    ∑ i : Fin g.size,∑ j : Fin g.size,
      min (a.finiteMass false i*b.finiteMass false j)
        (t*(a.finiteMass true i*b.finiteMass true j)) := by
  have hw (k : Nat) : 0 ≤ min 1 (t/g.productRatio k) :=
    le_min zero_le_one (div_nonneg ht (g.productRatio_pos k).le)
  have he (c : State g) (i : Fin g.size) :
      c.finiteMass true i = c.finiteMass false i/g.ratio i.val := rfl
  have h := a.compose_weighted_le b (fun k => min 1 (t/g.productRatio k)) hw
  calc
    _ = ∑ i : Fin g.size,(a.compose b).finiteMass false i*
          min 1 (t/g.productRatio (i.val+g.radius)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [g.productRatio_shift,he]
      let m := (a.compose b).finiteMass false i
      have hm : 0 ≤ m := (a.compose b).finiteMass_nonneg false i
      have hh : t*(m/g.ratio i.val) = m*(t/g.ratio i.val) := by ring
      change min m (t*(m/g.ratio i.val)) = m*min 1 (t/g.ratio i.val)
      rw [hh,min_scale _ _ hm]
    _ ≤ _ := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [g.productRatio_add,he,he]
      let m := a.finiteMass false i*b.finiteMass false j
      have hm : 0 ≤ m := mul_nonneg (a.finiteMass_nonneg false i) (b.finiteMass_nonneg false j)
      have hh : t*((a.finiteMass false i/g.ratio i.val)*(b.finiteMass false j/g.ratio j.val)) =
          m*(t/(g.ratio i.val*g.ratio j.val)) := by dsimp [m]; ring
      rw [hh]
      change m*min 1 (t/(g.ratio i.val*g.ratio j.val)) = min m (m*(t/(g.ratio i.val*g.ratio j.val)))
      exact (min_scale _ _ hm).symm

/-- Exact reference evaluator. The two missing masses reside on distinct
    singular atoms, so neither contributes to common overlap. -/
def State.deltaAt {g : Grid} (a : State g) (reverse : Bool) (t : Rat) : Rat :=
  max 0 (1-∑ i : Fin g.size,min (a.finiteMass reverse i) (t*a.finiteMass (!reverse) i))

/-- Complete each finite subprobability distribution at a distinct atom. -/
noncomputable def State.law {g : Grid} (a : State g) (reverse : Bool) :
    Law (Fin g.size ⊕ Bool) :=
  fun x => match x with
  | .inl i => slack (a.finiteMass reverse i)
  | .inr b => if b = reverse then slack (1-a.total reverse) else 0

theorem State.law_probability {g : Grid} (a : State g) (h : a.Valid) (reverse : Bool) :
    (a.law reverse).IsProbability := by
  have ht : a.total reverse ≤ 1 := by cases reverse; exact h.1; exact h.2
  have hn : 0 ≤ a.total reverse :=
    Finset.sum_nonneg fun i _ => a.finiteMass_nonneg reverse i
  have hsum : (∑ i : Fin g.size,slack (a.finiteMass reverse i)) = slack (a.total reverse) := by
    unfold slack State.total
    push_cast
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro i _
    exact_mod_cast a.finiteMass_nonneg reverse i
  unfold Law.IsProbability
  rw [tsum_fintype,Fintype.sum_sum_type]
  simp only [State.law,Function.comp_def]
  rw [hsum,Fintype.sum_bool]
  cases reverse <;> simp only [Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,
    zero_add,add_zero]
  all_goals
    unfold slack
    rw [← ENNReal.ofReal_add (by exact_mod_cast hn) (by exact_mod_cast sub_nonneg.mpr ht)]
    push_cast
    ring_nf
    exact ENNReal.ofReal_one

/-- Hockey-stick divergence equals one minus common overlap. -/
theorem hockeyStick_eq_overlap (p q : Law A) (hp : p.IsProbability) (c : ℝ≥0∞) :
    (∑' x,(p x-c*q x)) = 1-∑' x,min (p x) (c*q x) := by
  have hsum : (∑' x,(p x-c*q x))+(∑' x,min (p x) (c*q x)) = 1 := by
    rw [← tsum_add,← hp]
    apply tsum_congr
    intro x
    rcases le_total (p x) (c*q x) with h | h
    · rw [tsub_eq_zero_of_le h,min_eq_left h,zero_add]
    · rw [min_eq_right h,tsub_add_cancel_of_le h]
  exact ENNReal.eq_sub_of_add_eq' (by simp) hsum

theorem State.deltaAt_sound {g : Grid} (a : State g) (h : a.Valid)
    (reverse : Bool) (t : Rat) (ht : 0 ≤ t) :
    (∑' x,((a.law reverse) x-slack t*(a.law (!reverse)) x)) =
      slack (a.deltaAt reverse t) := by
  rw [hockeyStick_eq_overlap _ _ (a.law_probability h reverse)]
  have hpoint (i : Fin g.size) :
      min (slack (a.finiteMass reverse i)) (slack t*slack (a.finiteMass (!reverse) i)) =
        slack (min (a.finiteMass reverse i) (t*a.finiteMass (!reverse) i)) := by
    unfold slack
    rw [Rat.cast_min,Rat.cast_mul,← ENNReal.ofReal_mul (show 0 ≤ (t : ℝ) by exact_mod_cast ht)]
    rcases le_total (a.finiteMass reverse i) (t*a.finiteMass (!reverse) i) with h | h
    · rw [min_eq_left (by exact_mod_cast h : (a.finiteMass reverse i : ℝ) ≤
          (t : ℝ)*(a.finiteMass (!reverse) i : ℝ)),
        min_eq_left (ENNReal.ofReal_le_ofReal (by exact_mod_cast h :
          (a.finiteMass reverse i : ℝ) ≤ (t : ℝ)*(a.finiteMass (!reverse) i : ℝ)))]
    · rw [min_eq_right (by exact_mod_cast h : (t : ℝ)*(a.finiteMass (!reverse) i : ℝ) ≤
          (a.finiteMass reverse i : ℝ)),
        min_eq_right (ENNReal.ofReal_le_ofReal (by exact_mod_cast h :
          (t : ℝ)*(a.finiteMass (!reverse) i : ℝ) ≤ (a.finiteMass reverse i : ℝ)))]
  have hs (i : Fin g.size) : 0 ≤ min (a.finiteMass reverse i) (t*a.finiteMass (!reverse) i) :=
    le_min (a.finiteMass_nonneg _ _) (mul_nonneg ht (a.finiteMass_nonneg _ _))
  have hsum : (∑ i : Fin g.size,slack (min (a.finiteMass reverse i)
      (t*a.finiteMass (!reverse) i))) =
      slack (∑ i : Fin g.size,min (a.finiteMass reverse i) (t*a.finiteMass (!reverse) i)) := by
    unfold slack
    push_cast
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro i _
    exact_mod_cast hs i
  rw [tsum_fintype,Fintype.sum_sum_type]
  simp only [Function.comp_def,State.law,hpoint]
  rw [hsum,Fintype.sum_bool]
  have hs' : 0 ≤ (∑ i : Fin g.size,min (a.finiteMass reverse i) (t*a.finiteMass (!reverse) i) : Rat) :=
    Finset.sum_nonneg fun i _ => hs i
  have hzero (b : Bool) :
      min (if b = reverse then slack (1-a.total reverse) else 0)
        (slack t*(if b = !reverse then slack (1-a.total (!reverse)) else 0)) = 0 := by
    cases b <;> cases reverse <;> simp
  rw [hzero,hzero,add_zero,add_zero]
  unfold State.deltaAt slack
  rw [Rat.cast_max,Rat.cast_sub,Rat.cast_one,Rat.cast_zero,
    ENNReal.ofReal_max,ENNReal.ofReal_zero]
  rw [max_eq_right (show (0 : ℝ≥0∞) ≤ _ from bot_le)]
  rw [ENNReal.ofReal_sub _ (show 0 ≤ (↑(∑ i : Fin g.size,min (a.finiteMass reverse i)
    (t*a.finiteMass (!reverse) i)) : ℝ) by exact_mod_cast hs'),ENNReal.ofReal_one]

structure Dot where
  index : Nat
  t : Rat
  d : Rat

def slope (a b : Dot) : Rat := (b.d-a.d)/(b.t-a.t)

/-- Maintain the lower convex hull of upper-bound samples. The stack is
    in reverse threshold order; each point is pushed and popped at most once. -/
def pushDot (p : Dot) : List Dot → List Dot
  | b::a::rest =>
    if slope a b ≥ slope b p then pushDot p (a::rest) else p::b::a::rest
  | stack => p::stack

def dotMass (g : Grid) (a b : Dot) (rightSlope : Rat) : Nat :=
  (((g.scale : Rat)*b.t*(rightSlope-slope a b)).floor).toNat

/-- Slope changes are finite Q masses. Multiply by the corresponding
    likelihood ratio and round down to obtain finite fixed-point P masses. -/
def hullMasses (g : Grid) : List Dot → Array Nat → Array Nat
  | a::b::c::rest, out =>
    hullMasses g (b::c::rest) (out.set! (b.index-1) (dotMass g a b (slope b c)))
  | [a,b], out => out.set! (b.index-1) (dotMass g a b 0)
  | _, out => out

/-- Construct a pessimistic PLD from upper bounds on D(t) at the grid
    thresholds, including t below one. Use the monotone prefix minimum,
    anchor D(0)=1, and extend the hull constantly to the right.

    This is the executable reference conversion. Its domination theorem
    is required before connecting it to MultiDP's public accountant. -/
def State.ofSamples (g : Grid) (samples : Array Rat) : Option (State g) := do
  if samples.size != g.size then none else
    let mut stack : List Dot := [⟨0,0,1⟩]
    let mut ratio := g.ratio 0
    let mut upper : Rat := 1
    for i in [:samples.size] do
      upper := min upper (max (max 0 (1-ratio)) samples[i]!)
      stack := pushDot ⟨i+1,ratio,upper⟩ stack
      ratio := ratio*g.base
    let out := hullMasses g stack.reverse (Array.replicate g.size 0)
    if h : out.size = g.size then
      some ⟨out,h⟩
    else none

end OpenDP.PLD
