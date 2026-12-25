module

public import OpenDP.Transformations.BoundedVectorSum
public import OpenDP.Transformations.MomentFloat
public import TorchLean.Tensor.Contract
public import TorchLean.Tensor.Reduce.Order
public import OpenDP.Transformations.MomentBlocks
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fin.Basic
import all Init.Data.FloatArray.Basic
public import Mathlib.Data.List.Dedup
public import Std.Data.TreeMap.Lemmas

@[expose] public section

/-!
# Grouped Grams

Sums of products within groups of rows, as Gram matrices over occupied keys, and their
closeness when rows are added to a group.
-/

/-! ## Grouping -/

namespace OpenDP

set_option warningAsError true

/-- A public roster yields one output per key, including empty buckets.
    This separates grouping geometry from the statistic evaluated on a
    complete bucket. -/
def momentGroupMap {A K B : Type} [DecidableEq K] (keys : List K)
    (key : A → K) (f : List A → B) (xs : List A) : List B :=
  keys.map (fun k => f (xs.filter (fun x => key x == k)))

/-- A common key contributes the same value to both output multisets.
    A touched key contributes at most one unmatched value on each side. -/
private theorem momentGroupWitness {K B : Type} (keys : List K)
    (bad : K → Bool) (f g : K → B)
    (h : ∀ k ∈ keys, bad k = false → f k = g k) :
    SymmetricClose (keys.map f) (keys.map g) (2 * (keys.filter bad).length) := by
  induction keys with
  | nil => exact ⟨[],[],[],by simp,by simp,by simp⟩
  | cons k ks ih =>
    obtain ⟨c,a,b,hx,hy,hd⟩ := ih (fun j hj => h j (by simp [hj]))
    cases hk : bad k with
    | false =>
      have he := h k (by simp) hk
      refine ⟨f k :: c,a,b,?_,?_,?_⟩
      · simpa only [List.map_cons,List.cons_append] using hx.cons (f k)
      · simpa only [List.map_cons,List.cons_append,he] using hy.cons (g k)
      · simpa [hk] using hd
    | true =>
      refine ⟨c,f k :: a,g k :: b,?_,?_,?_⟩
      · simp only [List.map_cons]
        exact (hx.cons (f k)).trans (List.perm_middle.symm)
      · simp only [List.map_cons]
        exact (hy.cons (g k)).trans (List.perm_middle.symm)
      · simp only [List.filter_cons,hk,ite_true,List.length_cons]
        omega

/-- Grouping raw row neighbors into a fixed public roster changes at most
    one complete bucket per insertion/deletion. The bucket evaluator must
    respect permutations: a mere order-sensitive list representation
    does not satisfy multiset adjacency at distance zero. -/
theorem momentGroupMap_close {A K B : Type} [DecidableEq K]
    (keys : List K) (hkeys : keys.Nodup) (key : A → K)
    (f : List A → B) (hf : ∀ xs ys, xs.Perm ys → f xs = f ys)
    (xs ys : List A) (d : Nat) (hxy : SymmetricClose xs ys d) :
    SymmetricClose (momentGroupMap keys key f xs)
      (momentGroupMap keys key f ys) (2*d) := by
  obtain ⟨c,a,b,hx,hy,hd⟩ := hxy
  let touched := (a ++ b).map key
  let bad (k : K) : Bool := decide (k ∈ touched)
  have hcount : (keys.filter bad).length ≤ touched.length := by
    have hn := hkeys.filter bad
    apply hn.length_le_of_subset
    intro k hk
    exact of_decide_eq_true (List.mem_filter.mp hk).2
  have hsame (k : K) (_ : k ∈ keys) (hk : bad k = false) :
      f (xs.filter (fun x => key x == k)) =
      f (ys.filter (fun x => key x == k)) := by
    have hnot : k ∉ touched := of_decide_eq_false hk
    have hnil (zs : List A) (hz : ∀ x ∈ zs, x ∈ a ++ b) :
        zs.filter (fun x => key x == k) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hm
      have hmem := List.mem_filter.mp hm
      have he : key x = k := beq_iff_eq.mp hmem.2
      apply hnot
      exact List.mem_map.mpr ⟨x,hz x hmem.1,he⟩
    have ha := hnil a (fun x hx => List.mem_append_left b hx)
    have hb := hnil b (fun x hx => List.mem_append_right a hx)
    have px := hx.filter (fun x => key x == k)
    have py := hy.filter (fun x => key x == k)
    rw [List.filter_append,ha,List.append_nil] at px
    rw [List.filter_append,hb,List.append_nil] at py
    exact hf _ _ (px.trans py.symm)
  apply SymmetricClose.weaken (momentGroupWitness keys bad _ _ hsame)
  have ht : touched.length = a.length + b.length := by simp [touched]
  omega

/-- A roster sum changes only its edited bucket. No assumption that
    the bucket's full diameter is small is needed. -/
theorem momentGroupSum_cons {A K V : Type} [DecidableEq K] [NormedAddCommGroup V]
    (keys : List K) (hk : keys.Nodup) (key : A → K) (f : List A → V)
    (xs : List A) (r : A) :
    (momentGroupMap keys key f (r::xs)).sum - (momentGroupMap keys key f xs).sum =
      if key r ∈ keys then
        f (r :: xs.filter (fun x => key x == key r)) -
          f (xs.filter (fun x => key x == key r))
      else 0 := by
  induction keys with
  | nil => simp [momentGroupMap]
  | cons k ks ih =>
    have hn := List.nodup_cons.mp hk
    have ht := ih hn.2
    by_cases he : key r = k
    · subst k
      have htail : (momentGroupMap ks key f (r::xs)).sum =
          (momentGroupMap ks key f xs).sum :=
        sub_eq_zero.mp (by simpa [hn.1] using ht)
      have hhead : (r::xs).filter (fun x => key x == key r) =
          r :: xs.filter (fun x => key x == key r) := by simp
      change f ((r::xs).filter (fun x => key x == key r)) +
        (momentGroupMap ks key f (r::xs)).sum -
        (f (xs.filter (fun x => key x == key r)) + (momentGroupMap ks key f xs).sum) = _
      rw [hhead,htail]
      simp only [List.mem_cons,true_or,ite_true]
      abel
    · have hhead : (r::xs).filter (fun x => key x == k) =
          xs.filter (fun x => key x == k) := by simp [he]
      change f ((r::xs).filter (fun x => key x == k)) +
        (momentGroupMap ks key f (r::xs)).sum -
        (f (xs.filter (fun x => key x == k)) + (momentGroupMap ks key f xs).sum) = _
      rw [hhead,show ∀ a b c : V, a+b-(a+c) = b-c from fun a b c => by abel]
      simpa only [List.mem_cons,he,false_or] using ht

/-- Lift a permutation-invariant dataset statistic's single-record insertion
    bound through a multiset edit witness. Intermediate datasets need only
    satisfy the individual record predicate, not an exact-size constraint. -/
theorem momentDatasetEdit_close {A V : Type} [NormedAddCommGroup V]
    (F : List A → V) (valid : A → Prop) (C : ℝ) (hC : 0 ≤ C)
    (hp : ∀ as bs, as.Perm bs → F as = F bs)
    (hs : ∀ r zs, valid r → (∀ x ∈ zs, valid x) → ‖F (r::zs)-F zs‖ ≤ C)
    (xs ys : List A) (d : Nat) (hx : ∀ x ∈ xs, valid x)
    (hy : ∀ y ∈ ys, valid y) (hxy : SymmetricClose xs ys d) :
    ‖F xs-F ys‖ ≤ (d : ℝ)*C := by
  have happ (as cs : List A) (ha : ∀ x ∈ as, valid x) (hc : ∀ x ∈ cs, valid x) :
      ‖F (as++cs)-F cs‖ ≤ (as.length : ℝ)*C := by
    induction as with
    | nil => simp
    | cons r as ih =>
      have htail := ih (fun x hx => ha x (by simp [hx]))
      have hlocal := hs r (as++cs) (ha r (by simp)) (fun x hx => by
        rcases List.mem_append.mp hx with h | h
        · exact ha x (by simp [h])
        · exact hc x h)
      change ‖F (r::(as++cs))-F cs‖ ≤ _
      rw [show F (r::(as++cs))-F cs =
        (F (r::(as++cs))-F (as++cs))+(F (as++cs)-F cs) by abel]
      exact (norm_add_le _ _).trans (by
        simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
        linarith)
  obtain ⟨c,a,b,px,py,hd⟩ := hxy
  have hc : ∀ x ∈ c, valid x := fun x hx' => hx x (px.mem_iff.mpr (by simp [hx']))
  have ha := happ a c (fun x hx' => hx x (px.mem_iff.mpr (by simp [hx']))) hc
  have hb := happ b c (fun x hy' => hy x (py.mem_iff.mpr (by simp [hy']))) hc
  have hpx : F xs = F (a++c) := hp _ _ (px.trans List.perm_append_comm)
  have hpy : F ys = F (b++c) := hp _ _ (py.trans List.perm_append_comm)
  change ‖F xs-F ys‖ ≤ _
  rw [hpx,hpy,show F (a++c)-F (b++c) =
    (F (a++c)-F c)+(F c-F (b++c)) by abel]
  calc
    _ ≤ ‖F (a++c)-F c‖+‖F c-F (b++c)‖ := norm_add_le _ _
    _ ≤ (a.length : ℝ)*C+(b.length : ℝ)*C := by
      rw [norm_sub_rev (F c) (F (b++c))]
      exact add_le_add ha hb
    _ ≤ (d : ℝ)*C := by
      rw [← add_mul,← Nat.cast_add]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hC

/-- Lift a per-bucket insertion certificate to multiset row adjacency.
    The common witness is traversed without requiring an intermediate
    dataset to satisfy a public exact-size constraint. -/
theorem momentGroupSum_close {A K V : Type} [DecidableEq K] [NormedAddCommGroup V]
    (keys : List K) (hk : keys.Nodup) (key : A → K) (f : List A → V)
    (valid : A → Prop) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ xs ys, xs.Perm ys → f xs = f ys)
    (hstep : ∀ r xs, valid r → (∀ x ∈ xs, valid x) → key r ∈ keys →
      ‖f (r::xs) - f xs‖ ≤ C)
    (xs ys : List A) (d : Nat)
    (hx : ∀ x ∈ xs, valid x) (hy : ∀ y ∈ ys, valid y)
    (hxy : SymmetricClose xs ys d) :
    ‖(momentGroupMap keys key f xs).sum - (momentGroupMap keys key f ys).sum‖ ≤
      (d : ℝ)*C := by
  let F (zs : List A) := (momentGroupMap keys key f zs).sum
  have hp (as bs : List A) (h : as.Perm bs) : F as = F bs := by
    unfold F momentGroupMap
    congr 1
    exact List.map_congr_left (fun k _ => hf _ _ (h.filter (fun x => key x == k)))
  have hs (r : A) (zs : List A) (hr : valid r) (hz : ∀ x ∈ zs, valid x) :
      ‖F (r::zs)-F zs‖ ≤ C := by
    change ‖(momentGroupMap keys key f (r::zs)).sum -
      (momentGroupMap keys key f zs).sum‖ ≤ C
    rw [momentGroupSum_cons keys hk key f zs r]
    split
    next h =>
      exact hstep r _ hr (fun x hx => hz x (List.mem_filter.mp hx).1) h
    next _ => simpa using hC
  exact momentDatasetEdit_close F valid C hC hp hs xs ys d hx hy hxy

end OpenDP

/-! ## Grouped Grams -/

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-- Ideal normalized lifted Gram on one outer group. Each inner bucket
    contains its original bounded observations; empty outer groups yield
    zero. The denominator is the outer mass, not the inner-bucket mass. -/
def momentGroupedBucketSum {p : Nat} (xs : List (Fin p → Rat)) (i : Fin p) : Rat :=
  (xs.map (fun x => x i)).sum

def momentOuterProduct {p : Nat} (x y : Fin p → Rat) (i : Fin (p*p)) : Rat :=
  let ab := finProdFinEquiv.symm i
  x ab.1 * y ab.2

def momentGroupedBucketLift {p : Nat} (xs : List (Fin p → Rat)) : Fin (p*p) → Rat :=
  momentOuterProduct (momentGroupedBucketSum xs) (momentGroupedBucketSum xs)

def momentGroupedNumerator {p : Nat} (bs : List (List (Fin p → Rat)))
    (i : Fin (p*p)) : Rat :=
  (bs.map (fun xs => momentGroupedBucketLift xs i)).sum

def momentGroupedGram {p : Nat} (bs : List (List (Fin p → Rat)))
    (i : Fin (p*p)) : Rat :=
  momentGroupedNumerator bs i / (bs.flatten.length : Rat)

theorem momentProduct_sum {p q : Nat} (f : Fin p → Fin q → Rat) :
    (List.ofFn (fun i : Fin (p*q) =>
      f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)).sum =
      ∑ a, ∑ b, f a b := by
  rw [List.sum_ofFn]
  calc
    _ = ∑ j : Fin p × Fin q, f j.1 j.2 :=
      finProdFinEquiv.symm.sum_comp (fun j => f j.1 j.2)
    _ = _ := Fintype.sum_prod_type _

theorem momentOuterProduct_energy {p : Nat} (x y : Fin p → Rat) (a b : Rat)
    (hx : (List.ofFn (fun i => (x i)^2)).sum ≤ a^2)
    (hy : (List.ofFn (fun i => (y i)^2)).sum ≤ b^2) :
    (List.ofFn (fun i => (momentOuterProduct x y i)^2)).sum ≤ (a*b)^2 := by
  rw [List.sum_ofFn] at hx hy
  unfold momentOuterProduct
  rw [momentProduct_sum (fun i j => (x i*y j)^2)]
  simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_le_mul hx hy (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)

theorem momentGroupedBucketSum_energy {p : Nat} (xs : List (Fin p → Rat))
    (R : Rat) (hR : 0 ≤ R)
    (hx : ∀ x ∈ xs, (List.ofFn (fun i => (x i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentGroupedBucketSum xs i)^2)).sum ≤ ((xs.length : Rat)*R)^2 := by
  simpa [momentGroupedBucketSum] using momentSumEnergy_le xs (fun x => x)
    (fun _ => R) (fun _ _ => hR) hx

theorem momentGroupedBucketLift_energy {p : Nat} (xs : List (Fin p → Rat))
    (R : Rat) (hR : 0 ≤ R)
    (hx : ∀ x ∈ xs, (List.ofFn (fun i => (x i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentGroupedBucketLift xs i)^2)).sum ≤
      ((xs.length : Rat)^2*R^2)^2 := by
  have h := momentGroupedBucketSum_energy xs R hR hx
  simpa only [momentGroupedBucketLift,← pow_two,mul_pow] using
    momentOuterProduct_energy _ _ _ _ h h

private theorem momentGroupedMassSquares_le {A : Type} (bs : List (List A)) :
    (bs.map (fun xs => (xs.length : Rat)^2)).sum ≤ (bs.flatten.length : Rat)^2 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.length_append,Nat.cast_add]
    have h : 0 ≤ (b.length : Rat)*(bs.flatten.length : Rat) := by positivity
    nlinarith only [ih,h]

theorem momentGroupedNumerator_energy {p : Nat} (bs : List (List (Fin p → Rat)))
    (R : Rat) (hR : 0 ≤ R)
    (hx : ∀ x ∈ bs.flatten, (List.ofFn (fun i => (x i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentGroupedNumerator bs i)^2)).sum ≤
      ((bs.flatten.length : Rat)^2*R^2)^2 := by
  let r (b : List (Fin p → Rat)) := (b.length : Rat)^2*R^2
  have hr (b : List (Fin p → Rat)) : 0 ≤ r b := by dsimp [r]; positivity
  have he := momentSumEnergy_le bs momentGroupedBucketLift r (fun b _ => hr b)
    (fun b hb => momentGroupedBucketLift_energy b R hR
      (fun x hmem => hx x (List.mem_flatten.mpr ⟨b,hb,hmem⟩)))
  change (List.ofFn (fun i => (momentGroupedNumerator bs i)^2)).sum ≤ _ at he
  apply he.trans
  apply (sq_le_sq₀ (List.sum_nonneg (fun q hq => by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hq
    exact hr b)) (by positivity)).mpr
  dsimp only [r]
  rw [List.sum_map_mul_right]
  exact mul_le_mul_of_nonneg_right (momentGroupedMassSquares_le bs) (sq_nonneg R)

/-- Scale a finite rational vector using its whole-vector energy bound. -/
theorem momentScaleEnergy_le {k : Nat} (f : Fin k → Rat) (q r : Rat)
    (h : (List.ofFn (fun i => (f i)^2)).sum ≤ r^2) :
    (List.ofFn (fun i => (q*f i)^2)).sum ≤ (|q| * r)^2 := by
  simp_rw [mul_pow,sq_abs,List.sum_ofFn,← Finset.mul_sum]
  rw [List.sum_ofFn] at h
  exact mul_le_mul_of_nonneg_left h (sq_nonneg q)

theorem momentGroupedGram_energy {p : Nat} (bs : List (List (Fin p → Rat)))
    (R : Rat) (hR : 0 ≤ R)
    (hx : ∀ x ∈ bs.flatten, (List.ofFn (fun i => (x i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentGroupedGram bs i)^2)).sum ≤
      ((bs.flatten.length : Rat)*R^2)^2 := by
  let n := (bs.flatten.length : Rat)
  by_cases hn : n = 0
  · simp only [momentGroupedGram,show (bs.flatten.length : Rat) = 0 from hn,
      div_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),List.sum_ofFn,Finset.sum_const_zero,le_refl]
  · have hp : 0 < n := lt_of_le_of_ne (by dsimp [n]; positivity) (Ne.symm hn)
    have h := momentScaleEnergy_le (momentGroupedNumerator bs) (1/n) (n^2*R^2)
      (momentGroupedNumerator_energy bs R hR hx)
    rw [abs_of_nonneg (by positivity : 0 ≤ 1/n)] at h
    have hq : 1/n*(n^2*R^2) = n*R^2 := by field_simp
    rw [hq] at h
    simpa [momentGroupedGram,div_eq_mul_inv,mul_comm,n] using h

/-- The sum of two scaled vectors obeys the triangle bound for their
    separate whole-vector radii, including signed scales. -/
theorem momentAddScaledEnergy_le {k : Nat} (u v : Fin k → Rat) (c d a b : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : (List.ofFn (fun i => (u i)^2)).sum ≤ a^2)
    (hv : (List.ofFn (fun i => (v i)^2)).sum ≤ b^2) :
    (List.ofFn (fun i => (c*u i+d*v i)^2)).sum ≤ (|c| * a+|d| * b)^2 := by
  let f (m : Bool) (i : Fin k) := if m then c*u i else d*v i
  let r (m : Bool) := if m then |c| * a else |d| * b
  have hr (m : Bool) : 0 ≤ r m := by cases m <;> dsimp [r] <;> positivity
  have hf (m : Bool) : (List.ofFn (fun i => (f m i)^2)).sum ≤ (r m)^2 := by
    cases m
    · exact momentScaleEnergy_le v d b hv
    · exact momentScaleEnergy_le u c a hu
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,f,r,
    Bool.false_eq_true,ite_false,ite_true] using
    momentSumEnergy_le [true,false] f r (fun m _ => hr m) (fun m _ => hf m)

/-- Insertion of previously absent inner buckets in a shared outer group.
    All old inner sums are unchanged, including when one new privacy unit
    creates several buckets. The changing outer mass is included. -/
theorem momentGroupedGram_newBuckets_energy {p : Nat}
    (old new : List (List (Fin p → Rat))) (R : Rat) (hR : 0 ≤ R)
    (ho : ∀ x ∈ old.flatten, (List.ofFn (fun i => (x i)^2)).sum ≤ R^2)
    (hn : ∀ x ∈ new.flatten, (List.ofFn (fun i => (x i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentGroupedGram (old++new) i-momentGroupedGram old i)^2)).sum ≤
      ((new.flatten.length : Rat)*R^2)^2 := by
  let n := (old.flatten.length : Rat)
  let a := (new.flatten.length : Rat)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  by_cases hz : n = 0
  · have he := momentGroupedGram_energy (old++new) R hR (fun x hx => by
      rw [List.flatten_append,List.mem_append] at hx
      exact hx.elim (ho x) (hn x))
    simp only [List.flatten_append,List.length_append,Nat.cast_add,show
      (old.flatten.length : Rat) = 0 from hz,zero_add] at he
    have hzero (i : Fin (p*p)) : momentGroupedGram old i = 0 := by
      simp only [momentGroupedGram,show (old.flatten.length : Rat) = 0 from hz,div_zero]
    simpa only [hzero,sub_zero] using he
  · have hp : 0 < n := lt_of_le_of_ne (by dsimp [n]; positivity) (Ne.symm hz)
    have hsum : 0 < n+a := by positivity
    let u := momentGroupedNumerator old
    let v := momentGroupedNumerator new
    let c := 1/(n+a)
    let d := a/(n*(n+a))
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have he := momentAddScaledEnergy_le v u c (-d) (a^2*R^2) (n^2*R^2)
      (by positivity) (by positivity) (momentGroupedNumerator_energy new R hR hn)
      (momentGroupedNumerator_energy old R hR ho)
    rw [abs_of_nonneg hc,abs_neg,abs_of_nonneg hd] at he
    have hbudget : c*(a^2*R^2)+d*(n^2*R^2) = a*R^2 := by
      dsimp [c,d]
      field_simp
      ring
    have hdiff (i : Fin (p*p)) :
        momentGroupedGram (old++new) i-momentGroupedGram old i = c*v i + -d*u i := by
      unfold momentGroupedGram momentGroupedNumerator
      simp only [List.map_append,List.sum_append,List.flatten_append,List.length_append,Nat.cast_add]
      change (u i+v i)/(n+a)-u i/n = c*v i + -d*u i
      dsimp [c,d]
      field_simp
      ring
    simpa only [← hdiff,hbudget] using he

/-- One observation enters a possibly occupied inner bucket. The first
    bucket is the edited bucket; the remaining buckets are unchanged. -/
theorem momentGroupedGram_insert_energy {p : Nat}
    (bucket : List (Fin p → Rat)) (rest : List (List (Fin p → Rat)))
    (x : Fin p → Rat) (R : Rat) (hR : 0 ≤ R)
    (hx : (List.ofFn (fun i => (x i)^2)).sum ≤ R^2)
    (ho : ∀ y ∈ (bucket::rest).flatten, (List.ofFn (fun i => (y i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentGroupedGram ((x::bucket)::rest) i -
      momentGroupedGram (bucket::rest) i)^2)).sum ≤ (3*R^2)^2 := by
  let n := ((bucket::rest).flatten.length : Rat)
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hm : (((x::bucket)::rest).flatten.length : Rat) = n+1 := by
    simp only [n,List.flatten_cons,List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring
  have hnew (y : Fin p → Rat) (hy : y ∈ ((x::bucket)::rest).flatten) :
      (List.ofFn (fun i => (y i)^2)).sum ≤ R^2 := by
    simp only [List.flatten_cons,List.cons_append,List.mem_cons] at hy
    exact hy.elim (fun h => by simpa [h] using hx) (ho y)
  by_cases hz : n = 0
  · have hzero (i : Fin (p*p)) : momentGroupedGram (bucket::rest) i = 0 := by
      simp only [momentGroupedGram,show ((bucket::rest).flatten.length : Rat) = 0 from hz,div_zero]
    rw [show (fun i : Fin (p*p) => (momentGroupedGram ((x::bucket)::rest) i -
        momentGroupedGram (bucket::rest) i)^2) =
        (fun i => (momentGroupedGram ((x::bucket)::rest) i)^2) by funext i; rw [hzero,sub_zero]]
    have he := momentGroupedGram_energy ((x::bucket)::rest) R hR hnew
    rw [hm,hz,zero_add,one_mul] at he
    exact he.trans (by nlinarith only [sq_nonneg (R^2)])
  · have hp := lt_of_le_of_ne hn (Ne.symm hz)
    let s := momentGroupedBucketSum bucket
    have hb : (bucket.length : Rat) ≤ n := by
      dsimp [n]
      simp only [List.length_append,Nat.cast_add]
      exact le_add_of_nonneg_right (by positivity)
    have hs := momentGroupedBucketSum_energy bucket R hR
      (fun y hy => ho y (by simp [hy]))
    have hs' : (List.ofFn (fun i => (s i)^2)).sum ≤ (n*R)^2 :=
      hs.trans ((sq_le_sq₀ (by positivity) (by positivity)).mpr
        (mul_le_mul_of_nonneg_right hb hR))
    let f := momentOuterProduct x s
    let g := momentOuterProduct s x
    let j := momentOuterProduct x x
    have hf := momentOuterProduct_energy x s R (n*R) hx hs'
    have hg := momentOuterProduct_energy s x (n*R) R hs' hx
    have hj := momentOuterProduct_energy x x R R hx hx
    have hfg := momentAddScaledEnergy_le f g 1 1 (R*(n*R)) ((n*R)*R)
      (by positivity) (by positivity) hf hg
    simp only [one_mul,abs_one] at hfg
    let delta (i : Fin (p*p)) := f i+g i+j i
    have hd := momentAddScaledEnergy_le (fun i => f i+g i) j 1 1
      (R*(n*R)+(n*R)*R) (R*R) (by positivity) (by positivity) hfg hj
    simp only [one_mul,abs_one] at hd
    have hdelta : (List.ofFn (fun i => (delta i)^2)).sum ≤ ((2*n+1)*R^2)^2 := by
      rw [show (2*n+1)*R^2 = R*(n*R)+(n*R)*R+R*R by ring]
      exact hd
    let u := momentGroupedNumerator (bucket::rest)
    have hU := momentGroupedNumerator_energy (bucket::rest) R hR ho
    have hnum (i : Fin (p*p)) : momentGroupedNumerator ((x::bucket)::rest) i =
        u i+delta i := by
      simp only [u,delta,f,g,j,s,momentGroupedNumerator,List.map_cons,List.sum_cons,
        momentGroupedBucketLift,momentOuterProduct,momentGroupedBucketSum]
      ring
    let c := 1/(n+1)
    let d := 1/(n*(n+1))
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hd' : 0 ≤ d := by dsimp [d]; positivity
    have he := momentAddScaledEnergy_le delta u c (-d) ((2*n+1)*R^2) (n^2*R^2)
      (by positivity) (by positivity) hdelta hU
    rw [abs_of_nonneg hc,abs_neg,abs_of_nonneg hd'] at he
    have hdiff (i : Fin (p*p)) :
        momentGroupedGram ((x::bucket)::rest) i-momentGroupedGram (bucket::rest) i =
          c*delta i + -d*u i := by
      unfold momentGroupedGram
      rw [hm,hnum]
      change (u i+delta i)/(n+1)-u i/n = _
      dsimp [c,d]
      field_simp
      ring
    simp only [hdiff]
    apply he.trans
    apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
    have hbudget : c*((2*n+1)*R^2)+d*(n^2*R^2) = ((3*n+1)/(n+1))*R^2 := by
      dsimp [c,d]
      field_simp
      ring
    rw [hbudget]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg R)
    exact (div_le_iff₀ (by positivity : 0 < n+1)).mpr (by linarith)

/-- Fixed-width, pooled output: one normalized Gram per outer group,
    with no coordinate for a key or for its occupancy. -/
def momentGroupedPooled {p : Nat} (gs : List (List (List (Fin p → Rat))))
    (i : Fin (p*p)) : Rat :=
  (gs.map (fun bs => momentGroupedGram bs i)).sum

/-- Lift the new-inner-bucket bound through overlapping outer groups.
    A protected unit may contribute to any number of outer groups; its
    contribution cap is on the total number of incoming observations.
    The pairs describe unchanged old buckets and previously absent new
    buckets in each affected group. -/
theorem momentGroupedPooled_newBuckets_energy {p : Nat}
    (groups : List (List (List (Fin p → Rat)) × List (List (Fin p → Rat))))
    (b : Nat) (R : Rat) (hR : 0 ≤ R)
    (hmass : (groups.map (fun g => g.2.flatten.length)).sum ≤ b)
    (ho : ∀ g ∈ groups, ∀ x ∈ g.1.flatten,
      (List.ofFn (fun i => (x i)^2)).sum ≤ R^2)
    (hn : ∀ g ∈ groups, ∀ x ∈ g.2.flatten,
      (List.ofFn (fun i => (x i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentGroupedPooled (groups.map (fun g => g.1++g.2)) i -
      momentGroupedPooled (groups.map Prod.fst) i)^2)).sum ≤ ((b : Rat)*R^2)^2 := by
  let f (g : List (List (Fin p → Rat)) × List (List (Fin p → Rat))) (i : Fin (p*p)) :=
    momentGroupedGram (g.1++g.2) i-momentGroupedGram g.1 i
  let r (g : List (List (Fin p → Rat)) × List (List (Fin p → Rat))) :=
    (g.2.flatten.length : Rat)*R^2
  have hr (g : List (List (Fin p → Rat)) × List (List (Fin p → Rat))) : 0 ≤ r g := by
    dsimp [r]
    positivity
  have he := momentSumEnergy_le groups f r (fun g _ => hr g) (fun g hg =>
    momentGroupedGram_newBuckets_energy g.1 g.2 R hR (ho g hg) (hn g hg))
  have hdiff (gs : List (List (List (Fin p → Rat)) × List (List (Fin p → Rat))))
      (i : Fin (p*p)) :
      momentGroupedPooled (gs.map (fun g => g.1++g.2)) i -
        momentGroupedPooled (gs.map Prod.fst) i = (gs.map (fun g => f g i)).sum := by
    induction gs with
    | nil => simp [momentGroupedPooled]
    | cons g gs ih =>
      simp only [momentGroupedPooled,List.map_cons,List.sum_cons] at ih ⊢
      rw [← ih]
      dsimp [f]
      ring
  simp only [hdiff]
  apply he.trans
  apply (sq_le_sq₀ (List.sum_nonneg (fun q hq => by
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hq
    exact hr g)) (by positivity)).mpr
  dsimp only [r]
  rw [List.sum_map_mul_right]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg R)
  have hcast (gs : List (List (List (Fin p → Rat)) × List (List (Fin p → Rat)))) :
      (((gs.map (fun g => g.2.flatten.length)).sum : Nat) : Rat) =
        (gs.map (fun g => (g.2.flatten.length : Rat))).sum := by
    induction gs with
    | nil => simp
    | cons g gs ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
  rw [← hcast]
  exact_mod_cast hmass

/-- An outer group's contribution from a complete protected unit.
    Taking one such bucket per unit makes the grouping relationship
    structural, irrespective of the private outer key values. -/
def momentPrivacyBucket {G : Type} [DecidableEq G] {p : Nat}
    (g : G) (rows : List (G × (Fin p → Rat))) : List (Fin p → Rat) :=
  (rows.filter (fun row => decide (row.1 = g))).map Prod.snd

private theorem momentPrivacyBucket_count_le {G : Type} [DecidableEq G] {p : Nat}
    (keys : List G) (hk : keys.Nodup) (rows : List (G × (Fin p → Rat))) :
    (keys.map (fun g => (momentPrivacyBucket g rows).length)).sum ≤ rows.length := by
  induction rows with
  | nil => simp [momentPrivacyBucket]
  | cons y ys ih =>
    have he (ks : List G) :
        (ks.map (fun g => (momentPrivacyBucket g (y::ys)).length)).sum =
          ks.count y.1+(ks.map (fun g => (momentPrivacyBucket g ys).length)).sum := by
      induction ks with
      | nil => simp
      | cons g gs hg =>
        have hl : (momentPrivacyBucket g (y::ys)).length =
            if y.1 = g then (momentPrivacyBucket g ys).length+1
            else (momentPrivacyBucket g ys).length := by
          by_cases h : y.1 = g <;> simp [momentPrivacyBucket,h]
        simp only [List.map_cons,List.sum_cons,List.count_cons,hg,hl]
        by_cases h : y.1 = g
        · simp [h]; omega
        · simp [h,Ne.symm h]; omega
    rw [he]
    have hcount := List.nodup_iff_count_le_one.mp hk y.1
    simp only [List.length_cons]
    omega

/-- The keys can be a proof-only roster containing the union of occupied
    keys. Neither their values nor their number is part of the statistic.
    Empty buckets, including newly occupied outer groups, contribute zero. -/
def momentGroupedByPrivacyUnit {G : Type} [DecidableEq G] {p : Nat}
    (keys : List G) (units : List (List (G × (Fin p → Rat)))) (i : Fin (p*p)) : Rat :=
  momentGroupedPooled (keys.map (fun g => units.map (momentPrivacyBucket g))) i

/-- An added protected record creates new inner buckets by construction,
    even when several of its rows share an outer group with other people.
    The final bound depends on the protected record's contribution cap,
    not on the number or occupancy of the statistical groups. -/
theorem momentGroupedByPrivacyUnit_insert_energy {G : Type} [DecidableEq G] {p : Nat}
    (keys : List G) (hk : keys.Nodup)
    (units : List (List (G × (Fin p → Rat)))) (unit : List (G × (Fin p → Rat)))
    (b : Nat) (hb : unit.length ≤ b) (R : Rat) (hR : 0 ≤ R)
    (hu : ∀ rows ∈ units, ∀ row ∈ rows, (List.ofFn (fun i => (row.2 i)^2)).sum ≤ R^2)
    (hx : ∀ row ∈ unit, (List.ofFn (fun i => (row.2 i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentGroupedByPrivacyUnit keys (units++[unit]) i -
      momentGroupedByPrivacyUnit keys units i)^2)).sum ≤ ((b : Rat)*R^2)^2 := by
  let gs := keys.map (fun g => (units.map (momentPrivacyBucket g),[momentPrivacyBucket g unit]))
  have hmass : (gs.map (fun g => g.2.flatten.length)).sum ≤ b := by
    simpa only [gs,List.map_map,Function.comp_def,List.flatten_cons,List.flatten_nil,List.append_nil]
      using (momentPrivacyBucket_count_le keys hk unit).trans hb
  have ho (g : List (List (Fin p → Rat)) × List (List (Fin p → Rat))) (hg : g ∈ gs)
      (x : Fin p → Rat) (hmem : x ∈ g.1.flatten) :
      (List.ofFn (fun i => (x i)^2)).sum ≤ R^2 := by
    obtain ⟨key,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨bucket,hbucket,hx'⟩ := List.mem_flatten.mp hmem
    obtain ⟨rows,hrows,rfl⟩ := List.mem_map.mp hbucket
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hx'
    exact hu rows hrows row (List.mem_filter.mp hrow).1
  have hn (g : List (List (Fin p → Rat)) × List (List (Fin p → Rat))) (hg : g ∈ gs)
      (x : Fin p → Rat) (hmem : x ∈ g.2.flatten) :
      (List.ofFn (fun i => (x i)^2)).sum ≤ R^2 := by
    obtain ⟨key,_,rfl⟩ := List.mem_map.mp hg
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hmem
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hmem
    exact hx row (List.mem_filter.mp hrow).1
  have he := momentGroupedPooled_newBuckets_energy gs b R hR hmass ho hn
  simpa only [momentGroupedByPrivacyUnit,gs,List.map_map,Function.comp_def,List.map_append,
    List.map_cons,List.map_nil] using he

/-- Use only occupied outer keys. The roster is private internal state;
    neither the keys nor its length appear in the fixed-width release. -/
def momentGroupedKeys {G A : Type} [DecidableEq G] (units : List (List (G × A))) :
    List G := (units.flatten.map Prod.fst).dedup

theorem momentGroupedGram_perm {p : Nat} (as bs : List (List (Fin p → Rat)))
    (h : as.Perm bs) (i : Fin (p*p)) :
    momentGroupedGram as i = momentGroupedGram bs i := by
  unfold momentGroupedGram momentGroupedNumerator
  rw [(h.map (fun xs => momentGroupedBucketLift xs i)).sum_eq,h.flatten.length_eq]

theorem momentGroupedByPrivacyUnit_perm {G : Type} [DecidableEq G] {p : Nat}
    (keys : List G) (xs ys : List (List (G × (Fin p → Rat)))) (hp : xs.Perm ys)
    (i : Fin (p*p)) :
    momentGroupedByPrivacyUnit keys xs i = momentGroupedByPrivacyUnit keys ys i := by
  unfold momentGroupedByPrivacyUnit momentGroupedPooled
  simp only [List.map_map,Function.comp_def]
  congr 1
  exact List.map_congr_left (fun g _ => momentGroupedGram_perm _ _ (hp.map _) i)

private theorem momentGroupedAbsent_zero {G : Type} [DecidableEq G] {p : Nat}
    (units : List (List (G × (Fin p → Rat)))) (g : G)
    (hg : g ∉ momentGroupedKeys units) (i : Fin (p*p)) :
    momentGroupedGram (units.map (momentPrivacyBucket g)) i = 0 := by
  have hnil : ∀ rows ∈ units, momentPrivacyBucket g rows = [] := by
    intro rows hr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨r,hm,rfl⟩ := List.mem_map.mp hx
    have he := of_decide_eq_true (List.mem_filter.mp hm).2
    apply hg
    apply List.mem_dedup.mpr
    exact List.mem_map.mpr ⟨r,List.mem_flatten.mpr ⟨rows,hr,(List.mem_filter.mp hm).1⟩,he⟩
  have he : (units.map (momentPrivacyBucket g)).flatten = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨rows,hr,hx'⟩ := List.mem_flatten.mp hx
    obtain ⟨rs,hs,rfl⟩ := List.mem_map.mp hr
    rw [hnil rs hs] at hx'
    simp at hx'
  simp only [momentGroupedGram,he,List.length_nil,Nat.cast_zero,div_zero]

/-- A distinct proof-only roster containing the occupied keys represents
    exactly the same ideal statistic as the private occupied-key roster. -/
theorem momentGroupedRoster_eq {G : Type} [DecidableEq G] {p : Nat}
    (keys : List G) (hk : keys.Nodup) (units : List (List (G × (Fin p → Rat))))
    (hcover : momentGroupedKeys units ⊆ keys) (i : Fin (p*p)) :
    momentGroupedByPrivacyUnit keys units i =
      momentGroupedByPrivacyUnit (momentGroupedKeys units) units i := by
  let occupied := momentGroupedKeys units
  let f (g : G) := momentGroupedGram (units.map (momentPrivacyBucket g)) i
  have hf (ks : List G) :
      (ks.map f).sum = ((ks.filter (fun g => decide (g ∈ occupied))).map f).sum := by
    induction ks with
    | nil => rfl
    | cons g gs ih =>
      by_cases h : g ∈ occupied
      · simp [h,ih]
      · have hz := momentGroupedAbsent_zero units g h i
        simp [h,ih,f,hz]
  have hp : (keys.filter (fun g => decide (g ∈ occupied))).Perm occupied := by
    apply List.perm_iff_count.mpr
    intro g
    have hnd : (keys.filter (fun g => decide (g ∈ occupied))).Nodup :=
      hk.filter _
    have hocc : occupied.Nodup := List.nodup_dedup _
    by_cases h : g ∈ occupied
    · rw [List.count_eq_one_of_mem hnd (by simp [h,hcover h]),List.count_eq_one_of_mem hocc h]
    · simp [List.count_eq_zero_of_not_mem (show g ∉ keys.filter
        (fun g => decide (g ∈ occupied)) by simp [h]),List.count_eq_zero_of_not_mem h]
  unfold momentGroupedByPrivacyUnit momentGroupedPooled
  simp only [List.map_map,Function.comp_def]
  change (keys.map f).sum = (occupied.map f).sum
  rw [hf]
  exact (hp.map f).sum_eq

/-- The occupied-key form is invariant to permuting the protected records. -/
def momentGroupedOccupied {G : Type} [DecidableEq G] {p : Nat}
    (units : List (List (G × (Fin p → Rat)))) (i : Fin (p*p)) : Rat :=
  momentGroupedByPrivacyUnit (momentGroupedKeys units) units i

theorem momentGroupedOccupied_perm {G : Type} [DecidableEq G] {p : Nat}
    (xs ys : List (List (G × (Fin p → Rat)))) (hp : xs.Perm ys) (i : Fin (p*p)) :
    momentGroupedOccupied xs i = momentGroupedOccupied ys i := by
  unfold momentGroupedOccupied
  rw [momentGroupedByPrivacyUnit_perm _ xs ys hp]
  have hk : (momentGroupedKeys xs).Perm (momentGroupedKeys ys) :=
    (hp.flatten.map Prod.fst).dedup
  unfold momentGroupedByPrivacyUnit momentGroupedPooled
  exact ((hk.map (fun g => ys.map (momentPrivacyBucket g))).map
    (fun bs => momentGroupedGram bs i)).sum_eq

/-- A protected unit can introduce arbitrary new outer keys. Prove its
    edit bound on the union roster, including the formerly empty groups. -/
theorem momentGroupedOccupied_insert_energy {G : Type} [DecidableEq G] {p : Nat}
    (units : List (List (G × (Fin p → Rat)))) (unit : List (G × (Fin p → Rat)))
    (b : Nat) (hb : unit.length ≤ b) (R : Rat) (hR : 0 ≤ R)
    (hu : ∀ rows ∈ units, ∀ row ∈ rows, (List.ofFn (fun i => (row.2 i)^2)).sum ≤ R^2)
    (hx : ∀ row ∈ unit, (List.ofFn (fun i => (row.2 i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentGroupedOccupied (unit::units) i -
      momentGroupedOccupied units i)^2)).sum ≤ ((b : Rat)*R^2)^2 := by
  let keys := momentGroupedKeys (units++[unit])
  have hcover : momentGroupedKeys units ⊆ keys := by
    intro g hg
    change g ∈ momentGroupedKeys (units++[unit])
    simp only [momentGroupedKeys,List.mem_dedup,List.mem_map] at hg ⊢
    obtain ⟨r,hr,rfl⟩ := hg
    exact ⟨r,by simp [hr],rfl⟩
  have h (i : Fin (p*p)) : momentGroupedOccupied (unit::units) i -
      momentGroupedOccupied units i =
        momentGroupedByPrivacyUnit keys (units++[unit]) i -
        momentGroupedByPrivacyUnit keys units i := by
    have hp : (unit::units).Perm (units++[unit]) := by
      simpa only [List.singleton_append] using (List.perm_append_comm (l₁ := [unit]) (l₂ := units))
    rw [momentGroupedOccupied_perm _ _ hp i]
    change momentGroupedByPrivacyUnit keys (units++[unit]) i -
      momentGroupedByPrivacyUnit (momentGroupedKeys units) units i = _
    rw [momentGroupedRoster_eq keys (List.nodup_dedup _) units hcover]
  simp only [h]
  exact momentGroupedByPrivacyUnit_insert_energy keys (List.nodup_dedup _) units unit b hb R hR hu hx

end OpenDP

/-! ## Key buckets -/

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-- A single-pass grouping of occupied keys. Within each bucket the
    original order is retained; no dense array indexed by private keys. -/
def momentKeyBuckets {A : Type} (rows : List (Nat × A)) : Std.TreeMap Nat (List A) :=
  rows.foldr (fun (g,x) m => m.insert g (x :: (m[g]?).getD [])) ∅

def momentKeyBucket {A : Type} (g : Nat) (rows : List (Nat × A)) : List A :=
  (rows.filter (fun r => decide (r.1 = g))).map Prod.snd

theorem momentKeyBuckets_lookup {A : Type} (rows : List (Nat × A)) (g : Nat) :
    (momentKeyBuckets rows)[g]? =
      if (momentKeyBucket g rows).isEmpty then none else some (momentKeyBucket g rows) := by
  induction rows with
  | nil => simp [momentKeyBuckets,momentKeyBucket]
  | cons r rs ih =>
    rcases r with ⟨k,x⟩
    simp only [momentKeyBuckets,List.foldr_cons] at ih ⊢
    rw [Std.TreeMap.getElem?_insert]
    by_cases h : k = g
    · subst k
      rw [ih]
      have hd (xs : List A) : (if xs.isEmpty then (none : Option (List A))
          else some xs).getD [] = xs := by cases xs <;> rfl
      simp [momentKeyBucket]
      exact hd _
    · have hc : compare k g ≠ .eq := by
        simpa [compare_eq_iff_eq] using h
      have hb : momentKeyBucket g ((k,x)::rs) = momentKeyBucket g rs := by
        unfold momentKeyBucket
        rw [List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using h)]
      rw [ih,hb]
      simp [hc]

/-- A tree map's occupied entries enumerate each key once. Filtering its
    entries for a key is exactly the corresponding optional lookup. -/
theorem momentKeyBucket_toList {A : Type} (m : Std.TreeMap Nat A) (g : Nat) :
    momentKeyBucket g m.toList = (m[g]?).toList := by
  have hnd : (m.toList.map Prod.fst).Nodup := by
    rw [Std.TreeMap.map_fst_toList_eq_keys]
    exact m.nodup_keys
  cases hm : m[g]? with
  | none =>
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    have hkey : r.1 = g := of_decide_eq_true (List.mem_filter.mp hr).2
    have hmem := (List.mem_filter.mp hr).1
    have hget := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmem
    rw [hkey,hm] at hget
    contradiction
  | some v =>
    have hn : (g,v) ∈ m.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hm
    have hfilter : m.toList.filter (fun r => decide (r.1 = g)) = [(g,v)] := by
      -- There is one entry with key g, and no other entry with the same key.
      let rs := m.toList
      have h (xs : List (Nat × A)) (hxs : (xs.map Prod.fst).Nodup)
          (hv : (g,v) ∈ xs) :
          xs.filter (fun r => decide (r.1 = g)) = [(g,v)] := by
        induction xs with
        | nil => simp at hv
        | cons x xs ih =>
          obtain ⟨hd,ht⟩ := List.nodup_cons.mp hxs
          rcases List.mem_cons.mp hv with h | h
          · subst x
            have he : xs.filter (fun r => decide (r.1 = g)) = [] := by
              apply List.eq_nil_iff_forall_not_mem.mpr
              intro r hr
              apply hd
              exact List.mem_map.mpr ⟨r,(List.mem_filter.mp hr).1,
                of_decide_eq_true (List.mem_filter.mp hr).2⟩
            simp [he]
          · have he : x.1 ≠ g := fun e => hd
              (List.mem_map.mpr ⟨(g,v),h,e.symm⟩)
            simp [he,ih ht h]
      exact h rs hnd hn
    simp [momentKeyBucket,hfilter]

/-- The private roster yielded by grouping is exactly the occupied keys;
    its ordering is immaterial for the rational statistic. -/
theorem momentKeyBuckets_keys {A : Type} (rows : List (Nat × A)) :
    (momentKeyBuckets rows).keys.Perm (rows.map Prod.fst).dedup := by
  apply List.perm_iff_count.mpr
  intro g
  have hl : (momentKeyBuckets rows).keys.Nodup := (momentKeyBuckets rows).nodup_keys
  have hr := List.nodup_dedup (rows.map Prod.fst)
  have hmem : g ∈ (momentKeyBuckets rows).keys ↔ g ∈ rows.map Prod.fst := by
    rw [Std.TreeMap.mem_keys,Std.TreeMap.mem_iff_isSome_getElem?,momentKeyBuckets_lookup]
    have he : (momentKeyBucket g rows).isEmpty = false ↔ g ∈ rows.map Prod.fst := by
      rw [List.isEmpty_eq_false_iff_exists_mem]
      constructor
      · rintro ⟨x,hx⟩
        obtain ⟨r,hr,_⟩ := List.mem_map.mp hx
        exact List.mem_map.mpr ⟨r,(List.mem_filter.mp hr).1,
          of_decide_eq_true (List.mem_filter.mp hr).2⟩
      · intro h
        obtain ⟨r,hr,he⟩ := List.mem_map.mp h
        exact ⟨r.2,List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true he⟩,rfl⟩⟩
    split <;> simp_all
  by_cases h : g ∈ rows.map Prod.fst
  · rw [List.count_eq_one_of_mem hl (hmem.mpr h),
      List.count_eq_one_of_mem hr (List.mem_dedup.mpr h)]
  · rw [List.count_eq_zero_of_not_mem (fun hg => h (hmem.mp hg)),
      List.count_eq_zero_of_not_mem (fun hg => h (List.mem_dedup.mp hg))]

/-- The map lookup and reference filter agree after treating absence as
    an empty bucket. -/
theorem momentKeyBuckets_getD {A : Type} (rows : List (Nat × A)) (g : Nat) :
    ((momentKeyBuckets rows)[g]?).getD [] = momentKeyBucket g rows := by
  rw [momentKeyBuckets_lookup]
  cases momentKeyBucket g rows <;> rfl

/-- Empty inner buckets affect neither the numerator nor outer mass. -/
theorem momentGroupedGram_filter_empty {p : Nat} (bs : List (List (Fin p → Rat)))
    (i : Fin (p*p)) :
    momentGroupedGram (bs.filter (fun b => !b.isEmpty)) i = momentGroupedGram bs i := by
  have hmass : (bs.filter (fun b => !b.isEmpty)).flatten = bs.flatten := by
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [ih]
  have hnum : momentGroupedNumerator (bs.filter (fun b => !b.isEmpty)) i =
      momentGroupedNumerator bs i := by
    clear hmass
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      cases b <;> simp [momentGroupedNumerator,momentGroupedBucketLift,momentOuterProduct,
        momentGroupedBucketSum] at ih ⊢ <;> rw [ih]
  simp only [momentGroupedGram,hmass,hnum]

end OpenDP

/-! ## Shared inner groups -/

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-- A distinct roster containing all occupied keys gives the same occupied
    buckets as the executable tree map, up to ordering. -/
theorem momentKeyBuckets_roster {A : Type} (rows : List (Nat × A)) (keys : List Nat)
    (hk : keys.Nodup) (hc : rows.map Prod.fst ⊆ keys) :
    ((keys.map (fun k => momentKeyBucket k rows)).filter (fun b => !b.isEmpty)).Perm
      ((momentKeyBuckets rows).toList.map Prod.snd) := by
  let m := momentKeyBuckets rows
  let bucket (k : Nat) := momentKeyBucket k rows
  have hm (k : Nat) : (!(bucket k).isEmpty) = true ↔ k ∈ m.keys := by
    rw [Std.TreeMap.mem_keys,Std.TreeMap.mem_iff_isSome_getElem?]
    change _ ↔ ((momentKeyBuckets rows)[k]?).isSome = true
    rw [momentKeyBuckets_lookup]
    change _ ↔ (if (bucket k).isEmpty then none else some (bucket k)).isSome = true
    cases (bucket k).isEmpty <;> simp
  let ks := keys.filter (fun k => !(bucket k).isEmpty)
  have hp : ks.Perm m.keys := by
    apply List.perm_iff_count.mpr
    intro k
    have hs : ks.Nodup := hk.filter _
    have he : k ∈ ks ↔ k ∈ m.keys := by
      rw [List.mem_filter,hm]
      exact ⟨fun h => h.2,fun h => ⟨hc (List.mem_dedup.mp
        ((momentKeyBuckets_keys rows).mem_iff.mp h)),h⟩⟩
    by_cases h : k ∈ m.keys
    · rw [List.count_eq_one_of_mem hs (he.mpr h),List.count_eq_one_of_mem m.nodup_keys h]
    · rw [List.count_eq_zero_of_not_mem (fun h' => h (he.mp h')),
        List.count_eq_zero_of_not_mem h]
  have hfilter (ls : List Nat) : (ls.map bucket).filter (fun b => !b.isEmpty) =
      (ls.filter (fun k => !(bucket k).isEmpty)).map bucket := by
    induction ls with
    | nil => rfl
    | cons k ls ih =>
      simp only [List.map_cons,List.filter_cons]
      cases (bucket k).isEmpty <;> simp [ih]
  have hvalues : m.keys.map bucket = m.toList.map Prod.snd := by
    rw [← Std.TreeMap.map_fst_toList_eq_keys,List.map_map]
    apply List.map_congr_left
    intro entry hent
    have hget := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hent
    have hb := momentKeyBuckets_getD rows entry.1
    change (m[entry.1]?).getD [] = bucket entry.1 at hb
    rw [hget,Option.getD_some] at hb
    exact hb.symm
  rw [hfilter keys,← hvalues]
  exact hp.map bucket

/-- A distinct covering roster retains each row exactly once. In
    particular the sum of inner masses is the complete outer mass. -/
theorem momentKeyRoster_mass {A : Type} (rows : List (Nat × A)) (keys : List Nat)
    (hk : keys.Nodup) (hc : rows.map Prod.fst ⊆ keys) :
    (keys.map (fun k => momentKeyBucket k rows)).flatten.length = rows.length := by
  simp only [List.length_flatten,List.map_map,Function.comp_def]
  induction rows with
  | nil => simp [momentKeyBucket]
  | cons r rs ih =>
    have hr : r.1 ∈ keys := hc (by simp)
    have ht : rs.map Prod.fst ⊆ keys := fun _ h => hc (by simp [h])
    have he (ks : List Nat) :
        (ks.map (fun k => (momentKeyBucket k (r::rs)).length)).sum =
          ks.count r.1+(ks.map (fun k => (momentKeyBucket k rs).length)).sum := by
      induction ks with
      | nil => simp
      | cons k ks hks =>
        have hl : (momentKeyBucket k (r::rs)).length =
            if r.1 = k then (momentKeyBucket k rs).length+1
            else (momentKeyBucket k rs).length := by
          by_cases h : r.1 = k <;> simp [momentKeyBucket,h]
        simp only [List.map_cons,List.sum_cons,List.count_cons,hks,hl]
        by_cases h : r.1 = k
        · simp [h]; omega
        · simp [h,Ne.symm h]; omega
    rw [he,List.count_eq_one_of_mem hk hr,ih ht]
    simp [Nat.add_comm]

/-- The list of occupied inner buckets, given rows keyed by the inner key. -/
def momentSharedInner {p : Nat} (rows : List (Nat × (Fin p → Rat))) (i : Fin (p*p)) : Rat :=
  momentGroupedGram ((momentKeyBuckets rows).toList.map Prod.snd) i

theorem momentSharedInner_roster {p : Nat} (rows : List (Nat × (Fin p → Rat)))
    (keys : List Nat) (hk : keys.Nodup) (hc : rows.map Prod.fst ⊆ keys) (i : Fin (p*p)) :
    momentSharedInner rows i = momentGroupedGram (keys.map (fun k => momentKeyBucket k rows)) i := by
  rw [← momentGroupedGram_filter_empty]
  unfold momentSharedInner
  exact momentGroupedGram_perm _ _ (momentKeyBuckets_roster rows keys hk hc).symm i

theorem momentKeyBucket_perm {A : Type} (xs ys : List (Nat × A)) (hp : xs.Perm ys) (k : Nat) :
    (momentKeyBucket k xs).Perm (momentKeyBucket k ys) := by
  unfold momentKeyBucket
  exact (hp.filter _).map _

/-- A permutation inside each corresponding bucket preserves the normalized
    Gram, including its denominator. -/
theorem momentGroupedGram_congr {p : Nat} (as bs : List (List (Fin p → Rat)))
    (h : List.Forall₂ List.Perm as bs) (i : Fin (p*p)) :
    momentGroupedGram as i = momentGroupedGram bs i := by
  have hb (xs ys : List (Fin p → Rat)) (hp : xs.Perm ys) :
      momentGroupedBucketLift xs i = momentGroupedBucketLift ys i := by
    have hs : momentGroupedBucketSum xs = momentGroupedBucketSum ys := by
      funext j
      exact (hp.map (fun x => x j)).sum_eq
    simp [momentGroupedBucketLift,hs]
  have hnum : momentGroupedNumerator as i = momentGroupedNumerator bs i := by
    induction h with
    | nil => rfl
    | cons hp _ ih =>
      simp only [momentGroupedNumerator,List.map_cons,List.sum_cons] at ih ⊢
      rw [hb _ _ hp,ih]
  have hmass : as.flatten.length = bs.flatten.length := by
    clear hnum
    induction h with
    | nil => rfl
    | cons hp _ ih => simp only [List.flatten_cons,List.length_append,hp.length_eq,ih]
  simp only [momentGroupedGram,hnum,hmass]

theorem momentSharedInner_perm {p : Nat} (xs ys : List (Nat × (Fin p → Rat)))
    (hp : xs.Perm ys) (i : Fin (p*p)) : momentSharedInner xs i = momentSharedInner ys i := by
  let keys := (xs.map Prod.fst).dedup
  have hcover : xs.map Prod.fst ⊆ keys := fun _ h => List.mem_dedup.mpr h
  have hy : ys.map Prod.fst ⊆ keys := fun _ h => hcover ((hp.map Prod.fst).mem_iff.mpr h)
  rw [momentSharedInner_roster xs keys (List.nodup_dedup _) hcover,
    momentSharedInner_roster ys keys (List.nodup_dedup _) hy]
  apply momentGroupedGram_congr
  induction keys with
  | nil => exact .nil
  | cons k ks ih => exact .cons (momentKeyBucket_perm xs ys hp k) ih

/-- Put the edited inner bucket (possibly empty) first on a shared roster. -/
theorem momentSharedInner_insert_eq {p : Nat} (rows : List (Nat × (Fin p → Rat)))
    (r : Nat × (Fin p → Rat)) :
    ∃ (bucket : List (Fin p → Rat)) (rest : List (List (Fin p → Rat))),
      (∀ i, momentSharedInner (r::rows) i - momentSharedInner rows i =
        momentGroupedGram ((r.2::bucket)::rest) i - momentGroupedGram (bucket::rest) i) ∧
      (∀ x ∈ (bucket::rest).flatten, ∃ y ∈ rows, y.2 = x) := by
  let ks := ((rows.map Prod.fst).dedup).filter (· != r.1)
  let keys := r.1 :: ks
  have hnot : r.1 ∉ ks := by simp [ks]
  have hk : keys.Nodup := List.nodup_cons.mpr ⟨hnot,(List.nodup_dedup _).filter _⟩
  have hc : rows.map Prod.fst ⊆ keys := by
    intro k h
    by_cases he : k = r.1
    · simp [keys,he]
    · simp [keys,ks,he,h]
  have hc' : (r::rows).map Prod.fst ⊆ keys := by
    intro k h
    rcases List.mem_cons.mp h with h | h
    · simp [keys,h]
    · exact hc h
  let bucket := momentKeyBucket r.1 rows
  let rest := ks.map (fun k => momentKeyBucket k rows)
  have hhead : momentKeyBucket r.1 (r::rows) = r.2 :: bucket := by simp [momentKeyBucket,bucket]
  have hrest : ks.map (fun k => momentKeyBucket k (r::rows)) = rest := by
    apply List.map_congr_left
    intro k hk'
    have he : r.1 ≠ k := fun h => hnot (h ▸ hk')
    simp [momentKeyBucket,he]
  have hdiff (i : Fin (p*p)) :
      momentSharedInner (r::rows) i-momentSharedInner rows i =
        momentGroupedGram ((r.2::bucket)::rest) i-momentGroupedGram (bucket::rest) i := by
    rw [momentSharedInner_roster _ keys hk hc',momentSharedInner_roster _ keys hk hc]
    simp only [keys,List.map_cons,hhead,hrest,bucket,rest]
  refine ⟨bucket,rest,hdiff,?_⟩
  intro x hx
  obtain ⟨bs,hbs,hx'⟩ := List.mem_flatten.mp hx
  have hb : bs ∈ keys.map (fun k => momentKeyBucket k rows) := by
    simpa only [keys,List.map_cons,bucket,rest] using hbs
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx'
  exact ⟨y,(List.mem_filter.mp hy).1,rfl⟩

theorem momentSharedInner_insert_energy {p : Nat} (rows : List (Nat × (Fin p → Rat)))
    (r : Nat × (Fin p → Rat)) (R : Rat) (hR : 0 ≤ R)
    (hr : (List.ofFn (fun i => (r.2 i)^2)).sum ≤ R^2)
    (ho : ∀ x ∈ rows, (List.ofFn (fun i => (x.2 i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentSharedInner (r::rows) i-momentSharedInner rows i)^2)).sum ≤
      (3*R^2)^2 := by
  obtain ⟨bucket,rest,hdiff,hsub⟩ := momentSharedInner_insert_eq rows r
  simp only [hdiff]
  apply momentGroupedGram_insert_energy bucket rest r.2 R hR hr
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hsub x hx
  exact ho y hy

/-- Sum one scalar per occupied bucket, with a proof-only roster. -/
theorem momentKeySum_roster {A : Type} (rows : List (Nat × A)) (keys : List Nat)
    (hk : keys.Nodup) (hc : rows.map Prod.fst ⊆ keys) (f : List A → Rat) (hf : f [] = 0) :
    ((momentKeyBuckets rows).toList.map (fun e => f e.2)).sum =
      (keys.map (fun k => f (momentKeyBucket k rows))).sum := by
  have h (bs : List (List A)) :
      (bs.map f).sum = ((bs.filter (fun b => !b.isEmpty)).map f).sum := by
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [hf,ih]
  have hp := ((momentKeyBuckets_roster rows keys hk hc).map f).sum_eq
  calc
    _ = (((momentKeyBuckets rows).toList.map Prod.snd).map f).sum := by rw [List.map_map]; rfl
    _ = (((keys.map (fun k => momentKeyBucket k rows)).filter (fun b => !b.isEmpty)).map f).sum := hp.symm
    _ = _ := by rw [← h,List.map_map]; rfl

/-- Each row has an outer key and an explicit inner key. The outer mass
    is shared by all inner buckets, including buckets shared by people. -/
def momentSharedGram {p : Nat} (rows : List (Nat × (Nat × (Fin p → Rat))))
    (i : Fin (p*p)) : Rat :=
  ((momentKeyBuckets rows).toList.map (fun e => momentSharedInner e.2 i)).sum

theorem momentSharedInner_empty {p : Nat} (i : Fin (p*p)) : momentSharedInner [] i = 0 := by
  rw [momentSharedInner_roster [] [] (by simp) (by simp)]
  simp [momentGroupedGram]

theorem momentSharedGram_roster {p : Nat} (rows : List (Nat × (Nat × (Fin p → Rat))))
    (keys : List Nat) (hk : keys.Nodup) (hc : rows.map Prod.fst ⊆ keys) (i : Fin (p*p)) :
    momentSharedGram rows i = (keys.map (fun k => momentSharedInner (momentKeyBucket k rows) i)).sum :=
  momentKeySum_roster rows keys hk hc (fun rs => momentSharedInner rs i) (momentSharedInner_empty i)

theorem momentSharedGram_perm {p : Nat} (xs ys : List (Nat × (Nat × (Fin p → Rat))))
    (hp : xs.Perm ys) (i : Fin (p*p)) : momentSharedGram xs i = momentSharedGram ys i := by
  let keys := (xs.map Prod.fst).dedup
  have hc : xs.map Prod.fst ⊆ keys := fun _ h => List.mem_dedup.mpr h
  have hy : ys.map Prod.fst ⊆ keys := fun _ h => hc ((hp.map Prod.fst).mem_iff.mpr h)
  rw [momentSharedGram_roster _ keys (List.nodup_dedup _) hc,
    momentSharedGram_roster _ keys (List.nodup_dedup _) hy]
  congr 1
  exact List.map_congr_left (fun k _ => momentSharedInner_perm _ _ (momentKeyBucket_perm xs ys hp k) i)

theorem momentSharedGram_empty {p : Nat} (i : Fin (p*p)) : momentSharedGram [] i = 0 := by
  rw [momentSharedGram_roster [] [] (by simp) (by simp)]
  rfl

/-- One row changes only its outer group. -/
theorem momentSharedGram_cons_eq {p : Nat} (rows : List (Nat × (Nat × (Fin p → Rat))))
    (r : Nat × (Nat × (Fin p → Rat))) (i : Fin (p*p)) :
    momentSharedGram (r::rows) i - momentSharedGram rows i =
      momentSharedInner (r.2 :: momentKeyBucket r.1 rows) i -
        momentSharedInner (momentKeyBucket r.1 rows) i := by
  let keys := ((r::rows).map Prod.fst).dedup
  have hc : (r::rows).map Prod.fst ⊆ keys := fun _ h => List.mem_dedup.mpr h
  have ho' : rows.map Prod.fst ⊆ keys := fun _ h => hc (by simp [h])
  have hk : r.1 ∈ keys := hc (by simp)
  rw [momentSharedGram_roster _ keys (List.nodup_dedup _) hc,
    momentSharedGram_roster _ keys (List.nodup_dedup _) ho']
  let f (rs : List (Nat × (Nat × (Fin p → Rat)))) := momentSharedInner (rs.map Prod.snd) i
  have h := momentGroupSum_cons keys (List.nodup_dedup _) Prod.fst f rows r
  have he (a b : Nat) : (a == b) = decide (a = b) := by by_cases h : a = b <;> simp [h]
  simpa only [hk,ite_true,momentGroupMap,f,momentKeyBucket,he,List.map_cons] using h

theorem momentSharedGram_cons_energy {p : Nat} (rows : List (Nat × (Nat × (Fin p → Rat))))
    (r : Nat × (Nat × (Fin p → Rat))) (R : Rat) (hR : 0 ≤ R)
    (hr : (List.ofFn (fun i => (r.2.2 i)^2)).sum ≤ R^2)
    (ho : ∀ x ∈ rows, (List.ofFn (fun i => (x.2.2 i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentSharedGram (r::rows) i-momentSharedGram rows i)^2)).sum ≤
      (3*R^2)^2 := by
  simp only [momentSharedGram_cons_eq]
  apply momentSharedInner_insert_energy _ _ R hR hr
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact ho y (List.mem_filter.mp hy).1

/-- Adding a whole bounded record telescopes over its rows, no matter how
    many groups and already occupied inner buckets it touches. -/
theorem momentSharedGram_append_energy {p : Nat}
    (unit rows : List (Nat × (Nat × (Fin p → Rat)))) (R : Rat) (hR : 0 ≤ R)
    (hu : ∀ x ∈ unit, (List.ofFn (fun i => (x.2.2 i)^2)).sum ≤ R^2)
    (ho : ∀ x ∈ rows, (List.ofFn (fun i => (x.2.2 i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentSharedGram (unit++rows) i-momentSharedGram rows i)^2)).sum ≤
      (3*(unit.length : Rat)*R^2)^2 := by
  induction unit with
  | nil => simp
  | cons r rs ih =>
    have ht := ih (fun x hx => hu x (by simp [hx]))
    have hl := momentSharedGram_cons_energy (rs++rows) r R hR (hu r (by simp))
      (fun x hx => (List.mem_append.mp hx).elim (fun h => hu x (by simp [h])) (ho x))
    have he := momentAddScaledEnergy_le
      (fun i => momentSharedGram (r::(rs++rows)) i-momentSharedGram (rs++rows) i)
      (fun i => momentSharedGram (rs++rows) i-momentSharedGram rows i)
      1 1 (3*R^2) (3*(rs.length : Rat)*R^2) (by positivity) (by positivity) hl ht
    simp only [abs_one,one_mul] at he
    have hdiff (i : Fin (p*p)) : momentSharedGram ((r::rs)++rows) i-momentSharedGram rows i =
        (momentSharedGram (r::(rs++rows)) i-momentSharedGram (rs++rows) i)+
          (momentSharedGram (rs++rows) i-momentSharedGram rows i) := by simp only [List.cons_append]; ring
    rw [show 3*((r::rs).length : Rat)*R^2 = 3*R^2+3*(rs.length : Rat)*R^2 by
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; ring]
    simpa only [hdiff] using he

end OpenDP
