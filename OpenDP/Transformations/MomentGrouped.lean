module

public import OpenDP.Transformations.TorchScatter
public import OpenDP.Transformations.MomentGrouping
public import Mathlib.Data.List.Dedup

@[expose] public section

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
