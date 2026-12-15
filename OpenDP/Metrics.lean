module

public import OpenDP.Domains
public import OpenDP.Metrics.Definitions
public import OpenDP.Math.Majorization
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

set_option warningAsError true

namespace OpenDP

open scoped BigOperators

theorem integralRadiusClose_of_some [ExactRatCast Q] {d : Q} {r : Nat} {close : Nat → Prop}
    (hr : integralRadius d = some r) (h : integralRadiusClose d close) :
    close r := by
  rwa [integralRadiusClose, hr] at h

@[simp] theorem integralRadius_nat (n : Nat) : integralRadius n = some n := by
  simp [integralRadius, ExactRatCast.toRat?, Rat.floor_def]

@[simp] theorem integralRadiusClose_nat (n : Nat) (close : Nat → Prop) :
    integralRadiusClose n close ↔ close n := by
  simp [integralRadiusClose]

/-- A decoded integral radius preserves the same closeness predicate. -/
theorem integralRadiusClose_rebase [ExactRatCast Q] {d : Q} {r : Nat} {close : Nat → Prop}
    (hr : integralRadius d = some r) (h : integralRadiusClose d close) :
    integralRadiusClose r close :=
  (integralRadiusClose_nat r _).2 (integralRadiusClose_of_some hr h)

theorem floatLocationDistance_comm (x y : FloatLocation fmt) :
    floatLocationDistance x y = floatLocationDistance y x := by
  cases x <;> cases y <;> simp [floatLocationDistance,abs_sub_comm,eq_comm]

theorem floatLocationDistance_zero (x y : FloatLocation fmt) :
    floatLocationDistance x y = some 0 ↔ x = y := by
  cases x <;> cases y <;> simp [floatLocationDistance,abs_eq_zero,sub_eq_zero]

theorem floatLocationDistance_nonneg (x y : FloatLocation fmt) :
    0 ≤ (floatLocationDistance x y).getD 0 := by
  cases x <;> cases y <;> simp [floatLocationDistance]
  split <;> simp

theorem floatCoordinateRadius_eq [FloatCarrier A] (x y : A) :
    floatCoordinateRadius x y =
      match decodeLocation x, decodeLocation y with
      | some a, some b => some |a-b|
      | none, none => if FloatCarrier.encode x = FloatCarrier.encode y then some 0 else none
      | _, _ => none := by
  unfold floatCoordinateRadius floatLocation
  cases decodeLocation x <;> cases decodeLocation y <;> rfl

theorem floatCoordinateRadius_comm [FloatCarrier A] (x y : A) :
    floatCoordinateRadius x y = floatCoordinateRadius y x :=
  floatLocationDistance_comm _ _

theorem floatCoordinateRadius_nonneg [FloatCarrier A] (x y : A) :
    0 ≤ (floatCoordinateRadius x y).getD 0 :=
  floatLocationDistance_nonneg _ _

theorem floatCoordinateCost_comm [FloatCarrier A] (x y : A) :
    floatCoordinateCost x y = floatCoordinateCost y x := by
  unfold floatCoordinateCost
  rw [floatCoordinateRadius_comm]

theorem floatVectorCost_comm [FloatCarrier A] (power : Nat) (x y : List A) :
    floatVectorCost power x y = floatVectorCost power y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys =>
      simp only [floatVectorCost,List.zipWith,List.sum_cons]
      have he : floatCoordinateCost a b = floatCoordinateCost b a := floatCoordinateCost_comm a b
      rw [he]
      exact congrArg (_ + ·) (ih ys)

theorem floatVectorCompatible_comm [FloatCarrier A] {x y : List A}
    (h : floatVectorCompatible x y) : floatVectorCompatible y x := by
  induction x generalizing y with
  | nil => cases y <;> simp [floatVectorCompatible]
  | cons a xs ih =>
    cases y with
    | nil => simp [floatVectorCompatible]
    | cons b ys =>
      intro c d hm
      change (c,d) ∈ (b,a)::ys.zip xs at hm
      rcases List.mem_cons.mp hm with he | ht
      · cases he
        rw [floatCoordinateRadius_comm b a]
        exact h a b (by simp)
      · exact ih (fun c d hm => h c d (List.mem_cons_of_mem _ hm)) _ _ ht

def LInfDistance.rangeBound (m : LInfDistance Q) (d : Nat) : Nat :=
  if m.monotonic then d else 2*d

/-- Bounding every pair of score differences avoids choosing extrema,
    also when the candidate set is empty or restricted during peeling. -/
theorem integerLInfClose_range {m : LInfDistance Q} {x y : List Int} {d : Nat}
    (h : integerLInfClose m x y d) {a b : Int × Int}
    (ha : a ∈ x.zip y) (hb : b ∈ x.zip y) :
    (a.1-a.2)-(b.1-b.2) ≤ (m.rangeBound d : Int) := by
  have ha' := h.2.1 a ha
  have hb' := h.2.1 b hb
  by_cases hm : m.monotonic = true
  · simp only [LInfDistance.rangeBound, ite_eq_left hm]
    rcases h.2.2 hm with hn | hp
    · have hna := hn a ha
      have hnb := hn b hb
      omega
    · have hpa := hp a ha
      have hpb := hp b hb
      omega
  · simp only [LInfDistance.rangeBound, ite_eq_right hm]
    omega

/-- Joint integer contribution bounds in the units needed by linear
    query and threshold calibration. L1 to squared L2 uses the exact
    packed-vector bound. -/
def integerPartitionNorms (power n total cap : Nat) : Nat × Nat × Nat :=
  if power = 1 then
    let s := min total (n*cap)
    let b := min cap s
    (s,majorizingSquare b s,b)
  else
    let sq := min total (n*cap^2)
    let b := min cap (Nat.sqrt sq)
    (min (Nat.sqrt (n*sq)) (n*b),sq,b)

/-- Cauchy--Schwarz on list coordinates, including repeated values. -/
theorem listCauchy [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [ExistsAddOfLE R] (xs : List R) :
    xs.sum^2 ≤ (xs.length : R)*(xs.map (fun a => a^2)).sum := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin xs.length))
    (fun _ => (1 : R)) (fun i => xs[i.val])
  have hsum : (∑ i : Fin xs.length, xs[i.val]) = xs.sum := by
    rw [← List.sum_ofFn, List.ofFn_getElem]
  have hsq : (∑ i : Fin xs.length, xs[i.val]^2) = (xs.map (fun a => a^2)).sum := by
    rw [← List.sum_ofFn, List.ofFn_getElem_eq_map xs (fun a : R => a^2)]
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,hsum,hsq] using h

private theorem listNat_cauchy (xs : List Nat) :
    xs.sum^2 ≤ xs.length*(xs.map (fun a => a^2)).sum :=
  listCauchy xs

theorem integerPartitionNorms_sound (power n total cap : Nat)
    (hp : power = 1 ∨ power = 2) (xs : List Nat)
    (hcount : (xs.filter (fun a => decide (a ≠ 0))).length ≤ n)
    (hcost : (xs.map (fun a => a^power)).sum ≤ total)
    (hcap : ∀ a ∈ xs, a ≤ cap) :
    let d := integerPartitionNorms power n total cap
    xs.sum ≤ d.1 ∧ (xs.map (fun a => a^2)).sum ≤ d.2.1 ∧
      ∀ a ∈ xs, a ≤ d.2.2 := by
  let ys := xs.filter (fun a => decide (a ≠ 0))
  have hfilter (xs : List Nat) (p : Nat) (hp : 0 < p) :
      ((xs.filter (fun a => decide (a ≠ 0))).map (fun a => a^p)).sum =
        (xs.map (fun a => a^p)).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      by_cases ha : a = 0
      · subst a
        simp only [List.filter_cons,ne_eq,not_true_eq_false,decide_false,
          List.map_cons,List.sum_cons,zero_pow (Nat.ne_of_gt hp),zero_add]
        exact ih
      · rw [List.filter_cons,ite_eq_left (by simpa using ha)]
        simp only [List.map_cons,List.sum_cons,ih]
  have hsum : ys.sum = xs.sum := by simpa [ys] using hfilter xs 1 (by decide)
  have hsq : (ys.map (fun a => a^2)).sum = (xs.map (fun a => a^2)).sum :=
    hfilter xs 2 (by decide)
  have hlen : ys.length ≤ n := hcount
  have hsumCap (ys : List Nat) (p b : Nat) (hb : ∀ a ∈ ys, a ≤ b) :
      (ys.map (fun a => a^p)).sum ≤ ys.length*b^p := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have ha := Nat.pow_le_pow_left (hb a (by simp)) p
      have ht := ih (fun a ha => hb a (List.mem_cons_of_mem _ ha))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have hsingle (xs : List Nat) (p a : Nat) (ha : a ∈ xs) :
      a^p ≤ (xs.map (fun v => v^p)).sum := by
    induction xs with
    | nil => simp at ha
    | cons b ys ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      · have h := ih ha
        omega
  have hcap' : ∀ a ∈ ys, a ≤ cap := fun a ha => hcap a (List.mem_filter.mp ha).1
  rcases hp with rfl | rfl
  · let s := min total (n*cap)
    let b := min cap s
    have hs : xs.sum ≤ s := by
      apply le_min
      · simpa using hcost
      · rw [← hsum]
        have h := hsumCap ys 1 cap hcap'
        simp at h
        exact h.trans (Nat.mul_le_mul_right cap hlen)
    have hb (a : Nat) (ha : a ∈ xs) : a ≤ b := le_min (hcap a ha)
      ((by simpa using hsingle xs 1 a ha : a ≤ xs.sum).trans hs)
    have hsq' : (xs.map (fun a => a^2)).sum ≤ majorizingSquare b s := by
      by_cases hz : b = 0
      · have h := hsumCap xs 2 b hb
        rw [hz] at h
        exact h.trans (by simp)
      · exact majorizingSquare_bound xs b s (Nat.pos_of_ne_zero hz) hb hs
    exact ⟨hs,hsq',hb⟩
  · let sq := min total (n*cap^2)
    let b := min cap (Nat.sqrt sq)
    have hs : (xs.map (fun a => a^2)).sum ≤ sq := le_min hcost (by
      rw [← hsq]
      exact (hsumCap ys 2 cap hcap').trans (Nat.mul_le_mul_right _ hlen))
    have hb (a : Nat) (ha : a ∈ xs) : a ≤ b := le_min (hcap a ha)
      (Nat.le_sqrt'.mpr ((hsingle xs 2 a ha).trans hs))
    have hl : xs.sum ≤ Nat.sqrt (n*sq) := by
      apply Nat.le_sqrt'.mpr
      rw [← hsum]
      exact (listNat_cauchy ys).trans (Nat.mul_le_mul hlen (by rw [hsq]; exact hs))
    have hl' : xs.sum ≤ n*b := by
      rw [← hsum]
      have h := hsumCap ys 1 b (fun a ha => hb a (List.mem_filter.mp ha).1)
      simp at h
      exact h.trans (Nat.mul_le_mul_right _ hlen)
    exact ⟨le_min hl hl',hs,hb⟩

/-- A finite L1 or L2 bound also bounds every coordinate. No separate
    Linf bound is needed for this consequence of the joint metric. -/
theorem partitionClose_normCap [DecidableEq K] [ExactRatCast Q]
    (power : Nat) (hpower : power = 1 ∨ power = 2)
    (keys : Finset K) (cost : K → Option Rat) (d : Nat × Q × Q) (lp : Rat)
    (hp : ExactRatCast.toRat? d.2.1 = some lp)
    (h : partitionClose power keys cost d)
    (hn : ∀ k ∈ keys, 0 ≤ (cost k).getD 0) :
    ∀ k ∈ keys, ∃ v, cost k = some v ∧ v ≤ lp := by
  have h' := h.2.1
  rw [partitionRadius,hp] at h'
  intro k hk
  have hsum := (Finset.single_le_sum
    (f := fun j => (cost j).getD 0 ^ power)
    (fun j hj => pow_nonneg (hn j hj) _) hk).trans h'.2.2
  have hv := h'.2.1 k hk
  cases hc : cost k with
  | none => simp [hc] at hv
  | some v =>
    refine ⟨v,rfl,?_⟩
    have hv0 : 0 ≤ v := by simpa only [hc,Option.getD_some] using hn k hk
    simp only [hc,Option.getD_some] at hsum
    rcases hpower with rfl | rfl
    · simpa only [pow_one] using hsum
    · simpa only [abs_of_nonneg hv0,abs_of_nonneg h'.1] using sq_le_sq.mp hsum

/-- Exact finite consequences of a joint partition distance.
    Store the powered norm rather than introducing a rounded root. -/
structure PartitionBounds where
  powered : Rat
  cap : Rat
  deriving DecidableEq, Repr

/-- Intersect the available bounds. A missing finite radius is redundant
    when the other radius and the support size already imply a finite one. -/
def partitionBounds [ExactRatCast Q] (power : Nat) (d : Nat × Q × Q) :
    Option PartitionBounds :=
  if d.1 = 0 then some ⟨0,0⟩
  else match ExactRatCast.toRat? d.2.1, ExactRatCast.toRat? d.2.2 with
  | some p, some i =>
    let b := min p i
    some ⟨min (p^power) (d.1*b^power),b⟩
  | some p, none => some ⟨p^power,p⟩
  | none, some i => some ⟨d.1*i^power,i⟩
  | none, none => none

/-- The support bound is sufficient to control the norm whenever all
    coordinate costs have a finite common cap. -/
theorem partitionClose_sumCap [DecidableEq K] (power : Nat) (hpower : 0 < power)
    (keys : Finset K) (cost : K → Option Rat) (n : Nat) (b : Rat)
    (hcount : (keys.filter (fun k => cost k ≠ some 0)).card ≤ n)
    (hb : 0 ≤ b) (hn : ∀ k ∈ keys, 0 ≤ (cost k).getD 0)
    (hc : ∀ k ∈ keys, (cost k).getD 0 ≤ b) :
    (∑ k ∈ keys, (cost k).getD 0 ^ power) ≤ n*b^power := by
  let S := keys.filter (fun k => cost k ≠ some 0)
  calc
    _ = ∑ k ∈ S, (cost k).getD 0 ^ power := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk hnmem
      have he : cost k = some 0 := by
        by_contra hne
        exact hnmem (Finset.mem_filter.mpr ⟨hk,hne⟩)
      simp only [he,Option.getD_some,zero_pow (Nat.ne_of_gt hpower)]
    _ ≤ ∑ _k ∈ S, b^power :=
      Finset.sum_le_sum (fun k hk =>
        pow_le_pow_left₀ (hn k (Finset.mem_filter.mp hk).1) (hc k (Finset.mem_filter.mp hk).1) _)
    _ = (S.card : Rat)*b^power := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (pow_nonneg hb _)

theorem partitionBounds_sound [DecidableEq K] [ExactRatCast Q]
    (power : Nat) (hpower : power = 1 ∨ power = 2)
    (keys : Finset K) (cost : K → Option Rat) (d : Nat × Q × Q)
    (hn : ∀ k ∈ keys, 0 ≤ (cost k).getD 0)
    (h : partitionClose power keys cost d) (b : PartitionBounds)
    (he : partitionBounds power d = some b) :
    0 ≤ b.powered ∧ 0 ≤ b.cap ∧
      (∑ k ∈ keys, (cost k).getD 0 ^ power) ≤ b.powered ∧
      ∀ k ∈ keys, ∃ c, cost k = some c ∧ c ≤ b.cap := by
  have hpow : 0 < power := by rcases hpower with rfl | rfl <;> decide
  unfold partitionBounds at he
  split at he
  · rename_i hz
    have hb : b = ⟨0,0⟩ := (Option.some.inj he).symm
    subst b
    have hzero (k : K) (hk : k ∈ keys) : cost k = some 0 := by
      by_contra hne
      have hm : k ∈ keys.filter (fun j => cost j ≠ some 0) :=
        Finset.mem_filter.mpr ⟨hk,hne⟩
      have hp := Finset.card_pos.mpr ⟨k,hm⟩
      have h0 := h.1
      rw [hz] at h0
      omega
    refine ⟨le_rfl,le_rfl,?_,fun k hk => ⟨0,hzero k hk,le_rfl⟩⟩
    have hs : (∑ k ∈ keys, (cost k).getD 0 ^ power) = 0 := by
      calc
        _ = ∑ _k ∈ keys, (0 : Rat) := Finset.sum_congr rfl (fun k hk => by
          rw [hzero k hk,Option.getD_some,zero_pow (Nat.ne_of_gt hpow)])
        _ = 0 := by simp
    exact hs.le
  · cases hp : ExactRatCast.toRat? d.2.1 with
    | none =>
      cases hi : ExactRatCast.toRat? d.2.2 with
      | none => simp [hp,hi] at he
      | some i =>
        have hb : b = ⟨d.1*i^power,i⟩ := by
          simpa only [hp,hi,Option.some.injEq] using he.symm
        subst b
        have hi' := h.2.2
        rw [partitionRadius,hi] at hi'
        refine ⟨mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hi'.1 _),hi'.1,?_,hi'.2⟩
        exact partitionClose_sumCap power hpow keys cost d.1 i h.1 hi'.1 hn
          (fun k hk => by obtain ⟨c,hc,hle⟩ := hi'.2 k hk; simpa only [hc,Option.getD_some] using hle)
    | some p =>
      have hp' := h.2.1
      rw [partitionRadius,hp] at hp'
      have hpcap := partitionClose_normCap power hpower keys cost d p hp h hn
      cases hi : ExactRatCast.toRat? d.2.2 with
      | none =>
        have hb : b = ⟨p^power,p⟩ := by
          simpa only [hp,hi,Option.some.injEq] using he.symm
        subst b
        exact ⟨pow_nonneg hp'.1 _,hp'.1,hp'.2.2,hpcap⟩
      | some i =>
        have hb : b = ⟨min (p^power) (d.1*(min p i)^power),min p i⟩ := by
          simpa only [hp,hi,Option.some.injEq] using he.symm
        subst b
        have hi' := h.2.2
        rw [partitionRadius,hi] at hi'
        have hncap : 0 ≤ min p i := le_min hp'.1 hi'.1
        have hcap (k : K) (hk : k ∈ keys) : ∃ c, cost k = some c ∧ c ≤ min p i := by
          obtain ⟨c,hc,hcp⟩ := hpcap k hk
          obtain ⟨v,hv,hvi⟩ := hi'.2 k hk
          have hv' : c = v := Option.some.inj (hc.symm.trans hv)
          exact ⟨c,hc,le_min hcp (by rw [hv']; exact hvi)⟩
        refine ⟨le_min (pow_nonneg hp'.1 _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hncap _)),hncap,le_min hp'.2.2 ?_,hcap⟩
        exact partitionClose_sumCap power hpow keys cost d.1 (min p i) h.1 hncap hn
          (fun k hk => by obtain ⟨c,hc,hle⟩ := hcap k hk; simpa only [hc,Option.getD_some] using hle)

/-- Bounds on a finite set of coordinate costs in the normalized units. -/
def PartitionBounds.Holds [DecidableEq K] (b : PartitionBounds) (power : Nat)
    (keys : Finset K) (cost : K → Option Rat) : Prop :=
  0 ≤ b.powered ∧ 0 ≤ b.cap ∧
    (∑ k ∈ keys, (cost k).getD 0 ^ power) ≤ b.powered ∧
    ∀ k ∈ keys, ∃ c, cost k = some c ∧ c ≤ b.cap

/-- Integrality of coordinate costs permits flooring both powered
    sensitivity and the coordinate cap. -/
def PartitionBounds.round (b : PartitionBounds) (integral : Bool) : PartitionBounds :=
  if integral then ⟨(⌊b.powered⌋₊ : Rat),(⌊b.cap⌋₊ : Rat)⟩ else b

theorem PartitionBounds.round_sound [DecidableEq K] (b : PartitionBounds) (integral : Bool)
    (power : Nat) (keys : Finset K) (cost : K → Option Rat)
    (h : b.Holds power keys cost)
    (hi : integral = true → ∀ k ∈ keys, ∃ n : Nat, (cost k).getD 0 = n) :
    (b.round integral).Holds power keys cost := by
  cases integral
  · exact h
  · have hcast (k : K) (hk : k ∈ keys) :
        ((⌊(cost k).getD 0⌋₊ : Nat) : Rat) = (cost k).getD 0 := by
      obtain ⟨n,hn⟩ := hi rfl k hk
      rw [hn]
      simp
    have hsum : ((∑ k ∈ keys, ⌊(cost k).getD 0⌋₊ ^ power : Nat) : Rat) =
        ∑ k ∈ keys, (cost k).getD 0 ^ power := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl (fun k hk => by rw [Nat.cast_pow,hcast k hk])
    have hfloor : (∑ k ∈ keys, ⌊(cost k).getD 0⌋₊ ^ power : Nat) ≤ ⌊b.powered⌋₊ :=
      Nat.le_floor (by rw [hsum]; exact h.2.2.1)
    have hsum' : (∑ k ∈ keys, (cost k).getD 0 ^ power) ≤ (⌊b.powered⌋₊ : Rat) := by
      rw [← hsum]
      exact_mod_cast hfloor
    change (⟨(⌊b.powered⌋₊ : Rat),(⌊b.cap⌋₊ : Rat)⟩ : PartitionBounds).Holds power keys cost
    refine ⟨Nat.cast_nonneg _,Nat.cast_nonneg _,hsum',?_⟩
    intro k hk
    obtain ⟨c,hc,hle⟩ := h.2.2.2 k hk
    have he := hcast k hk
    rw [hc,Option.getD_some] at he
    refine ⟨c,hc,?_⟩
    have hf : ⌊c⌋₊ ≤ ⌊b.cap⌋₊ := Nat.le_floor (he.trans_le hle)
    rw [← he]
    change (⌊c⌋₊ : Rat) ≤ (⌊b.cap⌋₊ : Rat)
    exact_mod_cast hf

def PartitionBounds.isZero (b : PartitionBounds) : Bool :=
  b.powered == 0 || b.cap == 0

theorem PartitionBounds.zero_sound [DecidableEq K] (b : PartitionBounds)
    (power : Nat) (_hp : 0 < power) (keys : Finset K) (cost : K → Option Rat)
    (h : b.Holds power keys cost) (hz : b.isZero = true)
    (hn : ∀ k ∈ keys, 0 ≤ (cost k).getD 0) :
    ∀ k ∈ keys, cost k = some 0 := by
  intro k hk
  obtain ⟨v,hv,hle⟩ := h.2.2.2 k hk
  have hv0 : 0 ≤ v := by simpa only [hv,Option.getD_some] using hn k hk
  simp only [PartitionBounds.isZero,Bool.or_eq_true,beq_iff_eq] at hz
  rcases hz with hsum | hcap
  · have hsmall := (Finset.single_le_sum
      (f := fun j => (cost j).getD 0 ^ power)
      (fun j hj => pow_nonneg (hn j hj) _) hk).trans h.2.2.1
    rw [hv,Option.getD_some,hsum] at hsmall
    have he : v = 0 := by
      by_contra hne
      exact (not_lt_of_ge hsmall) (pow_pos (lt_of_le_of_ne hv0 (Ne.symm hne)) _)
    rw [hv,he]
  · rw [hcap] at hle
    rw [hv,le_antisymm hle hv0]

theorem integerMapValue_cast [DecidableEq K] [IntegerCarrier A]
    (xs : List (K × A)) (k : K) :
    (integerMapValue xs k : Rat) =
      mapValue (fun x : A => (IntegerCarrier.embed x : Rat)) xs k := by
  unfold integerMapValue alignedMapValue mapValue
  cases mapLookup xs k <;> rfl

end OpenDP
