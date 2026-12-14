module

public import OpenDP.Measurements.Threshold

@[expose] public section

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange
open Numerics

set_option warningAsError true

/-- Finite locations use exact rationals, with the two zero encodings
    identified. Nonfinite locations retain their original representation,
    since a finite distance requires equality at such coordinates. -/
abbrev FloatMapLocation (fmt : ReleaseFormat) := Sum Rat (Model fmt.val)

instance : Zero (FloatMapLocation fmt) := ⟨Sum.inl 0⟩

def floatMapEmbed [FloatCarrier A] (x : A) : FloatMapLocation (FloatCarrier.format (A := A)) :=
  match decodeLocation x with
  | some q => .inl q
  | none => .inr (FloatCarrier.encode x)

def floatMapLocationDistance (x y : FloatMapLocation fmt) : Option Rat :=
  match x,y with
  | .inl a,.inl b => some |a-b|
  | .inr a,.inr b => if a = b then some 0 else none
  | _,_ => none

theorem floatMapLocationDistance_comm (x y : FloatMapLocation fmt) :
    floatMapLocationDistance x y = floatMapLocationDistance y x := by
  cases x <;> cases y <;> simp [floatMapLocationDistance,abs_sub_comm,eq_comm]

theorem floatMapLocationDistance_zero (x y : FloatMapLocation fmt) :
    floatMapLocationDistance x y = some 0 ↔ x = y := by
  cases x <;> cases y <;> simp [floatMapLocationDistance,abs_eq_zero,sub_eq_zero]

theorem floatMapLocationDistance_nonneg (x y : FloatMapLocation fmt) :
    0 ≤ (floatMapLocationDistance x y).getD 0 := by
  cases x <;> cases y <;> simp [floatMapLocationDistance]
  split <;> simp

theorem floatMapLocationDistance_agrees [FloatCarrier A] (x y : Option A) :
    floatMapLocationDistance ((x.map floatMapEmbed).getD 0) ((y.map floatMapEmbed).getD 0) =
      floatMapCost x y := by
  cases x with
  | none =>
    cases y with
    | none => simp [floatMapLocationDistance,floatMapCost]
    | some b =>
      cases hb : decodeLocation b <;>
        simp [floatMapCost,floatMapEmbed,hb,floatMapLocationDistance,abs_neg]
  | some a =>
    cases y with
    | none =>
      cases ha : decodeLocation a <;>
        simp [floatMapCost,floatMapEmbed,ha,floatMapLocationDistance]
    | some b =>
      cases ha : decodeLocation a <;> cases hb : decodeLocation b <;>
        simp [floatMapCost,floatCoordinateRadius,floatMapEmbed,ha,hb,floatMapLocationDistance]

/-- The same partition metric is expressed on the sorted union of keys
    used by the sparse-release proof. -/
theorem floatMapClose_aligned [LinearOrder K] [FloatCarrier A] [ExactRatCast Q]
    (power : Nat) (hpower : power = 1 ∨ power = 2) (xs ys : List (K × A)) (d : Nat × Q × Q) (lp linf : Rat)
    (hp : ExactRatCast.toRat? d.2.1 = some lp)
    (hi : ExactRatCast.toRat? d.2.2 = some linf)
    (h : floatMapClose power xs ys d) :
    let keys := (mapKeys xs ys).sort
    let left := alignedMapValue floatMapEmbed 0 xs
    let right := alignedMapValue floatMapEmbed 0 ys
    let cost (k : K) := floatMapLocationDistance (left k) (right k)
    (keys.map (fun k => (cost k).getD 0 ^ power)).sum ≤ lp^power ∧
    (keys.filter (fun k => decide (left k ≠ right k))).length ≤ d.1 ∧
    ∀ k ∈ keys, ∃ c, cost k = some c ∧ c ≤ min lp linf := by
  classical
  let S := mapKeys xs ys
  let keys := S.sort
  let left := alignedMapValue floatMapEmbed 0 xs
  let right := alignedMapValue floatMapEmbed 0 ys
  let cost (k : K) := floatMapLocationDistance (left k) (right k)
  have hc : (fun k => floatMapCost (mapLookup xs k) (mapLookup ys k)) = cost := by
    funext k
    exact (floatMapLocationDistance_agrees _ _).symm
  change partitionClose power S _ d at h
  rw [hc] at h
  have hnormCap := partitionClose_normCap power hpower S cost d lp hp h
    (fun _ _ => floatMapLocationDistance_nonneg _ _)
  obtain ⟨h0,hp',hi'⟩ := h
  rw [partitionRadius,hp] at hp'
  rw [partitionRadius,hi] at hi'
  have hsum : (keys.map (fun k => (cost k).getD 0 ^ power)).sum ≤ lp^power := by
    have he := List.sum_toFinset (fun k => (cost k).getD 0 ^ power) (Finset.sort_nodup S (· ≤ ·))
    rw [Finset.sort_toFinset] at he
    rw [← he]
    exact hp'.2.2
  have hfilter : (keys.filter (fun k => decide (left k ≠ right k))).toFinset =
      S.filter (fun k => cost k ≠ some 0) := by
    ext k
    simp [keys,cost,floatMapLocationDistance_zero]
  have hlen : (keys.filter (fun k => decide (left k ≠ right k))).length ≤ d.1 := by
    rw [← List.toFinset_card_of_nodup ((Finset.sort_nodup S (· ≤ ·)).filter _),hfilter]
    exact h0
  refine ⟨hsum,hlen,?_⟩
  intro k hk
  have hmem : k ∈ S := by simpa [keys] using hk
  obtain ⟨u,hu,hle⟩ := hi'.2 k hmem
  obtain ⟨v,hv,hvle⟩ := hnormCap k hmem
  have he : u = v := Option.some.inj (hu.symm.trans hv)
  exact ⟨u,hu,le_min (by rw [he]; exact hvle) hle⟩

end OpenDP
