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

end OpenDP
