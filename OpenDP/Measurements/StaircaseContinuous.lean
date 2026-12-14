module

public import OpenDP.Measurements.Vector
public import Mathlib.Data.Rat.Floor

@[expose] public section

namespace OpenDP

set_option warningAsError true

def continuousStaircaseGroups (delta rd : Nat) (d : Rat) : Nat :=
  (d*rd/delta).ceil.toNat

theorem continuousStaircaseGroups_covers (delta rd : Nat) (d : Rat)
    (hd : 0 < delta) (hrd : 0 < rd) (h : 0 ≤ d) :
    d ≤ (delta : Rat)*continuousStaircaseGroups delta rd d/rd := by
  unfold continuousStaircaseGroups
  let q := d*rd/delta
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hc : q ≤ (q.ceil : Rat) := Rat.le_ceil
  have hi : 0 ≤ q.ceil := by
    have hc' := hq.trans hc
    exact_mod_cast hc'
  have hn : ((q.ceil.toNat : Nat) : Rat) = (q.ceil : Rat) := by
    exact_mod_cast Int.toNat_of_nonneg hi
  change d ≤ (delta : Rat)*(q.ceil.toNat : Rat)/rd
  rw [hn]
  have hd' : 0 < (delta : Rat) := by positivity
  have hr' : 0 < (rd : Rat) := by positivity
  dsimp [q] at hc
  apply (le_div_iff₀ hr').2
  have hc' := (div_le_iff₀ hd').1 hc
  linarith

def continuousStaircaseMap [ExactRatCast Q] (delta rd en ed : Nat) (d : Q) :
    PrivacyGuarantee :=
  match ExactRatCast.toRat? d with
  | none => .symmetric {}
  | some q => .pureDP (Numerics.roundUp
      ((en : Rat)*(continuousStaircaseGroups delta rd q : Rat)/ed))

end OpenDP
