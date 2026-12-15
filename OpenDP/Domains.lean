module

public import OpenDP.Core
public import OpenDP.Numerics.ReleaseRounding
public import OpenDP.Domains.Definitions

@[expose] public section

set_option warningAsError true

namespace OpenDP

theorem Bounds.saturate_member (b : Bounds Int) (h : b.consistent) (x : Int) :
    b.member (b.saturate x) := by
  cases b with
  | mk lo hi =>
    cases lo <;> cases hi <;> simp [Bounds.saturate,Bounds.member,Bounds.consistent] at *; omega

theorem Bounds.saturate_le_add (b : Bounds Int) (x y : Int) (d : Nat)
    (h : x ≤ y + (d : Int)) :
    b.saturate x ≤ b.saturate y + (d : Int) := by
  cases b with
  | mk lo hi =>
    cases lo <;> cases hi <;> simp [Bounds.saturate] <;> omega

theorem signedCarrierBounds_consistent (width : Nat) :
    (signedCarrierBounds width).consistent := by
  have h : 0 < (2 : Int) ^ (width - 1) := by positivity
  simp only [signedCarrierBounds, Bounds.consistent]
  omega

end OpenDP
