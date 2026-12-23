module

public import OpenDP.RosterLeaves

@[expose] public section

namespace OpenDP.PureCore

set_option warningAsError true

/-- Transport the interactive contract between protocols with the same
    views. The good protocols are reused, so the same witnesses work for
    every analyst and horizon. -/
theorem RosterLeafPrivacy.of_views.{uq, us} {X Y A : Type} {Q : Type uq}
    {p : Protocol.{uq, us} X Q A} {v : Protocol.{uq, us} Y Q A} {x y : X} {x' y' : Y}
    {g : PrivacyGuarantee}
    (hx : ∀ h n, p.view x h n = v.view x' h n) (hy : ∀ h n, p.view y h n = v.view y' h n)
    (hv : RosterLeafPrivacy v x' y' g) : RosterLeafPrivacy p x y g := by
  have mixture (rev : Bool) (d : Rat) (H : Law (History Q A) → Law (History Q A) → Prop)
      (h : v.StrongMixture (if rev then y' else x') (if rev then x' else y') d H) :
      p.StrongMixture (if rev then y else x) (if rev then x else y) d H := by
    obtain ⟨h0,h1,good,hgood⟩ := h
    refine ⟨h0,h1,good,fun a n => ?_⟩
    cases rev <;> simpa only [Bool.false_eq_true, ite_false, ite_true, hx, hy] using hgood a n
  exact ⟨fun a n => by rw [hx,hy]; exact hv.views a n,
    fun rev _ _ hb he hp hl => mixture rev _ _ (hv.approxDP rev _ _ hb he hp hl),
    fun rev _ hb hp hl => mixture rev _ _ (hv.renyi rev _ hb hp hl),
    fun rev _ hb hp hl => mixture rev _ _ (hv.zcdp rev _ hb hp hl)⟩

/-- Transport along state refinements at both inputs. -/
theorem RosterLeafPrivacy.of_refinement.{uq, us} {X Y A : Type} {Q : Type uq}
    {p : Protocol.{uq, us} X Q A} {v : Protocol.{uq, us} Y Q A} {x y : X} {x' y' : Y}
    {g : PrivacyGuarantee}
    (left : p.StateRefinement v x x') (right : p.StateRefinement v y y')
    (hv : RosterLeafPrivacy v x' y' g) : RosterLeafPrivacy p x y g := by
  have mixture (rev : Bool) (d : Rat) (H : Law (History Q A) → Law (History Q A) → Prop)
      (h : v.StrongMixture (if rev then y' else x') (if rev then x' else y') d H) :
      p.StrongMixture (if rev then y else x) (if rev then x else y) d H := by
    cases rev
    · exact left.strongMixture right (by simpa using h)
    · exact right.strongMixture left (by simpa using h)
  exact ⟨fun a n => by rw [left.view_eq, right.view_eq]; exact hv.views a n,
    fun rev _ _ hb he hp hl => mixture rev _ _ (hv.approxDP rev _ _ hb he hp hl),
    fun rev _ hb hp hl => mixture rev _ _ (hv.renyi rev _ hb hp hl),
    fun rev _ hb hp hl => mixture rev _ _ (hv.zcdp rev _ hb hp hl)⟩

end OpenDP.PureCore
