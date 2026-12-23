module

public import OpenDP.PureCore.Privacy

@[expose] public section

namespace OpenDP.PureCore

set_option warningAsError true

/-- How a composition measure charges public costs and what it guarantees
    in total. `sound` is the closure theorem, stated once for every child
    family: if each admission is a successful `charge` of the child's cost,
    and every admissible child satisfies the interactive contract at its
    guarantee, then the concurrent composite satisfies it at `guarantee`.
    Nothing here reads a sampler, an input or a child's realized output. -/
structure Accountant.{ui, ur, uq, us} where
  Cost : Type
  State : Type
  initial : State
  cost : PrivacyGuarantee → Option Cost
  charge : State → Cost → Option State
  guarantee : PrivacyGuarantee
  sound : ∀ {I : Type ui} {R : Type ur} {X A : Type} {Q : Type uq}
    (child : I → Protocol.{uq, us} X Q A) (x y : X)
    (g : I → Option PrivacyGuarantee) (admit : R → I → Option R) (start : R) (project : R → State),
    project start = initial →
    (∀ r i next, admit r i = some next → ∃ gi c, g i = some gi ∧ cost gi = some c ∧
      charge (project r) c = some (project next)) →
    (∀ i gi, g i = some gi → CanAdmit admit i → RosterLeafPrivacy (child i) x y gi) →
    RosterLeafPrivacy (concurrentProtocol child admit start) x y guarantee

/-- Charge a child's map at the calibration distance. A distance the map
    does not certify, or a guarantee without a cost in this measure, is
    refused. -/
def Accountant.chargeMap (a : Accountant) (d : T) (s : a.State)
    (map : T → Option PrivacyGuarantee) : Option a.State :=
  ((map d).bind a.cost).bind (a.charge s)

theorem Accountant.chargeMap_sound (a : Accountant) (d : T) (s next : a.State)
    (map : T → Option PrivacyGuarantee) (h : a.chargeMap d s map = some next) :
    ∃ g c, map d = some g ∧ a.cost g = some c ∧ a.charge s c = some next := by
  unfold Accountant.chargeMap at h
  cases hm : map d with
  | none => simp [hm] at h
  | some g =>
    cases hc : a.cost g with
    | none => simp [hm, hc] at h
    | some c => exact ⟨g, c, rfl, hc, by simpa [hm, hc] using h⟩

end OpenDP.PureCore
