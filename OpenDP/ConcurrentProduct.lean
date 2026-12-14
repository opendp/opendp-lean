module

public import OpenDP.ConcurrentDP

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- Each position in a fixed public list is initialized exactly once,
    in order. No further creation is authorized after the list is spent. -/
def fixedRosterCharge [DecidableEq I] (rest : List I) (i : I) : Option (List I) :=
  match rest with
  | [] => none
  | j::js => if i = j then some js else none

def rosterSlack (delta : I → Rat) (ids : List I) : Rat :=
  (scalarMixtureTotal (ids.map fun i => (0,delta i))).2

private theorem rosterSlack_valid (delta : I → Rat) (ids : List I)
    (hd : ∀ i, 0 ≤ delta i ∧ delta i ≤ 1) :
    0 ≤ rosterSlack delta ids ∧ rosterSlack delta ids ≤ 1 :=
  (scalarMixtureTotal_valid _ (by
    intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨le_rfl,hd i⟩)).2

theorem rosterSlack_weight (delta : I → Rat) (ids : List I)
    (hd : ∀ i, 0 ≤ delta i ∧ delta i ≤ 1) :
    1-slack (rosterSlack delta ids) = (ids.map (fun i => 1-slack (delta i))).prod := by
  induction ids with
  | nil => simp [rosterSlack,scalarMixtureTotal,slack]
  | cons i rest ih =>
    change 1-slack (productSlack (delta i) (rosterSlack delta rest)) =
      (1-slack (delta i))*(rest.map (fun i => 1-slack (delta i))).prod
    have hr := rosterSlack_valid delta rest hd
    rw [productSlack_weight _ _ (hd i).1 (hd i).2 hr.1 hr.2,ih]

private theorem rosterProduct_ge_one (ids : List I) (f : I → ℝ≥0∞)
    (hf : ∀ i, 1 ≤ f i) : 1 ≤ (ids.map f).prod := by
  induction ids with
  | nil => exact le_rfl
  | cons i rest ih =>
    change 1 ≤ f i * (rest.map f).prod
    simpa only [one_mul] using mul_le_mul' (hf i) ih

/-- Fixed nonadaptive composition retains the same multiplicative
    Rényi powers and mixture slack as ordinary product accounting.
    The family can contain every order of a curve. -/
theorem concurrent_fixedRenyiProduct [DecidableEq I]
    (child : I → Protocol X Q A) (x y : X) (ids : List I)
    (order : J → ℝ) (reverse : J → Bool) (ha : ∀ j, 1 < order j)
    (cost : I → J → ℝ≥0∞) (delta : I → Rat)
    (hc : ∀ i j, 1 ≤ cost i j)
    (hD : rosterSlack delta ids < 1)
    (hcost : ∀ i, (child i).StrongMixture x y (delta i)
      (IndexedRenyiBound order reverse (cost i))) :
    (concurrentProtocol child fixedRosterCharge ids).StrongMixture x y
      (rosterSlack delta ids)
      (IndexedRenyiBound order reverse (fun j => (ids.map (fun i => cost i j)).prod)) := by
  have hd (i : I) : 0 ≤ delta i ∧ delta i ≤ 1 := ⟨(hcost i).1,(hcost i).2.1.le⟩
  apply concurrent_strongRenyi child x y order reverse ha cost
    (fun rest j => (rest.map (fun i => cost i j)).prod)
    delta (fun rest => 1-slack (rosterSlack delta rest))
    fixedRosterCharge ids (fun _ => True) _ (rosterSlack_valid delta ids hd).1 hD
    trivial le_rfl (fun _ _ => tsub_le_self)
    (fun rest _ j => rosterProduct_ge_one rest _ (fun i => hc i j)) ?_ hcost
  intro rest i next _ h
  cases rest with
  | nil => simp [fixedRosterCharge] at h
  | cons k rest =>
    by_cases hi : i = k
    · subst k
      have hn : rest = next := by simpa [fixedRosterCharge] using h
      subst next
      refine ⟨trivial,?_,fun j => le_rfl⟩
      rw [rosterSlack_weight delta (i::rest) hd,rosterSlack_weight delta rest hd]
      exact le_rfl
    · simp [fixedRosterCharge,hi] at h

/-- The same roster argument retains the ordinary product of exact
    likelihood-ratio factors, including approximate-DP mixture slack. -/
theorem concurrent_fixedDPProduct [DecidableEq I]
    (child : I → Protocol X Q A) (x y : X) (ids : List I)
    (cost : I → ℝ≥0∞) (delta : I → Rat)
    (hc : ∀ i, 1 ≤ cost i) (hD : rosterSlack delta ids < 1)
    (hcost : ∀ i, (child i).StrongMixture x y (delta i) (PureRatioBound (cost i))) :
    (concurrentProtocol child fixedRosterCharge ids).StrongMixture x y
      (rosterSlack delta ids) (PureRatioBound ((ids.map cost).prod)) := by
  have hd (i : I) : 0 ≤ delta i ∧ delta i ≤ 1 := ⟨(hcost i).1,(hcost i).2.1.le⟩
  apply concurrent_strongDP child x y cost
    (fun rest => (rest.map cost).prod) delta
    (fun rest => 1-slack (rosterSlack delta rest))
    fixedRosterCharge ids (fun _ => True) _ (rosterSlack_valid delta ids hd).1 hD
    trivial le_rfl (fun _ _ => tsub_le_self)
    (fun rest _ => rosterProduct_ge_one rest cost hc) ?_ hcost
  intro rest i next _ h
  cases rest with
  | nil => simp [fixedRosterCharge] at h
  | cons k rest =>
    by_cases hi : i = k
    · subst k
      have hn : rest = next := by simpa [fixedRosterCharge] using h
      subst next
      refine ⟨trivial,?_,le_rfl⟩
      rw [rosterSlack_weight delta (i::rest) hd,rosterSlack_weight delta rest hd]
      exact le_rfl
    · simp [fixedRosterCharge,hi] at h

end OpenDP
