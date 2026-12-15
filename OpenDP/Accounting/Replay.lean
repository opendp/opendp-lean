module

public import OpenDP.Accounting.Budget
public import OpenDP.Protocols
public meta import Mathlib.Tactic.Linarith

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- Replay a public admission policy on an uncapped transcript. A rejected
    query or an over-budget prefix makes the entire transcript inadmissible. -/
def replayBudget (admit : R → Q → Option R) (initial : R) :
    History Q (Option A) → Option R
  | [] => some initial
  | (_,none)::_ => none
  | (q,some _)::history => (replayBudget admit initial history).bind (fun r => admit r q)

theorem optionalScalarCharge_sound (cost : I → Option (Rat × Rat))
    (r next : Rat × Rat) (i : I)
    (h : (cost i).bind (scalarBudgetCharge r) = some next) :
    ∃ c, cost i = some c ∧ c.2 < 1 ∧ scalarBudgetCharge r c = some next := by
  cases hc : cost i with
  | none => simp [hc] at h
  | some c =>
    have hn : scalarBudgetCharge r c = some next := by simpa [hc] using h
    have hd : c.2 < 1 := by
      unfold scalarBudgetCharge at hn
      split at hn
      next hfit => exact lt_of_le_of_lt hfit.2.2.2.1 hfit.2.2.2.2
      next => contradiction
    exact ⟨c,rfl,hd,hn⟩

/-- A transcript with valid scalar costs that fits the fixed cap can
    have all of its costs charged. The residual budget is conserved
    in exact rational coordinates. -/
theorem scalarReplay_of_fits (cost : Q → Option (Rat × Rat))
    (f : Q → Rat × Rat) (budget : Rat × Rat) (history : History Q (Option A))
    (hc : ∀ qa ∈ history, qa.2 ≠ none ∧ cost qa.1 = some (f qa.1) ∧
      0 ≤ (f qa.1).1 ∧ 0 ≤ (f qa.1).2 ∧ (f qa.1).2 ≤ 1)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (he : (scalarMixtureTotal (history.map fun qa => f qa.1)).1 ≤ budget.1)
    (hd : (scalarMixtureTotal (history.map fun qa => f qa.1)).2 ≤ budget.2) :
    ∃ r, replayBudget (fun r q => (cost q).bind (scalarBudgetCharge r)) budget history = some r ∧
      (0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.2 < 1) ∧
      (scalarMixtureTotal (history.map fun qa => f qa.1)).1+r.1 = budget.1 ∧
      productSlack (scalarMixtureTotal (history.map fun qa => f qa.1)).2 r.2 = budget.2 := by
  induction history with
  | nil =>
    refine ⟨budget,rfl,hb,?_,?_⟩
    · simp [scalarMixtureTotal]
    · simp [scalarMixtureTotal,productSlack]
  | cons qa history ih =>
    obtain ⟨q,answer⟩ := qa
    have hq := hc (q,answer) (by simp)
    cases answer with
    | none => exact False.elim (hq.1 rfl)
    | some answer =>
      let c := f q
      let t := scalarMixtureTotal (history.map fun qa => f qa.1)
      have ht := scalarMixtureTotal_valid (history.map fun qa => f qa.1) (by
        intro b h
        obtain ⟨qa,hqa,rfl⟩ := List.mem_map.mp h
        exact (hc qa (by simp [hqa])).2.2)
      have hc' : 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ 1 := hq.2.2
      have he' : c.1+t.1 ≤ budget.1 := he
      have hd' : productSlack c.2 t.2 ≤ budget.2 := hd
      have hte : t.1 ≤ budget.1 := by linarith [hc'.1]
      have htd : t.2 ≤ budget.2 := by
        unfold productSlack at hd'
        nlinarith [mul_nonneg hc'.2.1 (sub_nonneg.mpr ht.2.2)]
      obtain ⟨r,hr,hv,her,hdr⟩ := ih (fun qa h => hc qa (by simp [h])) hte htd
      have hce : c.1 ≤ r.1 := by linarith
      have hpos : 0 < 1-t.2 := by linarith [hb.2.2]
      have hcd : c.2 ≤ r.2 := by
        have hm : (1-t.2)*c.2 ≤ (1-t.2)*r.2 := by
          unfold productSlack at hd' hdr
          nlinarith
        by_contra! h
        exact (not_lt_of_ge hm) (mul_lt_mul_of_pos_left h hpos)
      have hcharge : scalarBudgetCharge r c =
          some (r.1-c.1,(r.2-c.2)/(1-c.2)) := by
        simp [scalarBudgetCharge,hc'.1,hce,hc'.2.1,hcd,hv.2.2]
      let next := (r.1-c.1,(r.2-c.2)/(1-c.2))
      have hn := scalarBudgetCharge_sound r c next hcharge
      have hlt : next.2 < 1 := by
        by_contra! h
        have hone : next.2 = 1 := le_antisymm hn.1.2.2 h
        have hbad := hn.2.2
        rw [hone] at hbad
        simp [productSlack] at hbad
        linarith [hv.2.2]
      refine ⟨next,?_,⟨hn.1.1,hn.1.2.1,hlt⟩,?_,?_⟩
      · change (replayBudget (fun r q => (cost q).bind (scalarBudgetCharge r))
          budget history).bind (fun r => (cost q).bind (scalarBudgetCharge r)) = some next
        rw [hr,hq.2.1]
        exact hcharge
      · change c.1+t.1+next.1 = budget.1
        linarith [hn.2.1]
      · change productSlack (productSlack c.2 t.2) next.2 = budget.2
        calc
          _ = productSlack t.2 (productSlack c.2 next.2) := by
            unfold productSlack
            ring
          _ = budget.2 := by rw [hn.2.2,hdr]

/-- Two normalized laws agreeing on an event remain identical after
    censoring everything outside that event to a single outcome. -/
theorem Law.censored_eq_of_point (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (event : A → Bool) (hpoint : ∀ a, event a = true → p a = q a) :
    p.push (fun a => if event a then some a else none) =
      q.push (fun a => if event a then some a else none) := by
  classical
  have hmass : p.mass event = q.mass event := by
    unfold Law.mass
    apply tsum_congr
    intro a
    by_cases he : event a = true
    · simp [he,hpoint a he]
    · simp [he]
  have hsplit (u : Law A) (hu : u.IsProbability) :
      u.mass (fun out => !event out) + u.mass event = 1 := by
    unfold Law.mass
    rw [← tsum_add,← hu]
    apply tsum_congr
    intro out
    cases he : event out <;> simp [he]
  have hnot : p.mass (fun out => !event out) = q.mass (fun out => !event out) := by
    have hs := hsplit p hp
    rw [hmass] at hs
    exact (ENNReal.add_right_inj
      (ne_top_of_le_ne_top (by simp) (q.mass_le_one_of_probability hq event))).mp
      (by simpa only [add_comm] using hs.trans (hsplit q hq).symm)
  funext out
  cases out with
  | none =>
    have hn (u : Law A) :
        u.push (fun out => if event out then some out else none) none =
          u.mass (fun out => !event out) := by
      unfold Law.push Law.mass
      apply tsum_congr
      intro out
      cases he : event out <;> simp [he]
    rw [hn p,hn q,hnot]
  | some out =>
    unfold Law.push
    apply tsum_congr
    intro h
    by_cases he : event h = true
    · rw [hpoint h he]
    · simp [he]

end OpenDP
