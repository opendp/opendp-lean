module

public import OpenDP.Measures

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- Independent exclusive-key releases have a common suppression outcome.
    On that outcome, the complete release reduces to its shared-key law. -/
theorem Law.suppressed_product_lower (p : Law A) (r : Law B)
    (join : A × B → C) (shared : A → C) (empty : B)
    (h : ∀ a, join (a,empty) = shared a) (z : C) :
    r empty * p.push shared z ≤ (p.product r).push join z := by
  classical
  unfold Law.push
  rw [← ENNReal.tsum_mul_left, tsum_prod']
  apply tsum_le_tsum
  intro a
  by_cases ha : shared a = z
  · simp only [ha, ite_true]
    simpa [Law.product, h a, ha, mul_comm] using
      (le_tsum (fun b : B => if join (a,b) = z then p a * r b else 0) empty)
  · simp [ha]

/-- Thresholding reduces privacy to the law on the shared nonzero support,
    plus the chance of retaining any exclusive key on either input.
    No independence between the two hypothetical neighboring executions is
    needed; only independence of shared and exclusive draws within each. -/
theorem threshold_mixture (d : Rat) (p q : Law A) (r : Law B) (s : Law C)
    (joinL : A × B → D) (joinR : A × C → D) (shared : A → D)
    (emptyL : B) (emptyR : C)
    (hl : ∀ a, joinL (a,emptyL) = shared a)
    (hr : ∀ a, joinR (a,emptyR) = shared a)
    (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hpr : r.IsProbability) (hps : s.IsProbability)
    (hsl : 1-slack d ≤ r emptyL) (hsr : 1-slack d ≤ s emptyR)
    (H : Law D → Law D → Prop)
    (hcore : H (p.push shared) (q.push shared)) :
    WithMixture d ((p.product r).push joinL) ((q.product s).push joinR) H := by
  apply WithMixture.of_dominated d _ _ (p.push shared) (q.push shared) H hd hd1
    ((p.product r).push_probability (p.product_probability r hp hpr) joinL)
    ((q.product s).push_probability (q.product_probability s hq hps) joinR)
    (p.push_probability hp shared) (q.push_probability hq shared) _ _ hcore
  · intro z
    exact (mul_le_mul' hsl le_rfl).trans
      (Law.suppressed_product_lower p r joinL shared emptyL hl z)
  · intro z
    exact (mul_le_mul' hsr le_rfl).trans
      (Law.suppressed_product_lower q s joinR shared emptyR hr z)

end OpenDP
