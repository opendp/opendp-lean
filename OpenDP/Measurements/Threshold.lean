module

public import OpenDP.Measures

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

open Compact (Sampler)

/-- Integer thresholding takes place before any carrier saturation.
    A negative threshold retains the strict lower tail. -/
def integerThresholdKeep (threshold z : Int) : Bool :=
  if threshold < 0 then decide (z < threshold) else decide (threshold < z)

/-- Thresholding of a release is ordinary postprocessing. -/
def thresholdOutput (keep : A → Bool) (z : A) : Option A :=
  if keep z then some z else none

/-- Absent keys and explicit zero entries must have identical releases. -/
def integerThresholdAt (noise : Int → Sampler Int) (threshold x : Int) :
    Sampler (Option Int) :=
  if x = 0 then Sampler.pure none
  else Sampler.map (thresholdOutput (integerThresholdKeep threshold)) (noise x)

theorem integerThresholdAt_normalized (noise : Int → Sampler Int)
    (hn : ∀ x, (noise x).Normalized) (threshold x : Int) :
    (integerThresholdAt noise threshold x).Normalized := by
  unfold integerThresholdAt
  split
  · exact Sampler.pure_normalized _
  · exact Sampler.map_normalized _ _ (hn x)

/-- The point mass of suppression is the complement of the retention
    event, independently of the underlying noise distribution. -/
theorem thresholdOutput_suppression (p : Sampler A) (hp : p.Normalized)
    (keep : A → Bool) :
    1 - Law.mass p.law keep ≤
      (Sampler.map (thresholdOutput keep) p).law none := by
  classical
  rw [Compact.Sampler.map_law_push]
  have hs : Law.mass p.law keep + Law.push p.law (thresholdOutput keep) none = 1 := by
    unfold Law.mass Law.push
    rw [← tsum_add]
    calc
      _ = ∑' a, p.law a := by
        apply tsum_congr
        intro a
        cases h : keep a <;> simp [thresholdOutput, h]
      _ = 1 := hp
  exact tsub_le_iff_right.mpr (by rw [add_comm, hs])

theorem integerThresholdAt_suppression (noise : Int → Sampler Int)
    (hn : ∀ x, (noise x).Normalized) (threshold x : Int) :
    1 - Law.mass (noise x).law (integerThresholdKeep threshold) ≤
      (integerThresholdAt noise threshold x).law none := by
  classical
  unfold integerThresholdAt
  split
  · simp only [Sampler.law_pure, ite_true]
    exact tsub_le_self
  · exact thresholdOutput_suppression (noise x) (hn x) _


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
