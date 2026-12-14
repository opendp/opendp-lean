module

public import OpenDP.Measurements.Vector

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


/-- Sample each entry independently and drop suppressed entries. The order
    of the supplied list is preserved; the public map release sorts first. -/
def thresholdEntries (noise : A → Sampler (Option B)) (xs : List (K × A)) :
    Sampler (List (K × B)) :=
  Sampler.map (List.filterMap id) (vectorNoise
    (fun kv => Sampler.map (fun z => z.map (fun v => (kv.1,v))) (noise kv.2)) xs)

theorem thresholdEntries_normalized (noise : A → Sampler (Option B))
    (hn : ∀ x, (noise x).Normalized) (xs : List (K × A)) :
    (thresholdEntries noise xs).Normalized := by
  unfold thresholdEntries
  apply Sampler.map_normalized
  apply vectorNoise_normalized
  intro kv
  exact Sampler.map_normalized (fun z : Option B => z.map (fun v => (kv.1,v)))
    (noise kv.2) (hn kv.2)

private theorem thresholdEntries_run_cons (noise : A → Sampler (Option B))
    (x : K × A) (xs : List (K × A)) (c : Compact.Cursor) :
    (thresholdEntries noise (x::xs)).run c =
      ((noise x.2).run c >>= fun (v,d) =>
        ((thresholdEntries noise xs).run d).map (fun (ys,e) =>
          ((match v with | none => ys | some z => (x.1,z)::ys),e))) := by
  simp only [thresholdEntries,vectorNoise,Sampler.map,Sampler.run_bind,
    Sampler.traverseFold_run,Sampler.traverse,Sampler.pair,Sampler.run_pure]
  cases h : (noise x.2).run c with
  | none => rfl
  | some z =>
    obtain ⟨v,d⟩ := z
    cases ht : (Sampler.traverse
      (fun kv : K × A => (noise kv.2).bind fun z => Sampler.pure (z.map (fun v => (kv.1,v)))) xs).run d with
    | none => simp [ht]
    | some w =>
      obtain ⟨ys,e⟩ := w
      cases v <;> simp [ht]

/-- Adding or removing deterministic suppressed entries preserves even
    the entropy cursor, not merely the marginal release distribution. -/
theorem thresholdEntries_filter_run (noise : A → Sampler (Option B))
    (skip : A → Bool) (h : ∀ x, skip x = true → noise x = Sampler.pure none)
    (xs : List (K × A)) (c : Compact.Cursor) :
    (thresholdEntries noise xs).run c =
      (thresholdEntries noise (xs.filter (fun kv => !skip kv.2))).run c := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [thresholdEntries_run_cons]
    cases hs : skip x.2 with
    | false =>
      simp only [List.filter_cons, hs, Bool.not_false, ite_true,
        thresholdEntries_run_cons]
      simp_rw [ih]
    | true =>
      simp only [List.filter_cons, hs, Bool.not_true, h _ hs,
        Sampler.run_pure]
      change ((thresholdEntries noise xs).run c).map
        (fun (ys,e) => (ys,e)) = _
      change ((thresholdEntries noise xs).run c).map (fun (ys,e) => (ys,e)) =
        (thresholdEntries noise (xs.filter (fun kv => !skip kv.2))).run c
      rw [← ih]
      cases (thresholdEntries noise xs).run c with
      | none => rfl
      | some z => cases z; rfl

/-- Canonicalize the key order before assigning independent draws to keys.
    This also avoids exposing the input's iteration order in the release. -/
def thresholdMap [LE K] [DecidableRel ((· ≤ ·) : K → K → Prop)]
    (noise : A → Sampler (Option B)) (xs : List (K × A)) :
    Sampler (List (K × B)) :=
  thresholdEntries noise (xs.mergeSort (fun a b => decide (a.1 ≤ b.1)))

theorem thresholdMap_normalized [LE K] [DecidableRel ((· ≤ ·) : K → K → Prop)]
    (noise : A → Sampler (Option B)) (hn : ∀ x, (noise x).Normalized)
    (xs : List (K × A)) : (thresholdMap noise xs).Normalized :=
  thresholdEntries_normalized noise hn _

/-- Saturate only retained values, using the output carrier's bounds,
    not the input value domain's clipping bounds. -/
def integerThresholdMap [LE K] [DecidableRel ((· ≤ ·) : K → K → Prop)]
    [IntegerCarrier A] (domain : IntDomain A) (noise : Int → Sampler Int)
    (threshold : Int) (xs : List (K × A)) : Sampler (List (K × A)) :=
  thresholdMap (fun x => Sampler.map
    (Option.map (IntegerCarrier.release domain.carrierBounds))
    (integerThresholdAt noise threshold (IntegerCarrier.embed x))) xs

theorem integerThresholdMap_normalized
    [LE K] [DecidableRel ((· ≤ ·) : K → K → Prop)] [IntegerCarrier A]
    (domain : IntDomain A) (noise : Int → Sampler Int)
    (hn : ∀ x, (noise x).Normalized) (threshold : Int) (xs : List (K × A)) :
    (integerThresholdMap domain noise threshold xs).Normalized :=
  thresholdMap_normalized _ (fun x => Sampler.map_normalized _ _
    (integerThresholdAt_normalized noise hn threshold (IntegerCarrier.embed x))) xs

/-- The worst exclusive-key retention probability uses the largest allowed
    magnitude, and strict integer retention adds one to the tail offset. -/
theorem discreteLaplaceThreshold_suppression
    (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (threshold x : Int) (d : Nat) (hx : x.natAbs ≤ d)
    (ht : d ≤ threshold.natAbs) :
    1 - slack (discreteLaplaceTailUpper num den (threshold.natAbs-d+1)) ≤
      (integerThresholdAt (laplaceAt num den hn hd) threshold x).law none := by
  let k := threshold.natAbs-d+1
  let p : Law Int := (laplaceAt num den hn hd x).law
  have hk : (k : Int) = (threshold.natAbs : Int)-(d : Int)+1 := by
    dsimp [k]
    omega
  have htail := discreteLaplaceTailUpper_sound num den hn hd x k
  have hret : p.mass (integerThresholdKeep threshold) ≤
      slack (discreteLaplaceTailUpper num den k) := by
    by_cases hs : threshold < 0
    · have he : p.mass (fun z => decide (z ≤ x-(k : Int))) =
          p.mass (fun z => decide (x+(k : Int) ≤ z)) := by
        dsimp [p]
        rw [laplaceAt_lower_tail,laplaceAt_upper_tail]
      refine le_trans ?_ (he.le.trans htail)
      unfold Law.mass
      apply tsum_le_tsum
      intro z
      by_cases hz : z < threshold
      · have hh : z ≤ x-(k : Int) := by omega
        simp [integerThresholdKeep,hs,hz,hh]
      · simp [integerThresholdKeep,hs,hz]
    · refine le_trans ?_ htail
      unfold Law.mass
      apply tsum_le_tsum
      intro z
      by_cases hz : threshold < z
      · have hh : x+(k : Int) ≤ z := by omega
        simp [p,integerThresholdKeep,hs,hz,hh]
      · simp [integerThresholdKeep,hs,hz]
  exact (tsub_le_tsub_left hret 1).trans
    (integerThresholdAt_suppression _ (laplaceAt_normalized num den hn hd) threshold x)

/-- Compare aligned independent releases using a common set of shared
    coordinates. The good laws suppress all exclusive coordinates. Each
    side has its own suppression weights: absent keys cost nothing.
    The coordinate index is proof-side only. -/
theorem thresholdAligned_mixture (p q : A → Sampler (Option B))
    (shared : A → Bool) (xs : List A) (wp wq : A → ℝ≥0∞) (d : Rat)
    (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hp : ∀ x, (p x).Normalized) (hq : ∀ x, (q x).Normalized)
    (hsp : ∀ x ∈ xs, shared x = false → wp x ≤ (p x).law none)
    (hsq : ∀ x ∈ xs, shared x = false → wq x ≤ (q x).law none)
    (hwp : 1-slack d ≤ (xs.map (fun x => if shared x then 1 else wp x)).prod)
    (hwq : 1-slack d ≤ (xs.map (fun x => if shared x then 1 else wq x)).prod)
    (H : Law (List (Option B)) → Law (List (Option B)) → Prop)
    (hcore : H
      (vectorNoise (fun x => if shared x then p x else Sampler.pure none) xs).law
      (vectorNoise (fun x => if shared x then q x else Sampler.pure none) xs).law) :
    WithMixture d (vectorNoise p xs).law (vectorNoise q xs).law H := by
  classical
  let good (f : A → Sampler (Option B)) (x : A) :=
    if shared x then f x else Sampler.pure none
  let weight (w : A → ℝ≥0∞) (x : A) : ℝ≥0∞ := if shared x then 1 else w x
  have hnorm (f : A → Sampler (Option B)) (hf : ∀ x, (f x).Normalized) :
      ∀ x, (good f x).Normalized := by
    intro x
    unfold good
    split
    · exact hf x
    · exact Sampler.pure_normalized _
  have hdom (f : A → Sampler (Option B)) (w : A → ℝ≥0∞)
      (hs : ∀ x ∈ xs, shared x = false → w x ≤ (f x).law none) :
      ∀ x ∈ xs, ∀ z, weight w x * (good f x).law z ≤ (f x).law z := by
    intro x hx z
    cases h : shared x with
    | true => simp [weight,good,h]
    | false =>
      cases z with
      | none => simpa [weight,good,h,Sampler.law_pure] using hs x hx h
      | some z => simp [weight,good,h,Sampler.law_pure]
  apply WithMixture.of_dominated d _ _
    (vectorNoise (good p) xs).law (vectorNoise (good q) xs).law H hd hd1
    (vectorNoise_normalized p hp xs) (vectorNoise_normalized q hq xs)
    (vectorNoise_normalized (good p) (hnorm p hp) xs)
    (vectorNoise_normalized (good q) (hnorm q hq) xs) _ _ hcore
  · intro z
    exact (mul_le_mul' hwp le_rfl).trans (vectorNoise_dominated p (good p) (weight wp) xs (hdom p wp hsp) z)
  · intro z
    exact (mul_le_mul' hwq le_rfl).trans (vectorNoise_dominated q (good q) (weight wq) xs (hdom q wq hsq) z)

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
