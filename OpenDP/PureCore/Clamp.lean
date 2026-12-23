module

public import OpenDP.Measures
public import OpenDP.Probability.Testing
public import OpenDP.Probability.Mixture
public import OpenDP.Accounting.Budget

@[expose] public section

open scoped ENNReal

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange
open Numerics (Binary64)

set_option warningAsError true

/-! # Clamping declared guarantees

A host component declares a privacy map that the library cannot check. To
keep its claim satisfiable, every declared bound is clamped into its valid
range, pointwise for curves. Clamping only moves a bound toward its weakest
valid value, so an honest host still meets the clamped claim, and a host
that ignores its input and replies with a constant meets every clamped
guarantee (`PrivacyGuarantee.clamp_holds_self`).

* An upper bound that must be non-negative (ε, a Rényi divergence) keeps
  a finite non-negative value. A finite negative value becomes 0. A
  non-finite value becomes +∞, the weakest bound.
* A log-δ bound must be at most 0. A finite value at most 0 is kept;
  anything else becomes 0, that is δ = 1.
* A slack δ is clamped into [0, 1]. ρ and the Gaussian μ are clamped at 0. -/

/-- Clamp an upper bound that must be non-negative. -/
def clampBound (b : Binary64) : Binary64 :=
  match Model.toRat? b with
  | some r => if 0 ≤ r then b else Model.zero _ false
  | none => Model.posInf _

theorem clampBound_valid (b : Binary64) :
    Model.isNaN (clampBound b) = false ∧ 0 ≤ Model.toEReal (clampBound b) := by
  unfold clampBound
  cases h : Model.toRat? b with
  | some r =>
    by_cases hr : 0 ≤ r
    · simp only [hr, ↓reduceIte]
      refine ⟨Model.isNaN_eq_false_of_isFinite_eq_true _ (Model.Algebraic.isFinite_of_toRat?_eq_some h), ?_⟩
      rw [decode_epsilon b r h]
      exact_mod_cast hr
    · simp only [hr, ↓reduceIte, Model.isNaN_zero, Model.toEReal_zero, le_refl, and_self]
  | none =>
    exact ⟨Model.isNaN_posInf _, by rw [Model.toEReal_posInf FloatFormat.binary64 rfl]; exact le_top⟩

/-- Clamp a log-δ bound, which must be at most 0. -/
def clampLogDelta (b : Binary64) : Binary64 :=
  match Model.toRat? b with
  | some r => if r ≤ 0 then b else Model.zero _ false
  | none => Model.zero _ false

theorem clampLogDelta_valid (b : Binary64) :
    Model.isNaN (clampLogDelta b) = false ∧ Model.toEReal (clampLogDelta b) ≤ 0 := by
  unfold clampLogDelta
  cases h : Model.toRat? b with
  | some r =>
    by_cases hr : r ≤ 0
    · simp only [hr, ↓reduceIte]
      refine ⟨Model.isNaN_eq_false_of_isFinite_eq_true _ (Model.Algebraic.isFinite_of_toRat?_eq_some h), ?_⟩
      rw [decode_epsilon b r h]
      exact_mod_cast hr
    · simp only [hr, ↓reduceIte, Model.isNaN_zero, Model.toEReal_zero, le_refl, and_self]
  | none => simp only [Model.isNaN_zero, Model.toEReal_zero, le_refl, and_self]

/-- Clamp a slack into [0, 1]. -/
def clampUnit (d : Rat) : Rat := max 0 (min d 1)

theorem clampUnit_nonneg (d : Rat) : 0 ≤ clampUnit d := le_max_left _ _

theorem clampUnit_le_one (d : Rat) : clampUnit d ≤ 1 :=
  max_le zero_le_one (min_le_right _ _)

def ApproxDP.clamp (b : ApproxDP) : ApproxDP := ⟨clampBound b.epsilon, clampUnit b.delta⟩

def Profile.clamp (b : Profile) : Profile :=
  ⟨fun xs => (b.logDelta xs).map (·.map clampLogDelta), clampUnit b.deltaSlack⟩

def RenyiRepresentation.clamp (b : RenyiRepresentation) : RenyiRepresentation :=
  ⟨fun xs => (b.curve xs).map (·.map clampBound), clampUnit b.delta, b.reportGrid⟩

def ZCDPRepresentation.clamp (b : ZCDPRepresentation) : ZCDPRepresentation :=
  ⟨max b.rho 0, clampUnit b.delta⟩

def DirectionalGuarantee.clamp (g : DirectionalGuarantee) : DirectionalGuarantee where
  approxDP := g.approxDP.map ApproxDP.clamp
  profile := g.profile.map Profile.clamp
  renyi := g.renyi.map RenyiRepresentation.clamp
  zcdp := g.zcdp.map ZCDPRepresentation.clamp
  gaussian := g.gaussian.map (max · 0)

def PrivacyGuarantee.clamp (g : PrivacyGuarantee) : PrivacyGuarantee :=
  ⟨g.forward.clamp, g.reverse.clamp⟩

/-! ## A constant reply meets every clamped guarantee -/

private theorem le_exp_mul (e : ℝ) (he : 0 ≤ e) (m : ℝ≥0∞) :
    m ≤ ENNReal.ofReal (Real.exp e) * m := by
  calc m = 1 * m := (one_mul m).symm
    _ ≤ _ := mul_le_mul' (ENNReal.one_le_ofReal.mpr (Real.one_le_exp he)) le_rfl

private theorem real_nonneg_of_le {b : EReal} {e : ℝ} (hb : 0 ≤ b) (h : b ≤ (e : EReal)) : 0 ≤ e := by
  exact_mod_cast hb.trans h

private theorem moment_self (p : Law A) (hp : p.IsProbability) (a : ℝ) (ha : 1 < a) :
    (∑' x, p x ^ a * p x ^ (1 - a)) = 1 := by
  calc
    _ = ∑' x, p x := by
      apply tsum_congr
      intro x
      by_cases h0 : p x = 0
      · rw [h0, ENNReal.zero_rpow_of_pos (by linarith), zero_mul]
      · rw [← ENNReal.rpow_add _ _ h0 (p.point_ne_top hp x)]
        simp
    _ = 1 := hp

theorem normalCDF_neg (t : ℝ) : normalCDF (-t) = 1 - normalCDF t := by
  unfold normalCDF
  have hmap : (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ => -x) =
      ProbabilityTheory.gaussianReal 0 1 := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  have h1 : ProbabilityTheory.gaussianReal 0 1 (Set.Iic (-t)) =
      ProbabilityTheory.gaussianReal 0 1 (Set.Ici t) := by
    have hs : (fun x : ℝ => -x) ⁻¹' Set.Iic (-t) = Set.Ici t := by
      ext x
      show -x ≤ -t ↔ t ≤ x
      exact neg_le_neg_iff
    calc ProbabilityTheory.gaussianReal 0 1 (Set.Iic (-t))
        = (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ => -x) (Set.Iic (-t)) := by rw [hmap]
      _ = ProbabilityTheory.gaussianReal 0 1 (Set.Ici t) := by
        rw [MeasureTheory.Measure.map_apply measurable_neg measurableSet_Iic, hs]
  have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [h1, ← Set.compl_Iio, MeasureTheory.measure_compl measurableSet_Iio (MeasureTheory.measure_ne_top _ _),
    MeasureTheory.measure_univ, MeasureTheory.measure_congr MeasureTheory.Iio_ae_eq_Iic]

theorem normalCDF_mono {s t : ℝ} (h : s ≤ t) : normalCDF s ≤ normalCDF t :=
  MeasureTheory.measure_mono (Set.Iic_subset_Iic.mpr h)

theorem ApproxDP.clamp_holds_self (b : ApproxDP) (p : Law A) : b.clamp.Holds p p := by
  obtain ⟨hnan, hnn⟩ := clampBound_valid b.epsilon
  refine ⟨hnan, hnn, clampUnit_nonneg _, clampUnit_le_one _, fun e he event => ?_⟩
  exact (le_exp_mul e (real_nonneg_of_le hnn he) _).trans le_self_add

theorem Profile.clamp_holds_self (b : Profile) (p : Law A) : b.clamp.Holds p p := by
  refine ⟨clampUnit_nonneg _, clampUnit_le_one _, fun xs ys hc i _ hx => ?_⟩
  obtain ⟨ys0, _, rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨hnan, hle⟩ := clampLogDelta_valid ys0[i]
  have e : (Vector.map clampLogDelta ys0)[i] = clampLogDelta ys0[i] := by
    simp only [Fin.getElem_fin, Vector.getElem_map]
  simp only [e]
  refine ⟨hnan, hle, fun l _ => ⟨fun eps heps event => ?_, fun event h0 => ?_⟩⟩
  · exact (le_exp_mul eps (real_nonneg_of_le hx heps) _).trans le_self_add
  · rw [h0]
    exact bot_le

theorem RenyiRepresentation.clamp_holds_self (b : RenyiRepresentation) (p : Law A)
    (hp : p.IsProbability) : b.clamp.Holds p p := by
  have core : RenyiCoreHolds b.clamp.curve p p := by
    refine ⟨fun a => ⟨p.point_ne_top hp a, p.point_ne_top hp a⟩, fun xs ys hc i a _ ha => ?_⟩
    obtain ⟨ys0, _, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨hnan, hnn⟩ := clampBound_valid ys0[i.val]
    simp only [Vector.getElem_map]
    refine ⟨hnan, hnn, fun g hg => ?_⟩
    rw [moment_self p hp (a : ℝ) (by exact_mod_cast ha)]
    apply ENNReal.one_le_ofReal.mpr
    apply Real.one_le_exp
    have : (1 : ℝ) < a := by exact_mod_cast ha
    exact mul_nonneg (by linarith) (real_nonneg_of_le hnn hg)
  have zero : WithMixture 0 p p (RenyiCoreHolds b.clamp.curve) := by
    simpa [WithMixture] using core
  exact WithMixture.weakenSlack 0 _ p p _ zero hp hp (clampUnit_nonneg _) (clampUnit_le_one _)

theorem ZCDPRepresentation.clamp_holds_self (b : ZCDPRepresentation) (p : Law A)
    (hp : p.IsProbability) : b.clamp.Holds p p := by
  have h : (ZCDPRepresentation.mk 0 0).Holds p p := by
    refine ⟨le_rfl, le_rfl, by decide, ?_⟩
    refine ⟨le_rfl, fun a => ⟨p.point_ne_top hp a, p.point_ne_top hp a⟩, ?_⟩
    intro alpha ha
    rw [moment_self p hp alpha ha]
    simp
  exact ZCDPRepresentation.weaken _ b.clamp p p hp hp h (le_max_right _ _) (clampUnit_nonneg _)
    (clampUnit_le_one _)

theorem GDP.holds_self (mu : Rat) (hmu : 0 ≤ mu) (p : Law A) (hp : p.IsProbability) :
    GDP.Holds mu p p := by
  refine ⟨hmu, fun test ht t hle => ?_⟩
  have hsum := p.testMass_compl hp test ht
  have hfin : p.testMass test ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (p.testMass_le_one hp test ht)
  have hcompl : (∑' x, p x * (1 - test x)) = 1 - p.testMass test :=
    ENNReal.eq_sub_of_add_eq hfin ((add_comm _ _).trans hsum)
  rw [hcompl]
  calc normalCDF (-t - (mu : ℝ)) ≤ normalCDF (-t) :=
        normalCDF_mono (by have : (0 : ℝ) ≤ mu := by exact_mod_cast hmu
                           linarith)
    _ = 1 - normalCDF t := normalCDF_neg t
    _ ≤ 1 - p.testMass test := tsub_le_tsub_left hle 1

theorem DirectionalGuarantee.clamp_holds_self (g : DirectionalGuarantee) (p : Law A)
    (hp : p.IsProbability) : g.clamp.Holds p p := by
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨b0, _, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact b0.clamp_holds_self p
  · obtain ⟨b0, _, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact b0.clamp_holds_self p
  · obtain ⟨b0, _, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact b0.clamp_holds_self p hp
  · obtain ⟨b0, _, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact b0.clamp_holds_self p hp
  · obtain ⟨b0, _, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact GDP.holds_self _ (le_max_right _ _) p hp

/-- A reply law that ignores the input meets every clamped guarantee. -/
theorem PrivacyGuarantee.clamp_holds_self (g : PrivacyGuarantee) (p : Law A)
    (hp : p.IsProbability) : g.clamp.Holds p p :=
  ⟨g.forward.clamp_holds_self p hp, g.reverse.clamp_holds_self p hp⟩

end OpenDP
