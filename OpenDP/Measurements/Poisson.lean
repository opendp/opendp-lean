module

public import OpenDP.Measurements.PoissonPrivacy
public import OpenDP.Measurements.GroupPrivacyNumerics
public meta import Mathlib.Tactic.Ring

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Apply the certified group bound, clipping delta at one. -/
def poissonGroupCertificate (q e d : Rat) (n : Nat) : ApproxDP :=
  let a := poissonEpsilonUpper q e
  ⟨Numerics.roundUp (n*a),max 0 (min 1 (groupSlackUpper a (q*d) n))⟩

private theorem groupCertificate_sound (a d : Rat) (n : Nat) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (p r : Law B) (hp : p.IsProbability)
    (h : ∀ event, p.mass event ≤
      groupEventBound (ENNReal.ofReal (Real.exp (a : ℝ))) (slack d) n (r.mass event)) :
    (⟨Numerics.roundUp (n*a),max 0 (min 1 (groupSlackUpper a d n))⟩ : ApproxDP).Holds p r := by
  have hc : 1 ≤ ENNReal.ofReal (Real.exp (a : ℝ)) := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have ha' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    simpa using Real.exp_le_exp.mpr ha'
  have hs := groupSlackUpper_sound a d n hd
  have hupper : 0 ≤ (n : Rat)*a := mul_nonneg (by positivity) ha
  refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),?_,le_max_left _ _,
    max_le (by decide) (min_le_left _ _),?_⟩
  · exact (show (0 : EReal) ≤ ((((n : Rat)*a : Rat) : ℝ) : EReal) by
      exact_mod_cast hupper).trans (Numerics.roundUp_sound _)
  intro v hv event
  have hv' : (n : ℝ)*(a : ℝ) ≤ v := by
    have hh := (Numerics.roundUp_sound ((n : Rat)*a)).trans hv
    exact_mod_cast hh
  have hpow (k : Nat) :
      ENNReal.ofReal (Real.exp (a : ℝ))^k = ENNReal.ofReal (Real.exp ((k : ℝ)*(a : ℝ))) := by
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
  have hb := groupEventBound_slack (ENNReal.ofReal (Real.exp (a : ℝ))) (slack d) hc n
  rw [hpow] at hb
  have hb' : groupEventBound (ENNReal.ofReal (Real.exp (a : ℝ))) (slack d) n 0 ≤
      ENNReal.ofReal ((n : ℝ)*(d : ℝ)*Real.exp ((↑(n-1) : ℝ)*(a : ℝ))) := by
    refine hb.trans_eq ?_
    unfold slack
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ)*(d : ℝ)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ))]
    simp
    ac_rfl
  have hdelta : min 1 (ENNReal.ofReal ((n : ℝ)*(d : ℝ)*Real.exp ((↑(n-1) : ℝ)*(a : ℝ)))) ≤
      slack (max 0 (min 1 (groupSlackUpper a d n))) := by
    by_cases hcap : groupSlackUpper a d n ≤ 1
    · apply hs.trans
      unfold slack
      apply ENNReal.ofReal_le_ofReal
      exact_mod_cast (show groupSlackUpper a d n ≤ max 0 (min 1 (groupSlackUpper a d n)) from
        by rw [min_eq_right hcap]; exact le_max_right _ _)
    · rw [min_eq_left (le_of_not_ge hcap),max_eq_right (by decide : (0 : Rat) ≤ 1)]
      simp [slack]
  have hh := h event
  rw [groupEventBound_affine,hpow] at hh
  have hmult : ENNReal.ofReal (Real.exp ((n : ℝ)*(a : ℝ)))*r.mass event ≤
      ENNReal.ofReal (Real.exp v)*r.mass event :=
    mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hv')) le_rfl
  by_cases hbig : 1 ≤ ENNReal.ofReal ((n : ℝ)*(d : ℝ)*Real.exp ((↑(n-1) : ℝ)*(a : ℝ)))
  · rw [min_eq_left hbig] at hdelta
    exact (p.mass_le_one_of_probability hp event).trans (hdelta.trans le_add_self)
  · rw [min_eq_right (le_of_not_ge hbig)] at hdelta
    exact hh.trans (add_le_add hmult (hb'.trans hdelta))

/-- Construct a native Poisson-sampled measurement. The zero and unit
    certificates are checked by the public constructor; no proof object
    or behavior outside the measurement's domain is required of callers. -/
def makePoissonExact [Domain D]
    (m : VerifiedMeasurement (VectorDomain D) SymmetricDistance B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hzero : (m.map (0 : Nat)).forward.pureBound = some 0)
    (b : ApproxDP) (hb : (m.map (1 : Nat)).forward.approxDP = some b)
    (e : Rat) (he : Model.toRat? b.epsilon = some e)
    (he0 : 0 ≤ e) (hd0 : 0 ≤ b.delta) :
    VerifiedMeasurement (VectorDomain D) SymmetricDistance B where
  inputDomain := m.inputDomain
  inputMetric := m.inputMetric
  inputCompatible := m.inputCompatible
  eval xs := (poissonSample num den hd hn xs).bind m.eval
  map (n : Nat) := PrivacyGuarantee.symmetric
    { approxDP := some (poissonGroupCertificate ((num : Rat)/den) e b.delta n) }
  normalized xs hx :=
    poissonRelease_normalized m.inputDomain hsize num den hd hn xs m.eval hx m.normalized
  private' xs ys n hx hy hxy := by
    let q : Rat := (num : Rat)/den
    let a := poissonEpsilonUpper q e
    let d := q*b.delta
    have hq : 0 ≤ q := div_nonneg (by positivity) (by positivity)
    have hq1 : q ≤ 1 := (div_le_one (by exact_mod_cast hd : (0 : Rat) < den)).mpr (by exact_mod_cast hn)
    have ha := poissonEpsilonUpper_sound q e hq hq1 he0
    have hd' : 0 ≤ d := mul_nonneg hq hd0
    have hc : 1 ≤ ENNReal.ofReal (Real.exp (a : ℝ)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by
        have hh : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
        simpa using Real.exp_le_exp.mpr hh)
    let release (u : List (Domain.Carrier D)) := (poissonSample num den hd hn u).bind m.eval
    have bound (u v : List (Domain.Carrier D)) (hu : Domain.member m.inputDomain u)
        (hv : Domain.member m.inputDomain v) (h : SymmetricClose u v n) :
        (poissonGroupCertificate q e b.delta n).Holds (release u).law (release v).law := by
      apply groupCertificate_sound a d n ha.1 hd' _ _
        (poissonRelease_normalized _ hsize _ _ hd hn u m.eval hu m.normalized)
      intro event
      apply symmetricGroupBound (Domain.member m.inputDomain.elementDomain)
        (fun w => Law.mass (release w).law event) _ _ hc
      · intro w z hp hw
        have hm : Domain.member m.inputDomain w := ⟨by simp [hsize],hw⟩
        exact congrArg (fun l : Law B => l.mass event)
          (poissonRelease_perm_member _ hsize _ _ hd hn w z hm hp m.eval
            (m.perm_law hzero hsize))
      · intro x w hx' hw
        have hm : Domain.member m.inputDomain w := ⟨by simp [hsize],hw⟩
        have hh := poissonRelease_neighbor m hsize num den hd hn b hb e he x w hx' hm event
        have hle : ENNReal.ofReal (1+(q : ℝ)*(Real.exp (e : ℝ)-1)) ≤
            ENNReal.ofReal (Real.exp (a : ℝ)) := ENNReal.ofReal_le_ofReal ha.2
        exact ⟨hh.1.trans (add_le_add (mul_le_mul' hle le_rfl) le_rfl),
          hh.2.trans (add_le_add (mul_le_mul' hle le_rfl) le_rfl)⟩
      · exact hu.2
      · exact hv.2
      · exact h
    have hrev : SymmetricClose ys xs n := by
      obtain ⟨c,a,b,hx,hy,h⟩ := hxy
      exact ⟨c,b,a,hy,hx,by simpa [Nat.add_comm] using h⟩
    constructor
    · refine ⟨?_,?_,?_,?_,?_⟩
      · intro c hc
        have heq : poissonGroupCertificate q e b.delta n = c := Option.some.inj hc
        rw [← heq]
        exact bound xs ys hx hy hxy
      all_goals intro c hc; contradiction
    · refine ⟨?_,?_,?_,?_,?_⟩
      · intro c hc
        have heq : poissonGroupCertificate q e b.delta n = c := Option.some.inj hc
        rw [← heq]
        exact bound ys xs hy hx hrev
      all_goals intro c hc; contradiction

def makePoisson [Domain D]
    (m : VerifiedMeasurement (VectorDomain D) SymmetricDistance B)
    (num den : Nat) : Option (VerifiedMeasurement (VectorDomain D) SymmetricDistance B) := do
  if hs : m.inputDomain.size = none then
    if hd : 0 < den then
      if hn : num ≤ den then
        if hz : (m.map (0 : Nat)).forward.pureBound = some 0 then
          match hb : (m.map (1 : Nat)).forward.approxDP with
          | none => none
          | some b =>
            match he : Model.toRat? b.epsilon with
            | none => none
            | some e =>
              if h : 0 ≤ e ∧ 0 ≤ b.delta then
                some (makePoissonExact m hs num den hd hn hz b hb e he h.1 h.2)
              else none
        else none
      else none
    else none
  else none

/-- Successful construction retains the original input domain. -/
theorem makePoisson_inputDomain [Domain D]
    (m out : VerifiedMeasurement (VectorDomain D) SymmetricDistance B)
    (num den : Nat) (h : makePoisson m num den = some out) :
    out.inputDomain = m.inputDomain := by
  unfold makePoisson at h
  repeat' first | split at h | contradiction
  cases h
  rfl

end OpenDP
