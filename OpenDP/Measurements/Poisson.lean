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

/-- The same sampled release admits every valid child event bound. Group
    extension is independent of whether the bound came from a profile,
    approximate DP, or a Rényi-to-profile conversion. -/
theorem poissonRelease_group_bound [Domain D]
    (m : VerifiedMeasurement (VectorDomain D) SymmetricDistance B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hzero : (m.map (0 : Nat)).forward.zeroBound = true)
    (a e : Rat) (ha : 0 ≤ a) (he : 0 ≤ e)
    (d : ℝ) (hd0 : 0 ≤ d)
    (hcut : 1+(((num : Rat)/den : Rat) : ℝ)*(Real.exp (a : ℝ)-1) ≤ Real.exp (e : ℝ))
    (hbound : ∀ u v, Domain.member m.inputDomain u → Domain.member m.inputDomain v →
      SymmetricClose u v 1 → ∀ event,
      Law.mass (m.eval u).law event ≤ ENNReal.ofReal (Real.exp (a : ℝ)) *
        Law.mass (m.eval v).law event+ENNReal.ofReal d)
    (xs ys : List (Domain.Carrier D)) (n : Nat)
    (hx : Domain.member m.inputDomain xs) (hy : Domain.member m.inputDomain ys)
    (hxy : SymmetricClose xs ys n) (event : B → Bool) :
    let q : Rat := (num : Rat)/den
    let p := ((poissonSample num den hd hn xs).bind m.eval).law
    let r := ((poissonSample num den hd hn ys).bind m.eval).law
    Law.mass p event ≤ ENNReal.ofReal (Real.exp ((n : ℝ)*(e : ℝ))) * Law.mass r event +
      ENNReal.ofReal ((q : ℝ)*(n : ℝ)*d*Real.exp ((↑(n-1) : ℝ)*(e : ℝ))) := by
  dsimp only
  let q : Rat := (num : Rat)/den
  let c := ENNReal.ofReal (Real.exp (e : ℝ))
  let s := ENNReal.ofReal ((q : ℝ)*d)
  let release (u : List (Domain.Carrier D)) := (poissonSample num den hd hn u).bind m.eval
  have hq : 0 ≤ (q : ℝ) := by dsimp [q]; positivity
  have hc : 1 ≤ c := by
    dsimp [c]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have he' : 0 ≤ (e : ℝ) := by exact_mod_cast he
    simpa using Real.exp_le_exp.mpr he'
  have hgroup : Law.mass (release xs).law event ≤
      groupEventBound c s n (Law.mass (release ys).law event) := by
    apply symmetricGroupBound (Domain.member m.inputDomain.elementDomain)
      (fun w => Law.mass (release w).law event) c s hc
    · intro w z hp hw
      have hm : Domain.member m.inputDomain w := ⟨by simp [hsize],hw⟩
      exact congrArg (fun l : Law B => l.mass event)
        (poissonRelease_perm_member _ hsize _ _ hd hn w z hm hp m.eval
          (m.perm_law hzero hsize))
    · intro x w hx' hw
      have hm : Domain.member m.inputDomain w := ⟨by simp [hsize],hw⟩
      have hh := poissonRelease_neighbor_bound m hsize num den hd hn a d ha hd0
        hbound x w hx' hm event
      have hle := ENNReal.ofReal_le_ofReal hcut
      exact ⟨hh.1.trans (add_le_add (mul_le_mul' hle le_rfl) le_rfl),
        hh.2.trans (add_le_add (mul_le_mul' hle le_rfl) le_rfl)⟩
    · exact hx.2
    · exact hy.2
    · exact hxy
  have hpow (k : Nat) : c^k = ENNReal.ofReal (Real.exp ((k : ℝ)*(e : ℝ))) := by
    dsimp [c]
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
  have hs := groupEventBound_slack c s hc n
  rw [hpow] at hs
  have hs' : groupEventBound c s n 0 ≤
      ENNReal.ofReal ((q : ℝ)*(n : ℝ)*d*Real.exp ((↑(n-1) : ℝ)*(e : ℝ))) := by
    refine hs.trans_eq ?_
    dsimp [s]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (q : ℝ)*(n : ℝ)*d),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (q : ℝ)*(n : ℝ)),
      ENNReal.ofReal_mul hq,ENNReal.ofReal_mul hq]
    simp
    ac_rfl
  rw [groupEventBound_affine,hpow] at hgroup
  exact hgroup.trans (add_le_add le_rfl hs')

/-- Apply the certified group bound, clipping delta at one. -/
def poissonGroupCertificate (q e d : Rat) (n : Nat) : ApproxDP :=
  let a := poissonEpsilonUpper q e
  ⟨Numerics.roundUp (n*a),max 0 (min 1 (groupSlackUpper a (q*d) n))⟩

private theorem groupCertificate_sound (a d : Rat) (n : Nat) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (p r : Law B) (hp : p.IsProbability)
    (h : ∀ event, p.mass event ≤
      ENNReal.ofReal (Real.exp ((n : ℝ)*(a : ℝ)))*r.mass event +
        ENNReal.ofReal ((n : ℝ)*(d : ℝ)*Real.exp ((↑(n-1) : ℝ)*(a : ℝ)))) :
    (⟨Numerics.roundUp (n*a),max 0 (min 1 (groupSlackUpper a d n))⟩ : ApproxDP).Holds p r := by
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
  have hmult : ENNReal.ofReal (Real.exp ((n : ℝ)*(a : ℝ)))*r.mass event ≤
      ENNReal.ofReal (Real.exp v)*r.mass event :=
    mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hv')) le_rfl
  by_cases hbig : 1 ≤ ENNReal.ofReal ((n : ℝ)*(d : ℝ)*Real.exp ((↑(n-1) : ℝ)*(a : ℝ)))
  · rw [min_eq_left hbig] at hdelta
    exact (p.mass_le_one_of_probability hp event).trans (hdelta.trans le_add_self)
  · rw [min_eq_right (le_of_not_ge hbig)] at hdelta
    exact hh.trans (add_le_add hmult hdelta)

/-- Construct a native Poisson-sampled measurement. The zero and unit
    certificates are checked by the public constructor; no proof object
    or behavior outside the measurement's domain is required of callers. -/
def makePoissonExact [Domain D]
    (m : VerifiedMeasurement (VectorDomain D) SymmetricDistance B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hzero : (m.map (0 : Nat)).forward.zeroBound = true)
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
    let release (u : List (Domain.Carrier D)) := (poissonSample num den hd hn u).bind m.eval
    have bound (u v : List (Domain.Carrier D)) (hu : Domain.member m.inputDomain u)
        (hv : Domain.member m.inputDomain v) (h : SymmetricClose u v n) :
        (poissonGroupCertificate q e b.delta n).Holds (release u).law (release v).law := by
      apply groupCertificate_sound a d n ha.1 hd' _ _
        (poissonRelease_normalized _ hsize _ _ hd hn u m.eval hu m.normalized)
      intro event
      have hbound (x y : List (Domain.Carrier D))
          (hx : Domain.member m.inputDomain x) (hy : Domain.member m.inputDomain y)
          (hc : SymmetricClose x y 1) (ev : B → Bool) :
          Law.mass (m.eval x).law ev ≤ ENNReal.ofReal (Real.exp (e : ℝ)) *
            Law.mass (m.eval y).law ev+ENNReal.ofReal (b.delta : ℝ) :=
        ((m.private' x y (1 : Nat) hx hy hc).1.1 b hb).2.2.2.2 _
          (by rw [decode_epsilon _ _ he]) ev
      have hh := poissonRelease_group_bound m hsize num den hd hn hzero e a
        he0 ha.1 (b.delta : ℝ) (by exact_mod_cast hd0) ha.2 hbound u v n hu hv h event
      convert hh using 2
      push_cast [d,q]
      ring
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
        if hz : (m.map (0 : Nat)).forward.zeroBound = true then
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

end OpenDP
