module

public import OpenDP.Measurements.Poisson
public import OpenDP.Measurements.AmplificationNumerics
public import OpenDP.Reporting
public meta import Mathlib.Tactic.Ring
public meta import Mathlib.Tactic.Linarith

@[expose] public section

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange
open scoped ENNReal
open Compact (Sampler)

set_option warningAsError true

/-- Validate the actual binary64 input to the base profile, rather than
    merely the rational inverse candidate before rounding. -/
def poissonProfileCutoff (q e : Rat) : Option (Numerics.Binary64 × Rat) := do
  let x := Model.ofRat FloatFormat.binary64 (poissonEpsilonInverseLower q e) (mode := .down)
  let a ← Model.toRat? x
  if 0 ≤ a ∧ poissonEpsilonUpper q a ≤ e then some (x,a) else none

theorem poissonProfileCutoff_sound (q e : Rat) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (x : Numerics.Binary64) (a : Rat)
    (h : poissonProfileCutoff q e = some (x,a)) :
    Model.toRat? x = some a ∧ 0 ≤ a ∧
      1+(q : ℝ)*(Real.exp (a : ℝ)-1) ≤ Real.exp (e : ℝ) := by
  unfold poissonProfileCutoff at h
  let v := Model.ofRat FloatFormat.binary64 (poissonEpsilonInverseLower q e) (mode := .down)
  change (do
    let b ← Model.toRat? v
    if 0 ≤ b ∧ poissonEpsilonUpper q b ≤ e then some (v,b) else none) = some (x,a) at h
  cases hv : Model.toRat? v with
  | none => simp [hv] at h
  | some b =>
    by_cases hb : 0 ≤ b ∧ poissonEpsilonUpper q b ≤ e
    · have he : (v,b) = (x,a) := by simpa [hv,hb] using h
      have hx : v = x := congrArg Prod.fst he
      have ha : b = a := congrArg Prod.snd he
      rw [← hx,← ha]
      exact ⟨hv,hb.1,(poissonEpsilonUpper_sound q b hq hq1 hb.1).2.trans
        (Real.exp_le_exp.mpr (by exact_mod_cast hb.2))⟩
    · simp [hv,hb] at h

/-- Log-space slack for a group of n neighboring steps. This is the same
    conservative geometric-sum bound used for approximate DP. Negative
    infinity remains exact, and the logarithmic representation avoids
    an intermediate rounded probability. -/
def poissonProfileLogSlack (q e : Rat) (n : Nat) (v : Numerics.Binary64) :
    Numerics.Binary64 :=
  if n = 0 ∨ q = 0 ∨ v = Model.negInf FloatFormat.binary64 then
    Model.negInf FloatFormat.binary64
  else match Model.toRat? v with
    | none => Model.posZero FloatFormat.binary64
    | some l => Numerics.roundUp (min 0 (l+Numerics.logUpper (q*n)+(↑(n-1) : Rat)*e))

/-- Query the existing reporting curve at the certified inverse cutoff.
    Group distances use epsilon/n before inversion; missing evaluations
    yield a trivial log-delta bound. -/
def poissonProfilePoint (g : DirectionalGuarantee) (q : Rat) (n : Nat)
    (e : Rat) : Numerics.Binary64 :=
  if n = 0 ∨ q = 0 then Model.negInf FloatFormat.binary64
  else
    let step := e/n
    match poissonProfileCutoff q step with
    | none => Model.posZero FloatFormat.binary64
    | some (x,_) =>
      match g.logDeltaBatch #[x] with
      | none => Model.posZero FloatFormat.binary64
      | some ys => poissonProfileLogSlack q step n ys[0]

/-- The proposed curve uses only existing certificates. Its measurement
    soundness is established separately from the numerical evaluation. -/
def poissonProfile (g : DirectionalGuarantee) (q : Rat) (n : Nat) : Profile :=
  ⟨fun xs => some (Vector.ofFn fun i =>
    match Model.toRat? xs[i.val] with
    | some e => poissonProfilePoint g q n e
    | none => Model.posZero FloatFormat.binary64),0⟩

/-- Either the clipped output is already trivial, or choose a finite
    upper bound on the child's log slack that certifies the group slack.
    This also handles a child reporting negative infinity exactly. -/
theorem poissonProfileLogSlack_sound (q e : Rat) (n : Nat)
    (v : Numerics.Binary64) (hq : 0 < q) (hn : 0 < n)
    (l : ℝ) (hl : Model.toEReal (poissonProfileLogSlack q e n v) ≤ (l : EReal)) :
    0 ≤ l ∨ ∃ r : ℝ, Model.toEReal v ≤ (r : EReal) ∧
      (q : ℝ)*(n : ℝ)*Real.exp r*Real.exp ((↑(n-1) : ℝ)*(e : ℝ)) ≤ Real.exp l := by
  have hqn : 0 < q*n := mul_pos hq (by exact_mod_cast hn)
  have hlog : (q : ℝ)*(n : ℝ) ≤ Real.exp (Numerics.logUpper (q*n) : ℝ) := by
    have h := Numerics.logUpper_sound (q*n) hqn
    push_cast at h
    exact h
  let k : Rat := Numerics.logUpper (q*n)+(↑(n-1) : Rat)*e
  have hk : (q : ℝ)*(n : ℝ)*Real.exp ((↑(n-1) : ℝ)*(e : ℝ)) ≤ Real.exp (k : ℝ) := by
    dsimp [k]
    push_cast
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right hlog (Real.exp_nonneg _)
  have transfer (r : ℝ) (hr : r+(k : ℝ) ≤ l) :
      (q : ℝ)*(n : ℝ)*Real.exp r*Real.exp ((↑(n-1) : ℝ)*(e : ℝ)) ≤ Real.exp l := by
    calc
      _ = ((q : ℝ)*(n : ℝ)*Real.exp ((↑(n-1) : ℝ)*(e : ℝ)))*Real.exp r := by ring
      _ ≤ Real.exp (k : ℝ)*Real.exp r := mul_le_mul_of_nonneg_right hk (Real.exp_nonneg _)
      _ = Real.exp (r+(k : ℝ)) := by rw [← Real.exp_add,add_comm]
      _ ≤ _ := Real.exp_le_exp.mpr hr
  by_cases hz : v = Model.negInf FloatFormat.binary64
  · right
    refine ⟨l-(k : ℝ),?_,transfer _ (by linarith)⟩
    rw [hz,Model.toEReal_negInf _ (by decide)]
    exact bot_le
  have hnot : ¬(n = 0 ∨ q = 0 ∨ v = Model.negInf FloatFormat.binary64) := by
    simp [Nat.ne_of_gt hn,ne_of_gt hq,hz]
  unfold poissonProfileLogSlack at hl
  rw [ite_eq_right hnot] at hl
  cases hv : Model.toRat? v with
  | none =>
    left
    simp only [hv] at hl
    have hzero : Model.toEReal (Model.posZero FloatFormat.binary64) = 0 := by
      rw [Model.toEReal_eq_coe_toReal_of_isFinite _ (Model.isFinite_posZero _),Model.toReal_posZero]
      rfl
    rw [hzero] at hl
    exact_mod_cast hl
  | some r =>
    simp only [hv] at hl
    have h := (Numerics.roundUp_sound (min 0 (r+Numerics.logUpper (q*n)+(↑(n-1) : Rat)*e))).trans hl
    have hh : ((min 0 (r+Numerics.logUpper (q*n)+(↑(n-1) : Rat)*e) : Rat) : ℝ) ≤ l := by
      exact_mod_cast h
    by_cases hc : 0 ≤ r+k
    · left
      have hcap : min 0 (r+Numerics.logUpper (q*n)+(↑(n-1) : Rat)*e) = 0 := by
        rw [min_eq_left]
        simpa only [k,add_assoc] using hc
      rw [hcap] at hh
      exact_mod_cast hh
    · right
      have hcap : min 0 (r+Numerics.logUpper (q*n)+(↑(n-1) : Rat)*e) = r+k := by
        rw [add_assoc,← show k = Numerics.logUpper (q*n)+(↑(n-1) : Rat)*e from rfl,
          min_eq_right (le_of_not_ge hc)]
      rw [hcap] at hh
      refine ⟨(r : ℝ),(decode_epsilon _ _ hv).le,transfer _ ?_⟩
      exact_mod_cast hh

/-- The same sampled release admits every valid child event bound. Group
    extension is independent of whether the bound came from a profile,
    approximate DP, or a Rényi-to-profile conversion. -/
theorem poissonRelease_group_bound [Domain D]
    (m : VerifiedMeasurement (VectorDomain D) SymmetricDistance B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hzero : (m.map (0 : Nat)).forward.pureBound = some 0)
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

end OpenDP
