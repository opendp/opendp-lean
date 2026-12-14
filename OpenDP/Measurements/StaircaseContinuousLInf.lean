module

public import OpenDP.Measurements.Vector
public import OpenDP.Samplers.StaircaseRadius

@[expose] public section

open scoped ENNReal
open FloatLib.Floats.Formats.BinaryInterchange

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

/-- Exact rational radius of the k-th cube. Parameters r and delta share
    a positive denominator rd; r is strictly positive. -/
def continuousCubeRadius (delta r rd k : Nat) : Rat :=
  ((r+delta*k : Nat) : Rat)/rd

theorem continuousCubeRadius_pos (delta r rd k : Nat) (hr : 0 < r) (hrd : 0 < rd) :
    0 < continuousCubeRadius delta r rd k := by
  unfold continuousCubeRadius
  positivity

theorem continuousCubeRadius_shift (delta r rd k g : Nat) :
    continuousCubeRadius delta r rd (k+g) =
      continuousCubeRadius delta r rd k + (delta : Rat)*g/rd := by
  unfold continuousCubeRadius
  push_cast
  ring

/-- Conditioning on the radius leaves independent uniform intervals.
    Equal exceptional encodings, as for other continuous kernels,
    are preserved deterministically. -/
def floatUniformCubeCoordinate [FloatCarrier A] (R : Rat) (x : A) :
    Sampler (Model (FloatCarrier.format (A := A)).val) :=
  match decodeLocation x with
  | some a => Sampler.uniformIntervalRelease (FloatCarrier.format (A := A)) (a-R) (2*R)
  | none => Sampler.pure (FloatCarrier.encode x)

theorem floatUniformCubeCoordinate_normalized [FloatCarrier A] (R : Rat) (hR : 0 < R)
    (x : A) : (floatUniformCubeCoordinate R x).Normalized := by
  unfold floatUniformCubeCoordinate
  split
  · exact Sampler.uniformIntervalRelease_normalized _ _ _ (by positivity)
  · exact Sampler.pure_normalized _

theorem floatUniformCubeCoordinate_point [FloatCarrier A] (R S : Rat) (hR : 0 < R)
    (hS : R ≤ S) (a b : A) (hc : (floatCoordinateRadius a b).isSome = true)
    (hd : -(S-R) ≤ floatScoreChange a b ∧ floatScoreChange a b ≤ S-R)
    (z : Model (FloatCarrier.format (A := A)).val) :
    (floatUniformCubeCoordinate R a).law z ≤
      ENNReal.ofReal ((S : ℝ)/(R : ℝ)) * (floatUniformCubeCoordinate S b).law z := by
  have hSpos := hR.trans_le hS
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hS' : (R : ℝ) ≤ S := by exact_mod_cast hS
  unfold floatCoordinateRadius at hc
  cases ha : decodeLocation a <;> cases hb : decodeLocation b
  · simp only [ha,hb] at hc
    split at hc
    next he =>
      simp only [floatUniformCubeCoordinate,ha,hb,he]
      have hm : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((S : ℝ)/(R : ℝ)) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hR').mpr (by simpa using hS'))
      simpa using mul_le_mul' hm (le_refl ((Sampler.pure (FloatCarrier.encode b)).law z))
    next => contradiction
  · simp [ha,hb] at hc
  · simp [ha,hb] at hc
  · rename_i x y
    simp only [floatScoreChange,ha,hb] at hd
    simp only [floatUniformCubeCoordinate,ha,hb]
    have h := Sampler.uniformIntervalRelease_point (FloatCarrier.format (A := A))
      (x-R) (2*R) (y-S) (2*S) (by positivity) (by positivity)
      (by linarith [hd.1]) (by linarith [hd.2]) z
    have he : (((2*S : Rat) : ℝ)/((2*R : Rat) : ℝ)) = (S : ℝ)/(R : ℝ) := by
      push_cast
      field_simp
    rwa [he] at h

theorem floatUniformCube_point [FloatCarrier A] (R S : Rat) (hR : 0 < R)
    (hS : R ≤ S) (x y : List A) (hlen : x.length = y.length)
    (hc : floatVectorCompatible x y)
    (hd : ∀ p ∈ x.zip y, -(S-R) ≤ floatScoreChange p.1 p.2 ∧
      floatScoreChange p.1 p.2 ≤ S-R)
    (z : List (Model (FloatCarrier.format (A := A)).val)) :
    (vectorNoise (floatUniformCubeCoordinate R) x).law z ≤
      (ENNReal.ofReal ((S : ℝ)/(R : ℝ)))^x.length *
        (vectorNoise (floatUniformCubeCoordinate S) y).law z := by
  let c : ℝ := (S : ℝ)/(R : ℝ)
  have hcpos : 0 < c := by
    dsimp [c]
    exact div_pos (by exact_mod_cast hR.trans_le hS) (by exact_mod_cast hR)
  have hs (u v : List A) (h : u.length = v.length) :
      (List.zipWith (fun _ _ => Real.log c) u v).sum = (u.length : ℝ)*Real.log c := by
    induction u generalizing v with
    | nil => simp
    | cons a as ih =>
      cases v with
      | nil => simp at h
      | cons b bs =>
        rw [List.zipWith,List.sum_cons,ih bs (by simpa using h),List.length_cons]
        push_cast
        ring
  have h := vectorPointBoundWith (floatUniformCubeCoordinate R)
    (floatUniformCubeCoordinate S) (fun _ _ => Real.log c) x y hlen
    (fun a b hab z => by
      rw [Real.exp_log hcpos]
      exact floatUniformCubeCoordinate_point R S hR hS a b (hc a b hab) (hd (a,b) hab) z) z
  rw [hs x y hlen,Real.exp_nat_mul,Real.exp_log hcpos,
    ENNReal.ofReal_pow hcpos.le] at h
  exact h

/-- Draw one shared radius, then independently round the uniform
    coordinates. The volume weights depend only on the vector length. -/
def continuousLInfStaircase [FloatCarrier A] (delta r rd en ed : Nat)
    (hd : 0 < delta) (he : 0 < en) (hed : 0 < ed) (xs : List A) :
    Sampler (List (Model (FloatCarrier.format (A := A)).val)) :=
  (Sampler.radiusIndex xs.length ((xs.length+1)*r) ((xs.length+1)*delta)
    en ed (by positivity) he hed).bind fun k =>
      vectorNoise (floatUniformCubeCoordinate (continuousCubeRadius delta r rd k)) xs

theorem continuousLInfStaircase_normalized [FloatCarrier A] (delta r rd en ed : Nat)
    (hd : 0 < delta) (hr : 0 < r) (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed)
    (xs : List A) : (continuousLInfStaircase delta r rd en ed hd he hed xs).Normalized := by
  unfold continuousLInfStaircase
  apply Sampler.normalized_bind
  · exact Sampler.radiusIndex_normalized _ _ _ _ _ (by positivity) (by positivity) he hed
  · intro k
    exact vectorNoise_normalized _ (floatUniformCubeCoordinate_normalized _
      (continuousCubeRadius_pos delta r rd k hr hrd)) _

theorem continuousLInfStaircase_point [FloatCarrier A] (delta r rd en ed g : Nat)
    (hd : 0 < delta) (hr : 0 < r) (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed)
    (x y : List A) (hlen : x.length = y.length) (hc : floatVectorCompatible x y)
    (hb : ∀ p ∈ x.zip y, -((delta : Rat)*g/rd) ≤ floatScoreChange p.1 p.2 ∧
      floatScoreChange p.1 p.2 ≤ (delta : Rat)*g/rd)
    (z : List (Model (FloatCarrier.format (A := A)).val)) :
    (continuousLInfStaircase delta r rd en ed hd he hed x).law z ≤
      ENNReal.ofReal (Real.exp ((en : ℝ)*g/ed)) *
        (continuousLInfStaircase delta r rd en ed hd he hed y).law z := by
  let n := x.length
  let p := Sampler.radiusIndex n ((n+1)*r) ((n+1)*delta) en ed (by positivity) he hed
  let R := continuousCubeRadius delta r rd
  let E := ENNReal.ofReal (Real.exp ((en : ℝ)*g/ed))
  obtain ⟨a,ha⟩ := Sampler.radiusIndex_law n ((n+1)*r) ((n+1)*delta) en ed
    (by positivity) (by positivity) he hed
  have hp (k : Nat) : p.law k =
      a*(ENNReal.ofReal ((R k : Rat) : ℝ))^n *
      (ENNReal.ofReal ((n+1 : Nat) : ℝ) * ENNReal.ofReal (rd : ℝ))^n *
      ENNReal.ofReal (Real.exp (-(en : ℝ)*(k : ℝ)/ed)) := by
    dsimp [p]
    rw [ha]
    have hw : (((n+1)*r+(n+1)*delta*k : Nat) : ℝ≥0∞) =
        ENNReal.ofReal ((R k : Rat) : ℝ) *
        (ENNReal.ofReal ((n+1 : Nat) : ℝ) * ENNReal.ofReal (rd : ℝ)) := by
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by
        exact_mod_cast (continuousCubeRadius_pos delta r rd k hr hrd).le),
        ← ENNReal.ofReal_natCast]
      congr 1
      dsimp [R,continuousCubeRadius]
      push_cast
      have hrd' : (rd : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hw,mul_pow]
    ac_rfl
  have hweight (k : Nat) :
      p.law k * (ENNReal.ofReal ((R (k+g) : ℝ)/(R k : ℝ)))^n =
        E*p.law (k+g) := by
    have hR := continuousCubeRadius_pos delta r rd k hr hrd
    have hR' : 0 < (R k : ℝ) := by exact_mod_cast hR
    have hmul : ENNReal.ofReal (R k : ℝ) *
        ENNReal.ofReal ((R (k+g) : ℝ)/(R k : ℝ)) =
          ENNReal.ofReal (R (k+g) : ℝ) := by
      rw [← ENNReal.ofReal_mul hR'.le]
      congr 1
      field_simp
    have hexp : E * ENNReal.ofReal (Real.exp (-(en : ℝ)*((k+g : Nat) : ℝ)/ed)) =
        ENNReal.ofReal (Real.exp (-(en : ℝ)*(k : ℝ)/ed)) := by
      dsimp [E]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      congr 2
      push_cast
      ring
    rw [hp k,hp (k+g)]
    calc
      _ = a*(ENNReal.ofReal (R k : ℝ) *
          ENNReal.ofReal ((R (k+g) : ℝ)/(R k : ℝ)))^n *
          (ENNReal.ofReal ((n+1 : Nat) : ℝ)*ENNReal.ofReal (rd : ℝ))^n *
          ENNReal.ofReal (Real.exp (-(en : ℝ)*(k : ℝ)/ed)) := by
        simp only [mul_pow]
        ac_rfl
      _ = _ := by rw [hmul,← hexp]; ac_rfl
  let pr := fun n : Nat => Sampler.radiusIndex n ((n+1)*r) ((n+1)*delta) en ed (by positivity) he hed
  have hyp : pr y.length = p := congrArg pr hlen.symm
  change (p.bind fun k => vectorNoise (floatUniformCubeCoordinate (R k)) x).law z ≤
    E*( (pr y.length).bind fun k => vectorNoise (floatUniformCubeCoordinate (R k)) y).law z
  rw [hyp,Sampler.law_bind,Sampler.law_bind]
  change (∑' k, p.law k * (vectorNoise (floatUniformCubeCoordinate (R k)) x).law z) ≤
    E*(∑' k, p.law k * (vectorNoise (floatUniformCubeCoordinate (R k)) y).law z)
  rw [← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' k, E*(p.law (k+g) *
        (vectorNoise (floatUniformCubeCoordinate (R (k+g))) y).law z) := by
      apply tsum_le_tsum
      intro k
      have hR := continuousCubeRadius_pos delta r rd k hr hrd
      have hshift : R (k+g) = R k + (delta : Rat)*g/rd :=
        continuousCubeRadius_shift delta r rd k g
      have hinc : R k ≤ R (k+g) := by rw [hshift]; exact le_add_of_nonneg_right (by positivity)
      have hbound : ∀ p ∈ x.zip y, -(R (k+g)-R k) ≤ floatScoreChange p.1 p.2 ∧
          floatScoreChange p.1 p.2 ≤ R (k+g)-R k := by
        intro v hv
        rw [hshift,add_sub_cancel_left]
        exact hb v hv
      have h := floatUniformCube_point (R k) (R (k+g)) hR hinc x y hlen hc hbound z
      calc
        _ ≤ p.law k * ((ENNReal.ofReal ((R (k+g) : ℝ)/(R k : ℝ)))^n *
              (vectorNoise (floatUniformCubeCoordinate (R (k+g))) y).law z) :=
          mul_le_mul' le_rfl h
        _ = _ := by rw [← mul_assoc,hweight,mul_assoc]
    _ ≤ _ := by
      let f := fun k : Nat => E*(p.law k *
        (vectorNoise (floatUniformCubeCoordinate (R k)) y).law z)
      change (∑' k, f (k+g)) ≤ ∑' k, f k
      have ht (j : Nat) : (∑' k, f (k+j)) ≤ ∑' k, f k := by
        induction j with
        | zero => simp
        | succ j ih =>
          calc
            _ = ∑' k, f ((k+1)+j) := by
              apply tsum_congr
              intro k
              congr 1
              omega
            _ ≤ ∑' k, f (k+j) := by
              have hsplit : (∑' k : Nat, f (k+j)) = f (0+j) + ∑' k : Nat, f ((k+1)+j) :=
                tsum_eq_zero_add' CompleteLattice.summable
              rw [hsplit]
              exact le_add_self
            _ ≤ _ := ih
      exact ht g

#print axioms continuousLInfStaircase_normalized
#print axioms continuousLInfStaircase_point

/-- Exact integer ceiling of a nonnegative rational sensitivity in units
    of the public staircase width. -/
def continuousStaircaseGroups (delta rd : Nat) (d : Rat) : Nat :=
  (d*rd/delta).ceil.toNat

theorem continuousStaircaseGroups_covers (delta rd : Nat) (d : Rat)
    (hd : 0 < delta) (hrd : 0 < rd) (h : 0 ≤ d) :
    d ≤ (delta : Rat)*continuousStaircaseGroups delta rd d/rd := by
  unfold continuousStaircaseGroups
  let q := d*rd/delta
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hc : q ≤ (q.ceil : Rat) := Rat.le_ceil
  have hi : 0 ≤ q.ceil := by
    have hc' := hq.trans hc
    exact_mod_cast hc'
  have hn : ((q.ceil.toNat : Nat) : Rat) = (q.ceil : Rat) := by
    exact_mod_cast Int.toNat_of_nonneg hi
  change d ≤ (delta : Rat)*(q.ceil.toNat : Rat)/rd
  rw [hn]
  have hd' : 0 < (delta : Rat) := by positivity
  have hr' : 0 < (rd : Rat) := by positivity
  dsimp [q] at hc
  apply (le_div_iff₀ hr').2
  have hc' := (div_le_iff₀ hd').1 hc
  linarith

def continuousStaircaseMap [ExactRatCast Q] (delta rd en ed : Nat) (d : Q) :
    PrivacyGuarantee :=
  match ExactRatCast.toRat? d with
  | none => .symmetric {}
  | some q => .pureDP (Numerics.roundUp
      ((en : Rat)*(continuousStaircaseGroups delta rd q : Rat)/ed))

theorem continuousLInfStaircase_sound [FloatCarrier A] [ExactRatCast Q]
    (delta r rd en ed : Nat) (hd : 0 < delta) (hr : 0 < r)
    (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed)
    (m : LInfDistance Q) (x y : List A) (d : Q)
    (h : floatLInfClose m x y d) :
    (continuousStaircaseMap delta rd en ed d).Holds
      (continuousLInfStaircase delta r rd en ed hd he hed x).law
      (continuousLInfStaircase delta r rd en ed hd he hed y).law := by
  cases hq : ExactRatCast.toRat? d with
  | none =>
    simp only [continuousStaircaseMap,hq]
    constructor <;> repeat' first | constructor | intro b hb; contradiction
  | some q =>
    rw [floatLInfClose,hq] at h
    obtain ⟨hn,hlen,hc,hb,_⟩ := h
    simp only [continuousStaircaseMap,hq]
    let g := continuousStaircaseGroups delta rd q
    have hcover := continuousStaircaseGroups_covers delta rd q hd hrd hn
    have bound (u v : List A) (hl : u.length = v.length)
        (hc' : floatVectorCompatible u v)
        (hb' : ∀ p ∈ u.zip v, -q ≤ floatScoreChange p.1 p.2 ∧ floatScoreChange p.1 p.2 ≤ q) :
        MaxDivergence.Holds (Numerics.roundUp ((en : Rat)*(g : Rat)/ed))
          (continuousLInfStaircase delta r rd en ed hd he hed u).law
          (continuousLInfStaircase delta r rd en ed hd he hed v).law := by
      apply MaxDivergence.of_exp_bound
      · positivity
      · intro event
        apply Law.mass_le_mul
        intro z
        have hb'' (p : A × A) (hp : p ∈ u.zip v) :
            -((delta : Rat)*g/rd) ≤ floatScoreChange p.1 p.2 ∧
              floatScoreChange p.1 p.2 ≤ (delta : Rat)*g/rd :=
          ⟨(neg_le_neg hcover).trans (hb' p hp).1,(hb' p hp).2.trans hcover⟩
        have hp := continuousLInfStaircase_point delta r rd en ed g hd hr hrd he hed
          u v hl hc' hb'' z
        push_cast
        exact hp
    have hflip : ∀ p ∈ y.zip x, -q ≤ floatScoreChange p.1 p.2 ∧
        floatScoreChange p.1 p.2 ≤ q := by
      intro p hp
      have swap (u v : List A) (p : A × A) (hp : p ∈ v.zip u) : (p.2,p.1) ∈ u.zip v := by
        induction u generalizing v with
        | nil => cases v <;> simp at hp
        | cons a as ih =>
          cases v with
          | nil => simp at hp
          | cons b bs =>
            simp only [List.zip_cons_cons,List.mem_cons] at hp ⊢
            rcases hp with hp | hp
            · subst p
              exact Or.inl rfl
            · exact Or.inr (ih bs hp)
      have hh := hb (p.2,p.1) (swap x y p hp)
      have he : floatScoreChange p.1 p.2 = -floatScoreChange p.2 p.1 := by
        unfold floatScoreChange
        cases decodeLocation p.1 <;> cases decodeLocation p.2 <;> simp
      rw [he]
      exact ⟨by linarith [hh.2],by linarith [hh.1]⟩
    exact PrivacyGuarantee.pureDP_sound _ _ _
      (bound x y hlen hc hb)
      (bound y x hlen.symm (floatVectorCompatible_comm hc) hflip)

def makeFloatListLInfStaircase [LE A] [FloatCarrier A] [ExactRatCast Q]
    (domain : VectorDomain (FloatDomain A)) (metric : LInfDistance Q)
    (hc : domain.elementDomain.nan = false)
    (delta r rd en ed : Nat) (hd : 0 < delta) (hr : 0 < r ∧ r ≤ delta)
    (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed) :
    VerifiedMeasurement (VectorDomain (FloatDomain A)) (LInfDistance Q) (List A) :=
  let m : VerifiedMeasurement (VectorDomain (FloatDomain A)) (LInfDistance Q)
      (List (Model (FloatCarrier.format (A := A)).val)) := {
    inputDomain := domain
    inputMetric := metric
    inputCompatible := hc
    eval := continuousLInfStaircase delta r rd en ed hd he hed
    map := continuousStaircaseMap delta rd en ed
    normalized x _ := continuousLInfStaircase_normalized delta r rd en ed hd hr.1 hrd he hed x
    private' x y d _ _ h := continuousLInfStaircase_sound delta r rd en ed hd hr.1 hrd he hed metric x y d h
  }
  m.postprocess (List.map FloatCarrier.decode)

def makeFloatVectorLInfStaircase [ExactRatCast Q]
    (domain : FloatArrayDomain) (metric : LInfDistance Q)
    (hc : domain.elementDomain.nan = false)
    (delta r rd en ed : Nat) (hd : 0 < delta) (hr : 0 < r ∧ r ≤ delta)
    (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed) :
    VerifiedMeasurement FloatArrayDomain (LInfDistance Q) FloatArray :=
  let m : VerifiedMeasurement FloatArrayDomain (LInfDistance Q) (List (Model FloatFormat.binary64)) := {
    inputDomain := domain
    inputMetric := metric
    inputCompatible := hc
    eval x := continuousLInfStaircase delta r rd en ed hd he hed x.data.toList
    map := continuousStaircaseMap delta rd en ed
    normalized x _ := continuousLInfStaircase_normalized delta r rd en ed hd hr.1 hrd he hed x.data.toList
    private' x y d _ _ h := continuousLInfStaircase_sound delta r rd en ed hd hr.1 hrd he hed metric
      x.data.toList y.data.toList d h
  }
  m.postprocess (fun zs => (zs.map Numerics.toFloat).toFloatArray)

#print axioms makeFloatListLInfStaircase
#print axioms makeFloatVectorLInfStaircase

end OpenDP
