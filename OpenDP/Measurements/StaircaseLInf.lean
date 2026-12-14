module

public import OpenDP.Measurements.Staircase
public import OpenDP.Samplers.StaircaseLInf

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

theorem staircaseLInf_radius_bounds (x y z : List Int) (d : Nat)
    (hlen : x.length = y.length)
    (h : ∀ p ∈ x.zip y, -(d : Int) ≤ p.1-p.2 ∧ p.1-p.2 ≤ (d : Int)) :
    Sampler.linfRadius (staircaseTranslate (y.map Neg.neg) z) ≤
      Sampler.linfRadius (staircaseTranslate (x.map Neg.neg) z) + d ∧
    Sampler.linfRadius (staircaseTranslate (x.map Neg.neg) z) ≤
      Sampler.linfRadius (staircaseTranslate (y.map Neg.neg) z) + d := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | nil => simp [staircaseTranslate]
    | cons b ys => simp at hlen
  | cons a xs ih =>
    cases y with
    | nil => simp at hlen
    | cons b ys =>
      have hl : xs.length = ys.length := by simpa using hlen
      have hb := h (a,b) (by simp)
      have ht (p : Int × Int) (hp : p ∈ xs.zip ys) : -(d : Int) ≤ p.1-p.2 ∧ p.1-p.2 ≤ (d : Int) :=
        h p (List.mem_cons_of_mem _ hp)
      cases z with
      | nil => simp [staircaseTranslate,Sampler.linfRadius]
      | cons c cs =>
        obtain ⟨h₁,h₂⟩ := ih ys cs hl ht
        have hba : (a-b).natAbs ≤ d := by omega
        have hab : (b-a).natAbs ≤ d := by omega
        have hf := Int.natAbs_add_le (-a+c) (a-b)
        have hg := Int.natAbs_add_le (-b+c) (b-a)
        rw [show (-a+c)+(a-b) = -b+c by omega] at hf
        rw [show (-b+c)+(b-a) = -a+c by omega] at hg
        simp only [List.map_cons,staircaseTranslate,Sampler.linfRadius]
        constructor
        · apply max_le
          · exact (hf.trans (Nat.add_le_add_left hba _)).trans
              (Nat.add_le_add_right (le_max_left _ _) _)
          · exact h₁.trans (Nat.add_le_add_right (le_max_right _ _) _)
        · apply max_le
          · exact (hg.trans (Nat.add_le_add_left hab _)).trans
              (Nat.add_le_add_right (le_max_left _ _) _)
          · exact h₂.trans (Nat.add_le_add_right (le_max_right _ _) _)

theorem staircaseLInf_private (delta r en ed d : Nat)
    (hd : 0 < delta) (hr : 0 < r ∧ r ≤ delta) (he : 0 < en) (hed : 0 < ed)
    (x y : List Int) (hlen : x.length = y.length)
    (h : ∀ p ∈ x.zip y, -(d : Int) ≤ p.1-p.2 ∧ p.1-p.2 ≤ (d : Int)) :
    (PrivacyGuarantee.pureDP (Numerics.roundUp
      ((en : Rat)*(staircaseGroups delta d : Rat)/ed))).Holds
        (staircaseAt (fun n => Sampler.discreteLInfStaircase n delta r en ed hd he hed) x).law
        (staircaseAt (fun n => Sampler.discreteLInfStaircase n delta r en ed hd he hed) y).law := by
  let p := fun n => Sampler.discreteLInfStaircase n delta r en ed hd he hed
  let k := staircaseGroups delta d
  let eps := (en : Rat)*(k : Rat)/ed
  have bound (u v : List Int) (hl : u.length = v.length)
      (hb : ∀ z, Sampler.linfRadius (staircaseTranslate (v.map Neg.neg) z) ≤
        Sampler.linfRadius (staircaseTranslate (u.map Neg.neg) z) + d) :
      MaxDivergence.Holds (Numerics.roundUp eps) (staircaseAt p u).law
        (staircaseAt p v).law := by
    apply MaxDivergence.of_exp_bound
    · dsimp [eps]
      positivity
    · intro event
      apply Law.mass_le_mul
      intro z
      have hp := staircaseAt_point p Sampler.linfRadius delta r en ed k hd hed
        (fun n => Sampler.discreteLInfStaircase_law n delta r en ed hd he hed hr)
        u v z hl ((hb z).trans (Nat.add_le_add_left (staircaseGroups_covers delta d hd) _))
      dsimp [eps]
      push_cast
      exact hp
  exact PrivacyGuarantee.pureDP_sound _ _ _
    (bound x y hlen (fun z => (staircaseLInf_radius_bounds x y z d hlen h).1))
    (bound y x hlen.symm (fun z => (staircaseLInf_radius_bounds x y z d hlen h).2))

def makeVectorIntLInfStaircase [ExactRatCast Q]
    (domain : VectorDomain (IntDomain Int)) (metric : LInfDistance Q)
    (delta r en ed : Nat) (hd : 0 < delta) (hr : 0 < r ∧ r ≤ delta)
    (he : 0 < en) (hed : 0 < ed) :
    VerifiedMeasurement (VectorDomain (IntDomain Int)) (LInfDistance Q) (List Int) :=
  let p := fun n => Sampler.discreteLInfStaircase n delta r en ed hd he hed
  let m : VerifiedMeasurement (VectorDomain (IntDomain Int)) (LInfDistance Nat) (List Int) := {
    inputDomain := domain
    inputMetric := ⟨metric.monotonic⟩
    inputCompatible := True.intro
    eval := staircaseAt p
    map d := PrivacyGuarantee.pureDP (Numerics.roundUp
      ((en : Rat)*(staircaseGroups delta d : Rat)/ed))
    normalized x _ := staircaseAt_normalized p
      (fun n => Sampler.discreteLInfStaircase_normalized n delta r en ed hd he hed) x
    private' x y d _ _ h := by
      have h := (integralRadiusClose_nat d
        (integerLInfClose (⟨metric.monotonic⟩ : LInfDistance Nat) x y)).mp h
      exact staircaseLInf_private delta r en ed d hd hr he hed x y h.1 h.2.1
  }
  (m.postprocess (vectorReleaseFinish domain)).withDistance metric integralRadius True.intro
    (by
      intro x y d r hd' h
      change Q at d
      change Nat at r
      change integralRadiusClose d (integerLInfClose metric x y) at h
      change integralRadiusClose r (integerLInfClose (⟨metric.monotonic⟩ : LInfDistance Nat) x y)
      exact (integralRadiusClose_nat r _).2 (integralRadiusClose_of_some hd' h))

def makeVectorNatLInfStaircase [ExactRatCast Q]
    (domain : VectorDomain (IntDomain Nat)) (metric : LInfDistance Q)
    (delta r en ed : Nat) (hd : 0 < delta) (hr : 0 < r ∧ r ≤ delta)
    (he : 0 < en) (hed : 0 < ed) :
    VerifiedMeasurement (VectorDomain (IntDomain Nat)) (LInfDistance Q) (List Nat) :=
  let p := fun n => Sampler.discreteLInfStaircase n delta r en ed hd he hed
  let m : VerifiedMeasurement (VectorDomain (IntDomain Nat)) (LInfDistance Nat) (List Int) := {
    inputDomain := domain
    inputMetric := ⟨metric.monotonic⟩
    inputCompatible := True.intro
    eval x := staircaseAt p (x.map Int.ofNat)
    map d := PrivacyGuarantee.pureDP (Numerics.roundUp
      ((en : Rat)*(staircaseGroups delta d : Rat)/ed))
    normalized x _ := staircaseAt_normalized p
      (fun n => Sampler.discreteLInfStaircase_normalized n delta r en ed hd he hed) _
    private' x y d _ _ h := by
      have h := (integralRadiusClose_nat d
        (integerLInfClose (⟨metric.monotonic⟩ : LInfDistance Nat)
          (x.map Int.ofNat) (y.map Int.ofNat))).mp h
      exact staircaseLInf_private delta r en ed d hd hr he hed _ _ h.1 h.2.1
  }
  (m.postprocess (vectorReleaseFinish domain)).withDistance metric integralRadius True.intro
    (by
      intro x y d r hd' h
      change Q at d
      change Nat at r
      change integralRadiusClose d (integerLInfClose metric (x.map Int.ofNat) (y.map Int.ofNat)) at h
      change integralRadiusClose r (integerLInfClose (⟨metric.monotonic⟩ : LInfDistance Nat)
        (x.map Int.ofNat) (y.map Int.ofNat))
      exact (integralRadiusClose_nat r _).2 (integralRadiusClose_of_some hd' h))

#print axioms makeVectorIntLInfStaircase
#print axioms makeVectorNatLInfStaircase

end OpenDP
