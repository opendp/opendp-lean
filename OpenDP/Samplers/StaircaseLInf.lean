module

public import OpenDP.Samplers.StaircaseRadius

@[expose] public section

open scoped ENNReal BigOperators

namespace OpenDP.Compact.Sampler

set_option warningAsError true

def linfRadius : List Int → Nat
  | [] => 0
  | z::zs => max z.natAbs (linfRadius zs)

/-- Uniform on all integers from -radius through radius inclusive. -/
def uniformSigned (radius : Nat) : Sampler Int :=
  map (fun i : Fin (2*radius+1) => (i.val : Int)-(radius : Int))
    (uniformBelow (2*radius+1) (by positivity))

theorem uniformSigned_normalized (radius : Nat) : (uniformSigned radius).Normalized :=
  map_normalized _ _ (uniformBelow_normalized _ _)

theorem uniformSigned_law (radius : Nat) (z : Int) :
    (uniformSigned radius).law z =
      if z.natAbs ≤ radius then ((2*radius+1 : Nat) : ℝ≥0∞)⁻¹ else 0 := by
  unfold uniformSigned map
  rw [law_bind]
  by_cases h : z.natAbs ≤ radius
  · rw [ite_eq_left h]
    let i : Fin (2*radius+1) := ⟨(z+(radius : Int)).toNat,by omega⟩
    have hi : z = (i.val : Int)-(radius : Int) := by dsimp [i]; omega
    rw [tsum_eq_single i]
    · rw [law_pure,ite_eq_left hi,mul_one,uniformBelow_law]
    · intro j hj
      have hj' : j.val ≠ i.val := fun e => hj (Fin.ext e)
      have he : z ≠ (j.val : Int)-(radius : Int) := by omega
      simp [law_pure,he]
  · rw [ite_eq_right h]
    apply tsum_eq_zero_iff.mpr
    intro i
    have hi := i.isLt
    have he : z ≠ (i.val : Int)-(radius : Int) := by omega
    simp [law_pure,he]

def uniformCube (n radius : Nat) : Sampler (List Int) :=
  traverse (fun _ : Unit => uniformSigned radius) (List.replicate n ())

theorem uniformCube_normalized (n radius : Nat) : (uniformCube n radius).Normalized :=
  OpenDP.composition_normalized _ _ (fun _ _ => uniformSigned_normalized _)

theorem uniformCube_law (n radius : Nat) (z : List Int) :
    (uniformCube n radius).law z =
      if z.length = n ∧ linfRadius z ≤ radius then
        (((2*radius+1 : Nat) : ℝ≥0∞)⁻¹)^n else 0 := by
  classical
  induction n generalizing z with
  | zero =>
    cases z <;> simp [uniformCube,traverse_nil,law_pure,linfRadius]
  | succ n ih =>
    unfold uniformCube
    rw [List.replicate_succ,traverse_cons]
    cases z with
    | nil => simp [map,law_bind,law_pure]
    | cons a zs =>
      unfold map
      rw [law_bind,tsum_eq_single (a,zs)]
      · rw [law_pure,ite_eq_left rfl,mul_one,pair_law]
        change (uniformSigned radius).law a * (uniformCube n radius).law zs = _
        rw [ih,uniformSigned_law]
        by_cases h : zs.length = n <;> by_cases h₁ : a.natAbs ≤ radius <;>
          by_cases h₂ : linfRadius zs ≤ radius <;>
            simp [h,h₁,h₂,linfRadius,pow_succ',max_le_iff]
      · rintro ⟨b,bs⟩ h
        have he : a::zs ≠ b::bs := by
          intro he
          simp only [List.cons.injEq] at he
          exact h (Prod.ext he.1.symm he.2.symm)
        simp [law_pure,he]

/-- The discrete radius is the last integer strictly below the next
    staircase boundary. Uniform cubes, mixed by volume times geometric
    weight, give exactly the joint lattice law. -/
def linfCubeRadius (delta r k : Nat) : Nat := r-1+delta*k

def linfRadiusStart (n r : Nat) : Nat := (n+1)*(2*(r-1)+1)

def linfRadiusStep (n delta : Nat) : Nat := (n+1)*(2*delta)

theorem linfRadiusStart_pos (n r : Nat) : 0 < linfRadiusStart n r := by
  unfold linfRadiusStart
  positivity

theorem linfRadiusStep_pos (n delta : Nat) (hd : 0 < delta) :
    0 < linfRadiusStep n delta := by
  unfold linfRadiusStep
  positivity

theorem linfRadius_width (n delta r k : Nat) :
    linfRadiusStart n r + linfRadiusStep n delta*k =
      (n+1)*(2*linfCubeRadius delta r k+1) := by
  unfold linfRadiusStart linfRadiusStep linfCubeRadius
  ring

theorem linfCubeRadius_level (delta r v k : Nat) (hd : 0 < delta)
    (hr : 0 < r ∧ r ≤ delta) :
    v ≤ linfCubeRadius delta r k ↔ staircaseLevel delta r v ≤ k := by
  unfold linfCubeRadius staircaseLevel
  have he : (v+(delta-r))/delta ≤ k ↔ v+(delta-r) < (k+1)*delta := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd]
  rw [he,Nat.add_mul,Nat.one_mul,Nat.mul_comm k delta]
  omega

private theorem geometricTail (q : ℝ≥0∞) (l : Nat) :
    (∑' k : Nat, if l ≤ k then q^k else 0) = q^l * (∑' k : Nat, q^k) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    have he (k : Nat) :
        (if l+1 ≤ k+1 then q^(k+1) else 0) = q * (if l ≤ k then q^k else 0) := by
      by_cases h : l ≤ k
      · simp [h,pow_succ']
      · simp [h]
    rw [ite_eq_right (by omega : ¬ l+1 ≤ 0),zero_add]
    simp_rw [he]
    rw [ENNReal.tsum_mul_left,ih,pow_succ',mul_assoc]

def discreteLInfStaircase (n delta r en ed : Nat) (hd : 0 < delta) (he : 0 < en)
    (hed : 0 < ed) : Sampler (List Int) :=
  (radiusIndex n (linfRadiusStart n r) (linfRadiusStep n delta) en ed
    (linfRadiusStep_pos n delta hd) he hed).bind fun k =>
      uniformCube n (linfCubeRadius delta r k)

theorem discreteLInfStaircase_normalized (n delta r en ed : Nat) (hd : 0 < delta)
    (he : 0 < en) (hed : 0 < ed) :
    (discreteLInfStaircase n delta r en ed hd he hed).Normalized :=
  normalized_bind _ _ (radiusIndex_normalized _ _ _ _ _ (linfRadiusStart_pos n r)
    (linfRadiusStep_pos n delta hd) he hed) fun _ => uniformCube_normalized _ _

theorem discreteLInfStaircase_law (n delta r en ed : Nat) (hd : 0 < delta)
    (he : 0 < en) (hed : 0 < ed) (hr : 0 < r ∧ r ≤ delta) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z : List Int,
      ((discreteLInfStaircase n delta r en ed hd he hed).law z).toReal =
        if z.length = n then
          c * Real.exp (-(en : ℝ)*(staircaseLevel delta r (linfRadius z) : ℝ)/ed)
        else 0 := by
  let p := radiusIndex n (linfRadiusStart n r) (linfRadiusStep n delta) en ed
    (linfRadiusStep_pos n delta hd) he hed
  let q := ENNReal.ofReal (Real.exp (-(en : ℝ)/ed))
  obtain ⟨a,ha⟩ := radiusIndex_law n (linfRadiusStart n r) (linfRadiusStep n delta) en ed
    (linfRadiusStart_pos n r) (linfRadiusStep_pos n delta hd) he hed
  have hq (k : Nat) : q^k = ENNReal.ofReal (Real.exp (-(en : ℝ)*(k : ℝ)/ed)) := by
    dsimp [q]
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    congr 2
    ring
  have hp (k : Nat) : p.law k =
      a*((n+1 : Nat) : ℝ≥0∞)^n*((2*linfCubeRadius delta r k+1 : Nat) : ℝ≥0∞)^n*q^k := by
    change (radiusIndex n (linfRadiusStart n r) (linfRadiusStep n delta) en ed
      (linfRadiusStep_pos n delta hd) he hed).law k = _
    rw [ha,linfRadius_width,Nat.cast_mul,mul_pow,← hq]
    simp only [mul_assoc]
  let c := a*((n+1 : Nat) : ℝ≥0∞)^n
  refine ⟨(c*(∑' k : Nat, q^k)).toReal,ENNReal.toReal_nonneg,?_⟩
  intro z
  change ((p.bind fun k => uniformCube n (linfCubeRadius delta r k)).law z).toReal = _
  rw [law_bind]
  by_cases hz : z.length = n
  · rw [ite_eq_left hz]
    let l := staircaseLevel delta r (linfRadius z)
    have hpoint (k : Nat) :
        p.law k * (uniformCube n (linfCubeRadius delta r k)).law z =
          c * (if l ≤ k then q^k else 0) := by
      rw [hp,uniformCube_law]
      by_cases hk : l ≤ k
      · have hrad := (linfCubeRadius_level delta r (linfRadius z) k hd hr).2 hk
        rw [ite_eq_left ⟨hz,hrad⟩,ite_eq_left hk]
        let w : ℝ≥0∞ := ((2*linfCubeRadius delta r k+1 : Nat) : ℝ≥0∞)
        have hw0 : w ≠ 0 := by dsimp [w]; positivity
        have hwf : w ≠ ∞ := ENNReal.natCast_ne_top _
        change c*w^n*q^k*(w⁻¹)^n = c*q^k
        calc
          _ = (c*q^k)*(w^n*(w⁻¹)^n) := by ac_rfl
          _ = _ := by rw [← mul_pow,ENNReal.mul_inv_cancel hw0 hwf,one_pow,mul_one]
      · have hrad : ¬ linfRadius z ≤ linfCubeRadius delta r k :=
          fun h => hk ((linfCubeRadius_level delta r (linfRadius z) k hd hr).1 h)
        simp [hrad,hk]
    simp_rw [hpoint,ENNReal.tsum_mul_left]
    rw [geometricTail,show c*(q^l*(∑' k : Nat, q^k)) =
      (c*(∑' k : Nat,q^k))*q^l by ac_rfl,
      ENNReal.toReal_mul,hq,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  · simp [uniformCube_law,hz]

#print axioms discreteLInfStaircase_normalized
#print axioms discreteLInfStaircase_law

end OpenDP.Compact.Sampler
