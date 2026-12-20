module

public import OpenDP.Transformations.SelectedMoments

@[expose] public section

namespace OpenDP

open scoped BigOperators
set_option warningAsError true

/-- A dataset-level moment block, with one fixed-width executable output.
    Squared bounds compose before a final radius and numerical allowance
    are chosen. The ideal statistic is proof-only and need not be additive. -/
structure MomentDatasetProgram {D : Type} [Domain D] (domain : MomentDatasetDomain D) where
  width : Nat
  compute : List (Domain.Carrier D) → MomentOutput width
  radiusSq : Rat
  errorSq : Rat
  radius_nonneg : 0 ≤ radiusSq
  error_nonneg : 0 ≤ errorSq
  cert : ∃ ideal : List (Domain.Carrier D) → EuclideanSpace ℝ (Fin width),
    (∀ xs ys d, Domain.member domain xs → Domain.member domain ys →
      SymmetricClose xs ys d → ‖ideal xs - ideal ys‖^2 ≤ (d : ℝ)^2*(radiusSq : ℝ)) ∧
    ∀ xs, Domain.member domain xs →
      ∃ q : Fin width → Rat,
        (∀ i, decodeFloat (momentOutputAt (compute xs) i) = some (q i)) ∧
        ‖(WithLp.toLp 2 (fun i => (q i : ℝ)) : EuclideanSpace ℝ (Fin width)) -
          ideal xs‖^2 ≤ (errorSq : ℝ)

def MomentDatasetProgram.ofRadius {D : Type} [Domain D] {domain : MomentDatasetDomain D}
    {k : Nat} (compute : List (Domain.Carrier D) → MomentOutput k)
    (C E : Rat)
    (cert : ∃ ideal : List (Domain.Carrier D) → EuclideanSpace ℝ (Fin k),
      (∀ xs ys d, Domain.member domain xs → Domain.member domain ys →
        SymmetricClose xs ys d → ‖ideal xs - ideal ys‖ ≤ ((d : Rat)*C : ℝ)) ∧
      ∀ xs, Domain.member domain xs →
        ∃ q : Fin k → Rat,
          (∀ i, decodeFloat (momentOutputAt (compute xs) i) = some (q i)) ∧
          ‖(WithLp.toLp 2 (fun i => (q i : ℝ)) : EuclideanSpace ℝ (Fin k)) -
            ideal xs‖ ≤ (E : ℝ)) : MomentDatasetProgram domain :=
  ⟨k,compute,C^2,E^2,sq_nonneg _,sq_nonneg _,by
    obtain ⟨ideal,hstable,herr⟩ := cert
    refine ⟨ideal,?_,?_⟩
    · intro xs ys d hx hy hd
      have h := pow_le_pow_left₀ (norm_nonneg _) (hstable xs ys d hx hy hd) 2
      simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,mul_pow] using h
    · intro xs hx
      obtain ⟨q,hq,he⟩ := herr xs hx
      exact ⟨q,hq,by simpa only [Rat.cast_pow] using pow_le_pow_left₀ (norm_nonneg _) he 2⟩⟩

def momentOutputAppend {n m : Nat} (a : MomentOutput n) (b : MomentOutput m) :
    MomentOutput (n+m) :=
  ⟨a.val++b.val,by simp [a.property,b.property]⟩

theorem momentOutputAppend_at {n m : Nat} (a : MomentOutput n) (b : MomentOutput m)
    (i : Fin (n+m)) :
    momentOutputAt (momentOutputAppend a b) i =
      Fin.addCases (momentOutputAt a) (momentOutputAt b) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [momentOutputAt,momentOutputAppend,Array.getElem_append_left,
      show j.val < a.val.size by rw [a.property]; exact j.isLt]
  · simp [momentOutputAt,momentOutputAppend,Array.getElem_append_right,a.property]

def momentVectorAppend {n m : Nat} (a : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (n+m)) :=
  WithLp.toLp 2 (Fin.addCases a b)

theorem momentVectorAppend_distance {n m : Nat} (a x : EuclideanSpace ℝ (Fin n))
    (b y : EuclideanSpace ℝ (Fin m)) :
    ‖momentVectorAppend a b - momentVectorAppend x y‖^2 = ‖a-x‖^2 + ‖b-y‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_add,momentVectorAppend]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp

/-- Direct sum of ideal insertion and numerical energy certificates.
    Both blocks run on the same protected dataset, not on independent
    releases. No extra numerical operation is performed on the outputs. -/
def MomentDatasetProgram.append {D : Type} [Domain D] {domain : MomentDatasetDomain D}
    (a b : MomentDatasetProgram domain) : MomentDatasetProgram domain :=
  ⟨a.width+b.width,fun xs => momentOutputAppend (a.compute xs) (b.compute xs),
    a.radiusSq+b.radiusSq,a.errorSq+b.errorSq,
    add_nonneg a.radius_nonneg b.radius_nonneg,add_nonneg a.error_nonneg b.error_nonneg,by
    obtain ⟨fa,hsa,hea⟩ := a.cert
    obtain ⟨fb,hsb,heb⟩ := b.cert
    refine ⟨fun xs => momentVectorAppend (fa xs) (fb xs),?_,?_⟩
    · intro xs ys d hx hy hd
      rw [momentVectorAppend_distance,Rat.cast_add,mul_add]
      exact add_le_add (hsa xs ys d hx hy hd) (hsb xs ys d hx hy hd)
    · intro xs hx
      obtain ⟨qa,hqa,ha⟩ := hea xs hx
      obtain ⟨qb,hqb,hb⟩ := heb xs hx
      refine ⟨Fin.addCases qa qb,?_,?_⟩
      · intro i
        rw [momentOutputAppend_at]
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa using hqa j
        · simpa using hqb j
      · have hq : (WithLp.toLp 2 (fun i => ((Fin.addCases qa qb i : Rat) : ℝ)) :
            EuclideanSpace ℝ (Fin (a.width+b.width))) =
            momentVectorAppend (WithLp.toLp 2 (fun i => (qa i : ℝ)))
              (WithLp.toLp 2 (fun i => (qb i : ℝ))) := by
          ext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
            simp [momentVectorAppend]
        rw [hq,momentVectorAppend_distance,Rat.cast_add]
        exact add_le_add ha hb⟩

/-- Pull a certified workload back through a stable domain map without
    rounding any of its physical coordinates or composing privacy budgets. -/
def MomentDatasetProgram.pullback {D E : Type} [Domain D] [Domain E]
    {d : MomentDatasetDomain D} {e : MomentDatasetDomain E}
    (p : MomentDatasetProgram e)
    (f : List (Domain.Carrier D) → List (Domain.Carrier E))
    (valid : ∀ xs, Domain.member d xs → Domain.member e (f xs))
    (close : ∀ {xs ys k}, SymmetricClose xs ys k → SymmetricClose (f xs) (f ys) k) :
    MomentDatasetProgram d :=
  ⟨p.width,p.compute ∘ f,p.radiusSq,p.errorSq,p.radius_nonneg,p.error_nonneg,by
    obtain ⟨ideal,stable,numeric⟩ := p.cert
    exact ⟨ideal ∘ f,fun xs ys k hx hy h => stable (f xs) (f ys) k (valid xs hx) (valid ys hy) (close h),
      fun xs hx => numeric (f xs) (valid xs hx)⟩⟩

/-- One stability map and one uniform numerical allowance for the
    composed dataset program. Outward square-root candidates are checked. -/
def MomentDatasetProgram.toTransformationWithEval? {D : Type} [Domain D] {domain : MomentDatasetDomain D}
    (p : MomentDatasetProgram domain) :
    Option {t : Transformation (MomentDatasetDomain D) SymmetricDistance
      FloatArrayDomain (L2Distance Rat) // ∀ xs, t.eval xs = ⟨(p.compute xs).val⟩} :=
  let C := momentSqrtUpper p.radiusSq
  let E := momentSqrtUpper p.errorSq
  if h : 0 ≤ C ∧ p.radiusSq ≤ C^2 ∧ 0 ≤ E ∧ p.errorSq ≤ E^2 then
    some ⟨makeApproxMoments domain p.compute (fun d => (d : Rat)*C)
      (fun _ => mul_nonneg (Nat.cast_nonneg _) h.1) E h.2.2.1 (by
      obtain ⟨ideal,hstable,herr⟩ := p.cert
      refine ⟨ideal,?_,?_⟩
      · intro xs ys d hx hy hd
        have hC : 0 ≤ (C : ℝ) := by exact_mod_cast h.1
        have hs : (p.radiusSq : ℝ) ≤ (C : ℝ)^2 := by exact_mod_cast h.2.1
        rw [Rat.cast_mul,Rat.cast_natCast]
        apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        rw [mul_pow]
        exact (hstable xs ys d hx hy hd).trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
      · intro xs hx
        obtain ⟨q,hq,he⟩ := herr xs hx
        have hE : 0 ≤ (E : ℝ) := by exact_mod_cast h.2.2.1
        have hs : (p.errorSq : ℝ) ≤ (E : ℝ)^2 := by exact_mod_cast h.2.2.2
        exact ⟨q,hq,(sq_le_sq₀ (norm_nonneg _) hE).mp (he.trans hs)⟩), fun _ => rfl⟩
  else none

@[inline] def MomentDatasetProgram.toTransformation? {D : Type} [Domain D] {domain : MomentDatasetDomain D}
    (p : MomentDatasetProgram domain) :
    Option (Transformation (MomentDatasetDomain D) SymmetricDistance
      FloatArrayDomain (L2Distance Rat)) :=
  p.toTransformationWithEval?.map Subtype.val

end OpenDP
