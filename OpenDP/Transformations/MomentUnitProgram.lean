module

public import OpenDP.Transformations.MomentDatasetProgram
public import OpenDP.Transformations.MomentBlocks

@[expose] public section

namespace OpenDP

open scoped BigOperators
set_option warningAsError true

/-- Preserve the whole-unit energy and numerical budgets when composing
    with non-additive statistics. The symmetric metric counts two edits
    for a replacement, including on a fixed-size person domain. -/
def CertifiedUnitBlock.toDatasetProgram? {D : Type} [Domain D]
    (d : MomentDatasetDomain D) (b : CertifiedUnitBlock d.vector.elementDomain) :
    Option (MomentDatasetProgram d) :=
  let k := b.coordinates.length
  let indexed := b.indexed
  let n := d.maxRows
  let budget (i : Fin k) := (indexed.val i).bounds
  let eval (x : Domain.Carrier D) (i : Fin k) := (indexed.val i).eval x
  let ideal (x : Domain.Carrier D) (i : Fin k) := (indexed.val i).ideal x
  let E2 := (List.ofFn fun i => (momentPairwiseError n (budget i))^2).sum
  let compute : {f : List (Domain.Carrier D) → Array Float //
      ∀ xs, f xs = nativeMoments eval xs} :=
    ⟨b.compute.val,fun xs => by unfold eval; rw [indexed.property]; exact b.compute.property xs⟩
  if h : 0 ≤ b.sqBound ∧ 0 ≤ E2 ∧ (∀ i, 0 ≤ (budget i).rounded) ∧
      (∀ i, 0 ≤ (budget i).error) ∧ momentPairwiseFactor n ≤ 1 ∧
      (∀ i, momentPairwiseRange n (budget i) ≤ momentMaxFinite) then
    some ⟨k,(fun xs => ⟨compute.val xs,by rw [compute.property]; simp [nativeMoments]⟩),
      b.sqBound,E2,h.1,h.2.1,by
      let f (x : Domain.Carrier D) : EuclideanSpace ℝ (Fin k) :=
        WithLp.toLp 2 (fun i => (ideal x i : ℝ))
      let C := Real.sqrt (b.sqBound : ℝ)
      let E := Real.sqrt (E2 : ℝ)
      have hsC : C^2 = (b.sqBound : ℝ) := Real.sq_sqrt (by exact_mod_cast h.1)
      have hsE : E^2 = (E2 : ℝ) := Real.sq_sqrt (by exact_mod_cast h.2.1)
      refine ⟨fun xs => (xs.map f).sum,?_,?_⟩
      · intro xs ys dist hx hy hd
        have hrow (x : Domain.Carrier D) (hx : Domain.member d.vector.elementDomain x) :
            ‖f x‖ ≤ C := by
          apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
          rw [hsC,EuclideanSpace.real_norm_sq_eq]
          have hb := b.energy_le x hx
          rw [← b.coordinate_sum, List.sum_ofFn] at hb
          have hc (i : Fin k) : ideal x i = (b.coordinate i).ideal x := by
            unfold ideal
            rw [indexed.property]
          change (∑ i, (ideal x i : ℝ)^2) ≤ _
          simp only [hc]
          exact_mod_cast hb
        have hb := boundedVectorSum f C (Real.sqrt_nonneg _) xs ys dist
          (fun x hx' => hrow x (hx.1.2 x hx')) (fun y hy' => hrow y (hy.1.2 y hy')) hd
        simpa only [mul_pow,hsC] using pow_le_pow_left₀ (norm_nonneg _) hb 2
      · intro xs hx
        -- The sum kernel has the same numerical certificate regardless
        -- of the adjacency, and its ideal is exactly the sum of units.
        obtain ⟨q,hq,he⟩ := boundedMoments_decodedError d.vector.elementDomain n eval ideal budget
          (fun x hx i => (indexed.val i).sound x hx) E (Real.sqrt_nonneg _)
          h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
          (by rw [hsE]) compute xs hx.2 hx.1.2
        exact ⟨q,hq,by simpa only [hsE] using pow_le_pow_left₀ (norm_nonneg _) he 2⟩⟩
  else none

theorem CertifiedUnitBlock.toDatasetProgram_compute {D : Type} [Domain D]
    {d : MomentDatasetDomain D} {b : CertifiedUnitBlock d.vector.elementDomain}
    {p : MomentDatasetProgram d} (h : b.toDatasetProgram? d = some p) (xs : List (Domain.Carrier D)) :
    (p.compute xs).val = (b.run xs).toArray := by
  dsimp only [CertifiedUnitBlock.toDatasetProgram?] at h
  split at h
  · cases h
    rfl
  · contradiction

set_option maxHeartbeats 800000 in
/-- Changing direct request order is an isometry of the encoded space.
    The forward permutation is public and executable; its inverse is
    needed only by the proof. -/
def MomentDatasetProgram.reorder? {D : Type} [Domain D] {d : MomentDatasetDomain D}
    (p : MomentDatasetProgram d) (ids : Array Nat) : Option (MomentDatasetProgram d) :=
  if h : ids.size = p.width then
    let ix (i : Fin p.width) := ids[i.val]'(by rw [h]; exact i.isLt)
    if hb : ∀ i, ix i < p.width then
      let f (i : Fin p.width) : Fin p.width := ⟨ix i,hb i⟩
      let inverse := (List.finRange p.width).foldl (fun a i => a.set! (f i).val i.val)
        (Array.replicate p.width 0)
      if hf : ∀ i, inverse[(f i).val]? = some i.val then
        let compute (xs : List (Domain.Carrier D)) : MomentOutput p.width :=
          ⟨Array.ofFn (fun i => momentOutputAt (p.compute xs) (f i)),by simp⟩
        some ⟨p.width,compute,p.radiusSq,p.errorSq,p.radius_nonneg,p.error_nonneg,by
          let perm (v : EuclideanSpace ℝ (Fin p.width)) : EuclideanSpace ℝ (Fin p.width) :=
            WithLp.toLp 2 (fun i => v (f i))
          have hnorm (a b : EuclideanSpace ℝ (Fin p.width)) :
              ‖perm a - perm b‖^2 = ‖a-b‖^2 := by
            have hinj : Function.Injective f := by
              intro i j h
              apply Fin.ext
              have hi := hf i
              rw [h,hf j] at hi
              exact (Option.some.inj hi).symm
            let e := Equiv.ofBijective f hinj.bijective_of_finite
            rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
            exact e.sum_comp (fun i => ((a-b) i)^2)
          obtain ⟨ideal,hstable,herr⟩ := p.cert
          refine ⟨fun xs => perm (ideal xs),fun xs ys q hx hy hd => by
            rw [hnorm]; exact hstable xs ys q hx hy hd,?_⟩
          intro xs hx
          obtain ⟨q,hq,he⟩ := herr xs hx
          refine ⟨q ∘ f,fun i => ?_,?_⟩
          · simpa [compute,momentOutputAt,Function.comp_def] using hq (f i)
          · change ‖perm (WithLp.toLp 2 (fun i => (q i : ℝ))) - perm (ideal xs)‖^2 ≤ _
            rw [hnorm]
            exact he⟩
      else none
    else none
  else none

end OpenDP
