module

public import OpenDP.Transformations.MomentBlocks

@[expose] public section

namespace OpenDP

set_option warningAsError true

open scoped BigOperators

/-- A coupled encoding on the positive two-mode trace simplex.
    Unlike an ordinary operator norm estimate, the sum of the modes
    uses the same trace budget as each mode. -/
theorem momentCoupledScalar_energy_le (w b C s t : Rat)
    (hw : 0 ≤ w) (hb : 0 ≤ b) (hC : 0 ≤ C) (htrace : w+b ≤ C)
    (hscale : s^2+t^2 ≤ 1) :
    ((w+b)*s)^2+((w-b)*t)^2 ≤ C^2 := by
  have hd : (w-b)^2 ≤ (w+b)^2 := by nlinarith only [mul_nonneg hw hb]
  calc
    _ ≤ (s^2+t^2)*(w+b)^2 := by
      have h := mul_le_mul_of_nonneg_left hd (sq_nonneg t)
      nlinarith only [h]
    _ ≤ (w+b)^2 := by
      simpa using mul_le_mul_of_nonneg_right hscale (sq_nonneg (w+b))
    _ ≤ C^2 := (sq_le_sq₀ (add_nonneg hw hb) hC).mpr htrace

/-- The inverse uses the actual rational encodings, not their nominal
    square-root values. The three views share the same two noises. -/
theorem momentCoupledScalar_reconstruct (w b s t : Rat) (hs : s ≠ 0) (ht : t ≠ 0) :
    let e₀ := (w+b)*s
    let e₁ := (w-b)*t
    (e₀/(2*s)+e₁/(2*t) = w) ∧
      (e₀/(2*s)-e₁/(2*t) = b) ∧ e₀/s = w+b := by
  dsimp only
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · field_simp

def momentCoupledScalarEncode (s t : Float) (z : Float × Float) (i : Fin 2) : Float :=
  (if i = 0 then z.1+z.2 else z.1-z.2) * (if i = 0 then s else t)

/-- Compile a sum/difference encoding using a certified shared computation
    of the two modes. The trace bound concerns ideal, not rounded, values;
    the separate replacement bound is conservative and two-sided. -/
def certifyCoupledScalarBlockWithRun? {D : Type} [Domain D] {d : D}
    (within between : CertifiedUnitCoordinate d)
    (hw : within.bounds.Valid) (hb : between.bounds.Valid)
    (pair : Domain.Carrier D → Float × Float)
    (hpair : ∀ xs, pair xs = (within.eval xs,between.eval xs))
    (C : Rat) (hC : 0 ≤ C)
    (htrace : ∀ xs, Domain.member d xs →
      0 ≤ within.ideal xs ∧ 0 ≤ between.ideal xs ∧ within.ideal xs+between.ideal xs ≤ C)
    (s t : Float) : Option {b : CertifiedUnitBlock d // ∀ xs,
      b.run xs = (nativeMoments (momentCoupledScalarEncode s t) (xs.map pair)).toList} := do
  let a ← decodeFloat s
  let b ← decodeFloat t
  if hs : 0 < a ∧ 0 < b ∧ a^2+b^2 ≤ 1 then
    if hdecode : decodeFloat s = some a ∧ decodeFloat t = some b then
      match hsum : within.bounds.add? between.bounds with
      | none => none
      | some budget => do
        let coeff (i : Fin 2) := if i = 0 then s else t
        let scale (i : Fin 2) := if i = 0 then a else b
        let value (z : Float × Float) (i : Fin 2) :=
          if i = 0 then z.1+z.2 else z.1-z.2
        let base (xs : Domain.Carrier D) (i : Fin 2) :=
          if i = 0 then within.ideal xs+between.ideal xs else within.ideal xs-between.ideal xs
        let ideal (xs : Domain.Carrier D) (i : Fin 2) := base xs i*scale i
        let encode := momentCoupledScalarEncode s t
        let bound? (i : Fin 2) := budget.step (scale i)
        if hbounds : ∀ i, (bound? i).isSome = true then
          let bd (i : Fin 2) := (bound? i).getD ⟨0,0,0⟩
          have hbd (i : Fin 2) : budget.step (scale i) = some (bd i) := by
            have h := hbounds i
            cases he : bound? i <;> simp_all [bd,bound?]
          have hsound (xs : Domain.Carrier D) (hx : Domain.member d xs) (i : Fin 2) :
              |ideal xs i| ≤ (bd i).ideal ∧
                ∃ q : Rat, decodeFloat (encode (pair xs) i) = some q ∧
                  |q| ≤ (bd i).rounded ∧ |q-ideal xs i| ≤ (bd i).error := by
            obtain ⟨hm,r,hr,hmr,her⟩ := within.sound xs hx
            obtain ⟨hn,v,hv,hmv,hev⟩ := between.sound xs hx
            have hbase : budget.Valid ∧ |base xs i| ≤ budget.ideal ∧
                ∃ q : Rat, decodeFloat (value (pair xs) i) = some q ∧
                  |q| ≤ budget.rounded ∧ |q-base xs i| ≤ budget.error := by
              by_cases hi : i = 0
              · simpa only [hi,base,value,ite_true,hpair] using
                  within.bounds.add_sound between.bounds budget hw hb hsum
                    (within.eval xs) (between.eval xs) _ _ r v hr hv hm hn hmr hmv her hev
              · simpa only [hi,base,value,ite_false,hpair] using
                  within.bounds.sub_sound between.bounds budget hw hb hsum
                    (within.eval xs) (between.eval xs) _ _ r v hr hv hm hn hmr hmv her hev
            obtain ⟨hvalid,hmag,q,hq,hqm,hqe⟩ := hbase
            have hscale : decodeFloat (coeff i) = some (scale i) ∧ 0 ≤ scale i := by
              by_cases hi : i = 0
              · simpa only [coeff,scale,hi,ite_true] using And.intro hdecode.1 hs.1.le
              · simpa only [coeff,scale,hi,ite_false] using And.intro hdecode.2 hs.2.1.le
            exact (budget.step_sound (bd i) (scale i) hscale.2 hvalid (hbd i)
              (value (pair xs) i) (coeff i) (base xs i) q (scale i) hq hscale.1
              hmag hqm hqe (by rw [abs_of_nonneg hscale.2])).2
          have hnorm (xs : Domain.Carrier D) (hx : Domain.member d xs) :
              (List.ofFn (fun i : Fin 2 => (ideal xs i)^2)).sum ≤ C^2 := by
            obtain ⟨hW,hB,hT⟩ := htrace xs hx
            rw [List.sum_ofFn,Fin.sum_univ_two]
            simpa [ideal,base,scale] using momentCoupledScalar_energy_le
              (within.ideal xs) (between.ideal xs) C a b hW hB hC hT hs.2.2
          have hdiam (xs ys : Domain.Carrier D) (hx : Domain.member d xs)
              (hy : Domain.member d ys) :
              (List.ofFn (fun i : Fin 2 => (ideal xs i-ideal ys i)^2)).sum ≤ 4*C^2 := by
            have h₁ := hnorm xs hx
            have h₂ := hnorm ys hy
            simp only [List.sum_ofFn,Fin.sum_univ_two] at h₁ h₂ ⊢
            nlinarith only [h₁,h₂,sq_nonneg (ideal xs 0+ideal ys 0),
              sq_nonneg (ideal xs 1+ideal ys 1)]
          let compute (xs : List (Domain.Carrier D)) := nativeMoments encode (xs.map pair)
          have hcompute (xs : List (Domain.Carrier D)) :
              compute xs = nativeMoments (fun x i => encode (pair x) i) xs := by
            exact nativeMoments_map encode pair xs
          return ⟨CertifiedUnitBlock.ofFn
            (fun i => ⟨fun xs => encode (pair xs) i,fun xs => ideal xs i,bd i,
              fun xs hx => hsound xs hx i⟩) (C^2) (4*C^2) hnorm hdiam compute hcompute,
            fun _ => rfl⟩
        else none
    else none
  else none

def certifyCoupledScalarBlock? {D : Type} [Domain D] {d : D}
    (within between : CertifiedUnitCoordinate d)
    (hw : within.bounds.Valid) (hb : between.bounds.Valid)
    (pair : Domain.Carrier D → Float × Float)
    (hpair : ∀ xs, pair xs = (within.eval xs,between.eval xs))
    (C : Rat) (hC : 0 ≤ C)
    (htrace : ∀ xs, Domain.member d xs →
      0 ≤ within.ideal xs ∧ 0 ≤ between.ideal xs ∧ within.ideal xs+between.ideal xs ≤ C)
    (s t : Float) : Option (CertifiedUnitBlock d) :=
  (certifyCoupledScalarBlockWithRun? within between hw hb pair hpair C hC htrace s t).map Subtype.val

end OpenDP
