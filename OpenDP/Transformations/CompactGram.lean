module

public import OpenDP.Transformations.MomentBlocks

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- One representative per unordered pair, retaining the diagonal. -/
def triangularTerms {I T : Type} (diag : I → T) (off : I → I → T) :
    List I → List T
  | [] => []
  | i :: is => diag i :: (is.map (off i) ++ triangularTerms diag off is)

private theorem sum_rows_cons {I : Type} (f : I → I → Rat) (rows cols : List I) (j : I) :
    (rows.map (fun i => ((j::cols).map (f i)).sum)).sum =
      (rows.map (fun i => f i j)).sum +
      (rows.map (fun i => (cols.map (f i)).sum)).sum := by
  induction rows with
  | nil => simp
  | cons i rows ih =>
    simp only [List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

/-- A triangular encoding is contractive relative to a symmetric full
    matrix when diagonal energy is unchanged and off-diagonal energy
    is at most twice the corresponding full-matrix coordinate. -/
theorem triangularEnergy_le {I T : Type} (diag : I → T) (off : I → I → T)
    (energy : T → Rat) (f : I → I → Rat) (is : List I)
    (hsym : ∀ i j, f i j = f j i)
    (hd : ∀ i, energy (diag i) ≤ f i i)
    (ho : ∀ i j, energy (off i j) ≤ 2*f i j) :
    ((triangularTerms diag off is).map energy).sum ≤
      (is.map (fun i => (is.map (f i)).sum)).sum := by
  induction is with
  | nil => simp [triangularTerms]
  | cons i is ih =>
    have hrow (js : List I) :
        ((js.map (off i)).map energy).sum ≤ 2*(js.map (f i)).sum := by
      induction js with
      | nil => simp
      | cons j js ih =>
        simp only [List.map_cons,List.sum_cons]
        linarith [ho i j]
    have hcol : (is.map (fun j => f j i)).sum = (is.map (f i)).sum := by
      congr 1
      apply List.map_congr_left
      intro j _
      exact hsym j i
    have hfull : ((i::is).map (fun j => ((i::is).map (f j)).sum)).sum =
        f i i + 2*(is.map (f i)).sum +
          (is.map (fun j => (is.map (f j)).sum)).sum := by
      rw [List.map_cons,List.sum_cons,sum_rows_cons,hcol]
      simp only [List.map_cons,List.sum_cons]
      ring
    rw [hfull]
    simp only [triangularTerms,List.map_cons,List.sum_cons,List.map_append,List.sum_append]
    linarith [hd i,hrow is]

private theorem fullPairEnergy {I T : Type} (terms : I → I → T)
    (energy : T → Rat) (is js : List I) :
    ((is.flatMap (fun i => js.map (terms i))).map energy).sum =
      (is.map (fun i => (js.map (fun j => energy (terms i j))).sum)).sum := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih,
      List.map_map,Function.comp_def]

def gramTerm (scale : Float) (i j : MomentFieldIndex d) : MomentTerm (MomentFieldIndex d) :=
  ⟨scale,[i,j]⟩

theorem gramTerm_exact (scale : Float) (i j : MomentFieldIndex d)
    (x : MomentFieldIndex d → Rat) :
    (gramTerm scale i j).exact x = (decodeFloat scale).getD 0 * x i * x j := rfl

private theorem gramFull_terms (d : MomentFieldDomain) (i : Fin d.fields.size) (scale : Float) :
    (⟨scale,[i,i]⟩ : MomentProductBlock d).terms =
      (momentFieldChoices d i).flatMap
        (fun j => (momentFieldChoices d i).map (gramTerm scale j)) := by
  change ((momentProductIndices [momentFieldChoices d i,momentFieldChoices d i]).map
    (fun js => (⟨scale,js⟩ : MomentTerm (MomentFieldIndex d)))) = _
  generalize momentFieldChoices d i = is
  have h (js : List (MomentFieldIndex d)) :
      momentProductIndices [js] = js.map (fun j => [j]) := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      change [ [j] ] ++ momentProductIndices [js] = [j] :: js.map (fun k => [k])
      rw [ih]
      rfl
  change ((is.flatMap (fun j => (momentProductIndices [is]).map (fun js => j::js))).map
    (fun js => (⟨scale,js⟩ : MomentTerm (MomentFieldIndex d)))) = _
  rw [h,List.map_flatMap]
  simp only [List.map_map,Function.comp_def,gramTerm]

/-- One contraction proof applies to both the norm and replacement energy.
    The energy is homogeneous in the public coefficient. -/
theorem compactGram_energy_le (d : MomentFieldDomain) (i : Fin d.fields.size)
    (scale offScale : Float)
    (hs : ((decodeFloat offScale).getD 0)^2 ≤ 2*((decodeFloat scale).getD 0)^2)
    (energy : MomentTerm (MomentFieldIndex d) → Rat)
    (f : MomentFieldIndex d → MomentFieldIndex d → Rat)
    (henergy : ∀ s j k, energy (gramTerm s j k) = ((decodeFloat s).getD 0)^2 * f j k)
    (hn : ∀ j k, 0 ≤ f j k) (hsym : ∀ j k, f j k = f k j) :
    ((triangularTerms (fun j => gramTerm scale j j) (gramTerm offScale)
      (momentFieldChoices d i)).map energy).sum ≤
      ((⟨scale,[i,i]⟩ : MomentProductBlock d).terms.map energy).sum := by
  rw [gramFull_terms,fullPairEnergy]
  apply triangularEnergy_le
  · intro j k
    rw [henergy,henergy,hsym j k]
  · intro j
    exact le_rfl
  · intro j k
    rw [henergy,henergy,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (hn j k)

/-- A compact Gram block, using the original ideal Frobenius and
    replacement budgets. The caller supplies public binary64 diagonal
    and off-diagonal coefficients, with the latter typically rounded
    downward from sqrt(2) times the former. -/
def makeCompactGramBlock? (d : MomentFieldDomain) (i : Fin d.fields.size)
    (scale offScale : Float) : Option (CertifiedMomentBlock d) :=
  if !(decodeFloat scale).isSome || !(decodeFloat offScale).isSome then none
  else if hs : ((decodeFloat offScale).getD 0)^2 ≤ 2*((decodeFloat scale).getD 0)^2 then
    let full : MomentProductBlock d := ⟨scale,[i,i]⟩
    let ts := triangularTerms (fun j => gramTerm scale j j) (gramTerm offScale)
      (momentFieldChoices d i)
    some ⟨ts,full.sqBound,full.replacementSqBound,
      (fun xs hx => by
        let x (j : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d xs j)).getD 0
        have h := compactGram_energy_le d i scale offScale hs
          (fun t => (t.exact x)^2) (fun j k => (x j*x k)^2)
          (fun s j k => by rw [gramTerm_exact]; ring)
          (fun _ _ => sq_nonneg _) (fun _ _ => by ring)
        exact h.trans (full.energy_le xs hx)),
      (fun xs ys hx hy => by
        let x (j : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d xs j)).getD 0
        let y (j : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d ys j)).getD 0
        have h := compactGram_energy_le d i scale offScale hs
          (fun t => (t.exact x-t.exact y)^2) (fun j k => (x j*x k-y j*y k)^2)
          (fun s j k => by simp only [gramTerm_exact]; ring)
          (fun _ _ => sq_nonneg _) (fun _ _ => by ring)
        exact h.trans (full.replacement_energy_le xs ys hx hy))⟩
  else none

end OpenDP
