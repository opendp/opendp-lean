module

public import OpenDP.Transformations.MomentBlocks

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- One representative per unordered pair, retaining the diagonal. -/
def triangularTerms {I T : Type} (diag : I → T) (off : I → I → List T) :
    List I → List T
  | [] => []
  | i :: is => diag i :: (is.flatMap (off i) ++ triangularTerms diag off is)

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
theorem triangularEnergy_le {I T : Type} (diag : I → T) (off : I → I → List T)
    (energy : T → Rat) (f : I → I → Rat) (is : List I)
    (hsym : ∀ i j, f i j = f j i)
    (hd : ∀ i, energy (diag i) ≤ f i i)
    (ho : ∀ i j, ((off i j).map energy).sum ≤ 2*f i j) :
    ((triangularTerms diag off is).map energy).sum ≤
      (is.map (fun i => (is.map (f i)).sum)).sum := by
  induction is with
  | nil => simp [triangularTerms]
  | cons i is ih =>
    have hrow (js : List I) :
        ((js.flatMap (off i)).map energy).sum ≤ 2*(js.map (f i)).sum := by
      induction js with
      | nil => simp
      | cons j js ih =>
        simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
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

/-- Cartesian product construction commutes with concatenation of the
    public factor axes. -/
private theorem productIndices_append {I : Type} (as bs : List (List I)) :
    momentProductIndices (as++bs) =
      (momentProductIndices as).flatMap (fun pre => (momentProductIndices bs).map (pre++·)) := by
  induction as with
  | nil => simp [momentProductIndices]
  | cons is as ih =>
    change is.flatMap (fun i => (momentProductIndices (as++bs)).map (i::·)) = _
    rw [ih]
    simp only [momentProductIndices,List.flatMap_assoc,List.map_flatMap,List.flatMap_map,
      List.map_map,Function.comp_def,List.cons_append]

private theorem productIndices_single {I : Type} (is : List I) :
    momentProductIndices [is] = is.map (fun i => [i]) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change [[i]] ++ momentProductIndices [is] = [i] :: is.map (fun j => [j])
    rw [ih]
    rfl

def gramTerm (scale : Float) (pre : List (MomentFieldIndex d))
    (i j : MomentFieldIndex d) : MomentTerm (MomentFieldIndex d) :=
  ⟨scale,pre++[i,j]⟩

theorem gramTerm_exact (scale : Float) (pre : List (MomentFieldIndex d))
    (i j : MomentFieldIndex d) (x : MomentFieldIndex d → Rat) :
    (gramTerm scale pre i j).exact x =
      (decodeFloat scale).getD 0 * (pre.map x).prod * x i * x j := by
  rw [MomentTerm.exact,gramTerm,momentFold_product,List.map_append,List.prod_append]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  ring

private def gramPrefixes (d : MomentFieldDomain) (prefix : List (Fin d.fields.size)) :
    List (List (MomentFieldIndex d)) :=
  momentProductIndices (prefix.map (momentFieldChoices d))

private def gramOffTerms (diagonalOnly : Bool) (offScale : Float)
    (pre : List (MomentFieldIndex d)) (i j : MomentFieldIndex d) :
    List (MomentTerm (MomentFieldIndex d)) :=
  if diagonalOnly then [] else [gramTerm offScale pre i j]

private def compactGramTerms (d : MomentFieldDomain) (i : Fin d.fields.size)
    (prefix : List (Fin d.fields.size)) (scale offScale : Float) (diagonalOnly : Bool) :
    List (MomentTerm (MomentFieldIndex d)) :=
  (gramPrefixes d prefix).flatMap fun pre =>
    triangularTerms (fun j => gramTerm scale pre j j)
      (gramOffTerms diagonalOnly offScale pre) (momentFieldChoices d i)

private theorem gramFull_terms (d : MomentFieldDomain) (i : Fin d.fields.size)
    (prefix : List (Fin d.fields.size)) (scale : Float) :
    (⟨scale,prefix++[i,i]⟩ : MomentProductBlock d).terms =
      (gramPrefixes d prefix).flatMap (fun pre =>
        (momentFieldChoices d i).flatMap
          (fun j => (momentFieldChoices d i).map (gramTerm scale pre j))) := by
  change ((momentProductIndices ((prefix++[i,i]).map (momentFieldChoices d))).map
    (fun js => (⟨scale,js⟩ : MomentTerm (MomentFieldIndex d)))) = _
  rw [List.map_append,productIndices_append,List.map_flatMap]
  simp only [List.map_cons,List.map_nil]
  change ((gramPrefixes d prefix).flatMap (fun pre =>
    ((momentProductIndices [momentFieldChoices d i,momentFieldChoices d i]).map
      (pre++·)).map (fun js => (⟨scale,js⟩ : MomentTerm (MomentFieldIndex d))))) = _
  have h (is : List (MomentFieldIndex d)) :
      momentProductIndices [is,is] = is.flatMap (fun j => is.map (fun k => [j,k])) := by
    change is.flatMap (fun j => (momentProductIndices [is]).map (j::·)) = _
    rw [productIndices_single]
    simp only [List.map_map,Function.comp_def]
  rw [h]
  simp only [List.map_flatMap,List.map_map,Function.comp_def,gramTerm]

/-- One contraction proof applies to both norm and replacement energy,
    including arbitrary prefix fields and diagonal-only output. -/
theorem compactGram_energy_le (d : MomentFieldDomain) (i : Fin d.fields.size)
    (prefix : List (Fin d.fields.size)) (scale offScale : Float) (diagonalOnly : Bool)
    (hs : ((decodeFloat offScale).getD 0)^2 ≤ 2*((decodeFloat scale).getD 0)^2)
    (energy : MomentTerm (MomentFieldIndex d) → Rat)
    (f : List (MomentFieldIndex d) → MomentFieldIndex d → MomentFieldIndex d → Rat)
    (henergy : ∀ s pre j k, energy (gramTerm s pre j k) =
      ((decodeFloat s).getD 0)^2 * f pre j k)
    (hn : ∀ pre j k, 0 ≤ f pre j k) (hsym : ∀ pre j k, f pre j k = f pre k j) :
    ((compactGramTerms d i prefix scale offScale diagonalOnly).map energy).sum ≤
      ((⟨scale,prefix++[i,i]⟩ : MomentProductBlock d).terms.map energy).sum := by
  rw [gramFull_terms]
  unfold compactGramTerms
  have hpre (pre : List (MomentFieldIndex d)) :
      ((triangularTerms (fun j => gramTerm scale pre j j)
        (gramOffTerms diagonalOnly offScale pre) (momentFieldChoices d i)).map energy).sum ≤
      (((momentFieldChoices d i).flatMap
        (fun j => (momentFieldChoices d i).map (gramTerm scale pre j))).map energy).sum := by
    rw [fullPairEnergy]
    apply triangularEnergy_le
    · intro j k
      rw [henergy,henergy,hsym pre j k]
    · intro j
      exact le_rfl
    · intro j k
      unfold gramOffTerms
      split
      · simp only [List.map_nil,List.sum_nil,henergy]
        positivity
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,henergy]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hs (hn pre j k)
  have h (ps : List (List (MomentFieldIndex d))) :
      ((ps.flatMap (fun pre => triangularTerms (fun j => gramTerm scale pre j j)
        (gramOffTerms diagonalOnly offScale pre) (momentFieldChoices d i))).map energy).sum ≤
      ((ps.flatMap (fun pre => (momentFieldChoices d i).flatMap
        (fun j => (momentFieldChoices d i).map (gramTerm scale pre j)))).map energy).sum := by
    induction ps with
    | nil => simp
    | cons pre ps ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append]
      exact add_le_add (hpre pre) ih
  exact h _

/-- Compact or diagonal Gram blocks can include arbitrary public prefix
    factors, such as a nonnegative weight or a partition membership. -/
def makeGramBlock? (d : MomentFieldDomain) (i : Fin d.fields.size)
    (prefix : List (Fin d.fields.size)) (scale offScale : Float) (diagonalOnly : Bool) :
    Option (CertifiedMomentBlock d) :=
  if !(decodeFloat scale).isSome || !(decodeFloat offScale).isSome then none
  else if hs : ((decodeFloat offScale).getD 0)^2 ≤ 2*((decodeFloat scale).getD 0)^2 then
    let full : MomentProductBlock d := ⟨scale,prefix++[i,i]⟩
    let ts := compactGramTerms d i prefix scale offScale diagonalOnly
    some ⟨ts,full.sqBound,full.replacementSqBound,
      (fun xs hx => by
        let x (j : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d xs j)).getD 0
        have h := compactGram_energy_le d i prefix scale offScale diagonalOnly hs
          (fun t => (t.exact x)^2) (fun pre j k => ((pre.map x).prod*x j*x k)^2)
          (fun s pre j k => by rw [gramTerm_exact]; ring)
          (fun _ _ _ => sq_nonneg _) (fun _ _ _ => by ring)
        exact h.trans (full.energy_le xs hx)),
      (fun xs ys hx hy => by
        let x (j : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d xs j)).getD 0
        let y (j : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d ys j)).getD 0
        have h := compactGram_energy_le d i prefix scale offScale diagonalOnly hs
          (fun t => (t.exact x-t.exact y)^2)
          (fun pre j k => ((pre.map x).prod*x j*x k-(pre.map y).prod*y j*y k)^2)
          (fun s pre j k => by simp only [gramTerm_exact]; ring)
          (fun _ _ _ => sq_nonneg _) (fun _ _ _ => by ring)
        exact h.trans (full.replacement_energy_le xs ys hx hy))⟩
  else none

def makeCompactGramBlock? (d : MomentFieldDomain) (i : Fin d.fields.size)
    (scale offScale : Float) (prefix : List (Fin d.fields.size) := []) :
    Option (CertifiedMomentBlock d) :=
  makeGramBlock? d i prefix scale offScale false

def makeDiagonalGramBlock? (d : MomentFieldDomain) (i : Fin d.fields.size)
    (scale : Float) (prefix : List (Fin d.fields.size) := []) :
    Option (CertifiedMomentBlock d) :=
  makeGramBlock? d i prefix scale 0 true

end OpenDP
