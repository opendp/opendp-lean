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

private theorem momentProductIndices_append {I : Type} (fs gs : List (List I)) :
    momentProductIndices (fs++gs) =
      (momentProductIndices fs).flatMap (fun is => (momentProductIndices gs).map (is++·)) := by
  induction fs with
  | nil => simp [momentProductIndices]
  | cons f fs ih =>
    simp [momentProductIndices,ih,List.flatMap_assoc,List.map_flatMap,List.flatMap_map,
      List.map_map,Function.comp_def]

def gramTerm (scale : Float) (i j : MomentFieldIndex d)
    (preFields : List (MomentFieldIndex d) := []) : MomentTerm (MomentFieldIndex d) :=
  ⟨scale,preFields++[i,j]⟩

theorem gramTerm_exact (scale : Float) (i j : MomentFieldIndex d)
    (preFields : List (MomentFieldIndex d)) (x : MomentFieldIndex d → Rat) :
    (gramTerm scale i j preFields).exact x =
      (decodeFloat scale).getD 0 * (preFields.map x).prod * x i * x j := by
  simp only [MomentTerm.exact,gramTerm,List.foldl_append,momentFold_product,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  ring

private theorem gramFull_terms (d : MomentFieldDomain) (i : Fin d.fields.size)
    (scale : Float) (preFields : List (Fin d.fields.size)) :
    (⟨scale,preFields++[i,i]⟩ : MomentProductBlock d).terms =
      (momentProductIndices (preFields.map (momentFieldChoices d))).flatMap
        (fun ps => (momentFieldChoices d i).flatMap
          (fun j => (momentFieldChoices d i).map (fun k => gramTerm scale j k ps))) := by
  unfold MomentProductBlock.terms
  simp only [List.map_append,List.map_cons,List.map_nil,momentProductIndices_append,
    List.map_flatMap]
  generalize momentFieldChoices d i = is
  have h (js : List (MomentFieldIndex d)) :
      momentProductIndices [js] = js.map (fun j => [j]) := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      change [ [j] ] ++ momentProductIndices [js] = [j] :: js.map (fun k => [k])
      rw [ih]
      rfl
  have hpair : momentProductIndices [is,is] =
      is.flatMap (fun j => is.map (fun k => [j,k])) := by
    change is.flatMap (fun j => (momentProductIndices [is]).map (fun js => j::js)) = _
    rw [h]
    simp [List.map_map,Function.comp_def]
  rw [hpair]
  simp only [List.map_flatMap,List.map_map,Function.comp_def]
  rfl

def compactGramTerms (d : MomentFieldDomain) (i : Fin d.fields.size)
    (scale offScale : Float) (preFields : List (Fin d.fields.size)) :
    List (MomentTerm (MomentFieldIndex d)) :=
  (momentProductIndices (preFields.map (momentFieldChoices d))).flatMap fun ps =>
    triangularTerms (fun j => gramTerm scale j j ps) (fun j k => gramTerm offScale j k ps)
      (momentFieldChoices d i)

/-- One contraction proof applies to ordinary, weighted and partitioned
    Grams. Prefix factors are fixed within each triangular matrix. -/
theorem compactGram_energy_le (d : MomentFieldDomain) (i : Fin d.fields.size)
    (scale offScale : Float) (preFields : List (Fin d.fields.size))
    (hs : ((decodeFloat offScale).getD 0)^2 ≤ 2*((decodeFloat scale).getD 0)^2)
    (energy : MomentTerm (MomentFieldIndex d) → Rat)
    (f : List (MomentFieldIndex d) → MomentFieldIndex d → MomentFieldIndex d → Rat)
    (henergy : ∀ s ps j k, energy (gramTerm s j k ps) = ((decodeFloat s).getD 0)^2 * f ps j k)
    (hn : ∀ ps j k, 0 ≤ f ps j k) (hsym : ∀ ps j k, f ps j k = f ps k j) :
    ((compactGramTerms d i scale offScale preFields).map energy).sum ≤
      ((⟨scale,preFields++[i,i]⟩ : MomentProductBlock d).terms.map energy).sum := by
  rw [gramFull_terms]
  unfold compactGramTerms
  let is := momentFieldChoices d i
  have h (ps : List (MomentFieldIndex d)) :
      ((triangularTerms (fun j => gramTerm scale j j ps) (fun j k => gramTerm offScale j k ps)
        is).map energy).sum ≤
      ((is.flatMap (fun j => is.map (fun k => gramTerm scale j k ps))).map energy).sum := by
    rw [fullPairEnergy]
    apply triangularEnergy_le
    · intro j k
      rw [henergy,henergy,hsym ps j k]
    · intro j
      exact le_rfl
    · intro j k
      rw [henergy,henergy,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hs (hn ps j k)
  generalize momentProductIndices (preFields.map (momentFieldChoices d)) = pss
  induction pss with
  | nil => simp
  | cons ps pss ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append]
    exact add_le_add (h ps) ih

/-- Compact symmetric encoding on the last repeated factor. Prefix
    fields (for example partition membership or weight) are independent
    of the triangular coordinate selection. -/
def makeCompactGramEncoding? (d : MomentFieldDomain) (i : Fin d.fields.size)
    (scale offScale : Float) (preFields : List (Fin d.fields.size) := []) :
    Option (MomentProductEncoding d) :=
  if !(decodeFloat scale).isSome || !(decodeFloat offScale).isSome then none
  else if hs : ((decodeFloat offScale).getD 0)^2 ≤ 2*((decodeFloat scale).getD 0)^2 then
    let full : MomentProductBlock d := ⟨scale,preFields++[i,i]⟩
    let ts := compactGramTerms d i scale offScale preFields
    some ⟨full,ts,
      (fun x => by
        exact compactGram_energy_le d i scale offScale preFields hs
          (fun t => (t.exact x)^2) (fun ps j k => ((ps.map x).prod*x j*x k)^2)
          (fun s ps j k => by rw [gramTerm_exact]; ring)
          (fun _ _ _ => sq_nonneg _) (fun _ _ _ => by ring)),
      (fun x y => by
        exact compactGram_energy_le d i scale offScale preFields hs
          (fun t => (t.exact x-t.exact y)^2)
          (fun ps j k => ((ps.map x).prod*x j*x k-(ps.map y).prod*y j*y k)^2)
          (fun s ps j k => by simp only [gramTerm_exact]; ring)
          (fun _ _ _ => sq_nonneg _) (fun _ _ _ => by ring))⟩
  else none

def makeCompactGramBlock? (d : MomentFieldDomain) (i : Fin d.fields.size)
    (scale offScale : Float) : Option (CertifiedMomentBlock d) :=
  (makeCompactGramEncoding? d i scale offScale).map MomentProductEncoding.certify

theorem gramDiagonal_energy_le (d : MomentFieldDomain) (i : Fin d.fields.size)
    (scale : Float) (energy : MomentTerm (MomentFieldIndex d) → Rat)
    (he : ∀ t, 0 ≤ energy t) :
    (((momentFieldChoices d i).map (fun j => gramTerm scale j j)).map energy).sum ≤
      (((⟨scale,[i,i]⟩ : MomentProductBlock d).terms).map energy).sum := by
  have hfull := gramFull_terms d i scale []
  simp only [List.nil_append] at hfull
  rw [hfull]
  simp only [List.map_nil,momentProductIndices,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_map,Function.comp_def]
  rw [fullPairEnergy]
  apply List.sum_le_sum
  intro j hj
  apply List.single_le_sum
  · intro v hv
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv
    exact he _
  · exact List.mem_map_of_mem hj

/-- The diagonal is a projection of the existing symmetric product
    geometry. Its numerical program only evaluates diagonal terms. -/
def momentDiagonalGramEncoding (d : MomentFieldDomain) (i : Fin d.fields.size)
    (scale : Float) : MomentProductEncoding d :=
  ⟨⟨scale,[i,i]⟩,(momentFieldChoices d i).map (fun j => gramTerm scale j j),
    fun x => gramDiagonal_energy_le d i scale (fun t => (t.exact x)^2) (fun _ => sq_nonneg _),
    fun x y => gramDiagonal_energy_le d i scale
      (fun t => (t.exact x-t.exact y)^2) (fun _ => sq_nonneg _)⟩

end OpenDP
