module

public import OpenDP.Transformations.MomentBlocks

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- One diagonal and one coordinate per unordered off-diagonal pair.
    The choice of scale belongs to the public encoding, not to the data. -/
def compactGramTerms {I : Type} (scale off : Float) : List I → List (MomentTerm I)
  | [] => []
  | i :: is => ⟨scale,[i,i]⟩ ::
      (is.map (fun j => ⟨off,[i,j]⟩) ++ compactGramTerms scale off is)

private theorem sum_map_add_rat {I : Type} (xs : List I) (f g : I → Rat) :
    (xs.map (fun i => f i + g i)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

private theorem fullGramEnergy_eq {I : Type} (is js : List I) (scale : Float)
    (energy : MomentTerm I → Rat) :
    ((is.flatMap fun i => js.map (fun j => ⟨scale,[i,j]⟩)).map energy).sum =
      (is.map fun i => (js.map (fun j => energy ⟨scale,[i,j]⟩)).sum).sum := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.flatMap_cons,List.map_append,List.map_cons,List.sum_append,
      List.sum_cons,ih,List.map_map,Function.comp_def]

/-- The packed triangular energy is bounded by the full matrix energy
    whenever an off-diagonal coordinate costs at most its two counterparts. -/
theorem compactGramEnergy_le {I : Type} (is : List I) (scale off : Float)
    (energy : MomentTerm I → Rat)
    (hoff : ∀ i j, energy ⟨off,[i,j]⟩ ≤
      energy ⟨scale,[i,j]⟩ + energy ⟨scale,[j,i]⟩) :
    ((compactGramTerms scale off is).map energy).sum ≤
      ((is.flatMap fun i => is.map (fun j => ⟨scale,[i,j]⟩)).map energy).sum := by
  rw [fullGramEnergy_eq]
  let f (i j : I) := energy ⟨scale,[i,j]⟩
  change ((compactGramTerms scale off is).map energy).sum ≤
    (is.map fun i => (is.map (f i)).sum).sum
  induction is with
  | nil => simp [compactGramTerms]
  | cons i is ih =>
    have h := List.sum_le_sum (l := is)
      (f := fun j => energy ⟨off,[i,j]⟩)
      (g := fun j => f i j + f j i) (fun j _ => hoff i j)
    rw [sum_map_add_rat] at h
    have hrest : (is.map fun j => ((i::is).map (f j)).sum).sum =
        (is.map fun j => f j i).sum + (is.map fun j => (is.map (f j)).sum).sum := by
      change (is.map fun j => f j i + (is.map (f j)).sum).sum = _
      exact sum_map_add_rat _ _ _
    simp only [compactGramTerms,List.map_cons,List.map_append,List.sum_cons,
      List.sum_append,List.map_map,Function.comp_def]
    change f i i + ((is.map fun j => energy ⟨off,[i,j]⟩).sum +
      ((compactGramTerms scale off is).map energy).sum) ≤
      f i i + (is.map (f i)).sum + (is.map fun j => ((i::is).map (f j)).sum).sum
    rw [hrest]
    linarith

private theorem momentPairs_eq {I : Type} (is js : List I) (scale : Float) :
    (momentProductIndices [is,js]).map (fun fs => (⟨scale,fs⟩ : MomentTerm I)) =
      is.flatMap (fun i => js.map (fun j => ⟨scale,[i,j]⟩)) := by
  have single (xs : List I) : momentProductIndices [xs] = xs.map (fun j => [j]) := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      simp [momentProductIndices] at ih ⊢
      exact ih
  change (is.flatMap fun i => (momentProductIndices [js]).map (fun fs => i::fs)).map
    (fun fs => (⟨scale,fs⟩ : MomentTerm I)) = _
  rw [single,List.map_flatMap]
  simp only [List.map_map,Function.comp_def]

/-- Both the norm and the replacement distance of the compact block use
    the exact public binary64 scales, never an assumed exact sqrt(2). -/
structure MomentGramBlock (d : MomentFieldDomain) where
  field : Fin d.fields.size
  scale : Float
  offDiagonalScale : Float

def MomentGramBlock.full (b : MomentGramBlock d) : MomentProductBlock d :=
  ⟨b.scale,[b.field,b.field]⟩

def MomentGramBlock.terms (b : MomentGramBlock d) : List (MomentTerm (MomentFieldIndex d)) :=
  compactGramTerms b.scale b.offDiagonalScale (momentFieldChoices d b.field)

private theorem MomentGramBlock.energyBound (b : MomentGramBlock d)
    (energy : MomentTerm (MomentFieldIndex d) → Rat)
    (hoff : ∀ i j, energy ⟨b.offDiagonalScale,[i,j]⟩ ≤
      energy ⟨b.scale,[i,j]⟩ + energy ⟨b.scale,[j,i]⟩) :
    (b.terms.map energy).sum ≤ (b.full.terms.map energy).sum := by
  unfold MomentGramBlock.terms
  apply (compactGramEnergy_le _ _ _ _ hoff).trans_eq
  have h : b.full.terms =
      (momentFieldChoices d b.field).flatMap
        (fun i => (momentFieldChoices d b.field).map (fun j => ⟨b.scale,[i,j]⟩)) :=
    momentPairs_eq _ _ _
  rw [h]

private theorem compactScaleEnergy_le (a b v : Rat) (h : b^2 ≤ 2*a^2) :
    (b*v)^2 ≤ (a*v)^2 + (a*v)^2 := by
  calc
    (b*v)^2 = b^2*v^2 := by ring
    _ ≤ (2*a^2)*v^2 := mul_le_mul_of_nonneg_right h (sq_nonneg v)
    _ = _ := by ring

/-- A compact Gram is certified by its full Gram block. Off-diagonal
    scaling is supplied explicitly so reconstruction uses the same scale. -/
def MomentGramBlock.certified? (b : MomentGramBlock d) : Option (CertifiedMomentBlock d) := do
  if (decodeFloat b.scale).isNone || (decodeFloat b.offDiagonalScale).isNone then none else
  if h : ((decodeFloat b.offDiagonalScale).getD 0)^2 ≤
      2*((decodeFloat b.scale).getD 0)^2 then
    let a := (decodeFloat b.scale).getD 0
    let o := (decodeFloat b.offDiagonalScale).getD 0
    some {
      terms := b.terms
      sqBound := b.full.sqBound
      replacementSqBound := b.full.replacementSqBound
      energy_le := fun xs hx => by
        let x (i : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d xs i)).getD 0
        apply (b.energyBound (fun t => (t.exact x)^2) ?_).trans (b.full.energy_le xs hx)
        intro i j
        simp only [MomentTerm.exact,List.foldl_cons,List.foldl_nil]
        rw [show o*x i*x j = o*(x i*x j) by ring,
            show a*x i*x j = a*(x i*x j) by ring,
            show a*x j*x i = a*(x i*x j) by ring]
        exact compactScaleEnergy_le a o _ h
      replacement_energy_le := fun xs ys hx hy => by
        let x (i : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d xs i)).getD 0
        let y (i : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d ys i)).getD 0
        apply (b.energyBound (fun t => (t.exact x-t.exact y)^2) ?_).trans
          (b.full.replacement_energy_le xs ys hx hy)
        intro i j
        simp only [MomentTerm.exact,List.foldl_cons,List.foldl_nil]
        rw [show o*x i*x j-o*y i*y j = o*(x i*x j-y i*y j) by ring,
            show a*x i*x j-a*y i*y j = a*(x i*x j-y i*y j) by ring,
            show a*x j*x i-a*y j*y i = a*(x i*x j-y i*y j) by ring]
        exact compactScaleEnergy_le a o _ h }
  else none

end OpenDP
