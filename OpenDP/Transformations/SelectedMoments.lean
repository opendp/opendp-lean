module

public import OpenDP.Transformations.MomentTerms
public import OpenDP.Transformations.TorchMoments
public import Mathlib.Data.Nat.Sqrt
import all Init.Data.FloatArray.Basic

@[expose] public section

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange
open scoped BigOperators

/-- A row has public width and an exact L2 bound. The enclosing vector
    domain supplies the public row count and multiset adjacency. -/
structure L2FloatRowDomain where
  width : Nat
  radius : Rat
  nonnegative : Bool := false
  deriving DecidableEq

def momentRowCoordinate (xs : FloatArray) (i : Nat) : Float :=
  (xs.get? i).getD 0

def momentRowRat (xs : FloatArray) (i : Nat) : Rat :=
  (decodeFloat (momentRowCoordinate xs i)).getD 0

def L2FloatRowDomain.memberIndexed (d : L2FloatRowDomain) (width : Nat)
    (read : Nat → Float) : Prop :=
  let q := fun i => decodeFloat (read i)
  width = d.width ∧ 0 ≤ d.radius ∧
    (∀ i : Fin d.width, (q i.val).isSome = true) ∧
    (List.ofFn (fun i : Fin d.width => ((q i.val).getD 0)^2)).sum ≤ d.radius^2 ∧
    (d.nonnegative = true → ∀ i : Fin d.width, 0 ≤ (q i.val).getD 0)

@[reducible]
instance : Domain L2FloatRowDomain where
  Carrier := FloatArray
  member d xs :=
    xs.size = d.width ∧ 0 ≤ d.radius ∧
    (∀ i : Fin d.width, (decodeFloat (momentRowCoordinate xs i.val)).isSome = true) ∧
    (List.ofFn (fun i : Fin d.width => (momentRowRat xs i.val)^2)).sum ≤ d.radius^2 ∧
    (d.nonnegative = true → ∀ i : Fin d.width, 0 ≤ momentRowRat xs i.val)

def L2FloatRowDomain.memberIndexedDecidable (d : L2FloatRowDomain) (width : Nat)
    (read : Nat → Float) : Decidable (d.memberIndexed width read) := by
  unfold memberIndexed
  infer_instance

def L2FloatRowDomain.memberDecidable (d : L2FloatRowDomain) (xs : FloatArray) :
    Decidable (Domain.member d xs) :=
  d.memberIndexedDecidable xs.size (momentRowCoordinate xs)

theorem momentRow_decode (domain : L2FloatRowDomain) (xs : FloatArray)
    (hx : Domain.member domain xs) (i : Fin domain.width) :
    decodeFloat (momentRowCoordinate xs i.val) = some (momentRowRat xs i.val) ∧
      |momentRowRat xs i.val| ≤ domain.radius := by
  have hf := hx.2.2.1 i
  have hdec : decodeFloat (momentRowCoordinate xs i.val) =
      some (momentRowRat xs i.val) := by
    unfold momentRowRat
    cases h : decodeFloat (momentRowCoordinate xs i.val) <;> simp_all
  refine ⟨hdec,?_⟩
  have hs := hx.2.2.2.1
  rw [List.sum_ofFn] at hs
  have hsingle : (momentRowRat xs i.val)^2 ≤
      ∑ j : Fin domain.width, (momentRowRat xs j.val)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (momentRowRat xs j.val)) (Finset.mem_univ i)
  apply (sq_le_sq₀ (abs_nonneg _) hx.2.1).mp
  rw [sq_abs]
  exact hsingle.trans hs

/-- A rational candidate for an outward square root. Exact squares
    retain their exact radius; the general candidate uses integer sqrt.
    The constructor checks the candidate before using it. -/
def momentSqrtUpper (q : Rat) : Rat :=
  if q = 0 then 0
  else
    let den : Nat := q.den * 2^53
    let s := Nat.sqrt (q.num.natAbs * q.den * 2^106)
    let r : Rat := (s : Rat) / (den : Rat)
    if r*r = q then r else ((s+1 : Nat) : Rat) / (den : Rat)

/-- The numerical certificate depends only on the bounded units evaluated
    by the kernel, not on the adjacency of the original records. -/
theorem boundedMoments_decodedError {D : Type} [Domain D] {k : Nat}
    (domain : D) (n : Nat)
    (row : Domain.Carrier D → Fin k → Float)
    (idealRow : Domain.Carrier D → Fin k → Rat)
    (b : Fin k → MomentBounds)
    (rowcert : ∀ x, Domain.member domain x → ∀ i,
      |idealRow x i| ≤ (b i).ideal ∧
        ∃ q : Rat, decodeFloat (row x i) = some q ∧
          |q| ≤ (b i).rounded ∧ |q-idealRow x i| ≤ (b i).error)
    (E : ℝ) (hE : 0 ≤ E)
    (hB : ∀ i, 0 ≤ (b i).rounded) (he : ∀ i, 0 ≤ (b i).error)
    (hsmall : momentPairwiseFactor n ≤ 1)
    (hlimit : ∀ i, momentPairwiseRange n (b i) ≤ momentMaxFinite)
    (hEbudget : ((List.ofFn (fun i => (momentPairwiseError n (b i))^2)).sum : ℝ) ≤ E^2)
    (compute : {f : List (Domain.Carrier D) → Array Float // ∀ xs, f xs = nativeMoments row xs})
    (xs : List (Domain.Carrier D)) (hs : xs.length ≤ n)
    (hx : ∀ x ∈ xs, Domain.member domain x) :
    ∃ q : Fin k → Rat,
      (∀ i, decodeFloat (momentOutputAt
        (⟨compute.val xs, by rw [compute.property]; simp [nativeMoments]⟩ : MomentOutput k) i) = some (q i)) ∧
      ‖(WithLp.toLp 2 (fun i => (q i : ℝ)) : EuclideanSpace ℝ (Fin k)) -
        (xs.map (fun x => (WithLp.toLp 2 (fun i => (idealRow x i : ℝ)) :
          EuclideanSpace ℝ (Fin k)))).sum‖ ≤ (E : ℝ) := by
  let ideal (x : Domain.Carrier D) : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 (fun i => (idealRow x i : ℝ))
  have hsmall' : (momentPairwiseFactor n : ℝ) ≤ 1 := by exact_mod_cast hsmall
  rw [momentPairwiseFactor_real] at hsmall'
  have hlimit' (i : Fin k) : (momentPairwiseRange n (b i) : ℝ) ≤ (momentMaxFinite : ℝ) :=
    Rat.cast_le.mpr (hlimit i)
  simp only [List.sum_ofFn, Rat.cast_sum, Rat.cast_pow, momentPairwiseError_real] at hEbudget
  simp only [momentOutputAt,compute.property,nativeMoments,Array.getElem_ofFn]
  apply nativeMoments_error
    row
    ideal xs n (fun i => (b i).rounded) (fun i => ((b i).error : ℝ))
    E hs hB (fun i => by exact_mod_cast he i) hE
    _ hsmall' (fun i => by simpa only [momentPairwiseRange_real, momentMaxFinite_real] using hlimit' i)
    hEbudget
  intro x hmem i
  obtain ⟨_,q,hq,hmag,herr⟩ := rowcert x (hx x hmem) i
  refine ⟨q,hq,hmag,?_⟩
  change |(q : ℝ) - (idealRow x i : ℝ)| ≤ _
  exact_mod_cast herr

/-- Construct the common verified transformation for the selected
    scaled products once the public certificate checks have succeeded. -/
def makeBoundedMoments {D : Type} [Domain D] {k : Nat}
    (domain : D) (n : Nat) (fixed : Bool)
    (row : Domain.Carrier D → Fin k → Float)
    (idealRow : Domain.Carrier D → Fin k → Rat)
    (b : Fin k → MomentBounds)
    (rowcert : ∀ x, Domain.member domain x → ∀ i,
      |idealRow x i| ≤ (b i).ideal ∧
        ∃ q : Rat, decodeFloat (row x i) = some q ∧
          |q| ≤ (b i).rounded ∧ |q-idealRow x i| ≤ (b i).error)
    (C E : Rat) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hB : ∀ i, 0 ≤ (b i).rounded) (he : ∀ i, 0 ≤ (b i).error)
    (hsmall : momentPairwiseFactor n ≤ 1)
    (hlimit : ∀ i, momentPairwiseRange n (b i) ≤ momentMaxFinite)
    (hCbudget : ∀ xs, Domain.member domain xs →
      (List.ofFn (fun i => (idealRow xs i)^2)).sum ≤ C^2)
    (hEbudget : (List.ofFn (fun i => (momentPairwiseError n (b i))^2)).sum ≤ E^2)
    (diameter : Option {R : Rat // 0 ≤ R ∧
      ∀ xs ys, Domain.member domain xs → Domain.member domain ys →
        (List.ofFn (fun i => (idealRow xs i -
        idealRow ys i)^2)).sum ≤ R^2})
    (compute : {f : List (Domain.Carrier D) → Array Float // ∀ xs, f xs = nativeMoments row xs}) :
    Transformation (MomentDatasetDomain D) SymmetricDistance
      FloatArrayDomain (L2Distance Rat) :=
  let Dmax := diameter.map Subtype.val |>.getD (2*C)
  have hD : 0 ≤ Dmax := by
    cases hd : diameter with
    | none => simpa [Dmax,hd] using (mul_nonneg (by decide : (0 : Rat) ≤ 2) hC)
    | some r => simpa [Dmax,hd] using r.property.1
  makeCertifiedMoments (k := k) (momentDatasetDomain domain n fixed)
    (fun xs => ⟨compute.val xs, by rw [compute.property]; simp [nativeMoments]⟩)
    C Dmax E hC hD hE (by
      let ideal (xs : Domain.Carrier D) : EuclideanSpace ℝ (Fin k) :=
        WithLp.toLp 2 (fun i => (idealRow xs i : ℝ))
      have hnorm (xs : Domain.Carrier D) (hx : Domain.member domain xs) : ‖ideal xs‖ ≤ (C : ℝ) := by
        have hs := hCbudget xs hx
        rw [List.sum_ofFn] at hs
        apply (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast hC)).mp
        rw [EuclideanSpace.real_norm_sq_eq]
        change (∑ i, (idealRow xs i : ℝ)^2) ≤ (C : ℝ)^2
        exact_mod_cast hs
      refine ⟨ideal,hnorm,?_,?_⟩
      · intro x y hx hy
        cases hd : diameter with
        | none =>
          have h := (norm_sub_le (ideal x) (ideal y)).trans
            (add_le_add (hnorm x hx) (hnorm y hy))
          simpa [Dmax,hd,two_mul] using h
        | some r =>
          have hs := r.property.2 x y hx hy
          rw [List.sum_ofFn] at hs
          have hr : ‖ideal x - ideal y‖ ≤ (r.val : ℝ) := by
            apply (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast r.property.1)).mp
            rw [EuclideanSpace.real_norm_sq_eq]
            change (∑ i, ((idealRow x i : ℝ) -
              (idealRow y i : ℝ))^2)
              ≤ (r.val : ℝ)^2
            exact_mod_cast hs
          simpa [Dmax,hd] using hr
      · intro xs hx
        exact boundedMoments_decodedError domain n row idealRow b rowcert E (by exact_mod_cast hE)
          hB he hsmall hlimit (by exact_mod_cast hEbudget) compute xs hx.2 hx.1.2)

/-- The common constructor checks only public coordinate and workload bounds.
    Each privacy unit may use any certified native computation. -/
def makeBoundedMomentsWithEval? {D : Type} [Domain D] {k : Nat}
    (domain : D) (n : Nat) (fixed : Bool)
    (row : Domain.Carrier D → Fin k → Float)
    (idealRow : Domain.Carrier D → Fin k → Rat)
    (b : Fin k → MomentBounds)
    (rowcert : ∀ x, Domain.member domain x → ∀ i,
      |idealRow x i| ≤ (b i).ideal ∧
        ∃ q : Rat, decodeFloat (row x i) = some q ∧
          |q| ≤ (b i).rounded ∧ |q-idealRow x i| ≤ (b i).error)
    (normBound : Option {Q : Rat // ∀ xs, Domain.member domain xs →
      (List.ofFn (fun i => (idealRow xs i)^2)).sum ≤ Q} := none)
    (diameterBound : Option {Q : Rat // ∀ xs ys,
      Domain.member domain xs → Domain.member domain ys →
        (List.ofFn (fun i => (idealRow xs i -
        idealRow ys i)^2)).sum ≤ Q} := none)
    (compute : {f : List (Domain.Carrier D) → Array Float // ∀ xs, f xs = nativeMoments row xs} := ⟨torchMoments row,torchMoments_eq row⟩) :
    Option {t : Transformation (MomentDatasetDomain D) SymmetricDistance
      FloatArrayDomain (L2Distance Rat) // ∀ xs, t.eval xs = ⟨compute.val xs⟩} := do
  let C2 := normBound.map Subtype.val |>.getD
    (List.ofFn (fun i => (b i).ideal^2)).sum
  have hC2 (xs : Domain.Carrier D) (hx : Domain.member domain xs) :
      (List.ofFn (fun i => (idealRow xs i)^2)).sum ≤ C2 := by
    cases hn : normBound with
    | some bound => simpa [C2,hn] using bound.property xs hx
    | none =>
      simp only [C2,hn,Option.map_none,Option.getD_none,List.sum_ofFn]
      apply Finset.sum_le_sum
      intro i _
      have h := (rowcert xs hx i).1
      have hi := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs] at hi
  let E2 := (List.ofFn (fun i => (momentPairwiseError n (b i))^2)).sum
  let C := momentSqrtUpper C2
  let E := momentSqrtUpper E2
  if h : 0 ≤ C ∧ 0 ≤ E ∧ C2 ≤ C^2 ∧ E2 ≤ E^2 ∧
      (∀ i, 0 ≤ (b i).rounded) ∧ (∀ i, 0 ≤ (b i).error) ∧
      momentPairwiseFactor n ≤ 1 ∧
      (∀ i, momentPairwiseRange n (b i) ≤ momentMaxFinite) then
    let construct := makeBoundedMoments domain n fixed row idealRow b rowcert C E h.1 h.2.1
      h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2
      (fun xs hx => (hC2 xs hx).trans h.2.2.1) h.2.2.2.1
    match diameterBound with
    | none => some ⟨construct none compute, fun _ => rfl⟩
    | some bound =>
      let R := momentSqrtUpper bound.val
      if hr : 0 ≤ R ∧ bound.val ≤ R^2 then
        some ⟨construct (some ⟨R,hr.1,fun xs ys hx hy =>
          (bound.property xs ys hx hy).trans hr.2⟩) compute, fun _ => rfl⟩
      else none
  else none

@[inline] def makeBoundedMoments? {D : Type} [Domain D] {k : Nat}
    (domain : D) (n : Nat) (fixed : Bool)
    (row : Domain.Carrier D → Fin k → Float)
    (idealRow : Domain.Carrier D → Fin k → Rat) (b : Fin k → MomentBounds)
    (rowcert : ∀ x, Domain.member domain x → ∀ i,
      |idealRow x i| ≤ (b i).ideal ∧
        ∃ q : Rat, decodeFloat (row x i) = some q ∧
          |q| ≤ (b i).rounded ∧ |q-idealRow x i| ≤ (b i).error)
    (normBound : Option {Q : Rat // ∀ xs, Domain.member domain xs →
      (List.ofFn (fun i => (idealRow xs i)^2)).sum ≤ Q} := none)
    (diameterBound : Option {Q : Rat // ∀ xs ys, Domain.member domain xs → Domain.member domain ys →
      (List.ofFn (fun i => (idealRow xs i - idealRow ys i)^2)).sum ≤ Q} := none)
    (compute : {f : List (Domain.Carrier D) → Array Float // ∀ xs, f xs = nativeMoments row xs} :=
      ⟨torchMoments row,torchMoments_eq row⟩) :
    Option (Transformation (MomentDatasetDomain D) SymmetricDistance
      FloatArrayDomain (L2Distance Rat)) :=
  (makeBoundedMomentsWithEval? domain n fixed row idealRow b rowcert normBound diameterBound compute).map Subtype.val

/-- Public, finite construction of an ordinary selected-moment workload.
    Only the public row bound, width, count, scales and factor indices are
    examined. A rejected certificate cannot depend on private records. -/
def makePolynomialMoments? {D I : Type} [Domain D] {k : Nat}
    (domain : D) (n : Nat) (fixed : Bool) (coordinate : Domain.Carrier D → I → Float)
    (mag : I → Rat) (hm : ∀ i, 0 ≤ mag i)
    (hdecode : ∀ x, Domain.member domain x → ∀ i,
      decodeFloat (coordinate x i) = some ((decodeFloat (coordinate x i)).getD 0) ∧
      |(decodeFloat (coordinate x i)).getD 0| ≤ mag i)
    (terms : Fin k → MomentCoordinate I)
    (normBound : Option {Q : Rat // ∀ xs, Domain.member domain xs →
      (List.ofFn (fun i => ((terms i).exact
        (fun j => (decodeFloat (coordinate xs j)).getD 0))^2)).sum ≤ Q} := none)
    (diameterBound : Option {Q : Rat // ∀ xs ys,
      Domain.member domain xs → Domain.member domain ys →
        (List.ofFn (fun i => ((terms i).exact
        (fun j => (decodeFloat (coordinate xs j)).getD 0) -
        (terms i).exact (fun j => (decodeFloat (coordinate ys j)).getD 0))^2)).sum ≤ Q} := none)
    (compute : {f : List (Domain.Carrier D) → Array Float // ∀ xs,
      f xs = nativeMoments (fun x i => (terms i).eval (coordinate x)) xs} :=
        ⟨torchMoments (fun x i => (terms i).eval (coordinate x)),torchMoments_eq _⟩) :
    Option (Transformation (MomentDatasetDomain D) SymmetricDistance
      FloatArrayDomain (L2Distance Rat)) := do
  let bs (i : Fin k) := (terms i).bounds? mag
  if hbs : ∀ i, (bs i).isSome = true then
    let b (i : Fin k) := (bs i).getD ⟨0,0,0⟩
    have hb (i : Fin k) : (terms i).bounds? mag = some (b i) := by
      have h := hbs i
      change bs i = some (b i)
      cases hi : bs i <;> simp_all [b]
    makeBoundedMoments? domain n fixed (fun x i => (terms i).eval (coordinate x))
      (fun x i => (terms i).exact (fun j => (decodeFloat (coordinate x j)).getD 0))
      b (fun x hx i => ((terms i).bounds_sound mag hm (b i) (hb i)
        (coordinate x) (fun j => (decodeFloat (coordinate x j)).getD 0)
        (fun j => (hdecode x hx j).1) (fun j => (hdecode x hx j).2)).2)
      normBound diameterBound compute
  else none

/-- Monomial workloads use the polynomial constructor without an addition
    node or a change in their evaluation schedule. -/
def makeCoordinateMoments? {D I : Type} [Domain D] {k : Nat}
    (domain : D) (n : Nat) (fixed : Bool) (coordinate : Domain.Carrier D → I → Float)
    (mag : I → Rat) (hm : ∀ i, 0 ≤ mag i)
    (hdecode : ∀ x, Domain.member domain x → ∀ i,
      decodeFloat (coordinate x i) = some ((decodeFloat (coordinate x i)).getD 0) ∧
      |(decodeFloat (coordinate x i)).getD 0| ≤ mag i)
    (terms : Fin k → MomentTerm I)
    (normBound : Option {Q : Rat // ∀ xs, Domain.member domain xs →
      (List.ofFn (fun i => ((terms i).exact
        (fun j => (decodeFloat (coordinate xs j)).getD 0))^2)).sum ≤ Q} := none)
    (diameterBound : Option {Q : Rat // ∀ xs ys,
      Domain.member domain xs → Domain.member domain ys →
        (List.ofFn (fun i => ((terms i).exact
          (fun j => (decodeFloat (coordinate xs j)).getD 0) -
          (terms i).exact (fun j => (decodeFloat (coordinate ys j)).getD 0))^2)).sum ≤ Q} := none) :
    Option (Transformation (MomentDatasetDomain D) SymmetricDistance
      FloatArrayDomain (L2Distance Rat)) :=
  makePolynomialMoments? domain n fixed coordinate mag hm hdecode
    (fun i => .term (terms i)) normBound diameterBound

/-- Single-field convenience wrapper. -/
def makeSelectedMoments? {k : Nat} (domain : L2FloatRowDomain) (n : Nat)
    (terms : Fin k → MomentTerm (Fin domain.width)) (fixed : Bool := true) :
    Option (Transformation (MomentDatasetDomain L2FloatRowDomain) SymmetricDistance
      FloatArrayDomain (L2Distance Rat)) :=
  if hR : 0 ≤ domain.radius then
    makeCoordinateMoments? (D := L2FloatRowDomain) (I := Fin domain.width)
      domain n fixed (fun xs i => momentRowCoordinate xs i.val)
      (fun _ => domain.radius) (fun _ => hR)
      (momentRow_decode domain) terms
  else none

/-- Aligned numerical fields with independent exact L2 bounds.
    The outer vector still counts complete rows for symmetric distance. -/
structure MomentFieldDomain where
  fields : Array L2FloatRowDomain
  deriving DecidableEq

abbrev MomentFieldIndex (d : MomentFieldDomain) :=
  (i : Fin d.fields.size) × Fin (d.fields[i.val]'i.isLt).width

def momentField (xs : Array FloatArray) (i : Nat) : FloatArray :=
  (xs[i]?).getD FloatArray.empty

@[reducible]
instance : Domain MomentFieldDomain where
  Carrier := Array FloatArray
  member d xs :=
    xs.size = d.fields.size ∧
    ∀ i : Fin d.fields.size,
      Domain.member (d.fields[i.val]'i.isLt) (momentField xs i.val)

def MomentFieldDomain.memberDecidable (d : MomentFieldDomain) (xs : Array FloatArray) :
    Decidable (Domain.member d xs) := by
  change Decidable (xs.size = d.fields.size ∧ ∀ i : Fin d.fields.size,
    Domain.member (d.fields[i.val]'i.isLt) (momentField xs i.val))
  letI (i : Fin d.fields.size) := (d.fields[i.val]'i.isLt).memberDecidable
    (momentField xs i.val)
  infer_instance

def momentFieldCoordinate (d : MomentFieldDomain) (xs : Array FloatArray)
    (i : MomentFieldIndex d) : Float :=
  momentRowCoordinate (momentField xs i.1.val) i.2.val

def momentFieldMagnitude (d : MomentFieldDomain) (i : MomentFieldIndex d) : Rat :=
  (d.fields[i.1.val]'i.1.isLt).radius

def makeFieldPolynomialMoments? {k : Nat} (domain : MomentFieldDomain) (n : Nat)
    (terms : Fin k → MomentCoordinate (MomentFieldIndex domain)) (fixed : Bool := true) :
    Option (Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      FloatArrayDomain (L2Distance Rat)) :=
  if hr : ∀ i : Fin domain.fields.size, 0 ≤ (domain.fields[i.val]'i.isLt).radius then
    makePolynomialMoments? (D := MomentFieldDomain) (I := MomentFieldIndex domain)
      domain n fixed (momentFieldCoordinate domain)
      (momentFieldMagnitude domain) (fun i => hr i.1)
      (fun xs hx i => momentRow_decode (domain.fields[i.1.val]'i.1.isLt)
        (momentField xs i.1.val) (hx.2 i.1) i.2) terms
  else none

def makeFieldMoments? {k : Nat} (domain : MomentFieldDomain) (n : Nat)
    (terms : Fin k → MomentTerm (MomentFieldIndex domain)) (fixed : Bool := true) :
    Option (Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      FloatArrayDomain (L2Distance Rat)) :=
  makeFieldPolynomialMoments? domain n (fun i => .term (terms i)) fixed

end OpenDP
