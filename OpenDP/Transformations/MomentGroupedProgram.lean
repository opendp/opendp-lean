module

public import OpenDP.Transformations.MomentContraction
public import OpenDP.Transformations.MomentDatasetProgram

@[expose] public section

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-- Only a key vector may have a declared time axis. A missing time key
    fails membership: unlike grouping keys it is not zero-padded. -/
inductive MomentTimeAxis : Type → Type
  | key (index slots : Nat) : MomentTimeAxis (List Nat)

instance {K : Type} : DecidableEq (MomentTimeAxis K) := fun a b => by
  cases a with
  | key i s =>
    cases b with
    | key j t =>
      exact if h : i = j ∧ s = t then isTrue (by rw [h.1,h.2])
        else isFalse (fun he => by cases he; exact h ⟨rfl,rfl⟩)

def MomentTimeAxis.member : {K : Type} → MomentTimeAxis K → K → Prop
  | _, .key i s, keys => keys[i]?.getD s < s

def MomentTimeAxis.memberDecidable {K : Type} (a : MomentTimeAxis K) (k : K) :
    Decidable (a.member k) := by
  cases a
  exact Nat.decLt _ _

/-- The key may be private and need not lie in a small public universe.
    The enclosing nested dataset bounds protected records and their leaves. -/
structure MomentKeyedRowDomain (K : Type := Nat) where
  row : MomentFieldDomain
  time : Option (MomentTimeAxis K) := none
  deriving DecidableEq

@[reducible]
instance {K : Type} : Domain (MomentKeyedRowDomain K) where
  Carrier := K × Array FloatArray
  member d r := Domain.member d.row r.2 ∧ (∀ a ∈ d.time, a.member r.1)

def MomentKeyedRowDomain.memberDecidable {K : Type} (d : MomentKeyedRowDomain K)
    (r : K × Array FloatArray) : Decidable (Domain.member d r) := by
  change Decidable (Domain.member d.row r.2 ∧ (∀ a ∈ d.time, a.member r.1))
  letI := d.row.memberDecidable r.2
  letI (a : MomentTimeAxis K) := a.memberDecidable r.1
  infer_instance

abbrev MomentGroupedDomain (K : Type := Nat) :=
  MomentDatasetDomain (MomentDatasetDomain (MomentKeyedRowDomain K))

/-- The grouping relationship determines the sensitivity geometry. Shared
    keys are allowed to coincide across protected units. -/
inductive MomentGroupingMode
  | privacyUnit
  | shared
  deriving DecidableEq

abbrev MomentGroupingMode.Key : MomentGroupingMode → Type
  | .privacyUnit => Nat
  | .shared => Nat × Nat

def MomentGroupingMode.factor : MomentGroupingMode → Rat
  | .privacyUnit => 1
  | .shared => 3

def momentSharedRows {p : Nat} (xs : List (List ((Nat × Nat) × (Fin p → Rat)))) :
    List (Nat × (Nat × (Fin p → Rat))) :=
  xs.flatten.map (fun r => (r.1.1,r.1.2,r.2))

def MomentGroupingMode.ideal (mode : MomentGroupingMode) {p : Nat}
    (xs : List (List (mode.Key × (Fin p → Rat)))) (i : Fin (p*p)) : Rat :=
  match mode with
  | .privacyUnit => momentGroupedOccupied xs i
  | .shared => momentSharedGram (momentSharedRows xs) i

def MomentGroupingMode.summaries (mode : MomentGroupingMode) {p : Nat}
    (xs : List (List (mode.Key × (Fin p → Rat)))) : List (Nat × List (Vector Rat p)) :=
  match mode with
  | .privacyUnit => momentGroupedSummaries xs
  | .shared => momentSharedSummaries (momentSharedRows xs)

theorem MomentGroupingMode.contract_eq (mode : MomentGroupingMode) {p : Nat}
    (xs : List (List (mode.Key × (Fin p → Rat)))) (i : Fin (p*p)) :
    momentGroupedContractExact (mode.summaries xs) i = mode.ideal xs i := by
  cases mode
  · exact momentGroupedContractExact_eq xs i
  · exact momentSharedContractExact_eq _ i

theorem MomentGroupingMode.perm (mode : MomentGroupingMode) {p : Nat}
    (xs ys : List (List (mode.Key × (Fin p → Rat)))) (hp : xs.Perm ys) (i : Fin (p*p)) :
    mode.ideal xs i = mode.ideal ys i := by
  cases mode
  · exact momentGroupedOccupied_perm _ _ hp i
  · exact momentSharedGram_perm _ _ (hp.flatten.map _) i

theorem MomentGroupingMode.empty (mode : MomentGroupingMode) {p : Nat} (i : Fin (p*p)) :
    mode.ideal [] i = 0 := by
  cases mode
  · simp [MomentGroupingMode.ideal,momentGroupedOccupied,momentGroupedKeys,
      momentGroupedByPrivacyUnit,momentGroupedPooled]
  · exact momentSharedGram_empty i

theorem MomentGroupingMode.factor_nonneg (mode : MomentGroupingMode) : 0 ≤ mode.factor := by
  cases mode <;> decide

theorem MomentGroupingMode.insert_energy (mode : MomentGroupingMode) {p : Nat}
    (xs : List (List (mode.Key × (Fin p → Rat)))) (unit : List (mode.Key × (Fin p → Rat)))
    (b : Nat) (hb : unit.length ≤ b) (R : Rat) (hR : 0 ≤ R)
    (hu : ∀ rows ∈ xs, ∀ r ∈ rows, (List.ofFn (fun i => (r.2 i)^2)).sum ≤ R^2)
    (hx : ∀ r ∈ unit, (List.ofFn (fun i => (r.2 i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (mode.ideal (unit::xs) i-mode.ideal xs i)^2)).sum ≤
      (mode.factor*(b : Rat)*R^2)^2 := by
  cases mode
  · simpa only [MomentGroupingMode.ideal,MomentGroupingMode.factor,one_mul]
      using momentGroupedOccupied_insert_energy xs unit b hb R hR hu hx
  · let rmap (r : (Nat × Nat) × (Fin p → Rat)) := (r.1.1,r.1.2,r.2)
    have he := momentSharedGram_append_energy (unit.map rmap) (momentSharedRows xs) R hR
      (fun x hx' => by
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx'
        exact hx r hr)
      (fun x hx' => by
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx'
        obtain ⟨rows,hrs,hr'⟩ := List.mem_flatten.mp hr
        exact hu rows hrs r hr')
    simp only [List.length_map] at he
    change (List.ofFn (fun i => (momentSharedGram (momentSharedRows (unit::xs)) i -
      momentSharedGram (momentSharedRows xs) i)^2)).sum ≤ (3*(b : Rat)*R^2)^2
    rw [show momentSharedRows (unit::xs) = unit.map rmap ++ momentSharedRows xs by
      simp [momentSharedRows,rmap]]
    exact he.trans ((sq_le_sq₀ (by positivity) (by positivity)).mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hb)
        (by decide : (0 : Rat) ≤ 3)) (sq_nonneg R)))


/-- Evaluate complete bounded product features once per input observation.
    The ideal feature coordinates use the actual decoded dyadic inputs. -/
def momentProductFeature {d : MomentFieldDomain} (b : MomentProductBlock d)
    (xs : Array FloatArray) : Vector Rat b.terms.length :=
  Vector.ofFn fun i => b.terms[i.val].exact
    (fun j => (decodeFloat (momentFieldCoordinate d xs j)).getD 0)

theorem momentProductFeature_energy {d : MomentFieldDomain} (b : MomentProductBlock d)
    (xs : Array FloatArray) (hx : Domain.member d xs) :
    (List.ofFn (fun i : Fin b.terms.length => ((momentProductFeature b xs)[i.val])^2)).sum ≤
      b.sqBound := by
  have h := b.energy_le xs hx
  have he : List.ofFn (fun i : Fin b.terms.length => ((momentProductFeature b xs)[i.val])^2) =
      b.terms.map (fun t => (t.exact
        (fun j => (decodeFloat (momentFieldCoordinate d xs j)).getD 0))^2) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [momentProductFeature]
  rw [he]
  exact h

set_option maxHeartbeats 1000000 in
/-- A vector of exact coordinates needs only one rounding allowance per
    coordinate, independent of the exact arithmetic used to obtain them. -/
theorem momentRoundedVector_error {k : Nat} (v : Fin k → Rat) (M K : Rat)
    (hmag : ∀ i, |v i| ≤ M) (hlimit : M ≤ momentMaxFinite)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hk : (k : Rat) ≤ K^2) :
    ∃ q : Fin k → Rat,
      (∀ i, decodeFloat (momentDecodeRat (v i)) = some (q i)) ∧
      ‖(WithLp.toLp 2 (fun i => (q i : ℝ)) : EuclideanSpace ℝ (Fin k)) -
        WithLp.toLp 2 (fun i => (v i : ℝ))‖ ≤
          ((K*(momentRoundoff*M+momentUnderflow) : Rat) : ℝ) := by
  let e := momentRoundoff*M+momentUnderflow
  have he : 0 ≤ e := by
    dsimp [e]
    exact add_nonneg (mul_nonneg (by norm_num [momentRoundoff]) hM) (by
      unfold momentUnderflow; positivity)
  have hc (i : Fin k) := momentDecodeRat_error (v i) ((hmag i).trans hlimit)
  choose q hq herror using hc
  refine ⟨q,hq,?_⟩
  have hE : 0 ≤ K*e := mul_nonneg hK he
  change _ ≤ ((K*e : Rat) : ℝ)
  apply momentError_norm _ _ (fun _ => (e : ℝ)) ((K*e : Rat) : ℝ)
    (by exact_mod_cast hE)
  · intro i
    change |(q i : ℝ)-(v i : ℝ)| ≤ (e : ℝ)
    have hround : 0 ≤ momentRoundoff := by norm_num [momentRoundoff]
    have hmul : momentRoundoff * |v i| ≤ momentRoundoff*M :=
      mul_le_mul_of_nonneg_left (hmag i) hround
    have hb : |q i-v i| ≤ e := (herror i).trans (add_le_add hmul (le_refl momentUnderflow))
    exact_mod_cast hb
  · have hbudget : (k : Rat)*e^2 ≤ (K*e)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hk (sq_nonneg e)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact_mod_cast hbudget

end OpenDP
