module

public import OpenDP.Transformations.MomentPairCompiler
public import OpenDP.Transformations.MomentGroupedShared

@[expose] public section

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-- A two-coordinate product feature is sufficient for an atomic pair
    term. This is a generic lowering, not a model-specific statistic. -/
def momentPairFeature (d : MomentPairData n) (l r : List Nat) (i : Fin n) (j : Fin 2) : Rat :=
  if j.val = 0 then momentPairProduct d i l else momentPairProduct d i r

def momentPairNativeRows (d : MomentPairData n) (g h : MomentPairGroup) (l r : List Nat) :
    List (Nat × (Nat × (Fin 2 → Rat))) :=
  (List.finRange n).map fun i => (g.at d i,h.at d i,momentPairFeature d l r i)

def momentPairNativeValue (d : MomentPairData n) (g h : MomentPairGroup) (l r : List Nat) : Rat :=
  momentGroupedContractExact (momentSharedSummaries (momentPairNativeRows d g h l r))
    (finProdFinEquiv (0,1))

theorem momentPairList_filter_toFinset {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    ((List.finRange n).filter (fun i => decide (p i))).toFinset = Finset.univ.filter p := by
  ext i
  simp

theorem momentPairList_filter_sum {n : Nat} (p : Fin n → Prop) [DecidablePred p]
    (f : Fin n → Rat) :
    (((List.finRange n).filter (fun i => decide (p i))).map f).sum =
      ∑ i ∈ Finset.univ.filter p, f i := by
  rw [← momentPairList_filter_toFinset p,List.sum_toFinset _ ((List.nodup_finRange n).filter _)]

theorem momentPairList_filter_length {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    ((List.finRange n).filter (fun i => decide (p i))).length =
      (Finset.univ.filter p).card := by
  rw [← momentPairList_filter_toFinset p,List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]

/-- One product basis supplies a joint Gram for every selected pair of
    its coordinates. Its semantics does not depend on the basis width. -/
def momentPairGramRows (d : MomentPairData n) (g h : MomentPairGroup) (basis : Fin p → List Nat) :
    List (Nat × (Nat × (Fin p → Rat))) :=
  (List.finRange n).map fun i => (g.at d i,h.at d i,fun j => momentPairProduct d i (basis j))

theorem momentPairGramOuterBucket (d : MomentPairData n) (g h : MomentPairGroup) (basis : Fin p → List Nat) (a : Nat) :
    momentKeyBucket a (momentPairGramRows d g h basis) =
      ((List.finRange n).filter (fun i => decide (g.at d i = a))).map
        (fun i => (h.at d i,(fun i j => momentPairProduct d i (basis j)) i)) := by
  simp [momentPairGramRows,momentKeyBucket,List.filter_map,List.map_map,Function.comp_def]

theorem momentPairGramInnerBucket (d : MomentPairData n) (g h : MomentPairGroup) (basis : Fin p → List Nat)
    (a b : Nat) :
    momentKeyBucket b (momentKeyBucket a (momentPairGramRows d g h basis)) =
      ((List.finRange n).filter (fun i => decide (g.at d i = a ∧ h.at d i = b))).map
        ((fun i j => momentPairProduct d i (basis j))) := by
  rw [momentPairGramOuterBucket]
  simp [momentKeyBucket,List.filter_map,List.map_map,List.filter_filter,Function.comp_def,Bool.and_comm]

/-- The exact occupied-key executor evaluates the pair semantics, including
    the outer denominator even when several inner buckets are occupied. -/
theorem momentPairGram_eq (d : MomentPairData n) (g h : MomentPairGroup)
    (basis : Fin p → List Nat) (i j : Fin p) :
    momentSharedGram (momentPairGramRows d g h basis) (finProdFinEquiv (i,j)) =
      momentPairValue d g h (basis i) (basis j) := by
  rw [← momentPairGroupedValue_eq]
  let rows := momentPairGramRows d g h basis
  let gs := ((List.finRange n).map (g.at d)).dedup
  let hs := ((List.finRange n).map (h.at d)).dedup
  let ix : Fin (p*p) := finProdFinEquiv (i,j)
  have hg : gs.Nodup := List.nodup_dedup _
  have hh : hs.Nodup := List.nodup_dedup _
  have hgcover : rows.map Prod.fst ⊆ gs := by
    intro a ha
    simp only [rows,momentPairGramRows,List.map_map,Function.comp_def] at ha
    exact List.mem_dedup.mpr ha
  have hhcover (a : Nat) : (momentKeyBucket a rows).map Prod.fst ⊆ hs := by
    intro b hb
    rw [show rows = momentPairGramRows d g h basis from rfl,momentPairGramOuterBucket] at hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (by simpa only [List.map_map,Function.comp_def] using hb)
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨i,(List.mem_filter.mp hi).1,rfl⟩)
  have hgset : gs.toFinset = Finset.univ.image (g.at d) := by
    ext a
    simp [gs,List.mem_finRange]
  have hhset : hs.toFinset = Finset.univ.image (h.at d) := by
    ext b
    simp [hs,List.mem_finRange]
  change momentSharedGram rows ix = _
  rw [momentSharedGram_roster _ gs hg hgcover]
  unfold momentPairGroupedValue
  rw [Finset.sum_product,← hgset,← hhset,List.sum_toFinset _ hg]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [momentSharedInner_roster _ hs hh (hhcover a),List.sum_toFinset _ hh]
  unfold momentGroupedGram
  rw [momentKeyRoster_mass _ hs hh (hhcover a)]
  have hmass : (momentKeyBucket a rows).length =
      (Finset.univ.filter (fun i : Fin n => g.at d i = a)).card := by
    rw [show rows = momentPairGramRows d g h basis from rfl,momentPairGramOuterBucket,List.length_map,
      momentPairList_filter_length]
  rw [hmass]
  unfold momentGroupedNumerator
  simp only [List.map_map,Function.comp_def,div_eq_mul_inv]
  rw [← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro b _
  unfold momentGroupedBucketLift momentOuterProduct
  simp only [ix,Equiv.symm_apply_apply]
  rw [show rows = momentPairGramRows d g h basis from rfl,momentPairGramInnerBucket]
  unfold momentGroupedBucketSum
  simp only [List.map_map,Function.comp_def]
  rw [momentPairList_filter_sum,momentPairList_filter_sum]
  rfl

theorem momentPairNativeValue_eq (d : MomentPairData n) (g h : MomentPairGroup) (l r : List Nat) :
    momentPairNativeValue d g h l r = momentPairValue d g h l r := by
  unfold momentPairNativeValue
  rw [momentSharedContractExact_eq]
  let basis (j : Fin 2) := if j.val = 0 then l else r
  have he : momentPairNativeRows d g h l r = momentPairGramRows d g h basis := by
    unfold momentPairNativeRows momentPairGramRows
    congr 1
    funext k
    congr 2
    funext a
    by_cases ha : a = 0 <;> simp [momentPairFeature,basis,ha]
  rw [he]
  simpa [basis] using momentPairGram_eq d g h basis 0 1

/-- One occupied-bucket summary for the monomials actually requested on
    a common pair of grouping expressions. The Gram is never constructed. -/
structure MomentPairSummary (d : MomentPairData n) where
  outer : MomentPairGroup
  inner : MomentPairGroup
  basis : List (List Nat)
  buckets : List (Nat × List (Vector Rat basis.length))
  sound (i j : Fin basis.length) :
    momentGroupedContractExact buckets (finProdFinEquiv (i,j)) =
      momentPairValue d outer inner basis[i.val] basis[j.val]

def momentPairSummary (d : MomentPairData n) (g h : MomentPairGroup) (basis : List (List Nat)) :
    MomentPairSummary d :=
  ⟨g,h,basis,momentSharedSummaries (momentPairGramRows d g h (fun i => basis[i.val])),
    fun i j => (momentSharedContractExact_eq _ _).trans (momentPairGram_eq _ _ _ _ i j)⟩

def MomentPairSummary.contract (s : MomentPairSummary d) (l r : List Nat) : Rat :=
  if hl : s.basis.idxOf l < s.basis.length then
    if hr : s.basis.idxOf r < s.basis.length then
      momentGroupedContractExact s.buckets (finProdFinEquiv (⟨_,hl⟩,⟨_,hr⟩))
    else momentPairNativeValue d s.outer s.inner l r
  else momentPairNativeValue d s.outer s.inner l r

theorem MomentPairSummary.contract_eq (s : MomentPairSummary d) (l r : List Nat) :
    s.contract l r = momentPairValue d s.outer s.inner l r := by
  unfold MomentPairSummary.contract
  split
  · rename_i hl
    split
    · rename_i hr
      rw [s.sound, List.getElem_idxOf hl, List.getElem_idxOf hr]
    · exact momentPairNativeValue_eq _ _ _ _ _
  · exact momentPairNativeValue_eq _ _ _ _ _

/-- Build summaries once per grouping pair, from the sparse set of
    monomials appearing in all physical requests on that pair. -/
def momentPairSummaries (d : MomentPairData n) (terms : List MomentPairTerm) : List (MomentPairSummary d) :=
  ((terms.map (fun t => (t.outer,t.inner))).dedup).map fun (g,h) =>
    let basis := ((terms.filter (fun t => t.outer == g && t.inner == h)).flatMap
      (fun t => [t.left,t.right])).dedup
    momentPairSummary d g h basis

def momentPairSummaryValue (d : MomentPairData n) (ss : List (MomentPairSummary d)) (t : MomentPairTerm) : Rat :=
  match ss.find? (fun s => s.outer == t.outer && s.inner == t.inner) with
  | some s => s.contract t.left t.right
  | none => momentPairNativeValue d t.outer t.inner t.left t.right

theorem momentPairSummaryValue_eq (d : MomentPairData n) (ss : List (MomentPairSummary d)) (t : MomentPairTerm) :
    momentPairSummaryValue d ss t = momentPairValue d t.outer t.inner t.left t.right := by
  unfold momentPairSummaryValue
  split
  · rename_i s hs
    have h := List.find?_some hs
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    rw [s.contract_eq,h.1,h.2]
  · exact momentPairNativeValue_eq _ _ _ _ _

/-- Evaluate a weighted contraction before rounding, sharing the cached
    grouping and sparse feature sums across all coordinates. -/
def MomentPairRequest.groupedValueWith (request : MomentPairRequest) (d : MomentPairData n)
    (ss : List (MomentPairSummary d)) : Rat :=
  (request.map (fun t => t.coefficient * momentPairSummaryValue d ss t)).sum

theorem MomentPairRequest.groupedValueWith_eq (request : MomentPairRequest) (d : MomentPairData n)
    (ss : List (MomentPairSummary d)) : request.groupedValueWith d ss = request.value d := by
  simp only [MomentPairRequest.groupedValueWith,MomentPairRequest.value,momentPairSummaryValue_eq]

def MomentPairRequest.groupedValue (request : MomentPairRequest) (d : MomentPairData n) : Rat :=
  request.groupedValueWith d (momentPairSummaries d request)

theorem MomentPairRequest.groupedValue_eq (request : MomentPairRequest) (d : MomentPairData n) :
    request.groupedValue d = request.value d :=
  request.groupedValueWith_eq d _

/-- The checked decoder also reconstructs the ideal request when supplied
    with exact occupied-bucket physical contractions. -/
theorem CertifiedMomentPairView.grouped_sound
    {physical : Array MomentPairRequest} {logical : MomentPairRequest}
    (view : CertifiedMomentPairView physical logical) (d : MomentPairData n) :
    logical.value d =
      (view.weights.map (fun w => w.2 * physical[w.1.val].groupedValue d)).sum := by
  simpa only [MomentPairRequest.groupedValue_eq] using view.sound d

end OpenDP
