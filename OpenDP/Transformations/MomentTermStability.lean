module

public import OpenDP.Transformations.MomentTerm
public import OpenDP.Transformations.MomentTable
public import OpenDP.Transformations.MomentPairStability
public import Mathlib.Logic.Equiv.List

@[expose] public section

/-!
# Stability of one statistic term under the bounds distance

The bound for a single term on raw rows with unweighted mass counted over raw
rows (MOMENT_MODEL_DESIGN.md, stage 3). With `|left| ≤ A` and `|right| ≤ B` on
every row, and `T` the derived total of changed rows:

* an outer singleton (a row moment) moves by at most `T·A·B`;
* an inner singleton (a diagonal) moves by at most `T·A·B`;
* a pair moves by at most `T·A·B` when its outer and inner key columns
  together contain an exclusive grouping, and by `3·T·A·B` otherwise.

The proofs move each form onto the occupied-key Grams of the existing
reductions (`momentSharedGram`, `momentGroupedOccupied`), whose values do not
depend on row order. Windows and weighted mass are not covered here.
-/

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-! ## Rows -/

/-- A monomial on one raw row. A factor at a nonzero offset reads 0, as on
    the raw-row sample. -/
def momentRowProduct (v : Nat → Rat) (m : List MomentFactor) : Rat :=
  (m.map fun f => if f.offset = 0 then v f.field else 0).prod

theorem momentRowProduct_append (v : Nat → Rat) (l r : List MomentFactor) :
    momentRowProduct v (l++r) = momentRowProduct v l * momentRowProduct v r := by
  simp [momentRowProduct]

theorem MomentTermSample.rows_product (d : MomentTermData n) (i : Fin n) (m : List MomentFactor) :
    MomentTermSample.rows.product d i m = momentRowProduct (d.values i) m := by
  unfold MomentTermSample.product momentRowProduct
  congr 1
  apply List.map_congr_left
  intro f _
  by_cases h : f.offset = 0 <;> simp [MomentTermSample.lag?,h]

theorem MomentTermGroup.keys_at_ofRows (ls : List Nat) (rs : List (List Nat × (Nat → Rat)))
    (i : Fin rs.length) :
    (MomentTermGroup.keys ls).at (MomentTermData.ofRows rs) i = momentGroupKey ls rs[i].1 := rfl

/-- The two coordinates a pair term reads from one row. -/
def momentTermFeature (l r : List MomentFactor) (v : Nat → Rat) : Fin 2 → Rat :=
  ![momentRowProduct v l, momentRowProduct v r]

/-! ## The pair value as an occupied-key Gram -/

/-- Encode the outer and inner groups as the two key columns of a pair dataset. -/
def MomentTermData.pairOf (d : MomentTermData n) (g h : MomentTermGroup) (l r : List MomentFactor) :
    MomentPairData n :=
  ⟨fun k i => if k = 0 then Encodable.encode (g.at d i) else Encodable.encode (h.at d i),
    fun _ => 0, fun i k => if k = 0 then momentRowProduct (d.values i) l else momentRowProduct (d.values i) r⟩

theorem momentTermValue_pairOf (d : MomentTermData n) (g h : MomentTermGroup) (l r : List MomentFactor) :
    momentTermValue d .rows g h ⟨.rows,none⟩ l r =
      momentPairValue (d.pairOf g h l r) (.key 0) (.key 1) [0] [1] := by
  have hmass (i : Fin n) : MomentTermMass.at ⟨.rows,none⟩ d g i =
      momentPairMass (d.pairOf g h l r) (.key 0) i := by
    simp [MomentTermMass.at,momentPairMass,MomentTermData.pairOf,MomentPairGroup.at,
      MomentTermSample.unit,MomentTermMass.weightAt,Finset.sum_boole]
  unfold momentTermValue momentPairValue
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [MomentTermData.pairOf,MomentPairGroup.at,MomentTermSample.unit,momentPairProduct,
    MomentTermSample.rows_product,hmass]

/-- Rows of the occupied-key Gram for a term on any data. -/
def MomentTermData.gramRows (d : MomentTermData n) (g h : MomentTermGroup) (l r : List MomentFactor) :
    List (Nat × (Nat × (Fin 2 → Rat))) :=
  (List.finRange n).map fun i =>
    (Encodable.encode (g.at d i),Encodable.encode (h.at d i),momentTermFeature l r (d.values i))

theorem momentTermValue_gram (d : MomentTermData n) (g h : MomentTermGroup) (l r : List MomentFactor) :
    momentTermValue d .rows g h ⟨.rows,none⟩ l r =
      momentSharedGram (d.gramRows g h l r) (finProdFinEquiv (0,1)) := by
  rw [momentTermValue_pairOf]
  let basis : Fin 2 → List Nat := fun j => [j.val]
  have he : momentPairGramRows (d.pairOf g h l r) (.key 0) (.key 1) basis = d.gramRows g h l r := by
    unfold momentPairGramRows MomentTermData.gramRows
    apply List.map_congr_left
    intro i _
    have hv : (fun j : Fin 2 => momentPairProduct (d.pairOf g h l r) i (basis j)) =
        momentTermFeature l r (d.values i) := by
      funext j
      fin_cases j <;> simp [basis,momentPairProduct,MomentTermData.pairOf,momentTermFeature]
    simp only [MomentPairGroup.at,hv]
    simp [MomentTermData.pairOf]
  rw [← he,momentPairGram_eq]
  rfl

/-! ## Fresh inner buckets

When no inserted row shares an outer and inner bucket with an old row, the
inserted rows bring only new inner buckets: the change is the new buckets'
own products and the dilution of the old ones, at most `m·A·B` for `m` rows. -/

theorem momentGroupedNumerator_eq_mul {p : Nat} (bs : List (List (Fin p → Rat))) (i : Fin (p*p)) :
    momentGroupedNumerator bs i = (bs.flatten.length : Rat) * momentGroupedGram bs i := by
  by_cases hz : bs.flatten.length = 0
  · have hf : bs.flatten = [] := List.length_eq_zero_iff.mp hz
    rw [hz]
    simp only [Nat.cast_zero,zero_mul]
    unfold momentGroupedNumerator
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hx
    have he : xs = [] := List.eq_nil_iff_forall_not_mem.mpr fun y hy =>
      (List.eq_nil_iff_forall_not_mem.mp hf) y (List.mem_flatten.mpr ⟨xs,hxs,hy⟩)
    subst he
    simp [momentGroupedBucketLift,momentOuterProduct,momentGroupedBucketSum]
  · rw [momentGroupedGram]
    field_simp

theorem momentGroupedBucketLift_nil {p : Nat} (i : Fin (p*p)) : momentGroupedBucketLift [] i = 0 := by
  simp [momentGroupedBucketLift,momentOuterProduct,momentGroupedBucketSum]

theorem momentList_sum_map_sub {α : Type} (xs : List α) (f g : α → Rat) :
    (xs.map fun x => f x - g x).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem mem_momentKeyBucket {α : Type} {k : Nat} {xs : List (Nat × α)} {x : α}
    (h : x ∈ momentKeyBucket k xs) : ∃ y ∈ xs, y.1 = k ∧ y.2 = x := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact ⟨y,(List.mem_filter.mp hy).1,by simpa using (List.mem_filter.mp hy).2,rfl⟩

theorem momentKeyBucket_lengths {α : Type} (rows : List (Nat × α)) (keys : List Nat)
    (hk : keys.Nodup) (hc : rows.map Prod.fst ⊆ keys) :
    (keys.map fun k => ((momentKeyBucket k rows).length : Rat)).sum = rows.length := by
  have h := momentKeyRoster_mass rows keys hk hc
  rw [List.length_flatten,List.map_map] at h
  rw [← h,Nat.cast_list_sum,List.map_map]
  rfl

theorem momentSharedInner_fresh_cross (new old : List (Nat × (Fin 2 → Rat)))
    (hf : ∀ x ∈ new, ∀ y ∈ old, x.1 ≠ y.1) (A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ x ∈ new++old, |x.2 0| ≤ A ∧ |x.2 1| ≤ B) :
    |momentSharedInner (new++old) (finProdFinEquiv (0,1)) -
      momentSharedInner old (finProdFinEquiv (0,1))| ≤ (new.length : Rat)*A*B := by
  by_cases hm : new.length = 0
  · have hnil : new = [] := List.length_eq_zero_iff.mp hm
    subst hnil
    simp
  have hm' : (1 : Rat) ≤ (new.length : Rat) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  let i : Fin (2*2) := finProdFinEquiv (0,1)
  let keys := ((new++old).map Prod.fst).dedup
  have hk : keys.Nodup := List.nodup_dedup _
  have hc : (new++old).map Prod.fst ⊆ keys := fun _ h => List.mem_dedup.mpr h
  have hcn : new.map Prod.fst ⊆ keys := fun _ h => hc (by simp only [List.map_append]; exact List.mem_append_left _ h)
  have hco : old.map Prod.fst ⊆ keys := fun _ h => hc (by simp only [List.map_append]; exact List.mem_append_right _ h)
  let Xn := keys.map fun k => momentKeyBucket k new
  let Xo := keys.map fun k => momentKeyBucket k old
  have hmem (rows : List (Nat × (Fin 2 → Rat))) (hr : ∀ x ∈ rows, x ∈ new++old) :
      ∀ x ∈ (keys.map fun k => momentKeyBucket k rows).flatten, |x 0| ≤ A ∧ |x 1| ≤ B := by
    intro x hx
    obtain ⟨bs,hbs,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hbs
    obtain ⟨y,hy,_,rfl⟩ := mem_momentKeyBucket hx
    exact hb y (hr y hy)
  have hgn := momentGroupedGram_cross_le Xn A B hA hB (hmem new (fun x h => List.mem_append_left _ h))
  have hgo := momentGroupedGram_cross_le Xo A B hA hB (hmem old (fun x h => List.mem_append_right _ h))
  have hln : (Xn.flatten.length : Rat) = new.length := by
    exact_mod_cast momentKeyRoster_mass new keys hk hcn
  have hlo : (Xo.flatten.length : Rat) = old.length := by
    exact_mod_cast momentKeyRoster_mass old keys hk hco
  have hl : ((keys.map fun k => momentKeyBucket k (new++old)).flatten.length : Rat) =
      new.length + old.length := by
    rw [momentKeyRoster_mass _ keys hk hc,List.length_append,Nat.cast_add]
  have hnum : momentGroupedNumerator (keys.map fun k => momentKeyBucket k (new++old)) i =
      momentGroupedNumerator Xn i + momentGroupedNumerator Xo i := by
    unfold momentGroupedNumerator
    simp only [Xn,Xo,List.map_map,Function.comp_def,← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro k _
    rw [momentKeyBucket_append]
    by_cases hn : momentKeyBucket k new = []
    · rw [hn,List.nil_append,momentGroupedBucketLift_nil,zero_add]
    · have ho : momentKeyBucket k old = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y hy
        obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hn
        obtain ⟨x',hx',hxk,rfl⟩ := mem_momentKeyBucket hx
        obtain ⟨y',hy',hyk,rfl⟩ := mem_momentKeyBucket hy
        exact hf x' hx' y' hy' (hxk.trans hyk.symm)
      rw [ho,List.append_nil,momentGroupedBucketLift_nil,add_zero]
  change |momentSharedInner (new++old) i - momentSharedInner old i| ≤ _
  rw [momentSharedInner_roster _ keys hk hc,momentSharedInner_roster _ keys hk hco]
  change |momentGroupedGram _ i - momentGroupedGram Xo i| ≤ _
  set m : Rat := (new.length : Rat)
  set k : Rat := (old.length : Rat)
  set gN := momentGroupedGram Xn i
  set gO := momentGroupedGram Xo i
  have hk' : 0 ≤ k := by positivity
  rw [hln] at hgn
  rw [hlo] at hgo
  rw [momentGroupedGram,hnum,hl,momentGroupedNumerator_eq_mul Xn,momentGroupedNumerator_eq_mul Xo,
    hln,hlo]
  have hpos : 0 < m+k := by linarith
  rw [show (m*gN+k*gO)/(m+k) - gO = m*(gN-gO)/(m+k) by field_simp; ring,abs_div,
    abs_of_pos hpos,div_le_iff₀ hpos,abs_mul,abs_of_pos (by linarith : (0:Rat) < m)]
  have hd : |gN-gO| ≤ m*A*B+k*A*B := (abs_sub _ _).trans (add_le_add hgn hgo)
  calc
    m*|gN-gO| ≤ m*(m*A*B+k*A*B) := mul_le_mul_of_nonneg_left hd (by linarith)
    _ = m*A*B*(m+k) := by ring

/-- The occupied-key Gram under inserted rows that bring only fresh inner
    buckets in every outer group. -/
theorem momentSharedGram_fresh_cross (new old : List (Nat × (Nat × (Fin 2 → Rat))))
    (hf : ∀ x ∈ new, ∀ y ∈ old, x.1 = y.1 → x.2.1 ≠ y.2.1) (A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ x ∈ new++old, |x.2.2 0| ≤ A ∧ |x.2.2 1| ≤ B) :
    |momentSharedGram (new++old) (finProdFinEquiv (0,1)) -
      momentSharedGram old (finProdFinEquiv (0,1))| ≤ (new.length : Rat)*A*B := by
  let i : Fin (2*2) := finProdFinEquiv (0,1)
  let keys := ((new++old).map Prod.fst).dedup
  have hk : keys.Nodup := List.nodup_dedup _
  have hc : (new++old).map Prod.fst ⊆ keys := fun _ h => List.mem_dedup.mpr h
  have hcn : new.map Prod.fst ⊆ keys := fun _ h => hc (by simp only [List.map_append]; exact List.mem_append_left _ h)
  have hco : old.map Prod.fst ⊆ keys := fun _ h => hc (by simp only [List.map_append]; exact List.mem_append_right _ h)
  change |momentSharedGram (new++old) i - momentSharedGram old i| ≤ _
  rw [momentSharedGram_roster _ keys hk hc,momentSharedGram_roster _ keys hk hco,← momentList_sum_map_sub]
  refine (momentAbsListSum_le keys _ (fun k => ((momentKeyBucket k new).length : Rat)*A*B) ?_).trans ?_
  · intro k _
    rw [momentKeyBucket_append]
    apply momentSharedInner_fresh_cross _ _ _ A B hA hB
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y,hy,_,rfl⟩ := mem_momentKeyBucket hx
        exact hb y (List.mem_append_left _ hy)
      · obtain ⟨y,hy,_,rfl⟩ := mem_momentKeyBucket hx
        exact hb y (List.mem_append_right _ hy)
    · intro x hx y hy
      obtain ⟨x',hx',hxk,rfl⟩ := mem_momentKeyBucket hx
      obtain ⟨y',hy',hyk,rfl⟩ := mem_momentKeyBucket hy
      exact hf x' hx' y' hy' (hxk.trans hyk.symm)
  · simp only [mul_assoc]
    rw [List.sum_map_mul_right,momentKeyBucket_lengths new keys hk hcn]

/-! ## Diagonals

A diagonal is a pair whose inner buckets are single rows. Tagging rows with
their positions makes every inner bucket fresh. -/

def momentTag (k : Nat) (xs : List (Nat × (Fin 2 → Rat))) : List (Nat × (Nat × (Fin 2 → Rat))) :=
  (xs.zipIdx k).map fun p => (p.1.1,p.2,p.1.2)

theorem momentTag_append (xs ys : List (Nat × (Fin 2 → Rat))) :
    momentTag 0 (xs++ys) = momentTag 0 xs ++ momentTag xs.length ys := by
  simp [momentTag,List.zipIdx_append]

theorem momentTag_nodup (k : Nat) (xs : List (Nat × (Fin 2 → Rat))) :
    ((momentTag k xs).map fun x => x.2.1).Nodup := by
  have h : (momentTag k xs).map (fun x => x.2.1) = (xs.zipIdx k).map Prod.snd := by
    simp [momentTag,List.map_map,Function.comp_def]
  rw [h,List.zipIdx_map_snd]
  exact List.nodup_range' ..

theorem momentTag_singles (k : Nat) (xs : List (Nat × (Fin 2 → Rat))) :
    (momentTag k xs).map (fun x => [(x.1,x.2.2)]) = xs.map fun x => [x] := by
  conv_rhs => rw [← List.zipIdx_map_fst k xs]
  simp only [momentTag,List.map_map,Function.comp_def]

theorem mem_momentTag {k : Nat} {xs : List (Nat × (Fin 2 → Rat))} {x : Nat × (Nat × (Fin 2 → Rat))}
    (h : x ∈ momentTag k xs) : (x.1,x.2.2) ∈ xs ∧ k ≤ x.2.1 ∧ x.2.1 < k + xs.length := by
  obtain ⟨⟨y,j⟩,hy,rfl⟩ := List.mem_map.mp h
  obtain ⟨h1,h2,h3⟩ := List.mem_zipIdx hy
  refine ⟨?_,h1,h2⟩
  rw [h3]
  exact List.getElem_mem _

theorem momentGroupedOccupied_singles_cross (new old : List (Nat × (Fin 2 → Rat)))
    (A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B) (hb : ∀ x ∈ new++old, |x.2 0| ≤ A ∧ |x.2 1| ≤ B) :
    |momentGroupedOccupied ((new++old).map fun x => [x]) (finProdFinEquiv (0,1)) -
      momentGroupedOccupied (old.map fun x => [x]) (finProdFinEquiv (0,1))| ≤
        (new.length : Rat)*A*B := by
  rw [← momentTag_singles 0 (new++old),← momentSharedGram_unique _ (momentTag_nodup 0 _),
    ← momentTag_singles new.length old,← momentSharedGram_unique _ (momentTag_nodup _ _),
    momentTag_append]
  have hl : ((momentTag 0 new).length : Rat) = new.length := by simp [momentTag]
  rw [← hl]
  apply momentSharedGram_fresh_cross _ _ _ A B hA hB
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hb (x.1,x.2.2) (List.mem_append_left _ (mem_momentTag hx).1)
    · exact hb (x.1,x.2.2) (List.mem_append_right _ (mem_momentTag hx).1)
  · intro x hx y hy _ he
    have h1 := (mem_momentTag hx).2.2
    have h2 := (mem_momentTag hy).2.1
    omega

/-! ## Diagonals on exclusive outer groups

When no changed row shares an outer group with an unchanged row, each
touched group's diagonal is an average over changed rows only: it moves by at
most `2·A·B` (by `A·B` when the products are nonnegative), whatever the
number of rows. -/

/-- One outer group's diagonal: the average product over its rows. -/
def momentDiagonalGroup (g : Nat) (rows : List (Nat × (Fin 2 → Rat))) : Rat :=
  momentGroupedGram ((rows.map fun x => [x]).map (momentPrivacyBucket g)) (finProdFinEquiv (0,1))

theorem momentGroupedOccupied_singles_roster (rows : List (Nat × (Fin 2 → Rat))) (keys : List Nat)
    (hk : keys.Nodup) (hc : rows.map Prod.fst ⊆ keys) :
    momentGroupedOccupied (rows.map fun x => [x]) (finProdFinEquiv (0,1)) =
      (keys.map fun g => momentDiagonalGroup g rows).sum := by
  have hcover : momentGroupedKeys (rows.map fun x => [x]) ⊆ keys := by
    intro g hg
    apply hc
    simpa [momentGroupedKeys] using hg
  unfold momentGroupedOccupied
  rw [← momentGroupedRoster_eq keys hk _ hcover]
  simp [momentGroupedByPrivacyUnit,momentGroupedPooled,momentDiagonalGroup,List.map_map,
    Function.comp_def]

theorem momentGroupedGram_append_empty {p : Nat} (bs es : List (List (Fin p → Rat)))
    (he : ∀ e ∈ es, e = []) (i : Fin (p*p)) :
    momentGroupedGram (bs++es) i = momentGroupedGram bs i := by
  rw [← momentGroupedGram_filter_empty,← momentGroupedGram_filter_empty bs,List.filter_append]
  have : es.filter (fun b => !b.isEmpty) = [] :=
    List.filter_eq_nil_iff.mpr fun e h => by simp [he e h]
  rw [this,List.append_nil]

theorem momentGroupedGram_empty_append {p : Nat} (es bs : List (List (Fin p → Rat)))
    (he : ∀ e ∈ es, e = []) (i : Fin (p*p)) :
    momentGroupedGram (es++bs) i = momentGroupedGram bs i := by
  rw [← momentGroupedGram_filter_empty,← momentGroupedGram_filter_empty bs,List.filter_append]
  have : es.filter (fun b => !b.isEmpty) = [] :=
    List.filter_eq_nil_iff.mpr fun e h => by simp [he e h]
  rw [this,List.nil_append]

theorem momentPrivacyBucket_absent {g : Nat} {ys : List (Nat × (Fin 2 → Rat))} (h : ∀ y ∈ ys, y.1 ≠ g) :
    ∀ e ∈ (ys.map fun x => [x]).map (momentPrivacyBucket g), e = [] := by
  intro e he
  simp only [List.map_map,List.mem_map,Function.comp_def] at he
  obtain ⟨y,hy,rfl⟩ := he
  simp [momentPrivacyBucket,h y hy]

theorem momentDiagonalGroup_append_right {g : Nat} (xs ys : List (Nat × (Fin 2 → Rat)))
    (h : ∀ y ∈ ys, y.1 ≠ g) : momentDiagonalGroup g (xs++ys) = momentDiagonalGroup g xs := by
  unfold momentDiagonalGroup
  rw [List.map_append,List.map_append,momentGroupedGram_append_empty _ _ (momentPrivacyBucket_absent h)]

theorem momentDiagonalGroup_append_left {g : Nat} (xs ys : List (Nat × (Fin 2 → Rat)))
    (h : ∀ x ∈ xs, x.1 ≠ g) : momentDiagonalGroup g (xs++ys) = momentDiagonalGroup g ys := by
  unfold momentDiagonalGroup
  rw [List.map_append,List.map_append,momentGroupedGram_empty_append _ _ (momentPrivacyBucket_absent h)]

/-- Buckets of at most one row: the Gram is an average of products. -/
theorem momentGroupedGram_single_le (bs : List (List (Fin 2 → Rat))) (hs : ∀ b ∈ bs, b.length ≤ 1)
    (A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : ∀ x ∈ bs.flatten, |x 0| ≤ A ∧ |x 1| ≤ B) :
    |momentGroupedGram bs (finProdFinEquiv (0,1))| ≤ A*B := by
  have hnum : |momentGroupedNumerator bs (finProdFinEquiv (0,1))| ≤ (bs.flatten.length : Rat)*(A*B) := by
    unfold momentGroupedNumerator
    refine (momentAbsListSum_le bs _ (fun b => (b.length : Rat)*(A*B)) ?_).trans (le_of_eq ?_)
    · intro b hb
      match b, hs b hb with
      | [], _ => simp [momentGroupedBucketLift_nil]
      | [v], _ =>
        have hv := hx v (List.mem_flatten.mpr ⟨[v],hb,by simp⟩)
        simp only [momentGroupedBucketLift,momentOuterProduct,momentGroupedBucketSum,
          Equiv.symm_apply_apply,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
          abs_mul,List.length_singleton,Nat.cast_one,one_mul]
        exact mul_le_mul hv.1 hv.2 (abs_nonneg _) hA
    · rw [List.length_flatten,Nat.cast_list_sum,List.map_map,← List.sum_map_mul_right]
      rfl
  by_cases hz : bs.flatten.length = 0
  · rw [momentGroupedGram,hz,Nat.cast_zero,div_zero,abs_zero]
    exact mul_nonneg hA hB
  · have hpos : (0 : Rat) < bs.flatten.length := by exact_mod_cast Nat.pos_of_ne_zero hz
    rw [momentGroupedGram,abs_div,abs_of_pos hpos,div_le_iff₀ hpos,mul_comm (A*B)]
    exact hnum

theorem momentGroupedGram_single_nonneg (bs : List (List (Fin 2 → Rat))) (hs : ∀ b ∈ bs, b.length ≤ 1)
    (hx : ∀ x ∈ bs.flatten, 0 ≤ x 0 * x 1) :
    0 ≤ momentGroupedGram bs (finProdFinEquiv (0,1)) := by
  unfold momentGroupedGram momentGroupedNumerator
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply List.sum_nonneg
  intro q hq
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
  match b, hs b hb with
  | [], _ => simp [momentGroupedBucketLift_nil]
  | [v], _ =>
    simpa [momentGroupedBucketLift,momentOuterProduct,momentGroupedBucketSum] using
      hx v (List.mem_flatten.mpr ⟨[v],hb,by simp⟩)

theorem momentDiagonalGroup_buckets (g : Nat) (rows : List (Nat × (Fin 2 → Rat))) :
    ∀ b ∈ (rows.map fun x => [x]).map (momentPrivacyBucket g), b.length ≤ 1 := by
  intro b hb
  simp only [List.map_map,List.mem_map,Function.comp_def] at hb
  obtain ⟨y,_,rfl⟩ := hb
  unfold momentPrivacyBucket
  by_cases h : y.1 = g <;> simp [h]

theorem momentDiagonalGroup_flatten {g : Nat} {rows : List (Nat × (Fin 2 → Rat))} {v : Fin 2 → Rat}
    (h : v ∈ ((rows.map fun x => [x]).map (momentPrivacyBucket g)).flatten) : ∃ x ∈ rows, x.2 = v := by
  obtain ⟨b,hb,hv⟩ := List.mem_flatten.mp h
  simp only [List.map_map,List.mem_map,Function.comp_def] at hb
  obtain ⟨y,hy,rfl⟩ := hb
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
  simp only [List.mem_filter,List.mem_singleton] at hz
  exact ⟨y,hy,by rw [hz.1]⟩

/-- Two edits of an exclusive table: every touched outer group holds changed
    rows only, so each moves by at most `κ`. -/
theorem momentGroupedOccupied_exclusive (a b c : List (Nat × (Fin 2 → Rat)))
    (hex : ∀ x ∈ a++b, ∀ y ∈ c, x.1 ≠ y.1) (κ : Rat) (hκ : 0 ≤ κ)
    (hd : ∀ g, |momentDiagonalGroup g a - momentDiagonalGroup g b| ≤ κ) :
    |momentGroupedOccupied ((a++c).map fun x => [x]) (finProdFinEquiv (0,1)) -
      momentGroupedOccupied ((b++c).map fun x => [x]) (finProdFinEquiv (0,1))| ≤
        (((a++b).map Prod.fst).dedup.length : Rat)*κ := by
  let S := ((a++b).map Prod.fst).dedup
  let K := ((a++b++c).map Prod.fst).dedup
  have hk : K.Nodup := List.nodup_dedup _
  have hca : (a++c).map Prod.fst ⊆ K := by
    intro g h; apply List.mem_dedup.mpr; simp only [List.map_append,List.mem_append] at h ⊢; tauto
  have hcb : (b++c).map Prod.fst ⊆ K := by
    intro g h; apply List.mem_dedup.mpr; simp only [List.map_append,List.mem_append] at h ⊢; tauto
  rw [momentGroupedOccupied_singles_roster _ K hk hca,momentGroupedOccupied_singles_roster _ K hk hcb,
    ← momentList_sum_map_sub]
  refine (momentAbsListSum_le K _ (fun g => if g ∈ S then κ else 0) ?_).trans ?_
  · intro g _
    by_cases hg : g ∈ S
    · rw [ite_eq_left hg]
      have hc : ∀ y ∈ c, y.1 ≠ g := by
        intro y hy he
        obtain ⟨x,hx,hxg⟩ := List.mem_map.mp (List.mem_dedup.mp hg)
        exact hex x hx y hy (hxg.trans he.symm)
      rw [momentDiagonalGroup_append_right _ _ hc,momentDiagonalGroup_append_right _ _ hc]
      exact hd g
    · rw [ite_eq_right hg]
      have ha : ∀ x ∈ a, x.1 ≠ g := fun x hx he =>
        hg (List.mem_dedup.mpr (List.mem_map.mpr ⟨x,List.mem_append_left _ hx,he⟩))
      have hb : ∀ x ∈ b, x.1 ≠ g := fun x hx he =>
        hg (List.mem_dedup.mpr (List.mem_map.mpr ⟨x,List.mem_append_right _ hx,he⟩))
      rw [momentDiagonalGroup_append_left _ _ ha,momentDiagonalGroup_append_left _ _ hb,sub_self,abs_zero]
  · have hsum (ks : List Nat) : (ks.map fun g => if g ∈ S then κ else 0).sum =
        ((ks.filter fun g => decide (g ∈ S)).length : Rat)*κ := by
      induction ks with
      | nil => simp
      | cons k ks ih =>
        by_cases h : k ∈ S
        · simp [h,ih]; ring
        · simp [h,ih]
    rw [hsum]
    apply mul_le_mul_of_nonneg_right _ hκ
    have hl : (K.filter fun g => decide (g ∈ S)).length ≤ S.length :=
      (hk.filter _).length_le_of_subset fun g h => by simpa using (List.mem_filter.mp h).2
    exact_mod_cast hl

/-! ## Values on keyed rows -/

/-- Keyed rows: key lanes and decoded coordinate values. -/
abbrev MomentTermRows := List (List Nat × (Nat → Rat))

theorem momentFinRange_map {α β : Type} (rs : List α) (f : α → β) :
    (List.finRange rs.length).map (fun i => f rs[i]) = rs.map f := by
  apply List.ext_getElem <;> simp

def momentPairRows (g h : List Nat) (l r : List MomentFactor) (rs : MomentTermRows) :
    List (Nat × (Nat × (Fin 2 → Rat))) :=
  rs.map fun row => (Encodable.encode (momentGroupKey g row.1),Encodable.encode (momentGroupKey h row.1),
    momentTermFeature l r row.2)

def momentDiagonalRows (g : List Nat) (l r : List MomentFactor) (rs : MomentTermRows) :
    List (Nat × (Fin 2 → Rat)) :=
  rs.map fun row => (Encodable.encode (momentGroupKey g row.1),momentTermFeature l r row.2)

theorem momentTermValue_rows_pair (g h : List Nat) (l r : List MomentFactor) (rs : MomentTermRows) :
    momentTermValue (MomentTermData.ofRows rs) .rows (.keys g) (.keys h) ⟨.rows,none⟩ l r =
      momentSharedGram (momentPairRows g h l r rs) (finProdFinEquiv (0,1)) := by
  rw [momentTermValue_gram]
  congr 1
  exact momentFinRange_map rs fun row => (Encodable.encode (momentGroupKey g row.1),
    Encodable.encode (momentGroupKey h row.1),momentTermFeature l r row.2)

theorem momentTermValue_rows_diagonal (g : List Nat) (l r : List MomentFactor) (rs : MomentTermRows) :
    momentTermValue (MomentTermData.ofRows rs) .rows (.keys g) .singleton ⟨.rows,none⟩ l r =
      momentGroupedOccupied ((momentDiagonalRows g l r rs).map fun x => [x]) (finProdFinEquiv (0,1)) := by
  have hn : (((MomentTermData.ofRows rs).gramRows (.keys g) .singleton l r).map fun x => x.2.1).Nodup := by
    simp only [MomentTermData.gramRows,List.map_map,Function.comp_def,MomentTermGroup.at]
    exact (List.nodup_finRange _).map fun a b h => Fin.ext (by simpa using Encodable.encode_injective h)
  rw [momentTermValue_gram,momentSharedGram_unique _ hn]
  congr 1
  simp only [MomentTermData.gramRows,List.map_map,Function.comp_def,momentDiagonalRows]
  exact momentFinRange_map rs fun row => [(Encodable.encode (momentGroupKey g row.1),
    momentTermFeature l r row.2)]

theorem momentTermValue_rows_row (h : MomentTermGroup) (l r : List MomentFactor) (rs : MomentTermRows) :
    momentTermValue (MomentTermData.ofRows rs) .rows .singleton h ⟨.rows,none⟩ l r =
      (rs.map fun row => momentRowProduct row.2 (l++r)).sum := by
  rw [momentTermValue_outerSingleton _ _ _ _ _ _ rfl (Or.inl rfl)]
  unfold momentTermRow
  simp only [MomentTermSample.unit,ite_true,MomentTermSample.rows_product]
  rw [← List.sum_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map rs fun row => momentRowProduct row.2 (l++r)

/-! ## Closeness of decoded rows

The bounds read only key columns, so closeness carries over from keyed rows
to any rows with the same keys, such as decoded or derived rows. -/

/-- The key columns of decoded rows, as keyed rows without values. -/
def MomentTermRows.keyed (X : MomentTermRows) : List MomentKeyedRow := X.map fun r => (r.1,#[])

theorem momentGroupCount_keys (lanes : List Nat) (D : List MomentKeyedRow) (r : MomentKeyedRow) :
    momentGroupCount lanes D r = (D.map Prod.fst).countP fun k => decide (momentGroupKey lanes k = momentGroupKey lanes r.1) := by
  unfold momentGroupCount
  rw [List.countP_map]
  rfl

theorem momentBoundsHold_congr {bs : List MomentBound} {D D' : List MomentKeyedRow}
    (h : D.map Prod.fst = D'.map Prod.fst) (hd : momentBoundsHold bs D) : momentBoundsHold bs D' := by
  intro q hq
  refine ⟨fun k hk r hr => ?_,fun k hk => ?_⟩
  · have hm : r.1 ∈ D.map Prod.fst := h ▸ List.mem_map_of_mem hr
    obtain ⟨s,hs,he⟩ := List.mem_map.mp hm
    have := (hd q hq).1 k hk s hs
    rw [momentGroupCount_keys,he] at this
    rwa [momentGroupCount_keys,← h]
  · have := (hd q hq).2 k hk
    have he : (D.map fun s => momentGroupKey q.lanes s.1) = (D'.map fun s => momentGroupKey q.lanes s.1) := by
      have h1 : (D.map fun s => momentGroupKey q.lanes s.1) = (D.map Prod.fst).map (momentGroupKey q.lanes) := by
        simp [Function.comp_def]
      have h2 : (D'.map fun s => momentGroupKey q.lanes s.1) = (D'.map Prod.fst).map (momentGroupKey q.lanes) := by
        simp [Function.comp_def]
      rw [h1,h2,h]
    unfold momentGroupsTouched at this ⊢
    rwa [← he]

theorem momentBoundsExclusive_congr {bs : List MomentBound} {c c' D D' : List MomentKeyedRow}
    (hc : c.map Prod.fst = c'.map Prod.fst) (hD : D.map Prod.fst = D'.map Prod.fst)
    (he : momentBoundsExclusive bs c D) : momentBoundsExclusive bs c' D' := by
  intro q hq hqe r hr s hs
  obtain ⟨r',hr',her⟩ := List.mem_map.mp (hD ▸ List.mem_map_of_mem hr : r.1 ∈ D.map Prod.fst)
  obtain ⟨s',hs',hes⟩ := List.mem_map.mp (hc ▸ List.mem_map_of_mem hs : s.1 ∈ c.map Prod.fst)
  rw [← her,← hes]
  exact he q hq hqe r' hr' s' hs'

/-- Decoded rows close under the bounds: a split of rows whose keys satisfy
    the bounds and keep exclusive groups apart. -/
def MomentRowsClose (X Y : MomentTermRows) (bs : List MomentBound) : Prop :=
  ∃ c a b : MomentTermRows, X.Perm (c ++ a) ∧ Y.Perm (c ++ b) ∧
    momentBoundsHold bs (MomentTermRows.keyed (a ++ b)) ∧
    momentBoundsExclusive bs (MomentTermRows.keyed c) (MomentTermRows.keyed (a ++ b))

theorem MomentBoundsClose.rows {x y : List MomentKeyedRow} {bs : List MomentBound}
    (h : MomentBoundsClose x y bs) (φ : MomentKeyedRow → Nat → Rat) :
    MomentRowsClose (x.map fun row => (row.1,φ row)) (y.map fun row => (row.1,φ row)) bs := by
  obtain ⟨c,a,b,hx,hy,hd,he⟩ := h
  let dec : MomentKeyedRow → List Nat × (Nat → Rat) := fun row => (row.1,φ row)
  have hk (D : List MomentKeyedRow) : D.map Prod.fst = (MomentTermRows.keyed (D.map dec)).map Prod.fst := by
    simp [MomentTermRows.keyed,dec,Function.comp_def]
  refine ⟨c.map dec,a.map dec,b.map dec,?_,?_,?_,?_⟩
  · rw [← List.map_append]; exact hx.map dec
  · rw [← List.map_append]; exact hy.map dec
  · rw [← List.map_append]; exact momentBoundsHold_congr (hk _) hd
  · rw [← List.map_append]; exact momentBoundsExclusive_congr (hk _) (hk _) he

theorem MomentRowsClose.total_le {bs : List MomentBound} {a b : MomentTermRows}
    (hd : momentBoundsHold bs (MomentTermRows.keyed (a ++ b))) {T : Nat} (hT : momentTotal? bs = some T) :
    (a.length : Rat) + b.length ≤ T := by
  have := momentTotal_le hd hT
  simp only [MomentTermRows.keyed,List.length_map,List.length_append] at this
  exact_mod_cast this

theorem momentRowsExclusive_holds {bs : List MomentBound} {c D : MomentTermRows}
    (h : momentBoundsExclusive bs (MomentTermRows.keyed c) (MomentTermRows.keyed D)) {lanes : List Nat}
    (he : momentExclusive bs lanes = true) :
    ∀ r ∈ D, ∀ s ∈ c, momentGroupKey lanes r.1 ≠ momentGroupKey lanes s.1 := by
  intro r hr s hs
  exact momentExclusive_holds h he (r.1,#[]) (List.mem_map_of_mem hr) (s.1,#[]) (List.mem_map_of_mem hs)

/-! ## One term -/

/-- The insertion factor: 1 when the outer or the inner group is a singleton,
    or when the outer and inner key columns together contain an exclusive
    grouping (every inserted row then lands in an empty bucket); 3 otherwise. -/
def MomentStatTerm.factor (t : MomentStatTerm) (bs : List MomentBound) : Rat :=
  match t.outer, t.inner with
  | .keys g, .keys h => if momentExclusive bs (g++h) then 1 else 3
  | _, _ => 1

theorem MomentStatTerm.factor_nonneg (t : MomentStatTerm) (bs : List MomentBound) : 0 ≤ t.factor bs := by
  unfold MomentStatTerm.factor
  split
  · split <;> norm_num
  · norm_num

/-- What the bound is charged for: the total `T` of changed rows, or for a
    diagonal on exclusive outer groups `c·G` when smaller, with `G` the groups
    touched and `c = 1` when left = right (products are then nonnegative),
    else 2. -/
def MomentStatTerm.reach (t : MomentStatTerm) (bs : List MomentBound) (T : Nat) : Rat :=
  match t.outer, t.inner with
  | .keys g, .singleton =>
    match momentExclusive bs g, momentGroups? bs g with
    | true, some G => min (T : Rat) ((if t.left = t.right then 1 else 2)*(G : Rat))
    | _, _ => T
  | _, _ => T

theorem MomentStatTerm.reach_nonneg (t : MomentStatTerm) (bs : List MomentBound) (T : Nat) :
    0 ≤ t.reach bs T := by
  unfold MomentStatTerm.reach
  split
  · split
    · exact le_min (Nat.cast_nonneg _) (mul_nonneg (by split <;> norm_num) (Nat.cast_nonneg _))
    · exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _

/-- How far the term moves between tables close under the bounds, when every
    row has `|left| ≤ A` and `|right| ≤ B`. Only raw rows with unweighted mass
    counted over raw rows are covered. -/
def MomentStatTerm.radius? (t : MomentStatTerm) (bs : List MomentBound) (A B : Rat) : Option Rat :=
  if t.sample = .rows ∧ t.mass = ⟨.rows,none⟩ then
    (momentTotal? bs).map fun T : Nat => t.factor bs*t.reach bs T*A*B
  else none

def MomentStatTerm.rowsValue (t : MomentStatTerm) (rs : MomentTermRows) : Rat :=
  t.value (MomentTermData.ofRows rs)

theorem MomentStatTerm.rowsValue_perm (t : MomentStatTerm) (hs : t.sample = .rows)
    (hm : t.mass = ⟨.rows,none⟩) {xs ys : MomentTermRows} (hp : xs.Perm ys) :
    t.rowsValue xs = t.rowsValue ys := by
  rcases t with ⟨s,g,h,l,r,m,c⟩
  simp only at hs hm
  subst hs hm
  simp only [MomentStatTerm.rowsValue,MomentStatTerm.value]
  cases g with
  | singleton =>
    rw [momentTermValue_rows_row,momentTermValue_rows_row]
    exact (hp.map _).sum_eq
  | keys g =>
    cases h with
    | singleton =>
      rw [momentTermValue_rows_diagonal,momentTermValue_rows_diagonal]
      exact momentGroupedOccupied_perm _ _ ((hp.map _).map _) _
    | keys h =>
      rw [momentTermValue_rows_pair,momentTermValue_rows_pair]
      exact momentSharedGram_perm _ _ (hp.map _) _

theorem momentGroupKey_append (g h keys : List Nat) :
    momentGroupKey (g++h) keys = momentGroupKey g keys ++ momentGroupKey h keys := by
  simp [momentGroupKey]

theorem MomentStatTerm.rowsValue_insert (t : MomentStatTerm) (bs : List MomentBound)
    (hs : t.sample = .rows) (hm : t.mass = ⟨.rows,none⟩) (new old : MomentTermRows)
    (A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ row ∈ new++old, |momentRowProduct row.2 t.left| ≤ A ∧ |momentRowProduct row.2 t.right| ≤ B)
    (hf : ∀ g h, t.outer = .keys g → t.inner = .keys h → momentExclusive bs (g++h) = true →
      ∀ x ∈ new, ∀ y ∈ old, momentGroupKey (g++h) x.1 ≠ momentGroupKey (g++h) y.1) :
    |t.rowsValue (new++old) - t.rowsValue old| ≤ t.factor bs*new.length*A*B := by
  rcases t with ⟨s,g,h,l,r,m,c⟩
  simp only at hs hm hb hf
  subst hs hm
  have hfeat (rs : MomentTermRows) (hr : ∀ row ∈ rs, row ∈ new++old) (v : Fin 2 → Rat)
      (hv : ∃ row ∈ rs, momentTermFeature l r row.2 = v) : |v 0| ≤ A ∧ |v 1| ≤ B := by
    obtain ⟨row,hrow,rfl⟩ := hv
    simpa [momentTermFeature] using hb row (hr row hrow)
  simp only [MomentStatTerm.rowsValue,MomentStatTerm.value,MomentStatTerm.factor]
  cases g with
  | singleton =>
    rw [momentTermValue_rows_row,momentTermValue_rows_row,List.map_append,List.sum_append,
      add_sub_cancel_right]
    refine (momentAbsListSum_le new _ (fun _ => A*B) ?_).trans (le_of_eq ?_)
    · intro row hrow
      rw [momentRowProduct_append,abs_mul]
      have h := hb row (List.mem_append_left _ hrow)
      exact mul_le_mul h.1 h.2 (abs_nonneg _) hA
    · simp [List.sum_replicate,nsmul_eq_mul,mul_assoc]
  | keys g =>
    cases h with
    | singleton =>
      rw [momentTermValue_rows_diagonal,momentTermValue_rows_diagonal,momentDiagonalRows,
        List.map_append]
      refine (momentGroupedOccupied_singles_cross (momentDiagonalRows g l r new)
        (momentDiagonalRows g l r old) A B hA hB ?_).trans (le_of_eq (by simp [momentDiagonalRows]))
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hx
        exact hfeat [row] (fun _ h => by simp at h; exact h ▸ List.mem_append_left _ hrow) _ ⟨row,by simp,rfl⟩
      · obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hx
        exact hfeat [row] (fun _ h => by simp at h; exact h ▸ List.mem_append_right _ hrow) _ ⟨row,by simp,rfl⟩
    | keys h =>
      rw [momentTermValue_rows_pair,momentTermValue_rows_pair,momentPairRows,List.map_append]
      have hbound : ∀ x ∈ momentPairRows g h l r new ++ momentPairRows g h l r old,
          |x.2.2 0| ≤ A ∧ |x.2.2 1| ≤ B := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hx
          exact hfeat [row] (fun _ h => by simp at h; exact h ▸ List.mem_append_left _ hrow) _ ⟨row,by simp,rfl⟩
        · obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hx
          exact hfeat [row] (fun _ h => by simp at h; exact h ▸ List.mem_append_right _ hrow) _ ⟨row,by simp,rfl⟩
      have hl : (momentPairRows g h l r new).length = new.length := by simp [momentPairRows]
      by_cases he : momentExclusive bs (g++h) = true
      · refine (momentSharedGram_fresh_cross (momentPairRows g h l r new)
          (momentPairRows g h l r old) ?_ A B hA hB hbound).trans (le_of_eq (by simp [hl,he]))
        intro x hx y hy h1 h2
        obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hx
        obtain ⟨row',hrow',rfl⟩ := List.mem_map.mp hy
        apply hf g h rfl rfl he row hrow row' hrow'
        rw [momentGroupKey_append,momentGroupKey_append,Encodable.encode_injective h1,
          Encodable.encode_injective h2]
      · refine (momentSharedGram_append_cross (momentPairRows g h l r new)
          (momentPairRows g h l r old) A B hA hB
          (fun x hx => hbound x (List.mem_append_left _ hx))
          (fun x hx => hbound x (List.mem_append_right _ hx))).trans (le_of_eq (by simp [hl,he]))

/-- Through the unchanged rows: each side's changed rows are inserted. -/
theorem MomentStatTerm.close_le_total (t : MomentStatTerm) (bs : List MomentBound)
    {X Y : MomentTermRows} (hxy : MomentRowsClose X Y bs)
    (A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ row ∈ X++Y, |momentRowProduct row.2 t.left| ≤ A ∧ |momentRowProduct row.2 t.right| ≤ B)
    (hs : t.sample = .rows) (hm : t.mass = ⟨.rows,none⟩) {T : Nat} (hT : momentTotal? bs = some T) :
    |t.rowsValue X - t.rowsValue Y| ≤ t.factor bs*T*A*B := by
  obtain ⟨c,a,b,hx,hy,hd,he⟩ := hxy
  have hlen := MomentRowsClose.total_le hd hT
  have hmx : ∀ row ∈ c++a, row ∈ X++Y := fun row h => List.mem_append_left _ (hx.mem_iff.mpr h)
  have hmy : ∀ row ∈ c++b, row ∈ X++Y := fun row h => List.mem_append_right _ (hy.mem_iff.mpr h)
  have hins (u : MomentTermRows) (hu : ∀ row ∈ u, row ∈ a++b) (hm' : ∀ row ∈ u++c, row ∈ X++Y) :
      |t.rowsValue (u ++ c) - t.rowsValue c| ≤ t.factor bs*u.length*A*B :=
    t.rowsValue_insert bs hs hm u c A B hA hB (fun row hrow => hb row (hm' row hrow))
      (fun _ _ _ _ hex r hr s hs' => momentRowsExclusive_holds he hex r (hu r hr) s hs')
  have hpx : t.rowsValue X = t.rowsValue (a ++ c) := t.rowsValue_perm hs hm (hx.trans List.perm_append_comm)
  have hpy : t.rowsValue Y = t.rowsValue (b ++ c) := t.rowsValue_perm hs hm (hy.trans List.perm_append_comm)
  have ha := hins a (fun r h => List.mem_append_left _ h)
    (fun r h => hmx r ((List.perm_append_comm).mem_iff.mp h))
  have hb' := hins b (fun r h => List.mem_append_right _ h)
    (fun r h => hmy r ((List.perm_append_comm).mem_iff.mp h))
  rw [hpx,hpy]
  have hf := t.factor_nonneg bs
  calc
    _ ≤ |t.rowsValue (a ++ c) - t.rowsValue c| + |t.rowsValue (b ++ c) - t.rowsValue c| := by
          have h := abs_sub_le (t.rowsValue (a ++ c)) (t.rowsValue c) (t.rowsValue (b ++ c))
          rwa [abs_sub_comm (t.rowsValue c)] at h
    _ ≤ t.factor bs*a.length*A*B + t.factor bs*b.length*A*B := add_le_add ha hb'
    _ = t.factor bs*(a.length+b.length)*(A*B) := by ring
    _ ≤ t.factor bs*T*(A*B) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlen hf) (mul_nonneg hA hB)
    _ = _ := by ring

theorem momentGroupsTouched_encode (g : List Nat) (D : List MomentKeyedRow) :
    ((D.map fun row => Encodable.encode (momentGroupKey g row.1)).dedup.length) =
      momentGroupsTouched g D := by
  unfold momentGroupsTouched
  have h : (D.map fun row => Encodable.encode (momentGroupKey g row.1)) =
      (D.map fun row => momentGroupKey g row.1).map Encodable.encode := by
    simp [List.map_map,Function.comp_def]
  rw [h,List.dedup_map_of_injective Encodable.encode_injective,List.length_map]

/-- A diagonal on exclusive outer groups: each touched group moves by at most
    `2·A·B`, or `A·B` when left = right. -/
theorem MomentStatTerm.close_le_groups (t : MomentStatTerm) (bs : List MomentBound)
    {X Y : MomentTermRows} (hxy : MomentRowsClose X Y bs)
    (A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ row ∈ X++Y, |momentRowProduct row.2 t.left| ≤ A ∧ |momentRowProduct row.2 t.right| ≤ B)
    (hs : t.sample = .rows) (hm : t.mass = ⟨.rows,none⟩) {g : List Nat} (hg : t.outer = .keys g)
    (hh : t.inner = .singleton) (he : momentExclusive bs g = true) {G : Nat}
    (hG : momentGroups? bs g = some G) :
    |t.rowsValue X - t.rowsValue Y| ≤ (if t.left = t.right then 1 else 2)*(G : Rat)*A*B := by
  rcases t with ⟨s,g',h,l,r,m,c'⟩
  simp only at hs hm hg hh hb ⊢
  subst hs hm hg hh
  obtain ⟨c,a,b,hx,hy,hd,hex⟩ := hxy
  let D (u : MomentTermRows) := momentDiagonalRows g l r u
  have hval (u : MomentTermRows) : momentTermValue (MomentTermData.ofRows u) .rows (.keys g)
      .singleton ⟨.rows,none⟩ l r = momentGroupedOccupied ((D u).map fun x => [x]) (finProdFinEquiv (0,1)) :=
    momentTermValue_rows_diagonal g l r _
  have hpx : momentTermValue (MomentTermData.ofRows X) .rows (.keys g) .singleton ⟨.rows,none⟩ l r =
      momentGroupedOccupied ((D a ++ D c).map fun x => [x]) (finProdFinEquiv (0,1)) := by
    rw [hval]
    apply momentGroupedOccupied_perm
    exact ((((hx.trans List.perm_append_comm).map _).map _).trans (by simp [D,momentDiagonalRows]))
  have hpy : momentTermValue (MomentTermData.ofRows Y) .rows (.keys g) .singleton ⟨.rows,none⟩ l r =
      momentGroupedOccupied ((D b ++ D c).map fun x => [x]) (finProdFinEquiv (0,1)) := by
    rw [hval]
    apply momentGroupedOccupied_perm
    exact ((((hy.trans List.perm_append_comm).map _).map _).trans (by simp [D,momentDiagonalRows]))
  simp only [MomentStatTerm.rowsValue,MomentStatTerm.value]
  rw [hpx,hpy]
  have hmemD {u : MomentTermRows} {v : Nat × (Fin 2 → Rat)} (hv : v ∈ D u) :
      ∃ row ∈ u, v = (Encodable.encode (momentGroupKey g row.1),momentTermFeature l r row.2) := by
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hv
    exact ⟨row,hrow,rfl⟩
  have hrows (row : List Nat × (Nat → Rat)) (h : row ∈ a ∨ row ∈ b) : row ∈ X++Y := by
    rcases h with h | h
    · exact List.mem_append_left _ (hx.mem_iff.mpr (List.mem_append_right _ h))
    · exact List.mem_append_right _ (hy.mem_iff.mpr (List.mem_append_right _ h))
  have hgroup (u : MomentTermRows) (hu : ∀ row ∈ u, row ∈ a ∨ row ∈ b) (k : Nat) :
      |momentDiagonalGroup k (D u)| ≤ A*B ∧ (l = r → 0 ≤ momentDiagonalGroup k (D u)) := by
    have hv (v : Fin 2 → Rat) (h : v ∈ (((D u).map fun x => [x]).map (momentPrivacyBucket k)).flatten) :
        ∃ row ∈ u, v = momentTermFeature l r row.2 := by
      obtain ⟨w,hw,rfl⟩ := momentDiagonalGroup_flatten h
      obtain ⟨row,hrow,rfl⟩ := hmemD hw
      exact ⟨row,hrow,rfl⟩
    refine ⟨momentGroupedGram_single_le _ (momentDiagonalGroup_buckets _ _) A B hA hB ?_,fun hlr => ?_⟩
    · intro v h
      obtain ⟨row,hrow,rfl⟩ := hv v h
      simpa [momentTermFeature] using hb row (hrows row (hu row hrow))
    · apply momentGroupedGram_single_nonneg _ (momentDiagonalGroup_buckets _ _)
      intro v h
      obtain ⟨row,_,rfl⟩ := hv v h
      subst hlr
      simpa [momentTermFeature] using mul_self_nonneg (momentRowProduct row.2 l)
  have hκ : 0 ≤ (if l = r then 1 else 2)*(A*B) := mul_nonneg (by split <;> norm_num) (mul_nonneg hA hB)
  have hd' : ∀ k, |momentDiagonalGroup k (D a) - momentDiagonalGroup k (D b)| ≤
      (if l = r then 1 else 2)*(A*B) := by
    intro k
    have h1 := hgroup a (fun row h => Or.inl h) k
    have h2 := hgroup b (fun row h => Or.inr h) k
    split
    · next hlr =>
      have p1 := h1.2 hlr
      have p2 := h2.2 hlr
      have q1 := (abs_le.mp h1.1).2
      have q2 := (abs_le.mp h2.1).2
      rw [abs_le]
      constructor <;> linarith
    · calc
        _ ≤ |momentDiagonalGroup k (D a)| + |momentDiagonalGroup k (D b)| := abs_sub _ _
        _ ≤ A*B + A*B := add_le_add h1.1 h2.1
        _ = _ := by ring
  have hexD : ∀ v ∈ D a ++ D b, ∀ w ∈ D c, v.1 ≠ w.1 := by
    intro v hv w hw heq
    have hv' : ∃ row ∈ a++b, v.1 = Encodable.encode (momentGroupKey g row.1) := by
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨row,hrow,rfl⟩ := hmemD hv
        exact ⟨row,List.mem_append_left _ hrow,rfl⟩
      · obtain ⟨row,hrow,rfl⟩ := hmemD hv
        exact ⟨row,List.mem_append_right _ hrow,rfl⟩
    obtain ⟨row,hrow,hv1⟩ := hv'
    obtain ⟨srow,hsrow,rfl⟩ := hmemD hw
    exact momentRowsExclusive_holds hex he row hrow srow hsrow
      (Encodable.encode_injective (hv1.symm.trans heq))
  have hmain := momentGroupedOccupied_exclusive (D a) (D b) (D c) hexD _ hκ hd'
  have hS : (((D a ++ D b).map Prod.fst).dedup.length : Rat) ≤ G := by
    have he' : (D a ++ D b).map Prod.fst =
        (MomentTermRows.keyed (a++b)).map fun row => Encodable.encode (momentGroupKey g row.1) := by
      simp [D,momentDiagonalRows,MomentTermRows.keyed,List.map_map,Function.comp_def]
    rw [he',momentGroupsTouched_encode]
    exact_mod_cast momentGroups_le hd hG
  refine hmain.trans ?_
  calc
    _ ≤ (G : Rat)*((if l = r then 1 else 2)*(A*B)) := mul_le_mul_of_nonneg_right hS hκ
    _ = _ := by ring

/-- **One statistic under the bounds distance.** Close decoded rows give term
    values within the radius. -/
theorem MomentStatTerm.close_le_rows (t : MomentStatTerm) (bs : List MomentBound)
    {X Y : MomentTermRows} (hxy : MomentRowsClose X Y bs)
    (A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ row ∈ X++Y, |momentRowProduct row.2 t.left| ≤ A ∧ |momentRowProduct row.2 t.right| ≤ B)
    {ρ : Rat} (hr : t.radius? bs A B = some ρ) :
    |t.rowsValue X - t.rowsValue Y| ≤ ρ := by
  unfold MomentStatTerm.radius? at hr
  split at hr
  · next hsm =>
    obtain ⟨hs,hm⟩ := hsm
    obtain ⟨T,hT,rfl⟩ := Option.map_eq_some_iff.mp hr
    have htot := t.close_le_total bs hxy A B hA hB hb hs hm hT
    have hAB := mul_nonneg hA hB
    have hgen (hreach : t.reach bs T = T) :
        |t.rowsValue X - t.rowsValue Y| ≤ t.factor bs*t.reach bs T*A*B := by
      rw [hreach]; exact htot
    rcases t with ⟨s,g,h,l,r,m,c'⟩
    cases g with
    | singleton => exact hgen rfl
    | keys g =>
      cases h with
      | keys h => exact hgen rfl
      | singleton =>
        simp only [MomentStatTerm.reach,MomentStatTerm.factor] at htot ⊢
        split
        · next he hG =>
          have hgrp := MomentStatTerm.close_le_groups ⟨s,.keys g,.singleton,l,r,m,c'⟩ bs hxy A B hA hB hb
            hs hm rfl rfl he hG
          simp only at hgrp
          rw [one_mul,mul_assoc,min_mul_of_nonneg _ _ hAB]
          refine le_min ?_ ?_
          · simpa [mul_assoc] using htot
          · simpa [mul_assoc] using hgrp
        · simpa using htot
  · exact absurd hr (by simp)

/-- The same on keyed rows decoded row by row. -/
theorem MomentStatTerm.close_le (t : MomentStatTerm) (bs : List MomentBound)
    (φ : MomentKeyedRow → Nat → Rat) {x y : List MomentKeyedRow} (hxy : MomentBoundsClose x y bs)
    (A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ row ∈ x++y, |momentRowProduct (φ row) t.left| ≤ A ∧ |momentRowProduct (φ row) t.right| ≤ B)
    {ρ : Rat} (hr : t.radius? bs A B = some ρ) :
    |t.rowsValue (x.map fun row => (row.1,φ row)) - t.rowsValue (y.map fun row => (row.1,φ row))| ≤ ρ := by
  refine t.close_le_rows bs (hxy.rows φ) A B hA hB ?_ hr
  intro row hrow
  rw [← List.map_append] at hrow
  obtain ⟨row',hrow',rfl⟩ := List.mem_map.mp hrow
  exact hb row' hrow'

end OpenDP
