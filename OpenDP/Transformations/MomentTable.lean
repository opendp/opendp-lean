module

public import OpenDP.Transformations.MomentBatchReference
public import Mathlib.Data.List.Dedup
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card

@[expose] public section

set_option warningAsError true

namespace OpenDP

/-! # The moment table and the bounds distance

The one moment input is a table: the packed row batch with no unit
boundaries. A person, if there is one, is an ordinary key column.

* The **domain** holds the schema, the field domain, a row cap and public
  invariants (key ranges on index lanes, group-length tables). Membership
  checks only these public facts.
* The **distance** is a set of contribution bounds, as in OpenDP's Polars
  frame distance: each names a grouping (a list of key lanes, possibly empty)
  with an optional number of groups (L0) and an optional number of rows per
  group (L∞). Two tables are close when the multiset symmetric difference of
  their rows satisfies every bound. Nothing checks bounds against the data.

A person's total rows is L∞ on the empty grouping. Adding or removing one
row is `per_group 1` on the empty grouping; replacing one is `per_group 2`.

A grouping may be declared **exclusive**: each of its groups holds the rows of
one individual only (a person id, unlike a site). Then no changed row shares
a group with an unchanged row, so an individual's rows arrive in groups that
were empty. Normalized statistics grouped this way move by the new rows'
own products only, without the cross and dilution terms of a shared group. -/

abbrev MomentKeyedRow := List Nat × Array FloatArray

/-- The group of a row under a grouping. Lanes outside the row read as 0;
    domain constructors reject such lanes. -/
def momentGroupKey (lanes : List Nat) (keys : List Nat) : List Nat :=
  lanes.map fun l => keys[l]?.getD 0

/-- One contribution bound on a grouping: `groups` is L0, `perGroup` is L∞. -/
structure MomentBound where
  lanes : List Nat
  groups : Option Nat := none
  perGroup : Option Nat := none
  /-- Each group holds one individual's rows: changed rows share no group
      with unchanged rows. -/
  exclusive : Bool := false
  deriving DecidableEq

/-- Rows of `D` in the group of `r`. -/
def momentGroupCount (lanes : List Nat) (D : List MomentKeyedRow) (r : MomentKeyedRow) : Nat :=
  D.countP fun s => decide (momentGroupKey lanes s.1 = momentGroupKey lanes r.1)

/-- Distinct groups that `D` touches. -/
def momentGroupsTouched (lanes : List Nat) (D : List MomentKeyedRow) : Nat :=
  (D.map fun s => momentGroupKey lanes s.1).dedup.length

def MomentBound.Holds (q : MomentBound) (D : List MomentKeyedRow) : Prop :=
  (∀ k ∈ q.perGroup, ∀ r ∈ D, momentGroupCount q.lanes D r ≤ k) ∧
  (∀ k ∈ q.groups, momentGroupsTouched q.lanes D ≤ k)

def momentBoundsHold (bs : List MomentBound) (D : List MomentKeyedRow) : Prop :=
  ∀ q ∈ bs, q.Holds D

/-- No changed row of `D` shares a group of an exclusive grouping with an
    unchanged row of `c`. -/
def momentBoundsExclusive (bs : List MomentBound) (c D : List MomentKeyedRow) : Prop :=
  ∀ q ∈ bs, q.exclusive = true →
    ∀ r ∈ D, ∀ s ∈ c, momentGroupKey q.lanes r.1 ≠ momentGroupKey q.lanes s.1

/-- Close when some split into unchanged rows `c` and changed rows `a ++ b`
    satisfies every bound and keeps exclusive groups apart. The split need not
    be the smallest: an individual who keeps some rows is compared by removing
    and re-adding all of them, and is charged for all of them. -/
def MomentBoundsClose (x y : List MomentKeyedRow) (bs : List MomentBound) : Prop :=
  ∃ c a b : List MomentKeyedRow, x.Perm (c ++ a) ∧ y.Perm (c ++ b) ∧ momentBoundsHold bs (a ++ b) ∧
    momentBoundsExclusive bs c (a ++ b)

/-! ## Derived bounds

Every certificate reads its bounds through `momentTotal?`, `momentPerGroup?`
and `momentGroups?`, which combine all declared bounds. -/

/-- The total rows a bound implies: L∞ on the empty grouping, or L0 · L∞. -/
def MomentBound.total? (q : MomentBound) : Option Nat :=
  if q.lanes = [] then q.perGroup else do return (← q.groups) * (← q.perGroup)

def momentTotal? (bs : List MomentBound) : Option Nat := (bs.filterMap (·.total?)).min?

/-- Rows per group of `lanes`: from any bound on a coarser grouping, or the total. -/
def momentPerGroup? (bs : List MomentBound) (lanes : List Nat) : Option Nat :=
  ((bs.filterMap fun (q : MomentBound) => if q.lanes ⊆ lanes then q.perGroup else none) ++
    (momentTotal? bs).toList).min?

/-- Groups of `lanes` touched: from any bound on a finer grouping, the total,
    and 1 for the empty grouping. -/
def momentGroups? (bs : List MomentBound) (lanes : List Nat) : Option Nat :=
  ((bs.filterMap fun (q : MomentBound) => if lanes ⊆ q.lanes then q.groups else none) ++
    (momentTotal? bs).toList ++ (if lanes = [] then [1] else [])).min?

/-- Whether groups of `lanes` are exclusive: some exclusive grouping is coarser. -/
def momentExclusive (bs : List MomentBound) (lanes : List Nat) : Bool :=
  bs.any fun q => q.exclusive && decide (q.lanes ⊆ lanes)

theorem momentGroupKey_nil (keys : List Nat) : momentGroupKey [] keys = [] := rfl

theorem momentGroupKey_sub {L M : List Nat} (h : M ⊆ L) {r s : List Nat}
    (he : momentGroupKey L s = momentGroupKey L r) : momentGroupKey M s = momentGroupKey M r := by
  unfold momentGroupKey at he ⊢
  rw [List.map_inj_left] at he ⊢
  exact fun l hl => he l (h hl)

theorem length_le_touched_mul (lanes : List Nat) (D : List MomentKeyedRow) (m : Nat)
    (h : ∀ r ∈ D, momentGroupCount lanes D r ≤ m) :
    D.length ≤ momentGroupsTouched lanes D * m := by
  let f := fun s : MomentKeyedRow => momentGroupKey lanes s.1
  have hsum := List.sum_map_count_dedup_eq_length (D.map f)
  rw [List.length_map] at hsum
  rw [← hsum, momentGroupsTouched]
  have hb : ∀ x ∈ (D.map f).dedup.map (fun g => @List.count _ instBEqOfDecidableEq g (D.map f)),
      x ≤ m := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hg)
    rw [@List.count_eq_countP _ instBEqOfDecidableEq, List.countP_map]
    refine le_of_eq_of_le ?_ (h r hr)
    unfold momentGroupCount
    apply List.countP_congr
    intro s _
    simp [f]
  have := List.sum_le_length_nsmul _ m hb
  simpa [smul_eq_mul] using this

theorem MomentBound.total_le {q : MomentBound} {D : List MomentKeyedRow} (h : q.Holds D)
    {k : Nat} (hk : q.total? = some k) : D.length ≤ k := by
  unfold MomentBound.total? at hk
  split at hk
  · next hl =>
    cases D with
    | nil => simp
    | cons r rest =>
      have := h.1 k hk r (by simp)
      simpa [momentGroupCount, hl, momentGroupKey_nil] using this
  · cases hg : q.groups <;> cases hp : q.perGroup <;> simp [hg, hp] at hk
    subst hk
    exact (length_le_touched_mul q.lanes D _ (h.1 _ hp)).trans
      (Nat.mul_le_mul_right _ (h.2 _ hg))

theorem momentTotal_le {bs : List MomentBound} {D : List MomentKeyedRow} (h : momentBoundsHold bs D)
    {k : Nat} (hk : momentTotal? bs = some k) : D.length ≤ k := by
  obtain ⟨q,hq,ht⟩ := List.mem_filterMap.mp (List.min?_mem hk)
  exact MomentBound.total_le (h q hq) ht

theorem momentPerGroup_le {bs : List MomentBound} {D : List MomentKeyedRow} (h : momentBoundsHold bs D)
    {lanes : List Nat} {k : Nat} (hk : momentPerGroup? bs lanes = some k) :
    ∀ r ∈ D, momentGroupCount lanes D r ≤ k := by
  intro r hr
  rcases List.mem_append.mp (List.min?_mem hk) with hm | hm
  · obtain ⟨q,hq,hk'⟩ := List.mem_filterMap.mp hm
    split at hk'
    · next hsub =>
      refine le_trans ?_ ((h q hq).1 k hk' r hr)
      apply List.countP_mono_left
      intro s _ hs
      simp only [decide_eq_true_eq] at hs ⊢
      exact momentGroupKey_sub hsub hs
    · cases hk'
  · obtain ⟨t,ht,rfl⟩ : ∃ t, momentTotal? bs = some t ∧ t = k := by
      cases ht : momentTotal? bs <;> simp_all
    exact List.countP_le_length.trans (momentTotal_le h ht)

/-- A coarser key is a function of a finer one. -/
theorem momentGroupKey_factor {L M : List Nat} (h : M ⊆ L) :
    ∃ g : List Nat → List Nat, ∀ keys, momentGroupKey M keys = g (momentGroupKey L keys) := by
  refine ⟨fun v => M.map fun l => (v[L.idxOf l]?).getD 0, fun keys => ?_⟩
  unfold momentGroupKey
  rw [List.map_inj_left]
  intro l hl
  have hi : L.idxOf l < L.length := List.idxOf_lt_length_iff.mpr (h hl)
  simp [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem_idxOf hi]

theorem momentGroups_le {bs : List MomentBound} {D : List MomentKeyedRow} (h : momentBoundsHold bs D)
    {lanes : List Nat} {k : Nat} (hk : momentGroups? bs lanes = some k) :
    momentGroupsTouched lanes D ≤ k := by
  rcases List.mem_append.mp (List.min?_mem hk) with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨q,hq,hk'⟩ := List.mem_filterMap.mp hm
      split at hk'
      · next hsub =>
        refine le_trans ?_ ((h q hq).2 k hk')
        obtain ⟨g,hg⟩ := momentGroupKey_factor hsub
        unfold momentGroupsTouched
        have he : (D.map fun s => momentGroupKey lanes s.1) =
            (D.map fun s => momentGroupKey q.lanes s.1).map g := by
          rw [List.map_map]; exact List.map_congr_left fun s _ => hg s.1
        rw [he, ← List.card_toFinset, ← List.card_toFinset]
        have hi : ((D.map fun s => momentGroupKey q.lanes s.1).map g).toFinset =
            (D.map fun s => momentGroupKey q.lanes s.1).toFinset.image g := by
          ext; simp
        rw [hi]
        exact Finset.card_image_le
      · cases hk'
    · obtain ⟨t,ht,rfl⟩ : ∃ t, momentTotal? bs = some t ∧ t = k := by
        cases ht : momentTotal? bs <;> simp_all
      refine le_trans ?_ (momentTotal_le h ht)
      unfold momentGroupsTouched
      exact (List.dedup_sublist _).length_le.trans (by simp)
  · have hl : lanes = [] := by by_contra hl; simp [hl] at hm
    have hk1 : k = 1 := by simpa [hl] using hm
    subst hl hk1
    unfold momentGroupsTouched
    rw [← List.card_toFinset]
    apply Finset.card_le_one.mpr
    intro a ha c hc
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    rfl

theorem momentExclusive_holds {bs : List MomentBound} {c D : List MomentKeyedRow}
    (h : momentBoundsExclusive bs c D) {lanes : List Nat} (he : momentExclusive bs lanes = true) :
    ∀ r ∈ D, ∀ s ∈ c, momentGroupKey lanes r.1 ≠ momentGroupKey lanes s.1 := by
  obtain ⟨q,hq,hqe⟩ := List.any_eq_true.mp he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hqe
  intro r hr s hs heq
  exact h q hq hqe.1 r hr s hs (momentGroupKey_sub hqe.2 heq)

/-! ## Coverage -/

/-- `a` covers `b` when every bound in `b` is implied by bounds derived from `a`. -/
def momentBoundsCover (a b : List MomentBound) : Prop :=
  ∀ q ∈ b, (∀ k ∈ q.perGroup, ∃ k' ∈ momentPerGroup? a q.lanes, k' ≤ k) ∧
    (∀ k ∈ q.groups, ∃ k' ∈ momentGroups? a q.lanes, k' ≤ k) ∧
    (q.exclusive = true → momentExclusive a q.lanes = true)

instance (a b : List MomentBound) : Decidable (momentBoundsCover a b) := by
  unfold momentBoundsCover; infer_instance

theorem momentBoundsCover_holds {a b : List MomentBound} (hc : momentBoundsCover a b)
    {D : List MomentKeyedRow} (h : momentBoundsHold a D) : momentBoundsHold b D := by
  intro q hq
  refine ⟨fun k hk r hr => ?_, fun k hk => ?_⟩
  · obtain ⟨k',hk',hle⟩ := (hc q hq).1 k hk
    exact (momentPerGroup_le h hk' r hr).trans hle
  · obtain ⟨k',hk',hle⟩ := (hc q hq).2.1 k hk
    exact (momentGroups_le h hk').trans hle

theorem momentBoundsCover_exclusive {a b : List MomentBound} (hc : momentBoundsCover a b)
    {c D : List MomentKeyedRow} (h : momentBoundsExclusive a c D) : momentBoundsExclusive b c D :=
  fun q hq he => momentExclusive_holds h ((hc q hq).2.2 he)

theorem MomentBoundsClose.weaken {x y : List MomentKeyedRow} {a b : List MomentBound}
    (h : MomentBoundsClose x y a) (hc : momentBoundsCover a b) : MomentBoundsClose x y b := by
  obtain ⟨c,u,v,hx,hy,hd,he⟩ := h
  exact ⟨c,u,v,hx,hy,momentBoundsCover_holds hc hd,momentBoundsCover_exclusive hc he⟩

/-- Under a derivable total, close tables are row-close within that total. -/
theorem MomentBoundsClose.symmetric {x y : List MomentKeyedRow} {bs : List MomentBound}
    (h : MomentBoundsClose x y bs) {k : Nat} (hk : momentTotal? bs = some k) : SymmetricClose x y k := by
  obtain ⟨c,u,v,hx,hy,hd,_⟩ := h
  exact ⟨c,u,v,hx,hy,by simpa using momentTotal_le hd hk⟩

/-- Every pair of tables of at most `n` rows each is row-close within `2n`. -/
theorem symmetricClose_of_length {x y : List MomentKeyedRow} {n : Nat}
    (hx : x.length ≤ n) (hy : y.length ≤ n) : SymmetricClose x y (2*n) :=
  ⟨[],x,y,by simp,by simp,by omega⟩

/-! ## The distance -/

inductive MomentBoundsDistance where | unit
  deriving DecidableEq

instance : Metric MomentBoundsDistance := ⟨List MomentBound⟩

/-! ## The domain -/

/-- Public facts about one grouping: a key range on index lanes (lane `i` of
    every group key is below `keyRange[i]`), and the table of group lengths
    (every row's group is listed, and each listed group has exactly that many
    rows), and a maximum group length (no group has more rows). A fixed row
    count is the length table `[([], n)]` on `[]`. -/
structure MomentInvariant where
  lanes : List Nat
  keyRange : Option (List Nat) := none
  lengths : Option (List (List Nat × Nat)) := none
  maxLength : Option Nat := none
  deriving DecidableEq

def momentKeyBelow (key bounds : List Nat) : Prop :=
  key.length = bounds.length ∧ ∀ i : Fin key.length, key[i] < bounds.getD i.val 0

instance (key bounds : List Nat) : Decidable (momentKeyBelow key bounds) := by
  unfold momentKeyBelow; infer_instance

structure MomentTableDomain where
  schema : MomentInputSchema
  row : MomentFieldDomain
  maxRows : Nat
  invariants : List MomentInvariant := []
  deriving DecidableEq

def MomentBatch.keyedRows (b : MomentBatch) : List MomentKeyedRow :=
  (List.range b.n).map b.keyedAt

def MomentInvariant.Holds (v : MomentInvariant) (b : MomentBatch) : Prop :=
  (∀ bs ∈ v.keyRange, ∀ i ∈ List.range b.n, momentKeyBelow (momentGroupKey v.lanes (b.keyedAt i).1) bs) ∧
  (∀ t ∈ v.lengths, (∀ i ∈ List.range b.n, momentGroupKey v.lanes (b.keyedAt i).1 ∈ t.map Prod.fst) ∧
    ∀ e ∈ t, (List.range b.n).countP (fun i => momentGroupKey v.lanes (b.keyedAt i).1 == e.1) = e.2) ∧
  ∀ L ∈ v.maxLength, ∀ i ∈ List.range b.n,
    (List.range b.n).countP (fun j => momentGroupKey v.lanes (b.keyedAt j).1 == momentGroupKey v.lanes (b.keyedAt i).1) ≤ L

instance (v : MomentInvariant) (b : MomentBatch) : Decidable (v.Holds b) := by
  unfold MomentInvariant.Holds; infer_instance

@[reducible] instance : Domain MomentTableDomain where
  Carrier := MomentBatch
  member d b := b.schema = d.schema ∧ b.offsets = none ∧ b.n ≤ d.maxRows ∧
    (∀ i ∈ List.range b.n, Domain.member d.row (b.fieldsAt i)) ∧ ∀ v ∈ d.invariants, v.Holds b

def MomentTableDomain.memberDecidable (d : MomentTableDomain) (b : MomentBatch) :
    Decidable (Domain.member d b) := by
  change Decidable (b.schema = d.schema ∧ b.offsets = none ∧ b.n ≤ d.maxRows ∧
    (∀ i ∈ List.range b.n, Domain.member d.row (b.fieldsAt i)) ∧ ∀ v ∈ d.invariants, v.Holds b)
  letI (i : Nat) := d.row.memberDecidable (b.fieldsAt i)
  infer_instance

/-- Keyed rows are compared, so a bound on any key lane has meaning. -/
@[reducible] instance : MetricSpace MomentTableDomain MomentBoundsDistance where
  close _ _ x y bs := MomentBoundsClose x.keyedRows y.keyedRows bs
  covers a b := ⟨decide (momentBoundsCover a b), fun h _ _ _ _ hc =>
    hc.weaken (of_decide_eq_true h)⟩

/-- Check that a declared domain is consistent: lanes are discrete lanes of
    the schema, key ranges sit on index lanes with one bound per lane, and
    length tables have keys of the right arity, each group listed once. -/
def MomentTableDomain.check? (d : MomentTableDomain) : Option MomentTableDomain :=
  let lanesOk (v : MomentInvariant) := v.lanes.all (· < d.schema.discrete.length) &&
    v.lanes.eraseDups == v.lanes
  let rangeOk (v : MomentInvariant) := v.keyRange.all fun bs => bs.length == v.lanes.length &&
    v.lanes.all fun l => d.schema.discrete[l]? == some .index
  let lengthsOk (v : MomentInvariant) := v.lengths.all fun t =>
    t.all (·.1.length == v.lanes.length) && (t.map Prod.fst).eraseDups.length == t.length
  if d.invariants.all (fun v => lanesOk v && rangeOk v && lengthsOk v) then some d else none

/-! ## Oracle bridge to the row stack

`toRows` lets the old row transformations check the new carrier. It is
deleted with `MomentBatchDomain.rows` in stage 7; the new compiler reads the
table directly and must not route through it. -/

def MomentInvariant.rowCount (v : MomentInvariant) : Option Nat :=
  match v.lanes, v.lengths with
  | [], some [([], n)] => some n
  | _, _ => none

def MomentTableDomain.rowCount (d : MomentTableDomain) : Option Nat :=
  d.invariants.findSome? (·.rowCount)

/-- The row domain with the same fields, cap and fixed row count. -/
def MomentTableDomain.rowsDomain (d : MomentTableDomain) : MomentDatasetDomain MomentFieldDomain :=
  ⟨⟨d.row, d.rowCount⟩, d.maxRows⟩

/-- The table of an old row domain. -/
def MomentTableDomain.ofRows (s : MomentInputSchema) (rows : MomentDatasetDomain MomentFieldDomain) :
    MomentTableDomain :=
  ⟨s, rows.vector.elementDomain, rows.maxRows,
    match rows.vector.size with
    | some n => [{lanes := [], lengths := some [([], n)]}]
    | none => []⟩

theorem MomentTableDomain.ofRows_rowsDomain (s : MomentInputSchema)
    (rows : MomentDatasetDomain MomentFieldDomain) : (ofRows s rows).rowsDomain = rows := by
  rcases rows with ⟨⟨e,size⟩,m⟩
  cases size <;> rfl

theorem MomentBatch.designRows_keyed (b : MomentBatch) (s : MomentInputSchema) :
    b.designRows s = b.keyedRows.map fun r =>
      (s.discrete.zipIdx.map (fun (kind,j) => if kind == .factor then (r.1[j]?).getD 0 else 0), r.2) := by
  rw [keyedRows, designRows, List.map_map]
  apply List.map_congr_left
  intro i _
  simp [designAt, keyAt_eq, keyedAt]

theorem MomentTableDomain.rowCount_eq (d : MomentTableDomain) {b : MomentBatch}
    (hv : ∀ v ∈ d.invariants, v.Holds b) {n : Nat} (hn : d.rowCount = some n) : b.n = n := by
  obtain ⟨v,hv',hc⟩ := List.exists_of_findSome?_eq_some hn
  unfold MomentInvariant.rowCount at hc
  split at hc
  · next hl ht =>
    cases hc
    have := ((hv v hv').2.1 _ ht).2 ([],_) (List.mem_singleton.mpr rfl)
    simpa [hl, momentGroupKey_nil] using this
  · cases hc

/-- The total row change a bound set allows on `d`: the derived total, or
    twice the row cap when none is derivable (the native surface refuses such
    sets when the distance is read). -/
def MomentTableDomain.rowChange (d : MomentTableDomain) (bs : List MomentBound) : Nat :=
  (momentTotal? bs).getD (2*d.maxRows)

theorem MomentBatch.keyedRows_length (b : MomentBatch) : b.keyedRows.length = b.n := by
  simp [keyedRows]

/-- The same batch as row data. Its map is the derived total row change. -/
def MomentTableDomain.toRows (d : MomentTableDomain) :
    Transformation MomentTableDomain MomentBoundsDistance MomentBatchDomain SymmetricDistance :=
  .ofPure d .unit (.rows d.rowsDomain d.schema) .unit id d.rowChange trivial trivial
    (fun b hb => by
      obtain ⟨hs,ho,hn,hr,hv⟩ := hb
      refine ⟨hs, by simp [ho], ?_⟩
      rw [MomentBatch.rows, ← momentIndexedMember_iff]
      refine ⟨hn, fun n hm => ?_, fun i => hr i.val (List.mem_range.mpr i.isLt)⟩
      exact d.rowCount_eq hv hm)
    (fun x y bs hx hy h => by
      change SymmetricClose (x.designRows d.schema) (y.designRows d.schema) (d.rowChange bs)
      rw [x.designRows_keyed, y.designRows_keyed]
      apply SymmetricClose.mapUnits
      unfold MomentTableDomain.rowChange
      cases hk : momentTotal? bs with
      | some k => exact h.symmetric hk
      | none =>
        exact symmetricClose_of_length (by rw [x.keyedRows_length]; exact hx.2.2.1)
          (by rw [y.keyedRows_length]; exact hy.2.2.1))

/-- A table built from an old row domain has exactly the old membership. -/
theorem MomentTableDomain.ofRows_member_iff (s : MomentInputSchema)
    (rows : MomentDatasetDomain MomentFieldDomain) (b : MomentBatch) :
    Domain.member (ofRows s rows) b ↔ Domain.member (MomentBatchDomain.rows rows s) b := by
  change (b.schema = s ∧ b.offsets = none ∧ b.n ≤ rows.maxRows ∧
      (∀ i ∈ List.range b.n, Domain.member rows.vector.elementDomain (b.fieldsAt i)) ∧
      ∀ v ∈ (ofRows s rows).invariants, v.Holds b) ↔
    (b.schema = s ∧ b.offsets.isNone = true ∧ Domain.member rows b.rows)
  rw [MomentBatch.rows, ← momentIndexedMember_iff, momentIndexedMember, Option.isNone_iff_eq_none]
  have hr : (∀ i ∈ List.range b.n, Domain.member rows.vector.elementDomain (b.fieldsAt i)) ↔
      ∀ i : Fin b.n, Domain.member rows.vector.elementDomain (b.fieldsAt i.val) :=
    ⟨fun h i => h i.val (List.mem_range.mpr i.isLt), fun h i hi => h ⟨i, List.mem_range.mp hi⟩⟩
  have hv : (∀ v ∈ (ofRows s rows).invariants, v.Holds b) ↔ ∀ exact ∈ rows.vector.size, b.n = exact := by
    unfold ofRows
    cases rows.vector.size with
    | none => simp
    | some n =>
      simp [MomentInvariant.Holds, momentGroupKey_nil, List.countP_true, eq_comm]
  rw [hr, hv]
  tauto

/-- At `{[]: per_group k}` the bridge maps exactly as the row stack at `k`. -/
theorem MomentTableDomain.toRows_rowBound (d : MomentTableDomain) (k : Nat) :
    d.toRows.map [{lanes := [], perGroup := some k}] = k := rfl

end OpenDP
