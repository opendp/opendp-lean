module

public import OpenDP.Transformations.MomentBlocks

@[expose] public section

/-!
# Statistic terms

The cross statistic (two monomials summed over rows that share an outer and an inner group,
divided by the outer group's mass), its symbolic views and allocation; then the statistic
term that extends it.
-/

/-! ## The cross statistic, its views and allocation -/

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-- A public grouping expression. Ordinary keys may have arbitrary private
    values; protected units and singleton groups use structural identities. -/
inductive MomentCrossGroup
  | all
  | key (index : Nat)
  | privacyUnit
  | singleton
  deriving DecidableEq, Ord, Repr

structure MomentCrossData (n : Nat) where
  keys : Nat → Fin n → Nat
  unit : Fin n → Nat
  values : Fin n → Nat → Rat

def MomentCrossGroup.at (g : MomentCrossGroup) (d : MomentCrossData n) (i : Fin n) : Nat :=
  match g with
  | .all => 0
  | .key k => d.keys k i
  | .privacyUnit => d.unit i
  | .singleton => i.val

def momentCrossMass (d : MomentCrossData n) (g : MomentCrossGroup) (i : Fin n) : Rat :=
  ((Finset.univ.filter (fun j : Fin n => g.at d j = g.at d i)).card : Rat)

def momentCrossProduct (d : MomentCrossData n) (i : Fin n) (m : List Nat) : Rat :=
  (m.map (d.values i)).prod

/-- Ordered pair semantics, with the denominator attached only to the
    outer grouping expression. Inner equality restricts the numerator. -/
def momentCrossValue (d : MomentCrossData n) (g h : MomentCrossGroup) (l r : List Nat) : Rat :=
  ∑ i, ∑ j : Fin n, if g.at d i = g.at d j ∧ h.at d i = h.at d j then
    momentCrossProduct d i l * momentCrossProduct d j r / momentCrossMass d g i else 0

/-- The same statistic on a proof-only Cartesian roster of outer and
    inner keys, with one outer mass for all sibling buckets. Empty
    intersections contribute zero. -/
def momentCrossGroupedValue (d : MomentCrossData n) (g h : MomentCrossGroup) (l r : List Nat) : Rat :=
  let key (i : Fin n) := (g.at d i,h.at d i)
  ∑ k ∈ (Finset.univ.image (g.at d)) ×ˢ (Finset.univ.image (h.at d)),
    ((∑ i ∈ Finset.univ.filter (fun i => key i = k), momentCrossProduct d i l) *
      (∑ j ∈ Finset.univ.filter (fun j => key j = k), momentCrossProduct d j r)) /
      ((Finset.univ.filter (fun i : Fin n => g.at d i = k.1)).card : Rat)

theorem momentCrossGroupedValue_eq (d : MomentCrossData n) (g h : MomentCrossGroup) (l r : List Nat) :
    momentCrossGroupedValue d g h l r = momentCrossValue d g h l r := by
  let key (i : Fin n) := (g.at d i,h.at d i)
  unfold momentCrossGroupedValue momentCrossValue
  change (∑ k ∈ (Finset.univ.image (g.at d)) ×ˢ (Finset.univ.image (h.at d)),
    ((∑ i ∈ Finset.univ.filter (fun i => key i = k), momentCrossProduct d i l) *
     (∑ j ∈ Finset.univ.filter (fun j => key j = k), momentCrossProduct d j r)) /
      ((Finset.univ.filter (fun i : Fin n => g.at d i = k.1)).card : Rat)) = _
  have hkey (i : Fin n) (hi : i ∈ Finset.univ) :
      key i ∈ (Finset.univ.image (g.at d)) ×ˢ (Finset.univ.image (h.at d)) :=
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem (g.at d) hi,
      Finset.mem_image_of_mem (h.at d) hi⟩
  rw [← Finset.sum_fiberwise_of_maps_to hkey]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have he : key i = k := (Finset.mem_filter.mp hi).2
  have hg : g.at d i = k.1 := congrArg Prod.fst he
  have hh : h.at d i = k.2 := congrArg Prod.snd he
  rw [Finset.sum_div,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  have hm : momentCrossMass d g i = ((Finset.univ.filter (fun z : Fin n =>
      g.at d z = k.1)).card : Rat) := by simp [momentCrossMass,hg]
  have hc : (g.at d i = g.at d j ∧ h.at d i = h.at d j) ↔ key j = k := by
    constructor
    · rintro ⟨h1,h2⟩
      exact Prod.ext (h1.symm.trans hg) (h2.symm.trans hh)
    · intro h1
      exact ⟨hg.trans (congrArg Prod.fst h1).symm,
        hh.trans (congrArg Prod.snd h1).symm⟩
  simp only [hc,hm]

theorem momentCrossMass_pos (d : MomentCrossData n) (g : MomentCrossGroup) (i : Fin n) :
    0 < momentCrossMass d g i := by
  unfold momentCrossMass
  exact_mod_cast Finset.card_pos.mpr ⟨i,by simp⟩

theorem momentCrossMass_eq (d : MomentCrossData n) (g : MomentCrossGroup) (i j : Fin n)
    (h : g.at d i = g.at d j) : momentCrossMass d g i = momentCrossMass d g j := by
  simp [momentCrossMass,h]

theorem momentCrossMass_singleton (d : MomentCrossData n) (i : Fin n) :
    momentCrossMass d .singleton i = 1 := by
  have he : Finset.univ.filter (fun j : Fin n => j.val = i.val) = {i} := by
    ext j
    simp [Fin.ext_iff]
  unfold momentCrossMass
  change (((Finset.univ.filter (fun j : Fin n => j.val = i.val)).card : Nat) : Rat) = 1
  rw [he]
  simp

theorem momentCrossProduct_append (d : MomentCrossData n) (i : Fin n) (l r : List Nat) :
    momentCrossProduct d i (l++r) = momentCrossProduct d i l * momentCrossProduct d i r := by
  simp [momentCrossProduct]

theorem momentCrossValue_swap (d : MomentCrossData n) (g h : MomentCrossGroup) (l r : List Nat) :
    momentCrossValue d g h l r = momentCrossValue d g h r l := by
  unfold momentCrossValue
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : g.at d i = g.at d j ∧ h.at d i = h.at d j
  · have he' : g.at d j = g.at d i ∧ h.at d j = h.at d i := ⟨he.1.symm,he.2.symm⟩
    rw [ite_eq_left he',ite_eq_left he,momentCrossMass_eq d g i j he.1,mul_comm]
  · have he' : ¬ (g.at d j = g.at d i ∧ h.at d j = h.at d i) :=
      fun h' => he ⟨h'.1.symm,h'.2.symm⟩
    rw [ite_eq_right he',ite_eq_right he]

theorem momentCrossValue_same (d : MomentCrossData n) (g : MomentCrossGroup) (l r : List Nat) :
    momentCrossValue d g g l r = momentCrossValue d g .all l r := by
  simp [momentCrossValue,MomentCrossGroup.at]

/-- Verify a proposed row against the symbolic expressions of the actual
    physical coordinates, for every interpretation of their atoms. -/
def certifyMomentSymbolicView? {A R : Type} [DecidableEq A]
    (physical : Array R) (logical : R) (terms : R → Rat → List (Rat × Multiset A))
    (weights : List (Nat × Rat)) :
    Option {ws : List (Fin physical.size × Rat) // ∀ x : A → Rat,
      momentMonomialsValue (terms logical 1) x =
      (ws.map (fun w => momentMonomialsValue (terms physical[w.1.val] w.2) x)).sum} := do
  let ws : List (Fin physical.size × Rat) ← weights.mapM fun (j,q) =>
    if h : j < physical.size then some (⟨j,h⟩,q) else none
  let expanded := ws.flatMap (fun (w : Fin physical.size × Rat) => terms physical[w.1.val] w.2)
  if h : (momentCollectMonomials (terms logical 1)).Perm
      (momentCollectMonomials expanded) then
    return ⟨ws,fun x => by
      have he := (h.map (fun t => t.1*(t.2.map x).prod)).sum_eq
      change momentMonomialsValue _ x = momentMonomialsValue _ x at he
      rw [momentCollectMonomials_exact,momentCollectMonomials_exact] at he
      rw [he]
      dsimp only [expanded]
      clear he h
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        simp only [List.flatMap_cons,momentMonomialsValue,List.map_append,List.sum_append,
          List.map_cons,List.sum_cons] at ih ⊢
        rw [ih]⟩
  else none

structure MomentViewPivot (A : Type) where
  atom : Multiset A
  polynomial : List (Rat × Multiset A)
  source : List (Nat × Rat)

def momentViewScale {A : Type} (q : Rat) (p : List (Rat × Multiset A)) : List (Rat × Multiset A) :=
  p.map (fun t => (q*t.1,t.2))

def momentViewWeightScale (q : Rat) (ws : List (Nat × Rat)) : List (Nat × Rat) :=
  ws.map (fun w => (w.1,q*w.2))

def momentViewCompactWeights (ws : List (Nat × Rat)) : List (Nat × Rat) :=
  (ws.map Prod.fst).dedup.filterMap fun j =>
    let q := ((ws.filter (fun w => w.1 == j)).map Prod.snd).sum
    if q = 0 then none else some (j,q)

attribute [local instance] lexOrd

/-- Exact incremental elimination proposes a basis in a public order
    independent of consumer registration. Decoder rows are returned in
    the original logical order. This is search only; the checked layout
    below does not trust it. -/
def proposeMomentLinearViews {A R K : Type} [DecidableEq A] [Ord K]
    (logical : Array R) (key : R → K) (terms : R → List (Rat × Multiset A))
    (seed : Array R := #[]) : Array R × Array (List (Nat × Rat)) := Id.run do
  let mut physical := #[]
  let mut decoder := Array.replicate logical.size ([] : List (Nat × Rat))
  let mut pivots : Array (MomentViewPivot A) := #[]
  let ordered := logical.toList.zipIdx.mergeSort (fun a b => (compare (key a.1) (key b.1)).isLE)
  let ordered := (seed.toList.zipIdx.map fun (r,i) => (r,logical.size+i)) ++ ordered
  for (request,i) in ordered do
    let mut p := momentCollectMonomials (terms request)
    let mut ws := []
    for pivot in pivots do
      let q := ((p.find? (fun t => t.2 == pivot.atom)).map Prod.fst).getD 0
      if q != 0 then
        p := momentCollectMonomials (p ++ momentViewScale (-q) pivot.polynomial)
        ws := momentViewCompactWeights (ws ++ momentViewWeightScale q pivot.source)
    match p with
    | [] =>
      if i < logical.size then decoder := decoder.set! i ws
      else physical := physical.push request
    | (q,a)::_ =>
      let index := physical.size
      physical := physical.push request
      if i < logical.size then decoder := decoder.set! i [(index,1)]
      pivots := pivots.push ⟨a,momentViewScale (1/q) p,
        momentViewWeightScale (1/q) ((index,1)::momentViewWeightScale (-1) ws)⟩
  return (physical,decoder)

open scoped BigOperators in

/-- Allocation is relative to the selected basis. Priorities name logical
    rows; a physical coordinate used by any of them is scaled just once. -/
inductive MomentTermAllocation where
  | priority (rows : List Nat) (gain : Rat)
  | physical (gains : Array Rat)

def MomentTermAllocation.gains? (allocation : MomentTermAllocation) (width : Nat)
    (rows : Array (List (Nat × Rat))) : Option (Array Rat) := do
  let gains ← match allocation with
    | .priority ids gain => do
      if gain ≤ 0 then none else
      let support ← ids.mapM (rows[·]?)
      let used := (support.flatten.map Prod.fst).eraseDups
      pure ((List.range width).toArray.map fun i => if used.contains i then gain else 1)
    | .physical gs => some gs
  -- Keep inverse coefficients representable in both bindings. Compilation
  -- still checks the scaled range against the actual public domain.
  if gains.size == width && gains.all (fun g => decide (1/2^32 ≤ g ∧ g ≤ 2^32)) then some gains else none

end OpenDP

/-!
## The statistic term (MOMENT_MODEL_DESIGN.md, "One statistic term")

One term type for every statistic an estimator reads. It extends
the cross statistic `momentCrossValue` with three attributes that are handled outside it
today:

* a **sample**: raw rows, or complete windows over a lag set, within the
  series named by some key columns;
* a **field offset** on every monomial factor, read inside the window;
* a **mass**: the sample it is counted over and an optional weight field.
  The mass group is the term's outer group.

The reference value is stated on the logical rows of a table (decoded key
lanes and coordinate values, after any row map). There is no person
structure: a group or a series is a list of key columns, as a grouping in
the bounds distance is.

Normalization reduces a term to an atom whose identity includes the sample,
the mass and the offsets, so raw rows never alias windows. Rewrites that
hold only for unweighted mass counted over the term's own sample are gated
on that.
-/

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-- Logical rows of a table: key lanes and coordinate values, after any row map. -/
structure MomentTermData (n : Nat) where
  keys : Nat → Fin n → Nat
  values : Fin n → Nat → Rat

/-- The logical rows of a list of keyed rows. A missing key lane reads 0. -/
def MomentTermData.ofRows (rows : List (List Nat × (Nat → Rat))) : MomentTermData rows.length :=
  ⟨fun l i => rows[i].1[l]?.getD 0, fun i c => rows[i].2 c⟩

/-- A public grouping: rows with equal values in some key columns (the same
    groupings as in the bounds distance), or each row alone. A protected unit
    is an ordinary key column. -/
inductive MomentTermGroup
  | keys (lanes : List Nat)
  | singleton
  deriving DecidableEq, Hashable, Repr

/-- All rows in one group. -/
abbrev MomentTermGroup.all : MomentTermGroup := .keys []

def MomentTermGroup.at (g : MomentTermGroup) (d : MomentTermData n) (i : Fin n) : List Nat :=
  match g with
  | .keys ls => ls.map (d.keys · i)
  | .singleton => [i.val]

/-- One monomial factor: a coordinate read `offset` steps back in the window. -/
structure MomentFactor where
  field : Nat
  offset : Nat := 0
  deriving DecidableEq, Ord, Hashable, Repr

/-- Raw rows, or complete windows. A window is anchored at its current row
    `i` at time `t`, in the series of rows that share `i`'s values in the
    `series` columns. It exists when `i` is the only row of its series at `t`,
    and for each lag `h` there is `h ≤ t` and exactly one row of the series at
    `t - h`, which agrees with `i` on the `agree` columns (no columns by
    default). Groups and weights are read from the current row. Rows at
    duplicated times form no window. -/
inductive MomentTermSample
  | rows
  | windows (series : List Nat) (time : Nat) (lags : List Nat) (agree : List Nat := [])
  deriving DecidableEq, Hashable, Repr

def MomentTermData.series (d : MomentTermData n) (lanes : List Nat) (i : Fin n) : List Nat :=
  lanes.map (d.keys · i)

/-- The only row of `i`'s series at time `t`, if there is exactly one. -/
def MomentTermData.only? (d : MomentTermData n) (series : List Nat) (time : Nat) (i : Fin n)
    (t : Nat) : Option (Fin n) :=
  match (List.finRange n).filter
      (fun j => d.series series j == d.series series i && d.keys time j == t) with
  | [j] => some j
  | _ => none

/-- The row read at offset `h` from unit `i`. Offset 0 is the unit itself. -/
def MomentTermSample.lag? (s : MomentTermSample) (d : MomentTermData n) (i : Fin n) (h : Nat) :
    Option (Fin n) :=
  if h = 0 then some i else
  match s with
  | .rows => none
  | .windows series time _ _ =>
    if h ≤ d.keys time i then d.only? series time i (d.keys time i - h) else none

/-- Whether row `i` anchors a unit of the sample. -/
def MomentTermSample.unit (s : MomentTermSample) (d : MomentTermData n) (i : Fin n) : Bool :=
  match s with
  | .rows => true
  | .windows series time lags agree =>
    d.only? series time i (d.keys time i) == some i && lags.all fun h =>
      ((s.lag? d i h).map fun j => d.series agree j == d.series agree i).getD false

/-- A monomial at unit `i`. A factor with no row at its offset reads 0. -/
def MomentTermSample.product (s : MomentTermSample) (d : MomentTermData n) (i : Fin n)
    (m : List MomentFactor) : Rat :=
  (m.map fun f => ((s.lag? d i f.offset).map (d.values · f.field)).getD 0).prod

/-- The divisor of a normalized term: the units of `sample` in the outer
    group, each counted with its weight (1 when there is no weight). -/
structure MomentTermMass where
  sample : MomentTermSample
  weight : Option Nat := none
  deriving DecidableEq, Hashable, Repr

def MomentTermMass.weightAt (m : MomentTermMass) (d : MomentTermData n) (j : Fin n) : Rat :=
  m.weight.elim 1 (d.values j)

def MomentTermMass.at (m : MomentTermMass) (d : MomentTermData n) (g : MomentTermGroup)
    (i : Fin n) : Rat :=
  ∑ j, if m.sample.unit d j = true ∧ g.at d j = g.at d i then m.weightAt d j else 0

/-- Ordered pairs of units in the same outer and inner group, divided by the
    outer group's mass. A group of zero mass contributes 0 (`x / 0 = 0`). -/
def momentTermValue (d : MomentTermData n) (s : MomentTermSample) (g h : MomentTermGroup)
    (m : MomentTermMass) (l r : List MomentFactor) : Rat :=
  ∑ i, ∑ j, if s.unit d i = true ∧ s.unit d j = true ∧ g.at d i = g.at d j ∧ h.at d i = h.at d j then
    s.product d i l * s.product d j r / m.at d g i else 0

/-- An ordinary moment over the units of a sample. -/
def momentTermRow (d : MomentTermData n) (s : MomentTermSample) (f : List MomentFactor) : Rat :=
  ∑ i, if s.unit d i = true then s.product d i f else 0

/-- A diagonal moment, each unit divided by its outer group's mass. -/
def momentTermDiagonal (d : MomentTermData n) (s : MomentTermSample) (g : MomentTermGroup)
    (m : MomentTermMass) (f : List MomentFactor) : Rat :=
  ∑ i, if s.unit d i = true then s.product d i f / m.at d g i else 0

structure MomentStatTerm where
  sample : MomentTermSample := .rows
  outer : MomentTermGroup
  inner : MomentTermGroup
  left : List MomentFactor
  right : List MomentFactor
  mass : MomentTermMass := {sample := .rows}
  coefficient : Rat := 1
  deriving DecidableEq, Hashable, Repr

def MomentStatTerm.value (t : MomentStatTerm) (d : MomentTermData n) : Rat :=
  momentTermValue d t.sample t.outer t.inner t.mass t.left t.right

/-- Offsets are 0 on raw rows and lie in the lag set on windows. -/
def MomentStatTerm.valid (t : MomentStatTerm) : Bool :=
  let offsets := (t.left ++ t.right).map (·.offset)
  match t.sample with
  | .rows => offsets.all (· == 0)
  | .windows _ _ lags _ => offsets.all (fun h => h == 0 || lags.contains h)

/-! ## Basic identities -/

theorem MomentTermSample.product_append (s : MomentTermSample) (d : MomentTermData n) (i : Fin n)
    (l r : List MomentFactor) : s.product d i (l++r) = s.product d i l * s.product d i r := by
  simp [MomentTermSample.product]

theorem MomentTermSample.product_nil (s : MomentTermSample) (d : MomentTermData n) (i : Fin n) :
    s.product d i [] = 1 := rfl

theorem MomentTermMass.at_eq (m : MomentTermMass) (d : MomentTermData n) (g : MomentTermGroup)
    {i j : Fin n} (h : g.at d i = g.at d j) : m.at d g i = m.at d g j := by
  simp [MomentTermMass.at,h]

theorem MomentTermMass.at_singleton (m : MomentTermMass) (d : MomentTermData n) (i : Fin n) :
    m.at d .singleton i = if m.sample.unit d i = true then m.weightAt d i else 0 := by
  unfold MomentTermMass.at
  rw [Finset.sum_eq_single i]
  · simp [MomentTermGroup.at]
  · intro j _ hj
    simp [MomentTermGroup.at,show j.val ≠ i.val from fun he => hj (Fin.ext he)]
  · simp

theorem momentTermValue_swap (d : MomentTermData n) (s : MomentTermSample) (g h : MomentTermGroup)
    (m : MomentTermMass) (l r : List MomentFactor) :
    momentTermValue d s g h m l r = momentTermValue d s g h m r l := by
  unfold momentTermValue
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : s.unit d j = true ∧ s.unit d i = true ∧ g.at d j = g.at d i ∧ h.at d j = h.at d i
  · have he' : s.unit d i = true ∧ s.unit d j = true ∧ g.at d i = g.at d j ∧ h.at d i = h.at d j :=
      ⟨he.2.1,he.1,he.2.2.1.symm,he.2.2.2.symm⟩
    rw [ite_eq_left he,ite_eq_left he',m.at_eq d g he.2.2.1,mul_comm]
  · have he' : ¬ (s.unit d i = true ∧ s.unit d j = true ∧ g.at d i = g.at d j ∧ h.at d i = h.at d j) :=
      fun h' => he ⟨h'.2.1,h'.1,h'.2.2.1.symm,h'.2.2.2.symm⟩
    rw [ite_eq_right he,ite_eq_right he']

theorem momentTermValue_same (d : MomentTermData n) (s : MomentTermSample) (g : MomentTermGroup)
    (m : MomentTermMass) (l r : List MomentFactor) :
    momentTermValue d s g g m l r = momentTermValue d s g .all m l r := by
  simp [momentTermValue,MomentTermGroup.at]

theorem momentTermValue_innerSingleton (d : MomentTermData n) (s : MomentTermSample)
    (g : MomentTermGroup) (m : MomentTermMass) (l r : List MomentFactor) :
    momentTermValue d s g .singleton m l r = momentTermDiagonal d s g m (l++r) := by
  unfold momentTermValue momentTermDiagonal
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · by_cases hi : s.unit d i = true <;> simp [hi,MomentTermGroup.at,MomentTermSample.product_append]
  · intro j _ hj
    simp [MomentTermGroup.at,show i.val ≠ j.val from fun he => hj (Fin.ext he).symm]
  · simp

/-- An outer singleton pairs each unit only with itself, whatever the inner group. -/
theorem momentTermValue_outerSingleton_diagonal (d : MomentTermData n) (s : MomentTermSample)
    (h : MomentTermGroup) (m : MomentTermMass) (l r : List MomentFactor) :
    momentTermValue d s .singleton h m l r = momentTermDiagonal d s .singleton m (l++r) := by
  unfold momentTermValue momentTermDiagonal
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · by_cases hi : s.unit d i = true <;> simp [hi,MomentTermSample.product_append]
  · intro j _ hj
    simp [MomentTermGroup.at,show i.val ≠ j.val from fun he => hj (Fin.ext he).symm]
  · simp

/-- An outer singleton has mass 1 when its mass is unweighted and counted
    over raw rows or over the term's own sample. -/
theorem momentTermValue_outerSingleton (d : MomentTermData n) (s : MomentTermSample)
    (h : MomentTermGroup) (m : MomentTermMass) (l r : List MomentFactor)
    (hw : m.weight = none) (hs : m.sample = .rows ∨ m.sample = s) :
    momentTermValue d s .singleton h m l r = momentTermRow d s (l++r) := by
  unfold momentTermValue momentTermRow
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · by_cases hi : s.unit d i = true
    · have hu : m.sample.unit d i = true := by
        rcases hs with hs | hs <;> rw [hs]
        · rfl
        · exact hi
      simp [hi,hu,m.at_singleton,MomentTermMass.weightAt,hw,MomentTermSample.product_append]
    · simp [hi]
  · intro j _ hj
    simp [MomentTermGroup.at,show i.val ≠ j.val from fun he => hj (Fin.ext he).symm]
  · simp

/-- The intercept on one side cancels the outer mass, when the mass is
    unweighted and counted over the term's own sample. This is false for a
    window sample with raw-row mass (the lag-one estimand). -/
theorem momentTermValue_intercept (d : MomentTermData n) (s : MomentTermSample)
    (g : MomentTermGroup) (l : List MomentFactor) :
    momentTermValue d s g .all ⟨s,none⟩ l [] = momentTermRow d s l := by
  unfold momentTermValue momentTermRow
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : s.unit d i = true
  · let c (j : Fin n) : Prop := s.unit d j = true ∧ g.at d j = g.at d i
    have hM : (⟨s,none⟩ : MomentTermMass).at d g i = ∑ j, if c j then (1 : Rat) else 0 := by
      simp [MomentTermMass.at,MomentTermMass.weightAt,c]
    have hpos : 0 < ∑ j, if c j then (1 : Rat) else 0 := by
      apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun j => if c j then (1 : Rat) else 0)
        (fun j _ => by split <;> norm_num) (Finset.mem_univ i))
      simp [c,hi]
    have hsum : (∑ j, if s.unit d i = true ∧ s.unit d j = true ∧ g.at d i = g.at d j ∧
        MomentTermGroup.all.at d i = MomentTermGroup.all.at d j then
          s.product d i l * s.product d j [] / (⟨s,none⟩ : MomentTermMass).at d g i else 0) =
        ∑ j, (if c j then (1 : Rat) else 0) * (s.product d i l / ∑ j, if c j then (1 : Rat) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      have hc : (s.unit d i = true ∧ s.unit d j = true ∧ g.at d i = g.at d j ∧
          MomentTermGroup.all.at d i = MomentTermGroup.all.at d j) ↔ c j := by
        simp only [c,hi,MomentTermGroup.at,List.map_nil,true_and,and_true]
        exact ⟨fun h => ⟨h.1,h.2.symm⟩,fun h => ⟨h.1,h.2.symm⟩⟩
      by_cases h : c j
      · rw [ite_eq_left (hc.mpr h),ite_eq_left h,hM,MomentTermSample.product_nil,mul_one,one_mul]
      · rw [ite_eq_right (fun h' => h (hc.mp h')),ite_eq_right h,zero_mul]
    rw [hsum,← Finset.sum_mul,ite_eq_left hi]
    field_simp [ne_of_gt hpos]
  · simp [hi]

/-! ## Agreement with the cross statistic

With raw rows, zero offsets and unweighted mass on raw rows, the term is
exactly the cross statistic `momentCrossValue`. The protected unit becomes key lane 0 and key `k`
becomes lane `k + 1`. -/

def MomentTermData.ofCross (d : MomentCrossData n) : MomentTermData n :=
  ⟨fun l i => if l = 0 then d.unit i else d.keys (l-1) i, d.values⟩

def MomentTermGroup.ofCross : MomentCrossGroup → MomentTermGroup
  | .all => .keys []
  | .key k => .keys [k+1]
  | .privacyUnit => .keys [0]
  | .singleton => .singleton

def momentFactorsOfCross (m : List Nat) : List MomentFactor := m.map (⟨·,0⟩)

theorem MomentTermGroup.ofCross_at (g : MomentCrossGroup) (d : MomentCrossData n) (i j : Fin n) :
    (MomentTermGroup.ofCross g).at (MomentTermData.ofCross d) i =
      (MomentTermGroup.ofCross g).at (MomentTermData.ofCross d) j ↔ g.at d i = g.at d j := by
  cases g <;> simp [MomentTermGroup.ofCross,MomentTermGroup.at,MomentCrossGroup.at,MomentTermData.ofCross]

theorem MomentTermSample.product_ofCross (d : MomentCrossData n) (i : Fin n) (m : List Nat) :
    MomentTermSample.rows.product (MomentTermData.ofCross d) i (momentFactorsOfCross m) =
      momentCrossProduct d i m := by
  simp [MomentTermSample.product,MomentTermSample.lag?,momentFactorsOfCross,momentCrossProduct,
    MomentTermData.ofCross,Function.comp_def]

theorem MomentTermMass.at_ofCross (d : MomentCrossData n) (g : MomentCrossGroup) (i : Fin n) :
    ({sample := .rows} : MomentTermMass).at (MomentTermData.ofCross d) (.ofCross g) i =
      momentCrossMass d g i := by
  simp [MomentTermMass.at,MomentTermMass.weightAt,MomentTermSample.unit,
    MomentTermGroup.ofCross_at,momentCrossMass,Finset.sum_boole]

/-! ## Normalization -/

def momentFactorSort (m : List MomentFactor) : List MomentFactor :=
  m.mergeSort (fun a b => (compare a b).isLE)

theorem MomentTermSample.product_sort (s : MomentTermSample) (d : MomentTermData n) (i : Fin n)
    (m : List MomentFactor) : s.product d i (momentFactorSort m) = s.product d i m :=
  ((List.mergeSort_perm m _).map _).prod_eq

theorem momentTermValue_sort (d : MomentTermData n) (s : MomentTermSample) (g h : MomentTermGroup)
    (m : MomentTermMass) (l r : List MomentFactor) :
    momentTermValue d s g h m (momentFactorSort l) (momentFactorSort r) =
      momentTermValue d s g h m l r := by
  simp only [momentTermValue,MomentTermSample.product_sort]

/-! Canonical columns and lags: sorted and without repeats. Values depend
only on which columns and lags are listed, so equal statistics get equal atoms. -/

def momentLanes (ls : List Nat) : List Nat := (ls.mergeSort (fun a b => decide (a ≤ b))).dedup

theorem mem_momentLanes {a : Nat} {ls : List Nat} : a ∈ momentLanes ls ↔ a ∈ ls := by
  simp [momentLanes,List.mem_dedup,List.mem_mergeSort]

theorem map_momentLanes_eq (ls : List Nat) (f g : Nat → Nat) :
    (momentLanes ls).map f = (momentLanes ls).map g ↔ ls.map f = ls.map g := by
  simp only [List.map_inj_left,mem_momentLanes]

def MomentTermGroup.canon : MomentTermGroup → MomentTermGroup
  | .keys ls => .keys (momentLanes ls)
  | .singleton => .singleton

theorem MomentTermGroup.canon_at (g : MomentTermGroup) (d : MomentTermData n) (i j : Fin n) :
    g.canon.at d i = g.canon.at d j ↔ g.at d i = g.at d j := by
  cases g with
  | keys ls => exact map_momentLanes_eq ls _ _
  | singleton => rfl

def MomentTermSample.canon : MomentTermSample → MomentTermSample
  | .rows => .rows
  | .windows series time lags agree => .windows (momentLanes series) time (momentLanes lags) (momentLanes agree)

theorem MomentTermData.only?_canon (d : MomentTermData n) (ls : List Nat) (time : Nat) (i : Fin n)
    (t : Nat) : d.only? (momentLanes ls) time i t = d.only? ls time i t := by
  have he (j : Fin n) : (d.series (momentLanes ls) j == d.series (momentLanes ls) i) =
      (d.series ls j == d.series ls i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [MomentTermData.series,beq_iff_eq]
    exact map_momentLanes_eq ls _ _
  simp only [MomentTermData.only?,he]

theorem MomentTermSample.lag?_canon (s : MomentTermSample) (d : MomentTermData n) (i : Fin n)
    (h : Nat) : s.canon.lag? d i h = s.lag? d i h := by
  cases s <;> simp [MomentTermSample.canon,MomentTermSample.lag?,MomentTermData.only?_canon]

theorem MomentTermSample.unit_canon (s : MomentTermSample) (d : MomentTermData n) (i : Fin n) :
    s.canon.unit d i = s.unit d i := by
  cases s with
  | rows => rfl
  | windows series time lags agree =>
    have hl := MomentTermSample.lag?_canon (.windows series time lags agree) d i
    have ha (j : Fin n) : (d.series (momentLanes agree) j == d.series (momentLanes agree) i) =
        (d.series agree j == d.series agree i) := by
      apply Bool.eq_iff_iff.mpr
      simp only [MomentTermData.series,beq_iff_eq]
      exact map_momentLanes_eq agree _ _
    simp only [MomentTermSample.canon,MomentTermSample.unit,MomentTermData.only?_canon] at hl ⊢
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,mem_momentLanes,hl,ha]

theorem MomentTermSample.product_canon (s : MomentTermSample) (d : MomentTermData n) (i : Fin n)
    (m : List MomentFactor) : s.canon.product d i m = s.product d i m := by
  simp only [MomentTermSample.product,MomentTermSample.lag?_canon]

def MomentTermMass.canon (m : MomentTermMass) : MomentTermMass := {m with sample := m.sample.canon}

theorem MomentTermMass.at_canon (m : MomentTermMass) (d : MomentTermData n) (g : MomentTermGroup)
    (i : Fin n) : m.canon.at d g.canon i = m.at d g i := by
  simp only [MomentTermMass.at,MomentTermMass.canon,MomentTermMass.weightAt,
    MomentTermSample.unit_canon,MomentTermGroup.canon_at]

theorem momentTermValue_canon (d : MomentTermData n) (s : MomentTermSample) (g h : MomentTermGroup)
    (m : MomentTermMass) (l r : List MomentFactor) :
    momentTermValue d s.canon g.canon h.canon m.canon l r = momentTermValue d s g h m l r := by
  simp only [momentTermValue,MomentTermSample.unit_canon,MomentTermGroup.canon_at,
    MomentTermSample.product_canon,MomentTermMass.at_canon]

/-- Normal forms. The identity of every atom includes its sample, and of
    normalized atoms also the mass, so differently counted statistics never
    share a coordinate. -/
inductive MomentTermAtom
  | row (sample : MomentTermSample) (factors : List MomentFactor)
  | diagonal (sample : MomentTermSample) (outer : MomentTermGroup) (mass : MomentTermMass)
      (factors : List MomentFactor)
  | pair (sample : MomentTermSample) (outer inner : MomentTermGroup) (mass : MomentTermMass)
      (left right : List MomentFactor)
  deriving DecidableEq, Repr

def MomentTermAtom.value (a : MomentTermAtom) (d : MomentTermData n) : Rat :=
  match a with
  | .row s f => momentTermRow d s f
  | .diagonal s g m f => momentTermDiagonal d s g m f
  | .pair s g h m l r => momentTermValue d s g h m l r

def momentTermNormalizeSorted (s : MomentTermSample) (g h : MomentTermGroup) (m : MomentTermMass)
    (l r : List MomentFactor) : MomentTermAtom :=
  if g = .singleton ∧ m.weight = none ∧ (m.sample = .rows ∨ m.sample = s) then
    .row s (momentFactorSort (l++r))
  else if g = .singleton ∨ h = .singleton then .diagonal s g m (momentFactorSort (l++r))
  else
    let k := if g = h then MomentTermGroup.all else h
    if k = .all ∧ m = ⟨s,none⟩ ∧ l = [] then .row s r
    else if k = .all ∧ m = ⟨s,none⟩ ∧ r = [] then .row s l
    else if compare l r = .gt then .pair s g k m r l
    else .pair s g k m l r

def momentTermNormalize (s : MomentTermSample) (g h : MomentTermGroup) (m : MomentTermMass)
    (l r : List MomentFactor) : MomentTermAtom :=
  momentTermNormalizeSorted s.canon g.canon h.canon m.canon (momentFactorSort l) (momentFactorSort r)

theorem momentTermRow_sort (d : MomentTermData n) (s : MomentTermSample) (f : List MomentFactor) :
    momentTermRow d s (momentFactorSort f) = momentTermRow d s f := by
  simp only [momentTermRow,MomentTermSample.product_sort]

theorem momentTermDiagonal_sort (d : MomentTermData n) (s : MomentTermSample) (g : MomentTermGroup)
    (m : MomentTermMass) (f : List MomentFactor) :
    momentTermDiagonal d s g m (momentFactorSort f) = momentTermDiagonal d s g m f := by
  simp only [momentTermDiagonal,MomentTermSample.product_sort]

theorem momentTermNormalizeSorted_sound (d : MomentTermData n) (s : MomentTermSample)
    (g h : MomentTermGroup) (m : MomentTermMass) (l r : List MomentFactor) :
    (momentTermNormalizeSorted s g h m l r).value d = momentTermValue d s g h m l r := by
  unfold momentTermNormalizeSorted
  split
  · next hg =>
    obtain ⟨rfl,hw,hs⟩ := hg
    rw [MomentTermAtom.value,momentTermRow_sort,momentTermValue_outerSingleton d s h m l r hw hs]
  · split
    · next hh =>
      rcases hh with rfl | rfl
      · rw [MomentTermAtom.value,momentTermDiagonal_sort,momentTermValue_outerSingleton_diagonal]
      · rw [MomentTermAtom.value,momentTermDiagonal_sort,momentTermValue_innerSingleton]
    · let k := if g = h then MomentTermGroup.all else h
      have hk : momentTermValue d s g k m l r = momentTermValue d s g h m l r := by
        by_cases he : g = h
        · subst h
          simp [k,momentTermValue_same]
        · simp [k,he]
      change (if k = .all ∧ m = ⟨s,none⟩ ∧ l = [] then MomentTermAtom.row s r
        else if k = .all ∧ m = ⟨s,none⟩ ∧ r = [] then MomentTermAtom.row s l
        else if compare l r = .gt then MomentTermAtom.pair s g k m r l
        else MomentTermAtom.pair s g k m l r).value d = _
      rw [← hk]
      split
      · next hl =>
        obtain ⟨h1,h2,h3⟩ := hl
        rw [h1,h2,h3,MomentTermAtom.value,momentTermValue_swap,momentTermValue_intercept]
      · split
        · next hr =>
          obtain ⟨h1,h2,h3⟩ := hr
          rw [h1,h2,h3,MomentTermAtom.value,momentTermValue_intercept]
        · split <;> simp [MomentTermAtom.value,momentTermValue_swap]

theorem momentTermNormalize_sound (d : MomentTermData n) (s : MomentTermSample)
    (g h : MomentTermGroup) (m : MomentTermMass) (l r : List MomentFactor) :
    (momentTermNormalize s g h m l r).value d = momentTermValue d s g h m l r := by
  rw [momentTermNormalize,momentTermNormalizeSorted_sound,momentTermValue_sort,momentTermValue_canon]

def MomentStatTerm.normalize (t : MomentStatTerm) : MomentTermAtom :=
  momentTermNormalize t.sample t.outer t.inner t.mass t.left t.right

theorem MomentStatTerm.normalize_sound (t : MomentStatTerm) (d : MomentTermData n) :
    t.normalize.value d = t.value d :=
  momentTermNormalize_sound d _ _ _ _ _ _

/-! ## Requests -/

abbrev MomentStatRequest := List MomentStatTerm

def MomentStatRequest.value (r : MomentStatRequest) (d : MomentTermData n) : Rat :=
  (r.map (fun t => t.coefficient*t.value d)).sum

/-- The symbolic form used by the view certifier: one normalized atom per term. -/
def MomentStatRequest.terms (r : MomentStatRequest) (q : Rat) :
    List (Rat × Multiset MomentTermAtom) :=
  r.map fun t => (q*t.coefficient,{t.normalize})

theorem MomentStatRequest.terms_sound (r : MomentStatRequest) (q : Rat) (d : MomentTermData n) :
    momentMonomialsValue (r.terms q) (fun a : MomentTermAtom => a.value d) = q*r.value d := by
  unfold MomentStatRequest.terms MomentStatRequest.value momentMonomialsValue
  simp only [List.map_map,Function.comp_def,Multiset.map_singleton,Multiset.prod_singleton,
    MomentStatTerm.normalize_sound,mul_assoc,List.sum_map_mul_left]

end OpenDP
