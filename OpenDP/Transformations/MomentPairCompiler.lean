module

public import OpenDP.Transformations.MomentBlocks

@[expose] public section

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-- A public grouping expression. Ordinary keys may have arbitrary private
    values; protected units and singleton groups use structural identities. -/
inductive MomentPairGroup
  | all
  | key (index : Nat)
  | privacyUnit
  | singleton
  deriving DecidableEq, Ord, Repr

structure MomentPairData (n : Nat) where
  keys : Nat → Fin n → Nat
  unit : Fin n → Nat
  values : Fin n → Nat → Rat

def MomentPairGroup.at (g : MomentPairGroup) (d : MomentPairData n) (i : Fin n) : Nat :=
  match g with
  | .all => 0
  | .key k => d.keys k i
  | .privacyUnit => d.unit i
  | .singleton => i.val

def momentPairMass (d : MomentPairData n) (g : MomentPairGroup) (i : Fin n) : Rat :=
  ((Finset.univ.filter (fun j : Fin n => g.at d j = g.at d i)).card : Rat)

def momentPairProduct (d : MomentPairData n) (i : Fin n) (m : List Nat) : Rat :=
  (m.map (d.values i)).prod

def momentPairRow (d : MomentPairData n) (m : List Nat) : Rat :=
  ∑ i, momentPairProduct d i m

/-- Ordered pair semantics, with the denominator attached only to the
    outer grouping expression. Inner equality restricts the numerator. -/
def momentPairValue (d : MomentPairData n) (g h : MomentPairGroup) (l r : List Nat) : Rat :=
  ∑ i, ∑ j : Fin n, if g.at d i = g.at d j ∧ h.at d i = h.at d j then
    momentPairProduct d i l * momentPairProduct d j r / momentPairMass d g i else 0

def momentPairDiagonal (d : MomentPairData n) (g : MomentPairGroup) (m : List Nat) : Rat :=
  ∑ i, momentPairProduct d i m / momentPairMass d g i

/-- The same statistic on a proof-only Cartesian roster of outer and
    inner keys, with one outer mass for all sibling buckets. Empty
    intersections contribute zero. -/
def momentPairGroupedValue (d : MomentPairData n) (g h : MomentPairGroup) (l r : List Nat) : Rat :=
  let key (i : Fin n) := (g.at d i,h.at d i)
  ∑ k ∈ (Finset.univ.image (g.at d)) ×ˢ (Finset.univ.image (h.at d)),
    ((∑ i ∈ Finset.univ.filter (fun i => key i = k), momentPairProduct d i l) *
      (∑ j ∈ Finset.univ.filter (fun j => key j = k), momentPairProduct d j r)) /
      ((Finset.univ.filter (fun i : Fin n => g.at d i = k.1)).card : Rat)

theorem momentPairGroupedValue_eq (d : MomentPairData n) (g h : MomentPairGroup) (l r : List Nat) :
    momentPairGroupedValue d g h l r = momentPairValue d g h l r := by
  let key (i : Fin n) := (g.at d i,h.at d i)
  unfold momentPairGroupedValue momentPairValue
  change (∑ k ∈ (Finset.univ.image (g.at d)) ×ˢ (Finset.univ.image (h.at d)),
    ((∑ i ∈ Finset.univ.filter (fun i => key i = k), momentPairProduct d i l) *
     (∑ j ∈ Finset.univ.filter (fun j => key j = k), momentPairProduct d j r)) /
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
  have hm : momentPairMass d g i = ((Finset.univ.filter (fun z : Fin n =>
      g.at d z = k.1)).card : Rat) := by simp [momentPairMass,hg]
  have hc : (g.at d i = g.at d j ∧ h.at d i = h.at d j) ↔ key j = k := by
    constructor
    · rintro ⟨h1,h2⟩
      exact Prod.ext (h1.symm.trans hg) (h2.symm.trans hh)
    · intro h1
      exact ⟨hg.trans (congrArg Prod.fst h1).symm,
        hh.trans (congrArg Prod.snd h1).symm⟩
  simp only [hc,hm]

theorem momentPairMass_pos (d : MomentPairData n) (g : MomentPairGroup) (i : Fin n) :
    0 < momentPairMass d g i := by
  unfold momentPairMass
  exact_mod_cast Finset.card_pos.mpr ⟨i,by simp⟩

theorem momentPairMass_eq (d : MomentPairData n) (g : MomentPairGroup) (i j : Fin n)
    (h : g.at d i = g.at d j) : momentPairMass d g i = momentPairMass d g j := by
  simp [momentPairMass,h]

theorem momentPairMass_singleton (d : MomentPairData n) (i : Fin n) :
    momentPairMass d .singleton i = 1 := by
  have he : Finset.univ.filter (fun j : Fin n => j.val = i.val) = {i} := by
    ext j
    simp [Fin.ext_iff]
  unfold momentPairMass
  change (((Finset.univ.filter (fun j : Fin n => j.val = i.val)).card : Nat) : Rat) = 1
  rw [he]
  simp

theorem momentPairProduct_append (d : MomentPairData n) (i : Fin n) (l r : List Nat) :
    momentPairProduct d i (l++r) = momentPairProduct d i l * momentPairProduct d i r := by
  simp [momentPairProduct]

theorem momentPairValue_swap (d : MomentPairData n) (g h : MomentPairGroup) (l r : List Nat) :
    momentPairValue d g h l r = momentPairValue d g h r l := by
  unfold momentPairValue
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : g.at d i = g.at d j ∧ h.at d i = h.at d j
  · have he' : g.at d j = g.at d i ∧ h.at d j = h.at d i := ⟨he.1.symm,he.2.symm⟩
    rw [ite_eq_left he',ite_eq_left he,momentPairMass_eq d g i j he.1,mul_comm]
  · have he' : ¬ (g.at d j = g.at d i ∧ h.at d j = h.at d i) :=
      fun h' => he ⟨h'.1.symm,h'.2.symm⟩
    rw [ite_eq_right he',ite_eq_right he]

theorem momentPairValue_same (d : MomentPairData n) (g : MomentPairGroup) (l r : List Nat) :
    momentPairValue d g g l r = momentPairValue d g .all l r := by
  simp [momentPairValue,MomentPairGroup.at]

theorem momentPairValue_innerSingleton (d : MomentPairData n) (g : MomentPairGroup) (l r : List Nat) :
    momentPairValue d g .singleton l r = momentPairDiagonal d g (l++r) := by
  unfold momentPairValue momentPairDiagonal
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [MomentPairGroup.at,momentPairProduct_append]
  · intro j _ hj
    simp [MomentPairGroup.at,show i.val ≠ j.val from fun he => hj (Fin.ext he).symm]
  · simp

theorem momentPairValue_outerSingleton (d : MomentPairData n) (h : MomentPairGroup) (l r : List Nat) :
    momentPairValue d .singleton h l r = momentPairRow d (l++r) := by
  unfold momentPairValue momentPairRow
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [momentPairMass_singleton,momentPairProduct_append]
  · intro j _ hj
    simp [MomentPairGroup.at,show i.val ≠ j.val from fun he => hj (Fin.ext he).symm]
  · simp

/-- The intercept on one side of an unrestricted normalized outer group
    cancels its mass, leaving the ordinary row moment. -/
theorem momentPairValue_intercept (d : MomentPairData n) (g : MomentPairGroup) (l : List Nat) :
    momentPairValue d g .all l [] = momentPairRow d l := by
  unfold momentPairValue momentPairRow
  apply Finset.sum_congr rfl
  intro i _
  simp only [MomentPairGroup.at,momentPairProduct,List.map_nil,List.prod_nil,
    mul_one,and_true]
  change (∑ j : Fin n, if g.at d i = g.at d j then
    momentPairProduct d i l / momentPairMass d g i else 0) = momentPairProduct d i l
  simp_rw [eq_comm (a := g.at d i)]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  change momentPairMass d g i * (momentPairProduct d i l / momentPairMass d g i) = _
  field_simp [ne_of_gt (momentPairMass_pos d g i)]


/-- Normal forms distinguish ordinary row moments, diagonal moments with
    an outer mass, and genuine normalized pair moments. -/
inductive MomentPairAtom
  | row (factors : List Nat)
  | diagonal (outer : MomentPairGroup) (factors : List Nat)
  | pair (outer inner : MomentPairGroup) (left right : List Nat)
  deriving DecidableEq, Repr

def MomentPairAtom.value (a : MomentPairAtom) (d : MomentPairData n) : Rat :=
  match a with
  | .row m => momentPairRow d m
  | .diagonal g m => momentPairDiagonal d g m
  | .pair g h l r => momentPairValue d g h l r

def momentPairSort (m : List Nat) : List Nat :=
  m.mergeSort (fun a b => decide (a ≤ b))

theorem momentPairProduct_sort (d : MomentPairData n) (i : Fin n) (m : List Nat) :
    momentPairProduct d i (momentPairSort m) = momentPairProduct d i m :=
  ((List.mergeSort_perm m _).map (d.values i)).prod_eq

theorem momentPairValue_sort (d : MomentPairData n) (g h : MomentPairGroup) (l r : List Nat) :
    momentPairValue d g h (momentPairSort l) (momentPairSort r) = momentPairValue d g h l r := by
  simp only [momentPairValue,momentPairProduct_sort]

theorem momentPairRow_sort (d : MomentPairData n) (m : List Nat) :
    momentPairRow d (momentPairSort m) = momentPairRow d m := by
  simp only [momentPairRow,momentPairProduct_sort]

theorem momentPairDiagonal_sort (d : MomentPairData n) (g : MomentPairGroup) (m : List Nat) :
    momentPairDiagonal d g (momentPairSort m) = momentPairDiagonal d g m := by
  simp only [momentPairDiagonal,momentPairProduct_sort]

/-- A canonical representation of one normalized product. Group
    simplifications depend only on public grouping expressions. -/
def momentPairNormalizeSorted (g h : MomentPairGroup) (l r : List Nat) : MomentPairAtom :=
  if g = .singleton then .row (momentPairSort (l++r))
  else if h = .singleton then .diagonal g (momentPairSort (l++r))
  else
    let k := if g = h then MomentPairGroup.all else h
    if k = .all ∧ l = [] then .row r
    else if k = .all ∧ r = [] then .row l
    else if compare l r = .gt then .pair g k r l
    else .pair g k l r

def momentPairNormalize (g h : MomentPairGroup) (l r : List Nat) : MomentPairAtom :=
  momentPairNormalizeSorted g h (momentPairSort l) (momentPairSort r)

theorem momentPairNormalizeSorted_sound (d : MomentPairData n) (g h : MomentPairGroup)
    (l r : List Nat) :
    (momentPairNormalizeSorted g h l r).value d = momentPairValue d g h l r := by
  unfold momentPairNormalizeSorted
  split
  · next hg =>
    subst g
    simp only [MomentPairAtom.value,momentPairRow_sort,momentPairValue_outerSingleton]
  · split
    · next hh =>
      subst h
      simp only [MomentPairAtom.value,momentPairDiagonal_sort,momentPairValue_innerSingleton]
    · let k := if g = h then MomentPairGroup.all else h
      have hk : momentPairValue d g k l r = momentPairValue d g h l r := by
        by_cases he : g = h
        · subst h
          simp [k,momentPairValue_same]
        · simp [k,he]
      change (if k = .all ∧ l = [] then MomentPairAtom.row r
        else if k = .all ∧ r = [] then MomentPairAtom.row l
        else if compare l r = .gt then MomentPairAtom.pair g k r l
        else MomentPairAtom.pair g k l r).value d = _
      rw [← hk]
      split
      · next hl =>
        simp only [MomentPairAtom.value,hl.1,hl.2]
        rw [momentPairValue_swap,momentPairValue_intercept]
      · split
        · next hr =>
          simp only [MomentPairAtom.value,hr.1,hr.2,momentPairValue_intercept]
        · split <;> simp [MomentPairAtom.value,momentPairValue_swap]

theorem momentPairNormalize_sound (d : MomentPairData n) (g h : MomentPairGroup)
    (l r : List Nat) :
    (momentPairNormalize g h l r).value d = momentPairValue d g h l r := by
  rw [momentPairNormalize,momentPairNormalizeSorted_sound,momentPairValue_sort]

/-- Public polynomial terms preserve the asymmetry of the normalization
    (outer versus inner grouping) while commuting feature products. -/
structure MomentPairTerm where
  outer : MomentPairGroup
  inner : MomentPairGroup
  left : List Nat
  right : List Nat
  coefficient : Rat
  deriving DecidableEq, Repr

abbrev MomentPairRequest := List MomentPairTerm

def MomentPairRequest.value (r : MomentPairRequest) (d : MomentPairData n) : Rat :=
  (r.map (fun t => t.coefficient*momentPairValue d t.outer t.inner t.left t.right)).sum

/-- Reuse the sparse polynomial collection and view equality machinery.
    Each normalized atom is a symbolic scalar, not an observed value. -/
def MomentPairRequest.terms (r : MomentPairRequest) (q : Rat) :
    List (Rat × Multiset MomentPairAtom) :=
  r.map fun t => (q*t.coefficient,{momentPairNormalize t.outer t.inner t.left t.right})

theorem MomentPairRequest.terms_sound (r : MomentPairRequest) (q : Rat) (d : MomentPairData n) :
    momentMonomialsValue (r.terms q) (fun a : MomentPairAtom => a.value d) = q*r.value d := by
  unfold MomentPairRequest.terms MomentPairRequest.value momentMonomialsValue
  simp only [List.map_map,Function.comp_def,Multiset.map_singleton,Multiset.prod_singleton,
    momentPairNormalize_sound,mul_assoc,List.sum_map_mul_left]

/-- A checked dataset-level reconstruction. The proof applies to every
    row count, every key assignment, and all feature values. -/
structure CertifiedMomentPairView (physical : Array MomentPairRequest) (logical : MomentPairRequest) where
  weights : List (Fin physical.size × Rat)
  sound {n : Nat} (d : MomentPairData n) :
    logical.value d = (weights.map (fun w => w.2*physical[w.1.val].value d)).sum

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

def certifyMomentPairView? (physical : Array MomentPairRequest) (logical : MomentPairRequest)
    (weights : List (Nat × Rat)) : Option (CertifiedMomentPairView physical logical) := do
  let ws ← certifyMomentSymbolicView? physical logical MomentPairRequest.terms weights
  return ⟨ws.val,fun d => by
    simpa only [MomentPairRequest.terms_sound,one_mul] using ws.property (fun a => a.value d)⟩

structure MomentPairPivot (A : Type) where
  atom : Multiset A
  polynomial : List (Rat × Multiset A)
  source : List (Nat × Rat)

def momentPairScale {A : Type} (q : Rat) (p : List (Rat × Multiset A)) : List (Rat × Multiset A) :=
  p.map (fun t => (q*t.1,t.2))

def momentPairWeightScale (q : Rat) (ws : List (Nat × Rat)) : List (Nat × Rat) :=
  ws.map (fun w => (w.1,q*w.2))

def momentPairCompactWeights (ws : List (Nat × Rat)) : List (Nat × Rat) :=
  (ws.map Prod.fst).dedup.filterMap fun j =>
    let q := ((ws.filter (fun w => w.1 == j)).map Prod.snd).sum
    if q = 0 then none else some (j,q)

attribute [local instance] lexOrd

/-- Prefer simpler requested expressions, with a deterministic structural
    tie-break. The key contains every field of a request. -/
def momentPairRequestOrderKey (r : MomentPairRequest) :=
  (r.length,r.map fun t =>
    (t.outer,t.inner,t.left,t.right,t.coefficient.num,t.coefficient.den))

def momentPairRowSides : List Nat → List Nat × List Nat
  | [] => ([],[])
  | [a] => ([a],[])
  | a::b::xs => let (l,r) := momentPairRowSides xs; (a::l,b::r)

/-- Use the same executable additive representative for every row atom.
    In particular, a grouped intercept identity must not be calibrated
    as a shared bucket. Alternating sorted factors preserves matching
    field-product signatures for joint row Grams (each field occurs an
    even number of times). Genuine pair kernels are left intact. The
    layout checker certifies the rewrite against the original request. -/
def MomentPairTerm.rowRepresentative (t : MomentPairTerm) : MomentPairTerm :=
  match momentPairNormalize t.outer t.inner t.left t.right with
  | .row m => let (l,r) := momentPairRowSides m; ⟨.singleton,.all,l,r,t.coefficient⟩
  | _ => t

/-- Exact incremental elimination proposes a basis in a public order
    independent of consumer registration. Decoder rows are returned in
    the original logical order. This is search only; the checked layout
    below does not trust it. -/
def proposeMomentLinearViews {A R K : Type} [DecidableEq A] [Ord K]
    (logical : Array R) (key : R → K) (terms : R → List (Rat × Multiset A))
    (seed : Array R := #[]) : Array R × Array (List (Nat × Rat)) := Id.run do
  let mut physical := #[]
  let mut decoder := Array.replicate logical.size ([] : List (Nat × Rat))
  let mut pivots : Array (MomentPairPivot A) := #[]
  let ordered := logical.toList.zipIdx.mergeSort (fun a b => (compare (key a.1) (key b.1)).isLE)
  let ordered := (seed.toList.zipIdx.map fun (r,i) => (r,logical.size+i)) ++ ordered
  for (request,i) in ordered do
    let mut p := momentCollectMonomials (terms request)
    let mut ws := []
    for pivot in pivots do
      let q := ((p.find? (fun t => t.2 == pivot.atom)).map Prod.fst).getD 0
      if q != 0 then
        p := momentCollectMonomials (p ++ momentPairScale (-q) pivot.polynomial)
        ws := momentPairCompactWeights (ws ++ momentPairWeightScale q pivot.source)
    match p with
    | [] =>
      if i < logical.size then decoder := decoder.set! i ws
      else physical := physical.push request
    | (q,a)::_ =>
      let index := physical.size
      physical := physical.push request
      if i < logical.size then decoder := decoder.set! i [(index,1)]
      pivots := pivots.push ⟨a,momentPairScale (1/q) p,
        momentPairWeightScale (1/q) ((index,1)::momentPairWeightScale (-1) ws)⟩
  return (physical,decoder)

def proposeMomentPairViews (logical : Array MomentPairRequest) :
    Array MomentPairRequest × Array (List (Nat × Rat)) :=
  proposeMomentLinearViews (logical.map (List.map MomentPairTerm.rowRepresentative))
    momentPairRequestOrderKey (fun r => r.terms 1)

structure CertifiedMomentPairLayout (logical : Array MomentPairRequest) where
  physical : Array MomentPairRequest
  views (i : Fin logical.size) : CertifiedMomentPairView physical logical[i.val]

open scoped BigOperators in
theorem CertifiedMomentPairLayout.adjoint {logical : Array MomentPairRequest}
    (layout : CertifiedMomentPairLayout logical) (u : Fin logical.size → Rat)
    (z : Fin layout.physical.size → Rat) :
    (∑ i, u i*((layout.views i).weights.map (fun w => w.2*z w.1)).sum) =
    ∑ j, (∑ i, u i*((layout.views i).weights.map (fun w => if w.1 = j then w.2 else 0)).sum)*z j :=
  momentSparse_adjoint (fun i => (layout.views i).weights) u z

/-- Allocation is relative to the selected basis. Priorities name logical
    rows; a physical coordinate used by any of them is scaled just once. -/
inductive MomentPairAllocation where
  | priority (rows : List Nat) (gain : Rat)
  | physical (gains : Array Rat)

def MomentPairAllocation.gains? (allocation : MomentPairAllocation) (width : Nat)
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

/-- Every logical coordinate is checked against the selected (and optionally
    scaled) physical expressions. Rescaling does not re-run basis selection
    and the inverse scale applies to all aliases, not just the priority rows. -/
def compileMomentPairViews? (logical : Array MomentPairRequest)
    (allocation : Option MomentPairAllocation := none) : Option (CertifiedMomentPairLayout logical) := do
  let (physical,rows) := proposeMomentPairViews logical
  let (physical,rows) ← allocation.elim (some (physical,rows)) fun a => do
    let gs ← a.gains? physical.size rows
    pure (physical.mapIdx (fun i p => p.map fun t => {t with coefficient := gs[i]!*t.coefficient}),
      rows.map (fun r => r.map fun (i,q) => (i,q/gs[i]!)))
  let check (i : Fin logical.size) :=
    certifyMomentPairView? physical logical[i.val] (rows[i.val]?.getD [])
  if h : ∀ i, (check i).isSome then
    return ⟨physical,fun i => (check i).get (h i)⟩
  else none


inductive MomentLagDivisor
  | none
  | person
  | key
  | dataset
  deriving DecidableEq, Ord, Repr

/-- One forward contraction. Symmetric lag requests are represented
    by summing the two orientations in the forward basis. -/
structure MomentLagAtom where
  key : Option Nat
  divisor : MomentLagDivisor
  left : List Nat
  right : List Nat
  deriving DecidableEq, Ord, Repr

abbrev MomentLagRequest := List (Rat × MomentLagAtom)

inductive MomentCovarianceRequest
  | equality (request : MomentPairRequest)
  | lag (request : MomentLagRequest)
  deriving Repr

inductive MomentPairSupport
  | equality (group : MomentPairGroup)
  | lagOne
  deriving Repr

/-- A covariance component is a support and polynomial endpoint
    features. The probe normalizes equality components by their group
    mass. Lag one is a binary relation with no implicit divisor. -/
structure MomentPairComponent where
  support : MomentPairSupport
  kernel : List (Rat × List Nat × List Nat)
  deriving Repr

def momentLagSymmetricTerm (key : Option Nat) (divisor : MomentLagDivisor)
    (q : Rat) (l r : List Nat) : MomentLagRequest :=
  [(q,⟨key,divisor,l,r⟩),(q,⟨key,divisor,r,l⟩)]

def momentPairT (a : MomentPairComponent) (l r : List Nat) : MomentCovarianceRequest :=
  match a.support with
  | .equality g => .equality (a.kernel.map fun (q,u,v) => ⟨g,.all,u++l,v++r,q⟩)
  | .lagOne => .lag (a.kernel.flatMap fun (q,u,v) => momentLagSymmetricTerm none .none q (u++l) (v++r))

/-- For the symmetric kernels used by mixed T, both endpoint orders
    represent the same statistic. Keep the orientation the equality basis
    search would have considered first in the full square layout. Lag T
    already emits both forward contractions in one request. -/
def momentPairSymmetricT (a : MomentPairComponent) (l r : List Nat) : MomentCovarianceRequest :=
  let forward := momentPairT a l r
  let reverse := momentPairT a r l
  match forward,reverse with
  | .equality x,.equality y =>
    let key := momentPairRequestOrderKey ∘ List.map MomentPairTerm.rowRepresentative
    if (compare (key x) (key y)).isLE then forward else reverse
  | _,_ => forward

def momentPairD (a b : MomentPairComponent) : MomentCovarianceRequest :=
  let kernel := a.kernel.flatMap fun (q,u,v) => b.kernel.map fun (s,x,y) => (q*s,u++y,v++x)
  let lag (g : MomentPairGroup) (normalized : Bool) : MomentCovarianceRequest :=
    match g with
    | .singleton => .equality []
    | .key k => .lag (kernel.flatMap fun (q,l,r) =>
        momentLagSymmetricTerm (some k) (if normalized then .key else .none) q l r)
    | .privacyUnit => .lag (kernel.flatMap fun (q,l,r) =>
        momentLagSymmetricTerm none (if normalized then .person else .none) q l r)
    | .all => .lag (kernel.flatMap fun (q,l,r) => momentLagSymmetricTerm none .none q l r)
  match a.support,b.support with
  | .equality g,.equality h => .equality (kernel.map fun (q,l,r) => ⟨g,h,l,r,q⟩)
  | .lagOne,.equality g => lag g false
  | .equality .all,.lagOne => .lag (kernel.flatMap fun (q,l,r) =>
      momentLagSymmetricTerm none .dataset q l r)
  | .equality g,.lagOne => lag g true
  | .lagOne,.lagOne => lag .all false

/-- T uses the outer component's kernel and two design monomials. D uses
    the oriented product of the two kernels, retaining the row denominator. -/
def momentPairRegressionRequests (design : List (List Nat))
    (components : List MomentPairComponent) : Array MomentCovarianceRequest :=
  ((components.flatMap fun a => design.flatMap fun l => design.map (momentPairT a l)) ++
    (components.flatMap fun a => components.map (momentPairD a))).toArray

end OpenDP
