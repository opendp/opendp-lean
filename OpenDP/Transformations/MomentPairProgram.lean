module

public import OpenDP.Transformations.MomentPairJoint
import Mathlib.Data.List.SplitBy
import Mathlib.Data.List.Perm.Subperm

@[expose] public section

namespace OpenDP

open scoped BigOperators
set_option warningAsError true

/-- The coordinate radius is the weighted sum of the certified term
    radii; no independence of terms or protected records is assumed. -/
def momentPairRequestRadius (R : MomentPairTerm → Rat) (request : MomentPairRequest) : Rat :=
  (request.map (fun t => |t.coefficient| * R t)).sum

theorem momentPairRequestRadius_nonneg (R : MomentPairTerm → Rat) (request : MomentPairRequest)
    (hR : ∀ t ∈ request, 0 ≤ R t) : 0 ≤ momentPairRequestRadius R request := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (abs_nonneg _) (hR t ht)

theorem momentPairRequest_perm (request : MomentPairRequest) (us vs : List (List MomentPairObservation))
    (hp : us.Perm vs) :
    request.value (momentPairProtectedData us) = request.value (momentPairProtectedData vs) := by
  unfold MomentPairRequest.value
  congr 1
  apply List.map_congr_left
  intro t _
  rw [momentPairProtected_perm _ _ _ _ _ _ hp]

theorem momentPairRequest_empty (request : MomentPairRequest) :
    request.value (momentPairProtectedData []) = 0 := by
  have hz (t : MomentPairTerm) : momentPairValue (momentPairProtectedData []) t.outer t.inner t.left t.right = 0 := by
    unfold momentPairValue
    apply Finset.sum_eq_zero
    intro i _
    exact Fin.elim0 i
  simp [MomentPairRequest.value,hz]

theorem momentPairRequest_insert (request : MomentPairRequest)
    (us : List (List MomentPairObservation)) (unit : List MomentPairObservation)
    (R : MomentPairTerm → Rat)
    (hstep : ∀ t ∈ request,
      |momentPairValue (momentPairProtectedData (unit::us)) t.outer t.inner t.left t.right -
        momentPairValue (momentPairProtectedData us) t.outer t.inner t.left t.right| ≤ R t) :
    |request.value (momentPairProtectedData (unit::us)) - request.value (momentPairProtectedData us)|
      ≤ momentPairRequestRadius R request := by
  induction request with
  | nil => simp [MomentPairRequest.value,momentPairRequestRadius]
  | cons t ts ih =>
    have ht := hstep t (by simp)
    have hs := ih (fun t ht => hstep t (by simp [ht]))
    let a := momentPairValue (momentPairProtectedData (unit::us)) t.outer t.inner t.left t.right
    let c := momentPairValue (momentPairProtectedData us) t.outer t.inner t.left t.right
    let p := MomentPairRequest.value ts (momentPairProtectedData (unit::us))
    let q := MomentPairRequest.value ts (momentPairProtectedData us)
    change |t.coefficient*a+p-(t.coefficient*c+q)| ≤ |t.coefficient| * R t +
      momentPairRequestRadius R ts
    rw [show t.coefficient*a+p-(t.coefficient*c+q) = t.coefficient*(a-c)+(p-q) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ hs)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg t.coefficient)

/-- Public coordinates refer to the existing checked field domain. The
    key projection is public, but its values are private. -/
def momentPairLift {d : MomentFieldDomain} {K : Type}
    (key : K → Nat → Nat) (features : Array (MomentFieldIndex d)) (row : K × Array FloatArray) :
    MomentPairObservation :=
  ⟨key row.1,
   fun j => if h : j < features.size then
      (decodeFloat (momentFieldCoordinate d row.2 features[j])).getD 0 else 0⟩

def momentPairMagnitude {d : MomentFieldDomain}
    (features : Array (MomentFieldIndex d)) (j : Nat) : Rat :=
  if h : j < features.size then momentFieldMagnitude d features[j] else 0

theorem momentPairMagnitude_nonneg {d : MomentFieldDomain}
    (features : Array (MomentFieldIndex d))
    (h : ∀ j : Fin features.size, 0 ≤ momentFieldMagnitude d features[j.val]) (j : Nat) :
    0 ≤ momentPairMagnitude features j := by
  unfold momentPairMagnitude
  split
  · exact h ⟨j,by assumption⟩
  · decide

theorem momentPairLift_bound {d : MomentFieldDomain} {K : Type}
    (key : K → Nat → Nat) (features : Array (MomentFieldIndex d)) (row : K × Array FloatArray)
    (hx : Domain.member d row.2) (j : Nat) :
    |(momentPairLift key features row).value j| ≤ momentPairMagnitude features j := by
  unfold momentPairLift momentPairMagnitude
  by_cases hj : j < features.size
  · simp only [dite_eq_left hj]
    let f := features[j]
    obtain ⟨hq,hb⟩ := momentRow_decode (d.fields[f.1.val]'f.1.isLt)
      (momentField row.2 f.1.val) (hx.2 f.1) f.2
    change |(decodeFloat (momentFieldCoordinate d row.2 f)).getD 0| ≤ momentFieldMagnitude d f
    rw [show decodeFloat (momentFieldCoordinate d row.2 f) =
      some (momentRowRat (momentField row.2 f.1.val) f.2.val) from hq]
    exact hb
  · simp [hj]

def momentPairProductMagnitude (B : Nat → Rat) (factors : List Nat) : Rat :=
  (factors.map B).prod

theorem momentPairProductMagnitude_nonneg (B : Nat → Rat) (hB : ∀ j, 0 ≤ B j)
    (factors : List Nat) : 0 ≤ momentPairProductMagnitude B factors := by
  induction factors with
  | nil => simp [momentPairProductMagnitude]
  | cons j js ih => exact mul_nonneg (hB j) ih

theorem momentPairProductMagnitude_bound (B : Nat → Rat) (hB : ∀ j, 0 ≤ B j)
    (row : MomentPairObservation) (hx : ∀ j, |row.value j| ≤ B j) (factors : List Nat) :
    |(factors.map row.value).prod| ≤ momentPairProductMagnitude B factors := by
  induction factors with
  | nil => simp [momentPairProductMagnitude]
  | cons j js ih =>
    change |row.value j*(js.map row.value).prod| ≤ B j*momentPairProductMagnitude B js
    rw [abs_mul]
    exact mul_le_mul (hx j) ih (abs_nonneg _) (hB j)

def momentPairTermEnergy (B : Nat → Rat) (t : MomentPairTerm) : Rat :=
  (momentPairProductMagnitude B t.left)^2+(momentPairProductMagnitude B t.right)^2

theorem momentPairTermEnergy_bound (B : Nat → Rat) (hB : ∀ j, 0 ≤ B j)
    (row : MomentPairObservation) (hx : ∀ j, |row.value j| ≤ B j) (t : MomentPairTerm) :
    (List.ofFn (fun j => (momentPairObservationFeature t.left t.right row j)^2)).sum ≤
      momentPairTermEnergy B t := by
  have hl := (sq_le_sq₀ (abs_nonneg _) (momentPairProductMagnitude_nonneg B hB t.left)).mpr
    (momentPairProductMagnitude_bound B hB row hx t.left)
  have hr := (sq_le_sq₀ (abs_nonneg _) (momentPairProductMagnitude_nonneg B hB t.right)).mpr
    (momentPairProductMagnitude_bound B hB row hx t.right)
  rw [sq_abs] at hl hr
  simpa [momentPairTermEnergy,List.ofFn_succ,momentPairObservationFeature] using add_le_add hl hr

def MomentPairGroup.validKey (keyCount : Option Nat) : MomentPairGroup → Bool
  | .key k => keyCount.all (fun n => k < n)
  | _ => true

def MomentPairTerm.valid (featureCount : Nat) (keyCount : Option Nat) (t : MomentPairTerm) : Bool :=
  t.outer.validKey keyCount && t.inner.validKey keyCount &&
    (t.left++t.right).all (fun j => j < featureCount)

/-- Energy of a selected list of physical requests under insertion. -/
structure MomentPairEnergy {K : Type} (domain : MomentGroupedDomain K)
    (key : K → Nat → Nat)
    (features : Array (MomentFieldIndex domain.vector.elementDomain.vector.elementDomain.row))
    (requests : List MomentPairRequest) where
  sqBound : Rat
  rangeSqBound : Rat
  sound (u : List (K × Array FloatArray)) (xs : List (List (K × Array FloatArray)))
    (hu : Domain.member domain.vector.elementDomain u)
    (hx : ∀ v ∈ xs, Domain.member domain.vector.elementDomain v) :
    (requests.map (fun r =>
      (r.value (momentPairProtectedData ((u::xs).map (List.map (momentPairLift key features)))) -
        r.value (momentPairProtectedData (xs.map (List.map (momentPairLift key features)))))^2)).sum ≤ sqBound

def MomentPairEnergy.append {K : Type} {domain : MomentGroupedDomain K} {key : K → Nat → Nat}
    {features : Array (MomentFieldIndex domain.vector.elementDomain.vector.elementDomain.row)}
    {rs ss : List MomentPairRequest} (a : MomentPairEnergy domain key features rs)
    (b : MomentPairEnergy domain key features ss) : MomentPairEnergy domain key features (rs++ss) :=
  ⟨a.sqBound+b.sqBound,a.rangeSqBound+b.rangeSqBound,fun u xs hu hx => by
    rw [List.map_append,List.sum_append]
    exact add_le_add (a.sound u xs hu hx) (b.sound u xs hu hx)⟩

def momentPairScalarEnergy? {K : Type} (domain : MomentGroupedDomain K) (keyCount : Option Nat)
    (key : K → Nat → Nat)
    (features : Array (MomentFieldIndex domain.vector.elementDomain.vector.elementDomain.row))
    (requests : List MomentPairRequest) : Option (MomentPairEnergy domain key features requests) := do
  let b := domain.vector.elementDomain.maxRows
  let B := momentPairMagnitude features
  let R (t : MomentPairTerm) := momentSqrtUpper (momentPairTermEnergy B t)
  let old (t : MomentPairTerm) := momentPairInsertionFactor t.outer t.inner*(b : Rat)*(R t)^2
  let tight (t : MomentPairTerm) := momentPairScalarRadius t.outer t.inner t.left t.right b
    (momentPairProductMagnitude B t.left) (momentPairProductMagnitude B t.right) (R t)
  let radius (t : MomentPairTerm) := min (old t) (tight t)
  let fieldOK (j : Fin features.size) : Prop := 0 ≤
    momentFieldMagnitude domain.vector.elementDomain.vector.elementDomain.row features[j.val]
  let termOK (t : MomentPairTerm) : Prop := t.valid features.size keyCount = true ∧
    0 ≤ R t ∧ momentPairTermEnergy B t ≤ (R t)^2
  letI : DecidablePred fieldOK := fun _ => inferInstance
  letI : DecidablePred termOK := fun _ => inferInstance
  letI : Decidable (∀ j, fieldOK j) := Fintype.decidableForallFintype
  if hf : ∀ j, fieldOK j then
    if ht : ∀ t ∈ requests.flatten, termOK t then
      let hB := momentPairMagnitude_nonneg features hf
      return ⟨(requests.map (fun r => (momentPairRequestRadius radius r)^2)).sum,
        (requests.map (fun r => (momentPairRequestRadius old r)^2)).sum,fun u xs hu hx => by
        let liftUnit (v : List (K × Array FloatArray)) := v.map (momentPairLift key features)
        have hleaf (v : List (K × Array FloatArray)) (hv : Domain.member domain.vector.elementDomain v)
            (row : MomentPairObservation) (hm : row ∈ liftUnit v)
            (t : MomentPairTerm) (he : termOK t) :
            (List.ofFn (fun j => (momentPairObservationFeature t.left t.right row j)^2)).sum ≤ (R t)^2 := by
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
          exact (momentPairTermEnergy_bound B hB _ (momentPairLift_bound key features x (hv.1.2 x hx).1) t).trans he.2.2
        apply List.sum_le_sum
        intro r hr
        have hok (t : MomentPairTerm) (hm : t ∈ r) := ht t (List.mem_flatten.mpr ⟨r,hr,hm⟩)
        have hc := momentPairRequest_insert r (xs.map liftUnit) (liftUnit u) radius (by
          intro t ht
          have hb : (liftUnit u).length ≤ b := by simpa only [liftUnit,List.length_map] using hu.2
          have hR := (hok t ht).2.1
          have hnew row hr := hleaf u hu row hr t (hok t ht)
          have hold (rows : List MomentPairObservation) (hr : rows ∈ xs.map liftUnit)
              (row : MomentPairObservation) (hrow : row ∈ rows) :
              (List.ofFn (fun j => (momentPairObservationFeature t.left t.right row j)^2)).sum ≤ (R t)^2 := by
            obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
            exact hleaf v (hx v hv) row hrow t (hok t ht)
          have hcross (v : List (K × Array FloatArray)) (hv : Domain.member domain.vector.elementDomain v)
              (row : MomentPairObservation) (hr : row ∈ liftUnit v) :
              |momentPairObservationFeature t.left t.right row 0| ≤ momentPairProductMagnitude B t.left ∧
              |momentPairObservationFeature t.left t.right row 1| ≤ momentPairProductMagnitude B t.right := by
            obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hr
            have eval := momentPairLift_bound key features x (hv.1.2 x hx').1
            exact ⟨momentPairProductMagnitude_bound B hB _ eval _,momentPairProductMagnitude_bound B hB _ eval _⟩
          refine le_min (momentPairProtected_insert _ _ _ _ _ _ b hb (R t) hR hold hnew) ?_
          refine momentPairProtected_insert_scalar _ _ _ _ _ _ b hb _ _ (R t)
            (momentPairProductMagnitude_nonneg B hB _) (momentPairProductMagnitude_nonneg B hB _)
            hR hold hnew (hcross u hu) ?_
          intro rows hr row hrow
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
          exact hcross v (hx v hv) row hrow)
        have hn := momentPairRequestRadius_nonneg radius r (fun t _ =>
          le_min (mul_nonneg (mul_nonneg (momentPairInsertionFactor_nonneg _ _) (Nat.cast_nonneg _)) (sq_nonneg _))
            (momentPairScalarRadius_nonneg _ _ _ _ _ _ _ _ (momentPairProductMagnitude_nonneg B hB _)
              (momentPairProductMagnitude_nonneg B hB _)))
        have hh := (sq_le_sq₀ (abs_nonneg _) hn).mpr hc
        rwa [sq_abs] at hh⟩
    else none
  else none

/-- A request has a common Gram basis only when all terms use one grouping
    and the same ordered field product on both sides. -/
def momentPairJointSignature {d : MomentFieldDomain} (features : Array (MomentFieldIndex d))
    (r : MomentPairRequest) : Option (MomentPairGroup × MomentPairGroup × List (Fin d.fields.size)) := do
  let pattern (l : List Nat) := l.mapM (fun j => features[j]?.map (fun f => f.1))
  let first ← r.head?
  let fields ← pattern first.left
  if r.all (fun t => decide (t.outer = first.outer ∧ t.inner = first.inner ∧
      pattern t.left = some fields ∧ pattern t.right = some fields)) then
    some (first.outer,first.inner,fields)
  else none

/-- A valid typed monomial belongs to its complete field product.
    This membership proof does not enumerate that product at runtime. -/
theorem momentProductIndices_mem_fields {d : MomentFieldDomain}
    (is : List (MomentFieldIndex d)) :
    is ∈ momentProductIndices ((is.map (fun i => i.1)).map (momentFieldChoices d)) := by
  induction is with
  | nil => simp [momentProductIndices]
  | cons i is ih =>
    simp only [List.map_cons,momentProductIndices,List.mem_flatMap,List.mem_map]
    refine ⟨i,?_,is,ih,rfl⟩
    exact List.mem_ofFn.mpr ⟨i.2,by cases i; rfl⟩

/-- A nonduplicated selection of monomials has energy at most that of
    the complete product. The larger tensor occurs only in the proof. -/
theorem momentProductBasis_energy {d : MomentFieldDomain} (feature : MomentProductBlock d)
    (ls : List (List (MomentFieldIndex d))) (hn : ls.Nodup)
    (hf : ∀ is ∈ ls, is.map (fun i => i.1) = feature.fields)
    (hs : (decodeFloat feature.scale).getD 0 = 1)
    (xs : Array FloatArray) (hx : Domain.member d xs) :
    (ls.map (fun is => ((is.map (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0)).prod)^2)).sum ≤
      feature.sqBound := by
  have hsubset : ls ⊆ momentProductIndices (feature.fields.map (momentFieldChoices d)) := by
    intro is hi
    rw [← hf is hi]
    exact momentProductIndices_mem_fields is
  obtain ⟨mid,hperm,hsub⟩ := hn.subperm hsubset
  let f (is : List (MomentFieldIndex d)) :=
    ((is.map (fun i => (decodeFloat (momentFieldCoordinate d xs i)).getD 0)).prod)^2
  have hle := (hsub.map f).sum_le_sum (fun q hq => by
    obtain ⟨is,hi,rfl⟩ := List.mem_map.mp hq
    exact sq_nonneg _)
  rw [(hperm.map f).sum_eq] at hle
  apply hle.trans
  simpa only [MomentProductBlock.terms,List.map_map,Function.comp_def,MomentTerm.exact,
    momentFold_product,hs,one_mul,f] using feature.energy_le xs hx

set_option maxHeartbeats 2000000 in
/-- Recover the common feature basis from public coordinate references,
    then check that the actual physical requests are contractions of it. -/
def momentPairJointEnergy? {K : Type} (domain : MomentGroupedDomain K)
    (key : K → Nat → Nat)
    (features : Array (MomentFieldIndex domain.vector.elementDomain.vector.elementDomain.row))
    (requests : List MomentPairRequest) : Option (MomentPairEnergy domain key features requests) := do
  let first ← requests.head?
  let sig ← momentPairJointSignature features first
  let _ ← if requests.all (fun r => decide (momentPairJointSignature features r = some sig)) then some () else none
  let g := sig.1
  let h := sig.2.1
  let feature : MomentProductBlock domain.vector.elementDomain.vector.elementDomain.row := ⟨1,sig.2.2⟩
  let monomials := (requests.flatten.flatMap (fun t => [t.left,t.right])).dedup
  let p := monomials.length
  let basis (i : Fin p) := monomials[i.val]
  let typed (i : Fin p) := (basis i).filterMap (fun j => features[j]?)
  let valid (i : Fin p) : Prop :=
    (basis i).map (fun j => features[j]?) = (typed i).map some ∧
      (typed i).map (fun f => f.1) = feature.fields
  letI : DecidablePred valid := fun _ => inferInstance
  letI : Decidable (∀ i, valid i) := Fintype.decidableForallFintype
  if hbasis : (∀ i, valid i) ∧ (List.ofFn typed).Nodup then do
    let indices := List.finRange p
    let rows ← requests.mapM (fun r => r.mapM fun t => do
      let l ← indices.find? (fun i => basis i == t.left)
      let r ← indices.find? (fun i => basis i == t.right)
      return (finProdFinEquiv (l,r),t.coefficient))
    let selection : Option (List (Fin (p*p))) := rows.mapM (fun
      | [(j,q)] => if q = 1 then some j else none
      | _ => none)
    let contraction : MomentContraction (p*p) ← (selection.bind momentSelection?).orElse (fun _ => momentWeightedContraction? rows)
    let reconstructed := contraction.rows.map (fun ws => ws.map fun w =>
      let ab := finProdFinEquiv.symm w.1
      (⟨g,h,basis ab.1,basis ab.2,w.2⟩ : MomentPairTerm))
    let R := momentSqrtUpper feature.sqBound
    if hr : 0 ≤ R ∧ feature.sqBound ≤ R^2 ∧ (decodeFloat feature.scale).getD 0 = 1 then
      if hc : reconstructed = requests then
        let C := contraction.factor*(momentPairInsertionFactor g h*(domain.vector.elementDomain.maxRows : Rat)*R^2)
        have hval (row : K × Array FloatArray) (i : Fin p) :
            momentPairBasisValue basis (momentPairLift key features row) i =
              ((typed i).map (fun f => (decodeFloat (momentFieldCoordinate _ row.2 f)).getD 0)).prod := by
          let read (f : Option (MomentFieldIndex domain.vector.elementDomain.vector.elementDomain.row)) : Rat :=
            f.elim 0 (fun f => (decodeFloat (momentFieldCoordinate _ row.2 f)).getD 0)
          have hread (j : Nat) : (momentPairLift key features row).value j = read features[j]? := by
            by_cases hj : j < features.size <;> simp [momentPairLift,read,hj]
          unfold momentPairBasisValue
          rw [show (momentPairLift key features row).value = (fun j => read features[j]?) from funext hread]
          rw [show (basis i).map (fun j => read features[j]?) =
            ((basis i).map (fun j => features[j]?)).map read by exact (List.map_map (f := fun j => features[j]?) (g := read)).symm]
          rw [show (basis i).map (fun j => features[j]?) = _ from (hbasis.1 i).1]
          simp only [List.map_map,Function.comp_def,read,Option.elim_some]
        have hfields : ∀ is ∈ List.ofFn typed, is.map (fun i => i.1) = feature.fields := by
          intro is hi
          obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hi
          exact (hbasis.1 i).2
        return ⟨C^2,C^2,fun u xs hu hx => by
          let liftUnit (v : List (K × Array FloatArray)) := v.map (momentPairLift key features)
          have hleaf (v : List (K × Array FloatArray)) (hv : Domain.member domain.vector.elementDomain v)
              (row : MomentPairObservation) (hm : row ∈ liftUnit v) :
              (List.ofFn (fun j => (momentPairBasisValue basis row j)^2)).sum ≤ R^2 := by
            obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
            simp only [hval]
            have he := momentProductBasis_energy feature (List.ofFn typed) hbasis.2 hfields hr.2.2
              x.2 (hv.1.2 x hx).1
            simp only [List.map_ofFn,Function.comp_def] at he
            exact he.trans hr.2.1
          have hfull := momentPairBasisGram_insert_grouping g h basis (xs.map liftUnit) (liftUnit u)
            domain.vector.elementDomain.maxRows (by simpa only [liftUnit,List.length_map] using hu.2) R hr.1
            (fun v hv row hm => by obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv; exact hleaf z (hx z hz) row hm)
            (hleaf u hu)
          have hsel := (contraction.energy_le (fun j =>
            momentPairBasisGram basis g h (liftUnit u::xs.map liftUnit) j -
            momentPairBasisGram basis g h (xs.map liftUnit) j)).trans
              (mul_le_mul_of_nonneg_left hfull (sq_nonneg contraction.factor))
          rw [← hc]
          simp only [reconstructed,List.map_map,Function.comp_def,MomentPairRequest.value,List.map_map,
            momentContractRow_sub,← mul_pow] at hsel ⊢
          let f (ws : List (Fin (p*p) × Rat)) :=
            (momentContractRow ws (momentPairBasisGram basis g h ((u::xs).map liftUnit)) -
              momentContractRow ws (momentPairBasisGram basis g h (xs.map liftUnit)))^2
          have he : List.ofFn (fun i : Fin contraction.rows.length => f contraction.rows[i.val]) =
              contraction.rows.map f := by rw [List.ofFn_getElem_eq_map]
          change (List.ofFn (fun i : Fin contraction.rows.length => f contraction.rows[i.val])).sum ≤ C^2 at hsel
          rw [he] at hsel
          simpa [f,momentContractRow,momentPairBasisGram,liftUnit,List.map_map,Function.comp_def] using hsel⟩
      else none
    else none
  else none

def momentPairEnergyForBlocks? {K : Type} (domain : MomentGroupedDomain K) (keyCount : Option Nat)
    (key : K → Nat → Nat)
    (features : Array (MomentFieldIndex domain.vector.elementDomain.vector.elementDomain.row)) :
    (blocks : List (List MomentPairRequest)) → Option (MomentPairEnergy domain key features blocks.flatten)
  | [] => some ⟨0,0,fun _ _ _ _ => by simp⟩
  | r::rs => do
    let scalar ← momentPairScalarEnergy? domain keyCount key features r
    let best := match momentPairJointEnergy? domain key features r with
      | some joint =>
          let best := if joint.sqBound ≤ scalar.sqBound then joint else scalar
          { best with rangeSqBound := min joint.rangeSqBound scalar.rangeSqBound }
      | none => scalar
    let tail ← momentPairEnergyForBlocks? domain keyCount key features rs
    return best.append tail

attribute [local instance] lexOrd

/-- Regroup the public sensitivity analysis without changing the release.
    Only homogeneous requests participate in a common product certificate;
    heterogeneous requests use the scalar certificate. -/
def momentPairEnergy? {K : Type} (domain : MomentGroupedDomain K) (keyCount : Option Nat)
    (key : K → Nat → Nat)
    (features : Array (MomentFieldIndex domain.vector.elementDomain.vector.elementDomain.row))
    (rs : List MomentPairRequest) : Option (MomentPairEnergy domain key features rs) := do
  let signature := momentPairJointSignature features
  let cmp (a b : MomentPairRequest) := (compare (signature a) (signature b)).isLE
  let ordered := rs.mergeSort cmp
  let blocks := ordered.splitBy (fun a b => decide (signature a = signature b))
  let energy ← momentPairEnergyForBlocks? domain keyCount key features blocks
  have hp : blocks.flatten.Perm rs := by
    dsimp only [blocks]
    rw [List.flatten_splitBy]
    exact List.mergeSort_perm rs cmp
  return ⟨energy.sqBound,energy.rangeSqBound,fun u xs hu hx => by
    rw [← (hp.map _).sum_eq]
    exact energy.sound u xs hu hx⟩

set_option maxHeartbeats 2000000 in
/-- Round a fixed-width exact reduction once per coordinate, using the
    protected-record insertion energy to certify range and joint error. -/
def momentRoundVector {k : Nat} (v : Vector Rat k) : MomentOutput k :=
  ⟨Array.ofFn (fun i : Fin k => momentDecodeRat v[i.val]),by simp⟩

def compileExactMomentDatasetWithEval? {D : Type} [Domain D] (domain : MomentDatasetDomain D)
    {k : Nat} (exact : List (Domain.Carrier D) → Fin k → Rat)
    (computeExact : List (Domain.Carrier D) → Vector Rat k)
    (hcompute : ∀ xs i, (computeExact xs)[i.val] = exact xs i)
    (energy : Rat)
    (hperm : ∀ xs ys, xs.Perm ys → exact xs = exact ys)
    (hstep : ∀ u xs, Domain.member domain.vector.elementDomain u →
      (∀ v ∈ xs, Domain.member domain.vector.elementDomain v) →
      (∑ i, (exact (u::xs) i - exact xs i)^2) ≤ energy)
    (hzero : ∀ i, exact [] i = 0) (rangeEnergy : Rat := energy) :
    Option {p : MomentDatasetProgram domain // ∀ xs, (p.compute xs).val =
      (momentRoundVector (computeExact xs)).val} := do
  let inner := domain.vector.elementDomain
  let n := domain.maxRows
  let C := momentSqrtUpper energy
  let range := max C (momentSqrtUpper rangeEnergy)
  let M := (n : Rat)*range
  let e := momentRoundoff*M+momentUnderflow
  let Q := momentSqrtUpper (k : Rat)
  let E := Q*e
  if h : 0 ≤ C ∧ energy ≤ C^2 ∧ 0 ≤ Q ∧ (k : Rat) ≤ Q^2 ∧ M ≤ momentMaxFinite then
    let F (xs : List (Domain.Carrier D)) : EuclideanSpace ℝ (Fin k) :=
      WithLp.toLp 2 (fun i => (exact xs i : ℝ))
    let compute (xs : List (Domain.Carrier D)) : MomentOutput k :=
      momentRoundVector (computeExact xs)
    have hC : 0 ≤ C := h.1
    have hRange : C ≤ range := le_max_left _ _
    have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (hC.trans hRange)
    have hp (xs ys : List (Domain.Carrier D)) (hxy : xs.Perm ys) : F xs = F ys := by
      ext i
      change (exact xs i : ℝ) = (exact ys i : ℝ)
      rw [hperm xs ys hxy]
    have hs (u : Domain.Carrier D) (xs : List (Domain.Carrier D))
        (hu : Domain.member inner u) (hx : ∀ r ∈ xs, Domain.member inner r) :
        ‖F (u::xs)-F xs‖ ≤ (C : ℝ) := by
      apply (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast hC)).mp
      rw [EuclideanSpace.real_norm_sq_eq]
      change (∑ i : Fin k, ((exact (u::xs) i : ℝ)-(exact xs i : ℝ))^2) ≤ (C : ℝ)^2
      exact_mod_cast (hstep u xs hu hx).trans h.2.1
    have hstable := momentDatasetEdit_close F (Domain.member inner) (C : ℝ)
      (by exact_mod_cast hC) hp hs
    have hz : F [] = 0 := by
      ext i
      change (exact [] i : ℝ) = 0
      simp [hzero]
    have hmag (xs : List (Domain.Carrier D)) (hx : Domain.member domain xs)
        (i : Fin k) : |exact xs i| ≤ M := by
      have hclose : SymmetricClose xs [] xs.length := ⟨[],xs,[],by simp,by simp,by simp⟩
      have hn := hstable xs [] xs.length hx.1.2 (by simp) hclose
      rw [hz,sub_zero] at hn
      have hv := (PiLp.norm_apply_le (F xs) i).trans hn
      change ‖(exact xs i : ℝ)‖ ≤ (xs.length : ℝ)*(C : ℝ) at hv
      rw [Real.norm_eq_abs] at hv
      have hm : |exact xs i| ≤ (xs.length : Rat)*C := by exact_mod_cast hv
      exact hm.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hx.2) hC).trans
        (mul_le_mul_of_nonneg_left hRange (Nat.cast_nonneg _)))
    some ⟨MomentDatasetProgram.ofRadius (domain := domain) compute C E (by
      refine ⟨F,?_,?_⟩
      · intro xs ys dist hx hy hd
        simpa only [Rat.cast_mul,Rat.cast_natCast] using hstable xs ys dist hx.1.2 hy.1.2 hd
      · intro xs hx
        obtain ⟨q,hq,herror⟩ := momentRoundedVector_error (exact xs) M Q
          (hmag xs hx) h.2.2.2.2 hM h.2.2.1 h.2.2.2.1
        refine ⟨q,?_,herror⟩
        intro i
        simpa only [compute,momentRoundVector,momentOutputAt,Array.getElem_ofFn,hcompute] using hq i),
      fun _ => rfl⟩
  else none

/-- Compile one checked equality encoding on the protected-record metric. -/
def compileMomentReductionWithEval? {K : Type} (domain : MomentGroupedDomain K) (keyCount : Option Nat)
    (key : K → Nat → Nat)
    (features : Array (MomentFieldIndex domain.vector.elementDomain.vector.elementDomain.row))
    {logical : Array MomentPairRequest} (layout : CertifiedMomentPairLayout logical) :
    Option {p : MomentDatasetProgram domain // ∀ xs, (p.compute xs).val =
      (momentRoundVector (layout.protectedEncoding (xs.map (List.map (momentPairLift key features))))).val} := do
  let _ ← if logical.all (fun r => r.all (fun t => t.valid features.size keyCount)) then some () else none
  let energy ← momentPairEnergy? domain keyCount key features layout.physical.toList
  let liftUnit (u : List (K × Array FloatArray)) := u.map (momentPairLift key features)
  let lift (xs : List (List (K × Array FloatArray))) := xs.map liftUnit
  let exact (xs : List (List (K × Array FloatArray))) (i : Fin layout.physical.size) :=
    layout.physical[i.val].value (momentPairProtectedData (lift xs))
  compileExactMomentDatasetWithEval? domain exact (fun xs => layout.protectedEncoding (lift xs))
    (fun xs i => by
      simp only [exact,CertifiedMomentPairLayout.protectedEncoding,Vector.getElem_ofFn,
        MomentPairRequest.groupedValueWith_eq])
    energy.sqBound
    (fun _ _ hp => funext (fun _ => momentPairRequest_perm _ _ _ (hp.map liftUnit)))
    (fun u xs hu hx => by
      have hlist : List.ofFn (fun i : Fin layout.physical.size => (exact (u::xs) i-exact xs i)^2) =
          layout.physical.toList.map (fun r =>
            (r.value (momentPairProtectedData (lift (u::xs))) -
              r.value (momentPairProtectedData (lift xs)))^2) := by
        apply List.ext_getElem
        · simp
        · intro i hi hj
          simp [exact]
      rw [← List.sum_ofFn,hlist]
      exact energy.sound u xs hu hx)
    (fun _ => momentPairRequest_empty _) energy.rangeSqBound

@[inline] def compileMomentReduction? {K : Type} (domain : MomentGroupedDomain K) (keyCount : Option Nat)
    (key : K → Nat → Nat)
    (features : Array (MomentFieldIndex domain.vector.elementDomain.vector.elementDomain.row))
    {logical : Array MomentPairRequest} (layout : CertifiedMomentPairLayout logical) :
    Option (MomentDatasetProgram domain) :=
  (compileMomentReductionWithEval? domain keyCount key features layout).map Subtype.val

end OpenDP
