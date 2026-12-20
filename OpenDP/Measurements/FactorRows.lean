module

public import OpenDP.Measurements.DesignRows
import all Init.Data.FloatArray.Basic

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Labels are public UTF-8 strings. Only the adapter translates labels to
    code positions. The native row map handles every value of the code slot. -/
structure FitFactor where
  column : Nat
  name : String
  levels : List String
  reference : Nat
  other : Nat
  deriving DecidableEq

def FitFactor.width (f : FitFactor) : Nat := f.levels.length

def FitFactor.field (f : FitFactor) : L2FloatRowDomain := ⟨f.width,1,true⟩

def FitFactor.validSlot (f : FitFactor) (d : MomentFieldDomain) : Bool :=
  !f.name.isEmpty && f.width > 0 && f.width ≤ 2^53 && f.levels.eraseDups == f.levels &&
    f.reference < f.width && f.other < f.width &&
    d.fields[f.column]?.any (fun s => s.width == 1 && s.radius == ((f.width-1 : Nat) : Rat))

def FitFactor.fields (f : FitFactor) (d : MomentFieldDomain) : MomentFieldDomain :=
  ⟨d.fields.push f.field⟩

def FitFactor.domain (f : FitFactor) (d : MomentDatasetDomain MomentFieldDomain) :
    MomentDatasetDomain MomentFieldDomain :=
  momentDatasetDomain (f.fields d.vector.elementDomain) d.maxRows d.vector.size.isSome

/-- Fractions and out-of-range or nonfinite codes pool into the public fallback. -/
def FitFactor.level (f : FitFactor) (x : Float) : Nat :=
  match decodeFloat x with
  | some q =>
    let n := q.num.toNat
    if q.den == 1 && 0 ≤ q && n < f.width then n else f.other
  | none => f.other

theorem FitFactor.level_lt (f : FitFactor) (x : Float) (h : f.other < f.width) :
    f.level x < f.width := by
  unfold FitFactor.level
  split
  · dsimp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      exact hc.2
    · exact h
  · exact h

def FitFactor.indicators (f : FitFactor) (level : Nat) : FloatArray :=
  ⟨Array.ofFn (fun j : Fin f.width => if j.val = level then 1 else 0)⟩

def FitFactor.row (f : FitFactor) (x : Array FloatArray) : FloatArray :=
  f.indicators (f.level (momentRowCoordinate (momentField x f.column) 0))

theorem FitFactor.indicators_coordinate (f : FitFactor) (level j : Nat) (hj : j < f.width) :
    momentRowCoordinate (f.indicators level) j = if j = level then 1 else 0 := by
  simp [momentRowCoordinate,FitFactor.indicators,FloatArray.get?,FloatArray.size,hj,FloatArray.get]

private theorem factorDecodeOne : decodeFloat (1 : Float) = some 1 := by
  change some (FloatLib.Numerics.Dyadic.mk false (2^52) (-52)).toRat = some 1
  rw [FloatLib.Numerics.Dyadic.toRat_mk_false]
  norm_num

theorem FitFactor.indicators_decode (f : FitFactor) (level : Nat) {j : Nat} (hj : j < f.width) :
    decodeFloat (momentRowCoordinate (f.indicators level) j) = some (if j = level then 1 else 0) := by
  rw [f.indicators_coordinate _ _ hj]
  by_cases h : j = level
  · simp [h,factorDecodeOne]
  · simp [h,nativeFloat_decode_zero]

theorem FitFactor.row_decode (f : FitFactor) (x : Array FloatArray) {j : Nat}
    (hj : j < f.width) :
    decodeFloat (momentRowCoordinate (f.row x) j) =
      some (if j = f.level (momentRowCoordinate (momentField x f.column) 0) then 1 else 0) :=
  f.indicators_decode _ hj

theorem FitFactor.row_rat (f : FitFactor) (x : Array FloatArray) {j : Nat}
    (hj : j < f.width) :
    momentRowRat (f.row x) j =
      if j = f.level (momentRowCoordinate (momentField x f.column) 0) then 1 else 0 := by
  rw [momentRowRat,f.row_decode x hj,Option.getD_some]

theorem FitFactor.indicators_identities (f : FitFactor) (level : Nat) (h : level < f.width) :
    let e := fun j : Fin f.width => momentRowRat (f.indicators level) j.val
    (∑ j, e j) = 1 ∧ (∀ j, e j ^ 2 = e j) ∧
      (∀ j k, j ≠ k → e j * e k = 0) ∧ (∑ j, e j ^ 2) = 1 := by
  let k : Fin f.width := ⟨level,h⟩
  have he (j : Fin f.width) : momentRowRat (f.indicators level) j.val = if j = k then 1 else 0 := by
    rw [momentRowRat,f.indicators_decode _ j.isLt,Option.getD_some]
    simp only [← Fin.val_inj]
    rfl
  dsimp
  simp_rw [he]
  have hs (j : Fin f.width) : ((if j = k then 1 else 0 : Rat)^2) = if j = k then 1 else 0 := by
    split <;> norm_num
  simp_rw [hs]
  refine ⟨by simp,fun _ => trivial,?_,by simp⟩
  intro i j hij
  by_cases hi : i = k
  · have hj : j ≠ k := fun hj => hij (hi.trans hj.symm)
    simp [hi,hj]
  · simp [hi]

theorem FitFactor.row_identities (f : FitFactor) (x : Array FloatArray) (h : f.other < f.width) :
    let e := fun j : Fin f.width => momentRowRat (f.row x) j.val
    (∑ j, e j) = 1 ∧ (∀ j, e j ^ 2 = e j) ∧
      (∀ j k, j ≠ k → e j * e k = 0) ∧ (∑ j, e j ^ 2) = 1 :=
  f.indicators_identities _ (f.level_lt _ h)

theorem FitFactor.indicators_member (f : FitFactor) (level : Nat) (h : level < f.width) :
    Domain.member f.field (f.indicators level) := by
  refine ⟨by simp [FitFactor.indicators,FitFactor.field,FloatArray.size],by norm_num [FitFactor.field],?_,?_,?_⟩
  · intro j
    rw [f.indicators_decode _ j.isLt]
    rfl
  · change (List.ofFn (fun j : Fin f.width => momentRowRat (f.indicators level) j.val ^ 2)).sum ≤ 1^2
    rw [List.sum_ofFn,(f.indicators_identities level h).2.2.2]
    decide
  · intro _ j
    rw [momentRowRat,f.indicators_decode _ j.isLt,Option.getD_some]
    split <;> decide

theorem FitFactor.row_member (f : FitFactor) (x : Array FloatArray) (h : f.other < f.width) :
    Domain.member f.field (f.row x) :=
  f.indicators_member _ (f.level_lt _ h)

def FitFactor.append (f : FitFactor) (x : Array FloatArray) : Array FloatArray :=
  x.push (f.row x)

theorem FitFactor.append_rat (f : FitFactor) (x : Array FloatArray) {d : MomentFieldDomain}
    (hx : Domain.member d x) {j : Nat} (hj : j < f.width) :
    momentRowRat (momentField (f.append x) d.fields.size) j =
      if j = f.level (momentRowCoordinate (momentField x f.column) 0) then 1 else 0 := by
  rw [show momentField (f.append x) d.fields.size = f.row x by
    simp [FitFactor.append,momentField,← hx.1]]
  exact f.row_rat x hj

def FitFactor.makeRows? (f : FitFactor) (d : MomentDatasetDomain MomentFieldDomain) :
    Option (Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      (MomentDatasetDomain MomentFieldDomain) SymmetricDistance) :=
  if f.validSlot d.vector.elementDomain then
    if h : f.other < f.width then
      some (makeMomentUnitMap d.vector.elementDomain (f.fields d.vector.elementDomain) d.maxRows
        d.vector.size.isSome f.append (fun x hx =>
          momentAppendField_member _ _ _ _ hx (f.row_member x h)))
    else none
  else none

/-- Formula nodes use the code slot as a marker. Expand after collecting
    normalized terms so that a matching global monomial controls deviations
    regardless of where it appears. The appended field owns the indicators. -/
def FitFactor.expand? (f : FitFactor) (d : MomentDatasetDomain MomentFieldDomain)
    (design : LinearFitDesign) : Option LinearFitLayout := do
  if !f.validSlot d.vector.elementDomain ||
      (design.responses ++ design.weight.toList).any (fun i => i.1 == f.column) ||
      (design.responses ++ design.weight.toList ++ design.terms.flatten).any
        (fun i => (i.index? d.vector.elementDomain).isNone) ||
      !design.terms.flatten.any (fun i => i.1 == f.column) then none else
  let field := d.vector.elementDomain.fields.size
  let terms := design.terms.flatMap fun t =>
    let numeric := t.filter (fun i => i.1 != f.column)
    if numeric == t then [t] else
    let omitReference := if numeric.isEmpty then design.intercept else design.terms.contains numeric
    ((List.range f.width).filter (fun j => !omitReference || j != f.reference)).map
      (fun j => numeric ++ [(field,j)])
  let result : LinearFitLayout := ⟨f.domain d,{ design with terms := terms.eraseDups }⟩
  if result.valid then some result else none

/-- Partition reduction preserves all non-indicator powers, including the
    single weight inserted by the summary layout. -/
inductive FactorGate where
  | pooled
  | level (j : Nat)
  | zero
  deriving DecidableEq

def FactorGate.add (g : FactorGate) (j : Nat) : FactorGate :=
  match g with
  | .pooled => .level j
  | .level k => if j = k then .level k else .zero
  | .zero => .zero

def FactorGate.value (g : FactorGate) (e : Nat → Rat) : Rat :=
  match g with
  | .pooled => 1
  | .level j => e j
  | .zero => 0

theorem FactorGate.add_value (g : FactorGate) (j : Nat) (e : Nat → Rat)
    (he : ∀ j, e j = 0 ∨ e j = 1) (hd : ∀ j k, j ≠ k → e j * e k = 0) :
    (g.add j).value e = e j * g.value e := by
  cases g with
  | pooled => simp [add,value]
  | zero => simp [add,value]
  | level k =>
    by_cases h : j = k
    · subst k
      rcases he j with h | h <;> simp [add,value,h]
    · simp [add,value,h,hd j k h]

def factorReduce (field : Nat) : LinearTerm → FactorGate × LinearTerm
  | [] => (.pooled,[])
  | (i,j) :: tail =>
    let (gate,numeric) := factorReduce field tail
    if i = field then (gate.add j,numeric) else (gate,(i,j) :: numeric)

def readLinearTerm (x : LinearFieldRef → Rat) (t : LinearTerm) : Rat := (t.map x).prod

theorem factorReduce_exact (field : Nat) (term : LinearTerm) (x : LinearFieldRef → Rat)
    (he : ∀ j, x (field,j) = 0 ∨ x (field,j) = 1)
    (hd : ∀ j k, j ≠ k → x (field,j) * x (field,k) = 0) :
    readLinearTerm x term =
      (factorReduce field term).1.value (fun j => x (field,j)) *
        readLinearTerm x (factorReduce field term).2 := by
  induction term with
  | nil => simp [readLinearTerm,factorReduce,FactorGate.value]
  | cons ref tail ih =>
    obtain ⟨i,j⟩ := ref
    simp only [readLinearTerm,List.map_cons,List.prod_cons]
    change x (i,j) * readLinearTerm x tail = _
    rw [ih]
    by_cases hi : i = field
    · subst i
      simp only [factorReduce,ite_true,FactorGate.add_value _ _ _ he hd,readLinearTerm]
      ring
    · simp only [factorReduce,hi,ite_false,readLinearTerm,List.map_cons,List.prod_cons]
      ring

theorem factorPooled_exact (field width : Nat) (numeric : LinearTerm) (x : LinearFieldRef → Rat)
    (h : ((List.range width).map fun j => x (field,j)).sum = 1) :
    readLinearTerm x numeric =
      ((List.range width).map fun j => readLinearTerm x ((field,j) :: numeric)).sum := by
  simp only [readLinearTerm,List.map_cons,List.prod_cons]
  let c := (numeric.map x).prod
  change c = ((List.range width).map (fun j => x (field,j) * c)).sum
  have hm : ((List.range width).map (fun j => x (field,j) * c)) =
      (((List.range width).map (fun j => x (field,j))).map (· * c)) := by
    simp [Function.comp_def]
  rw [hm,List.sum_map_mul_right]
  simp [Function.comp_def,h]

/-- Include a whole joint partition when any gated statistic is requested
    for that monomial. Pooled-only numeric statistics retain their own
    allocation, including response Gram entries with no gated consumer. -/
def factorFitRequests (l : LinearFitLayout) (field : Nat) : List RowMomentRequest := Id.run do
  let terms := l.summaryLayout.monomials.map (factorReduce field)
  let gated := ((terms.filter fun (g,_) => match g with
    | .level _ => true
    | _ => false).map Prod.snd).eraseDups
  let mut blocks : List RowFieldBlock := []
  let mut selected : List LinearTerm := []
  for t in gated do
    let numeric := t.filter (fun r => some r != l.design.weight)
    let fs := field :: (l.design.weight.toList ++ numeric).map Prod.fst
    if t.all (fun (i,_) => l.fields.fields[i]?.any (·.width == 1)) then
      let square := match fs.reverse with | a :: b :: _ => a == b | _ => false
      blocks := blocks ++ [if square then ⟨1,fs.dropLast,.compact rowGramOffScale⟩ else ⟨1,fs,.product⟩]
    else
      blocks := blocks ++ [⟨1,field :: t.flatMap (fun (i,j) => [i,j]),.slice⟩]
  let pooled := ((terms.filter fun (g,t) => g == .pooled && !gated.contains t).map Prod.snd).eraseDups
  for t in pooled do
    if t.all (fun (i,_) => l.fields.fields[i]?.any (·.width == 1)) then
      blocks := blocks ++ [⟨1,t.map Prod.fst,.product⟩]
    else
      selected := selected ++ [t]
  return (if blocks.isEmpty then [] else [.fields blocks]) ++
    (if selected.isEmpty then [] else [fitPolynomialRequest selected])

def factorPrimitiveRefs (field width : Nat) (t : LinearTerm) (partition : Bool) : List LinearTerm :=
  match factorReduce field t with
  | (.zero,_) => []
  | (.level j,numeric) => [(field,j) :: numeric]
  | (.pooled,numeric) =>
    if partition then (List.range width).map (fun j => (field,j) :: numeric) else [numeric]

theorem factorPrimitiveRefs_exact (field width : Nat) (t : LinearTerm) (partition : Bool)
    (x : LinearFieldRef → Rat)
    (he : ∀ j, x (field,j) = 0 ∨ x (field,j) = 1)
    (hd : ∀ j k, j ≠ k → x (field,j) * x (field,k) = 0)
    (hone : ((List.range width).map fun j => x (field,j)).sum = 1) :
    readLinearTerm x t = ((factorPrimitiveRefs field width t partition).map (readLinearTerm x)).sum := by
  rw [factorReduce_exact field t x he hd]
  unfold factorPrimitiveRefs
  cases h : factorReduce field t with
  | mk gate numeric =>
    cases gate with
    | zero => simp [FactorGate.value]
    | level j => simp [FactorGate.value,readLinearTerm]
    | pooled =>
      cases partition
      · simp [FactorGate.value]
      · simp only [FactorGate.value,one_mul,ite_true,List.map_map,Function.comp_def]
        exact factorPooled_exact field width numeric x hone

def factorRead (x : Array FloatArray) (ref : LinearFieldRef) : Rat :=
  momentRowRat (momentField x ref.1) ref.2

theorem FitFactor.append_oneHot (f : FitFactor) (d : MomentFieldDomain)
    (x : Array FloatArray) (hx : Domain.member d x) (ho : f.other < f.width) :
    let k := f.level (momentRowCoordinate (momentField x f.column) 0)
    ∀ j, factorRead (f.append x) (d.fields.size,j) = if j = k then 1 else 0 := by
  dsimp
  intro j
  by_cases hj : j < f.width
  · exact f.append_rat x hx hj
  · have hk := f.level_lt (momentRowCoordinate (momentField x f.column) 0) ho
    have hn : j ≠ f.level (momentRowCoordinate (momentField x f.column) 0) := by omega
    have hz : momentRowCoordinate (f.row x) j = 0 := by
      simp [momentRowCoordinate,FloatArray.get?,FloatArray.size,FitFactor.row,FitFactor.indicators,hj]
    have hm : momentField (f.append x) d.fields.size = f.row x := by
      simp [FitFactor.append,momentField,← hx.1]
    simp only [factorRead,hm,momentRowRat,hz,nativeFloat_decode_zero,Option.getD_some,ite_eq_right (fun he => False.elim (hn he))]

theorem FitFactor.primitives_exact (f : FitFactor) (d : MomentFieldDomain) (x : Array FloatArray)
    (hx : Domain.member d x) (ho : f.other < f.width) (t : LinearTerm) (partition : Bool) :
    let read := factorRead (f.append x)
    readLinearTerm read t =
      ((factorPrimitiveRefs d.fields.size f.width t partition).map (readLinearTerm read)).sum := by
  dsimp only
  have he := f.append_oneHot d x hx ho
  dsimp only at he
  apply factorPrimitiveRefs_exact
  · intro j
    rw [he]
    split <;> simp
  · intro j k hjk
    rw [he j,he k]
    split <;> split <;> simp_all
  · simp_rw [he]
    have hk := f.level_lt (momentRowCoordinate (momentField x f.column) 0) ho
    let k := f.level (momentRowCoordinate (momentField x f.column) 0)
    change ((List.range f.width).map (fun j => (if j = k then 1 else 0 : Rat))).sum = 1
    have hs (js : List Nat) (hn : js.Nodup) :
        ((js.map fun j => (if j = k then 1 else 0 : Rat)).sum) =
          if k ∈ js then 1 else 0 := by
      induction js with
      | nil => simp
      | cons j js ih =>
        obtain ⟨hj,ht⟩ := List.nodup_cons.mp hn
        by_cases h : j = k
        · subst j
          simp [ih ht,hj]
        · simp [ih ht,h,Ne.symm h]
    rw [hs _ List.nodup_range]
    simp [show k < f.width from hk]

def factorMoment? (d : MomentFieldDomain) (xs : LinearTerm) :
    Option (MomentTerm (MomentFieldIndex d)) :=
  (xs.mapM (fun i => RowFieldRef.index? i d)).map (fun is => ⟨1,is⟩)

private theorem factorMapM_cons {A B : Type} {f : A → Option B} {x : A} {xs : List A}
    {ys : List B} (h : (x :: xs).mapM f = some ys) :
    ∃ y, f x = some y ∧ ∃ tail, xs.mapM f = some tail ∧ y :: tail = ys := by
  rw [List.mapM_cons] at h
  change ((f x).bind (fun y => (xs.mapM f).bind (fun tail => some (y::tail)))) = some ys at h
  simpa only [Option.bind_eq_some_iff,Option.some.injEq] using h

theorem factorMoment_exact {d : MomentFieldDomain} {xs : LinearTerm} {term}
    (h : factorMoment? d xs = some term) (row : Array FloatArray) :
    term.exact (fun i => (decodeFloat (momentFieldCoordinate d row i)).getD 0) =
      readLinearTerm (factorRead row) xs := by
  obtain ⟨is,hi,rfl⟩ := Option.map_eq_some_iff.mp h
  clear h
  rw [MomentTerm.exact,momentFold_product,factorDecodeOne,Option.getD_some,one_mul]
  induction xs generalizing is with
  | nil =>
    simp only [List.mapM_nil,Option.pure_def,Option.some.injEq] at hi
    subst is
    rfl
  | cons r rs ih =>
    obtain ⟨i,hir,tail,htail,his⟩ := factorMapM_cons hi
    subst is
    have hr := RowFieldRef.index_values hir
    simp only [readLinearTerm,List.map_cons,List.prod_cons]
    rw [ih tail htail]
    congr 1
    rw [← hr]
    rfl

structure CertifiedFactorView (f : FitFactor) (d : MomentFieldDomain)
    (physical : Array (MomentCoordinate (MomentFieldIndex (f.fields d)))) (term : LinearTerm) where
  weights : List (Fin physical.size × Rat)
  sound : ∀ row, Domain.member d row →
    readLinearTerm (factorRead (f.append row)) term =
      (weights.map (fun w => w.2 * physical[w.1.val].exact
        (fun i => (decodeFloat (momentFieldCoordinate (f.fields d) (f.append row) i)).getD 0))).sum

/-- Exact polynomial checks certify the aliases and sums. Their meaning as
    treatment-basis statistics additionally uses the one-hot image theorem. -/
def certifyFactorView? (f : FitFactor) (d : MomentFieldDomain) (ho : f.other < f.width)
    (physical : Array (MomentCoordinate (MomentFieldIndex (f.fields d))))
    (index : RowMonomialIndex) (term : LinearTerm) : Option (CertifiedFactorView f d physical term) := do
  let (gate,numeric) := factorReduce d.fields.size term
  let partition := gate == .pooled &&
    (factorMoment? (f.fields d) numeric).all (fun t => (index.propose? (.term t)).isNone)
  let refs := factorPrimitiveRefs d.fields.size f.width term partition
  match hprimitive : refs.mapM (factorMoment? (f.fields d)) with
  | none => none
  | some primitive => do
    have sound (row : Array FloatArray) (hr : Domain.member d row) :
        readLinearTerm (factorRead (f.append row)) term =
          (MomentCoordinate.sum primitive).exact
            (fun i => (decodeFloat (momentFieldCoordinate (f.fields d) (f.append row) i)).getD 0) := by
      -- The successful mapM witnesses the correspondence between public
      -- field/component references and the typed physical coordinates.
      rw [f.primitives_exact d row hr ho term partition,MomentCoordinate.sum_exact]
      have eq (rs : List LinearTerm) (ts : List (MomentTerm (MomentFieldIndex (f.fields d))))
          (hm : rs.mapM (factorMoment? (f.fields d)) = some ts) :
          (rs.map (readLinearTerm (factorRead (f.append row)))).sum =
            (ts.map (fun t => t.exact (fun i =>
              (decodeFloat (momentFieldCoordinate (f.fields d) (f.append row) i)).getD 0))).sum := by
        induction rs generalizing ts with
        | nil =>
          simp only [List.mapM_nil,Option.pure_def,Option.some.injEq] at hm
          subst ts
          rfl
        | cons r rs ih =>
          obtain ⟨t,ht,tail,htail,rfl⟩ := factorMapM_cons hm
          simp only [List.map_cons,List.sum_cons]
          rw [← factorMoment_exact ht,ih _ htail]
      exact eq refs primitive hprimitive
    match h : primitive with
    | [] =>
      return ⟨[],fun row hr => by
        have hs := sound row hr
        rw [h,MomentCoordinate.sum_exact] at hs
        exact hs⟩
    | [one] =>
      let (i,q) ← index.propose? (.term one)
      let v ← certifyMomentAlias? physical (.term one) i q
      return ⟨[(v.index,v.ratio)],fun row hr => by
        have hs := sound row hr
        rw [h] at hs
        have ha := v.sound (fun i =>
          (decodeFloat (momentFieldCoordinate (f.fields d) (f.append row) i)).getD 0)
        simp only [MomentCoordinate.sum] at hs
        simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using hs.trans ha⟩
    | _ =>
      let weights ← primitive.mapM (fun t => index.propose? (.term t))
      let checked ← certifyMomentLinearView? physical (MomentCoordinate.sum primitive) weights
      return ⟨checked.weights,fun row hr => (sound row hr).trans (checked.sound _)⟩

def factorViewRows? (f : FitFactor) (d : MomentFieldDomain) (ho : f.other < f.width)
    (physical : Array (MomentCoordinate (MomentFieldIndex (f.fields d))))
    (terms : List LinearTerm) : Option (List (List (Nat × Rat))) := do
  let index := rowMonomialIndex physical
  terms.mapM fun t => do
    let view ← certifyFactorView? f d ho physical index t
    return view.weights.map fun (i,q) => (i.val,q)

end OpenDP
