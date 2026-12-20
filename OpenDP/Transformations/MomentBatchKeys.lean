module

public import OpenDP.Transformations.MomentBatchPair
public import OpenDP.Measurements.FactorRows
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- A projection is independent of row encounter order. Internal nodes pair
naturals without narrowing to a machine word. Compile with a balanced tree to
avoid repeatedly squaring an accumulator as the tuple grows. -/
inductive MomentKeyProjection where
  | column (index : Nat)
  | pair (left right : MomentKeyProjection)
  deriving DecidableEq

def MomentKeyProjection.compile? (cols : List Nat) : Option MomentKeyProjection :=
  match cols with
  | [] => none
  | [i] => some (.column i)
  | a :: b :: rest => do
    let xs := a :: b :: rest
    let mid := xs.length / 2
    return .pair (← compile? (xs.take mid)) (← compile? (xs.drop mid))
termination_by cols.length
decreasing_by
  all_goals simp; omega

def MomentKeyProjection.valid (s : MomentInputSchema) : MomentKeyProjection → Bool
  | .column j => s.discrete[j]? == some .equality
  | .pair l r => l.valid s && r.valid s

def MomentKeyProjection.eval (read : Nat → Nat) : MomentKeyProjection → Nat
  | .column j => read j
  | .pair l r => Nat.pair (l.eval read) (r.eval read)

def MomentKeyProjection.columns : MomentKeyProjection → List Nat
  | .column j => [j]
  | .pair l r => l.columns ++ r.columns

theorem MomentKeyProjection.eval_eq_iff (p : MomentKeyProjection) (a b : Nat → Nat) :
    p.eval a = p.eval b ↔ ∀ j ∈ p.columns, a j = b j := by
  induction p with
  | column j => simp [eval,columns]
  | pair l r hl hr =>
    simp only [eval,columns,Nat.pair_eq_pair,hl,hr,List.forall_mem_append]

theorem MomentKeyProjection.compile_columns {cols : List Nat} {p : MomentKeyProjection}
    (h : compile? cols = some p) : p.columns = cols := by
  match cols with
  | [] => simp [compile?.eq_def] at h
  | [i] =>
    simp [compile?.eq_def] at h
    subst p
    rfl
  | a :: b :: rest =>
    let xs := a :: b :: rest
    let mid := xs.length / 2
    rw [compile?.eq_def] at h
    change (do return .pair (← compile? (xs.take mid)) (← compile? (xs.drop mid))) = some p at h
    cases hl : compile? (xs.take mid) with
    | none => simp [hl] at h
    | some l =>
      cases hr : compile? (xs.drop mid) with
      | none => simp [hl,hr] at h
      | some r =>
        simp [hl,hr] at h
        subst p
        rw [columns,compile_columns hl,compile_columns hr,List.take_append_drop]
termination_by cols.length
decreasing_by
  all_goals simp; omega

/-- The workload binds names to logical slots, and slots to one or more
physical equality lanes. Factor positions and calendar indices are excluded. -/
def MomentInputSchema.keyProjections? (s : MomentInputSchema) (slots : List (List Nat)) :
    Option {ps : Array MomentKeyProjection // ps.all (MomentKeyProjection.valid s) = true} := do
  let ps ← slots.toArray.mapM MomentKeyProjection.compile?
  if h : ps.all (MomentKeyProjection.valid s) = true then some ⟨ps,h⟩ else none

@[inline] def MomentKeyProjection.read? (ps : Array MomentKeyProjection) (read : Nat → Nat)
    (slot : Nat) : Option Nat :=
  ps[slot]?.map (·.eval read)

theorem MomentBatch.projectedKey_eq (b : MomentBatch) (ps : Array MomentKeyProjection)
    (row slot : Nat) :
    MomentKeyProjection.read? ps (fun j => b.keyAt row j 0) slot =
      MomentKeyProjection.read? ps (fun j => ((b.keyedAt row).1[j]?).getD 0) slot := by
  simp only [b.keyAt_eq]

/-- A logical slot is checked against the number of declared projections by
    the reduction compiler before this total function is used. -/
def MomentKeyProjection.logicalKey (ps : Array MomentKeyProjection) (ks : List Nat) (slot : Nat) : Nat :=
  (read? ps (fun j => ks[j]?.getD 0) slot).getD 0

@[inline] def MomentBatch.projectedPairAt {d : MomentFieldDomain} (s : MomentInputSchema)
    (ps : Array MomentKeyProjection) (features : Array (MomentFieldIndex d)) (b : MomentBatch) :
    Nat → MomentPairObservation :=
  let observe := b.pairAt s features
  fun row => { observe row with
    key := fun slot => (MomentKeyProjection.read? ps (fun j => b.keyAt row j 0) slot).getD 0 }

theorem MomentBatch.projectedPairAt_eq {d : MomentFieldDomain} (s : MomentInputSchema)
    (ps : Array MomentKeyProjection) (features : Array (MomentFieldIndex d)) (b : MomentBatch)
    (h : b.schema = s) (row : Nat) : b.projectedPairAt s ps features row =
    momentPairLift (MomentKeyProjection.logicalKey ps) features (b.keyedAt row) := by
  dsimp only [projectedPairAt]
  rw [b.pairAt_eq s features h]
  unfold momentPairLift MomentKeyProjection.logicalKey
  simp only [b.projectedKey_eq]

def MomentBatch.projectedPairRows {d : MomentFieldDomain} (s : MomentInputSchema)
    (ps : Array MomentKeyProjection) (features : Array (MomentFieldIndex d)) (b : MomentBatch) :
    List (List MomentPairObservation) :=
  b.mapUnitRows (b.projectedPairAt s ps features)

theorem MomentBatch.projectedPairRows_eq {d : MomentFieldDomain} (s : MomentInputSchema)
    (ps : Array MomentKeyProjection) (features : Array (MomentFieldIndex d)) (b : MomentBatch)
    (h : b.schema = s) : b.projectedPairRows s ps features =
    b.units.map (List.map (momentPairLift (MomentKeyProjection.logicalKey ps) features)) := by
  rw [← b.mapUnitRows_eq, projectedPairRows]
  exact congrArg b.mapUnitRows (funext (b.projectedPairAt_eq s ps features h))

def MomentBatch.projectedLagRows {d : MomentFieldDomain} (s : MomentInputSchema)
    (ps : Array MomentKeyProjection) (features : Array (MomentFieldIndex d)) (b : MomentBatch)
    (time slots : Nat) : List (List MomentLagRow) :=
  let observe := b.projectedPairAt s ps features
  b.mapUnitRows fun row => (b.keyAt row time slots, observe row)

theorem MomentBatch.projectedLagRows_eq {d : MomentFieldDomain} (s : MomentInputSchema)
    (ps : Array MomentKeyProjection) (features : Array (MomentFieldIndex d)) (b : MomentBatch)
    (h : b.schema = s) (time slots : Nat) : b.projectedLagRows s ps features time slots =
    b.units.map (fun rows => momentLagLift time slots features rows (MomentKeyProjection.logicalKey ps)) := by
  unfold projectedLagRows momentLagLift
  rw [← b.mapUnitRows_eq]
  apply congrArg (b.mapUnitRows (A := MomentLagRow))
  funext row
  rw [b.keyAt_eq,b.projectedPairAt_eq s ps features h]

/-- A checked factor lane returns its public position or its public fallback.
    The same physical lane cannot be bound as a grouping or calendar key. -/
def MomentBatch.factorLevel? (b : MomentBatch) (row col : Nat) (f : FitFactor) : Option Nat := do
  if b.schema.discrete[col]? != some .factor || f.width > 2^53 || f.other ≥ f.width then none else
  let n ← b.discreteAt? row col
  return if n < f.width then n else f.other

theorem FitFactor.level_eq_packed_position (f : FitFactor) (code : Float) (n : Nat)
    (h : decodeFloat code = some (n : Rat)) :
    f.level code = if n < f.width then n else f.other := by
  by_cases hn : n < f.width <;> simp [FitFactor.level,h,hn]

end OpenDP
