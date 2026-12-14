module

public import OpenDP.Transformations.MomentRadius
public import OpenDP.Transformations.CompactGram
import all Init.Data.FloatArray.Basic

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Row-major interchange for aligned bounded fields. The underlying
    domain and adjacency still describe complete rows, not scalars. -/
structure FlatMomentDatasetDomain where
  rows : MomentDatasetDomain MomentFieldDomain
  deriving DecidableEq

def FlatMomentDatasetDomain.offsets (d : FlatMomentDatasetDomain) : Array Nat :=
  d.rows.vector.elementDomain.fields.foldl
    (fun offsets field => offsets.push (offsets.back! + field.width)) #[0]

def FlatMomentDatasetDomain.width (d : FlatMomentDatasetDomain) : Nat :=
  d.offsets.back!

def FlatMomentDatasetDomain.rowCount (d : FlatMomentDatasetDomain) (xs : FloatArray) : Nat :=
  if d.width = 0 then d.rows.vector.size.getD 0 else xs.size / d.width

def FlatMomentDatasetDomain.unpack (d : FlatMomentDatasetDomain) (xs : FloatArray) :
    List (Array FloatArray) :=
  let fields := d.rows.vector.elementDomain.fields
  let offsets := d.offsets
  let width := offsets.back!
  List.ofFn (fun r : Fin (d.rowCount xs) =>
    Array.ofFn (fun i : Fin fields.size =>
      ⟨Array.ofFn (fun j : Fin (fields[i.val]'i.isLt).width =>
        momentRowCoordinate xs (r.val * width + offsets[i.val]! + j.val))⟩))

@[reducible]
instance : Domain FlatMomentDatasetDomain where
  Carrier := FloatArray
  member d xs :=
    xs.size = d.rowCount xs * d.width ∧
    Domain.member d.rows (d.unpack xs)

def FlatMomentDatasetDomain.memberDecidable (d : FlatMomentDatasetDomain) (xs : FloatArray) :
    Decidable (Domain.member d xs) := by
  change Decidable (xs.size = d.rowCount xs * d.width ∧
    Domain.member d.rows (d.unpack xs))
  letI := d.rows.memberDecidable d.rows.vector.elementDomain.memberDecidable (d.unpack xs)
  infer_instance

instance : MetricSpace FlatMomentDatasetDomain SymmetricDistance where
  close d _ xs ys k := SymmetricClose (d.unpack xs) (d.unpack ys) k
  covers a b := ⟨decide (a ≤ b),fun h _ _ _ _ hc =>
    SymmetricClose.weaken hc (of_decide_eq_true h)⟩

/-- The row-major constructor preserves the verified computation and
    changes only its input representation. The membership predicate
    validates shape, row cap, and every aligned field. -/
def flattenMomentInput
    (t : VerifiedTransformation (MomentDatasetDomain MomentFieldDomain)
      SymmetricDistance FloatArrayDomain (L2Distance Rat)) :
    VerifiedTransformation FlatMomentDatasetDomain SymmetricDistance
      FloatArrayDomain (L2Distance Rat) where
  inputDomain := ⟨t.inputDomain⟩
  inputMetric := .unit
  outputDomain := t.outputDomain
  outputMetric := t.outputMetric
  inputCompatible := True.intro
  outputCompatible := t.outputCompatible
  eval xs := t.eval (FlatMomentDatasetDomain.unpack ⟨t.inputDomain⟩ xs)
  map := t.map
  valid xs hx := t.valid _ hx.2
  stable xs ys d hx hy hxy := t.stable _ _ d hx.2 hy.2 hxy

end OpenDP
