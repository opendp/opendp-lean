module

public import OpenDP.Relational.Aggregate

@[expose] public section

set_option warningAsError true

namespace OpenDP.Relational

/-- Initial external execution subset: non-null signed 64-bit integers. -/
def fitsI64 (x : Int) : Bool :=
  decide (-9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807)

def Expr.backendSupported : Expr n → Bool
  | .column _ => true
  | .literal x => fitsI64 x
  | .clip e lo hi _ => e.backendSupported && fitsI64 lo && fitsI64 hi

def Plan.backendSupported : Plan n m → Bool
  | .input => true
  | .project es => !es.toArray.isEmpty && es.toArray.all Expr.backendSupported
  | .filter l r => l.backendSupported && r.backendSupported
  | .seq p q => p.backendSupported && q.backendSupported

def Aggregate.backendSupported : Aggregate n → Bool
  | .count => true
  | .sum e => e.backendSupported

/-- Restrict the backend input to at most maxRows records. This is a public
    input contract, not a count obtained from private data. The symmetric
    bound handles every partial accumulation, not only the final result. -/
def backendMagnitude (p : Plan n m) (a : Aggregate m) (d : RelationDomain n)
    (maxRows : Nat) :
    Option {k : Nat // (∀ row, Domain.member (p.outputRowDomain d.elementDomain) row →
      (a.term row).natAbs ≤ k) ∧ maxRows*k ≤ 9223372036854775807} := do
  if !(decide (0 < n) && p.backendSupported && a.backendSupported) then none
  else
    let ⟨k,h⟩ ← a.magnitude (p.outputRowDomain d.elementDomain)
    if hr : maxRows*k ≤ 9223372036854775807 then some ⟨k,h,hr⟩ else none

/-- Any subbag of the row-local output is a valid partial accumulation:
    all its rows satisfy the output domain and its length is at most maxRows.
    Thus this theorem also covers arbitrary parallel reduction trees. -/
theorem aggregate_partial_i64 (a : Aggregate n) (d : RowDomain n)
    (maxRows k : Nat)
    (hb : ∀ row, Domain.member d row → (a.term row).natAbs ≤ k)
    (hr : maxRows*k ≤ 9223372036854775807)
    (xs : List (Fin n → Int)) (hx : ∀ x ∈ xs, Domain.member d x)
    (hlen : xs.length ≤ maxRows) :
    -9223372036854775808 ≤ a.eval xs ∧ a.eval xs ≤ 9223372036854775807 := by
  have hc : SymmetricClose xs [] maxRows :=
    ⟨[],xs,[],by simp,by simp,by simpa using hlen⟩
  have h := sumMap_stable a.term k (fun x hm => hb x (hx x hm))
    (fun y hy => by simp at hy) hc
  change a.eval xs ≤ (0 : Int) + ↑(maxRows*k) ∧
    (0 : Int) ≤ a.eval xs + ↑(maxRows*k) at h
  omega

end OpenDP.Relational
