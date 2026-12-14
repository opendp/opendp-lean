module

public import OpenDP.Metrics

@[expose] public section

set_option warningAsError true

namespace OpenDP.Relational

/-- A single row-local map or filter preserves the common bag, including
    multiplicity, at every insertion/deletion radius. -/
theorem filterMap_stable (f : A → Option B) {xs ys : List A} {d : Nat}
    (h : SymmetricClose xs ys d) :
    SymmetricClose (xs.filterMap f) (ys.filterMap f) d := by
  obtain ⟨c,a,b,hx,hy,hd⟩ := h
  refine ⟨c.filterMap f,a.filterMap f,b.filterMap f,?_,?_,?_⟩
  · simpa only [List.filterMap_append] using hx.filterMap f
  · simpa only [List.filterMap_append] using hy.filterMap f
  · exact (Nat.add_le_add (List.length_filterMap_le _ _) (List.length_filterMap_le _ _)).trans hd

/-- Fixed-width integer rows are an experimental semantic carrier, not a
    materialized representation for production dataframe execution. -/
structure RowDomain (n : Nat) where
  columns : Fin n → IntDomain Int

@[reducible]
instance : Domain (RowDomain n) where
  Carrier := Fin n → Int
  member d x := ∀ i, Domain.member (d.columns i) (x i)

abbrev RelationDomain (n : Nat) := VectorDomain (RowDomain n)

/-- Intrinsically scoped integer expressions. Physical names and data
    bindings belong to the frontend/backend adapter. -/
inductive Expr (n : Nat) where
  | column : Fin n → Expr n
  | literal : Int → Expr n
  | clip : Expr n → (lo hi : Int) → lo ≤ hi → Expr n

def Expr.eval (e : Expr n) (row : Fin n → Int) : Int :=
  match e with
  | .column i => row i
  | .literal x => x
  | .clip e lo hi _ => (Bounds.mk (some lo) (some hi)).saturate (e.eval row)

def Expr.domain (e : Expr n) (d : RowDomain n) : IntDomain Int :=
  match e with
  | .column i => d.columns i
  | .literal x => {bounds := ⟨some x,some x⟩}
  | .clip _ lo hi _ => {bounds := ⟨some lo,some hi⟩}

theorem Expr.valid (e : Expr n) (d : RowDomain n) (row : Fin n → Int)
    (h : Domain.member d row) : Domain.member (e.domain d) (e.eval row) := by
  cases e with
  | column i => exact h i
  | literal x => simp [Expr.domain,Expr.eval,Domain.member,Bounds.member]
  | clip e lo hi hlo =>
    change (Bounds.mk (some lo) (some hi)).member
      ((Bounds.mk (some lo) (some hi)).saturate (e.eval row)) ∧
      (Bounds.mk none none).member ((Bounds.mk (some lo) (some hi)).saturate (e.eval row))
    exact ⟨Bounds.saturate_member ⟨some lo,some hi⟩ hlo _,⟨True.intro,True.intro⟩⟩

/-- The first experiment separates deterministic, row-local syntax from
    actual input data. Projection is a simultaneous evaluation of expressions. -/
inductive Plan : Nat → Nat → Type where
  | input : Plan n n
  | project : Vector (Expr n) m → Plan n m
  | filter : Expr n → Expr n → Plan n n
  | seq : Plan n k → Plan k m → Plan n m

def Plan.evalRow : Plan n m → (Fin n → Int) → Option (Fin m → Int)
  | .input, row => some row
  | .project es, row => some (fun i => (es.get i).eval row)
  | .filter l r, row => if l.eval row < r.eval row then some row else none
  | .seq p q, row => (p.evalRow row).bind q.evalRow

def Plan.outputRowDomain : Plan n m → RowDomain n → RowDomain m
  | .input, d => d
  | .project es, d => ⟨fun i => (es.get i).domain d⟩
  | .filter _ _, d => d
  | .seq p q, d => q.outputRowDomain (p.outputRowDomain d)

theorem Plan.validRow (p : Plan n m) (d : RowDomain n) (x : Fin n → Int)
    (hx : Domain.member d x) {y : Fin m → Int} (hy : p.evalRow x = some y) :
    Domain.member (p.outputRowDomain d) y := by
  induction p with
  | input =>
    simp [evalRow] at hy
    subst y
    exact hx
  | project es =>
    simp [evalRow] at hy
    subst y
    exact fun i => (es.get i).valid d x hx
  | filter l r =>
    by_cases h : l.eval x < r.eval x
    · simp [evalRow,h] at hy
      subst y
      exact hx
    · simp [evalRow,h] at hy
  | seq p q ihp ihq =>
    cases hp : p.evalRow x with
    | none => simp [evalRow,hp] at hy
    | some z =>
      exact ihq (p.outputRowDomain d) z (ihp d x hx hp)
        (by simpa [evalRow,hp] using hy)

def Plan.eval (p : Plan n m) (xs : List (Fin n → Int)) : List (Fin m → Int) :=
  xs.filterMap p.evalRow

/-- A plan derives its transformation; there is no independent evaluator
    supplied by the caller. A filter invalidates an exact size restriction. -/
def Plan.certify (p : Plan n m) (d : RelationDomain n) :
    VerifiedTransformation (RelationDomain n) SymmetricDistance
      (RelationDomain m) SymmetricDistance where
  inputDomain := d
  inputMetric := .unit
  outputDomain := {elementDomain := p.outputRowDomain d.elementDomain}
  outputMetric := .unit
  eval := p.eval
  map := id
  inputCompatible := True.intro
  outputCompatible := True.intro
  valid xs hx := by
    refine ⟨True.intro,?_⟩
    intro y hy
    obtain ⟨x,hxmem,hxy⟩ := List.mem_filterMap.mp hy
    exact p.validRow d.elementDomain x (hx.2 x hxmem) hxy
  stable _ _ _ _ _ h := filterMap_stable p.evalRow h

/-- Symbolic composition agrees with the ordinary semantic chaining
    combinator without depending on a backend or introducing a new effect. -/
theorem Plan.seq_eval (p : Plan n k) (q : Plan k m) (xs : List (Fin n → Int)) :
    (Plan.seq p q).eval xs = q.eval (p.eval xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p.evalRow x with
    | none => simpa [Plan.eval,Plan.evalRow,List.filterMap_cons,h] using ih
    | some z =>
      cases hz : q.evalRow z <;>
        simp [Plan.eval,Plan.evalRow,h,hz] at ih ⊢ <;> exact ih

theorem Plan.seq_certify_eval (p : Plan n k) (q : Plan k m) (d : RelationDomain n)
    (xs : List (Fin n → Int)) :
    ((Plan.seq p q).certify d).eval xs =
      (chainCompatible (p.certify d) (q.certify (p.certify d).outputDomain) rfl rfl).eval xs :=
  p.seq_eval q xs

end OpenDP.Relational
