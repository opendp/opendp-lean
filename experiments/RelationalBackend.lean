import Lean
import OpenDP.Relational.Backend

open Lean OpenDP OpenDP.Relational

-- Serialize the very same syntax whose interpretation is certified.
-- This is an experimental interchange, not a public query format.
def exprSyntax : OpenDP.Relational.Expr n → Json
  | .column i => .arr #[toJson "column", toJson i.val]
  | .literal x => .arr #[toJson "literal", toJson x]
  | .clip e lo hi _ => .arr #[toJson "clip", exprSyntax e, toJson lo, toJson hi]

def planSyntax : Plan n m → Json
  | .input => .arr #[toJson "input"]
  | .project es => .arr #[toJson "project", .arr (es.toArray.map exprSyntax)]
  | .filter l r => .arr #[toJson "filter", exprSyntax l, exprSyntax r]
  | .seq p q => .arr #[toJson "seq", planSyntax p, planSyntax q]

def aggregateSyntax : Aggregate n → Json
  | .count => .arr #[toJson "count"]
  | .sum e => .arr #[toJson "sum", exprSyntax e]

def fixture (p : Plan 1 m) (a : Aggregate m) (xs : List Int) : IO Json := do
  let d : RelationDomain 1 := {elementDomain := ⟨fun _ => {}⟩}
  let some k := backendMagnitude p a d 4
    | throw (IO.userError "backend rejected fixture")
  let t := p.certify d
  let some s := a.certify t.outputDomain
    | throw (IO.userError "aggregate rejected fixture")
  let f := chainCompatible t s rfl rfl
  unless k.val == f.map 1 do
    throw (IO.userError "backend bound disagrees with certified map")
  let rows := xs.map (fun x (_ : Fin 1) => x)
  return Json.mkObj [
    ("plan", planSyntax p), ("aggregate", aggregateSyntax a),
    ("rows", toJson (xs.map (fun x => [x]))),
    ("expectedRows", toJson ((p.eval rows).map (fun r => (List.finRange m).map r))),
    ("expected", toJson (f.eval rows)), ("magnitude", toJson k.val)]

def main : IO Unit := do
  let p : Plan 1 1 := .seq (.filter (.literal 0) (.column 0))
    (.project #v[.clip (.column 0) (-3) 5 (by decide)])
  let literal : Plan 1 1 := .project #v[.literal (-2)]
  let d : RelationDomain 1 := {elementDomain := ⟨fun _ => {}⟩}
  let large : Plan 1 1 := .project #v[.literal 9223372036854775807]
  unless (backendMagnitude large (.sum (.column 0)) d 2).isNone do
    throw (IO.userError "partial accumulation overflow accepted")
  unless (backendMagnitude (.project #v[.literal 9223372036854775808])
      (.count : Aggregate 1) d 1).isNone do
    throw (IO.userError "unrepresentable literal accepted")
  let cases ← [
    fixture p (.sum (.column 0)) [-4,8,8,2],
    fixture p .count [],
    fixture p (.sum (.column 0)) [-4],
    fixture literal (.sum (.column 0)) [1,2,3],
    fixture literal (.sum (.column 0)) []
    ].sequence
  IO.println (toJson cases).compress
