import Lean
import OpenDP

open Lean Elab Command

/-- Only the explicit, narrow ABI shapes are supported. Reject everything
    else instead of guessing a representation or ownership convention. -/
def abiType : Expr → Except String String
  | .const n _ =>
    if n == ``OpenDP.Dynamic.Packed then .ok "T"
    else if n == ``OpenDP.Dynamic.PackedMeasurement then .ok "M"
    else if n == ``OpenDP.Dynamic.PackedSpace then .ok "S"
    else if n == ``OpenDP.Dynamic.PackedDomain then .ok "D"
    else if n == ``OpenDP.Dynamic.Value then .ok "V"
    else if n == ``OpenDP.Dynamic.ForeignCallback then .ok "callback"
    else if n == ``OpenDP.Dynamic.ForeignIOCallback then .ok "callback_io"
    else if n == ``UInt64 then .ok "u64"
    else if n == ``UInt8 then .ok "u8"
    else if n == ``Unit then .ok "unit"
    else if n == ``FloatArray then .ok "array"
    else .error s!"unsupported ABI type {n}"
  | .app (.const ``Array _) (.const ``UInt64 _) => .ok "words"
  | .app (.const ``Array _) (.const ``OpenDP.Dynamic.PackedMeasurement _) => .ok "measurements"
  | .app (.app (.const ``Except _) (.const ``UInt64 _)) t => ("!" ++ ·) <$> abiType t
  | .app (.const ``Option _) t => ("?" ++ ·) <$> abiType t
  | .app (.app (.const ``EIO _) (.const ``UInt64 _)) t => ("eio:" ++ ·) <$> abiType t
  | _ => .error "unsupported ABI type expression"

def signature : Expr → Except String (List String × String)
  | .forallE _ t body _ => do
    let arg ← abiType t
    let (args, result) ← signature body
    return (arg :: args, result)
  | t => do return ([], ← abiType t)

run_cmd do
  let env ← getEnv
  let mut rows : Array String := #[]
  let mut modules : Array Name := #[]
  for (name, info) in env.constants.toList do
    if name.toString.startsWith "OpenDP." then
      for ax in ← Lean.collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name}: unapproved axiom {ax}"
    if let some symbol := Lean.getExportNameFor? env name then
      if symbol.toString.startsWith "odp_lean_" then
        match signature info.type with
        | .ok (args, result) =>
          rows := rows.push s!"{symbol}\t{result}\t{String.intercalate " " args}"
          let some idx := env.getModuleIdxFor? name | throwError "missing export module: {name}"
          let modName := env.header.moduleNames[idx.toNat]!
          unless modules.contains modName do
            modules := modules.push modName
        | .error err => throwError "{name}: {err}"
  if rows.isEmpty then throwError "no OpenDP exports found"
  liftIO (IO.FS.writeFile "build/export-modules.txt"
    (String.intercalate "\n" (modules.toList.map (·.toString)) ++ "\n"))
  liftIO (IO.FS.writeFile "build/exports.tsv" (String.intercalate "\n" rows.toList ++ "\n"))
  let errors ← liftTermElabM do
    let info ← getConstInfoInduct ``OpenDP.Dynamic.Error
    info.ctors.mapM fun ctor => do
      let value ← Meta.whnf (mkApp (mkConst ``OpenDP.Dynamic.Error.codeNat) (mkConst ctor))
      let some code ← Meta.getNatValue? value | throwError "nonliteral ABI error code: {ctor}"
      return s!"{ctor.getString!}\t{code}"
  liftIO (IO.FS.writeFile "build/errors.tsv" (String.intercalate "\n" errors ++ "\n"))
