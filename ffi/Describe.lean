import Lean
import OpenDP

open Lean Elab Command
open OpenDP.Dynamic (MetricKey NumericDType)

/-- Preserve the existing public names while deriving their numbers from Lean. -/
def dtypeSuffix : NumericDType → String
  | .nat => ""
  | .f64 => "_FLOAT"
  | .f32 => "_FLOAT32"
  | .i8 => "_I8"
  | .i16 => "_I16"
  | .i32 => "_I32"
  | .i64 => "_I64"
  | .u8 => "_U8"
  | .u16 => "_U16"
  | .u32 => "_U32"

def metricName : MetricKey → String
  | .absolute q => "ABSOLUTE" ++ dtypeSuffix q
  | .absoluteRat => "ABSOLUTE_RAT"
  | .l2Rat => "L2_RAT"
  | .directional => "DIRECTIONAL"
  | .length => "LENGTH"
  | .symmetric => "SYMMETRIC"
  | .l1 q => "L1" ++ dtypeSuffix q
  | .l2 .nat => "L2_NAT"
  | .l2 .f64 => "L2"
  | .l2 q => "L2" ++ dtypeSuffix q
  | .lInf q b => "LINF" ++ dtypeSuffix q ++ if b then "_MONOTONIC" else ""
  | .l01Inf q => "L01INF" ++ dtypeSuffix q
  | .l02Inf q => "L02INF" ++ dtypeSuffix q
  | .discrete => "DISCRETE"
  | .momentBounds => "MOMENT_BOUNDS"
  | .host => "EXTRINSIC"

/-- Only the explicit, narrow ABI shapes are supported. Reject everything
    else instead of guessing a representation or ownership convention. -/
def abiType : Expr → Except String String
  | .const n _ =>
    if n == ``OpenDP.Dynamic.Packed then .ok "T"
    else if n == ``OpenDP.Dynamic.PackedMeasurement then .ok "M"
    else if n == ``OpenDP.Dynamic.PackedSpace then .ok "S"
    else if n == ``OpenDP.Dynamic.PackedDomain then .ok "D"
    else if n == ``OpenDP.Dynamic.Value then .ok "V"
    else if n == ``OpenDP.Dynamic.HostReference then .ok "host_ref"
    else if n == ``OpenDP.Dynamic.ForeignCallback then .ok "callback"
    else if n == ``OpenDP.Dynamic.ForeignIOCallback then .ok "callback_io"
    else if n == ``UInt64 then .ok "u64"
    else if n == ``UInt8 then .ok "u8"
    else if n == ``Unit then .ok "unit"
    else if n == ``FloatArray then .ok "array"
    else if n == ``ByteArray then .ok "bytes"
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
  let metrics ← MetricKey.all.mapM fun key => do
    let tag := key.spec.tag
    unless tag < 256 && decide (MetricKey.ofSelector tag.toUInt8 = some key) do
      throwError "invalid or duplicate metric selector {tag}"
    return s!"{metricName key}\t{tag}"
  liftIO (IO.FS.writeFile "build/metrics.tsv" (String.intercalate "\n" metrics ++ "\n"))

  -- Binding metadata derives from the same registry used at runtime.
  let codes : List (String × OpenDP.Dynamic.Code) :=
    [("nat", .nat), ("int", .int), ("bool", .bool), ("f64Array", .f64Array),
     ("natList", .natList), ("intList", .intList), ("guarantee", .guarantee),
     ("accountant", .accountant), ("rat", .rat),
     ("pair", .pair .nat .nat), ("radius", .radius), ("float", .float),
     ("float32", .float32), ("f32List", .f32List), ("map", .map .nat .nat),
     ("partition", .partition .nat), ("host", .host), ("hostQueryable", .hostQueryable), ("hostMetric", .hostMetric), ("momentRows", .momentRows), ("momentCalendar", .momentCalendar), ("momentGroupedCalendar", .momentGroupedCalendar), ("momentSharedGroups", .momentSharedGroups), ("momentBatch", .momentBatch), ("bytes", .bytes), ("momentBounds", .momentBounds)]
  let tags := codes.map (fun (name, code) => s!"{name}\t{code.tag}") ++
    [s!"list\t{OpenDP.Dynamic.Value.listTag}", s!"queryable\t{OpenDP.Dynamic.Value.queryableTag}", s!"optional\t{OpenDP.Dynamic.Value.optionalTag}"]
  let carrierTags := codes.map (fun (_, code) => code.tag) ++
    [OpenDP.Dynamic.Value.listTag, OpenDP.Dynamic.Value.queryableTag, OpenDP.Dynamic.Value.optionalTag]
  unless carrierTags.Nodup do
    throwError "duplicate public carrier tag"
  liftIO (IO.FS.writeFile "build/carrier-tags.tsv" (String.intercalate "\n" tags ++ "\n"))
  let radii := MetricKey.all.filterMap fun key =>
    match key.spec.distance with
    | .partition q => some s!"{metricName key}\t{q.tag}"
    | _ => none
  liftIO (IO.FS.writeFile "build/partition-tags.tsv" (String.intercalate "\n" radii ++ "\n"))
