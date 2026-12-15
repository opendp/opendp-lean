import Lake
open Lake DSL System

package opendp where
  version := v!"0.1.0"

require TorchLean from git "https://github.com/lean-dojo/TorchLean.git" @ "156e6a2235666c8ed4a34eecbe7b502af2db32a8"
  with ({} : Lean.NameMap String).insert `sharedRuntime "true"
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"
require floatlib from git "https://github.com/lean-dojo/FloatLib" @ "b8cb1416a39d903b42bdef15e0e85a195c1129d9"

@[default_target]
lean_lib OpenDP

lean_exe numericsBench where
  root := `NumericsBench
  srcDir := "experiments"

lean_exe noiseBench where
  root := `NoiseBench
  srcDir := "experiments"

/-- Use Lake's full native dependency closure. Export signatures are checked
    against the emitted C before linking. -/
target nativeLinkInfo pkg : FilePath := do
  let some root ← findModule? `OpenDP | error "OpenDP module missing"
  let job ← root.linkInfoNoExport.fetch
  job.mapM fun info => do
    let path := pkg.dir / "build" / "native-link.rsp"
    IO.FS.createDirAll (pkg.dir / "build")
    let args := info.objs.map (·.toString) ++ info.libs.map (·.path.toString) ++ info.args
    IO.FS.writeFile path (String.intercalate "\n" (args.toList.map reprStr))
    return path

lean_exe alpBench where
  root := `ALPBench
  srcDir := "experiments"

lean_exe scalarAccountingBench where
  root := `ScalarAccountingBench
  srcDir := "experiments"
