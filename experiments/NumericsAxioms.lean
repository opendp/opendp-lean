import Lean
import OpenDP.Dynamic.Reporting
open Lean Elab Command

run_cmd do
  let env ← getEnv
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "OpenDP.Numerics." ||
        (name.toString.startsWith "OpenDP.Dynamic.ffi" && name.toString.endsWith "_sound") then
      for ax in ← Lean.collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name}: unapproved axiom {ax}"
