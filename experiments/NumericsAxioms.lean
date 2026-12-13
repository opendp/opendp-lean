import Lean
import OpenDP.Numerics
open Lean Elab Command

run_cmd do
  let env ← getEnv
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "OpenDP.Numerics." then
      for ax in ← Lean.collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name}: unapproved axiom {ax}"
