import Lean
import OpenDP
open Lean Elab Command

run_cmd do
  let env ← getEnv
  for (name, _) in env.constants.toList do
    let momentChecks := [``OpenDP.FitFactor.row_identities, ``OpenDP.FitFactor.makeRows?,
      ``OpenDP.rowProductSlice, ``OpenDP.certifyFactorView?, ``OpenDP.Dynamic.ffiBindMappedFitLayout,
      ``OpenDP.certifyJointReplacement, ``OpenDP.certifyJointDeficit?, ``OpenDP.jointRowMoments?,
      ``OpenDP.checkFitMomentRows?, ``OpenDP.FitSummarySelection.read_entry, ``OpenDP.FitSummarySelection.read_statistics,
      ``OpenDP.Dynamic.ffiMakeFit_privacy, ``OpenDP.Dynamic.ffiMakeLinearFit_privacy,
      ``OpenDP.Dynamic.ffiMakeMixedFit_privacy, ``OpenDP.compileMomentPairViews?,
      ``OpenDP.Dynamic.ffiCompileSharedPairViews, ``OpenDP.Dynamic.ffiMakeMixedFitLayout,
      ``OpenDP.momentSlotLookup_eq, ``OpenDP.MomentWindow.targets_le,
      ``OpenDP.MomentPersonCalendar.windowMap, ``OpenDP.MomentDatasetProgram.pullback,
      ``OpenDP.Dynamic.compileTemporalMoments?]
    if name.toString.startsWith "OpenDP.Numerics." || momentChecks.contains name ||
        (name.toString.startsWith "OpenDP.Dynamic.ffi" && name.toString.endsWith "_sound") then
      for ax in ← Lean.collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name}: unapproved axiom {ax}"
