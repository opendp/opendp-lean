import Lean
import OpenDP
open Lean Elab Command

run_cmd do
  let env ← getEnv
  for (name, _) in env.constants.toList do
    let momentChecks := [``OpenDP.FitFactor.row_identities, ``OpenDP.FitFactor.makeRows?,
      ``OpenDP.rowProductSlice, ``OpenDP.certifyFactorView?, ``OpenDP.Dynamic.ffiBindMappedFitLayout,
      ``OpenDP.certifyJointReplacement, ``OpenDP.certifyJointDeficit?, ``OpenDP.jointRowMoments?,
      ``OpenDP.checkFitMomentRows?, ``OpenDP.FitTermIndex.check?,
      ``OpenDP.FitSummarySelection.read_entry, ``OpenDP.FitSummarySelection.read_statistics,
      ``OpenDP.Dynamic.ffiMakeFitLayout, ``OpenDP.Dynamic.ffiFitPlanReleasedMoments,
      ``OpenDP.Dynamic.ffiRefitLinear, ``OpenDP.Dynamic.ffiRefitLinearTarget, ``OpenDP.Dynamic.ffiProjectFitMoments,
      ``OpenDP.Dynamic.ffiFitProjectionTarget, ``OpenDP.Dynamic.ffiGroupedProjectionTarget,
      ``OpenDP.momentDecodeSparseSlots?, ``OpenDP.Dynamic.ffiMakeFitMomentRelease,
      ``OpenDP.Dynamic.ffiMakeCheckedFit, ``OpenDP.Dynamic.ffiMakeCheckedFit_privacy,
      ``OpenDP.BoundTemporalFit.selection?, ``OpenDP.temporalPartSelection?,
      ``OpenDP.Dynamic.ffiTemporalFitSelection,
      ``OpenDP.Dynamic.ffiFitConsumerTags, ``OpenDP.Dynamic.logicalTemporalParts?,
      ``OpenDP.Dynamic.temporalFitRead?, ``OpenDP.Dynamic.ffiFitTemporalRelease,
      ``OpenDP.compileMomentPairViews?, ``OpenDP.MixedFitLayout.panelSelection?,
      ``OpenDP.MixedFitLayout.covarianceSelection?,
      ``OpenDP.Dynamic.ffiMixedPanelProjection, ``OpenDP.Dynamic.ffiRefitMixedRelease,
      ``OpenDP.Dynamic.ffiCompileSharedPairViews, ``OpenDP.Dynamic.ffiMakeMixedFitLayout,
      ``OpenDP.Dynamic.ffiMakeProjectedMixedFitLayout, ``OpenDP.Dynamic.ffiMakeGroupedLinearLayout,
      ``OpenDP.Dynamic.ffiMomentBatch, ``OpenDP.Dynamic.ffiDomainMomentBatch,
      ``OpenDP.Dynamic.ffiDomainMember, ``OpenDP.momentIndexedMember_iff,
      ``OpenDP.momentFieldsMember_iff, ``OpenDP.MomentBatchDomain.memberDecidable,
      ``OpenDP.MomentBatch.designRows_fields, ``OpenDP.FitFactor.marker_level,
      ``OpenDP.makePackedFactorRows?, ``OpenDP.packedFactorDesign?,
      ``OpenDP.MomentBatchRowMap.unitTransformation?, ``OpenDP.MomentBatchUnitReader.pairRows_eq,
      ``OpenDP.MomentBatchDomain.runUnitsAfter?, ``OpenDP.Dynamic.compilePackedGroupedFactor?,
      ``OpenDP.Dynamic.ffiMakeFitLayout,
      ``OpenDP.momentEqualityKey_injective, ``OpenDP.momentWordLE_roundtrip,
      ``OpenDP.MomentBatchDomain.runRows_eq, ``OpenDP.MomentBatchDomain.liftRowsWith,
      ``OpenDP.MomentBatchRowMap.run_eq, ``OpenDP.MomentBatchRowMap.lift, ``OpenDP.packedFactorDesign?,
      ``OpenDP.MomentBatchDomain.unpackRows, ``OpenDP.Dynamic.ffiMakeDesignRows, ``OpenDP.Dynamic.ffiMakeEstimatorClip,
      ``OpenDP.momentFieldSlices_eq, ``OpenDP.MomentFieldDomain.bindCoordinates_eq,
      ``OpenDP.MomentBatch.mapFields_fieldsAt, ``OpenDP.MomentBatchDomain.mapRowsWith,
      ``OpenDP.MomentBatch.pairRows_eq, ``OpenDP.MomentBatch.lagRows_eq, ``OpenDP.MomentBatchDomain.liftUnitsWith,
      ``OpenDP.Dynamic.personMomentProgramWithEval, ``OpenDP.Dynamic.makeMixedFitWithKeys?,
      ``OpenDP.Dynamic.ffiMixedFitSelection, ``OpenDP.Dynamic.ffiMixedPanelProjection,
      ``OpenDP.Dynamic.ffiRefitMixedRelease, ``OpenDP.Dynamic.ffiRefitMixedPanel,
      ``OpenDP.Dynamic.ffiGroupedWithinNoiseRatio,
      ``OpenDP.momentSlotLookup_eq, ``OpenDP.MomentWindow.targets_le,
      ``OpenDP.MomentPersonCalendar.windowMap, ``OpenDP.MomentDatasetProgram.pullback,
      ``OpenDP.MomentWindow.targets_map, ``OpenDP.MomentBatch.windowPairRows_eq,
      ``OpenDP.momentCalendarLagIndexed_get, ``OpenDP.MomentBatchUnitReader.calendarLagGrams_get,
      ``OpenDP.torchCenteredGrams_map, ``OpenDP.certifyCalendarCentered?,
      ``OpenDP.calendarOccupiedRefs_map, ``OpenDP.MomentKeyProjection.compile_columns,
      ``OpenDP.MomentKeyProjection.eval_eq_iff, ``OpenDP.MomentBatch.projectedPairRows_eq,
      ``OpenDP.Dynamic.compilePackedEqualityViews?, ``OpenDP.Dynamic.compilePackedLagViews?,
      ``OpenDP.MomentBatch.projectedLagRows_eq, ``OpenDP.FitFactor.level_eq_packed_position,
      ``OpenDP.MomentBatchUnitReader.runCalendarOccupied_eq, ``OpenDP.momentCalendarSource_coordinate,
      ``OpenDP.certifyCalendarSlotMajor?, ``OpenDP.MomentBatchUnitReader.runCalendarSlot_eq,
      ``OpenDP.MomentBatchUnitReader.runCalendarBlocks_eq,
      ``OpenDP.MomentPersonCalendar.programWithReader?, ``OpenDP.MomentBatchUnitReader.observe_eq,
      ``OpenDP.Dynamic.personPairReader_eq, ``OpenDP.Dynamic.personLagReader_eq,
      ``OpenDP.Dynamic.compileTemporalMoments?]
    if name.toString.startsWith "OpenDP.Numerics." || momentChecks.contains name ||
        (name.toString.startsWith "OpenDP.Dynamic.ffi" && name.toString.endsWith "_sound") then
      for ax in ← Lean.collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name}: unapproved axiom {ax}"
