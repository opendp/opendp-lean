import Lean
import OpenDP
open Lean Elab Command

/-! Every listed declaration, every `OpenDP.Numerics.*` declaration and every
`OpenDP.Dynamic.ffi*_sound` theorem may use only `propext`, `Classical.choice` and
`Quot.sound`. Stage 7 replaced the deleted fit-layout declarations by the moment model
stack (compiler, reader, model fit, model FFI, the table map and rowwise
prediction). -/

run_cmd do
  let env ← getEnv
  let momentChecks := [
      ``OpenDP.FitFactor.row_identities, ``OpenDP.FitFactor.makeRows?, ``OpenDP.rowProductSlice,
      ``OpenDP.certifyFactorView?, ``OpenDP.certifyFactorSetView?, ``OpenDP.factorAppend_oneHot,
      ``OpenDP.factorSetPrimitives_exact, ``OpenDP.certifyJointReplacement, ``OpenDP.certifyJointDeficit?,
      ``OpenDP.jointRowMoments?, ``OpenDP.checkFitMomentRows?, ``OpenDP.FitTermIndex.check?,
      ``OpenDP.FitSummarySelection.read_entry, ``OpenDP.FitSummarySelection.read_statistics,
      ``OpenDP.FitTermIndex.translate?, ``OpenDP.TranslatedFitTermRead.read_statistic,
      ``OpenDP.momentDecodeSparseSlots?, ``OpenDP.MomentReleaseLayout.select_nested,
      ``OpenDP.MomentReleaseLayout.select_rounded, ``OpenDP.MomentBatchRowMap.appendWith_row,
      ``OpenDP.LinearFitDesign.eligible, ``OpenDP.LinearCenteringMass.denominator?,
      ``OpenDP.linearCenteredGram, ``OpenDP.LinearFitLayout.diagnostics, ``OpenDP.compileMomentPairViews?,
      ``OpenDP.Dynamic.ffiMomentBatch, ``OpenDP.Dynamic.ffiDomainMomentTable,
      ``OpenDP.MomentTableDomain.mapRows, ``OpenDP.MomentBoundsClose.map,
      ``OpenDP.Dynamic.ffiMakeModelInference, ``OpenDP.Dynamic.momentPredictionRow_member,
      ``OpenDP.Dynamic.ffiDomainMember, ``OpenDP.Dynamic.ffiSpaceMember,
      ``OpenDP.Dynamic.ffiInvoke, ``OpenDP.Dynamic.ffiMeasureInvoke, ``OpenDP.Dynamic.ffiMeasureInvoke_ok,
      ``OpenDP.momentIndexedMember_iff, ``OpenDP.momentFieldsMember_iff,
      ``OpenDP.MomentBatchDomain.memberDecidable, ``OpenDP.MomentBatch.designRows_fields,
      ``OpenDP.momentEqualityKey_injective,
      ``OpenDP.momentWordLE_roundtrip, ``OpenDP.MomentBatchDomain.runRows_eq,
      ``OpenDP.MomentBatchDomain.liftRowsWith, ``OpenDP.MomentBatchRowMap.run_eq,
      ``OpenDP.MomentBatchRowMap.lift, ``OpenDP.MomentBatchDomain.unpackRows, ``OpenDP.makeDesignTermsRows,
      ``OpenDP.MomentBatch.mapDesignRows_eq, ``OpenDP.MomentBatchDomain.designRowsWith,
      ``OpenDP.FitFactorSet.append_member, ``OpenDP.MomentBatchRowMap.lift_eval,
      ``OpenDP.MomentBatchRowMap.lift_map, ``OpenDP.momentFieldSlices_eq,
      ``OpenDP.MomentFieldDomain.bindCoordinates_eq, ``OpenDP.MomentBatch.mapFields_fieldsAt,
      ``OpenDP.MomentBatchDomain.mapRowsWith, ``OpenDP.MomentDatasetProgram.pullback, ``OpenDP.torchCenteredGrams_map, ``OpenDP.certifyCalendarCentered?, ``OpenDP.momentCalendarSource_coordinate,
      -- stage 7: the moment model stack that replaced the deleted fit layouts
      ``OpenDP.compileMomentTable?, ``OpenDP.compileMomentStatViews?, ``OpenDP.certifyMomentStatView?,
      ``OpenDP.MomentTableBlock.compile?, ``OpenDP.compileMomentTable?_rows, ``OpenDP.makeMomentTable,
      ``OpenDP.MomentTableProgram.compactGains, ``OpenDP.MomentStatTerm.run_eq,
      ``OpenDP.MomentStatRequest.run_eq, ``OpenDP.momentStatRows_cert, ``OpenDP.momentStatRows_close,
      ``OpenDP.momentStatExact_close, ``OpenDP.momentStatExact_le, ``OpenDP.momentApplySlices_value,
      ``OpenDP.MomentTableDomain.lengthBounds_close, ``OpenDP.MomentStatRequest.terms_sound,
      ``OpenDP.MomentStatTerm.normalize_sound, ``OpenDP.MomentTermSample.read_oneHot,
      ``OpenDP.MomentEquation.requests, ``OpenDP.MomentEquation.prioritized, ``OpenDP.MomentModel.requests,
      ``OpenDP.MomentEquation.absorbed_grand, ``OpenDP.MomentEquation.level_reference,
      ``OpenDP.parseMomentEquation?, ``OpenDP.parseMomentModel?, ``OpenDP.MomentIndicators.append,
      ``OpenDP.MomentBatchRowMap.appendClip?, ``OpenDP.Dynamic.momentModelSpec?,
      ``OpenDP.Dynamic.momentModelRowMap?, ``OpenDP.Dynamic.momentModelProgram?,
      ``OpenDP.Dynamic.ffiCompileModel, ``OpenDP.Dynamic.ffiModelError,
      ``OpenDP.Dynamic.ffiMakeModelMeasurement, ``OpenDP.Dynamic.ffiMakeModelMeasurement_privacy,
      ``OpenDP.Dynamic.fitGaussian?, ``OpenDP.Dynamic.makeFitMeasurement?,
      ``OpenDP.Dynamic.makeFitMeasurement_privacy, ``OpenDP.Dynamic.momentModelRelease?,
      ``OpenDP.MomentRelease.ofProgram, ``OpenDP.MomentRelease.search, ``OpenDP.MomentRelease.checked?,
      ``OpenDP.MomentRelease.read?, ``OpenDP.MomentReading.sound, ``OpenDP.MomentRelease.read_value,
      ``OpenDP.MomentRelease.readJoint_spec, ``OpenDP.MomentRelease.read_noise, ``OpenDP.MomentRelease.reads,
      ``OpenDP.MomentReads.read?, ``OpenDP.Dynamic.ffiReadRelease, ``OpenDP.MomentEquation.fitLinearWith?,
      ``OpenDP.MomentEquation.fitLinear?, ``OpenDP.MomentEquation.linearDiagnostics?,
      ``OpenDP.MomentEquation.fitMixedWith?, ``OpenDP.MomentEquation.fitMixed?,
      ``OpenDP.MomentEquation.fitLevels?, ``OpenDP.MomentEquation.fitScaler?, ``OpenDP.MomentEquation.fitPca?,
      ``OpenDP.Dynamic.momentFitEquation, ``OpenDP.Dynamic.ffiFitRelease, ``OpenDP.momentNoiseVariances?,
      ``OpenDP.momentNoiseCovariance?, ``OpenDP.MomentEquation.coefficientVariances?,
      ``OpenDP.MomentEquation.coefficientCovariance?, ``OpenDP.MomentEquation.mixedVariances?,
      ``OpenDP.Dynamic.momentClipState, ``OpenDP.Dynamic.ffiPredict]
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "OpenDP.Numerics." || momentChecks.contains name ||
        (name.toString.startsWith "OpenDP.Dynamic.ffi" && name.toString.endsWith "_sound") then
      for ax in ← Lean.collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name}: unapproved axiom {ax}"
