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
      ``OpenDP.FitFactor.row_identities, ``OpenDP.MomentBatchRowMap.appendWith_row,
      ``OpenDP.LinearFitShape.centeringMass?, ``OpenDP.LinearFitShape.fit?, ``OpenDP.exactPsd, ``OpenDP.coordinateDescent,
      ``OpenDP.linearCenteredGram, ``OpenDP.LinearFitShape.diagnostics, ``OpenDP.Dynamic.ffiMomentBatch, ``OpenDP.Dynamic.ffiDomainMomentTable,
      ``OpenDP.MomentTableDomain.mapRows, ``OpenDP.MomentBoundsClose.map,
      ``OpenDP.Dynamic.ffiMakeModelInference, ``OpenDP.Dynamic.momentPredictionRow_member,
      ``OpenDP.Dynamic.ffiDomainMember, ``OpenDP.Dynamic.ffiSpaceMember,
      ``OpenDP.Dynamic.ffiInvoke, ``OpenDP.Dynamic.ffiMeasureInvoke, ``OpenDP.Dynamic.ffiMeasureInvoke_ok,
      ``OpenDP.momentEqualityKey_injective,
      ``OpenDP.momentWordLE_roundtrip, ``OpenDP.momentFieldSlices_eq,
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
