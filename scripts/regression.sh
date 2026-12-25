#!/usr/bin/env bash
# The Lean regression, one Lean process at a time:
#   1. CI's proof build and its Lean check files (the same lists as ci.yml);
#   2. the moment experiments, whose output is compared with experiments/baselines/
#      (timings masked). MomentAcceptance runs compiled (`lake exe momentAcceptance`).
# Logs go to build/regression/; summary.txt ends with ALLDONE.
#   scripts/regression.sh            run and compare
#   scripts/regression.sh --update   run and replace the baselines with this run's output
set -uo pipefail
cd "$(dirname "$0")/.."

update=false
case "${1:-}" in
    "") ;;
    --update) update=true ;;
    *) echo "Usage: $0 [--update]" >&2; exit 2 ;;
esac

out=build/regression
base=experiments/baselines
mkdir -p "$out" "$base"
summary=$out/summary.txt
: > "$summary"
failed=0
note() { echo "$*" | tee -a "$summary"; }
# Reader timings vary between runs; nothing else may.
mask() { sed -E 's/[0-9]+ ms/N ms/g' "$1"; }

lake build OpenDP +OpenDP.ExecutionDefinitions +OpenDP.Measurements.Continuous +OpenDP.Numerics.ReleaseRounding \
  +OpenDP.Samplers.Bulk +OpenDP.Dynamic.FixedTranscript \
  +OpenDP.Dynamic.FilterRosterCaps +OpenDP.Dynamic.TwoLevelRegistry \
  +OpenDP.Dynamic.FilterLeafReports +OpenDP.Dynamic.ReportTranscript +OpenDP.Dynamic.ReportTurns \
  +OpenDP.Dynamic.AdmissionReplay +OpenDP.Dynamic.PackedFilterRoster +OpenDP.Dynamic.PackedRosterRun \
  +OpenDP.Dynamic.PackedRDPLeaves +OpenDP.Dynamic.PackedPostprocess \
  +OpenDP.Dynamic.NativeSession > "$out/build.log" 2>&1
code=$?
note "build exit $code: $(tail -1 "$out/build.log")"
if [ $code -ne 0 ]; then echo ALLDONE >> "$summary"; exit 1; fi

for t in tests/mechanisms.lean tests/lazy_uniform.lean tests/bulk.lean \
    tests/continuous_rounding.lean tests/retirement.lean \
    tests/report_transcript.lean tests/registry_availability.lean tests/ownership_transcript.lean \
    tests/admission_replay.lean tests/execution_boundary.lean tests/native_session.lean \
    tests/contextual_measurement.lean tests/packed_interaction.lean experiments/NumericsAxioms.lean; do
    b=$(basename "$t" .lean)
    lake env lean "$t" > "$out/$b.log" 2>&1
    code=$?
    [ $code -eq 0 ] || failed=1
    note "$b exit $code"
done

run_experiment() {
    local b=$1
    if [ "$b" = MomentAcceptance ]; then
        lake build momentAcceptance > "$out/$b.build.log" 2>&1 && .lake/build/bin/momentAcceptance
    else
        lake env lean "experiments/$b.lean"
    fi
}

for b in MomentTable MomentTemporal MomentModelBlocks MomentReader MomentAcceptance \
    MomentFormula MomentModel MomentModelFit MomentModelPenalty WeightedMassSpike; do
    run_experiment "$b" > "$out/$b.log" 2>&1
    code=$?
    echo "exit $code" >> "$out/$b.log"
    if $update; then
        [ $code -eq 0 ] || failed=1
        cp "$out/$b.log" "$base/$b.log"
        note "$b exit $code (baseline updated)"
    else
        diff <(mask "$base/$b.log") <(mask "$out/$b.log") > "$out/$b.diff"
        lines=$(wc -l < "$out/$b.diff" | tr -d ' ')
        { [ $code -eq 0 ] && [ "$lines" = 0 ]; } || failed=1
        note "$b exit $code, $lines diff lines"
    fi
done

echo ALLDONE >> "$summary"
exit $failed
