#!/usr/bin/env bash
set -euo pipefail
# Same runner, same built dependencies, re-elaborate the two source modules.
# Do not measure cache-hit or downstream rebuild time as proof speed.
baseline=202c332ac15125db742e690188ad84b4a351529d
git fetch --no-tags --depth=1 origin "$baseline"
scratch=experiments/.proof-timing
mkdir -p "$scratch"
trap 'rm -rf "$scratch"' EXIT
for module in PrefixRefinement StaircaseContinuousL1; do
  original_file="$scratch/Original${module}.lean"
  current_file="OpenDP/Samplers/${module}.lean"
  git show "$baseline:$current_file" > "$original_file"
  check() {
    local variant="$1" file="$2" trial="$3"
    if ! /usr/bin/time -f "elapsed=%e user=%U sys=%S maxrss_kb=%M" -o "$scratch/time" \
         lake env lean "$file" > "$scratch/log" 2>&1; then
      cat "$scratch/log"
      return 1
    fi
    echo "$module $variant trial=$trial $(cat "$scratch/time")"
  }
  check original "$original_file" warmup
  check current "$current_file" warmup
  for trial in 1 2 3; do
    if ((trial % 2)); then
      check original "$original_file" "$trial"
      check current "$current_file" "$trial"
    else
      check current "$current_file" "$trial"
      check original "$original_file" "$trial"
    fi
  done
done
