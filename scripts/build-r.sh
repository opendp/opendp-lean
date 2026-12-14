#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root="$(pwd)"
case "$(uname -s)" in
    Linux) suffix=so ;;
    Darwin) suffix=dylib ;;
    *) echo "Unsupported platform" >&2; exit 1 ;;
esac
# R CMD SHLIB writes intermediate files next to the C source.
cp r/bridge.c build/r-bridge.c
cd build
PKG_CPPFLAGS="-I." PKG_LIBS="-L$root/build -lopendp -Wl,-rpath,$root/build" \
    R CMD SHLIB --preclean -o "opendp_r$(Rscript -e 'cat(.Platform$dynlib.ext)')" r-bridge.c
cd "$root"
Rscript tests/r_api.R
