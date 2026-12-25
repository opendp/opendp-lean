#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root="$(pwd)"
stage="$(mktemp -d)"
trap 'rm -rf "$stage"' EXIT
library="$root/build/r-library"
mkdir -p "$library"
cp -R r/. "$stage/"
cp build/opendp.h build/r-dispatch.inc "$stage/src/"
cp build/r-metadata.R "$stage/R/metadata.R"
cp build/constructors.R "$stage/R/"
cp build/constructors.Rd "$stage/man/"
cat build/constructors.namespace >> "$stage/NAMESPACE"
mkdir -p "$stage/inst/lib"
case "$(uname -s)" in
    Linux)
        cp -L build/*.so "$stage/inst/lib/"
        # Only the OpenDP library and Lean runtime are package dependencies.
        rm -f "$stage/inst/lib/opendp_r.so"
        printf '%s\n' "PKG_LIBS = -L../inst/lib -lopendp -Wl,-rpath,'\$\$ORIGIN/../lib'" > "$stage/src/Makevars"
        ;;
    Darwin)
        cp -L build/*.dylib "$stage/inst/lib/"
        install_name_tool -id @rpath/libopendp.dylib "$stage/inst/lib/libopendp.dylib"
        printf '%s\n' 'PKG_LIBS = -L../inst/lib -lopendp -Wl,-rpath,@loader_path/../lib' > "$stage/src/Makevars"
        ;;
    *) echo "Unsupported platform" >&2; exit 1 ;;
esac
R CMD INSTALL --library="$library" "$stage"
R_LIBS="$library" Rscript tests/r_api.R
R_LIBS="$library" Rscript tests/r_parity.R
R_LIBS="$library" Rscript tests/r_model.R
R_LIBS="$library" Rscript tests/r_guide.R
