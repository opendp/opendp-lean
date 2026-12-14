use std::{env, fs, path::PathBuf};

fn main() {
    let native = env::var_os("OPENDP_LEAN_BUILD").map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../build"));
    let native = native.canonicalize().expect("build the native Lean library first");
    let bindings = native.join("bindings.rs");
    fs::copy(&bindings, PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("bindings.rs"))
        .expect("generate native ABI declarations first");
    let constructors = native.join("constructors.rs");
    fs::copy(&constructors, PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("constructors.rs"))
        .expect("generate native constructors first");
    println!("cargo:rerun-if-changed={}", constructors.display());
    println!("cargo:rerun-if-env-changed=OPENDP_LEAN_BUILD");
    println!("cargo:rerun-if-changed={}", bindings.display());
    println!("cargo:rustc-link-search=native={}", native.display());
    println!("cargo:rustc-link-lib=dylib=opendp");
}
