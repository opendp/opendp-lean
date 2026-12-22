"""Generate the mechanical C ABI and ctypes declarations from Lean's exported declaration types.

Only bulk memory conversion and runtime initialization need handwritten C.
No mathematical dispatch or type checks live in this generator.
"""
from pathlib import Path
import re
import sys

def operations(out):
    # Read types checked by Lean, not a parallel signature table.
    rows = {}
    for line in (out / "exports.tsv").read_text().splitlines():
        symbol, result, args = line.split("\t")
        name = symbol.removeprefix("odp_lean_")
        if name in rows:
            raise ValueError(f"duplicate export: {name}")
        rows[name] = (result, args)
    # Bulk conversion is the only custom data path.
    def bulk(name, expected):
        actual = rows.pop(name, None)
        if actual != expected:
            raise ValueError(f"bulk export {name}: expected {expected}, got {actual}")

    bulk("value_array", ("V", "array"))
    bulk("value_bytes", ("V", "bytes"))
    bulk("value_as_array", ("?array", "V"))
    for kind in ("int64", "nat64", "f32"):
        bulk(f"value_{kind}_array", ("?V" if kind == "f32" else "V", "words"))
        bulk(f"value_as_{kind}_array", ("!words", "V"))
    bulk("measure_compose", ("!M", "measurements"))
    for name, (result, args) in sorted(rows.items()):
        if args == "unit":
            args = ""
        if result not in {"T", "M", "V", "S", "D", "?T", "?M", "?V", "?S", "?D", "?u64", "eio:V", "!T", "!M", "!V", "!u64"}:
            raise ValueError(f"unsupported return: {name}: {result}")
        if result == "?u64":
            result = "status"
        if any(t not in HANDLES and t not in OPTIONAL_HANDLES and
               t not in {"u64", "u8", "callback", "callback_io", "host_ref"} for t in args.split()):
            raise ValueError(f"unsupported argument: {name}: {args}")
        yield name, result, args

HANDLES = {"T": "odp_dynamic", "M": "odp_measurement", "V": "odp_value", "S": "odp_space", "D": "odp_domain"}
OPTIONAL_HANDLES = {"?" + t: t for t in HANDLES}
CTYPES = {"u64": "c.c_uint64", "u8": "c.c_uint8", "status": "c.c_int",
          "size": "c.c_size_t", "out64": "c.POINTER(c.c_uint64)",
          "buffer": "c.POINTER(c.c_double)", "words": "c.POINTER(c.c_uint64)",
          "in_buffer": "c.POINTER(c.c_double)", "in_words": "c.POINTER(c.c_uint64)",
          "in_bytes": "c.POINTER(c.c_uint8)",
          "measurements": "c.POINTER(odp_measurement)", "void": "None"}

def ctype(t, arg=False):
    if t.startswith("out:"):
        return ctype(t[4:]) + " *"
    handle = OPTIONAL_HANDLES.get(t, t)
    if handle in HANDLES:
        return ("const " if arg else "") + HANDLES[handle] + " *"
    if t in ("callback", "callback_io", "host_ref"):
        return "const odp_callback *"
    return {"u64": "uint64_t", "u8": "uint8_t", "status": "int", "size": "size_t",
            "out64": "uint64_t *", "buffer": "double *", "words": "uint64_t *",
            "in_buffer": "const double *", "in_words": "const uint64_t *", "in_bytes": "const uint8_t *",
            "measurements": "const odp_measurement *const *", "void": "void"}[t]

def pytype(t):
    if t.startswith("out:"):
        return "c.POINTER(" + pytype(t[4:]) + ")"
    if t in ("callback", "callback_io", "host_ref"):
        return "c.POINTER(odp_callback)"
    handle = OPTIONAL_HANDLES.get(t, t)
    return HANDLES[handle] if handle in HANDLES else CTYPES[t]

def main(out):
    out.mkdir(parents=True, exist_ok=True)
    errors = {}
    for line in (out / "errors.tsv").read_text().splitlines():
        name, code = line.split("\t")
        code = int(code)
        if code in errors or not 3 <= code < 2**31:
            raise ValueError(f"invalid or duplicate ABI error code: {code}")
        errors[code] = name[0].upper() + name[1:]
    metrics = {}
    for line in (out / "metrics.tsv").read_text().splitlines():
        name, tag = line.split("\t")
        tag = int(tag)
        if name in metrics or tag in metrics.values() or not 0 <= tag < 256:
            raise ValueError(f"invalid or duplicate metric selector: {name} {tag}")
        metrics[name] = tag
    header = []
    wrappers = []
    prototypes = []
    signatures = []

    def declare(name, ret, args):
        params = ", ".join(ctype(t, True) + " " + n for t, n in args) or "void"
        signature = f"{ctype(ret)} odp_{name}({params})"
        header.append(signature + ";")
        signatures.append((name, ret, [t for t, _ in args]))
        return signature

    for name, result, argstr in operations(out):
        args = [(t, f"a{i}") for i,t in enumerate(argstr.split())]
        effectful = result.startswith("eio:")
        fallible = effectful or result.startswith("!")
        payload = result[4:] if effectful else result[1:] if fallible else None
        ret = "status" if fallible else result.lstrip("?")
        cargs = args + ([("out:" + payload, "out")] if fallible else
                        [("out64", "out")] if ret == "status" else [])
        signature = declare(name, ret, cargs)
        leanargs = ["lean_obj_arg" if t in HANDLES or t in OPTIONAL_HANDLES or
                    t in ("callback", "callback_io", "host_ref") else ctype(t) for t,_ in args]
        prototypes.append(f"extern lean_obj_res odp_lean_{name}({', '.join(leanargs) or 'lean_obj_arg'});")
        body = []
        checks = [f"!{n}" for t,n in cargs if t in HANDLES or t == "out64" or t.startswith("out:")]
        if checks:
            body.append(f"if ({' || '.join(checks)}) return {'2' if ret == 'status' else 'NULL'};")
        callbacks = [(t,n) for t,n in args if t in ("callback", "callback_io", "host_ref")]
        for i, (t,n) in enumerate(callbacks):
            cleanup = " ".join(f"lean_dec(cb_{p});" for _,p in callbacks[:i])
            factory = f"make_host_reference({n})" if t == "host_ref" else f"make_callback({n}, {int(t == 'callback_io')})"
            body.append(f"lean_object *cb_{n} = {factory};")
            body.append(f"if (!cb_{n}) {{ {cleanup} return {2 if ret == 'status' else 'NULL'}; }}")
        body.extend(f"lean_inc((lean_object *){n});" for t,n in args if t in HANDLES)
        callargs = ", ".join(f"(lean_object *){n}" if t in HANDLES else
                             f"borrow_optional({n})" if t in OPTIONAL_HANDLES else
                             f"cb_{n}" if t in ("callback", "callback_io", "host_ref") else n for t,n in args) or "lean_box(0)"
        call = f"odp_lean_{name}({callargs})"
        if fallible:
            take = "take_eio" if effectful else "take_except"
            body.extend(["int status;", f"lean_object *value = {take}({call}, &status);",
                         "if (status) return status;"])
            if payload == "u64":
                body.extend(["*out = lean_unbox_uint64(value);", "lean_dec(value);"])
            else:
                body.append(f"*out = ({ctype(payload)})publish(value);")
            body.append("return 0;")
        elif ret == "status":
            body.append(f"return read_option({call}, out);")
        else:
            if result.startswith("?"):
                call = f"take_some({call})"
            body.append(f"return ({ctype(ret)})publish({call});")
        wrappers.append("LEAN_EXPORT " + signature + " {\n    " + "\n    ".join(body) + "\n}")

    for kind, prefix in [("T", "dyn"), ("M", "measure"), ("V", "value"), ("S", "space"), ("D", "domain")]:
        sig = declare(prefix + "_retain", kind, [(kind, "p")])
        wrappers.append(f"LEAN_EXPORT {sig} {{ if (p) lean_inc((lean_object *)p); return ({ctype(kind)})p; }}")
        sig = declare(prefix + "_free", "void", [(kind, "p")])
        wrappers.append(f"LEAN_EXPORT {sig} {{ if (p) lean_dec((lean_object *)p); }}")

    declare("measure_compose", "status", [("measurements", "data"), ("size", "n"), ("out:M", "out")])
    declare("init", "status", [])
    declare("thread_attach", "void", [])
    declare("thread_detach", "void", [])
    declare("value_array", "V", [("in_buffer","data"),("size","n")])
    declare("value_bytes", "V", [("in_bytes","data"),("size","n")])
    declare("value_copy_array", "status", [("V","v"),("buffer","out"),("size","n")])
    for kind in ("int64", "nat64", "f32"):
        declare(f"value_{kind}_array", "V", [("in_words", "data"), ("size", "n")])
        declare(f"value_copy_{kind}_array", "status", [("V", "v"), ("words", "out"), ("size", "n")])
    (out / "opendp.h").write_text(
        "#ifndef OPENDP_H\n#define OPENDP_H\n#include <stdint.h>\n#include <stddef.h>\n"
        "#ifdef __cplusplus\nextern \"C\" {\n#endif\n"
        "/* Init once before concurrent use. Attach each foreign thread before calling,\n"
        " * detach on exit. Returned handles are owned; inputs borrowed. Retain before\n"
        " * sharing ownership. Do not free the last reference during an invocation.\n"
        " * Valid buffers and correct handle kinds are required. No runtime unloading.\n"
        " * Only optional input handles may be NULL.\n"
        " * Entropy failures return a typed status; no caller-supplied seed. */\n"
        + "".join(f"typedef struct {v} {v};\n" for v in HANDLES.values())
        + "/* Borrowed input, owned result or NULL. The runtime retains context once\n"
          " * per closure and releases it when its final reference is dropped.\n"
          " * Callbacks may reenter the ABI; retain/release can run on any attached\n"
          " * thread holding the closure. Host contexts must respect that threading contract.\n"
          " * Host references use only context, retain and release; invoke is ignored. */\n"
          "typedef struct { void *context;\n"
          "    odp_value *(*invoke)(void *, const odp_value *);\n"
          "    void (*retain)(void *);\n"
          "    void (*release)(void *);\n"
          "} odp_callback;\n"
        + "\n".join(header) + "\n#ifdef __cplusplus\n}\n#endif\n#endif\n")
    (out / "wrappers.inc").write_text("\n\n".join(wrappers) + "\n")
    # Bulk operations all take one owned Lean array or Value.
    for name in ["value_array", "value_as_array", "value_bytes", "measure_compose"] + [
        f"value_{prefix}{kind}_array" for kind in ("int64", "nat64", "f32")
        for prefix in ("", "as_")
    ]:
        prototypes.append(f"extern lean_obj_res odp_lean_{name}(lean_obj_arg);")
    (out / "lean-exports.h").write_text("#include <lean/lean.h>\n" + "\n".join(prototypes) + "\n")
    public_metrics = {name: tag for name, tag in metrics.items() if name != "ABSOLUTE_RAT"}
    def tags(filename):
        return {name: int(tag) for name, tag in (line.split("\t") for line in (out / filename).read_text().splitlines())}

    carrier_tags = tags("carrier-tags.tsv")
    partition_tags = tags("partition-tags.tsv")
    python_tags = {re.sub(r'(?<=[a-z0-9])(?=[A-Z])', '_', name).upper(): tag
                   for name, tag in carrier_tags.items()}
    lines = ["import ctypes as c", "", f"ERROR_VARIANTS = {errors!r}",
             f"CARRIER_TAGS = {python_tags!r}", f"PARTITION_TAGS = {partition_tags!r}",
             f"METRIC_SELECTORS = {public_metrics!r}", ""]
    for v in HANDLES.values():
        lines.extend([f"class {v}(c.c_void_p):", "    pass", ""])
    lines.extend([
        "odp_callback_invoke = c.CFUNCTYPE(c.c_void_p, c.c_void_p, c.c_void_p)",
        "odp_callback_ref = c.CFUNCTYPE(None, c.c_void_p)",
        "class odp_callback(c.Structure):",
        "    _fields_ = [('context', c.c_void_p), ('invoke', odp_callback_invoke),",
        "                ('retain', odp_callback_ref), ('release', odp_callback_ref)]",
        "",
    ])
    lines.append("def configure(lib):")
    for name, ret, args in signatures:
        lines.extend([f"    lib.odp_{name}.argtypes = [{', '.join(map(pytype,args))}]",
                      f"    lib.odp_{name}.restype = {pytype(ret)}"])
    lines.append("    return lib")
    (out / "bindings.py").write_text("\n".join(lines) + "\n")
    def rusttype(t, arg=False):
        if t.startswith("out:"):
            return "*mut " + rusttype(t[4:])
        handle = OPTIONAL_HANDLES.get(t, t)
        if handle in HANDLES:
            return ("*const " if arg else "*mut ") + HANDLES[handle]
        if t in ("callback", "callback_io", "host_ref"):
            return "*const odp_callback"
        return {"u64": "u64", "u8": "u8", "size": "usize", "status": "i32",
                "out64": "*mut u64", "words": "*mut u64", "buffer": "*mut f64",
                "in_words": "*const u64", "in_buffer": "*const f64", "in_bytes": "*const u8",
                "measurements": "*const *const odp_measurement", "void": "()"}[t]

    rust = ["#[derive(Debug, Clone, Copy, PartialEq, Eq)]", "pub enum Error {", "    FFI,"]
    rust.extend(f"    {name}," for name in errors.values())
    rust.extend(["}", "impl Error {", "    pub(super) fn from_status(status: i32) -> Self {",
                 "        match status {"])
    rust.extend(f"            {code} => Self::{name}," for code, name in errors.items())
    rust.extend(["            _ => Self::FFI,", "        }", "    }", "}"])
    rust.extend(f"pub const METRIC_{name}: u8 = {tag};" for name, tag in metrics.items())
    rust.extend(f"pub const CARRIER_{name}: u64 = {tag};" for name, tag in python_tags.items())
    rust.extend("#[repr(C)] pub struct " + v + " { _opaque: [u8; 0] }"
                for v in HANDLES.values())
    rust.extend([
        "#[repr(C)] pub struct odp_callback {",
        "    pub context: *mut ::core::ffi::c_void,",
        "    pub invoke: Option<unsafe extern \"C\" fn(*mut ::core::ffi::c_void, *const odp_value) -> *mut odp_value>,",
        "    pub retain: Option<unsafe extern \"C\" fn(*mut ::core::ffi::c_void)>,",
        "    pub release: Option<unsafe extern \"C\" fn(*mut ::core::ffi::c_void)>,",
        "}",
    ])
    rust.append('extern "C" {')
    for name, ret, args in signatures:
        params = [f"a{i}: {rusttype(t, True)}" for i, t in enumerate(args)]
        rust.append(f"    pub fn odp_{name}({', '.join(params)}) -> {rusttype(ret)};")
    rust.append("}")
    (out / "bindings.rs").write_text("\n".join(rust) + "\n")

    # R uses the same generated signatures. The handwritten bridge provides
    # checked interchange, ownership and the few bulk-buffer operations.
    from generate_r import generate_r
    generate_r(out, signatures, HANDLES, OPTIONAL_HANDLES, errors, public_metrics, carrier_tags, partition_tags)
    from generate_constructors import generate_constructors
    generate_constructors(out, signatures)

if __name__ == "__main__":
    main(Path(sys.argv[1]))
