"""Generate the R .Call dispatcher from the public C ABI."""
def generate_r(out, signatures, handles, optional_handles, errors, metrics, carrier_tags, partition_tags):
    prefixes = dict(zip("TMVSD", ("dyn", "measure", "value", "space", "domain")))
    lines = []
    for kind, prefix in prefixes.items():
        lines.append(f"static void free_{kind}(SEXP x) {{")
        lines.append(f"    odp_{prefix}_free(R_ExternalPtrAddr(x)); R_ClearExternalPtr(x);")
        lines.append("}")
    lines.append("static void status_error(const char *name, int status) {")
    lines.append('    const char *variant = "FFI";')
    lines.append("    switch (status) {")
    for code, variant in errors.items():
        lines.append(f'    case {code}: variant = "{variant}"; break;')
    lines.extend(["    }", '    Rf_error("%s: %s", variant, name);', "}"])
    lines.append("static SEXP dispatch(const char *name, SEXP args) {")
    for name, ret, args in signatures:
        if (name in ("init", "thread_attach", "thread_detach", "measure_compose")
                or name.endswith(("_free", "_retain"))
                or any(t in ("buffer", "words", "in_buffer", "in_words", "in_bytes", "measurements", "size") for t in args)):
            continue
        output = args[-1] if ret == "status" else None
        if output:
            assert output == "out64" or output.startswith("out:")
        inputs = args[:-1] if output else args
        lines.append(f'    if (!strcmp(name, "{name}")) {{')
        lines.append(f"        arity(args, {len(inputs)});")
        actual = []
        callbacks = []
        for i, t in enumerate(inputs):
            a = f"a{i}"
            expr = f"VECTOR_ELT(args, {i})"
            if t in handles:
                lines.append(f'        const {handles[t]} *{a} = handle({expr}, "{t}");')
            elif t in optional_handles:
                kind = optional_handles[t]
                lines.append(f'        const {handles[kind]} *{a} = {expr} == R_NilValue ? NULL : handle({expr}, "{kind}");')
            elif t.startswith("callback") or t == "host_ref":
                factory = "host_owner" if t == "host_ref" else "callback_owner"
                lines.append(f"        SEXP owner_{a} = PROTECT({factory}({expr}));")
                lines.append(f"        odp_callback {a} = callback_spec(owner_{a});")
                callbacks.append(a)
                a = "&" + a
            else:
                assert t in ("u64", "u8"), t
                lines.append(f'        uint{t[1:]}_t {a} = {("word" if t == "u64" else "byte")}({expr});')
            actual.append(a)
        kind = (output[4:] if output.startswith("out:") else "u64") if output else ret
        if kind in handles:
            lines.append(f'        SEXP result = PROTECT(new_handle("{kind}", free_{kind}));')
            lines.append(f"        {handles[kind]} *value = NULL;")
        elif kind == "u64":
            lines.append("        SEXP result = PROTECT(Rf_allocVector(RAWSXP, 8));")
            lines.append("        uint64_t value = 0;")
        else:
            raise ValueError((name, ret, args))
        if output:
            actual.append("&value")
            lines.append(f"        int status = odp_{name}({', '.join(actual)});")

        else:
            lines.append(f"        value = odp_{name}({', '.join(actual)});")
        for a in callbacks:
            lines.append(f"        free_callback_owner(owner_{a});")
        if output:
            lines.append("        if (status) status_error(name, status);")
        nprotect = 1 + len(callbacks)
        if kind in handles:
            lines.append(f"        if (!value) {{ UNPROTECT({nprotect}); return R_NilValue; }}")
            lines.append("        R_SetExternalPtrAddr(result, value);")
        else:
            lines.append("        store_word(RAW(result), value);")
        lines.extend([f"        UNPROTECT({nprotect}); return result;", "    }"])
    lines.extend(["    return bulk(name, args);", "}"])
    (out / "r-dispatch.inc").write_text("\n".join(lines) + "\n")
    def vector(name, entries):
        return name + " <- c(" + ", ".join(
            f"{key} = {int(tag)}L" for key, tag in entries) + ")\n"

    (out / "r-metadata.R").write_text(
        vector("odp_metrics", metrics.items()) +
        vector("odp_tags", carrier_tags.items()) +
        vector("odp_partition", partition_tags.items()))
