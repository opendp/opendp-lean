"""Generate routine public constructors, preserving each language's existing API.

The ABI supplies native types, but not semantic conversions, public defaults
or the typed Rust release. Declare these once here. More complex framework
combinators stay handwritten.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Constructor:
    name: str
    doc: str
    args: tuple = ()  # (name, semantic type), in native/Rust order
    release: str = "D::Carrier"
    native: str | None = None
    space: bool = True
    positional: bool = False

    @property
    def abi(self):
        return self.native or "make_" + self.name

    @property
    def transformation(self):
        return self.release == "identity"

    @property
    def public_args(self):
        # Python/R predate Rust's argument order for selection.
        return sorted(self.args, key=lambda arg: arg[0] == "negate")


CONSTRUCTORS = (
    Constructor("identity", "Construct the identity transformation.", release="identity",
                native="space_identity", positional=True),
    Constructor("laplace", "Add Laplace noise at the given scale.", (("scale", "float"),),
                positional=True),
    Constructor("gaussian", "Add Gaussian noise at the given scale.", (("scale", "float"),),
                positional=True),
    Constructor("canonical_noise", "Add canonical noise calibrated to a sampled privacy profile.",
                (("d_in", "float"), ("privacy_guarantee", "guarantee"))),
    Constructor("k_norm_staircase", "Add k-norm staircase noise with shell width delta and first radius r.",
                (("epsilon", "float"), ("delta", "float"), ("r", "float"))),
    Constructor("laplace_threshold", "Add Laplace noise to a map and apply a threshold.",
                (("scale", "float"), ("threshold", "threshold"))),
    Constructor("gaussian_threshold", "Add Gaussian noise to a map and apply a threshold.",
                (("scale", "float"), ("threshold", "threshold"))),
    Constructor("noisy_max", "Release the zero-based index of a privately selected score.",
                (("scale", "float"), ("negate", "bool"), ("algorithm", "algorithm")), "u64"),
    Constructor("noisy_top_k", "Release zero-based indices of privately selected scores.",
                (("scale", "float"), ("k", "uint"), ("negate", "bool"), ("algorithm", "algorithm")),
                "Vec<u64>"),
    Constructor("randomized_response_bool", "Release a randomized Boolean response.",
                (("prob", "float"),), "bool", "make_rr", space=False, positional=True),
)

ABI = {"float": "u64", "uint": "u64", "bool": "u8", "algorithm": "u8", "threshold": "V", "guarantee": "V"}
RUST = {"float": "f64", "uint": "u64", "bool": "bool", "algorithm": "SelectionAlgorithm", "threshold": "T", "guarantee": "&PrivacyGuarantee"}
PY = {"float": "_bits({})", "uint": "_selection_count({})", "bool": "int(bool({}))",
      "algorithm": "_selection_algorithm({})", "guarantee": "_guarantee_handle({})"}
R = {"float": ".bits({})", "uint": ".word({})", "bool": ".flag({})", "algorithm": ".algorithm({})", "guarantee": ".value({})"}


def validate(signatures):
    actual = {name: (ret, args) for name, ret, args in signatures}
    for c in CONSTRUCTORS:
        expected = ("T" if c.transformation else "M",
                    (["S"] if c.space else []) + [ABI[t] for _, t in c.args])
        if actual.get(c.abi) != expected:
            raise ValueError(f"constructor {c.name}: expected {expected}, got {actual.get(c.abi)}")


def exported(c):
    return ["make_" + c.name] + (["then_" + c.name] if c.space else [])


def params(c, language, partial=False):
    args = []
    for name, _ in c.public_args:
        default = ("=False" if language == "python" else " = FALSE") if name == "negate" else ""
        if language == "python" and not partial and c.name in ("laplace", "gaussian"):
            default = "=None"
        args.append(name + default)
    if language == "python" and args and not c.positional:
        args.insert(0, "*")
    if c.space and not partial:
        args = (["input_domain", "input_metric=None"] if language == "python" else
                ["input_domain", "input_metric = NULL"]) + args
    return ", ".join(args)


def python(c):
    make = "make_" + c.name
    cls = "Transformation" if c.transformation else "Measurement"
    args = ", ".join(PY[t].format(n) for n, t in c.args if t != "threshold")
    if any(t == "threshold" for _, t in c.args):
        body = f'_make_threshold("{c.abi}", input_domain, input_metric, scale, threshold)'
    elif c.space:
        body = f'_construct({cls}, "{c.abi}", input_domain, input_metric' + (", " + args if args else "") + ")"
    else:
        body = f'{cls}(_call("{c.abi}", {args}))'
    lines = [f"def {make}({params(c, 'python')}):", f'    """{c.doc}"""', f"    return {body}", ""]
    if c.space:
        args = "".join(f", {n}={n}" for n, _ in c.public_args)
        lines += [f"def then_{c.name}({params(c, 'python', True)}):",
                  f'    """Partial form of {make}."""', f"    return _Partial({make}{args})", ""]
    return "\n".join(lines)


def r(c):
    make = "make_" + c.name
    args = "".join(", " + R[t].format(n) for n, t in c.args if t != "threshold")
    if any(t == "threshold" for _, t in c.args):
        body = f'.make_threshold("{c.abi}", input_domain, input_metric, scale, threshold)'
    elif c.space:
        flag = ", transformation = TRUE" if c.transformation else ""
        body = f'.construct("{c.abi}", input_domain, input_metric{args}{flag})'
    else:
        body = f'.measure(.call("{c.abi}"{args}))'
    lines = [f"{make} <- function({params(c, 'r')})", f"    {body}", ""]
    if c.space:
        args = "".join(f", {n} = {n}" for n, _ in c.public_args)
        lines += [f"then_{c.name} <- function({params(c, 'r', True)})",
                  f"    .partial({make}{args})", ""]
    return "\n".join(lines)


def rust(c):
    make = "make_" + c.name
    typed = [f"{n}: {RUST[t]}" for n, t in c.args]
    generic_extra = ", T: Carrier + Copy" if any(t == "threshold" for _, t in c.args) else ""
    generics = "<D: Domain, M: Metric" + generic_extra + ">" if c.space else ""
    inputs = (["input_domain: D", "input_metric: M"] if c.space else []) + typed
    cls = "Transformation" if c.transformation else "Measurement"
    types = ("D, M, D, M" if c.transformation else "D, M, " + c.release) if c.space else "BoolDomain, DiscreteDistance, bool"
    args = ["space.0.ptr()"] if c.space else []
    pre = ["    let space = Space::new(input_domain, input_metric)?;"] if c.space else []
    for name, kind in c.args:
        if kind == "threshold":
            pre.append(f"    let {name} = {name}.pack()?;")
        args.append({"float": f"{name}.to_bits()", "uint": name, "bool": f"u8::from({name})",
                     "algorithm": f"{name} as u8", "threshold": f"{name}.ptr()", "guarantee": f"{name}.0.ptr()"}[kind])
    lines = [f"/// {c.doc}", f"pub fn {make}{generics}({', '.join(inputs)}) -> Fallible<{cls}<{types}>> {{",
             *pre, f"    {cls}::from_raw(native(|| unsafe {{ odp_{c.abi}({', '.join(args)}) }})?)", "}", ""]
    if c.space:
        partial = "Partial" + cls
        generics = "<D: Domain + 'static, M: Metric + 'static" + generic_extra + ">"
        args = ", ".join(["d", "m"] + [f"&{n}" if t == "guarantee" else n for n, t in c.args])
        partial_typed = [f"{n}: PrivacyGuarantee" if t == "guarantee" else f"{n}: {RUST[t]}" for n, t in c.args]
        body = f"{partial}::new(move |d, m| {make}({args}))" if c.args else f"{partial}::new({make})"
        lines += [f"/// Partial form of {make}.",
                  f"pub fn then_{c.name}{generics}({', '.join(partial_typed)}) -> {partial}<{types}> {{",
                  f"    {body}", "}", ""]
    return "\n".join(lines)


def generate_constructors(out, signatures):
    validate(signatures)
    groups = {
        "transformations": [n for c in CONSTRUCTORS if c.transformation for n in exported(c)],
        "measurements": [n for c in CONSTRUCTORS if not c.transformation for n in exported(c)],
    }
    py = ["# Generated by ffi/generate_constructors.py",
          "from ._backend import (Transformation, Measurement, _construct, _call, _bits,",
          "                       _make_threshold, _selection_count, _selection_algorithm, _guarantee_handle, _Partial)", ""]
    py += [python(c) for c in CONSTRUCTORS]
    py += [f"{group.upper()} = {tuple(names)!r}" for group, names in groups.items()]
    (out / "constructors.py").write_text("\n".join(py) + "\n")
    (out / "constructors.R").write_text("# Generated by ffi/generate_constructors.py\n" +
                                        "\n".join(r(c) for c in CONSTRUCTORS))
    (out / "constructors.namespace").write_text("".join(f"export({n})\n" for names in groups.values() for n in names))
    rs = [rust(c) for c in CONSTRUCTORS]
    for group, names in groups.items():
        if group == "measurements":
            names = names + ["SelectionAlgorithm"]
        trusted = "make_user_" + ("measurement" if group == "measurements" else "transformation")
        rs.append(f"pub mod {group} {{ pub use crate::{{{', '.join(names)}}}; "
                  f'#[cfg(feature = "honest-but-curious")] pub use crate::{trusted}; }}')
    (out / "constructors.rs").write_text("\n".join(rs) + "\n")
    # Keep the generated constructor help separate from handwritten framework help.
    rd = [r"\name{constructors}", r"\alias{constructors}", r"\title{Native mechanism constructors}"]
    rd += [r"\alias{" + n + "}" for names in groups.values() for n in names]
    rd += [r"\description{Construct native computations and their partial forms.}", r"\usage{"]
    for c in CONSTRUCTORS:
        rd.append(f"make_{c.name}({params(c, 'r')})")
        if c.space:
            rd.append(f"then_{c.name}({params(c, 'r', True)})")
    rd += ["}", r"\details{"]
    rd += [r"\code{make_" + c.name + "}: " + c.doc for c in CONSTRUCTORS]
    rd += ["}", r"\arguments{",
           r"\item{input_domain}{Input domain or metric space.}",
           r"\item{input_metric}{Input metric, if a separate domain is supplied.}",
           r"\item{scale}{Noise scale.}", r"\item{epsilon}{Staircase privacy parameter.}",
           r"\item{delta}{Staircase shell width.}", r"\item{r}{Staircase first radius.}",
           r"\item{threshold}{Release threshold.}", r"\item{k}{Number of selected indices.}",
           r"\item{negate}{Whether smaller scores are preferred.}", r"\item{algorithm}{Selection algorithm.}",
           r"\item{prob}{Probability of a truthful Boolean response.}",
           r"\item{d_in}{Finite nonnegative sensitivity.}",
           r"\item{privacy_guarantee}{Privacy profile specification, not a proof.}", "}",
           r"\value{A native computation or a partial constructor.}"]
    (out / "constructors.Rd").write_text("\n".join(rd) + "\n")
