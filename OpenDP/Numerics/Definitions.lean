module

public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Conversion

@[expose] public section

namespace OpenDP.Numerics

open FloatLib.Floats.Formats.BinaryInterchange

/-- Binary64, with its exact bit-level model. No host transcendental is used
    in a certificate. -/
abbrev Binary64 := Model FloatFormat.binary64

def ofFloat (x : Float) : Binary64 := Model.ofNatBits x.toBits.toNat

def toFloat (x : Binary64) : Float := Float.ofBits x.toNatBits.toUInt64

/-- A release format has the usual IEEE nearest-even semantics. This
    restriction is needed by the existing FloatLib rounding theorems. -/
abbrev ReleaseFormat := { f : FloatFormat // f.isIEEE = true }

def release64 : ReleaseFormat := ⟨FloatFormat.binary64, by decide⟩
def release32 : ReleaseFormat := ⟨FloatFormat.binary32, by decide⟩

end OpenDP.Numerics
