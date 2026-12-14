module

public import OpenDP.Relational.Backend

@[expose] public section

set_option warningAsError true

namespace OpenDP.Relational

open Compact (Sampler)

/-- Transfer the existing composed privacy theorem to an exact external
    implementation. Agreement is a premise on each valid input, not a
    property established by the Lean analyzer or by conformance tests.
    This also applies to a paired measurement on a shared aggregate. -/
theorem backend_release_private
    (t : VerifiedTransformation (RelationDomain n) SymmetricDistance
      (IntDomain Int) AbsoluteDistance)
    (m : VerifiedMeasurement (IntDomain Int) AbsoluteDistance A)
    (hd : t.outputDomain = m.inputDomain) (hm : t.outputMetric = m.inputMetric)
    (run : List (Fin n → Int) → Int)
    (x y : List (Fin n → Int)) (d : Nat)
    (hx : Domain.member t.inputDomain x) (hy : Domain.member t.inputDomain y)
    (hxy : SymmetricClose x y d)
    (ex : run x = t.eval x) (ey : run y = t.eval y) :
    (m.map (t.map d)).Holds (m.eval (run x)).law (m.eval (run y)).law := by
  rw [ex,ey]
  exact (thenMeasurementCompatible t m hd hm).private' x y d hx hy hxy

end OpenDP.Relational
