module

public import OpenDP.Transformations.FloatReduction
public import OpenDP.Transformations.FloatBounds
import FloatLib.Floats.Formats.IEEE754.Native.CanonicalArithmetic

@[expose] public section

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (ReductionTree)

private theorem nativeFloatModel (x : Float) :
    Numerics.ofFloat x = Model.ofFloatModel x.toModel := by
  change Model.ofNatBits (Model.toNatBits (Model.ofFloatModel x.toModel)) = _
  exact Model.ofNatBits_toNatBits _

/-- Native addition follows the nearest-even model, including exceptional
    results. This uses canonical native words rather than configured storage. -/
theorem nativeFloatAdd (x y : Float) :
    Numerics.ofFloat (x + y) = Model.add (Numerics.ofFloat x) (Numerics.ofFloat y) := by
  rw [nativeFloatModel (x + y), nativeFloatModel x, nativeFloatModel y]
  change Model.ofFloatModel (Float.Model.add x.toModel y.toModel) = _
  rw [Float.Model.add, Model.ofFloatModel_pack]
  have h := Model.add_eq_ofModel_add (by decide)
    (Model.isModelCanonical_ofFloatModel x.toModel)
    (Model.isModelCanonical_ofFloatModel y.toModel)
  rw [Model.toModel_ofFloatModel, Model.toModel_ofFloatModel] at h
  exact h.symm

/-- Any native addition tree has exactly the encoded evaluation of that
    schedule. A packed kernel must separately establish its schedule. -/
theorem nativeReduction_eq (t : ReductionTree Float) :
    Numerics.ofFloat (t.eval (· + ·) id) =
      (t.map Numerics.ofFloat).eval Model.add id := by
  induction t with
  | leaf x => rfl
  | node a b ha hb =>
    simp only [ReductionTree.eval, ReductionTree.map, nativeFloatAdd, ha, hb]

end OpenDP
