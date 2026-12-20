module

public import Init.Data.List.Scan.Lemmas
public import Init.Data.Array.Lemmas

@[expose] public section

namespace OpenDP

/-- Public row slices in field order, including zero-width fields. Compute
    the prefix offsets once before binding references or reading a batch. -/
def momentFieldSlices (widths : List Nat) : Array (Nat × Nat) :=
  ((widths.scanl (· + ·) 0).zip widths).toArray

/-- The executable prefix scan agrees with the logical field offsets. -/
theorem momentFieldSlices_eq (widths : List Nat) : momentFieldSlices widths =
    Array.ofFn (fun i : Fin widths.length => ((widths.take i.val).sum,widths[i])) := by
  apply Array.ext
  · simp [momentFieldSlices]
  · intro i hi hj
    simp [momentFieldSlices, List.sum_eq_foldl]

end OpenDP
