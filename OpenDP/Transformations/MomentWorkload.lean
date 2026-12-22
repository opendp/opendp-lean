module

public import OpenDP.Measurements.DesignRows
public import OpenDP.Transformations.MomentDecoder
import all Init.Data.FloatArray.Basic

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Append coordinates without recoding or rounding either physical block. -/
def appendMomentArrays (a b : FloatArray) : FloatArray := ⟨a.data ++ b.data⟩

def appendMomentDomain (a b : Nat) : FloatArrayDomain :=
  ⟨{ nan := false }, some (a + b)⟩

private theorem momentArraySize (x : FloatArray) : x.size = x.data.size := by
  cases x
  exact FloatArray.size.eq_1 _

set_option maxHeartbeats 500000 in
private theorem appendMomentArrays_member {a b : FloatArrayDomain} {n m : Nat}
    (an : a.size = some n) (bm : b.size = some m)
    (ha : a.elementDomain.nan = false) (hb : b.elementDomain.nan = false)
    {x y : FloatArray} (hx : Domain.member a x) (hy : Domain.member b y) :
    Domain.member (appendMomentDomain n m) (appendMomentArrays x y) := by
  obtain ⟨hx, hxe⟩ := hx
  obtain ⟨hy, hye⟩ := hy
  rw [an] at hx
  rw [bm] at hy
  have broad {d : FloatDomain Float} (hd : d.nan = false) {z : Float}
      (hz : Domain.member d z) : Domain.member ({ nan := false } : FloatDomain Float) z := by
    by_cases hn : FloatCarrier.isNaN z = true
    · simp [Domain.member, FloatDomain.member, hn, hd] at hz
    · simp [Domain.member, FloatDomain.member, Bounds.member, hn]
  change x.size = n at hx
  change y.size = m at hy
  have hx' := (momentArraySize x).symm.trans hx
  have hy' := (momentArraySize y).symm.trans hy
  refine ⟨?_, ?_⟩
  · change (appendMomentArrays x y).size = n + m
    rw [momentArraySize,appendMomentArrays,Array.size_append,hx',hy']
  · intro i
    have hi : i.val < (x.data ++ y.data).size := by
      simpa only [momentArraySize,appendMomentArrays] using i.isLt
    change Domain.member ({ nan := false } : FloatDomain Float) ((x.data ++ y.data)[i.val]'hi)
    by_cases h : i.val < x.data.size
    · rw [Array.getElem_append_left h]
      exact broad ha (hxe ⟨i.val,h⟩)
    · rw [Array.getElem_append_right (Nat.le_of_not_gt h)]
      rw [Array.size_append] at hi
      exact broad hb (hye ⟨i.val-x.data.size,by omega⟩)

private theorem nonnegMomentRoot (q : Rat) (hq : 0 ≤ q) :
    0 ≤ momentSqrtUpper q ∧ q ≤ momentSqrtUpper q ^ 2 := by
  rcases hq.eq_or_lt with h | h
  · subst q
    simp [momentSqrtUpper]
  · obtain ⟨hp, hs⟩ := momentSqrtUpper_positive_bound h
    exact ⟨hp.le, hs⟩

private theorem appendMomentArrays_close {a b : FloatArrayDomain} {x x' y y' : FloatArray}
    {c e : Rat} (hx : MetricSpace.close a (L2Distance.unit : L2Distance Rat) x x' c)
    (hy : MetricSpace.close b (L2Distance.unit : L2Distance Rat) y y' e) (n m : Nat) :
    MetricSpace.close (appendMomentDomain n m) (L2Distance.unit : L2Distance Rat)
      (appendMomentArrays x y) (appendMomentArrays x' y') (momentSqrtUpper (c^2+e^2)) := by
  change (0 ≤ c ∧ x.data.toList.length = x'.data.toList.length ∧
    floatVectorCompatible x.data.toList x'.data.toList ∧ floatVectorCost 2 x.data.toList x'.data.toList ≤ c^2) at hx
  change (0 ≤ e ∧ y.data.toList.length = y'.data.toList.length ∧
    floatVectorCompatible y.data.toList y'.data.toList ∧ floatVectorCost 2 y.data.toList y'.data.toList ≤ e^2) at hy
  obtain ⟨_, xl, xc, xd⟩ := hx
  obtain ⟨_, yl, yc, yd⟩ := hy
  obtain ⟨hr,hs⟩ := nonnegMomentRoot _ (add_nonneg (sq_nonneg _) (sq_nonneg _))
  change 0 ≤ momentSqrtUpper (c^2+e^2) ∧ _
  simp only [appendMomentArrays, Array.toList_append]
  refine ⟨hr, by simp [xl,yl], ?_, ?_⟩
  · intro u v h
    rw [List.zip_append xl,List.mem_append] at h
    exact h.elim (xc u v) (yc u v)
  · rw [floatVectorCost,List.zipWith_append xl,List.sum_append]
    exact (add_le_add xd yd).trans hs

/-- Direct sum on the same protected input, not composition of measurements.
    Separate sample blocks may be combined only after their compilers have
    certified the same input domain and metric. The privacy calibration sees
    one Euclidean bound on the appended vector. -/
@[no_expose] def appendMomentWorkload? {D M : Type} [Domain D] [Metric M] [MetricSpace D M]
    [DecidableEq D] [DecidableEq M]
    (a b : Transformation D M FloatArrayDomain (L2Distance Rat)) :
    Option (Transformation D M FloatArrayDomain (L2Distance Rat)) := do
  let some n := a.outputDomain.size | none
  let some m := b.outputDomain.size | none
  if h : a.inputDomain = b.inputDomain ∧ a.inputMetric = b.inputMetric ∧
      a.outputDomain.size = some n ∧ b.outputDomain.size = some m then
    return Transformation.ofPure a.inputDomain a.inputMetric (appendMomentDomain n m) (.unit : L2Distance Rat)
      (fun x => appendMomentArrays (a.eval x) (b.eval x))
      (fun d =>
        let c : Rat := a.map d
        let e : Rat := b.map d
        momentSqrtUpper (c^2 + e^2))
      a.inputCompatible rfl
      (fun x hx => appendMomentArrays_member h.2.2.1 h.2.2.2 a.outputCompatible b.outputCompatible
        (a.valid x hx) (b.valid x (h.1 ▸ hx)))
      (fun x y d hx hy hc => appendMomentArrays_close (a.stable x y d hx hy hc)
        (b.stable x y d (h.1 ▸ hx) (h.1 ▸ hy) (h.2.1 ▸ h.1 ▸ hc)) n m)
  else none

/-- Keep the decoder with the certified program that supplies its physical
    coordinates. `bind?` checks every local index before any rebasing. -/
structure MomentWorkloadBlock (P : Type) where
  private mk ::
  program : P
  decoder : MomentReleaseLayout

@[no_expose] def MomentWorkloadBlock.bind? {P : Type} (width : P → Option Nat) (program : P)
    (rows : Array (List (Nat × Rat))) : Option (MomentWorkloadBlock P) := do
  let n ← width program
  if !rows.all (fun row => row.all (fun (i,_) => i < n)) then none else
  return ⟨program,⟨n,rows⟩⟩

/-- Only use this for blocks that remain physically disjoint. The supplied
    combinator certifies the joined program; it must preserve the physical
    order `a ++ b`. Shift just the second decoder, once, without rounding
    or deduplicating any rows. -/
@[no_expose] def MomentWorkloadBlock.append? {P : Type} (width : P → Option Nat) (join : P → P → Option P)
    (a b : MomentWorkloadBlock P) : Option (MomentWorkloadBlock P) := do
  let program ← join a.program b.program
  let n := a.decoder.physicalWidth
  let total := n + b.decoder.physicalWidth
  if width program != some total then none else
  let rows := a.decoder.rows ++ b.decoder.rows.map (List.map fun (i,q) => (n+i,q))
  return ⟨program,⟨total,rows⟩⟩

abbrev TransformMomentWorkload (D M : Type) [Domain D] [Metric M] [MetricSpace D M] :=
  MomentWorkloadBlock (Transformation D M FloatArrayDomain (L2Distance Rat))

def TransformMomentWorkload.bind? {D M : Type} [Domain D] [Metric M] [MetricSpace D M]
    (program : Transformation D M FloatArrayDomain (L2Distance Rat))
    (rows : List (List (Nat × Rat))) : Option (TransformMomentWorkload D M) :=
  MomentWorkloadBlock.bind? (·.outputDomain.size) program rows.toArray

def TransformMomentWorkload.append? {D M : Type} [Domain D] [Metric M] [MetricSpace D M]
    [DecidableEq D] [DecidableEq M] (a b : TransformMomentWorkload D M) :
    Option (TransformMomentWorkload D M) :=
  MomentWorkloadBlock.append? (·.outputDomain.size) appendMomentWorkload? a b

end OpenDP
