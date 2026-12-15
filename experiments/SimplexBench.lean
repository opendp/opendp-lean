import OpenDP.Samplers.StaircaseContinuousL1
import OpenDP.Samplers.StaircaseRadius
import OpenDP.Samplers.JointDensity
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange

open OpenDP
open OpenDP.Compact
open OpenDP.Compact.Sampler
open OpenDP.Numerics
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

namespace OpenDP.Compact.Sampler

/-- The first n spacings of n ordered uniforms, leaving the final slack
    unreported. Sorting endpoints separately avoids comparisons of latent reals. -/
def simplexSpacings (ps : List UniformPrefix) : List (Rat × Rat) :=
  let lower := 0 :: (ps.map UniformPrefix.lower).mergeSort (fun a b => decide (a ≤ b))
  let upper := 0 :: (ps.map UniformPrefix.upper).mergeSort (fun a b => decide (a ≤ b))
  List.zipWith (fun a b => (a.1-b.2,a.2-b.1))
    (lower.tail.zip upper.tail) (lower.zip upper)

/-- Subtract the adjacent order-statistic enclosures, then apply a signed
    scale. No rounded intermediate spacing enters the computation. -/
def simplexRoundSpacing (fmt : ReleaseFormat) (location scale : Rat)
    (bounds : Rat × Rat) : Option (Model fmt.val) :=
  let a := location+scale*bounds.1
  let b := location+scale*bounds.2
  roundReleaseInterval fmt (min a b) (max a b)

theorem simplexRoundSpacing_sound (fmt : ReleaseFormat) (location scale : Rat)
    (lo hi : Rat) (u v : ℝ) (a b : Rat)
    (hu : (a : ℝ) ≤ u ∧ u ≤ (b : ℝ))
    (hv : (lo : ℝ) ≤ v ∧ v ≤ (hi : ℝ))
    (z : Model fmt.val)
    (h : simplexRoundSpacing fmt location scale (lo-b,hi-a) = some z) :
    Model.toReal z = releaseReal fmt ((location : ℝ)+(scale : ℝ)*(v-u)) := by
  have hl : (lo : ℝ)-(b : ℝ) ≤ v-u := by linarith [hu.2,hv.1]
  have hh : v-u ≤ (hi : ℝ)-(a : ℝ) := by linarith [hu.1,hv.2]
  unfold simplexRoundSpacing at h
  apply roundReleaseInterval_sound fmt _ _ _ z _ _ h
  · push_cast
    by_cases hs : 0 ≤ (scale : ℝ)
    · exact (min_le_left _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left
        hl hs) _)
    · exact (min_le_right _ _).trans (add_le_add_right (mul_le_mul_of_nonpos_left
        hh (le_of_not_ge hs)) _)
  · push_cast
    by_cases hs : 0 ≤ (scale : ℝ)
    · exact (add_le_add_right (mul_le_mul_of_nonneg_left
        hh hs) _).trans (le_max_right _ _)
    · exact (add_le_add_right (mul_le_mul_of_nonpos_left
        hl (le_of_not_ge hs)) _).trans (le_max_left _ _)

def simplexRoundDecision (fmt : ReleaseFormat) (radius : Rat)
    (locations : List (Rat × Bool)) (ps : List UniformPrefix) :
    Option (List (Model fmt.val)) :=
  (locations.zip (simplexSpacings ps)).mapM fun (x,bounds) =>
    simplexRoundSpacing fmt x.1 (if x.2 then -radius else radius) bounds

def simplexRoundBody (fmt : ReleaseFormat) (radius : Rat) (locations : List (Rat × Bool))
    (ps : List UniformPrefix) :
    Sampler (Sum (List (Model fmt.val)) (List UniformPrefix)) :=
  match simplexRoundDecision fmt radius locations ps with
  | some zs => pure (.inl zs)
  | none =>
    match ps with
    | [] => pure (.inl [])
    | p::rest => map Sum.inr (traverse UniformPrefix.refine (p::rest))

theorem simplexRoundProgress (fmt : ReleaseFormat) (radius : Rat) (locations : List (Rat × Bool)) :
    Progress (simplexRoundBody fmt radius locations) := by
  intro ps c qs d h
  change (simplexRoundBody fmt radius locations ps).run c = some (.inr qs,d) at h
  cases hd : simplexRoundDecision fmt radius locations ps with
  | some zs => simp [simplexRoundBody,hd] at h
  | none =>
    cases ps with
    | nil => simp [simplexRoundBody,hd] at h
    | cons p rest =>
      have hconsume (a : Cursor) (q : List UniformPrefix) (b : Cursor)
          (ht : (traverse UniformPrefix.refine (p::rest)).run a = some (q,b)) :
          b.view.length < a.view.length := by
        rw [traverse_run_cons] at ht
        apply bind_left_consumes _ _ ?_ a q b ht
        intro a v b hv
        unfold pair at hv
        exact bind_left_consumes _ _ p.refine_consumes a v b hv
      exact bind_left_consumes (traverse UniformPrefix.refine (p::rest))
        (fun q => pure (Sum.inr q : Sum (List (Model fmt.val)) (List UniformPrefix)))
        hconsume c (.inr qs) d (by simpa [simplexRoundBody,hd,map] using h)

/-- Experimental sampler. The next proof obligations are the joint law
    of ordered uniforms and normalization of this refinement loop. -/
def simplexBallRelease (fmt : ReleaseFormat) (radius : Rat) (locations : List Rat) :
    Sampler (List (Model fmt.val)) :=
  (traverse (fun x => map (fun b => (x,b)) (expTrial 1 2 (by decide) 0)) locations).bind
    fun xs => loop (simplexRoundBody fmt radius xs) (simplexRoundProgress fmt radius xs)
      (List.replicate xs.length UniformPrefix.empty)

/-- All prefixes in the joint refinement have the same depth. Sort their
    integer digits once and compute each spacing with a common denominator.
    The first spacing has a fixed zero left endpoint. -/
def simplexSpacingsFast (ps : List UniformPrefix) : List (Rat × Rat) :=
  match ps with
  | [] => []
  | p::_ =>
    let den : Rat := blockSize p.length
    let digits := (ps.map (fun q => q.digits.val)).mergeSort (fun a b => decide (a ≤ b))
    match digits with
    | [] => []
    | d::rest =>
      ((d : Rat)/den,((d : Rat)+1)/den) ::
        (List.zipWith (fun a b =>
          let gap : Rat := (b : Rat)-(a : Rat)
          ((gap-1)/den,(gap+1)/den)) digits rest)

def simplexRoundDecisionFast (fmt : ReleaseFormat) (radius : Rat)
    (locations : List (Rat × Bool)) (ps : List UniformPrefix) :
    Option (List (Model fmt.val)) :=
  (locations.zip (simplexSpacingsFast ps)).mapM fun (x,bounds) =>
    simplexRoundSpacing fmt x.1 (if x.2 then -radius else radius) bounds

def simplexRoundBodyFast (fmt : ReleaseFormat) (radius : Rat) (locations : List (Rat × Bool))
    (ps : List UniformPrefix) :
    Sampler (Sum (List (Model fmt.val)) (List UniformPrefix)) :=
  match simplexRoundDecisionFast fmt radius locations ps with
  | some zs => pure (.inl zs)
  | none =>
    match ps with
    | [] => pure (.inl [])
    | p::rest => map Sum.inr (traverse UniformPrefix.refine (p::rest))

theorem simplexRoundProgressFast (fmt : ReleaseFormat) (radius : Rat) (locations : List (Rat × Bool)) :
    Progress (simplexRoundBodyFast fmt radius locations) := by
  intro ps c qs d h
  change (simplexRoundBodyFast fmt radius locations ps).run c = some (.inr qs,d) at h
  cases hd : simplexRoundDecisionFast fmt radius locations ps with
  | some zs => simp [simplexRoundBodyFast,hd] at h
  | none =>
    cases ps with
    | nil => simp [simplexRoundBodyFast,hd] at h
    | cons p rest =>
      have hconsume (a : Cursor) (q : List UniformPrefix) (b : Cursor)
          (ht : (traverse UniformPrefix.refine (p::rest)).run a = some (q,b)) :
          b.view.length < a.view.length := by
        rw [traverse_run_cons] at ht
        apply bind_left_consumes _ _ ?_ a q b ht
        intro a v b hv
        unfold pair at hv
        exact bind_left_consumes _ _ p.refine_consumes a v b hv
      exact bind_left_consumes (traverse UniformPrefix.refine (p::rest))
        (fun q => pure (Sum.inr q : Sum (List (Model fmt.val)) (List UniformPrefix)))
        hconsume c (.inr qs) d (by simpa [simplexRoundBodyFast,hd,map] using h)

/-- Experimental sampler. The next proof obligations are the joint law
    of ordered uniforms and normalization of this refinement loop. -/
def simplexBallReleaseFast (fmt : ReleaseFormat) (radius : Rat) (locations : List Rat) :
    Sampler (List (Model fmt.val)) :=
  (traverse (fun x => map (fun b => (x,b)) (expTrial 1 2 (by decide) 0)) locations).bind
    fun xs => loop (simplexRoundBodyFast fmt radius xs) (simplexRoundProgressFast fmt radius xs)
      (List.replicate xs.length UniformPrefix.empty)

-- Two unordered one-byte prefixes. The enclosure includes both gaps,
-- in sorted order, and does not include the unreported final slack.
#guard simplexSpacings [⟨1,⟨192,by decide⟩⟩,⟨1,⟨64,by decide⟩⟩] =
  [(1/4,65/256),(127/256,129/256)]

end OpenDP.Compact.Sampler

/-- Compare the complete algorithms on finite float locations. This is
    performance evidence only; the candidate joint law is not yet proved. -/
def oldL1 (fmt : ReleaseFormat) (n en ed : Nat) (hn : 0 < n)
    (he : 0 < en) (hed : 0 < ed) (location : Rat) :
    Sampler (List (Model fmt.val)) :=
  let xs := List.replicate n location
  (continuousL1Deviates n 2 1 en ed hn he hed).bind
    (continuousL1Round fmt 2 2 xs)

def radialL1 (fmt : ReleaseFormat) (n en ed : Nat)
    (he : 0 < en) (hed : 0 < ed) (location : Rat) :
    Sampler (List (Model fmt.val)) :=
  let xs := List.replicate n location
  (radiusIndex n (n+1) ((n+1)*2) en ed (by positivity) he hed).bind fun k =>
    simplexBallRelease fmt ((1+2*(k : Rat))/2) xs

def radialL1Fast (fmt : ReleaseFormat) (n en ed : Nat)
    (he : 0 < en) (hed : 0 < ed) (location : Rat) :
    Sampler (List (Model fmt.val)) :=
  let xs := List.replicate n location
  (radiusIndex n (n+1) ((n+1)*2) en ed (by positivity) he hed).bind fun k =>
    simplexBallReleaseFast fmt ((1+2*(k : Rat))/2) xs

def benchVector (label : String) (fmt : ReleaseFormat)
    (p : Sampler (List (Model fmt.val))) (n draws : Nat) : IO Unit := do
  let h ← IO.FS.Handle.mk "/dev/urandom" .read
  let mut c : Cursor := ⟨ByteArray.empty,0,Nat.zero_le _⟩
  let mut checksum : UInt64 := 0
  let start ← IO.monoNanosNow
  for _ in [:draws] do
    let (xs,next) ← p.runBuffered h c
    c := next
    if xs.length != n then
      throw (IO.userError s!"unexpected output length {xs.length}")
    for x in xs do
      checksum := checksum + x.toNatBits.toUInt64
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{label}: n={n}, {elapsed/draws} ns/vector, checksum={checksum}"

def benchCase (n en ed : Nat) (hn : 0 < n) (he : 0 < en)
    (hed : 0 < ed) (location : Rat) (draws : Nat) : IO Unit := do
  let fmt := release64
  let a := oldL1 fmt n en ed hn he hed location
  let b := radialL1 fmt n en ed he hed location
  let c := radialL1Fast fmt n en ed he hed location
  IO.println s!"epsilon={en}/{ed}, location={location}, draws={draws}"
  -- Warm both native paths, then alternate order to reduce timing bias.
  benchVector "old warmup" fmt a n 5
  benchVector "radial warmup" fmt b n 5
  benchVector "integer sort warmup" fmt c n 5
  for trial in [:3] do
    if trial % 2 == 0 then
      benchVector "old" fmt a n draws
      benchVector "radial" fmt b n draws
      benchVector "integer sort" fmt c n draws
    else
      benchVector "integer sort" fmt c n draws
      benchVector "radial" fmt b n draws
      benchVector "old" fmt a n draws

def main : IO Unit := do
  benchCase 1 1 1 (by decide) (by decide) (by decide) 0 200
  benchCase 8 1 1 (by decide) (by decide) (by decide) 0 100
  benchCase 32 1 1 (by decide) (by decide) (by decide) 0 40
  benchCase 128 1 1 (by decide) (by decide) (by decide) 0 15
  benchCase 8 4 1 (by decide) (by decide) (by decide) 1000 100
  benchCase 32 4 1 (by decide) (by decide) (by decide) 1000 40
