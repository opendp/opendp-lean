import OpenDP.PureCore

open OpenDP OpenDP.PureCore

/-! Compositors take measurements as queries and return each output to the
analyst. A compositor is a measurement, so it can be the query of another
compositor; the returned child queryable keeps its own state. -/

private abbrev input := integerInput

abbrev Leaf := PureCore.Measurement IntegerDomain IntegerMetric Int
/-- The queryable a compositor of leaves returns. -/
abbrev Composed := Queryable Leaf Int

def noise : Leaf := laplace 1 1 (by decide) (by decide)

/-- The same map, released by the host component "laplace". Its release
    is `none` if the host fails. -/
def hostNoise : PureCore.Measurement IntegerDomain IntegerMetric (Option Int) :=
  hostLaplace "laplace" 1 1 (by decide) (by decide)

/-- Two pure-DP slots of ε = 1 each, at input distance 1. -/
def inner : PureCore.Measurement IntegerDomain IntegerMetric Composed :=
  makeAdaptiveComposition integerDomain integerMetric trivial
    (dpFixed [1, 1] (by simp)).toAccountant (1 : Nat)

/-- An outer compositor whose queries are compositors. -/
def outer : PureCore.Measurement IntegerDomain IntegerMetric (Queryable (PureCore.Measurement IntegerDomain IntegerMetric Composed) Composed) :=
  makeAdaptiveComposition integerDomain integerMetric trivial
    (dpFixed [2, 2] (by simp)).toAccountant (1 : Nat)

private theorem adjacent : MetricSpace.close integerDomain integerMetric (input 0).val (input 1).val (1 : Nat) := by
  change integralRadiusClose (1 : Nat) (integerAbsoluteClose (A := Int) 0 1)
  rw [integralRadiusClose_nat]
  change (0 : Int) ≤ 1+1 ∧ (1 : Int) ≤ 0+1
  decide

/-- Every adaptive interaction with the outer compositor, with the inner
    compositors it returns and with their releases, is 4-DP. The releases
    may be host-called (`hostNoise` below): the bound holds in every
    environment whose host components meet their claims. -/
theorem nestedPrivacy (E : Env) :
    RosterLeafPrivacy (outer.toMeasurementProgram.world E) (input 0) (input 1)
      (.pureDP (Numerics.roundUp 4)) := by
  refine outer.private' E (input 0) (input 1) (1 : Nat) _ adjacent ?_
  simp [outer, makeAdaptiveComposition, makeCompositionWith, compositionProgram, dpFixed, DPAccountant.toAccountant,
    integerCovers]
  norm_num

#print axioms nestedPrivacy

/-- A host release on its own: its privacy is its component's claim, which
    every environment meets. -/
theorem hostPrivacy (E : Env) :
    RosterLeafPrivacy (hostNoise.toMeasurementProgram.world E) (input 0) (input 1)
      ((makeDiscreteLaplace integerDomain integerMetric 1 1 (by decide) (by decide)).map (1 : Nat)).clamp :=
  hostNoise.private' E (input 0) (input 1) (1 : Nat) _ adjacent rfl

#print axioms hostPrivacy

/-- Environments exist, so the theorems above are not vacuous. -/
example : Nonempty Env := Env.nonempty

theorem outer_map : outer.map (1 : Nat) = some (.pureDP (Numerics.roundUp 4)) := by
  simp [outer, makeAdaptiveComposition, makeCompositionWith, compositionProgram, dpFixed, DPAccountant.toAccountant,
    integerCovers]
  norm_num

/-- The transcript of any analyst run by the library is 4-DP. -/
theorem nestedInteraction (E : Env)
    (analyst : Analyst _ _) (n : Nat) :
    (PrivacyGuarantee.pureDP (Numerics.roundUp 4)).Holds
      ((outer.interact (input 0) analyst n).law E) ((outer.interact (input 1) analyst n).law E) :=
  outer.interact_private E (input 0) (input 1) adjacent outer_map analyst n

#print axioms nestedInteraction

/-- Children with different outputs: a compositor whose outputs are an
    integer, a host reply or an inner compositor, like OpenDP's
    `AnyMeasurement`. -/
abbrev Mixed := Int ⊕ (Option Int ⊕ Composed)

def mixed : PureCore.Measurement IntegerDomain IntegerMetric
    (Queryable (PureCore.Measurement IntegerDomain IntegerMetric Mixed) Mixed) :=
  makeAdaptiveComposition integerDomain integerMetric trivial
    (dpFixed [1, 1, 2] (by simp)).toAccountant (1 : Nat)

/-- Its queries: a built-in release, a host release and an inner compositor. -/
def mixedQueries : List (PureCore.Measurement IntegerDomain IntegerMetric Mixed) :=
  [noise.inl, hostNoise.inl.inr, _root_.inner.inr.inr]

theorem mixedPrivacy (E : Env) :
    RosterLeafPrivacy (mixed.toMeasurementProgram.world E) (input 0) (input 1)
      (.pureDP (Numerics.roundUp 4)) := by
  refine mixed.private' E (input 0) (input 1) (1 : Nat) _ adjacent ?_
  simp [mixed, makeAdaptiveComposition, makeCompositionWith, compositionProgram, dpFixed, DPAccountant.toAccountant,
    integerCovers]
  norm_num

#print axioms mixedPrivacy

/-- The same nesting with an approximate-zCDP measure, and δ > 0 at both levels. -/
def zInner : PureCore.Measurement IntegerDomain IntegerMetric (Queryable Leaf Int) :=
  makeAdaptiveComposition integerDomain integerMetric trivial
    (zcdpFixed [(1/2, 1/10)] (by norm_num)).toAccountant (1 : Nat)

def zOuter : PureCore.Measurement IntegerDomain IntegerMetric
    (Queryable (PureCore.Measurement IntegerDomain IntegerMetric (Queryable Leaf Int)) (Queryable Leaf Int)) :=
  makeAdaptiveComposition integerDomain integerMetric trivial
    (zcdpFixed [(1, 1/5), (1, 1/5)] (by norm_num)).toAccountant (1 : Nat)

/-- Two slots of (ρ, δ) = (1, 1/5) compose to (2, 1 - (4/5)²). -/
theorem nestedZCDPPrivacy (E : Env) :
    RosterLeafPrivacy (zOuter.toMeasurementProgram.world E) (input 0) (input 1)
      (.symmetric { zcdp := some ⟨2, 9/25⟩ }) := by
  refine zOuter.private' E (input 0) (input 1) (1 : Nat) _ adjacent ?_
  simp [zOuter, makeAdaptiveComposition, makeCompositionWith, compositionProgram, zcdpFixed,
    ZCDPAccountant.toAccountant, integerCovers, scalarMixtureTotal, productSlack]
  norm_num

#print axioms nestedZCDPPrivacy

/-! Transformations, chained into measurements as `make_chain_mt` does. -/

/-- A test fixture, not an OpenDP transformation: multiply an integer by
    `c`, with distances multiplied by `c`. -/
def scale (c : Nat) : PureCore.Transformation IntegerDomain IntegerMetric IntegerDomain IntegerMetric :=
  .ofPure (.ofPure integerDomain integerMetric integerDomain integerMetric
    (fun x => (c : Int) * x) (fun d => c * d) trivial trivial
    (fun _ _ => ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩)
    (fun (x y : Int) (d : Nat) _ _ h => by
      obtain ⟨h1, h2⟩ := (integer_close_iff _ _ x y d).mp h
      have hc : (0 : Int) ≤ c := Int.natCast_nonneg c
      have e1 := mul_le_mul_of_nonneg_left h1 hc
      have e2 := mul_le_mul_of_nonneg_left h2 hc
      refine (integer_close_iff _ _ ((c : Int) * x) ((c : Int) * y) (c * d)).mpr ⟨?_, ?_⟩ <;>
        push_cast <;> linarith))

/-- Laplace noise on twice the input. -/
def doubled : Leaf := noise.chain (scale 2) rfl rfl

/-- The stability map doubles the distance before the privacy map sees it. -/
theorem doubledPrivacy (E : Env) :
    RosterLeafPrivacy (doubled.toMeasurementProgram.world E) (input 0) (input 1)
      ((makeDiscreteLaplace integerDomain integerMetric 1 1 (by decide) (by decide)).map (2 : Nat)) :=
  doubled.private' E (input 0) (input 1) (1 : Nat) _ adjacent rfl

#print axioms doubledPrivacy

/-- The integers from 0 to 10. -/
def bounded : IntegerDomain := { bounds := { lower := some 0, upper := some 10 } }

/-- A host transformation into `bounded` with stability map the identity.
    The builder checks the sample reply against `bounded`. -/
def hostClampWith (sample : Int) :
    Option (PureCore.Transformation IntegerDomain IntegerMetric IntegerDomain IntegerMetric) :=
  PureCore.Transformation.foreign "clamp" integerDomain integerMetric trivial bounded integerMetric
    trivial (·.val) id bounded.memberDecidable some sample

example : (hostClampWith 0).isSome := by decide
/-- A sample outside the output domain is refused. -/
example : (hostClampWith 20).isNone := by decide

/-- The same transformation, with the membership of the sample proved. -/
def hostClamp : PureCore.Transformation IntegerDomain IntegerMetric IntegerDomain IntegerMetric :=
  .foreignChecked "clamp" integerDomain integerMetric trivial bounded integerMetric trivial (·.val) id
    bounded.memberDecidable some 0 (@of_decide_eq_true _ (bounded.memberDecidable 0) rfl)

/-- Laplace noise on `bounded`. -/
def boundedNoise : Leaf := .ofSampler (makeDiscreteLaplace bounded integerMetric 1 1 (by decide) (by decide))

/-- Chaining checks the spaces: `noise` is on all integers, not on `bounded`. -/
example : (makeChainMT boundedNoise hostClamp).isSome := by decide
example : (makeChainMT noise hostClamp).isNone := by decide

def hostChain : Leaf := boundedNoise.chain hostClamp rfl rfl

/-- A host transformation followed by a built-in release: the bound holds
    in every environment whose host components meet their claims. -/
theorem hostChainPrivacy (E : Env) :
    RosterLeafPrivacy (hostChain.toMeasurementProgram.world E) (input 0) (input 1)
      ((makeDiscreteLaplace bounded integerMetric 1 1 (by decide) (by decide)).map (1 : Nat)) :=
  hostChain.private' E (input 0) (input 1) (1 : Nat) _ adjacent rfl

#print axioms hostChainPrivacy

/-! Odometers and filters. -/

def odometer : Odometer IntegerDomain IntegerMetric Leaf Int :=
  makeFullyAdaptiveComposition integerDomain integerMetric trivial

/-- The queryable a filter over integer releases returns. -/
abbrev Filtered := OdometerQueryable Leaf Int (Metric.Distance IntegerMetric)

/-- The odometer stopped at ε = 2 for inputs at distance 1. -/
def filter : PureCore.Measurement IntegerDomain IntegerMetric Filtered :=
  makePrivacyFilter odometer (1 : Nat) (.approxDP 2 0)

theorem filterPrivacy (E : Env) :
    RosterLeafPrivacy (filter.toMeasurementProgram.world E) (input 0) (input 1)
      (PrivacyBudget.approxDP 2 0).toGuarantee :=
  filter.private' E (input 0) (input 1) (1 : Nat) _ adjacent (by
    simp [filter, makePrivacyFilter, filteredProgram, PrivacyBudget.valid, integerCovers])

#print axioms filterPrivacy

/-- An approximate-zCDP filter at (ρ, δ) = (1, 1/10). -/
def zFilter : PureCore.Measurement IntegerDomain IntegerMetric Filtered :=
  makePrivacyFilter odometer (1 : Nat) (.zCDP 1 (1/10))

theorem zFilterPrivacy (E : Env) :
    RosterLeafPrivacy (zFilter.toMeasurementProgram.world E) (input 0) (input 1)
      (.symmetric { zcdp := some ⟨1, 1/10⟩ }) :=
  zFilter.private' E (input 0) (input 1) (1 : Nat) _ adjacent (by
    simp [zFilter, makePrivacyFilter, filteredProgram, PrivacyBudget.valid, PrivacyBudget.toGuarantee,
      integerCovers]
    norm_num)

#print axioms zFilterPrivacy

/-- An approximate-RDP filter at order 2, (ε, δ) = (5/2, 1/10). -/
def rFilter : PureCore.Measurement IntegerDomain IntegerMetric Filtered :=
  makePrivacyFilter odometer (1 : Nat) (.renyiDP (Numerics.roundUp 2) (5/2) (1/10))

theorem rFilterPrivacy (E : Env) :
    RosterLeafPrivacy (rFilter.toMeasurementProgram.world E) (input 0) (input 1)
      (PrivacyBudget.renyiDP (Numerics.roundUp 2) (5/2) (1/10)).toGuarantee :=
  rFilter.private' E (input 0) (input 1) (1 : Nat) _ adjacent (by
    have hvalid : (PrivacyBudget.renyiDP (Numerics.roundUp 2) (5/2) (1/10)).valid = true := by
      decide +kernel
    simp [rFilter, makePrivacyFilter, filteredProgram, integerCovers]
    simpa using hvalid)

#print axioms rFilterPrivacy

/-- A filter is a measurement, so an adaptive compositor admits it as a
    child; its map is its budget. -/
def filterHost : PureCore.Measurement IntegerDomain IntegerMetric (Queryable (PureCore.Measurement IntegerDomain IntegerMetric Filtered) Filtered) :=
  makeAdaptiveComposition integerDomain integerMetric trivial
    (dpFixed [2, 2] (by simp)).toAccountant (1 : Nat)

theorem filterHostPrivacy (E : Env) :
    RosterLeafPrivacy (filterHost.toMeasurementProgram.world E) (input 0) (input 1)
      (.pureDP (Numerics.roundUp 4)) := by
  refine filterHost.private' E (input 0) (input 1) (1 : Nat) _ adjacent ?_
  simp [filterHost, makeAdaptiveComposition, makeCompositionWith, compositionProgram, dpFixed,
    DPAccountant.toAccountant, integerCovers]
  norm_num

#print axioms filterHostPrivacy

/-- The filter over the fully adaptive odometer at input 3, at ε = 2 for
    inputs at distance 1. -/
abbrev filtered : Filtered :=
  (compositionOdometerQueryable (TO := Int) integerDomain integerMetric (input 3) []).filter
    (1 : Nat) (.approxDP 2 0)

/-- Its initial loss is allowed. -/
theorem filterLossInitial : (PrivacyBudget.approxDP 2 0).allowsLoss (filtered.privacyLoss (1 : Nat)) := by
  decide +kernel

/-- So its first query, whatever it is and whatever it draws, never reaches
    a state whose loss at distance 1 the budget does not allow. -/
theorem filterLossBound (E : Env) (q : Leaf) (t : filtered.State × Option Int)
    (ht : (filtered.step filtered.state q).law E t ≠ 0) :
    (PrivacyBudget.approxDP 2 0).allowsLoss (filtered.loss t.1 (1 : Nat)) :=
  OdometerQueryable.filter_loss_allowed _ _ _ E filtered.state q filterLossInitial t ht

/-- A filter's queryable is observable on either side of a sum. -/
example : Observable (Filtered ⊕ Int) := inferInstance

#print axioms filterLossInitial
#print axioms filterLossBound

/-! Execution: run on a fixed pseudo-random tape. -/

private def bytes : List Sampling.Byte :=
  (List.range 4096).map fun i => ⟨(i * 167 + 13) % 256, Nat.mod_lt _ (by decide)⟩

private def tape : Compact.Cursor := Compact.cursor bytes

/-- Open the outer compositor, ask it for an inner compositor, ask that for
    two Laplace releases, then a third, which the inner budget refuses.
    Each queryable is a value: answering returns the next one. -/
def demo : Option (Int × Int × Bool) :=
  match (outer.invoke (input 3)).run tape with
  | none => none
  | some (q, c) =>
  match (Queryable.eval q _root_.inner).run c with
  | some ((_, some child), c) =>
    match (Queryable.eval child noise).run c with
    | some ((child, some a), c) =>
      match (Queryable.eval child noise).run c with
      | some ((child, some b), c) =>
        match (Queryable.eval child noise).run c with
        | some ((_, refused), _) => some (a, b, refused.isNone)
        | none => none
      | _ => none
    | _ => none
  | _ => none

/-- The filter admits two releases of ε = 1 and refuses a third. -/
def filterDemo : Option Bool :=
  match (filter.invoke (input 3)).run tape with
  | none => none
  | some (q, c) =>
  match (q.invoke noise).run c with
  | some ((q, some _), c) =>
    match (q.invoke noise).run c with
    | some ((q, some _), c) =>
      match (q.invoke noise).run c with
      | some ((_, refused), _) => some refused.isNone
      | none => none
    | _ => none
  | _ => none

/-- The odometer admits three releases and reports a pure-DP loss of 3 at
    distance 1. -/
def odometerDemo : Option (Option Rat) :=
  match (odometer.invoke (input 3)).run tape with
  | none => none
  | some (q, c) =>
  match (q.invoke noise).run c with
  | some ((q, some _), c) =>
    match (q.invoke noise).run c with
    | some ((q, some _), c) =>
      match (q.invoke noise).run c with
      | some ((q, some _), _) => some ((q.privacyLoss (1 : Nat)).bind PrivacyGuarantee.finitePureCost)
      | _ => none
    | _ => none
  | _ => none

/-- zCDP loss: ρ adds and δ composes as 1 - Π (1 - δᵢ). -/
example : zcdpLoss [fun (_ : Nat) => some (.symmetric { zcdp := some ⟨1/2, 1/10⟩ }),
    fun _ => some (.symmetric { zcdp := some ⟨1/4, 1/5⟩ })] 1 = some (3/4, 7/25) := by
  simp [zcdpLoss, zcdpStep, PrivacyGuarantee.approxZCDPScalarCost, PrivacyGuarantee.approxZCDPCost,
    productSlack, PrivacyGuarantee.withPureZCDP, PrivacyGuarantee.symmetric, DirectionalGuarantee.pureBound]
  norm_num

#eval do
  unless filterDemo == some true do throw <| IO.userError s!"filter: {repr filterDemo}"
  unless odometerDemo == some (some 3) do throw <| IO.userError s!"odometer: {repr odometerDemo}"
  match demo with
  | some (a, b, true) => IO.println s!"PURE_CORE_OK {a} {b}"
  | other => throw <| IO.userError s!"unexpected: {repr other}"
