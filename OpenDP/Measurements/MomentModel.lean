module

public import OpenDP.Transformations.MomentTerm

@[expose] public section

/-!
# Models and their requirements

MOMENT_MODEL_DESIGN.md, "Model layer and staged solvers", stage 5 step 1.

A model is a list of named equations on one table. Every feature is a field
of the equation; there is no kind switch. Each feature contributes terms:

* least squares, multiple responses, offset, instruments, scaler and PCA: the
  pooled Gram of the equation's endpoints (`MomentEquation.gram`);
* weight: the weight as a factor of every product, and as the mass of
  normalized terms;
* lags: the same terms on complete windows of the equation's series;
* absorbed and between blocks: per-key normalized products of the endpoints;
* random blocks: per-key products of the blocks' terms with the endpoints (T)
  and with each other (D), with the residual as one more component;
* lag-one residual covariance: one more component, the products of each row
  with the row one step before it in its series;
* levels: the Gram again with each listed key's indicator as a factor.

The model's requirements are the union of its equations' terms; the
compiler receives them as one list.

* `MomentEquation.gram_value`: a pooled Gram term is the sum, over the
  sample's units, of the weight times the two endpoints.
* `MomentEquation.absorbed_grand`: the grand-mean term several absorbed
  blocks add back is the product of the weighted sums over the mass.
* `MomentEquation.adjacent_value`: the lag-one pairing reads each complete
  window's unit against the row one step before it.
* `MomentEquation.level_reference`: the reference level's moments are the
  pooled moments less the listed levels'.
-/

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-- A design term: a product of table coordinates, each read at a lag. The
    empty product is the intercept. -/
abbrev MomentModelTerm := List MomentFactor

/-- What a block does with its key's groups: random effects (variance
    components), absorbed (the within estimator), or between (the fixed
    effects fitted on group means, weighted by group size). -/
inductive MomentBlockKind
  | random
  | absorbed
  | between
  deriving DecidableEq, Repr

/-- A grouping block on key lanes (a tuple of lanes nests). A random block
    has `terms` as its random effects (`[[]]`: a random intercept). -/
structure MomentModelBlock where
  keys : List Nat
  terms : List MomentModelTerm := [[]]
  kind : MomentBlockKind := .random
  deriving DecidableEq, Repr

inductive MomentPenalty
  | none
  | ridge (alpha : Rat)
  | matrix (m : List (List Rat))
  | lasso (alpha : Rat)
  | elasticNet (alpha l1Ratio : Rat)
  /-- The adaptive lasso: coefficient j's l1 weight is `alpha` times its factor. -/
  | adaptive (alpha : Rat) (factors : List Rat)
  /-- A Gaussian prior on the coefficients: independent normals with these
      means and standard deviations (one each, or one for all), a flat prior
      on the intercept, and the residual standard deviation `sigma` (estimated
      from the release when absent). -/
  | prior (mean sd : List Rat) (sigma : Option Rat)
  deriving DecidableEq, Repr

/-- A column measured with independent Gaussian error (`me(x, sd)`): at a
    row the error's standard deviation is `scale` times the monomial `sd` (a
    column, or `[]` for the constant `scale`), read at the row of `x`. -/
structure MomentError where
  column : Nat
  sd : MomentModelTerm
  scale : Rat
  deriving DecidableEq, Repr

/-- (j − 1)!! for even j: E[u^j] / sd^j of a centered normal. -/
def momentNormalMoment (j : Nat) : Rat :=
  ((List.range (j / 2)).map fun i => ((2 * i + 1 : Nat) : Rat)).prod

/-- One step of the measurement-error expansion of an observed monomial: with
    x_obs = x + u, E[x_obs^k r] = Σ_{j even} C(k, j) (j − 1)!! E[x^(k−j) sd^j r]
    for every error column (and lag) read at least twice. The terms with some
    j > 0, each with its coefficient. -/
def momentErrorTerms (errs : List MomentError) (m : MomentModelTerm) : List (Rat × MomentModelTerm) :=
  let groups := errs.flatMap fun er =>
    let offsets := ((m.filter (·.field == er.column)).map (·.offset)).dedup
    offsets.filterMap fun o =>
      let f : MomentFactor := ⟨er.column,o⟩
      let k := m.count f
      if k < 2 then none else some (f,er.sd.map (fun g => (⟨g.field,g.offset + o⟩ : MomentFactor)),er.scale,k)
  let picks := groups.foldl (init := [((1 : Rat),([] : List (MomentFactor × MomentModelTerm × Nat)))])
    fun acc (f,sd,sc,k) => acc.flatMap fun (c,ps) => (List.range (k / 2 + 1)).map fun h =>
      let j := 2 * h
      (c * (k.choose j : Rat) * momentNormalMoment j * sc ^ j,ps ++ [(f,sd,j)])
  (picks.drop 1).map fun (c,ps) =>
    (c,ps.foldl (fun m (f,sd,j) => (List.replicate j sd).flatten ++ (List.range j).foldl (fun m _ => m.erase f) m) m)

/-- The latent moment of a monomial from observed ones (`obs`): the observed
    moment less its error terms' latent moments. Each step lowers the degree
    in the error columns; `fuel` bounds the depth. -/
def momentLatent? (errs : List MomentError) (obs : MomentModelTerm → Option Rat) :
    Nat → MomentModelTerm → Option Rat
  | 0, m => obs m
  | fuel+1, m => do
    let mut t ← obs m
    for (c,m') in momentErrorTerms errs m do
      t := t - c * (← momentLatent? errs obs fuel m')
    return t

/-- The observed monomials `momentLatent?` reads, the monomial first. -/
def momentLatentMonomials (errs : List MomentError) : Nat → MomentModelTerm → List MomentModelTerm
  | 0, m => [m]
  | fuel+1, m => m :: (momentErrorTerms errs m).flatMap fun (_,m') => momentLatentMonomials errs fuel m'

/-- One equation. Coordinates index the table's fields after the row map
    (factor indicators and clip fields included). -/
structure MomentEquation where
  responses : List Nat
  terms : List MomentModelTerm
  intercept : Bool := true
  weight : Option Nat := none
  offset : Option Nat := none
  /-- Endogenous columns and their excluded instruments, each possibly lagged. -/
  endogenous : List MomentFactor := []
  instruments : List MomentFactor := []
  blocks : List MomentModelBlock := []
  /-- Series key lanes and time lane: the equation's sample is the complete
      windows over the lags its terms use. Raw rows when absent. -/
  series : Option (List Nat × Nat) := none
  /-- Also read products of two responses (residual variance, R²). -/
  responseGram : Bool := false
  /-- Read only squares and sums, not cross products (the scaler). -/
  diagonal : Bool := false
  /-- Series key lanes and time lane of the lag-one residual covariance:
      adds a component pairing each row with the row one step before it. -/
  residualLag : Option (List Nat × Nat) := none
  /-- Levels for hierarchical estimates: per level, the indicator
      coordinates of its listed keys (a factor's non-reference indicators).
      The equation's Gram is also read within each listed key; the reference
      key's is the pooled Gram less theirs. -/
  levels : List (List Nat) := []
  penalty : MomentPenalty := .none
  /-- A quadratic penalty `β′Sβ` on the terms' coefficients (rows and columns
      in term order; empty for none), added to the penalty's own quadratic
      part: the difference penalties of `s()` terms. -/
  smoothing : List (List Rat) := []
  /-- Columns measured with error (`me()`): pooled products are corrected to
      the latent columns' (`momentLatent?`). -/
  errors : List MomentError := []
  /-- `sigma ~ g`: a factor's non-reference indicator coordinates. The
      residual variance is one per level, and the coefficients are the
      feasible GLS under those variances. -/
  sigmaBy : List Nat := []
  /-- Put the penalty (ridge, matrix, lasso, elastic net or prior) on the
      coefficients of the standardized terms, each scaled by its standard
      deviation from the release; the fit stays in raw units. -/
  standardize : Bool := false
  /-- Gain on the equation's fixed-effect statistics. -/
  priority : Option Rat := none
  deriving DecidableEq, Repr

/-- A covariance component of a random-effects equation: products of unit
    pairs in the same key group, each pair weighted by the listed products of
    block terms; or the lag-one residual covariance, pairing each row with the
    row one step before it in its series. -/
inductive MomentComponent
  | group (g : MomentTermGroup) (entries : List (Rat × MomentModelTerm × MomentModelTerm))
  | lag (series : List Nat) (time : Nat)
  deriving DecidableEq, Repr

/-- A term read one step further back. -/
def momentShift (m : MomentModelTerm) : MomentModelTerm := m.map fun f => {f with offset := f.offset + 1}

structure MomentModel where
  equations : List (String × MomentEquation)
  deriving Repr

namespace MomentEquation

variable (e : MomentEquation)

def lags : List Nat :=
  let factors := (e.terms ++ e.blocks.flatMap (·.terms)).flatten ++ e.endogenous ++ e.instruments
  ((factors.map (·.offset)).filter (· != 0)).dedup.mergeSort

def sample : MomentTermSample :=
  match e.series with
  | some (S,τ) => .windows S τ e.lags
  | none => .rows

def weightFactor : MomentModelTerm := e.weight.toList.map (⟨·,0⟩)

def features : List MomentModelTerm :=
  (if e.intercept then [[]] else []) ++ e.terms ++
    e.instruments.map (fun c => [c]) ++ e.endogenous.map (fun c => [c])

def outcomes : List MomentModelTerm := (e.responses ++ e.offset.toList).map (fun c => [⟨c,0⟩])

def endpoints : List MomentModelTerm := e.features ++ e.outcomes

/-- The endpoint pairs whose products the equation reads. -/
def pairs : List (MomentModelTerm × MomentModelTerm) :=
  let f := e.features.length
  let E := e.endpoints
  (List.range E.length).flatMap fun i => (List.range E.length).filterMap fun j =>
    if j < i then none
    else if f ≤ i && !e.responseGram then none
    else if e.diagonal && i != j && !(e.intercept && i == 0) then none
    else some (E[i]!,E[j]!)

/-- The pooled moment of a monomial over the sample's units. -/
def pooled (m : MomentModelTerm) : MomentStatTerm :=
  {sample := e.sample, outer := .singleton, inner := .all, left := e.weightFactor ++ m, right := []}

/-- The observed monomials behind a pooled product: itself, and with columns
    measured with error, the monomials of its correction. -/
def observed (m : MomentModelTerm) : List MomentModelTerm :=
  if e.errors.isEmpty then [m] else (momentLatentMonomials e.errors (m.length + 1) m).dedup

def gram : List MomentStatRequest := e.pairs.flatMap fun (a,b) => (e.observed (a ++ b)).map fun m => [e.pooled m]

/-- `sigma ~ g`: the Gram within each non-reference level. -/
def sigmaGram : List MomentStatRequest :=
  if e.sigmaBy.isEmpty then [] else [[e.pooled []]] ++ e.sigmaBy.map (fun c => [e.pooled [⟨c,0⟩]]) ++
    e.sigmaBy.flatMap fun c => e.pairs.flatMap fun (a,b) => (e.observed (a ++ b)).map fun m => [e.pooled (⟨c,0⟩ :: m)]

/-- The per-key normalized product of two endpoints, for an absorbed block. -/
def absorbed (keys : List Nat) (a b : MomentModelTerm) : MomentStatRequest :=
  [{ sample := e.sample, outer := .keys keys, inner := .all, left := e.weightFactor ++ a
     right := e.weightFactor ++ b, mass := {sample := e.sample, weight := e.weight} }]

/-- Per-key normalized products of the endpoints, for an absorbed block. -/
def absorbedTerms (keys : List Nat) : List MomentStatRequest :=
  e.pairs.map fun (a,b) => e.absorbed keys a b

/-- The random components: per block, the symmetric products of each pair of
    its terms; then the residual; then, with `residualLag`, the lag-one
    residual covariance. -/
def components : List MomentComponent :=
  let random := e.blocks.filter (·.kind == .random)
  if random.isEmpty && e.residualLag.isNone then [] else
  (random.flatMap fun b =>
    let zs := b.terms
    (List.range zs.length).flatMap fun i => (List.range zs.length).filterMap fun j =>
      if j < i then none else
      some (.group (MomentTermGroup.keys b.keys) (if i == j then [((1 : Rat),zs[i]!,zs[j]!)] else [((1 : Rat),zs[i]!,zs[j]!),((1 : Rat),zs[j]!,zs[i]!)]))) ++
  [.group .singleton [((1 : Rat),([] : MomentModelTerm),([] : MomentModelTerm))]] ++
  (e.residualLag.map fun (S,τ) => MomentComponent.lag S τ).toList

/-- A product of `l` and `r` normalized by the mass of `outer`'s group, on
    `sample`. On a key grouping each endpoint carries the weight and the
    mass is the group's weighted mass. A unit alone is its own group, and
    `w·l·w·r/w = w·l·r`, so there the weight appears once and the mass counts
    units: the same value, in the form whose bound is certified. -/
def normalized (sample : MomentTermSample) (outer inner : MomentTermGroup) (l r : MomentModelTerm)
    (q : Rat) : MomentStatTerm :=
  match outer with
  | .singleton =>
    { sample, outer, inner, left := e.weightFactor ++ l, right := r
      mass := {sample := e.sample}, coefficient := q }
  | .keys _ =>
    { sample, outer, inner, left := e.weightFactor ++ l, right := e.weightFactor ++ r
      mass := {sample := e.sample, weight := e.weight}, coefficient := q }

/-- The pair of a unit with the row one step before it, on windows of
    `series` whose earlier row agrees on `agree`, normalized by `outer`'s
    raw-row mass: `l` read at the unit, `r` one step back (each with the
    weight, as `normalized` places it). -/
def adjacent (series : List Nat) (τ : Nat) (outer : MomentTermGroup) (l r : MomentModelTerm)
    (q : Rat) (agree : List Nat := []) : MomentStatTerm :=
  let r := momentShift r
  let w := match outer with
    | .singleton => []
    | .keys _ => momentShift e.weightFactor
  { sample := .windows series τ ((1 :: (l ++ r).map (·.offset)).filter (· != 0)).dedup.mergeSort agree
    outer, inner := .singleton, left := e.weightFactor ++ l, right := w ++ r
    mass := (e.normalized e.sample outer .singleton [] [] 1).mass, coefficient := q }

/-- A component's product with a pair of endpoints. -/
def tRequest (c : MomentComponent) (l r : MomentModelTerm) : MomentStatRequest :=
  match c with
  | .group g k => k.map fun (q,u,v) => e.normalized e.sample g .all (u ++ l) (v ++ r) q
  | .lag S τ => [e.adjacent S τ .singleton l r 1, e.adjacent S τ .singleton r l 1]

/-- The product of two components. The lag component pairs a unit with the row
    one step before it; no unit is adjacent to itself. A key group's product
    with it is read on the same windows, with the earlier row required to
    agree on the group's keys. -/
def dRequest : MomentComponent → MomentComponent → MomentStatRequest
  | .group g a, .group h b =>
    a.flatMap fun (q,u,v) => b.map fun (s,x,y) => e.normalized e.sample g h (u ++ y) (v ++ x) (q*s)
  | .group .singleton _, .lag _ _ => []
  | .lag _ _, .group .singleton _ => []
  | .group (.keys ks) a, .lag S τ =>
    a.flatMap fun (q,u,v) =>
      [e.adjacent S τ (.keys ks) u v q ks, e.adjacent S τ (.keys ks) v u q ks]
  | .lag S τ, .group (.keys ks) b =>
    b.flatMap fun (s,x,y) =>
      [e.adjacent S τ .singleton y x s ks, e.adjacent S τ .singleton x y s ks]
  | .lag S τ, .lag _ _ => [e.adjacent S τ .singleton [] [] 2]

/-- T: each component with each pair of endpoints. -/
def randomT : List MomentStatRequest :=
  let E := e.endpoints
  e.components.flatMap fun c =>
    (List.range E.length).flatMap fun i => (List.range E.length).filterMap fun j =>
      if j < i then none else some (e.tRequest c E[i]! E[j]!)

/-- D: each ordered pair of components. -/
def randomD : List MomentStatRequest :=
  e.components.flatMap fun a => e.components.map fun b => e.dRequest a b

/-- The equation fitted within one level key: no blocks, no residual
    covariance, and without the terms that are the level's own indicators
    (constant within a key). -/
def atLevel (cs : List Nat) : MomentEquation :=
  { e with blocks := [], residualLag := none, levels := []
           terms := e.terms.filter fun t => !(t.all fun f => cs.contains f.field && f.offset == 0) }

/-- **Levels.** For each listed key, the level equation's Gram with the key's
    indicator as one more factor. -/
def levelGram : List MomentStatRequest :=
  e.levels.flatMap fun cs => let f := e.atLevel cs
    cs.flatMap fun c => f.pairs.flatMap fun (a,b) => (f.observed (a ++ b)).map fun m => [f.pooled (⟨c,0⟩ :: m)]

/-- Everything the equation reads. -/
def requests : List MomentStatRequest :=
  let absorbed := e.blocks.filter (·.kind == .absorbed)
  e.gram ++ (e.blocks.filter (·.kind != .random)).flatMap (fun b => e.absorbedTerms b.keys) ++
    (if absorbed.length > 1 then e.absorbedTerms [] else []) ++ e.randomT ++ e.randomD ++ e.levelGram ++
    e.sigmaGram

/-- The equation's fixed-effect statistics, which its priority applies to:
    the Gram without products of two outcomes. -/
def prioritized : List MomentStatRequest :=
  let f := e.features.length
  let E := e.endpoints
  ((List.range E.length).flatMap fun i => (List.range E.length).filterMap fun j =>
    if j < i || f ≤ i then none else some (E[i]!,E[j]!)).map fun (a,b) => [e.pooled (a ++ b)]

/-- **The Gram feature.** A pooled term is the sum over the sample's units of
    the weight times the product of its two endpoints. -/
theorem gram_value {n : Nat} (d : MomentTermData n) (m : MomentModelTerm) :
    MomentStatRequest.value [e.pooled m] d = momentTermRow d e.sample (e.weightFactor ++ m) := by
  simp only [MomentStatRequest.value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    pooled,MomentStatTerm.value,one_mul]
  rw [momentTermValue_outerSingleton d _ _ _ _ _ rfl (Or.inl rfl),List.append_nil]

/-- The mass weight of a unit is its weight factor. -/
theorem weightAt_eq {n : Nat} (d : MomentTermData n) (j : Fin n) :
    MomentTermMass.weightAt {sample := e.sample, weight := e.weight} d j = e.sample.product d j e.weightFactor := by
  unfold MomentTermMass.weightAt weightFactor
  cases e.weight <;> simp [MomentTermSample.product, MomentTermSample.lag?]

/-- **Several absorbed blocks.** The grand-mean term (the absorbed product on
    no keys) is the product of the two weighted sums over the weighted mass. -/
theorem absorbed_grand {n : Nat} (d : MomentTermData n) (a b : MomentModelTerm) :
    MomentStatRequest.value (e.absorbed [] a b) d =
      momentTermRow d e.sample (e.weightFactor ++ a) * momentTermRow d e.sample (e.weightFactor ++ b) /
        momentTermRow d e.sample e.weightFactor := by
  simp only [absorbed, MomentStatRequest.value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, MomentStatTerm.value, one_mul]
  have hm : ∀ i, MomentTermMass.at {sample := e.sample, weight := e.weight} d (.keys []) i =
      momentTermRow d e.sample e.weightFactor := by
    intro i
    unfold MomentTermMass.at momentTermRow
    apply Finset.sum_congr rfl
    intro j _
    simp [MomentTermGroup.at, weightAt_eq]
  unfold momentTermValue
  simp only [hm, MomentTermGroup.at, List.map_nil, and_true]
  generalize momentTermRow d e.sample e.weightFactor = M
  unfold momentTermRow
  rw [Finset.sum_mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : e.sample.unit d i = true <;> by_cases hj : e.sample.unit d j = true <;> simp [hi, hj, mul_div_assoc]

/-- **Lag-one residual.** An unnormalized adjacent pair term sums, over the
    complete windows of its series, the weight and `l` at the unit times `r`
    one step back. -/
theorem adjacent_value {n : Nat} (d : MomentTermData n) (S : List Nat) (τ : Nat) (l r : MomentModelTerm) (q : Rat)
    (hs : e.sample = .rows) :
    (e.adjacent S τ .singleton l r q).value d =
      momentTermRow d (e.adjacent S τ .singleton l r q).sample (e.weightFactor ++ l ++ momentShift r) := by
  unfold MomentStatTerm.value
  exact momentTermValue_outerSingleton d _ _ _ _ _ (by simp [adjacent, normalized])
    (Or.inl (by simp [adjacent, normalized, hs]))

/-- The indicator of coordinate `c` at unit `i`, read at the unit itself. -/
def indicatorAt {n : Nat} (s : MomentTermSample) (d : MomentTermData n) (i : Fin n) (c : Nat) : Rat :=
  ((s.lag? d i 0).map (d.values · c)).getD 0

theorem product_indicator {n : Nat} (s : MomentTermSample) (d : MomentTermData n) (i : Fin n)
    (w m : List MomentFactor) (c : Nat) :
    s.product d i (w ++ ⟨c,0⟩ :: m) = indicatorAt s d i c * s.product d i (w ++ m) := by
  simp only [MomentTermSample.product, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    indicatorAt]
  ring

/-- **Levels.** A listed key's moment is the pooled moment with its
    indicator as a factor (`gram_value`); the reference key's, the pooled
    moment less every listed key's, sums the units outside the listed keys. -/
theorem level_reference {n : Nat} (d : MomentTermData n) (cs : List Nat) (m : MomentModelTerm) :
    momentTermRow d e.sample (e.weightFactor ++ m) -
        (cs.map fun c => momentTermRow d e.sample (e.weightFactor ++ ⟨c,0⟩ :: m)).sum =
      ∑ i, if e.sample.unit d i = true then
        (1 - (cs.map (indicatorAt e.sample d i)).sum) * e.sample.product d i (e.weightFactor ++ m) else 0 := by
  induction cs with
  | nil => simp [momentTermRow]
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h : momentTermRow d e.sample (e.weightFactor ++ ⟨c,0⟩ :: m) =
        ∑ i, if e.sample.unit d i = true then
          indicatorAt e.sample d i c * e.sample.product d i (e.weightFactor ++ m) else 0 := by
      unfold momentTermRow
      apply Finset.sum_congr rfl
      intro i _
      rw [product_indicator]
    rw [show ∀ a b r : Rat, a - (b + r) = (a - r) - b by intros; ring, ih, h, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> ring

/-- **Penalties.** A penalty reads no statistics: the requirements do not
    depend on it. -/
theorem requests_penalty (p : MomentPenalty) : {e with penalty := p}.requests = e.requests := rfl

end MomentEquation

/-- The model's requirements: every equation's terms, duplicates removed. -/
def MomentModel.requests (M : MomentModel) : List MomentStatRequest :=
  (M.equations.flatMap fun (_,e) => e.requests).dedup

end OpenDP
