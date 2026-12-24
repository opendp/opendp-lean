module

public import OpenDP.Measurements.MomentModel

@[expose] public section

/-!
# The formula parser

MOMENT_MODEL_DESIGN.md, "Formula grammar", stage 5 step 4. One grammar,
parsed in Lean, from a formula and a schema of names to a `MomentEquation`:

```
y ~ x + factor(site) + lag(x, 1)            fixed terms, factors, lags
  + x:z + x*z                                products; a*b is a + b + a:b
  + iv(d, z1 + z2)                           endogenous d, excluded instruments
  + offset(o)                                offset
  + (1 + x | id) + (1 | site) + (1 | a:b)    random blocks; crossed; nested key
  + absorb(id)                               within estimator
  + between(id)                              between estimator (group means)
  + 0, - 1                                   no intercept
y1 + y2 ~ ...                                several responses
```

Precedence, loosest first: `|`, then `+` and `-`, then `*`, then `:`.
Equation-level options (weight, penalty, series, the lag-one residual,
levels, priority) are data beside the formula. Errors are syntax and name errors
only: a combination of features is never refused here.
-/

namespace OpenDP

set_option warningAsError true

inductive MomentFormulaToken
  | name (s : String)
  | num (n : Nat)
  | sym (c : Char)
  deriving DecidableEq, Repr, Inhabited

def momentFormulaTokens? (s : String) : Except String (List MomentFormulaToken) := do
  let rec go (cs : List Char) (acc : List MomentFormulaToken) (fuel : Nat) :
      Except String (List MomentFormulaToken) :=
    match fuel, cs with
    | 0, _ => .error "formula too long"
    | _, [] => .ok acc.reverse
    | fuel+1, c :: rest =>
      if c.isWhitespace then go rest acc fuel
      else if "~+-*:|(),".contains c then go rest (.sym c :: acc) fuel
      else if c.isDigit then
        let ds := (c :: rest).takeWhile Char.isDigit
        go ((c :: rest).drop ds.length) (.num (String.ofList ds).toNat! :: acc) fuel
      else if c.isAlpha || c == '_' || c == '.' then
        let ok (c : Char) := c.isAlphanum || c == '_' || c == '.'
        let ds := (c :: rest).takeWhile ok
        go ((c :: rest).drop ds.length) (.name (String.ofList ds) :: acc) fuel
      else .error s!"unexpected character '{c}'"
  go s.toList [] (s.length + 1)

/-- A parsed formula expression. -/
inductive MomentFormulaExpr
  | num (n : Nat)
  | name (s : String)
  | call (f : String) (args : List MomentFormulaExpr)
  | bin (op : Char) (a b : MomentFormulaExpr)
  | group (items : List MomentFormulaExpr)
  deriving Repr, Inhabited

namespace MomentFormulaExpr

abbrev Parser := List MomentFormulaToken → Except String (MomentFormulaExpr × List MomentFormulaToken)

mutual
  partial def bar : Parser := fun ts => do
    let (a,ts) ← sum ts
    match ts with
    | .sym '|' :: ts => let (b,ts) ← sum ts; return (.bin '|' a b,ts)
    | _ => return (a,ts)
  partial def sum : Parser := fun ts => do
    let (a,ts) ← star ts
    sumRest a ts
  partial def sumRest (a : MomentFormulaExpr) : Parser := fun ts =>
    match ts with
    | .sym '+' :: ts => do let (b,ts) ← star ts; sumRest (.bin '+' a b) ts
    | .sym '-' :: ts => do let (b,ts) ← star ts; sumRest (.bin '-' a b) ts
    | _ => .ok (a,ts)
  partial def star : Parser := fun ts => do
    let (a,ts) ← colon ts
    starRest a ts
  partial def starRest (a : MomentFormulaExpr) : Parser := fun ts =>
    match ts with
    | .sym '*' :: ts => do let (b,ts) ← colon ts; starRest (.bin '*' a b) ts
    | _ => .ok (a,ts)
  partial def colon : Parser := fun ts => do
    let (a,ts) ← atom ts
    colonRest a ts
  partial def colonRest (a : MomentFormulaExpr) : Parser := fun ts =>
    match ts with
    | .sym ':' :: ts => do let (b,ts) ← atom ts; colonRest (.bin ':' a b) ts
    | _ => .ok (a,ts)
  partial def items (acc : List MomentFormulaExpr) : List MomentFormulaToken →
      Except String (List MomentFormulaExpr × List MomentFormulaToken) := fun ts => do
    let (a,ts) ← bar ts
    match ts with
    | .sym ',' :: ts => items (acc ++ [a]) ts
    | .sym ')' :: ts => return (acc ++ [a],ts)
    | _ => .error "expected ',' or ')'"
  partial def atom : Parser := fun ts =>
    match ts with
    | .num n :: ts => .ok (.num n,ts)
    | .name f :: .sym '(' :: ts => do let (xs,ts) ← items [] ts; return (.call f xs,ts)
    | .name s :: ts => .ok (.name s,ts)
    | .sym '(' :: ts => do let (xs,ts) ← items [] ts; return (.group xs,ts)
    | t :: _ => .error s!"unexpected {repr t}"
    | [] => .error "unexpected end of formula"
end

end MomentFormulaExpr

/-- The names a formula may use: numeric coordinates, key lanes, and for each
    factor column the coordinates of its non-reference level indicators, in
    level order (as the row map appends them). -/
structure MomentFormulaSchema where
  fields : List String
  keys : List String
  factors : List (String × List Nat) := []
  /-- Each factor's indicator coordinates for every level, reference included
      (full coding, used where a factor's margin is absent). -/
  full : List (String × List Nat) := []
  /-- A label per indicator coordinate, such as `factor(g)[B]`. -/
  labels : List (Nat × String) := []
  deriving Repr

/-- Equation-level options, beside the formula. -/
structure MomentFormulaOptions where
  weight : Option String := none
  penalty : MomentPenalty := .none
  /-- Series key names and time name: the equation's sample is the complete
      windows of each series over the lags its terms use (with no lag, the
      rows unique at their time), unless `rows` or `residualLag`. -/
  series : Option (List String × String) := none
  /-- Raw rows as the sample even with a series (`sample="rows"`). -/
  rows : Bool := false
  /-- The lag-one residual covariance, on `series`. -/
  residualLag : Bool := false
  responseGram : Bool := false
  standardize : Bool := false
  priority : Option Rat := none
  /-- Factor names whose keys the equation is also fitted within. -/
  levels : List String := []
  deriving Repr

namespace MomentFormulaSchema

variable (σ : MomentFormulaSchema)

def field? (s : String) : Except String Nat :=
  if (σ.factors.lookup s).isSome then .error s!"'{s}' is a factor column: use factor({s})" else
  match σ.fields.idxOf? s with
  | some i => .ok i
  | none => .error s!"unknown numeric column '{s}'"

def key? (s : String) : Except String Nat :=
  match σ.keys.idxOf? s with
  | some i => .ok i
  | none => .error s!"unknown key column '{s}'"

/-- A numeric column, possibly lagged. -/
def numeric? : MomentFormulaExpr → Except String MomentFactor
  | .name s => do return ⟨← σ.field? s,0⟩
  | .call "lag" [.name s, .num k] => do
    if k == 0 then .error "lag horizon must be positive" else return ⟨← σ.field? s,k⟩
  | _ => .error "expected a numeric column or lag(column, positive integer)"

/-- One component of a symbolic term: a numeric column (possibly lagged) or
    a factor (possibly lagged), before factors expand into indicators. -/
inductive MomentFormulaComp
  | numeric (f : MomentFactor)
  | factor (name : String) (lag : Nat)
  deriving DecidableEq, Repr

abbrev MomentFormulaTerm := List MomentFormulaComp

/-- The symbolic terms of a product: a column, a factor, or `a:b`. -/
def product? : MomentFormulaExpr → Except String (List MomentFormulaTerm)
  | .bin ':' a b => do
    let xs ← product? a
    let ys ← product? b
    return xs.flatMap fun x => ys.map (x ++ ·)
  | .group [e] => product? e
  | .call "factor" [c] => do
    let (s,k) ← match c with
      | .name s => pure (s,0)
      | .call "lag" [.name s, .num k] => pure (s,k)
      | _ => .error "expected factor(column) or factor(lag(column, k))"
    if (σ.factors.lookup s).isNone then .error s!"unknown factor column '{s}'" else
    return [[.factor s k]]
  | e => do return [[.numeric (← σ.numeric? e)]]

/-- `a*b` is `a + b + a:b`. -/
def star? : MomentFormulaExpr → Except String (List MomentFormulaTerm)
  | .bin '*' a b => do
    let xs ← star? a
    let ys ← star? b
    return xs ++ ys ++ xs.flatMap fun x => ys.map (x ++ ·)
  | .group [e] => star? e
  | e => σ.product? e

/-- Expand symbolic terms into indicator products. A factor in a term uses
    contrasts (its non-reference levels) when the term without it (its
    margin; the intercept for a factor alone) is in the model, and every
    level otherwise, as R codes factors. -/
def expand (intercept : Bool) (terms0 : List MomentFormulaTerm) : List MomentModelTerm :=
  -- a term named twice (`x + x`, `a*b + a`) is one term, as in R
  let terms := terms0.foldl (fun acc t =>
    if acc.any (fun u => u.length == t.length && t.all (u.contains ·)) then acc else acc ++ [t]) []
  let present (m : MomentFormulaTerm) : Bool :=
    if m.isEmpty then intercept else terms.any fun t => t.length == m.length && m.all (t.contains ·)
  terms.flatMap fun t =>
    let options := t.map fun c => match c with
      | .numeric f => [[f]]
      | .factor s k =>
        let margin := t.erase c
        let contrasts := (σ.factors.lookup s).getD []
        let cs := if present margin then contrasts else (σ.full.lookup s).getD contrasts
        cs.map fun i => [(⟨i,k⟩ : MomentFactor)]
    options.foldl (fun acc xs => acc.flatMap fun a => xs.map (a ++ ·)) [[]]

/-- Key columns of a grouping: `a` or `a:b`. -/
def keys? : MomentFormulaExpr → Except String (List Nat)
  | .name s => do return [← σ.key? s]
  | .bin ':' a b => do return (← keys? a) ++ (← keys? b)
  | _ => .error "expected key columns a or a:b"

def responses? : MomentFormulaExpr → Except String (List Nat)
  | .name s => do return [← σ.field? s]
  | .bin '+' a b => do return (← responses? a) ++ (← responses? b)
  | .group xs => do return (← xs.mapM responses?).flatten
  | _ => .error "responses must be numeric columns"

def numerics? : MomentFormulaExpr → Except String (List Nat)
  | .bin '+' a b => do return (← numerics? a) ++ (← numerics? b)
  | .name s => do return [← σ.field? s]
  | _ => .error "expected numeric columns a + b"

/-- Columns, possibly lagged: `a + lag(b, 1)`. -/
def lagged? : MomentFormulaExpr → Except String (List MomentFactor)
  | .bin '+' a b => do return (← lagged? a) ++ (← lagged? b)
  | .group [e] => lagged? e
  | e => do return [← σ.numeric? e]

/-- What the right-hand side declares, in order of appearance. -/
structure Parts where
  terms : List MomentFormulaTerm := []
  intercept : Bool := true
  offset : Option Nat := none
  endogenous : List MomentFactor := []
  instruments : List MomentFactor := []
  blocks : List MomentModelBlock := []

/-- A random block's design: 0, 1, -1 and terms; the intercept comes first. -/
partial def blockDesign? (e : MomentFormulaExpr) (acc : Bool × List MomentFormulaTerm) :
    Except String (Bool × List MomentFormulaTerm) :=
  match e with
  | .num 0 => .ok (false,acc.2)
  | .num 1 => .ok (true,acc.2)
  | .bin '+' a b => do blockDesign? b (← blockDesign? a acc)
  | .bin '-' a (.num 1) => do let (_,ts) ← blockDesign? a acc; return (false,ts)
  | e => do return (acc.1,acc.2 ++ (← σ.star? e))

partial def rhs? (e : MomentFormulaExpr) (p : Parts) : Except String Parts :=
  match e with
  | .num 0 => .ok {p with intercept := false}
  | .num 1 => .ok {p with intercept := true}
  | .bin '+' a b => do rhs? b (← rhs? a p)
  | .bin '-' a (.num 1) => do let p ← rhs? a p; return {p with intercept := false}
  | .call "offset" [.name s] => do
    if p.offset.isSome then .error "expected one offset column" else return {p with offset := some (← σ.field? s)}
  | .call "iv" [d,z] => do
    if !p.endogenous.isEmpty then .error "expected one iv term" else
    return {p with endogenous := ← σ.lagged? d, instruments := ← σ.lagged? z}
  | .call "absorb" [k] => do return {p with blocks := p.blocks ++ [{keys := ← σ.keys? k, kind := .absorbed}]}
  | .call "between" [k] => do return {p with blocks := p.blocks ++ [{keys := ← σ.keys? k, kind := .between}]}
  | .group [.bin '|' d k] => do
    let (i,ts) ← σ.blockDesign? d (true,[])
    let terms := (if i then [[]] else []) ++ σ.expand i ts
    if terms.isEmpty then .error "expected a nonempty random block" else
    return {p with blocks := p.blocks ++ [{keys := ← σ.keys? k, terms}]}
  | .group [e] => rhs? e p
  | e => do return {p with terms := p.terms ++ (← σ.star? e)}

end MomentFormulaSchema

/-- Parse `responses ~ terms` against a schema, with the equation's options. -/
def parseMomentEquation? (σ : MomentFormulaSchema) (o : MomentFormulaOptions) (formula : String) :
    Except String MomentEquation := do
  let ts ← momentFormulaTokens? formula
  let (lhs,ts) ← match ts.idxOf? (.sym '~') with
    | some i => pure (ts.take i,ts.drop (i+1))
    | none => .error "expected one response ~ predictors formula"
  if ts.contains (.sym '~') then .error "expected one response ~ predictors formula" else
  let (l,rest) ← MomentFormulaExpr.sum lhs
  if !rest.isEmpty then .error "unexpected tokens in the responses" else
  let (r,rest) ← MomentFormulaExpr.sum ts
  if !rest.isEmpty then .error "unexpected tokens after the formula" else
  let responses ← σ.responses? l
  let p ← σ.rhs? r {}
  let terms := σ.expand p.intercept p.terms
  let lagged := (terms ++ p.blocks.flatMap (·.terms)).any (·.any (·.offset != 0)) ||
    (p.endogenous ++ p.instruments).any (·.offset != 0)
  if lagged && (o.series.isNone || o.rows || o.residualLag) then
    .error "a lag reads earlier rows of a series: give series, and not rows or residual_lag"
  let weight ← o.weight.mapM σ.field?
  let series ← o.series.mapM fun (ks,t) => do return (← ks.mapM σ.key?,← σ.key? t)
  let residualLag ← if o.residualLag then
      match series with
      | some s => pure (some s)
      | none => .error "the lag-one residual needs a series"
    else pure none
  let levels ← o.levels.mapM fun l => match σ.factors.lookup l with
    | some cs => .ok cs
    | none => .error s!"unknown factor column '{l}'"
  return { responses, terms, levels, intercept := p.intercept, weight, offset := p.offset
           endogenous := p.endogenous, instruments := p.instruments, blocks := p.blocks
           series := if o.rows || o.residualLag then none else series
           residualLag, responseGram := o.responseGram, penalty := o.penalty
           standardize := o.standardize, priority := o.priority }

/-- A model: named formulas, each with its options, on one schema. -/
def parseMomentModel? (σ : MomentFormulaSchema) (equations : List (String × MomentFormulaOptions × String)) :
    Except String MomentModel := do
  return ⟨← equations.mapM fun (n,o,f) => do return (n,← parseMomentEquation? σ o f)⟩

end OpenDP
