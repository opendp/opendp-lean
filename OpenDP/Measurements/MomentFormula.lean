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
  + (1 + x || id)                            uncorrelated blocks: (1 | id) + (0 + x | id)
  + (1 | a/b)                                nested: (1 | a) + (1 | a:b); a/b in fixed terms is a + a:b
  + poly(x, 3) + I(x^2 * z)                  raw powers x, x², x³ (not R's orthogonal basis); a monomial
  + bs(x, df = 5) + bs(z, knots = c(-1, 0.5)) B-spline bases (`MomentSpline`)
  + s(x, k = 10, sp = 2)                     P-spline: the basis and a difference penalty
  + me(x, sx) + me(z, 0.5)                   x and z measured with Gaussian error of sd sx, 0.5
  + ar(time, gr)                             lag-one residual covariance within gr over time (p = 1)
  + 0, - 1                                   no intercept
y1 + y2 ~ ...                                several responses
```

Precedence, loosest first: `|` and `||`, then `+` and `-`, then `*` and `/`,
then `:`, then `^`. Arguments may be named (`ar(time = t, gr = id)`).
Equation-level options (weight, penalty, series, the lag-one residual,
levels, priority) are data beside the formula. Errors are syntax and name errors,
with one correctness limit: `me()` is refused with blocks and the lag-one
residual, whose per-key statistics the measurement-error correction does not
cover.
-/

namespace OpenDP

set_option warningAsError true

inductive MomentFormulaToken
  | name (s : String)
  | num (n : Nat)
  /-- A decimal with a fractional part, such as `0.25`. -/
  | rat (q : Rat)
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
      else if c == '|' && rest.head? == some '|' then go rest.tail (.sym '‖' :: acc) fuel
      else if "~+-*/:^|(),=".contains c then go rest (.sym c :: acc) fuel
      else if c.isDigit then
        let ds := (c :: rest).takeWhile Char.isDigit
        let after := (c :: rest).drop ds.length
        match after with
        | '.' :: d :: more =>
          if d.isDigit then
            let fs := (d :: more).takeWhile Char.isDigit
            let q : Rat := (String.ofList ds).toNat! + ((String.ofList fs).toNat! : Rat) / (10 ^ fs.length : Nat)
            go ((d :: more).drop fs.length) (.rat q :: acc) fuel
          else go after (.num (String.ofList ds).toNat! :: acc) fuel
        | _ => go after (.num (String.ofList ds).toNat! :: acc) fuel
      else if c.isAlpha || c == '_' || c == '.' then
        let ok (c : Char) := c.isAlphanum || c == '_' || c == '.'
        let ds := (c :: rest).takeWhile ok
        go ((c :: rest).drop ds.length) (.name (String.ofList ds) :: acc) fuel
      else .error s!"unexpected character '{c}'"
  go s.toList [] (s.length + 1)

/-- A parsed formula expression. -/
inductive MomentFormulaExpr
  | num (n : Nat)
  /-- A negative or fractional number (an argument such as a knot). -/
  | rat (q : Rat)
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
    | .sym '‖' :: ts => let (b,ts) ← sum ts; return (.bin '‖' a b,ts)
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
    | .sym '/' :: ts => do let (b,ts) ← colon ts; starRest (.bin '/' a b) ts
    | _ => .ok (a,ts)
  partial def colon : Parser := fun ts => do
    let (a,ts) ← power ts
    colonRest a ts
  partial def colonRest (a : MomentFormulaExpr) : Parser := fun ts =>
    match ts with
    | .sym ':' :: ts => do let (b,ts) ← power ts; colonRest (.bin ':' a b) ts
    | _ => .ok (a,ts)
  partial def power : Parser := fun ts => do
    let (a,ts) ← atom ts
    match ts with
    | .sym '^' :: .num k :: ts => return (.bin '^' a (.num k),ts)
    | .sym '^' :: _ => .error "expected a whole-number power after '^'"
    | _ => return (a,ts)
  partial def items (acc : List MomentFormulaExpr) : List MomentFormulaToken →
      Except String (List MomentFormulaExpr × List MomentFormulaToken) := fun ts => do
    -- a named argument `k = v` is the call `=(k, v)`
    let (a,ts) ← match ts with
      | .name k :: .sym '=' :: ts => do let (v,ts) ← bar ts; pure (.call "=" [.name k, v],ts)
      | _ => bar ts
    match ts with
    | .sym ',' :: ts => items (acc ++ [a]) ts
    | .sym ')' :: ts => return (acc ++ [a],ts)
    | _ => .error "expected ',' or ')'"
  partial def atom : Parser := fun ts =>
    match ts with
    | .num n :: ts => .ok (.num n,ts)
    | .rat q :: ts => .ok (.rat q,ts)
    | .sym '-' :: .num n :: ts => .ok (.rat (-(n : Rat)),ts)
    | .sym '-' :: .rat q :: ts => .ok (.rat (-q),ts)
    | .name f :: .sym '(' :: ts => do let (xs,ts) ← items [] ts; return (.call f xs,ts)
    | .name s :: ts => .ok (.name s,ts)
    | .sym '(' :: ts => do let (xs,ts) ← items [] ts; return (.group xs,ts)
    | t :: _ => .error s!"unexpected {repr t}"
    | [] => .error "unexpected end of formula"
end

end MomentFormulaExpr

/-- A B-spline basis of one numeric column, as R's `splines::bs`: the
    clamped knot vector of degree `degree` on `boundary`, with the interior
    knots `knots`, or `interior` knots evenly spaced on the boundary when
    `knots` is empty (R places them at quantiles, which a public basis cannot).
    Without `boundary`, the column's public bound `[-r, r]`. The field holds
    all `interior + degree + 1` functions; terms read all but the first
    (`intercept = FALSE`). -/
structure MomentSpline where
  column : Nat
  degree : Nat := 3
  interior : Nat := 0
  knots : List Rat := []
  boundary : Option (Rat × Rat) := none
  deriving DecidableEq, Repr

def MomentSpline.width (b : MomentSpline) : Nat := b.interior + b.degree + 1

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
  /-- Each spline basis and the first coordinate of its field. -/
  splines : List (MomentSpline × Nat) := []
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

/-- A number argument: whole, negative or decimal. -/
def momentFormulaRat? : MomentFormulaExpr → Option Rat
  | .num n => some n
  | .rat q => some q
  | _ => none

/-- Numbers `c(a, b, ...)` or one number. -/
def momentFormulaRats? : MomentFormulaExpr → Option (List Rat)
  | .call "c" xs => xs.mapM momentFormulaRat?
  | e => (momentFormulaRat? e).map ([·])

/-- `bs(x, df, knots =, degree =, Boundary.knots =)`: the basis and the
    column as read (possibly lagged). Positional arguments follow R: `x`,
    then `df`. -/
def spline? (args : List MomentFormulaExpr) : Except String (MomentSpline × MomentFactor) := do
  let named := args.filterMap fun a => match a with
    | .call "=" [.name k, v] => some (k,v)
    | _ => none
  let positional := args.filter fun a => match a with
    | .call "=" _ => false
    | _ => true
  if let some (k,_) := named.find? (fun (k,_) => !(["x","df","knots","degree","Boundary.knots"] : List String).contains k) then
    .error s!"unknown bs() argument '{k}'"
  let arg (k : String) (i : Nat) := (named.lookup k).orElse fun _ => positional[i]?
  let some x := arg "x" 0 | .error "bs() needs a column: bs(x, df = 5)"
  let f ← σ.numeric? x
  let degree ← match arg "degree" 99 with
    | none => pure 3
    | some (.num d) => pure d
    | some _ => .error "bs() needs a whole-number degree"
  let knots ← match arg "knots" 99 with
    | none => pure []
    | some e => match momentFormulaRats? e with
      | some ks => pure ks
      | none => .error "bs() knots are numbers: knots = c(-1, 0, 2.5)"
  if knots.zip knots.tail |>.any fun (a,b) => b ≤ a then .error "bs() knots must increase"
  let interior ← match arg "df" 1, knots with
    | none, ks => pure ks.length
    | some (.num df), [] =>
      if df < degree then .error s!"bs() needs df ≥ degree ({degree})" else pure (df - degree)
    | some (.num _), _ => .error "give bs() df or knots, not both"
    | some _, _ => .error "bs() needs a whole-number df"
  let boundary ← match arg "Boundary.knots" 99 with
    | none => pure none
    | some e => match momentFormulaRats? e with
      | some [lo,hi] =>
        if hi ≤ lo || knots.any (fun k => k ≤ lo || hi ≤ k) then
          .error "bs() needs Boundary.knots = c(lo, hi) with lo < every knot < hi"
        else pure (some (lo,hi))
      | _ => .error "bs() needs Boundary.knots = c(lo, hi)"
  if interior + degree == 0 then .error "bs() needs at least one basis column"
  return ({column := f.field, degree, interior, knots, boundary},f)

/-- `s(x, k = 10, sp = λ)`: a P-spline (Eilers and Marx), the cubic basis
    of `k` functions with knots evenly spaced on the boundary (k − 1
    coefficients, as mgcv's `s(x, k)` after its constraint), and the penalty λ
    times the sum of squared second differences of the coefficients (the
    dropped first coefficient is 0). λ is public and given; it is not
    selected from the data. Not mgcv's thin-plate basis. -/
def smooth? (args : List MomentFormulaExpr) : Except String (MomentSpline × MomentFactor × Rat) := do
  let named := args.filterMap fun a => match a with
    | .call "=" [.name k, v] => some (k,v)
    | _ => none
  let positional := args.filter fun a => match a with
    | .call "=" _ => false
    | _ => true
  if let some (k,_) := named.find? (fun (k,_) => !(["x","k","sp","Boundary.knots"] : List String).contains k) then
    .error s!"unknown s() argument '{k}'"
  let arg (k : String) (i : Nat) := (named.lookup k).orElse fun _ => positional[i]?
  let some x := arg "x" 0 | .error "s() needs a column: s(x, sp = 1)"
  let f ← σ.numeric? x
  let k ← match arg "k" 1 with
    | none => pure 10
    | some (.num k) => if k < 4 then .error "s() needs k ≥ 4" else pure k
    | some _ => .error "s() needs a whole-number k"
  let sp ← match (arg "sp" 99).bind momentFormulaRat? with
    | some sp => if sp < 0 then .error "s() needs sp ≥ 0" else pure sp
    | none => .error "s() needs a smoothing parameter: s(x, sp = 1) (it is not selected from the data)"
  let boundary ← match arg "Boundary.knots" 99 with
    | none => pure none
    | some e => match momentFormulaRats? e with
      | some [lo,hi] => if hi ≤ lo then .error "s() needs Boundary.knots = c(lo, hi) with lo < hi" else pure (some (lo,hi))
      | _ => .error "s() needs Boundary.knots = c(lo, hi)"
  return ({column := f.field, degree := 3, interior := k - 4, boundary},f,sp)

/-- `me(x, sd)`: the column x measured with independent Gaussian error of
    standard deviation `sd`, a column or a nonnegative number. -/
def measured? (args : List MomentFormulaExpr) : Except String (MomentError × MomentFactor) := do
  let [x,s] := args | .error "expected me(x, sd): a column and its error's sd (a column or a number)"
  let f ← σ.numeric? x
  match s with
  | .name n => return (⟨f.field,[⟨← σ.field? n,0⟩],1⟩,f)
  | e => match momentFormulaRat? e with
    | some q => if q < 0 then .error "me() needs a nonnegative sd" else return (⟨f.field,[],q⟩,f)
    | none => .error "expected me(x, sd): a column and its error's sd (a column or a number)"

/-- The splines a formula's predictors name, in order of appearance, each
    with the function that named it (`bs` or `s`). -/
partial def splines? : MomentFormulaExpr → Except String (List (String × MomentSpline))
  | .call "bs" args => do return [("bs",(← σ.spline? args).1)]
  | .call "s" args => do return [("s",(← σ.smooth? args).1)]
  | .call _ args => do return (← args.mapM splines?).flatten
  | .bin _ a b => do return (← splines? a) ++ (← splines? b)
  | .group xs => do return (← xs.mapM splines?).flatten
  | _ => .ok []

/-- One component of a symbolic term: a numeric column (possibly lagged) or
    a factor (possibly lagged), before factors expand into indicators. -/
inductive MomentFormulaComp
  | numeric (f : MomentFactor)
  | factor (name : String) (lag : Nat)
  deriving DecidableEq, Repr

abbrev MomentFormulaTerm := List MomentFormulaComp

/-- A monomial in `I(...)`: products and whole powers of numeric columns
    (possibly lagged), as one term. -/
def monomial? : MomentFormulaExpr → Except String (List MomentFactor)
  | .bin '*' a b => do return (← monomial? a) ++ (← monomial? b)
  | .bin '^' a (.num k) => do
    if k == 0 then .error "I() needs a positive power" else
    let m ← monomial? a
    return (List.replicate k m).flatten
  | .group [e] => monomial? e
  | e => match σ.numeric? e with
    | .ok f => .ok [f]
    | .error _ => .error "I() takes products and whole powers of numeric columns, such as I(x^2) or I(x*z)"

/-- The symbolic terms of a product: a column, a factor, `a:b`, the raw
    powers `poly(x, k)` (x, x², …, xᵏ), or a monomial `I(x^2*z)`. -/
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
  | .call "poly" [x, .num k] => do
    if k == 0 then .error "poly(x, k) needs a positive degree" else
    let f ← σ.numeric? x
    return (List.range k).map fun j => List.replicate (j+1) (.numeric f)
  | .call "poly" _ => .error "expected poly(column, degree)"
  | .call "bs" args => do
    let (b,f) ← σ.spline? args
    let some base := σ.splines.lookup b | .error "internal: a spline without a field"
    -- the first function is dropped (R's intercept = FALSE)
    return (List.range (b.width - 1)).map fun j => [.numeric ⟨base + 1 + j,f.offset⟩]
  | .call "s" args => do
    let (b,f,_) ← σ.smooth? args
    let some base := σ.splines.lookup b | .error "internal: a spline without a field"
    return (List.range (b.width - 1)).map fun j => [.numeric ⟨base + 1 + j,f.offset⟩]
  | .call "me" args => do return [[.numeric (← σ.measured? args).2]]
  | .call "I" [e] => do return [(← σ.monomial? e).map .numeric]
  | .call "I" _ => .error "expected I(expression)"
  | .bin '^' _ _ => .error "a power is written I(x^2); poly(x, k) gives x, …, x^k"
  | e => do return [[.numeric (← σ.numeric? e)]]

/-- `a*b` is `a + b + a:b`; `a/b` is `a + a:b`, where `a:b` joins every
    variable of `a` with each term of `b` (R's nesting); inside a product,
    `(a + b)` is the two terms. -/
def star? : MomentFormulaExpr → Except String (List MomentFormulaTerm)
  | .bin '*' a b => do
    let xs ← star? a
    let ys ← star? b
    return xs ++ ys ++ xs.flatMap fun x => ys.map (x ++ ·)
  | .bin '/' a b => do
    let xs ← star? a
    let ys ← star? b
    let whole := xs.flatten.foldl (fun acc c => if acc.contains c then acc else acc ++ [c]) []
    return xs ++ ys.map (whole ++ ·)
  | .bin '+' a b => do return (← star? a) ++ (← star? b)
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

/-- The groupings of a block: `a`, `a:b`, or nested `a/b` (the groupings
    `a` and `a:b`; `a/b/c` adds `a:b:c`). -/
def nested? : MomentFormulaExpr → Except String (List (List Nat))
  | .bin '/' a b => do
    let outer ← nested? a
    let inner ← σ.keys? b
    return outer ++ [(outer.getLast?.getD []) ++ inner]
  | e => do return [← σ.keys? e]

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
  /-- `ar(time, gr, p)`: the series of the lag-one residual. -/
  ar : Option (List Nat × Nat) := none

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
    let groupings ← σ.nested? k
    return {p with blocks := p.blocks ++ groupings.map fun keys => {keys, terms}}
  -- `(1 + x || g)`: one block per term, so no covariance between them
  | .group [.bin '‖' d k] => do
    let (i,ts) ← σ.blockDesign? d (true,[])
    let terms := (if i then [[]] else []) ++ σ.expand i ts
    if terms.isEmpty then .error "expected a nonempty random block" else
    let groupings ← σ.nested? k
    return {p with blocks := p.blocks ++ groupings.flatMap fun keys => terms.map fun t => {keys, terms := [t]}}
  | .call "ar" args => do
    if p.ar.isSome then .error "expected one ar() term" else
    -- positional (time, gr, p) or named time =, gr =, p =
    let named := args.filterMap fun a => match a with
      | .call "=" [.name k, v] => some (k,v)
      | _ => none
    let positional := args.filter fun a => match a with
      | .call "=" _ => false
      | _ => true
    if let some (k,_) := named.find? (fun (k,_) => !(["time","gr","p"] : List String).contains k) then
      .error s!"unknown ar() argument '{k}'"
    let arg (k : String) (i : Nat) := (named.lookup k).orElse fun _ => positional[i]?
    let time ← match arg "time" 0 with
      | some (.name s) => σ.key? s
      | _ => .error "ar() needs a time key: ar(time, gr)"
    let gr ← match arg "gr" 1 with
      | some e => σ.keys? e
      | none => pure []
    match arg "p" 2 with
    | none | some (.num 1) => pure ()
    | some _ => .error "ar() supports p = 1 (the lag-one residual covariance)"
    return {p with ar := some (gr,time)}
  | .group [e] => rhs? e p
  | e => do return {p with terms := p.terms ++ (← σ.star? e)}

end MomentFormulaSchema

/-- The columns a formula's predictors read with error (`me()`). -/
partial def MomentFormulaSchema.errors? (σ : MomentFormulaSchema) :
    MomentFormulaExpr → Except String (List MomentError)
  | .call "me" args => do return [(← σ.measured? args).1]
  | .call _ args => do return (← args.mapM σ.errors?).flatten
  | .bin _ a b => do return (← σ.errors? a) ++ (← σ.errors? b)
  | .group xs => do return (← xs.mapM σ.errors?).flatten
  | _ => .ok []

/-- The `s()` terms of a formula's predictors with their smoothing parameters. -/
partial def MomentFormulaSchema.smooths? (σ : MomentFormulaSchema) :
    MomentFormulaExpr → Except String (List (MomentSpline × MomentFactor × Rat))
  | .call "s" args => do return [← σ.smooth? args]
  | .call _ args => do return (← args.mapM σ.smooths?).flatten
  | .bin _ a b => do return (← σ.smooths? a) ++ (← σ.smooths? b)
  | .group xs => do return (← xs.mapM σ.smooths?).flatten
  | _ => .ok []

/-- λ D′D for the second differences D of the `w` coefficients of a basis,
    restricted to coefficients 1..w-1 (the first is 0). -/
def momentDifferencePenalty (w : Nat) (sp : Rat) : List (List Rat) :=
  let d (r c : Nat) : Rat := if c == r then 1 else if c == r + 1 then -2 else if c == r + 2 then 1 else 0
  (List.range (w - 1)).map fun i => (List.range (w - 1)).map fun j =>
    sp * ((List.range (w - 2)).map fun r => d r (i+1) * d r (j+1)).sum

/-- The smoothing matrix of an equation's terms: each `s()` term's difference
    penalty at the positions of its basis terms. -/
def momentSmoothing (σ : MomentFormulaSchema) (terms : List MomentModelTerm)
    (smooths : List (MomentSpline × MomentFactor × Rat)) : List (List Rat) :=
  if smooths.isEmpty then [] else
  let k := terms.length
  let zero := (List.range k).map fun _ => (List.range k).map fun _ => (0 : Rat)
  smooths.foldl (init := zero) fun M (b,f,sp) =>
    match σ.splines.lookup b with
    | none => M
    | some base =>
      let pos := (List.range (b.width - 1)).map fun j => terms.idxOf [⟨base + 1 + j,f.offset⟩]
      let P := momentDifferencePenalty b.width sp
      M.zipIdx.map fun (row,i) => row.zipIdx.map fun (v,j) =>
        match pos.idxOf? i, pos.idxOf? j with
        | some a, some c => v + (P[a]?.bind (·[c]?)).getD 0
        | _, _ => v

/-- The splines a formula's predictors name (`bs(...)`), in order, with
    repeats: the specification gives each distinct basis one field before the
    formula is parsed. -/
def momentFormulaSplines? (σ : MomentFormulaSchema) (formula : String) :
    Except String (List (String × MomentSpline)) := do
  let ts ← momentFormulaTokens? formula
  let some i := ts.idxOf? (.sym '~') | .ok []
  let (r,_) ← MomentFormulaExpr.sum (ts.drop (i+1))
  σ.splines? r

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
  let smoothing := momentSmoothing σ terms (← σ.smooths? r)
  let errors := (← σ.errors? r).dedup
  if (errors.map (·.column)).dedup.length != errors.length then
    .error "a column measured with error has one sd: write me(x, sd) the same way each time"
  -- block, level and residual-lag statistics are not corrected for the error
  -- A correctness limit, not a combination rule: per-key statistics include
  -- same-row products the correction does not cover yet.
  if !errors.isEmpty && (!p.blocks.isEmpty || p.ar.isSome || o.residualLag) then
    .error "me() corrects pooled and per-level products only; blocks and the lag-one residual read per-key statistics of x that are not corrected"
  let lagged := (terms ++ p.blocks.flatMap (·.terms)).any (·.any (·.offset != 0)) ||
    (p.endogenous ++ p.instruments).any (·.offset != 0)
  if lagged && (o.series.isNone || o.rows || o.residualLag || p.ar.isSome) then
    .error "a lag reads earlier rows of a series: give series, and not rows, residual_lag or ar()"
  if p.ar.isSome && o.residualLag then .error "give ar() or residual_lag, not both"
  let weight ← o.weight.mapM σ.field?
  let series ← o.series.mapM fun (ks,t) => do return (← ks.mapM σ.key?,← σ.key? t)
  let residualLag ← if o.residualLag then
      match series with
      | some s => pure (some s)
      | none => .error "the lag-one residual needs a series"
    else pure p.ar
  let levels ← o.levels.mapM fun l => match σ.factors.lookup l with
    | some cs => .ok cs
    | none => .error s!"unknown factor column '{l}'"
  return { responses, terms, levels, intercept := p.intercept, weight, offset := p.offset
           endogenous := p.endogenous, instruments := p.instruments, blocks := p.blocks
           series := if o.rows || residualLag.isSome then none else series
           residualLag, responseGram := o.responseGram, penalty := o.penalty, smoothing, errors
           standardize := o.standardize, priority := o.priority }

/-- A model: named formulas, each with its options, on one schema. -/
def parseMomentModel? (σ : MomentFormulaSchema) (equations : List (String × MomentFormulaOptions × String)) :
    Except String MomentModel := do
  return ⟨← equations.mapM fun (n,o,f) => do return (n,← parseMomentEquation? σ o f)⟩

end OpenDP
