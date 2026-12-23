import OpenDP.PureRuntime

open OpenDP OpenDP.PureCore OpenDP.PureCore.Runtime OpenDP.PureCore.Runtime.Testing

/-! The runtime hands out handles only. Every handle of a release routes
through one root cell that executes `Observable.step`. -/

private abbrev input := integerInput

abbrev Leaf := PureCore.Measurement IntegerDomain IntegerMetric Int
abbrev Composed := Queryable Leaf Int

def noise : Leaf := laplace 1 1 (by decide) (by decide)

/-- A host release: `none` if the host fails. -/
abbrev HostLeaf := PureCore.Measurement IntegerDomain IntegerMetric (Option Int)

def hostNoise : HostLeaf := hostLaplace "laplace" 1 1 (by decide) (by decide)

/-- Two slots of ε = 1 for host releases. -/
def hostInner : PureCore.Measurement IntegerDomain IntegerMetric (Queryable HostLeaf (Option Int)) :=
  makeAdaptiveComposition integerDomain integerMetric trivial
    (dpFixed [1, 1] (by simp)).toAccountant (1 : Nat)

def inner : PureCore.Measurement IntegerDomain IntegerMetric Composed :=
  makeAdaptiveComposition integerDomain integerMetric trivial
    (dpFixed [1, 1] (by simp)).toAccountant (1 : Nat)

def outer : PureCore.Measurement IntegerDomain IntegerMetric
    (Queryable (PureCore.Measurement IntegerDomain IntegerMetric Composed) Composed) :=
  makeAdaptiveComposition integerDomain integerMetric trivial
    (dpFixed [2, 2] (by simp)).toAccountant (1 : Nat)

/-- Whether a query was answered. -/
private def answered (r : Except Refusal α) : Bool := r matches .ok _

/-- Why a query was refused, if it was. -/
private def reason (r : Except Refusal α) : Option Refusal :=
  match r with
  | .ok _ => none
  | .error e => some e

private def stream (i : Nat) : UInt8 := UInt8.ofNat (i * 167 + 13)

/-- A byte source over `stream` that hands out `chunk` bytes per call while
    `budget` lasts, then nothing. -/
private def source (chunk : Nat) (pos budget : IO.Ref Nat) : IO ByteArray := do
  let n := min chunk (← budget.get)
  let p ← pos.get
  pos.set (p + n)
  budget.modify (· - n)
  return ⟨(Array.range n).map fun i => stream (p + i)⟩

private def entropy (chunk : Nat) (budget : Nat := 1000000) (start : Nat := 0) :
    IO (IO ByteArray × IO.Ref Nat) := do
  let pos ← IO.mkRef start
  let left ← IO.mkRef budget
  return (source chunk pos left, left)

private def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

/-- One draw is the same whatever the refill size, and equals the draw of
    the tape semantics on the same bytes: the tape is extended, never
    restarted. Checked at many stream offsets, which must not all agree. -/
def chunkInvariance : IO (List Int) := do
  let mut seen : List Int := []
  for start in List.range 40 do
    let tape := Compact.cursor ((List.range 4096).map fun i =>
      ⟨(stream (start + i)).toNat, (stream (start + i)).toNat_lt⟩)
    let some (expected, _) := (noise.invoke (input 3)).run tape | throw (IO.userError "tape too short")
    for chunk in [1, 2, 7, 4096] do
      let (fill, _) ← entropy chunk (start := start)
      let got : Int ← invokeWith (.ofFill fill) Host.none noise (input 3)
      check (got == expected) s!"offset {start}, chunk {chunk}: {got} ≠ {expected}"
    -- The production driver, `runBuffered` on a file handle, as `invoke` uses it.
    let (h, path) ← IO.FS.createTempFile
    h.write ⟨(Array.range 4096).map fun i => stream (start + i)⟩
    h.flush
    let got : Int ← invokeWith (.ofHandle (← IO.FS.Handle.mk path .read)) Host.none noise (input 3)
    IO.FS.removeFile path
    check (got == expected) s!"offset {start}, buffered: {got} ≠ {expected}"
    unless seen.contains expected do seen := seen ++ [expected]
  check (seen.length > 1) "every draw agreed"
  return seen

/-- The outer compositor admits two inner compositors and refuses a third.
    The first inner admits two Laplace releases and refuses a third. -/
def nested : IO (Int × Int) := do
  let (fill, _) ← entropy 4096
  let top ← invokeWith (.ofFill fill) Host.none outer (input 3)
  let .ok child ← top.eval _root_.inner | throw (IO.userError "outer refused first")
  let .ok a ← child.eval noise | throw (IO.userError "inner refused first")
  let .ok b ← child.eval noise | throw (IO.userError "inner refused second")
  check (reason (← child.eval noise) == some .refused) "inner admitted a third release"
  let .ok second ← top.eval _root_.inner | throw (IO.userError "outer refused second")
  check (answered (← second.eval noise)) "second inner refused"
  check (reason (← top.eval _root_.inner) == some .refused) "outer admitted a third compositor"
  return (a, b)

/-- Entropy fails in a release from the inner compositor, after its charge.
    The failing call throws. Afterwards the inner compositor refuses, even
    with entropy restored: its earlier state (one slot left) is not
    restored. The outer compositor has a cell of its own and still admits
    its second child. -/
def poison : IO Unit := do
  let (fill, budget) ← entropy 1
  let top ← invokeWith (.ofFill fill) Host.none outer (input 3)
  let .ok child ← top.eval _root_.inner | throw (IO.userError "outer refused")
  check (answered (← child.eval noise)) "first release refused"
  budget.set 0
  let failed ← try (do let _ ← child.eval noise; pure false) catch _ => pure true
  check failed "a release without entropy succeeded"
  budget.set 1000000
  check (reason (← child.eval noise) == some .poisoned) "poisoned inner answered"
  check (answered (← top.eval _root_.inner)) "the outer compositor was poisoned too"

/-- An analyst passed to the library: open an inner compositor, release
    and read two Laplace values, then ask for a third. Handle indices are
    those the release assigns: the inner compositor is handle 0 of the root,
    and its releases are its handles 0 and 1. -/
def script : List (ConcurrentQuery (PureCore.Measurement IntegerDomain IntegerMetric Composed)
    (ConcurrentQuery Leaf Unit)) :=
  [.inl _root_.inner, .inr (0, .inl noise), .inr (0, .inr (0, ())),
   .inr (0, .inl noise), .inr (0, .inr (1, ())), .inr (0, .inl noise)]

def analyst : Analyst (Observable.Query (Queryable (PureCore.Measurement IntegerDomain IntegerMetric Composed) Composed))
    (Observable.Answer (Queryable (PureCore.Measurement IntegerDomain IntegerMetric Composed) Composed)) :=
  fun h => script[h.length]?

abbrev Answers := List (ConcurrentAnswer (ConcurrentAnswer Int))

/-- The same session, once as one draw through `interact` and once through
    handles, on the same byte source. With one byte per refill neither run
    leaves bytes unused, so both consume the same stream. -/
def session (start : Nat) : IO (Int × Int) := do
  let (fill, _) ← entropy 1 (start := start)
  let answers : Answers ← interactWith (.ofFill fill) Host.none outer (input 3) analyst 10
    fun h => (h.reverse.map Prod.snd : Answers)
  let [some (.inl 0), some (.inr (some (.inl 0))), some (.inr (some (.inr a))),
       some (.inr (some (.inl 1))), some (.inr (some (.inr b))), some (.inr none)] := answers
    | throw (IO.userError s!"unexpected transcript {repr answers}")
  let (fill, _) ← entropy 1 (start := start)
  let top ← invokeWith (.ofFill fill) Host.none outer (input 3)
  let .ok child ← top.eval _root_.inner | throw (IO.userError "outer refused")
  let .ok a' ← child.eval noise | throw (IO.userError "inner refused first")
  let .ok b' ← child.eval noise | throw (IO.userError "inner refused second")
  check (reason (← child.eval noise) == some .refused) "inner admitted a third release"
  let a' : Int := a'
  let b' : Int := b'
  check (a == a' && b == b') s!"interact gave {a} {b}, handles gave {a'} {b'}"
  -- The exported entry point, on the system source.
  let n : Nat ← Runtime.interact outer (input 3) analyst 10 fun h => h.length
  check (n == 6) s!"system session had {n} exchanges"
  return (a, b)

/-- A host "laplace" that draws discrete Laplace noise from the system
    source and logs every call it receives. -/
private def loggingHost (log : IO.Ref (List (String × Int))) : Host := fun name x => do
  log.modify (· ++ [(name, x)])
  let lap := makeDiscreteLaplace integerDomain integerMetric 1 1 (by decide) (by decide)
  (Entropy.ofHandle (← Entropy.openSource)).draw (lap.eval x)

/-- Host releases in a compositor. The host receives the private input once
    per admitted host query and never for a refused one. -/
def hostCalls : IO Int := do
  let log ← IO.mkRef []
  let (fill, _) ← entropy 4096
  let top ← invokeWith (.ofFill fill) (loggingHost log) hostInner (input 3)
  let .ok (some a) ← top.eval hostNoise | throw (IO.userError "host release refused or failed")
  check (answered (← top.eval hostNoise)) "second host release refused"
  check (reason (← top.eval hostNoise) == some .refused) "a third release was admitted"
  let calls ← log.get
  check (calls == [("laplace", 3), ("laplace", 3)]) s!"host calls {calls}"
  return a

/-- A host failure is a release, `none`, like any other reply: it does not
    poison the compositor, and its text is not shown. -/
def hostFailure : IO Unit := do
  let (fill, _) ← entropy 4096
  let failing : Host := fun _ _ => throw (IO.userError "host failed")
  let top ← invokeWith (.ofFill fill) failing hostInner (input 3)
  check ((← top.eval hostNoise) matches .ok none) "a failing host call was not released as none"
  check ((← top.eval hostNoise) matches .ok none) "the compositor stopped after a host failure"

/-- A filter at ε = 2 over host releases. -/
def hostFilter : PureCore.Measurement IntegerDomain IntegerMetric
    (OdometerQueryable HostLeaf (Option Int) (Metric.Distance IntegerMetric)) :=
  makePrivacyFilter (makeFullyAdaptiveComposition (TO := Option Int) integerDomain integerMetric trivial)
    (1 : Nat) (.approxDP 2 0)

/-- A host release of ε = 3, which never fits the budget of 2. -/
def hostWide : HostLeaf := hostLaplace "laplace" 1 3 (by decide) (by decide)

/-- A host that fails only on the argument 42. A refused child's failure
    does not change why it was refused. -/
def refusedFailure : IO Unit := do
  let (fill, _) ← entropy 4096
  let picky : Host := fun _ x => if x == 42 then throw (IO.userError "42") else pure x
  for x in [41, 42] do
    let top ← invokeWith (.ofFill fill) picky hostFilter (input x)
    check (reason (← top.invoke hostWide) == some .exhausted) s!"refusal reason changed at {x}"

abbrev Mixed := Int ⊕ (Option Int ⊕ Composed)

def mixed : PureCore.Measurement IntegerDomain IntegerMetric
    (Queryable (PureCore.Measurement IntegerDomain IntegerMetric Mixed) Mixed) :=
  makeAdaptiveComposition integerDomain integerMetric trivial
    (dpFixed [1, 1, 2] (by simp)).toAccountant (1 : Nat)

/-- One compositor admits a built-in release, a host release and an inner
    compositor, then refuses a fourth child. -/
def mixedSession : IO (Int × Int × Int) := do
  let log ← IO.mkRef []
  let (fill, _) ← entropy 4096
  let top ← invokeWith (.ofFill fill) (loggingHost log) mixed (input 3)
  let .ok r ← top.eval noise.inl | throw (IO.userError "built-in refused")
  let a : Int ← r.left
  let .ok r ← top.eval (hostNoise.inl.inr (A := Int)) | throw (IO.userError "host refused")
  let some b ← (← r.right).left | throw (IO.userError "host failed")
  let .ok r ← top.eval ((_root_.inner.inr (A := Option Int)).inr (A := Int)) | throw (IO.userError "inner refused")
  let child ← (← r.right).right
  let .ok c ← child.eval noise | throw (IO.userError "inner child refused")
  let c : Int := c
  check (reason (← top.eval noise.inl) == some .refused) "a fourth child was admitted"
  check ((← log.get).length == 1) "host called other than once"
  return (a, b, c)

/-- A host transformation into the integers 0 to 10, chained into Laplace
    noise on that range. -/
def bounded : IntegerDomain := { bounds := { lower := some 0, upper := some 10 } }

def hostClamp : PureCore.Transformation IntegerDomain IntegerMetric IntegerDomain IntegerMetric :=
  .foreignChecked "clamp" integerDomain integerMetric trivial bounded integerMetric trivial (·.val) id
    bounded.memberDecidable some 0 (@of_decide_eq_true _ (bounded.memberDecidable 0) rfl)

def hostChain : Leaf :=
  (Measurement.ofSampler (makeDiscreteLaplace bounded integerMetric 1 1 (by decide) (by decide))).chain
    hostClamp rfl rfl

/-- A host "clamp". An escaping one replies outside the declared range. -/
private def clampHost (log : IO.Ref (List (String × Int))) (escape : Bool) : Host := fun name x => do
  log.modify (· ++ [(name, x)])
  return if escape then 20 else max 0 (min 10 x)

/-- The chained release calls the host once. A reply outside the output
    domain fails the release and poisons the compositor that ran it, and
    only that one; the message does not show the reply. -/
def transformationSession : IO Int := do
  let log ← IO.mkRef []
  let (fill, _) ← entropy 4096
  let a : Int ← invokeWith (.ofFill fill) (clampHost log false) hostChain (input 3)
  check ((← log.get) == [("clamp", 3)]) s!"host calls {← log.get}"
  let escaping : IO Int := invokeWith (.ofFill fill) (clampHost log true) hostChain (input 3)
  let message ← try (do let _ ← escaping; pure none) catch e => pure (some (toString e))
  check (message.isSome) "an escaping reply was released"
  check (!((message.getD "").splitOn "20").length > 1) s!"the message shows the reply: {message}"
  let top ← invokeWith (.ofFill fill) (clampHost log true) outer (input 3)
  let .ok child ← top.eval _root_.inner | throw (IO.userError "outer refused")
  let failed ← try (do let _ ← child.eval hostChain; pure false) catch _ => pure true
  check failed "an escaping reply was released in a compositor"
  check (reason (← child.eval noise) == some .poisoned) "poisoned inner answered"
  -- Each release has its own cell: the failure poisons only the compositor
  -- that ran it.
  check (answered (← top.eval _root_.inner)) "the outer compositor was poisoned too"
  return a

def odometer : Odometer IntegerDomain IntegerMetric Leaf Int :=
  makeFullyAdaptiveComposition integerDomain integerMetric trivial

/-- A pure-DP filter at ε = 2: the odometer stopped at a budget. -/
def filter : PureCore.Measurement IntegerDomain IntegerMetric
    (OdometerQueryable Leaf Int (Metric.Distance IntegerMetric)) :=
  makePrivacyFilter odometer (1 : Nat) (.approxDP 2 0)

/-- A release of ε = 3, which never fits the budget of 2. -/
def wide : Leaf := laplace 1 3 (by decide) (by decide)

/-- ε = 1/2 at distance 1. -/
def half : Leaf := laplace 2 1 (by decide) (by decide)

/-- A compositor of one slot of ε = 1/2; its map is ε = 1/2. -/
def small : PureCore.Measurement IntegerDomain IntegerMetric Composed :=
  makeAdaptiveComposition integerDomain integerMetric trivial
    (dpFixed [1/2] (by norm_num)).toAccountant (1 : Nat)

/-- A pure-DP filter at ε = 2 whose children are compositors. -/
def compositorFilter : PureCore.Measurement IntegerDomain IntegerMetric
    (OdometerQueryable (PureCore.Measurement IntegerDomain IntegerMetric Composed) Composed
      (Metric.Distance IntegerMetric)) :=
  makePrivacyFilter (makeFullyAdaptiveComposition integerDomain integerMetric trivial) (1 : Nat)
    (.approxDP 2 0)

/-- The pure-DP part of a reported loss. -/
private def pureLoss {Q : Type u} {A : Type v} [Observable.{v, va, wa} A]
    (h : OdometerHandle Q A Nat) (d : Nat) : IO (Option Rat) := do
  match ← h.privacyLoss d with
  | .ok g => return g.bind PrivacyGuarantee.finitePureCost
  | .error e => throw (IO.userError s!"loss query refused: {repr e}")

/-- The filter's loss starts at zero and rises with each admitted child.
    A child past the budget is refused and leaves the loss unchanged; from
    then on the filter refuses even a child that would fit, while the
    children already released still answer. -/
def filterSession : IO Unit := do
  let (fill, _) ← entropy 4096
  let top ← invokeWith (.ofFill fill) Host.none compositorFilter (input 3)
  check ((← pureLoss top 1) == some 0) "loss before any release"
  let .ok first ← top.invoke small | throw (IO.userError "first child refused")
  check ((← pureLoss top 1) == some (1/2)) "loss after one child"
  check (answered (← top.invoke small)) "second child refused"
  check ((← pureLoss top 1) == some 1) "loss after two children"
  check ((← top.privacyLoss (2 : Nat)) matches .ok none) "a loss certified at a distance the children do not cover"
  check (reason (← top.invoke _root_.inner) == some .exhausted) "a release past the budget was admitted"
  check ((← pureLoss top 1) == some 1) "a refused release was counted"
  check (reason (← top.invoke small) == some .exhausted) "a release that fits was admitted after the filter stopped"
  check ((← pureLoss top 1) == some 1) "a release after the stop was counted"
  check (answered (← first.eval half)) "an earlier child stopped answering"

/-- Laplace noise on another input domain, which a compositor on the
    integers refuses. -/
def offSpace : Leaf := .ofSampler (makeDiscreteLaplace bounded integerMetric 1 1 (by decide) (by decide))

/-- A filter refuses a child off its input space and stays live; it refuses
    a child larger than its budget and is exhausted. -/
def wideSession : IO Unit := do
  let (fill, _) ← entropy 4096
  let top ← invokeWith (.ofFill fill) Host.none filter (input 3)
  check (reason (← top.invoke offSpace) == some .refused) "a release off the input space"
  check ((← top.exhausted) matches .ok false) "the filter stopped on a release off the space"
  check (reason (← top.invoke wide) == some .exhausted) "a release past the budget was admitted"
  check ((← top.exhausted) matches .ok true) "the filter did not stop"
  check ((← pureLoss top 1) == some 0) "a refused release was counted"
  check (reason (← top.invoke noise) == some .exhausted) "the filter answered after it stopped"

/-- An approximate-RDP filter at order 2 with ε = 5/2. -/
def rFilter : PureCore.Measurement IntegerDomain IntegerMetric
    (OdometerQueryable Leaf Int (Metric.Distance IntegerMetric)) :=
  makePrivacyFilter odometer (1 : Nat) (.renyiDP (Numerics.roundUp 2) (5/2) 0)

/-- The Rényi part of a reported loss at order 2: ε and δ. -/
private def renyiLossAt2 (h : OdometerHandle Leaf Int Nat) : IO (Option (Option Rat × Rat)) := do
  match ← h.privacyLoss 1 with
  | .ok (some g) => return g.forward.renyi.map fun b =>
      ((b.curve #[Numerics.roundUp 2]).bind fun ys =>
        FloatLib.Floats.Formats.BinaryInterchange.Model.toRat? ys[0], b.delta)
  | .ok none => return none
  | .error e => throw (IO.userError s!"loss query refused: {repr e}")

/-- The Rényi filter admits Laplace releases while their cost at order 2
    fits, then is exhausted. Pure DP ε = 1 costs min(1, 1²·2/2) = 1 at
    order 2. -/
def renyiSession : IO (Option (Option Rat × Rat)) := do
  let (fill, _) ← entropy 4096
  let top ← invokeWith (.ofFill fill) Host.none rFilter (input 3)
  check (answered (← top.invoke noise)) "first release refused"
  check (answered (← top.invoke noise)) "second release refused"
  let loss ← renyiLossAt2 top
  check (reason (← top.invoke noise) == some .exhausted) "a release past the budget was admitted"
  check ((← renyiLossAt2 top) == loss) "a refused release was counted"
  return loss

/-- A Rényi filter at order 4 with ε = 1/2. -/
def rFilter4 : PureCore.Measurement IntegerDomain IntegerMetric
    (OdometerQueryable Leaf Int (Metric.Distance IntegerMetric)) :=
  makePrivacyFilter odometer (1 : Nat) (.renyiDP (Numerics.roundUp 4) (1/2) 0)

private theorem order2 : FloatLib.Floats.Formats.BinaryInterchange.Model.toRat?
    (Numerics.roundUp 2) = some 2 := by decide +kernel

/-- A compositor that charges each child its Rényi cost at order 2, with
    ε = 1. A filter built at order 4 certifies ε at every order up to 4, so
    it is charged 1/2 here: two fit and a third does not. -/
def renyiHost : PureCore.Measurement IntegerDomain IntegerMetric
    (Queryable (PureCore.Measurement IntegerDomain IntegerMetric
      (OdometerQueryable Leaf Int (Metric.Distance IntegerMetric)))
      (OdometerQueryable Leaf Int (Metric.Distance IntegerMetric))) :=
  makeAdaptiveComposition integerDomain integerMetric trivial
    ((zcdpFilter (1, 0) (by norm_num)).toRenyiAccountant (Numerics.roundUp 2) 2 order2 (by norm_num))
    (1 : Nat)

def renyiHostSession : IO Unit := do
  let (fill, _) ← entropy 4096
  let top ← invokeWith (.ofFill fill) Host.none renyiHost (input 3)
  let .ok f ← top.eval rFilter4 | throw (IO.userError "a filter at order 4 was refused")
  -- Laplace with ε = 1/4 is ρ = 1/32 zCDP, which costs 1/8 at order 4.
  check (answered (← f.invoke (laplace 4 1 (by decide) (by decide)))) "the child filter refused a release"
  check (answered (← top.eval rFilter4)) "a second filter at order 4 was refused"
  check (reason (← top.eval rFilter4) == some .refused) "a third filter at order 4 was admitted"

/-- A Rényi filter at order 4 with ε = 3/2. -/
def rFilter4Wide : PureCore.Measurement IntegerDomain IntegerMetric
    (OdometerQueryable Leaf Int (Metric.Distance IntegerMetric)) :=
  makePrivacyFilter odometer (1 : Nat) (.renyiDP (Numerics.roundUp 4) (3/2) 0)

/-- Pure DP caps the Rényi cost: Laplace with ε = 1 costs min(1, 1²·4/2) = 1
    at order 4, so one release fits in ε = 3/2, where the zCDP route alone
    (cost 2) would refuse it, and a second does not. -/
def renyiPureSession : IO Unit := do
  let (fill, _) ← entropy 4096
  let top ← invokeWith (.ofFill fill) Host.none rFilter4Wide (input 3)
  check (answered (← top.invoke noise)) "a release costing ε at order 4 was refused"
  check (reason (← top.invoke noise) == some .exhausted) "a second release past the budget was admitted"

/-- Discrete Gaussian with scale 1, a zCDP release with no pure-DP bound. -/
def gauss : Leaf := gaussian 1 1 (by decide) (by decide)

/-- A zCDP filter at ρ = 1. -/
def zFilter : PureCore.Measurement IntegerDomain IntegerMetric
    (OdometerQueryable Leaf Int (Metric.Distance IntegerMetric)) :=
  makePrivacyFilter odometer (1 : Nat) (.zCDP 1 0)

/-- A filter does not convert between kinds: a zCDP release is rejected by
    the pure-DP filter, and admitted by a zCDP one. -/
def kindSession : IO Unit := do
  let (fill, _) ← entropy 4096
  let top ← invokeWith (.ofFill fill) Host.none filter (input 3)
  check (!answered (← top.invoke gauss)) "the pure-DP filter admitted a zCDP release"
  let z ← invokeWith (.ofFill fill) Host.none zFilter (input 3)
  check (answered (← z.invoke gauss)) "the zCDP filter refused a zCDP release"

/-- A bare odometer is released without a budget and reports its loss. -/
def odometerSession : IO Unit := do
  let (fill, _) ← entropy 4096
  let top ← invokeOdometerWith (.ofFill fill) Host.none odometer (input 3)
  check ((← pureLoss top 1) == some 0) "odometer loss before any release"
  for _ in [0:3] do
    check (answered (← top.invoke wide)) "the odometer refused a release"
  check ((← pureLoss top 1) == some 9) "odometer loss after three releases"
  check ((← pureLoss top 2) == some 18) "odometer loss at distance 2"

/-- The exported entry point draws from the system source. -/
def system : IO Unit := do
  let top ← invoke outer (input 3)
  let .ok child ← top.eval _root_.inner | throw (IO.userError "outer refused")
  check (answered (← child.eval noise)) "inner refused"

#eval do
  let x ← chunkInvariance
  system
  let (a, b) ← nested
  poison
  let h ← hostCalls
  let m ← mixedSession
  hostFailure
  refusedFailure
  let t ← transformationSession
  filterSession
  wideSession
  odometerSession
  IO.println s!"RENYI_LOSS {repr (← renyiSession)}"
  renyiHostSession
  renyiPureSession
  kindSession
  let pairs ← (List.range 20).mapM session
  check (pairs.any (· != pairs.head!)) "every session agreed"
  IO.println s!"PURE_RUNTIME_OK {x} {a} {b} {h} {m} {t} {pairs.take 5}"
