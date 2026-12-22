module

public import OpenDP.PureCore.Concurrent
public import OpenDP.RosterLeaves

@[expose] public section

namespace OpenDP.PureCore

set_option warningAsError true

abbrev Map (T : Type) := T → Option PrivacyGuarantee

/-- An accounting policy over public costs. `sound` is the closure theorem,
    stated once for every child family and every ledger that carries the
    accountant's state: if each admission is a successful `charge` of the
    child's cost, and every admissible child satisfies the interactive
    contract at its guarantee, the concurrent composite satisfies it at
    `guarantee`. Nothing here reads a sampler, an input or a child's
    realized expenditure. -/
structure Accountant where
  Cost : Type
  State : Type
  Report : Type
  initial : State
  cost : PrivacyGuarantee → Option Cost
  charge : State → Cost → Option State
  total : List Cost → Report
  guarantee : PrivacyGuarantee
  nonempty : GuaranteeNonempty guarantee
  sound : ∀ {I R X A : Type} {Q : Type} (child : I → Protocol X Q A) (x y : X)
    (g : I → Option PrivacyGuarantee) (admit : R → I → Option R) (start : R) (project : R → State),
    project start = initial →
    (∀ r i next, admit r i = some next → ∃ gi c, g i = some gi ∧ cost gi = some c ∧
      charge (project r) c = some (project next)) →
    (∀ i gi, g i = some gi → CanAdmit admit i → RosterLeafPrivacy (child i) x y gi) →
    RosterLeafPrivacy (concurrentProtocol child admit start) x y guarantee

/-- The ledger keeps the accountant state and every admitted map. -/
abbrev Accountant.Ledger (a : Accountant) (T : Type) := a.State × List (Map T)

def Accountant.ledger (a : Accountant) (T : Type) : a.Ledger T := (a.initial, [])

/-- Reserve the accepted map, not just its charge at the calibration distance. -/
def Accountant.admit (a : Accountant) (d : T) (s : a.Ledger T) (map : Map T) :
    Option (a.Ledger T) := do
  let c ← (map d).bind a.cost
  let next ← a.charge s.1 c
  return (next, map :: s.2)

theorem Accountant.admit_charge (a : Accountant) (d : T) (s next : a.Ledger T) (map : Map T)
    (h : a.admit d s map = some next) :
    ∃ g c, map d = some g ∧ a.cost g = some c ∧ a.charge s.1 c = some next.1 := by
  cases hm : map d with
  | none => simp [Accountant.admit, hm] at h
  | some g =>
    cases hc : a.cost g with
    | none => simp [Accountant.admit, hm, hc] at h
    | some c =>
      cases hr : a.charge s.1 c with
      | none => simp [Accountant.admit, hm, hc, hr] at h
      | some r =>
        simp [Accountant.admit, hm, hc, hr] at h
        subst next
        exact ⟨g, c, rfl, hc, hr⟩

/-- A report evaluates only admitted maps and fails if one does not
    advertise a cost at the requested distance. -/
def Accountant.report (a : Accountant) (s : a.Ledger T) (d : T) : Option a.Report :=
  (s.2.reverse.mapM fun (map : Map T) => (map d).bind a.cost).map a.total

/-- The report served by a handle. Distances outside the composite's
    advertised map are refused by the same predicate the map uses. -/
def Accountant.reportAt (a : Accountant) (covers : T → Bool) (s : a.Ledger T) (d : T) :
    Option a.Report :=
  if covers d then a.report s d else none

/-- Reconstruct only the public portion of a logical prefix, using the
    same admission transition as the machine. -/
def Accountant.replay (a : Accountant) (calibration : T) (maps : I → Map T)
    (history : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) :
    Option (ConcurrentReplayState I Q A (a.Ledger T)) :=
  concurrentReplay (fun s i => a.admit calibration s (maps i)) (a.ledger T) history

/-- Every registry state reachable after a public history carries exactly
    the accounting state that replaying that history's admissions yields.
    A handle's ledger is therefore public postprocessing of its transcript. -/
theorem concurrent_state_replay (child : I → Protocol X Q A) (admit : R → I → Option R)
    (initial : R) (x : X) (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (s : ConcurrentState child R)
    (reached : (concurrentProtocol child admit initial).prefixState x h s ≠ 0) :
    ∃ ids, concurrentReplay admit initial h = some (s.1, ids) := by
  classical
  let f : ConcurrentState child R → ENNReal := fun t =>
    if ∃ ids, concurrentReplay admit initial h = some (t.1, ids) then 0 else 1
  have zero := concurrent_prefix_expectation child admit initial x h f
  have rhs : replayExpectation child x (concurrentReplay admit initial h) f = 0 := by
    cases hr : concurrentReplay admit initial h with
    | none => rfl
    | some rs =>
      obtain ⟨r,ids⟩ := rs
      simp [replayExpectation, f, hr]
  rw [rhs, tsum_eq_zero_iff] at zero
  by_contra missing
  have term := zero s
  simp only [f, missing, ite_false, mul_one] at term
  exact reached term

/-- The served report equals the report of the replayed ledger. -/
theorem Accountant.reportAt_replay (a : Accountant) (calibration : T) (covers : T → Bool)
    (maps : I → Map T) (child : I → Protocol X Q A) (x : X)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (s : ConcurrentState child (a.Ledger T))
    (reached : (concurrentProtocol child (fun l i => a.admit calibration l (maps i))
      (a.ledger T)).prefixState x h s ≠ 0) (d : T) :
    ∃ ids, a.replay calibration maps h = some (s.1, ids) ∧
      a.reportAt covers s.1 d = ((a.replay calibration maps h).bind
        fun r => a.reportAt covers r.1 d) := by
  obtain ⟨ids, hr⟩ := concurrent_state_replay child _ _ x h s reached
  exact ⟨ids, hr, by simp [Accountant.replay] at hr ⊢; simp [hr]⟩

/-- Concurrent composition for any accountant and any small family of
    checked children. The catalogue is available to the analyst, but the
    accountant sees only the public map. -/
def compose [Domain D] [Metric K] [MetricSpace D K]
    (domain : D) (metric : K) (compatible : MetricSpace.compatible domain metric)
    (calibration : Metric.Distance K) (covers : Metric.Distance K → Bool)
    (atCalibration : covers calibration = true)
    (covers_sound : ∀ d x y, covers d = true → MetricSpace.close domain metric x y d →
      MetricSpace.close domain metric x y calibration)
    (a : Accountant) (catalogue : I → OnSpace domain metric Q A) :
    InteractiveMeasurement D K (ConcurrentQuery I Q) (ConcurrentAnswer A) where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := compatible
  machine := concurrentMachine (fun i => (catalogue i).machine)
    (fun s i => a.admit calibration s (catalogue i).val.map) (a.ledger _)
  map d := if covers d then some a.guarantee else none
  advertised d out h := by
    split at h
    · cases Option.some.inj h
      exact a.nonempty
    · contradiction
  calibrated := ⟨calibration, a.guarantee, by simp [atCalibration]⟩
  private' x y d out close h := by
    split at h
    next covered =>
      cases Option.some.inj h
      have near := covers_sound d x.val y.val covered close
      apply InteractivePrivacy.of_views (concurrentMachine_view _ _ _ x)
        (concurrentMachine_view _ _ _ y)
      exact a.sound _ x y (fun i => (catalogue i).val.map calibration) _ _ Prod.fst rfl
        (fun r i next h => a.admit_charge calibration r next _ h)
        (fun i gi hg _ => (catalogue i).private' x y calibration gi near hg)
    next => contradiction

end OpenDP.PureCore
