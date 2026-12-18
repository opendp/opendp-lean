module

public import OpenDP.Protocols

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Split the reverse-chronological protocol history into the initial
    observations and the reverse-chronological continuation. The initial
    extractor sees the fixed prefix in execution order. -/
def startupObservation (prefixLength : Nat) (initial : History Q A → B)
    (history : History Q A) : B × History Q A :=
  let n := history.length - prefixLength
  (initial (history.drop n).reverse, history.take n)

/-- The implementation's public startup work is represented by a fixed
    query prefix. Only after that prefix does the caller choose requests,
    using both the initial observation and subsequent answers. -/
def startupAnalyst (requests : List Q) (initial : History Q A → B) (later : B → Analyst Q A) :
    Analyst Q A := fun history =>
  if h : history.length < requests.length then some requests[history.length]
  else
    let observed := startupObservation requests.length initial history
    later observed.1 observed.2

theorem startupAnalyst_during (requests : List Q) (initial : History Q A → B)
    (later : B → Analyst Q A) (history : History Q A) (h : history.length < requests.length) :
    startupAnalyst requests initial later history = some requests[history.length] := by
  simp [startupAnalyst,h]

theorem startupObservation_after (initial : History Q A → B) (pre later : History Q A) :
    startupObservation pre.length initial (later ++ pre) = (initial pre.reverse,later) := by
  simp [startupObservation]

theorem startupAnalyst_after (requests : List Q) (initial : History Q A → B)
    (later : B → Analyst Q A) (pre log : History Q A) (len : pre.length = requests.length) :
    startupAnalyst requests initial later (log ++ pre) = later (initial pre.reverse) log := by
  have done : ¬ (log ++ pre).length < requests.length := by simp [← len]
  rw [startupAnalyst,dite_eq_right done,← len,startupObservation_after]

private theorem push_after_bind (l : Law S) (f : S → Law A) (g : A → B) :
    (l.bind f).push g = l.bind (fun s => (f s).push g) := by
  classical
  funext b
  unfold Law.push Law.bind
  calc
    _ = ∑' a, ∑' s, l s * (if g a = b then f s a else 0) := by
      apply tsum_congr
      intro a
      by_cases ha : g a = b <;> simp [ha]
    _ = _ := by rw [tsum_comm]; simp only [ENNReal.tsum_mul_left]

/-- Once startup is finished, continuation uses the same protocol state
    and the analyst selected by the initial observation. The old prefix
    is retained in the complete history, not replayed. -/
theorem Protocol.run_after_startup (p : Protocol X Q A) (x : X) (requests : List Q)
    (initial : History Q A → B) (later : B → Analyst Q A) (pre : History Q A)
    (len : pre.length = requests.length) (s : p.State) (log : History Q A) (n : Nat) :
    p.run x (startupAnalyst requests initial later) n s (log ++ pre) =
      (p.run x (later (initial pre.reverse)) n s log).push (· ++ pre) := by
  induction n generalizing s log with
  | zero => rw [Protocol.run,Protocol.run,Law.dirac_push]
  | succ n ih =>
    rw [Protocol.run,Protocol.run,startupAnalyst_after _ _ _ _ _ len]
    cases later (initial pre.reverse) log with
    | none => rw [Law.dirac_push]
    | some q =>
      rw [push_after_bind]
      apply congrArg (Law.bind (p.step x s q))
      funext a
      exact ih a.1 ((q,a.2)::log)

/-- The caller sees the prefix at horizon zero. Horizons count only
    subsequent calls; the prefix uses the existing protocol machinery. -/
noncomputable def Protocol.startupView (p : Protocol X Q A) (x : X)
    (requests : List Q) (initial : History Q A → B) (later : B → Analyst Q A) (n : Nat) :
    Law (B × History Q A) :=
  (p.view x (startupAnalyst requests initial later) (requests.length+n)).push
    (startupObservation requests.length initial)

private theorem run_congr_bounded (p : Protocol X Q A) (x : X) (first second : Analyst Q A)
    (n : Nat) (s : p.State) (history : History Q A)
    (agree : ∀ log, log.length < history.length+n → first log = second log) :
    p.run x first n s history = p.run x second n s history := by
  induction n generalizing history s with
  | zero => rfl
  | succ n ih =>
    rw [Protocol.run,Protocol.run,agree history (by omega)]
    cases second history with
    | none => rfl
    | some q =>
      apply congrArg (Law.bind (p.step x s q))
      funext a
      apply ih
      intro log hl
      apply agree
      simp only [List.length_cons] at hl
      omega

/-- At horizon zero there is no influence from the caller's continuation,
    but the startup queries have already run and their observations remain. -/
theorem Protocol.startupView_zero (p : Protocol X Q A) (x : X)
    (requests : List Q) (initial : History Q A → B) (later : B → Analyst Q A) :
    p.startupView x requests initial later 0 =
      (p.view x (fun h => requests[h.length]?) requests.length).push
        (startupObservation requests.length initial) := by
  unfold Protocol.startupView
  rw [Nat.add_zero]
  congr 1
  unfold Protocol.view
  apply congrArg (Law.bind (p.init x))
  funext s
  apply run_congr_bounded
  intro log h
  simp only [List.length_nil,Nat.zero_add] at h
  rw [startupAnalyst_during _ _ _ _ h,List.getElem?_eq_getElem h]

/-- Turning a fixed startup prefix into its initial observation preserves
    every field of the original guarantee. -/
theorem Protocol.TranscriptPrivate.startupView {p : Protocol X Q A} {x y : X} {g : PrivacyGuarantee}
    (h : p.TranscriptPrivate x y g) (requests : List Q) (initial : History Q A → B)
    (later : B → Analyst Q A) (n : Nat) :
    g.Holds (p.startupView x requests initial later n) (p.startupView y requests initial later n) := by
  unfold Protocol.startupView
  exact g.push_sound _ _ _ (h _ _) (p.view_probability x _ _) (p.view_probability y _ _)

end OpenDP
