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

/-- Execute the prescribed startup requests, retaining the post-startup
    state together with the reverse-chronological prefix. -/
noncomputable def Protocol.runStartup (p : Protocol X Q A) (x : X) :
    List Q → p.State → History Q A → Law (p.State × History Q A)
  | [], s, h => Law.dirac (s,h)
  | q::qs, s, h => (p.step x s q).bind fun (t,a) => p.runStartup x qs t ((q,a)::h)

private theorem Protocol.runStartup_support (p : Protocol X Q A) (x : X)
    (qs : List Q) (s : p.State) (h : History Q A) (out : p.State × History Q A)
    (live : p.runStartup x qs s h out ≠ 0) : out.2.length = h.length + qs.length := by
  induction qs generalizing s h with
  | nil =>
    by_cases eq : (s,h) = out
    · simp [← eq]
    · exact False.elim (live (by simp [Protocol.runStartup,Law.dirac,Ne.symm eq]))
  | cons q qs ih =>
    by_contra bad
    apply live
    change (∑' a, p.step x s q a * p.runStartup x qs a.1 ((q,a.2)::h) out) = 0
    rw [← tsum_zero]
    apply tsum_congr
    intro a
    have zero : p.runStartup x qs a.1 ((q,a.2)::h) out = 0 := by
      by_contra nz
      have eq := ih a.1 ((q,a.2)::h) nz
      simp only [List.length_cons] at eq bad
      omega
    rw [zero,mul_zero]

private theorem Protocol.run_splitStartup (p : Protocol X Q A) (x : X)
    (requests : List Q) (initial : History Q A → B) (later : B → Analyst Q A)
    (pending : List Q) (n : Nat) (s : p.State) (h : History Q A)
    (suffix : requests.drop h.length = pending) :
    p.run x (startupAnalyst requests initial later) (pending.length+n) s h =
      (p.runStartup x pending s h).bind fun (t,pre) =>
        p.run x (startupAnalyst requests initial later) n t pre := by
  induction pending generalizing s h with
  | nil => simp only [List.length_nil,Nat.zero_add,Protocol.runStartup,Law.dirac_bind]
  | cons q qs ih =>
    have lt : h.length < requests.length := by
      have len := congrArg List.length suffix
      simp only [List.length_drop,List.length_cons] at len
      omega
    have head : requests[h.length] = q := by
      have eq := congrArg List.head? suffix
      simpa only [List.head?_drop,List.head?_cons,List.getElem?_eq_getElem lt,Option.some.injEq] using eq
    have next : requests.drop (h.length+1) = qs := by
      rw [← List.drop_drop,suffix]
      rfl
    simp only [List.length_cons,Protocol.runStartup,Law.bind_assoc]
    rw [show qs.length+1+n = (qs.length+n)+1 by omega,Protocol.run,
      startupAnalyst_during _ _ _ _ lt,head]
    apply congrArg (Law.bind (p.step x s q))
    funext a
    exact ih a.1 ((q,a.2)::h) next

/-- Joint law of the post-startup state and visible initialization. A
    startup marginal alone does not retain correlations needed by later calls. -/
noncomputable def Protocol.startupStateLaw (p : Protocol X Q A) (x : X)
    (requests : List Q) (initial : History Q A → B) : Law (B × p.State) :=
  ((p.init x).bind fun s => p.runStartup x requests s []).push fun (s,h) => (initial h.reverse,s)

/-- An untouched history suffix can be attached after a fixed startup script. -/
theorem Protocol.runStartup_frame (p : Protocol X Q A) (x : X)
    (qs : List Q) (s : p.State) (log frame : History Q A) :
    p.runStartup x qs s (log ++ frame) =
      (p.runStartup x qs s log).push fun (t,h) => (t,h ++ frame) := by
  induction qs generalizing s log with
  | nil => rw [Protocol.runStartup,Protocol.runStartup,Law.dirac_push]
  | cons q qs ih =>
    simp only [Protocol.runStartup, push_after_bind]
    apply congrArg (Law.bind (p.step x s q))
    funext a
    exact ih a.1 ((q,a.2)::log)

private theorem Protocol.runStartup_append (p : Protocol X Q A) (x : X)
    (first second : List Q) (s : p.State) (log : History Q A) :
    p.runStartup x (first ++ second) s log =
      (p.runStartup x first s log).bind fun (t,h) => p.runStartup x second t h := by
  induction first generalizing s log with
  | nil => simp only [List.nil_append,Protocol.runStartup,Law.dirac_bind]
  | cons q qs ih =>
    simp only [List.cons_append,Protocol.runStartup,Law.bind_assoc]
    apply congrArg (Law.bind (p.step x s q))
    funext a
    exact ih a.1 ((q,a.2)::log)

/-- Startup phases compose on the same state, without conditioning on an
    individual public result or exposing the raw intermediate logs. The
    phase decoders can themselves encode ordered lists or nested pairs. -/
theorem Protocol.startupStateLaw_append (p : Protocol X Q A) (x : X)
    (first second : List Q) (visible₁ : History Q A → B) (visible₂ : History Q A → C) :
    p.startupStateLaw x (first ++ second) (fun full =>
      let obs := startupObservation first.length visible₁ full.reverse
      (obs.1,visible₂ obs.2.reverse)) =
      (p.startupStateLaw x first visible₁).bind fun (b,s) =>
        (p.runStartup x second s []).push fun (t,h) => ((b,visible₂ h.reverse),t) := by
  unfold Protocol.startupStateLaw
  simp only [List.reverse_reverse,push_after_bind,Law.push_bind,Law.bind_assoc,Protocol.runStartup_append]
  apply congrArg (Law.bind (p.init x))
  funext s
  apply Law.bind_congr_support
  rintro ⟨t,pre⟩ live
  have len : pre.length = first.length := by simpa using p.runStartup_support x first s [] (t,pre) live
  rw [show pre = [] ++ pre by rfl, p.runStartup_frame x second t [],Law.push_comp]
  apply congrArg (Law.push (p.runStartup x second t []))
  funext a
  obtain ⟨u,h⟩ := a
  simp [← len,startupObservation_after]

#print axioms Protocol.runStartup_frame
#print axioms Protocol.runStartup_append
#print axioms Protocol.startupStateLaw_append

/-- The fixed prefix and a native one-shot startup can be compared at
    the joint state law. The continuation uses the resulting state and
    may choose its very first query based on the visible startup. -/
theorem Protocol.startupView_bind (p : Protocol X Q A) (x : X)
    (requests : List Q) (initial : History Q A → B) (later : B → Analyst Q A) (n : Nat) :
    p.startupView x requests initial later n =
      (p.startupStateLaw x requests initial).bind fun (b,s) => (p.run x (later b) n s []).push (b, ·) := by
  rw [Protocol.startupView,Protocol.startupStateLaw,Protocol.view,Law.push_bind,push_after_bind,Law.bind_assoc]
  apply congrArg (Law.bind (p.init x))
  funext s
  rw [p.run_splitStartup x requests initial later requests n s [] rfl,push_after_bind]
  apply Law.bind_congr_support
  rintro ⟨t,pre⟩ live
  have len := p.runStartup_support x requests s [] (t,pre) live
  simp only [List.length_nil,Nat.zero_add] at len
  change (p.run x (startupAnalyst requests initial later) n t pre).push _ = _
  rw [show pre = [] ++ pre by rfl, p.run_after_startup x requests initial later pre len t [] n, Law.push_comp]
  congr 1
  funext log
  simpa only [Function.comp_def,List.nil_append,← len] using startupObservation_after initial pre log

/-- After both phases, the analyst receives the two encoded observations
    together and continues from the state that produced them. At horizon
    zero this still includes both observations. -/
theorem Protocol.startupView_append (p : Protocol X Q A) (x : X)
    (first second : List Q) (visible₁ : History Q A → B) (visible₂ : History Q A → C)
    (later : B × C → Analyst Q A) (n : Nat) :
    p.startupView x (first ++ second) (fun full =>
      let obs := startupObservation first.length visible₁ full.reverse
      (obs.1,visible₂ obs.2.reverse)) later n =
      (p.startupStateLaw x first visible₁).bind fun (b,s) =>
        (p.runStartup x second s []).bind fun (t,h) =>
          let seen := (b,visible₂ h.reverse)
          (p.run x (later seen) n t []).push (seen, ·) := by
  rw [p.startupView_bind,p.startupStateLaw_append,Law.bind_assoc]
  apply congrArg (Law.bind (p.startupStateLaw x first visible₁))
  funext a
  rw [Law.push_bind]
  rfl

#print axioms Protocol.startupView_append

/-- Assemble a startup experiment and its conditional native call
    kernels. The startup premise is a joint law after state projection,
    not a family of equalities conditioned on individual visible answers.
    The local premises concern only live executions, not fabricated
    combinations of handles and worlds. -/
theorem Protocol.startupView_refinement (p : Protocol X Q A) (v : Protocol Y Q A)
    (x : X) (y : Y) (startup : Law (B × p.State)) (project : p.State → v.State)
    (requests : List Q) (initial : History Q A → B)
    (start : startup.push (fun (b,s) => (b,project s)) = v.startupStateLaw y requests initial)
    (valid : B → p.State → History Q A → Prop)
    (live : ∀ b s, startup (b,s) ≠ 0 → valid b s [])
    (step : ∀ b s h q, valid b s h →
      (p.step x s q).push (fun a => (project a.1,a.2)) = v.step y (project s) q)
    (closed : ∀ b s h q a, valid b s h → p.step x s q a ≠ 0 → valid b a.1 ((q,a.2)::h))
    (later : B → Analyst Q A) (n : Nat) :
    startup.bind (fun (b,s) => (p.run x (later b) n s []).push (b, ·)) =
      v.startupView y requests initial later n := by
  rw [v.startupView_bind,← start,Law.push_bind]
  apply Law.bind_congr_support
  rintro ⟨b,s⟩ hs
  change (p.run x (later b) n s []).push _ = (v.run y (later b) n (project s) []).push _
  rw [p.run_refinement_on v project x y (valid b) (step b) (closed b) (later b) n s [] (live b s hs)]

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
