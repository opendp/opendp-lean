module

public import OpenDP.ConcurrentDP

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- Only child creation incurs a cost. Retain the creation sequence in
    reverse chronological order, as required by the existing budget replay. -/
def concurrentSpawnHistory :
    History (ConcurrentQuery I Q) (ConcurrentAnswer A) → History I (Option Unit)
  | [] => []
  | (.inl i,_)::h => (i,some ())::concurrentSpawnHistory h
  | (.inr _,_)::h => concurrentSpawnHistory h

/-- An uncapped parent accepts each creation. A successful replay under
    the cap of those same creations yields exactly the same local
    histories as the uncapped execution. -/
theorem concurrentReplay_of_spawnReplay (admit : R → I → Option R) (initial : R)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (hs : List (I × History Q A)) (r : R)
    (hu : concurrentReplay (fun (_ : Unit) (_ : I) => some ()) () h = some ((),hs))
    (hc : replayBudget admit initial (concurrentSpawnHistory h) = some r) :
    concurrentReplay admit initial h = some (r,hs) := by
  induction h generalizing hs r with
  | nil =>
    change some ((),[]) = some ((),hs) at hu
    change some initial = some r at hc
    cases hu
    cases hc
    rfl
  | cons qa h ih =>
    obtain ⟨q,a⟩ := qa
    rw [concurrentReplay] at hu
    cases he : concurrentReplay (fun (_ : Unit) (_ : I) => some ()) () h with
    | none => simp [he] at hu
    | some s =>
      obtain ⟨u,localHistories⟩ := s
      cases u
      rw [he] at hu
      change concurrentReplayStep (fun (_ : Unit) (_ : I) => some ()) ((),localHistories) q a =
        some ((),hs) at hu
      cases q with
      | inl i =>
        change (replayBudget admit initial (concurrentSpawnHistory h)).bind (fun prev => admit prev i) =
          some r at hc
        cases hp : replayBudget admit initial (concurrentSpawnHistory h) with
        | none => simp [hp] at hc
        | some prev =>
          rw [hp] at hc
          have ha : admit prev i = some r := hc
          have hi := ih localHistories prev he hp
          cases a with
          | none => simp [concurrentReplayStep] at hu
          | some a =>
            cases a with
            | inr a => simp [concurrentReplayStep] at hu
            | inl k =>
              by_cases hk : k = localHistories.length
              · simp only [concurrentReplayStep,ite_eq_left hk] at hu
                cases hu
                simp [concurrentReplay,hi,concurrentReplayStep,ha,hk]
              · simp [concurrentReplayStep,hk] at hu
      | inr kq =>
        obtain ⟨k,q⟩ := kq
        have hi := ih localHistories r he hc
        rw [concurrentReplay,hi]
        change concurrentReplayStep admit (r,localHistories) (.inr (k,q)) a = some (r,hs)
        cases hk : localHistories[k]? with
        | none =>
          cases a with
          | none =>
            simp only [concurrentReplayStep,hk] at hu
            cases hu
            simp [concurrentReplayStep,hk]
          | some a => simp [concurrentReplayStep,hk] at hu
        | some e =>
          obtain ⟨i,g⟩ := e
          cases a with
          | none => simp [concurrentReplayStep,hk] at hu
          | some a =>
            cases a with
            | inl a => simp [concurrentReplayStep,hk] at hu
            | inr a =>
              simp only [concurrentReplayStep,hk] at hu
              cases hu
              simp [concurrentReplayStep,hk]

/-- The two executions have identical transcript mass on a public
    transcript that can be replayed with the cap. -/
theorem concurrent_odometer_view_eq (child : I → Protocol X Q A)
    (admit : R → I → Option R) (initial : R) (x : X)
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat)
    (out : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (hs : List (I × History Q A)) (r : R)
    (hu : concurrentReplay (fun (_ : Unit) (_ : I) => some ()) () out = some ((),hs))
    (hc : replayBudget admit initial (concurrentSpawnHistory out) = some r) :
    (concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view x analyst n out =
      (concurrentProtocol child admit initial).view x analyst n out := by
  classical
  have hr := concurrentReplay_of_spawnReplay admit initial out hs r hu hc
  by_cases hl : transcriptLeaf analyst n [] out
  · rw [Protocol.view_at_prefix _ x analyst n out hl,
      Protocol.view_at_prefix _ x analyst n out hl,
      concurrent_prefixWeight_eq,concurrent_prefixWeight_eq]
    simp [concurrentPrefixProduct,hu,hr]
  · change (concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).prefixRun
      x analyst n [] out = (concurrentProtocol child admit initial).prefixRun x analyst n [] out
    rw [Protocol.prefixRun_leaf,Protocol.prefixRun_leaf]
    simp [hl]

/-- Censoring to a public set of cap-fitting transcripts yields identical
    normalized laws. This transports all postprocessing-closed filter
    guarantees to the ex-post odometer statement. -/
theorem concurrent_odometer_censored_eq (child : I → Protocol X Q A)
    (admit : R → I → Option R) (initial : R) (x : X)
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat)
    (event : History (ConcurrentQuery I Q) (ConcurrentAnswer A) → Bool)
    (hevent : ∀ out, event out = true → ∃ hs r,
      concurrentReplay (fun (_ : Unit) (_ : I) => some ()) () out = some ((),hs) ∧
      replayBudget admit initial (concurrentSpawnHistory out) = some r) :
    ((concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view x analyst n).push
      (fun out => if event out then some out else none) =
    ((concurrentProtocol child admit initial).view x analyst n).push
      (fun out => if event out then some out else none) := by
  classical
  let p := (concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view x analyst n
  let q := (concurrentProtocol child admit initial).view x analyst n
  have hpoint (out : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) (he : event out = true) :
      p out = q out := by
    obtain ⟨hs,r,hu,hc⟩ := hevent out he
    exact concurrent_odometer_view_eq child admit initial x analyst n out hs r hu hc
  exact Law.censored_eq_of_point p q
    (Protocol.view_probability _ x analyst n) (Protocol.view_probability _ x analyst n)
    event hpoint

/-- Reuse the scalar odometer's exact cost replay: only the spawn
    subsequence contributes to the realized expenditure. -/
theorem concurrent_scalarSpawnReplay_of_fits (cost : I → Rat × Rat) (budget : Rat × Rat)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (hc : ∀ i, 0 ≤ (cost i).1 ∧ 0 ≤ (cost i).2 ∧ (cost i).2 ≤ 1)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (he : (scalarMixtureTotal ((concurrentSpawnHistory h).map fun qa => cost qa.1)).1 ≤ budget.1)
    (hd : (scalarMixtureTotal ((concurrentSpawnHistory h).map fun qa => cost qa.1)).2 ≤ budget.2) :
    ∃ r, replayBudget (fun r i => scalarBudgetCharge r (cost i)) budget (concurrentSpawnHistory h) =
      some r := by
  have hn : ∀ qa ∈ concurrentSpawnHistory h, qa.2 ≠ none := by
    clear he hd
    induction h with
    | nil => simp [concurrentSpawnHistory]
    | cons qa rest ih =>
      obtain ⟨q,a⟩ := qa
      cases q with
      | inl i =>
        intro qa hqa
        simp only [concurrentSpawnHistory,List.mem_cons] at hqa
        rcases hqa with rfl | hqa
        · simp
        · exact ih qa hqa
      | inr kq => exact ih
  obtain ⟨r,hr,_⟩ := scalarReplay_of_fits (fun i => some (cost i)) cost budget
    (concurrentSpawnHistory h) (fun qa hqa => ⟨hn qa hqa,rfl,hc qa.1⟩) hb he hd
  exact ⟨r,hr⟩

/-- The uncapped concurrent odometer inherits the capped filter's
    postprocessing-closed guarantee on the censored transcript.
    No uniform guarantee is asserted at a random, realized cap. -/
theorem concurrent_odometer_mixture_of_filter (child : I → Protocol X Q A)
    (admit : R → I → Option R) (initial : R) (x y : X)
    (d : Rat)
    (H : Law (History (ConcurrentQuery I Q) (ConcurrentAnswer A)) →
      Law (History (ConcurrentQuery I Q) (ConcurrentAnswer A)) → Prop)
    (K : Law (Option (History (ConcurrentQuery I Q) (ConcurrentAnswer A))) →
      Law (Option (History (ConcurrentQuery I Q) (ConcurrentAnswer A))) → Prop)
    (hfilter : (concurrentProtocol child admit initial).StrongMixture x y d H)
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat)
    (event : History (ConcurrentQuery I Q) (ConcurrentAnswer A) → Bool)
    (hevent : ∀ out, event out = true → ∃ hs r,
      concurrentReplay (fun (_ : Unit) (_ : I) => some ()) () out = some ((),hs) ∧
      replayBudget admit initial (concurrentSpawnHistory out) = some r)
    (hpost : ∀ p q, p.IsProbability → q.IsProbability → H p q →
      K (p.push (fun out => if event out then some out else none))
        (q.push (fun out => if event out then some out else none))) :
    WithMixture d
      (((concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view x analyst n).push
        (fun out => if event out then some out else none))
      (((concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view y analyst n).push
        (fun out => if event out then some out else none)) K := by
  rw [concurrent_odometer_censored_eq child admit initial x analyst n event hevent,
    concurrent_odometer_censored_eq child admit initial y analyst n event hevent]
  let p := concurrentProtocol child admit initial
  exact WithMixture.push d (p.view x analyst n) (p.view y analyst n)
    (fun out => if event out then some out else none) H K
    (Protocol.StrongMixture.view p x y d H hfilter analyst n)
    (p.view_probability x analyst n) (p.view_probability y analyst n) hpost

/-- Ex-post scalar approximate Rényi / zCDP bound. Restrict the event
    to valid routing histories whose realized creation costs fit the
    public cap. Interleaving queries is unrestricted. -/
theorem concurrent_scalarOdometerRenyi (child : I → Protocol X Q A) (x y : X)
    (order : J → ℝ) (reverse : J → Bool) (weight : J → ℝ)
    (ha : ∀ j, 1 < order j) (hw : ∀ j, 0 ≤ weight j)
    (cost : I → Rat × Rat) (budget : Rat × Rat)
    (hc : ∀ i, 0 ≤ (cost i).1 ∧ 0 ≤ (cost i).2 ∧ (cost i).2 ≤ 1)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ i, (child i).StrongMixture x y (cost i).2
      (IndexedRenyiBound order reverse
        (fun j => ENNReal.ofReal (Real.exp (((cost i).1 : ℝ)*weight j)))))
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat)
    (event : History (ConcurrentQuery I Q) (ConcurrentAnswer A) → Bool)
    (hevent : ∀ out, event out = true →
      (∃ hs, concurrentReplay (fun (_ : Unit) (_ : I) => some ()) () out = some ((),hs)) ∧
      (scalarMixtureTotal ((concurrentSpawnHistory out).map fun qa => cost qa.1)).1 ≤ budget.1 ∧
      (scalarMixtureTotal ((concurrentSpawnHistory out).map fun qa => cost qa.1)).2 ≤ budget.2) :
    WithMixture budget.2
      (((concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view x analyst n).push
        (fun out => if event out then some out else none))
      (((concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view y analyst n).push
        (fun out => if event out then some out else none))
      (IndexedRenyiBound order reverse (fun j => ENNReal.ofReal (Real.exp ((budget.1 : ℝ)*weight j)))) := by
  refine concurrent_odometer_mixture_of_filter child (fun r i => scalarBudgetCharge r (cost i))
    budget x y budget.2
    (IndexedRenyiBound order reverse (fun j => ENNReal.ofReal (Real.exp ((budget.1 : ℝ)*weight j)))) _
    (concurrent_scalarRenyiFilter child x y order reverse weight ha hw cost budget hb hcost)
    analyst n event ?_ ?_
  · intro out he
    obtain ⟨⟨hs,hhs⟩,he,hd⟩ := hevent out he
    obtain ⟨r,hr⟩ := concurrent_scalarSpawnReplay_of_fits cost budget out hc hb he hd
    exact ⟨hs,r,hhs,hr⟩
  · intro p q hp hq hh
    exact IndexedRenyiBound.push order reverse _ ha p q hp hq hh _

/-- Approximate-DP ex-post guarantee, obtained from the same censored
    normalized law. -/
theorem concurrent_scalarOdometerDP (child : I → Protocol X Q A) (x y : X)
    (cost : I → Rat × Rat) (budget : Rat × Rat)
    (hc : ∀ i, 0 ≤ (cost i).1 ∧ 0 ≤ (cost i).2 ∧ (cost i).2 ≤ 1)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ i, (child i).StrongMixture x y (cost i).2
      (PureRatioBound (ENNReal.ofReal (Real.exp ((cost i).1 : ℝ)))))
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat)
    (event : History (ConcurrentQuery I Q) (ConcurrentAnswer A) → Bool)
    (hevent : ∀ out, event out = true →
      (∃ hs, concurrentReplay (fun (_ : Unit) (_ : I) => some ()) () out = some ((),hs)) ∧
      (scalarMixtureTotal ((concurrentSpawnHistory out).map fun qa => cost qa.1)).1 ≤ budget.1 ∧
      (scalarMixtureTotal ((concurrentSpawnHistory out).map fun qa => cost qa.1)).2 ≤ budget.2) :
    ApproxDPBound budget.1 budget.2
      (((concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view x analyst n).push
        (fun out => if event out then some out else none))
      (((concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view y analyst n).push
        (fun out => if event out then some out else none)) := by
  apply WithMixture.approxDP_of_pureRatio _ _ _ _ ?_ hb.2.2
  refine concurrent_odometer_mixture_of_filter child (fun r i => scalarBudgetCharge r (cost i))
    budget x y budget.2 (PureRatioBound (ENNReal.ofReal (Real.exp (budget.1 : ℝ)))) _
    (concurrent_scalarDPFilter child x y cost budget hb hcost) analyst n event ?_ ?_
  · intro out he
    obtain ⟨⟨hs,hhs⟩,he,hd⟩ := hevent out he
    obtain ⟨r,hr⟩ := concurrent_scalarSpawnReplay_of_fits cost budget out hc hb he hd
    exact ⟨hs,r,hhs,hr⟩
  · intro p q _ _ hh
    exact PureRatioBound.push _ p q hh _

end OpenDP
