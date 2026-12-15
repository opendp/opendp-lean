module

public import OpenDP.ConcurrentDP

@[expose] public section

open scoped ENNReal

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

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

/-- Replay the public spawn sequence into a list, in newest-first order. -/
theorem concurrentSpawnHistory_collect
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) :
    replayBudget (fun (r : List I) i => some (i::r)) [] (concurrentSpawnHistory h) =
      some ((concurrentSpawnHistory h).map Prod.fst) := by
  induction h with
  | nil => rfl
  | cons qa rest ih =>
    obtain ⟨q,a⟩ := qa
    cases q with
    | inl i =>
      simp [concurrentSpawnHistory,replayBudget,ih]
    | inr kq => exact ih

/-- The hidden registry has exactly the spawned identities, in the
    opposite chronological order to the public transcript. -/
theorem concurrentSpawnHistory_ids
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) (hs : List (I × History Q A))
    (hu : concurrentReplay (fun (_ : Unit) (_ : I) => some ()) () h = some ((),hs)) :
    (concurrentSpawnHistory h).map Prod.fst = (hs.map Prod.fst).reverse := by
  have hr := concurrentReplay_of_spawnReplay (fun (r : List I) i => some (i::r))
    [] h hs _ hu (concurrentSpawnHistory_collect h)
  exact concurrentReplay_invariant (fun (r : List I) i => some (i::r)) []
    (fun r ids => r = ids.reverse) rfl (by
      intro r ids i next he ha
      have hn : i::r = next := Option.some.inj ha
      subst next
      simp [he]) h _ hs hr

theorem concurrentSpawnHistory_product (f : I → ℝ≥0∞)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) (hs : List (I × History Q A))
    (hu : concurrentReplay (fun (_ : Unit) (_ : I) => some ()) () h = some ((),hs)) :
    ((concurrentSpawnHistory h).map fun e => f e.1).prod =
      (hs.map fun e => f e.1).prod := by
  have he := congrArg (fun ids : List I => (ids.map f).prod)
    (concurrentSpawnHistory_ids h hs hu)
  simpa only [List.map_reverse,List.prod_reverse,List.map_map,Function.comp_def] using he

/-- The declared cost factor is charged once per spawn, not per
    subsequent query. Repeated occurrences of the same identity are
    distinct independent children. -/
noncomputable def concurrentRealizedFactor (cost : I → ℝ≥0∞)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) : ℝ≥0∞ :=
  ((concurrentSpawnHistory h).map fun e => cost e.1).prod

private theorem listProd_mul (l : List B) (f g : B → ℝ≥0∞) :
    (l.map f).prod * (l.map g).prod = (l.map fun a => f a*g a).prod := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons,List.prod_cons]
    calc
      _ = (f a*g a)*((rest.map f).prod*(rest.map g).prod) := by ac_rfl
      _ = _ := by rw [ih]

private theorem listProd_le (l : List B) (f g : B → ℝ≥0∞)
    (h : ∀ b, f b ≤ g b) : (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih => exact mul_le_mul' (h b) ih

/-- Exact directional Rényi odometer inequality for arbitrary
    interleavings of capped interactive children. The inverse moment
    cost is paid once at creation. The number of children need not
    have a public bound. -/
theorem concurrent_odometer_weightedRenyi (child : I → Protocol X Q A) (x y : X)
    (alpha : ℝ) (ha : 1 < alpha) (cost : I → ℝ≥0∞)
    (weight : I → ℝ≥0∞) (hw : ∀ i, weight i * cost i ≤ 1)
    (hcost : ∀ i analyst n, (∑' out,
      (child i).view x analyst n out^alpha *
      (child i).view y analyst n out^(1-alpha)) ≤ cost i)
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    (∑' out, concurrentRealizedFactor weight out *
      ((concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view x analyst n out^alpha *
        (concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view y analyst n out^(1-alpha))) ≤ 1 := by
  let V : I → History Q A → ℝ≥0∞ := fun i h =>
    weight i*prefixPotential ((child i).renyiPrefixScore x y alpha) h
  have hV0 (i : I) : V i [] ≤ 1 := by
    calc
      _ ≤ weight i*cost i := mul_le_mul' le_rfl
        ((child i).renyiPrefixPotential_initial x y alpha ha (cost i) (hcost i))
      _ ≤ 1 := hw i
  have hVstep (i : I) (h : History Q A) (q : Q) :
      (∑' a, V i ((q,a)::h)) ≤ V i h := by
    change (∑' a, weight i*prefixPotential ((child i).renyiPrefixScore x y alpha) ((q,a)::h)) ≤ _
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl (prefixPotential_step _ h q)
  let admit : Unit → I → Option Unit := fun _ _ => some ()
  let p := concurrentProtocol child admit ()
  let W : History (ConcurrentQuery I Q) (ConcurrentAnswer A) → ℝ≥0∞ :=
    fun h => concurrentReplayPotential V (fun _ => 1) (concurrentReplay admit () h)
  let w : History (ConcurrentQuery I Q) (ConcurrentAnswer A) → ℝ≥0∞ :=
    fun h => concurrentRealizedFactor weight h * p.renyiPrefixScore x y alpha h
  have hscore (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) : w h ≤ W h := by
    change concurrentRealizedFactor weight h *
      (p.prefixWeight x h^alpha*p.prefixWeight y h^(1-alpha)) ≤ _
    rw [show p.prefixWeight x h = concurrentPrefixProduct child admit () x h from
        concurrent_prefixWeight_eq child admit () x h,
      show p.prefixWeight y h = concurrentPrefixProduct child admit () y h from
        concurrent_prefixWeight_eq child admit () y h]
    cases hr : concurrentReplay admit () h with
    | none =>
      simp [concurrentPrefixProduct,W,hr,concurrentReplayPotential,
        ENNReal.zero_rpow_of_pos (by linarith : 0 < alpha)]
    | some s =>
      obtain ⟨u,hs⟩ := s
      cases u
      simp only [concurrentPrefixProduct,W,hr,concurrentReplayPotential,one_mul]
      rw [concurrent_renyiPrefixProduct child x y alpha hs]
      unfold concurrentRealizedFactor
      rw [concurrentSpawnHistory_product weight h hs hr,listProd_mul]
      exact listProd_le hs _ _ (fun e => mul_le_mul' le_rfl (prefixPotential_score _ e.2))
  have hstep (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) (q : ConcurrentQuery I Q) :
      (∑' a, W ((q,a)::h)) ≤ W h := by
    exact concurrentPotential_step V (fun _ => 1) admit () (fun _ => True)
      trivial hVstep (fun _ i _ _ _ => ⟨trivial,by simpa only [mul_one] using hV0 i⟩) h q
  have he : (∑' out, concurrentRealizedFactor weight out *
      (p.view x analyst n out^alpha*p.view y analyst n out^(1-alpha))) =
      leafSum w analyst n [] := by
    classical
    unfold leafSum
    apply tsum_congr
    intro out
    change concurrentRealizedFactor weight out *
      (p.prefixRun x analyst n [] out^alpha*p.prefixRun y analyst n [] out^(1-alpha)) = _
    rw [p.prefixRun_leaf,p.prefixRun_leaf]
    by_cases hl : transcriptLeaf analyst n [] out
    · simp [hl,w,Protocol.renyiPrefixScore]
    · simp [hl,ENNReal.zero_rpow_of_pos (by linarith : 0 < alpha)]
  change (∑' out, concurrentRealizedFactor weight out *
    (p.view x analyst n out^alpha*p.view y analyst n out^(1-alpha))) ≤ 1
  rw [he]
  exact (leafSum_le_potential w W hscore hstep analyst n []).trans
    (by simp [W,concurrentReplay,concurrentReplayPotential])

/-- Exact pointwise pure-DP realized accounting. Unlike a uniform
    transcript bound, the product factor may vary with the transcript. -/
theorem concurrent_odometer_pureDP (child : I → Protocol X Q A) (x y : X)
    (cost : I → ℝ≥0∞)
    (hcost : ∀ i analyst n, PureRatioBound (cost i)
      ((child i).view x analyst n) ((child i).view y analyst n))
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat)
    (out : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) :
    (concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view x analyst n out ≤
      concurrentRealizedFactor cost out *
      (concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view y analyst n out := by
  classical
  let admit : Unit → I → Option Unit := fun _ _ => some ()
  let p := concurrentProtocol child admit ()
  have hb (i : I) (h : History Q A) :
      (child i).prefixWeight x h ≤ cost i*(child i).prefixWeight y h := by
    obtain ⟨a,ha⟩ := transcriptLeaf_exists ([] : History Q A) h.reverse
    have hl : transcriptLeaf a h.length [] h := by simpa using ha
    have he := hcost i a h.length h
    rw [(child i).view_at_prefix x a h.length h hl,
      (child i).view_at_prefix y a h.length h hl] at he
    exact he
  change p.view x analyst n out ≤ concurrentRealizedFactor cost out * p.view y analyst n out
  by_cases hl : transcriptLeaf analyst n [] out
  · rw [p.view_at_prefix x analyst n out hl,p.view_at_prefix y analyst n out hl]
    change (concurrentProtocol child admit ()).prefixWeight x out ≤
      concurrentRealizedFactor cost out*(concurrentProtocol child admit ()).prefixWeight y out
    rw [concurrent_prefixWeight_eq,concurrent_prefixWeight_eq]
    cases hr : concurrentReplay admit () out with
    | none => simp [concurrentPrefixProduct,hr]
    | some s =>
      obtain ⟨u,hs⟩ := s
      cases u
      simp only [concurrentPrefixProduct,hr]
      unfold concurrentRealizedFactor
      rw [concurrentSpawnHistory_product cost out hs hr,listProd_mul]
      exact listProd_le hs _ _ (fun e => hb e.1 e.2)
  · change p.prefixRun x analyst n [] out ≤
      concurrentRealizedFactor cost out * p.prefixRun y analyst n [] out
    rw [p.prefixRun_leaf,p.prefixRun_leaf]
    simp [hl]

/-- Scalar reporting is the same sum of creation costs as before,
    with no cost incurred by a routed query. -/
def concurrentTranscriptCost (cost : I → Rat)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) : Rat :=
  ((concurrentSpawnHistory h).map fun e => cost e.1).sum

theorem concurrentRealizedFactor_exp (cost : I → Rat) (scale : ℝ)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) :
    concurrentRealizedFactor (fun i => ENNReal.ofReal (Real.exp (scale*(cost i : ℝ)))) h =
      ENNReal.ofReal (Real.exp (scale*(concurrentTranscriptCost cost h : ℝ))) := by
  induction h with
  | nil => simp [concurrentRealizedFactor,concurrentTranscriptCost,concurrentSpawnHistory]
  | cons qa rest ih =>
    obtain ⟨q,a⟩ := qa
    cases q with
    | inl i =>
      change ENNReal.ofReal (Real.exp (scale*(cost i : ℝ))) *
        concurrentRealizedFactor (fun i => ENNReal.ofReal (Real.exp (scale*(cost i : ℝ)))) rest =
        ENNReal.ofReal (Real.exp (scale*((cost i+concurrentTranscriptCost cost rest : Rat) : ℝ)))
      rw [ih,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,Rat.cast_add,mul_add]
    | inr kq => exact ih

/-- Match the exact scalar RDP/zCDP odometer reporting formula. -/
theorem concurrent_odometer_weightedCost (child : I → Protocol X Q A) (x y : X)
    (alpha scale : ℝ) (ha : 1 < alpha) (cost : I → Rat)
    (hcost : ∀ i analyst n, (∑' out,
      (child i).view x analyst n out^alpha *
      (child i).view y analyst n out^(1-alpha)) ≤
        ENNReal.ofReal (Real.exp (scale*(cost i : ℝ))))
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    (∑' out, ENNReal.ofReal (Real.exp (-scale*(concurrentTranscriptCost cost out : ℝ))) *
      ((concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view x analyst n out^alpha *
        (concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view y analyst n out^(1-alpha))) ≤ 1 := by
  have hw (i : I) : ENNReal.ofReal (Real.exp (-scale*(cost i : ℝ))) *
      ENNReal.ofReal (Real.exp (scale*(cost i : ℝ))) ≤ 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    simp
  have h := concurrent_odometer_weightedRenyi child x y alpha ha
    (fun i => ENNReal.ofReal (Real.exp (scale*(cost i : ℝ))))
    (fun i => ENNReal.ofReal (Real.exp (-scale*(cost i : ℝ)))) hw hcost analyst n
  simpa only [concurrentRealizedFactor_exp] using h

/-- Replacing children that were never spawned on an event cannot
    change its censored law. This allows a bound in one measure even
    when the analyst may select unsupported measurements elsewhere. -/
theorem concurrent_odometer_censored_eq_of_agree
    (child other : I → Protocol X Q A) (x : X)
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat)
    (event : History (ConcurrentQuery I Q) (ConcurrentAnswer A) → Bool)
    (hevent : ∀ out, event out = true →
      ∀ i ∈ (concurrentSpawnHistory out).map Prod.fst, child i = other i) :
    ((concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view x analyst n).push
      (fun out => if event out then some out else none) =
    ((concurrentProtocol other (fun (_ : Unit) (_ : I) => some ()) ()).view x analyst n).push
      (fun out => if event out then some out else none) := by
  classical
  let admit : Unit → I → Option Unit := fun _ _ => some ()
  let p := concurrentProtocol child admit ()
  let q := concurrentProtocol other admit ()
  apply Law.censored_eq_of_point (p.view x analyst n) (q.view x analyst n)
    (p.view_probability x analyst n) (q.view_probability x analyst n) event
  intro out he
  apply concurrentProtocol_view_point_congr child other admit () x analyst n out
  intro r hs hr e he'
  cases r
  apply hevent out he
  rw [concurrentSpawnHistory_ids out hs hr]
  exact List.mem_reverse.mpr (List.mem_map.mpr ⟨e,he',rfl⟩)

/-- For proofs in a selected measure only, replace measurements lacking
    a certificate in that measure by a data-independent release.
    This replacement is never executed by the native odometer. -/
noncomputable def availableChild (child : I → Protocol X Q A)
    (cost : I → Option C) (fallback : A) (i : I) : Protocol X Q A :=
  match cost i with
  | some _ => child i
  | none => revealProtocol Q (fun (_ : X) => Law.dirac fallback) (fun _ => Law.dirac_probability _)

theorem concurrent_odometer_available_eq (child : I → Protocol X Q A)
    (cost : I → Option C) (fallback : A) (x : X)
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat)
    (event : History (ConcurrentQuery I Q) (ConcurrentAnswer A) → Bool)
    (hevent : ∀ out, event out = true →
      ∀ i ∈ (concurrentSpawnHistory out).map Prod.fst, (cost i).isSome = true) :
    ((concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view x analyst n).push
      (fun out => if event out then some out else none) =
    ((concurrentProtocol (availableChild child cost fallback) (fun (_ : Unit) (_ : I) => some ()) ()).view
      x analyst n).push (fun out => if event out then some out else none) := by
  apply concurrent_odometer_censored_eq_of_agree child _ x analyst n event
  intro out he i hi
  have hc := hevent out he i hi
  cases h : cost i with
  | none => simp [h] at hc
  | some c => simp [availableChild,h]

/-- The proof-only replacement supplies a zero-cost Rényi certificate. -/
private theorem constant_strongRenyi (Q : Type) (x y : X) (fallback : A)
    (order : J → ℝ) (reverse : J → Bool) (ha : ∀ j, 1 < order j) :
    (revealProtocol Q (fun (_ : X) => Law.dirac fallback) (fun _ => Law.dirac_probability _)).StrongMixture x y 0 (IndexedRenyiBound order reverse (fun _ => 1)) := by
  classical
  refine revealProtocol_strongRenyi Q _ _ x y 0 order reverse (fun _ => 1) ha ?_ (by decide)
  refine ⟨le_rfl,by decide,?_⟩
  simp only [ite_true]
  intro j
  rw [tsum_eq_single fallback]
  · cases reverse j <;> simp [Law.dirac]
  · intro a hne
    cases reverse j <;> simp [Law.dirac,hne,ENNReal.zero_rpow_of_pos (by linarith [ha j] : 0 < order j)]

/-- The optional scalar costs are exactly the original accountant's
    finite-report condition. Unsupported paths may still be executed;
    their probability is sent to the censored outcome. -/
theorem concurrent_optionalOdometerRenyi (child : I → Protocol X Q A) (x y : X)
    (fallback : A) (order : J → ℝ) (reverse : J → Bool) (weight : J → ℝ)
    (ha : ∀ j, 1 < order j) (hw : ∀ j, 0 ≤ weight j)
    (cost : I → Option (Rat × Rat)) (budget : Rat × Rat)
    (hc : ∀ i c, cost i = some c → 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ 1)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ i c, cost i = some c → (child i).StrongMixture x y c.2
      (IndexedRenyiBound order reverse
        (fun j => ENNReal.ofReal (Real.exp ((c.1 : ℝ)*weight j)))))
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat)
    (event : History (ConcurrentQuery I Q) (ConcurrentAnswer A) → Bool)
    (hevent : ∀ out, event out = true →
      (∀ i ∈ (concurrentSpawnHistory out).map Prod.fst, (cost i).isSome = true) ∧
      (∃ hs, concurrentReplay (fun (_ : Unit) (_ : I) => some ()) () out = some ((),hs)) ∧
      (scalarMixtureTotal ((concurrentSpawnHistory out).map fun qa => (cost qa.1).getD (0,0))).1 ≤ budget.1 ∧
      (scalarMixtureTotal ((concurrentSpawnHistory out).map fun qa => (cost qa.1).getD (0,0))).2 ≤ budget.2) :
    WithMixture budget.2
      (((concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view x analyst n).push
        (fun out => if event out then some out else none))
      (((concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view y analyst n).push
        (fun out => if event out then some out else none))
      (IndexedRenyiBound order reverse (fun j => ENNReal.ofReal (Real.exp ((budget.1 : ℝ)*weight j)))) := by
  rw [concurrent_odometer_available_eq child cost fallback x analyst n event (fun out h => (hevent out h).1),
    concurrent_odometer_available_eq child cost fallback y analyst n event (fun out h => (hevent out h).1)]
  refine concurrent_scalarOdometerRenyi (availableChild child cost fallback) x y
    order reverse weight ha hw (fun i => (cost i).getD (0,0)) budget ?_ hb ?_
    analyst n event ?_
  · intro i
    cases h : cost i with
    | none => simp
    | some c => simpa using hc i c h
  · intro i
    cases h : cost i with
    | none => simpa [availableChild,h] using constant_strongRenyi Q x y fallback order reverse ha
    | some c => simpa [availableChild,h] using hcost i c h
  · exact fun out h => (hevent out h).2

private theorem constant_strongDP (Q : Type) (x y : X) (fallback : A) :
    (revealProtocol Q (fun (_ : X) => Law.dirac fallback) (fun _ => Law.dirac_probability _)).StrongMixture
      x y 0 (PureRatioBound 1) := by
  have h : ApproxDPBound 0 0 (Law.dirac fallback) (Law.dirac fallback) := by
    intro event
    simp [slack]
  simpa using revealProtocol_strongDP Q _ (fun _ => Law.dirac_probability _) x y 0 0
    le_rfl le_rfl (by decide) h

/-- Costs with total slack cannot be admitted by a finite scalar cap.
    Discard them only in the proof, together with unavailable certificates. -/
private def usableScalarCost (cost : I → Option (Rat × Rat)) (i : I) :
    Option (Rat × Rat) :=
  match cost i with
  | none => none
  | some c => if c.2 < 1 then some c else none

private theorem usableScalarCost_charge (cost : I → Option (Rat × Rat))
    (r : Rat × Rat) (i : I) :
    (usableScalarCost cost i).bind (scalarBudgetCharge r) =
      (cost i).bind (scalarBudgetCharge r) := by
  cases h : cost i with
  | none => simp [usableScalarCost,h]
  | some c =>
    by_cases hc : c.2 < 1
    · simp [usableScalarCost,h,hc]
    · have hn : scalarBudgetCharge r c = none := by
        unfold scalarBudgetCharge
        split
        next hfit => exact (hc (lt_of_le_of_lt hfit.2.2.2.1 hfit.2.2.2.2)).elim
        next => rfl
      simp [usableScalarCost,h,hc,hn]

private theorem usableScalarCost_admit (cost : I → Option (Rat × Rat))
    (r next : Rat × Rat) (i : I)
    (h : (cost i).bind (scalarBudgetCharge r) = some next) :
    ∃ c, usableScalarCost cost i = some c ∧ scalarBudgetCharge r c = some next := by
  rw [← usableScalarCost_charge cost r i] at h
  cases hc : usableScalarCost cost i with
  | none => simp [hc] at h
  | some c => exact ⟨c,rfl,by simpa [hc] using h⟩

private theorem usableScalarCost_sound (cost : I → Option (Rat × Rat))
    (i : I) (c : Rat × Rat) (h : usableScalarCost cost i = some c) :
    cost i = some c ∧ c.2 < 1 := by
  cases hc : cost i with
  | none => simp [usableScalarCost,hc] at h
  | some v =>
    by_cases hv : v.2 < 1
    · have he : v = c := by simpa [usableScalarCost,hc,hv] using h
      subst c
      exact ⟨rfl,hv⟩
    · simp [usableScalarCost,hc,hv] at h

/-- Native scalar admission rejects missing certificates and full-slack
    certificates without executing the child. Only potentially usable
    children need a mechanism-level witness. -/
theorem concurrent_optionalScalarDPFilter (child : I → Protocol X Q A) (x y : X)
    (fallback : A) (cost : I → Option (Rat × Rat)) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ i c, cost i = some c → c.2 < 1 →
      (child i).StrongMixture x y c.2
        (PureRatioBound (ENNReal.ofReal (Real.exp (c.1 : ℝ))))) :
    (concurrentProtocol child (fun r i => (cost i).bind (scalarBudgetCharge r)) budget).StrongMixture
      x y budget.2 (PureRatioBound (ENNReal.ofReal (Real.exp (budget.1 : ℝ)))) := by
  let usable := usableScalarCost cost
  let other := availableChild child usable fallback
  let admit := fun r i => (cost i).bind (scalarBudgetCharge r)
  refine concurrentProtocol_strongMixture_of_admit child other admit budget ?_ x y _ _ ?_
  · intro r i next h
    obtain ⟨c,hc,_⟩ := usableScalarCost_admit cost r next i h
    simp [other,availableChild,usable,hc]
  refine concurrent_scalarDPFilter_of_charge other x y
    (fun i => (usable i).getD (0,0)) budget admit ?_ hb ?_
  · intro r i next h
    obtain ⟨c,hc,hn⟩ := usableScalarCost_admit cost r next i h
    simpa [usable,hc] using hn
  · intro i
    cases hc : usable i with
    | none => simpa [other,availableChild,hc] using constant_strongDP Q x y fallback
    | some c =>
      have h := usableScalarCost_sound cost i c hc
      simpa [other,availableChild,hc] using hcost i c h.1 h.2

/-- The same admission rule supports all selected Rényi orders and both
    directions simultaneously, including the zCDP specialization. -/
theorem concurrent_optionalScalarRenyiFilter (child : I → Protocol X Q A) (x y : X)
    (fallback : A) (order : J → ℝ) (reverse : J → Bool) (weight : J → ℝ)
    (ha : ∀ j, 1 < order j) (hw : ∀ j, 0 ≤ weight j)
    (cost : I → Option (Rat × Rat)) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ i c, cost i = some c → c.2 < 1 →
      (child i).StrongMixture x y c.2
        (IndexedRenyiBound order reverse
          (fun j => ENNReal.ofReal (Real.exp ((c.1 : ℝ)*weight j))))) :
    (concurrentProtocol child (fun r i => (cost i).bind (scalarBudgetCharge r)) budget).StrongMixture
      x y budget.2 (IndexedRenyiBound order reverse
        (fun j => ENNReal.ofReal (Real.exp ((budget.1 : ℝ)*weight j)))) := by
  let usable := usableScalarCost cost
  let other := availableChild child usable fallback
  let admit := fun r i => (cost i).bind (scalarBudgetCharge r)
  refine concurrentProtocol_strongMixture_of_admit child other admit budget ?_ x y _ _ ?_
  · intro r i next h
    obtain ⟨c,hc,_⟩ := usableScalarCost_admit cost r next i h
    simp [other,availableChild,usable,hc]
  refine concurrent_scalarRenyiFilter_of_charge other x y order reverse weight ha hw
    (fun i => (usable i).getD (0,0)) budget admit ?_ hb ?_
  · intro r i next h
    obtain ⟨c,hc,hn⟩ := usableScalarCost_admit cost r next i h
    simpa [usable,hc] using hn
  · intro i
    cases hc : usable i with
    | none => simpa [other,availableChild,hc] using constant_strongRenyi Q x y fallback order reverse ha
    | some c =>
      have h := usableScalarCost_sound cost i c hc
      simpa [other,availableChild,hc] using hcost i c h.1 h.2

theorem concurrent_optionalOdometerDP (child : I → Protocol X Q A) (x y : X)
    (fallback : A) (cost : I → Option (Rat × Rat)) (budget : Rat × Rat)
    (hc : ∀ i c, cost i = some c → 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ 1)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ i c, cost i = some c → (child i).StrongMixture x y c.2
      (PureRatioBound (ENNReal.ofReal (Real.exp (c.1 : ℝ)))))
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat)
    (event : History (ConcurrentQuery I Q) (ConcurrentAnswer A) → Bool)
    (hevent : ∀ out, event out = true →
      (∀ i ∈ (concurrentSpawnHistory out).map Prod.fst, (cost i).isSome = true) ∧
      (∃ hs, concurrentReplay (fun (_ : Unit) (_ : I) => some ()) () out = some ((),hs)) ∧
      (scalarMixtureTotal ((concurrentSpawnHistory out).map fun qa => (cost qa.1).getD (0,0))).1 ≤ budget.1 ∧
      (scalarMixtureTotal ((concurrentSpawnHistory out).map fun qa => (cost qa.1).getD (0,0))).2 ≤ budget.2) :
    ApproxDPBound budget.1 budget.2
      (((concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view x analyst n).push
        (fun out => if event out then some out else none))
      (((concurrentProtocol child (fun (_ : Unit) (_ : I) => some ()) ()).view y analyst n).push
        (fun out => if event out then some out else none)) := by
  rw [concurrent_odometer_available_eq child cost fallback x analyst n event (fun out h => (hevent out h).1),
    concurrent_odometer_available_eq child cost fallback y analyst n event (fun out h => (hevent out h).1)]
  refine concurrent_scalarOdometerDP (availableChild child cost fallback) x y
    (fun i => (cost i).getD (0,0)) budget ?_ hb ?_ analyst n event ?_
  · intro i
    cases h : cost i with
    | none => simp
    | some c => simpa using hc i c h
  · intro i
    cases h : cost i with
    | none => simpa [availableChild,h] using constant_strongDP Q x y fallback
    | some c => simpa [availableChild,h] using hcost i c h
  · exact fun out h => (hevent out h).2

/-- The concurrent protocol is insensitive to extra accounting state
    whenever admission commutes with erasing it. In particular, the native
    odometer's list of admitted maps is bookkeeping, not another private
    release or independent accounting mechanism. -/
theorem concurrentProtocol_accountingRefinement (child : I → Protocol X Q A)
    (admit : R → I → Option R) (concrete : T → I → Option T)
    (project : T → R) (initial : T)
    (hcharge : ∀ r i, (concrete r i).map project = admit (project r) i)
    (x : X) (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    (concurrentProtocol child concrete initial).view x analyst n =
      (concurrentProtocol child admit (project initial)).view x analyst n := by
  let erase : ConcurrentState child T → ConcurrentState child R :=
    fun s => (project s.1,s.2)
  refine Protocol.view_refinement (concurrentProtocol child concrete initial)
    (concurrentProtocol child admit (project initial)) erase x ?_ ?_ analyst n
  · exact Law.dirac_push (initial,[]) erase
  intro s q
  obtain ⟨r,cs⟩ := s
  cases q with
  | inl i =>
    have h := hcharge r i
    cases hc : concrete r i with
    | none =>
      have ha : admit (project r) i = none := by simpa [hc] using h.symm
      simp only [concurrentProtocol,concurrentStep,hc,erase,ha]
      exact Law.dirac_push _ _
    | some next =>
      have ha : admit (project r) i = some (project next) := by
        simpa [hc] using h.symm
      simp only [concurrentProtocol,concurrentStep,hc,erase,ha]
      exact Law.push_comp _ _ _
  | inr kq =>
    obtain ⟨k,q⟩ := kq
    cases h : cs[k]? with
    | none =>
      simp only [concurrentProtocol,concurrentStep,erase,h]
      exact Law.dirac_push _ _
    | some entry =>
      obtain ⟨i,t⟩ := entry
      simp only [concurrentProtocol,concurrentStep,erase,h]
      exact Law.push_comp _ _ _

/-- The actual odometer charges and prepends a map in one transition.
    Recording the admitted identities cannot change its transcript law.
    This theorem does not assume that any private execution is infallible. -/
theorem concurrentProtocol_withLedger (child : I → Protocol X Q A)
    (admit : R → I → Option R) (initial : R)
    (x : X) (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    (concurrentProtocol child (fun s i =>
      recordBudgetCharge admit s (i,i)) (initial,[])).view x analyst n =
      (concurrentProtocol child admit initial).view x analyst n := by
  apply concurrentProtocol_accountingRefinement child admit _ Prod.fst (initial,[])
    _ x analyst n
  intro r i
  unfold recordBudgetCharge
  cases admit r.1 i <;> simp

/-- The recorded native ledger can be reconstructed from the public
    concurrent replay, even when the parent refuses some creations.
    Child queries leave the parent's ledger unchanged. -/
theorem concurrentReplay_ledger (admit : R → I → Option R) (initial r : R)
    (ledger : List I) (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (hs : List (I × History Q A))
    (hr : concurrentReplay (fun s i => recordBudgetCharge admit s (i,i))
      (initial,[]) h = some ((r,ledger),hs)) :
    ledger = (hs.map Prod.fst).reverse := by
  exact concurrentReplay_invariant (fun s i => recordBudgetCharge admit s (i,i))
    (initial,[]) (fun s ids => s.2 = ids.reverse) rfl (by
      intro s ids i next hids hc
      cases ha : admit s.1 i with
      | none => simp [recordBudgetCharge,ha] at hc
      | some r =>
        have hn : (r,i::s.2) = next := by
          simpa [recordBudgetCharge,ha] using hc
        subst next
        simp [hids]) h _ hs hr

/-- The native report is a deterministic function of public admitted
    requests and their public maps, including map failures. No private
    release values or child states are examined. -/
theorem concurrentReplay_reportLedger (admit : R → I → Option R) (initial r : R)
    (ledger : List I) (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (hs : List (I × History Q A))
    (hr : concurrentReplay (fun s i => recordBudgetCharge admit s (i,i))
      (initial,[]) h = some ((r,ledger),hs))
    (eval : I → Except E PrivacyGuarantee) :
    reportBudgetLedger ledger eval =
      ((hs.map Prod.fst).mapM eval).map realizedCosts := by
  rw [concurrentReplay_ledger admit initial r ledger h hs hr]
  simp [reportBudgetLedger]

/-- Only a table fitting the public cap can occur in an admitted RDP child. The
    substitution is for the mathematical proof; the admission rule remains
    exactly the original two-direction accountant transition. -/
private def usableRenyiTable (orders : Array Numerics.Binary64)
    (caps : Vector Rat orders.size) (delta : Rat)
    (g : PrivacyGuarantee) (reverse : Bool) : Option (RenyiTable orders) :=
  match (if reverse then g.withPureZCDP.reverse else g.withPureZCDP.forward).mixtureTable orders with
  | none => none
  | some t => if t.fits caps delta then some t else none

private theorem usableRenyiTable_of_admit {orders : Array Numerics.Binary64}
    (caps : Vector Rat orders.size) (delta : Rat) (s next : MultiDPAccountant orders)
    (g : PrivacyGuarantee) (reverse : Bool)
    (h : s.addRDPWithin g caps delta = some next) :
    ∃ t, usableRenyiTable orders caps delta g reverse = some t ∧
      (if reverse then g.withPureZCDP.reverse else g.withPureZCDP.forward).mixtureTable orders = some t := by
  obtain ⟨spent,t,out,_,ht,hadd,_⟩ := s.addRDPWithin_step next g caps delta h reverse
  have hfit : t.fits caps delta = true := by
    let nextTable : RenyiTable orders := ⟨Vector.ofFn (fun j => addRenyi spent.values[j.val] t.values[j.val]),productSlack spent.delta t.delta⟩
    change (if spent.fits caps delta && t.fits caps delta && nextTable.fits caps delta then some nextTable else none) = some out at hadd
    split at hadd
    next hc =>
      have hh : spent.fits caps delta = true ∧ t.fits caps delta = true ∧ nextTable.fits caps delta = true := by
        simpa only [Bool.and_eq_true,and_assoc] using hc
      exact hh.2.1
    next => contradiction
  exact ⟨t,by simp [usableRenyiTable,ht,hfit],ht⟩

/-- The optional-table closure requires no certificate for a child that
    the accountant cannot admit. Both directions are still charged
    together by the original transition. -/
theorem concurrent_optionalAccountantRenyiFilter {orders : Array Numerics.Binary64}
    (caps : Vector Rat orders.size) (delta : Rat) (hd0 : 0 ≤ delta) (hd : delta < 1)
    (hsize : 0 < orders.size) (child : I → Protocol X Q A) (x y : X)
    (fallback : A) (reverse : Bool) (guarantee : I → PrivacyGuarantee)
    (hinit : ∀ t, (MultiDPAccountant.exactRDPZero orders).directionTable reverse = some t →
      t.fits caps delta = true)
    (hcost : ∀ i t, (if reverse then (guarantee i).withPureZCDP.reverse
      else (guarantee i).withPureZCDP.forward).mixtureTable orders = some t → t.fits caps delta = true →
      (child i).StrongMixture x y t.delta
        (IndexedRenyiBound
          (fun j : {ia : Fin orders.size × Rat // Model.toRat? orders[ia.1] = some ia.2 ∧ 1 < ia.2} =>
            (j.val.2 : ℝ)) (fun _ => false)
          (fun j => ENNReal.ofReal (Real.exp (((j.val.2 : ℝ)-1) *
            Model.toReal t.values[j.val.1.val]))))) :
    (concurrentProtocol child (fun s i => s.addRDPWithin (guarantee i) caps delta)
      (MultiDPAccountant.exactRDPZero orders)).StrongMixture x y delta
      (IndexedRenyiBound
        (fun j : {ia : Fin orders.size × Rat // Model.toRat? orders[ia.1] = some ia.2 ∧ 1 < ia.2} =>
          (j.val.2 : ℝ)) (fun _ => false)
        (fun j => ENNReal.ofReal (Real.exp (((j.val.2 : ℝ)-1) *
          (caps[j.val.1.val] : ℝ))))) := by
  let usable := fun i => usableRenyiTable orders caps delta (guarantee i) reverse
  let zero : RenyiTable orders := ⟨Vector.ofFn (fun _ => Model.posZero FloatFormat.binary64),0⟩
  let other := availableChild child usable fallback
  let admit := fun (s : MultiDPAccountant orders) i => s.addRDPWithin (guarantee i) caps delta
  refine concurrentProtocol_strongMixture_of_admit child other admit _ ?_ x y _ _ ?_
  · intro s i next h
    obtain ⟨t,ht,_⟩ := usableRenyiTable_of_admit caps delta s next (guarantee i) reverse h
    simp [other,availableChild,usable,ht]
  refine concurrent_accountantRenyiFilter_of_charge caps delta hd0 hd hsize other x y reverse
    guarantee (fun i => (usable i).getD zero) hinit admit (fun _ _ _ h => h) ?_ ?_
  · intro s i next h
    obtain ⟨t,ht,htable⟩ := usableRenyiTable_of_admit caps delta s next (guarantee i) reverse h
    simpa [usable,ht] using htable
  · intro i
    cases hu : usable i with
    | none =>
      have ha (j : {ia : Fin orders.size × Rat // Model.toRat? orders[ia.1] = some ia.2 ∧ 1 < ia.2}) :
          (1 : ℝ) < (j.val.2 : ℝ) := by exact_mod_cast j.property.2
      simp only [other,availableChild,hu,Option.getD_none,zero,Vector.getElem_ofFn,
        Model.toReal_posZero,mul_zero,Real.exp_zero,ENNReal.ofReal_one]
      exact constant_strongRenyi Q x y fallback
        (fun j : {ia : Fin orders.size × Rat // Model.toRat? orders[ia.1] = some ia.2 ∧ 1 < ia.2} =>
          (j.val.2 : ℝ)) (fun _ => false) ha
    | some t =>
      change usableRenyiTable orders caps delta (guarantee i) reverse = some t at hu
      have ht : (if reverse then (guarantee i).withPureZCDP.reverse
          else (guarantee i).withPureZCDP.forward).mixtureTable orders = some t ∧ t.fits caps delta = true := by
        unfold usableRenyiTable at hu
        split at hu
        · contradiction
        next v hv =>
          split at hu
          next hlt =>
            cases hu
            exact ⟨hv,hlt⟩
          next => contradiction
      simpa [other,availableChild,usable,hu] using hcost i t ht.1 ht.2

end OpenDP
