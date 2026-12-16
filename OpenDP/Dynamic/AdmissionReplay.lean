module

public import OpenDP.Dynamic.OwnershipReports

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

local instance admissionReplayDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance admissionReplayMetric (k : SpaceKey) : Metric k.M := k.metricInst

/-- Decode the one freshly admitted path, if any, from the verified
    call and reply. Use the same local-history alignment as the report
    catalogue. All other token counts are preserved by the call. -/
structure RecursiveAdmissions {o : PackedOdometer} {node : RecursiveNode (ValidInput o.input.domain) Q A H}
    (owner : RecursiveOwnership node) (reports : RecursiveReports o node) where
  birth : History Q A → Q → A → Option (List Nat)
  nonempty : ∀ h q a, birth h q a ≠ some []
  empty : ∀ path, owner.handles node.empty path = none
  checked : ∀ {x b bound live s q frame} (plan : node.Plan x b bound live s q frame) {t a u h},
    reports.consistent h s → node.Returned plan t a u → ∀ path,
      (owner.handles t.2 path).map Prod.snd = if birth h q a = some path then some 1 else (owner.handles s.2 path).map Prod.snd

def RecursiveAdmissions.leaf {o : PackedOdometer} {node : RecursiveNode (ValidInput o.input.domain) Q A H}
    (reports : RecursiveReports o node) : RecursiveAdmissions (RecursiveOwnership.leaf node) reports where
  birth _ _ _ := none
  nonempty _ _ _ := by simp
  empty _ := rfl
  checked := by intros; rfl

namespace RecursiveBranch

variable {o : PackedOdometer} {I Q A H R : Type} (cfg : RecursiveBranch o I Q A H R)
  {owners : ∀ i, RecursiveOwnership (cfg.child i)} {reports : ∀ i, RecursiveReports o (cfg.child i)}

/-- The verified dispatcher recovers the addressed child's kind and
    local history. A routed receipt is not a new handle at this level. -/
def birth (below : ∀ i, RecursiveAdmissions (owners i) (reports i))
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) : ConcurrentQuery I Q → ConcurrentAnswer A → Option (List Nat)
  | .inl _,some (.inl k) => some [k]
  | .inr (k,q),some (.inr a) => do
    let (_,hs) ← concurrentReplay (fun r i => cfg.charge r (cfg.cost i)) cfg.initial h
    let (i,localHistory) ← hs[k]?
    ((below i).birth localHistory q a).map (k::·)
  | _,_ => none

theorem birth_nonempty (below : ∀ i, RecursiveAdmissions (owners i) (reports i))
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) (q : ConcurrentQuery I Q) (a : ConcurrentAnswer A) :
    cfg.birth below h q a ≠ some [] := by
  rcases q with i | ⟨k,q⟩ <;> rcases a with _ | (j | a) <;> simp [birth]
  cases concurrentReplay (fun r i => cfg.charge r (cfg.cost i)) cfg.initial h with
  | none => simp
  | some replay =>
    cases hit : replay.2[k]? with
    | none => simp [hit]
    | some child => cases born : (below child.1).birth child.2 q a <;> simp [hit,born]

private theorem appended_count (below : ∀ i, RecursiveAdmissions (owners i) (reports i))
    (cs : cfg.Level) (i : I) (b : LiveBinding H (cfg.child i).Slot) (path : List Nat) :
    (cfg.handles owners (cs ++ [⟨i,⟨b,((cfg.start i).initial,(cfg.child i).empty),1⟩⟩]) path).map Prod.snd =
      if [cs.length] = path then some 1 else (cfg.handles owners cs path).map Prod.snd := by
  cases path with
  | nil => rfl
  | cons k tail =>
    by_cases inside : k < cs.length
    · simp [handles,List.getElem?_append_left inside,Nat.ne_of_gt inside]
    · have old : cs[k]? = none := List.getElem?_eq_none (Nat.le_of_not_gt inside)
      rw [handles,List.getElem?_append_right (Nat.le_of_not_gt inside)]
      by_cases same : cs.length = k
      · simp only [← same,Nat.sub_self,List.getElem?_cons_zero,Option.bind_some,List.cons.injEq,true_and]
        cases tail with
        | nil => simp
        | cons j rest => simp [handles,(below i).empty,same]
      · have diff : k - cs.length ≠ 0 := by omega
        have miss : ([⟨i,⟨b,((cfg.start i).initial,(cfg.child i).empty),1⟩⟩] : cfg.Level)[k-cs.length]? = none :=
          List.getElem?_eq_none (by simp only [List.length_cons,List.length_nil]; omega)
        simp [miss,handles,old,same]

theorem birth_checked [DecidableEq H] (below : ∀ i, RecursiveAdmissions (owners i) (reports i))
    {ctx : cfg.Context} {q : ConcurrentQuery I Q} (plan : ctx.Plan q)
    {t : cfg.Snapshot} {a : ConcurrentAnswer A} {u : Void IO.RealWorld} {h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)}
    (prior : cfg.ReportConsistent reports h ctx.state) (post : plan.Returned t a u) (path : List Nat) :
    (cfg.handles owners t.2 path).map Prod.snd =
      if cfg.birth below h q a = some path then some 1 else (cfg.handles owners ctx.state.2 path).map Prod.snd := by
  cases plan with
  | start i call =>
    rcases post.2 with ⟨_,rfl,rfl,_⟩ | ⟨cell,next,admitted,rfl,slot,tree,_⟩
    · simp [birth]
    · rw [tree]
      simpa only [birth,Option.some.injEq] using appended_count cfg below ctx.state.2 i _ path
  | missing k q absent w still =>
    obtain ⟨rfl,rfl,_⟩ := post
    simp [birth]
  | routed k q i e hit valid bound call =>
    obtain ⟨localNext,reply,rfl,rfl,actual⟩ := post
    obtain ⟨_,hs,replayed,aligned⟩ := prior
    obtain ⟨localHistory,found,localAgree⟩ := aligned.lookup hit
    let born := (below i).birth localHistory q reply
    have decode : cfg.birth below h (.inr (k,q)) (some (.inr reply)) = born.map (k::·) := by
      simp [birth,replayed,found,born]
    rw [decode]
    cases path with
    | nil => cases born <;> rfl
    | cons l rest =>
      by_cases same : k = l
      · subst l
        rw [cfg.counts_selected hit]
        cases rest with
        | nil =>
          have no : born.map (k::·) ≠ some [k] := by
            intro impossible
            have bad : born = some [] := Option.map_eq_some_iff.mp impossible |>.elim (fun tail ⟨pick,eq⟩ => by
              have : tail = [] := (List.cons.inj eq).2
              simpa only [this] using pick)
            exact (below i).nonempty _ _ _ bad
          simp [no,handles,hit]
        | cons j tail =>
          have localCounts := (below i).checked call localAgree actual (j::tail)
          change ((owners i).handles localNext.2 (j::tail)).map Prod.snd = _
          rw [localCounts]
          cases hborn : born <;> simp [born,hborn,handles,hit]
      · rw [cfg.counts_other _ same]
        cases born <;> simp [same]

/-- Branch starts create one token. Descendant starts are decoded by
    iterating the same typed routing rule; leaves create none. -/
def admissions [DecidableEq H] (below : ∀ i, RecursiveAdmissions (owners i) (reports i)) :
    RecursiveAdmissions (cfg.ownership owners) (cfg.reports reports) where
  birth := cfg.birth below
  nonempty := cfg.birth_nonempty below
  empty := by intro path; cases path <;> rfl
  checked := by
    intro x b bound live s q frame plan t a u h prior post path
    exact cfg.birth_checked below plan prior post path

end RecursiveBranch

namespace RecursiveOwnershipRuntime

variable {o : PackedOdometer} {node : RecursiveNode (ValidInput o.input.domain) Q A H}
  {owner : RecursiveOwnership node} {refs : NativeReferences H} {route : OwnershipHistory Q A → Q → Q}
  (run : RecursiveOwnershipRuntime owner refs route)

/-- Add the proved local-history alignment to the serial continuation.
    This changes neither of the actual operation plans. -/
def withAdmissionHistory (reports : RecursiveReports o node) (stable : owner.ReportStable reports) :
    RecursiveOwnershipRuntime owner refs route where
  root := run.root
  bound := run.bound
  ready x h s := run.ready x h s ∧ reports.consistent (ownershipCalls route h) s
  afterRoot x := ⟨run.afterRoot x,reports.initial⟩
  query x h s q entry := run.query x h s q entry.1
  afterQuery x h s q entry t a u actual :=
    ⟨run.afterQuery x h s q entry.1 t a u actual,reports.preserves _ entry.2 actual⟩
  ownership x h s request entry := run.ownership x h s request entry.1
  afterOwnership x h s request entry := by
    refine ⟨run.afterOwnership x h s request entry.1,?_⟩
    change reports.consistent (ownershipCalls route h) (run.ownership x h s request entry.1).next
    generalize run.ownership x h s request entry.1 = turn
    cases turn with
    | clientDenied => exact entry.2
    | physical plan => exact stable plan s.1 _ entry.2

/-- A concrete recursive catalogue supplies the admission decoder
    required by the mixed ownership and report theorem. No additional
    statement about the probability of allocations is needed. -/
def admissionReplay {reports : RecursiveReports o node} (admissions : RecursiveAdmissions owner reports)
    (stable : owner.ReportStable reports) : (run.withAdmissionHistory reports stable).AdmissionReplay where
  initial _ := none
  advance h counts q a path := if admissions.birth (ownershipCalls route h) (route h q) a = some path then some 1 else counts path
  seed path := by simp [admissions.empty]
  checked := by
    intro x h s q entry t a u prior actual path
    have counted := admissions.checked (run.query x h s q entry.1) entry.2 actual path
    simpa only [prior path] using counted

end RecursiveOwnershipRuntime

end OpenDP.Dynamic
