module

public import OpenDP.Dynamic.ReferenceModel

@[expose] public section

namespace OpenDP.Dynamic.ReferenceModel

set_option warningAsError true

variable {I A : Type} {Slot : I → Type} [DecidableEq I]

/-- One occurrence produces a public observation and, for an interactive
    child, the actual initial contents to install in its typed cell. -/
abbrev StartupValues (Slot : I → Type) (A : Type) : List I → Type
  | [] => Unit
  | i :: is => (A × Option (Slot i)) × StartupValues Slot A is

def startupSampler (init : ∀ i, Compact.Sampler (A × Option (Slot i))) :
    (ids : List I) → Compact.Sampler (StartupValues Slot A ids)
  | [] => Compact.Sampler.pure ()
  | i :: is => (init i).bind fun v => (startupSampler init is).bind fun vs => Compact.Sampler.pure (v,vs)

def startupPublic : (ids : List I) → StartupValues Slot A ids → List A
  | [], _ => []
  | _ :: is, (v,vs) => v.1 :: startupPublic is vs

abbrev CellName := Nat × Nat

def publish (w : World Slot) (i : I) (v : Option (Slot i)) : Option CellName × World Slot :=
  match v with
  | none => (none,w)
  | some s => (some (newCell w i s).1,(newCell w i s).2)

/-- Keep ordered allocation receipts separate from the joint semantic startup
    result. Each receipt is produced by the invocation that observed its value. -/
inductive StartupPath (init : ∀ i, Compact.Sampler (A × Option (Slot i))) (h : Nat) :
    (ids : List I) → Compact.Cursor → World Slot → StartupValues Slot A ids →
      List (Option CellName) → Compact.Cursor → World Slot → Prop where
  | nil (c w) : StartupPath init h [] c w () [] c w
  | cons {i is c w v vs d u receipts e t chunks}
      (draw : SamplerPath (init i) false h (init i).initial c w chunks v d u)
      (next : StartupPath init h is d (publish u i v.2).2 vs receipts e t) :
      StartupPath init h (i::is) c w (v,vs) ((publish u i v.2).1::receipts) e t

/-- What remains live at startup return, indexed by occurrence (not by
    distinct tag). Ordinary observations do not create names. -/
def StartupLive (w : World Slot) : (ids : List I) → StartupValues Slot A ids → List (Option CellName) → Prop
  | [], _, receipts => receipts = []
  | i :: is, (v,vs), some c :: cs =>
      (∃ s, v.2 = some s ∧ atCell i c s w ∧ w.aliases c.2 = 1) ∧ StartupLive w is vs cs
  | _ :: is, (v,vs), none :: cs => v.2 = none ∧ StartupLive w is vs cs
  | _ :: _, _, [] => False

private theorem publish_boundary (w : World Slot) (i : I) (v : Option (Slot i)) :
    Relation.ReflTransGen Boundary w (publish w i v).2 := by
  cases v with
  | none => exact .refl
  | some s => exact .single (.allocate w i s)

theorem publish_sources (w : World Slot) (i : I) (v : Option (Slot i)) :
    (publish w i v).2.stream = w.stream ∧ (publish w i v).2.head = w.head := by
  cases v <;> exact ⟨rfl,rfl⟩

/-- Startup only reads and allocates. In particular it cannot change a
    previously live cell or alias count, even when a tag is repeated. -/
theorem StartupPath.frame {init : ∀ i, Compact.Sampler (A × Option (Slot i))} {h ids c w vs cs d u}
    (run : StartupPath init h ids c w vs cs d u) :
    Relation.ReflTransGen Boundary w u ∧ u.stream = w.stream ∧ (∀ bank, w.head bank ≤ u.head bank) ∧
    ∀ i name s, atCell i name s w → atCell i name s u ∧ u.aliases name.2 = w.aliases name.2 := by
  induction run with
  | nil => exact ⟨.refl,rfl,fun _ => le_rfl,fun _ _ _ atW => ⟨atW,rfl⟩⟩
  | @cons i is c w v vs d u receipts e t chunks draw next ih =>
    obtain ⟨n,drawn⟩ := draw.frame
    obtain ⟨steps,stream,head,old⟩ := ih
    obtain ⟨stream₀,head₀⟩ := publish_sources u i v.2
    refine ⟨(draw.boundaries.trans (publish_boundary u i v.2)).trans steps,
      stream.trans (stream₀.trans (by rw [drawn]; rfl)),?_,?_⟩
    · intro bank
      apply le_trans _ (head bank)
      rw [head₀,drawn]
      by_cases b : bank = false <;> simp [advance,b]
    · intro j name s atW
      have atU : atCell j name s u := drawn.symm ▸ atW
      have keep : atCell j name s (publish u i v.2).2 ∧ (publish u i v.2).2.aliases name.2 = u.aliases name.2 := by
        cases view : v.2 with
        | none => simpa only [view,publish] using And.intro atU (rfl : u.aliases name.2 = u.aliases name.2)
        | some state =>
          obtain ⟨_,live,count⟩ := (newCellLaw u i state).2.2.2.2 j name s atU
          exact ⟨live,count⟩
      obtain ⟨atT,count⟩ := old j name s keep.1
      exact ⟨atT,count.trans (keep.2.trans (by rw [drawn]; rfl))⟩

/-- All published receipts are fresh with respect to any cell live at entry. -/
theorem StartupPath.fresh {init : ∀ i, Compact.Sampler (A × Option (Slot i))} {h ids c w vs cs d u}
    (run : StartupPath init h ids c w vs cs d u) {j old s} (live : atCell j old s w) :
    ∀ name, some name ∈ cs → old.2 ≠ name.2 := by
  induction run with
  | nil => simp
  | @cons i is c w v vs d u receipts e t chunks draw next ih =>
    obtain ⟨k,eq⟩ := draw.frame
    have atU : atCell j old s u := eq.symm ▸ live
    cases product : v.2 with
    | none =>
      intro name mem
      exact ih (by simpa only [product,publish] using atU) name (by simpa [publish] using mem)
    | some state =>
      obtain ⟨apart,kept,_⟩ := (newCellLaw u i state).2.2.2.2 j old s atU
      intro name mem
      rw [publish,List.mem_cons] at mem
      rcases mem with same | later
      · cases Option.some.inj same
        exact apart
      · exact ih (by rw [product]; exact kept) name later

/-- Repeated tags do not identify different occurrences' handles. -/
theorem StartupPath.distinctNames {init : ∀ i, Compact.Sampler (A × Option (Slot i))} {h ids c w vs cs d u}
    (run : StartupPath init h ids c w vs cs d u) :
    (cs.filterMap id).Pairwise (fun first later => first.2 ≠ later.2) := by
  induction run with
  | nil => exact .nil
  | @cons i is c w v vs d u receipts e t chunks draw next ih =>
    cases product : v.2 with
    | none => simpa [publish] using ih
    | some state =>
      change ((newCell u i state).1 :: receipts.filterMap id).Pairwise _
      apply List.Pairwise.cons _ ih
      intro name mem
      obtain ⟨_,receipt,rfl⟩ := List.mem_filterMap.mp mem
      exact next.fresh (j := i) (s := state)
        (by rw [product]; exact (newCellLaw u i state).1) name receipt

/-- The same joint values that were sampled determine the live cells at
    return. This relation does not reconstruct cells from public output. -/
theorem StartupPath.live {init : ∀ i, Compact.Sampler (A × Option (Slot i))} {h ids c w vs cs d u}
    (run : StartupPath init h ids c w vs cs d u) : StartupLive u ids vs cs := by
  induction run with
  | nil => rfl
  | @cons i is c w v vs d u receipts e t chunks draw next ih =>
    generalize hv : v.2 = opt at next ⊢
    cases opt with
    | none => exact ⟨hv,ih⟩
    | some s =>
      have cell := newCellLaw u i s
      have keep := next.frame.2.2.2 i (newCell u i s).1 s cell.1
      exact ⟨⟨s,hv,keep.1,keep.2.trans cell.2.1⟩,ih⟩

omit [DecidableEq I] in
/-- An initialized cell is routable as long as the client holds a token. -/
theorem route_of_live {w : World Slot} {i c s} (live : atCell i c s w)
    (held : w.aliases c.2 ≠ 0) : route w c.2 = some (i,c.1) := by
  simp [route,held,live.2.2]

/-- Reachability carries the well-named invariant through the ordered
    allocation and draw steps, without assuming pairwise independence of
    the observed values and initialized slots. -/
theorem StartupPath.wellNamed {init : ∀ i, Compact.Sampler (A × Option (Slot i))} {h ids c w vs cs d u}
    (run : StartupPath init h ids c w vs cs d u) (good : WellNamed w) : WellNamed u := by
  have go := run.frame.1
  clear run
  induction go with
  | refl => exact good
  | tail _ step ih => exact step.preserves ih

/-- Startup using the native sampler bank leaves the external read head
    untouched. The two original streams themselves are preserved by `frame`. -/
theorem StartupPath.externalHead {init : ∀ i, Compact.Sampler (A × Option (Slot i))} {h ids c w vs cs d u}
    (run : StartupPath init h ids c w vs cs d u) : u.head true = w.head true := by
  induction run with
  | nil => rfl
  | @cons i is c w v vs d u receipts e t chunks draw next ih =>
    obtain ⟨n,eq⟩ := draw.frame
    rw [ih,congrFun (publish_sources u i v.2).2 true,eq]
    simp [advance]

theorem logicalPure_apply (a : A) (xs : List Sampling.Byte) :
    (Compact.Sampler.pure a).logical xs = some (a,xs) := by
  change some (a,(Compact.cursor xs).view) = _
  rw [Compact.view_cursor]

theorem logicalBind_apply {B : Type} (p : Compact.Sampler A) (f : A → Compact.Sampler B)
    (xs : List Sampling.Byte) : (p.bind f).logical xs =
    match p.logical xs with
    | none => none
    | some (x,tail) => (f x).logical tail := by
  rw [Compact.Sampler.logical_bind]
  change (Option.bind (p.logical xs) (fun (x,tail) => (f x).logical tail)) = _
  cases p.logical xs <;> rfl

omit [DecidableEq I] in
private theorem startupTrace_split (init : ∀ i, Compact.Sampler (A × Option (Slot i)))
    (i : I) (is : List I) (v : A × Option (Slot i)) (vs : StartupValues Slot A is)
    (tr : Sampling.Trace (startupSampler init (i::is)).logical (v,vs)) :
    ∃ (first : Sampling.Trace (init i).logical v)
      (rest : Sampling.Trace (startupSampler init is).logical vs), tr.val = first.val ++ rest.val := by
  have hit := tr.property
  change ((init i).bind fun x => (startupSampler init is).bind fun xs => Compact.Sampler.pure (x,xs)).logical tr.val = _ at hit
  rw [logicalBind_apply] at hit
  split at hit
  · contradiction
  next x tail first =>
    rw [logicalBind_apply] at hit
    split at hit
    · contradiction
    next xs t second =>
      rw [logicalPure_apply] at hit
      cases Option.some.inj hit
      obtain ⟨used,split,extend⟩ := (init i).logical_causal _ _ _ first
      exact ⟨⟨used,by simpa only [List.append_nil] using extend []⟩,⟨tail,second⟩,split⟩

/-- A successful trace of the joint startup sampler executes in order on
    one source cursor and one heterogeneous heap. Subsequent children start
    at the previous returned cursor and see its actual allocations. -/
theorem startupPath_of_trace (init : ∀ i, Compact.Sampler (A × Option (Slot i)))
    (ids : List I) (h start : Nat) (w : World Slot) (c : Compact.Cursor)
    (opened : h ≤ w.head false) (ready : Entropy.CursorAt (w.stream false) start (w.head false) c)
    (vs : StartupValues Slot A ids) (tr : Sampling.Trace (startupSampler init ids).logical vs)
    (seen : Entropy.slice (w.stream false) start tr.val.length = tr.val) :
    ∃ cs d u, StartupPath init h ids c w vs cs d u ∧
      Entropy.CursorAt (w.stream false) (start+tr.val.length) (u.head false) d := by
  induction ids generalizing w c start with
  | nil =>
    cases vs
    have prop := tr.property
    change (Compact.Sampler.pure ()).logical tr.val = some ((),[]) at prop
    rw [logicalPure_apply] at prop
    have empty : tr.val = [] := congrArg Prod.snd (Option.some.inj prop)
    exact ⟨[],c,w,.nil _ _,by rwa [empty,List.length_nil,Nat.add_zero]⟩
  | cons i is ih =>
    obtain ⟨v,vs⟩ := vs
    obtain ⟨first,rest,split⟩ := startupTrace_split init i is v vs tr
    rw [split,List.length_append,← Entropy.slice_append] at seen
    have firstSeen : Entropy.slice (w.stream false) start first.val.length = first.val := by
      have eq := congrArg (List.take first.val.length) seen
      simpa [List.take_append,Entropy.slice_length] using eq
    have restSeen : Entropy.slice (w.stream false) (start+first.val.length) rest.val.length = rest.val := by
      rw [firstSeen,List.append_cancel_left_eq] at seen
      exact seen
    obtain ⟨chunks,d,n,draw,cur⟩ := samplerPath_of_trace (init i) false h w opened start c ready v first firstSeen
    let u := (publish (advance w false n) i v.2).2
    obtain ⟨stream,head⟩ := publish_sources (advance w false n) i v.2
    have atStream : u.stream false = w.stream false := congrFun stream false
    have atHead : u.head false = w.head false+n := by rw [congrFun head false]; simp [advance]
    have cur' : Entropy.CursorAt (u.stream false) (start+first.val.length) (u.head false) d := by
      rwa [atStream,congrFun head false]
    obtain ⟨cs,e,t,run,returned⟩ := ih (start+first.val.length) u d (by rw [atHead]; omega) cur' vs rest
      (by rwa [atStream])
    refine ⟨_,e,t,.cons draw run,?_⟩
    rw [atStream] at returned
    simpa only [split,List.length_append,Nat.add_assoc] using returned

theorem StartupPath.unique {init : ∀ i, Compact.Sampler (A × Option (Slot i))} {h ids c w vs cs d u}
    (run : StartupPath init h ids c w vs cs d u) {vs' cs' e t}
    (other : StartupPath init h ids c w vs' cs' e t) : vs = vs' ∧ cs = cs' ∧ d = e ∧ u = t := by
  induction run generalizing e t cs' with
  | nil => cases other; exact ⟨rfl,rfl,rfl,rfl⟩
  | cons draw next ih =>
    cases other with
    | cons draw' next' =>
      obtain ⟨_,v,d,u⟩ := draw.unique draw'
      cases v; cases d; cases u
      obtain ⟨vs,cs,e,t⟩ := ih next'
      cases vs; cases cs; cases e; cases t
      exact ⟨rfl,rfl,rfl,rfl⟩

omit [DecidableEq I] in
theorem startupSampler_normalized (init : ∀ i, Compact.Sampler (A × Option (Slot i)))
    (normal : ∀ i, (init i).Normalized) (ids : List I) : (startupSampler init ids).Normalized := by
  induction ids with
  | nil => exact Compact.Sampler.pure_normalized _
  | cons i is ih =>
    exact Compact.Sampler.normalized_bind _ _ (normal i) fun _ =>
      Compact.Sampler.normalized_bind _ _ ih fun _ => Compact.Sampler.pure_normalized _

open MeasureTheory in
/-- The law is joint in the observation and retained initial states. The
    existence event refers to the path that actually published the receipts. -/
theorem startupPath_history (init : ∀ i, Compact.Sampler (A × Option (Slot i))) (ids : List I)
    (normal : ∀ i, (init i).Normalized) (xs ys : List Sampling.Byte)
    (w : (Entropy.Stream × Entropy.Stream) → World Slot)
    (c : (Entropy.Stream × Entropy.Stream) → Compact.Cursor) (h : Nat)
    (ready : ∀ᵐ z ∂coins, z ∈ history xs ys →
      (w z).stream false = z.1 ∧ h ≤ (w z).head false ∧
      Entropy.CursorAt z.1 xs.length ((w z).head false) (c z)) (vs : StartupValues Slot A ids) :
    coins (history xs ys ∩ {z | ∃ cs d u, StartupPath init h ids (c z) (w z) vs cs d u}) =
      coins (history xs ys) * (startupSampler init ids).law vs := by
  refine history_of_traces _ (startupSampler_normalized init normal ids) xs ys
    (fun z a => ∃ cs d u, StartupPath init h ids (c z) (w z) a cs d u) ?_ ?_ vs
  · filter_upwards [ready] with z zr hz a tr hit
    obtain ⟨stream,live,cur⟩ := zr hz
    rw [← stream] at cur hit
    obtain ⟨cs,d,u,run,_⟩ := startupPath_of_trace init ids h xs.length (w z) (c z) live cur a tr hit
    exact ⟨cs,d,u,run⟩
  · rintro z a b ⟨_,_,_,first⟩ ⟨_,_,_,second⟩
    exact (first.unique second).1

#print axioms StartupPath.externalHead
#print axioms StartupPath.wellNamed
#print axioms StartupPath.unique
#print axioms startupSampler_normalized
#print axioms startupPath_history
#print axioms StartupPath.frame
#print axioms StartupPath.fresh
#print axioms StartupPath.distinctNames
#print axioms StartupPath.live
#print axioms startupPath_of_trace

end OpenDP.Dynamic.ReferenceModel
