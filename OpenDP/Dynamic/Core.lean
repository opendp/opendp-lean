module

public import OpenDP.Dynamic.Definitions
import all OpenDP.Dynamic.Definitions
public import OpenDP.Measurements.PoissonFloatArray
import OpenDP.Measurements.PrivateCandidateConstructors
import Init.Internal.Order.MonadTail
import all Init.System.IO
import all Init.System.ST
import all Init.Control.State

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

open FloatLib.Floats.Formats.BinaryInterchange

/-- These operational equations use private imports only in their proofs.
    They describe Lean's actual monad, not a replacement IO model. -/
private theorem ioAdapt_apply (f : IO.Error → E) (r : IO A) (w : Void IO.RealWorld) :
    IO.toEIO f r w = (match r w with
      | .ok a v => .ok a v
      | .error err v => .error (f err) v) := by
  unfold IO.toEIO EIO.adapt
  cases r w <;> rfl

private theorem eioAdapt_success (f : E → F) (r : EIO E A) (w u : Void IO.RealWorld)
    (a : A) (he : EIO.adapt f r w = .ok a u) : r w = .ok a u := by
  unfold EIO.adapt at he
  cases hr : r w with
  | error e v =>
    rw [hr] at he
    contradiction
  | ok b v =>
    rw [hr] at he
    change EST.Out.ok b v = EST.Out.ok a u at he
    cases he
    rfl

private theorem eioPure_apply (a : A) (w : Void IO.RealWorld) :
    (Pure.pure a : EIO E A) w = .ok a w := rfl

private theorem eioBind_apply (r : EIO E A) (f : A → EIO E B) (w : Void IO.RealWorld) :
    (r >>= f) w = (match r w with
      | .ok a v => f a v
      | .error err v => .error err v) := by
  change EST.bind r f w = _
  unfold EST.bind
  cases r w <;> rfl

private theorem eioThrow_apply (e : E) (w : Void IO.RealWorld) :
    (throw e : EIO E A) w = .error e w := rfl

private theorem eioFinally_apply (r : EIO E A) (f : Option A → EIO E B)
    (w : Void IO.RealWorld) :
    (tryFinally' r f) w = (match r w with
      | .ok a v => match f (some a) v with
        | .ok b u => .ok (a,b) u
        | .error e u => .error e u
      | .error e v => match f none v with
        | .ok _ u => .error e u
        | .error e' u => .error e' u) := by
  change (@MonadFinally.tryFinally' (EST E IO.RealWorld) instMonadFinallyEST A B r f) w = _
  simp only [MonadFinally.tryFinally']
  cases h : r w with
  | ok a v => cases hf : f (some a) v <;> simp_all
  | error e v => cases hf : f none v <;> simp_all

private theorem baseIOBind_apply (r : BaseIO A) (f : A → BaseIO B) (w : Void IO.RealWorld) :
    (r >>= f) w = (match r w with | .mk a v => f a v) := by
  change ST.bind r f w = _
  unfold ST.bind
  cases r w
  rfl

/-- The actual native reservation first snapshots the slot, prepares its
    charge outside the mutex, and then conditionally commits it. A finalizer
    is tied to the committed generation. -/
theorem reserveBudgetQuery_apply (state : Std.Mutex (BudgetSlot R))
    (charge : R → C → Option R) (g : C) (w : Void IO.RealWorld) :
    reserveBudgetQuery state charge g w =
      (match mutexSnapshot state id w with
        | .mk snapshot v =>
          match snapshot.ready.bind (charge · g) with
          | none => .mk none v
          | some next =>
            match mutexTransition state (fun slot => commitBudgetSlot slot snapshot.generation next) v with
            | .mk token s => .mk (token.map fun ticket =>
                mutexTransition state (fun slot => (finishBudgetSlot slot ticket,()))) s) := by
  unfold reserveBudgetQuery reserveBudgetQueryWith
  rw [baseIOBind_apply]
  cases mutexSnapshot state id w with
  | mk snapshot v =>
    dsimp only
    cases hn : snapshot.ready.bind (charge · g) with
    | none => rfl
    | some next =>
      change ((mutexTransition state (fun slot => commitBudgetSlot slot snapshot.generation next)) >>=
        fun token => pure (token.map fun ticket =>
          mutexTransition state (fun slot => (finishBudgetSlot slot ticket,())))) v = _
      rw [baseIOBind_apply]
      cases hc : mutexTransition state (fun slot => commitBudgetSlot slot snapshot.generation next) v
      simp only [hc]
      rfl

/-- An authorized release identifies the actual snapshot, charge, commit
    and finalizer actions. The runtime must supply the mutex semantics of
    these actions; this equation does not postulate a model of RealWorld. -/
theorem reserveBudgetQuery_authorized (state : Std.Mutex (BudgetSlot R))
    (charge : R → C → Option R) (g : C) (w u : Void IO.RealWorld) (finish : BaseIO Unit)
    (he : reserveBudgetQuery state charge g w = .mk (some finish) u) :
    ∃ snapshot v next ticket,
      mutexSnapshot state id w = .mk snapshot v ∧
      snapshot.ready.bind (charge · g) = some next ∧
      mutexTransition state (fun slot => commitBudgetSlot slot snapshot.generation next) v =
        .mk (some ticket) u ∧
      finish = mutexTransition state (fun slot => (finishBudgetSlot slot ticket,())) := by
  rw [reserveBudgetQuery_apply] at he
  cases hs : mutexSnapshot state id w with
  | mk snapshot v =>
    simp only [hs] at he
    cases hn : snapshot.ready.bind (charge · g) with
    | none => simp [hn] at he
    | some next =>
      simp only [hn] at he
      cases hc : mutexTransition state (fun slot => commitBudgetSlot slot snapshot.generation next) v with
      | mk token s =>
        simp only [hc] at he
        cases token with
        | none => simp at he
        | some ticket =>
          injection he with hf hu
          cases hu
          cases hf
          exact ⟨snapshot,v,next,ticket,rfl,hn,hc,rfl⟩

/-- The native reservation driver skips the release on failed admission and
    finalizes an admitted reservation even when the release fails. A
    finalizer error takes precedence over a release error. -/
theorem runReservedQuery_apply (reserve : EIO E (Option F)) (finish : F → EIO E Unit)
    (release : Unit → EIO E A) (w : Void IO.RealWorld) :
    runReservedQuery reserve finish release w = (match reserve w with
      | .error e s => .error e s
      | .ok none s => .ok none s
      | .ok (some t) s => match release () s with
        | .ok a v => match finish t v with
          | .ok _ u => .ok (some a) u
          | .error e u => .error e u
        | .error e v => match finish t v with
          | .ok _ u => .error e u
          | .error e' u => .error e' u) := by
  unfold runReservedQuery
  rw [eioBind_apply]
  cases reserve w with
  | error e s => rfl
  | ok token s =>
    cases token with
    | none => rfl
    | some t =>
      change ((tryFinally' (release ()) (fun _ => finish t) >>= fun a => pure (some a.1)) :
        EIO E (Option A)) s = _
      rw [eioBind_apply,eioFinally_apply]
      cases he : release () s with
      | error e v => cases hf : finish t v <;> simp_all
      | ok a v =>
        cases hf : finish t v with
        | error e u => simp_all
        | ok b u => simp_all [eioPure_apply]

private theorem baseIOLift_apply (r : BaseIO A) (w : Void IO.RealWorld) :
    (monadLift r : EIO E A) w = (match r w with | .mk a s => .ok a s) := by
  change BaseIO.toEIO r w = _
  rfl

/-- Operational correspondence of the budget driver, independent of the
    reservation's state representation. The public cost selects the
    reservation and an accepted token is finalized on either release outcome. -/
theorem runBudgetQuery_apply
    (reserve : PrivacyGuarantee → BaseIO (Option (BaseIO Unit)))
    (cost : EIO E PrivacyGuarantee) (release : Unit → EIO E A) (w : Void IO.RealWorld) :
    runBudgetQuery reserve cost release w =
      (match cost w with
        | .error e v => .error e v
        | .ok g v => match reserve g v with
          | .mk none s => .ok none s
          | .mk (some finish) s => match release () s with
            | .ok a t => match finish t with
              | .mk _ u => .ok (some a) u
            | .error e t => match finish t with
              | .mk _ u => .error e u) := by
  unfold runBudgetQuery
  rw [runReservedQuery_apply,eioBind_apply]
  cases hc : cost w with
  | error e v => simp_all
  | ok g v =>
    simp only [baseIOLift_apply]
    cases hm : reserve g v with
    | mk token s =>
      cases token with
      | none => simp_all
      | some finish =>
        cases hr : release () s with
        | error e t =>
          cases hf : finish t
          simp_all
        | ok a t =>
          cases hf : finish t
          simp_all

/-- Successful execution contains a successful reservation, release and
    finalizer, in that order. The accounting transition is separate. -/
theorem runReservedQuery_success (reserve : EIO E (Option F)) (finish : F → EIO E Unit)
    (release : Unit → EIO E A) (w u : Void IO.RealWorld) (a : A)
    (h : runReservedQuery reserve finish release w = .ok (some a) u) :
    ∃ t s v, reserve w = .ok (some t) s ∧
      release () s = .ok a v ∧ finish t v = .ok () u := by
  rw [runReservedQuery_apply] at h
  cases hr : reserve w with
  | error e s =>
    rw [hr] at h
    contradiction
  | ok token s =>
    rw [hr] at h
    cases token with
    | none => cases h
    | some t =>
      cases he : release () s with
      | error e v =>
        simp only [he] at h
        cases hf : finish t v <;> simp only [hf] at h <;> cases h
      | ok b v =>
        simp only [he] at h
        cases hf : finish t v with
        | error e z =>
          simp only [hf] at h
          cases h
        | ok c z =>
          cases c
          simp only [hf] at h
          cases h
          exact ⟨t,s,v,rfl,he,hf⟩

theorem releasePure_apply (a : A) (h : IO.FS.Handle) (c : Compact.Cursor)
    (w : Void IO.RealWorld) : (Pure.pure a : Release A) h c w = .ok (a,c) w := by
  change (pure (a,c) : EIO Error (A × Compact.Cursor)) w = _
  exact eioPure_apply _ _

theorem releaseBind_apply (r : Release A) (f : A → Release B)
    (h : IO.FS.Handle) (c : Compact.Cursor) (w : Void IO.RealWorld) :
    (r >>= f) h c w = (match r h c w with
      | .ok (a,d) v => f a h d v
      | .error err v => .error err v) := by
  change ((r h c >>= fun z => f z.1 h z.2) : EIO Error (B × Compact.Cursor)) w = _
  rw [eioBind_apply]
  cases r h c w with
  | ok z v => cases z; rfl
  | error err v => rfl

private theorem releaseFollows_bind {r : Release A} {p : Compact.Sampler A}
    {f : A → Release B} {q : A → Compact.Sampler B}
    (hr : Entropy.Follows r p.logical) (hf : ∀ a, Entropy.Follows (f a) (q a).logical) :
    Entropy.Follows (show Release B from r >>= f) (p.bind q).logical := by
  intro h ω offsets reads i j c w hc hw b t ht
  have htape := (congrFun (Compact.Sampler.logical_bind p q) t.val).symm.trans t.property
  change (p.logical t.val >>= fun (a,rest) => (q a).logical rest) = some (b,[]) at htape
  cases hp : p.logical t.val with
  | none => simp [hp] at htape
  | some z =>
    obtain ⟨a,rest⟩ := z
    have hq : (q a).logical rest = some (b,[]) := by simpa [hp] using htape
    obtain ⟨used,hs,hu⟩ := p.logical_causal _ _ _ hp
    let u : Sampling.Trace p.logical a := ⟨used,by simpa using hu []⟩
    let v : Sampling.Trace (q a).logical b := ⟨rest,hq⟩
    rw [hs,List.length_append,← Entropy.slice_append] at ht
    obtain ⟨hu',hv'⟩ := List.append_inj ht (by simp)
    obtain ⟨d,z,k,hrun,hjk,hd,hz⟩ := hr h ω offsets reads i j c w hc hw a u hu'
    obtain ⟨e,y,l,he,hkl,he',hy⟩ := hf a h ω offsets reads (i+used.length) k d z hd hz b v hv'
    refine ⟨e,y,l,?_,hjk.trans hkl,?_,hy⟩
    · change (r >>= f) h c w = _
      rw [releaseBind_apply,hrun]
      exact he
    · simpa only [hs,List.length_append, Nat.add_assoc] using he'

theorem Release.followsWithin_bind {r : Release A} {p : Compact.Sampler A}
    {f : A → Release B} {q : A → Compact.Sampler B} {cap : Nat}
    (hr : Entropy.FollowsWithin r p.logical cap)
    (hf : ∀ a, Entropy.FollowsWithin (f a) (q a).logical cap) :
    Entropy.FollowsWithin (show Release B from r >>= f) (p.bind q).logical cap := by
  intro h ω offsets limit reads i j c w hc hw b t ht budget
  have htape := (congrFun (Compact.Sampler.logical_bind p q) t.val).symm.trans t.property
  change (p.logical t.val >>= fun (a,rest) => (q a).logical rest) = some (b,[]) at htape
  cases hp : p.logical t.val with
  | none => simp [hp] at htape
  | some z =>
    obtain ⟨a,rest⟩ := z
    have hq : (q a).logical rest = some (b,[]) := by simpa [hp] using htape
    obtain ⟨used,hs,hu⟩ := p.logical_causal _ _ _ hp
    let u : Sampling.Trace p.logical a := ⟨used,by simpa using hu []⟩
    let v : Sampling.Trace (q a).logical b := ⟨rest,hq⟩
    rw [hs,List.length_append,← Entropy.slice_append] at ht
    rw [hs,List.length_append,← Nat.add_assoc] at budget
    obtain ⟨hu',hv'⟩ := List.append_inj ht (by simp)
    have endpoints : i+used.length ≤ i+used.length+rest.length := Nat.le_add_right ..
    obtain ⟨d,z,k,hrun,hjk,hk,hd,hz⟩ := hr h ω offsets limit reads i j c w hc hw a u hu'
      ((Entropy.readHorizon_target_mono cap j endpoints).trans budget)
    have next := Entropy.readHorizon_chain endpoints hjk hk
    obtain ⟨e,y,l,he,hkl,hl,he',hy⟩ := hf a h ω offsets limit reads (i+used.length) k d z hd hz b v hv'
      (next.trans budget)
    refine ⟨e,y,l,?_,hjk.trans hkl,?_,?_,hy⟩
    · change (r >>= f) h c w = _
      rw [releaseBind_apply,hrun]
      exact he
    · simpa only [hs,List.length_append,Nat.add_assoc] using hl.trans next
    · simpa only [hs,List.length_append, Nat.add_assoc] using he'

theorem Release.followsWithin_pure (a : A) (cap : Nat) :
    Entropy.FollowsWithin (pure a : Release A) (Compact.Sampler.pure a).logical cap := by
  intro h ω offsets limit _ i j c w hc hw b t _ _
  have he : some (a,t.val) = some (b,[]) := by
    simpa [Compact.Sampler.logical, Compact.Sampler.run_pure, Compact.viewResult] using t.property
  obtain ⟨rfl,hnil⟩ := Prod.mk.inj (Option.some.inj he)
  exact ⟨c,w,j,releasePure_apply a h c w,le_rfl,Entropy.le_readHorizon ..,by simpa [hnil] using hc,hw⟩

theorem Release.followsWithin_map {r : Release A} {p : Compact.Sampler A} {cap : Nat}
    (h : Entropy.FollowsWithin r p.logical cap) (f : A → B) :
    Entropy.FollowsWithin (show Release B from r >>= fun a => pure (f a)) (p.map f).logical cap :=
  Release.followsWithin_bind h (fun a => Release.followsWithin_pure (f a) cap)

theorem Release.Refines.pure (a : A) :
    Release.Refines (pure a) (Compact.Sampler.pure a) where
  support := by
    intro h c w b d u he
    rw [releasePure_apply] at he
    cases he
    exact ⟨[],by simp [Compact.Sampler.logical, Compact.Sampler.run_pure, Compact.viewResult]⟩
  follows := by
    intro h ω offsets _ i j c w hc hw b t _
    have he : some (a,t.val) = some (b,[]) := by
      simpa [Compact.Sampler.logical, Compact.Sampler.run_pure, Compact.viewResult] using t.property
    have hval := Option.some.inj he
    have hab : a = b := congrArg Prod.fst hval
    have hnil : t.val = [] := congrArg Prod.snd hval
    subst b
    exact ⟨c,w,j,rfl,le_rfl,by simpa [hnil] using hc,hw⟩

/-- Compose the actual effectful actions; the second action starts with
    the cursor returned by the first. Only the proof mentions the tape. -/
theorem Release.Refines.bind {r : Release A} {p : Compact.Sampler A}
    {f : A → Release B} {q : A → Compact.Sampler B}
    (hr : Release.Refines r p) (hf : ∀ a, Release.Refines (f a) (q a)) :
    Release.Refines (r >>= f) (p.bind q) := by
  refine ⟨?_,releaseFollows_bind hr.follows (fun a => (hf a).follows)⟩
  intro h c w b e u he
  rw [releaseBind_apply] at he
  cases hs : r h c w with
  | error err v => rw [hs] at he; contradiction
  | ok z v =>
    obtain ⟨a,d⟩ := z
    rw [hs] at he
    obtain ⟨xs,hx⟩ := hr.support h c w a d v hs
    obtain ⟨ys,hy⟩ := (hf a).support h d v b e u he
    refine ⟨xs ++ ys,?_⟩
    rw [Compact.Sampler.logical_bind,← List.append_assoc]
    change (p.logical ((c.view ++ xs) ++ ys) >>= fun (a,rest) =>
      (q a).logical rest) = _
    rw [p.extend hx ys]
    exact hy

/-- A change of sampler representation with the same finite observation
    does not change the native correspondence. -/
theorem Release.Refines.congr {r : Release A} {p q : Compact.Sampler A}
    (hr : Release.Refines r p) (he : p.logical = q.logical) :
    Release.Refines r q where
  support := by
    intro h c w a d u hrun
    obtain ⟨more,hm⟩ := hr.support h c w a d u hrun
    exact ⟨more,he ▸ hm⟩
  follows := he ▸ hr.follows

/-- The tail-recursive `List.mapM` loop preserves both the release order
    and the read head. Its accumulator is only deterministic postprocessing. -/
theorem Release.Refines.traverseMapped (r : Y → Release A) (f : X → Y)
    (p : X → Compact.Sampler A) (xs : List X)
    (hr : ∀ x ∈ xs, Release.Refines (r (f x)) (p x)) :
    Release.Refines ((xs.map f).mapM r) (Compact.Sampler.traverse p xs) := by
  change Release.Refines (List.mapM.loop r (xs.map f) []) _
  suffices ∀ acc : List A, Release.Refines (List.mapM.loop r (xs.map f) acc)
      (Compact.Sampler.map (acc.reverse ++ ·) (Compact.Sampler.traverse p xs)) by
    apply (this []).congr
    change (Compact.Sampler.map id (Compact.Sampler.traverse p xs)).logical = _
    exact Compact.Sampler.map_id _
  intro acc
  induction xs generalizing acc with
  | nil =>
    rw [List.map_nil,List.mapM.loop]
    apply (Release.Refines.pure acc.reverse).congr
    funext tape
    simp only [Compact.Sampler.logical,Compact.Sampler.map,Compact.Sampler.run_bind,
      Compact.Sampler.traverse_run_nil,Compact.Sampler.run_pure]
    change Compact.viewResult (some (acc.reverse,Compact.cursor tape)) =
      Compact.viewResult (some (acc.reverse ++ [],Compact.cursor tape))
    rw [List.append_nil]
  | cons x xs ih =>
    rw [List.map_cons,List.mapM.loop]
    apply ((hr x (by simp)).bind (fun a => ih (fun y hy => hr y (by simp [hy])) (a::acc))).congr
    funext tape
    simp only [Compact.Sampler.logical,Compact.Sampler.map,Compact.Sampler.pair,
      Compact.Sampler.traverse_run_cons,Compact.Sampler.run_bind,Compact.Sampler.run_pure]
    cases (p x).run (Compact.cursor tape) with
    | none => rfl
    | some z =>
      obtain ⟨a,c⟩ := z
      cases he : (Compact.Sampler.traverse p xs).run c <;>
        simp [he,List.reverse_cons,List.append_assoc]

/-- Deterministic postprocessing preserves the successful tape correspondence. -/
theorem Release.Refines.map {r : Release A} {p : Compact.Sampler A}
    (hr : Release.Refines r p) (f : A → B) :
    Release.Refines (r >>= fun a => Pure.pure (f a)) (Compact.Sampler.map f p) :=
  hr.bind (fun a => Release.Refines.pure (f a))

/-- Successful sampler-backed returns lie in the range of the encoder.
    This is pointwise, not merely an almost-sure property of the law. -/
theorem Release.Refines.map_return {r : Release B} {p : Compact.Sampler A} {f : A → B}
    (hr : Release.Refines r (p.map f)) (h : IO.FS.Handle) (c : Compact.Cursor) (w : Void IO.RealWorld)
    (b : B) (d : Compact.Cursor) (u : Void IO.RealWorld) (ok : r h c w = .ok (b,d) u) :
    ∃ a, b = f a := by
  obtain ⟨more,support⟩ := hr.support h c w b d u ok
  unfold Compact.Sampler.map at support
  rw [Compact.Sampler.logical_bind] at support
  change (p.logical (c.view ++ more) >>= fun (a,tail) => (Compact.Sampler.pure (f a)).logical tail) = _ at support
  cases hlogical : p.logical (c.view ++ more) with
  | none => simp [hlogical] at support
  | some result =>
    obtain ⟨a,tail⟩ := result
    rw [hlogical] at support
    change some (f a,(Compact.cursor tail).view) = some (b,d.view) at support
    rw [Compact.view_cursor] at support
    exact ⟨a,(congrArg Prod.fst (Option.some.inj support)).symm⟩

def Error.ofEntropyError : IO.Error → Error
  | .interrupted .. => .interrupted
  | _ => .entropy

/-- All sampler-backed native releases use the same entropy driver. -/
def samplerRelease (p : Compact.Sampler A) : Release A :=
  fun h c => IO.toEIO Error.ofEntropyError (p.runBuffered h c)

theorem samplerRelease_followsWithin (p : Compact.Sampler A) {cap : Nat} (bound : p.RefillBound cap) :
    Entropy.FollowsWithin (samplerRelease p) p.logical cap := by
  intro h ω offsets limit reads i j c w hc hw a t ht budget
  obtain ⟨d,u,k,he,hk,within,hd,hu⟩ := p.runBuffered_followsHorizon bound (reads.mono budget)
    i j c w hc hw a t ht le_rfl
  exact ⟨d,u,k,by simp only [samplerRelease,ioAdapt_apply,he],hk,within,hd,hu⟩

theorem samplerRelease_refines (p : Compact.Sampler A) :
    Release.Refines (samplerRelease p) p where
  support := by
    intro h c w a d u he
    unfold samplerRelease at he
    simp only [ioAdapt_apply,Compact.Sampler.runBuffered,eioBind_apply,eioPure_apply] at he
    cases hs : p.runBufferedCertified h c w with
    | error err t => rw [hs] at he; contradiction
    | ok r t =>
      rw [hs] at he
      obtain ⟨⟨b,e⟩,chunks,hchunks⟩ := r
      cases he
      exact ⟨_,hchunks.sound⟩
  follows := by
    intro h ω offsets reads i j c w hc hw a t ht
    obtain ⟨d,u,k,he,hk,hd,hu⟩ := p.runBuffered_follows h ω offsets reads i j c w hc hw a t ht
    exact ⟨d,u,k,by simp only [samplerRelease,ioAdapt_apply,he],hk,hd,hu⟩

def DomainKey.accepts (k : DomainKey) (d : k.spec.D)
    (x : @Domain.Carrier k.spec.D k.spec.inst) : Bool :=
  @decide (@Domain.member k.spec.D k.spec.inst d x) (k.spec.memberDecidable d x)

def SpaceKey.accepts (k : SpaceKey) (d : k.D) (x : @Domain.Carrier k.D k.domainInst) : Bool :=
  k.domain.accepts d x

/-- The executable membership decision checks the very proposition used
    by the typed framework, including the declared foreign membership test. -/
theorem SpaceKey.accepts_sound (k : SpaceKey) (d : k.D)
    (x : @Domain.Carrier k.D k.domainInst) (h : k.accepts d x = true) :
    @Domain.member k.D k.domainInst d x := by
  exact @of_decide_eq_true _ (k.domain.spec.memberDecidable d x) h


/-- The type indices carry the selected instances, including when a
    concrete space key is only known at runtime. Keep this dispatch local. -/
local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- Logical input identity; this proposition does not expose the data
    through an executable projection. -/
@[no_expose] def PackedQueryable.Stores (q : PackedQueryable)
    (x : Domain.Carrier q.input.kind.D) : Prop :=
  q.data = x

theorem PackedQueryable.stored_member (q : PackedQueryable)
    (x : Domain.Carrier q.input.kind.D) (hx : q.Stores x) :
    Domain.member q.input.domain x := by
  change q.data = x at hx
  exact hx ▸ q.valid

theorem PackedQueryable.exists_stored (q : PackedQueryable) :
    ∃ x, q.Stores x ∧ Domain.member q.input.domain x :=
  ⟨q.data,rfl,q.valid⟩

def Value.as (v : Value) (c : Code) : Option c.denote :=
  match v with
  | .mk k x => if h : k = c then some (h ▸ x) else none
  | _ => none

def Value.read (v : Value) (c : Code) : Except Error c.denote :=
  match v.as c with
  | some x => .ok x
  | none => .error .type

/-- Successful decoding identifies the complete tagged value, not just its ABI tag. -/
theorem Value.read_sound (v : Value) (c : Code) (x : c.denote)
    (h : v.read c = .ok x) : v = .mk c x := by
  cases v with
  | mk k y =>
    by_cases hk : k = c
    · subst k
      have he : y = x := by simpa [Value.read, Value.as] using h
      subst x
      rfl
    · simp [Value.read, Value.as, hk] at h
  | _ => simp [Value.read, Value.as] at h

def Value.pair (a b : Value) : Value :=
  match a,b with
  | .mk ca x,.mk cb y => .mk (.pair ca cb) (x,y)
  | _,_ => .product a b

def Value.first : Value → Option Value
  | .mk (.pair a _) (x, _) => some (.mk a x)
  | .mk (.partition _) (n,_,_) => some (.mk .nat n)
  | .product a _ => some a
  | _ => none

def Value.second : Value → Option Value
  | .mk (.pair _ b) (_, y) => some (.mk b y)
  | .mk (.partition q) (_,x,y) => some (.mk (.pair q q) (x,y))
  | .product _ b => some b
  | _ => none

-- Non-Code values have their own stable interchange tags.
/-- Runtime-local opaque objects are never interpreted by Lean. The
    runtime discriminator prevents cross-language token interpretation. -/
@[no_expose, export odp_lean_host_object]
def ffiHostObject (runtime : UInt8) (reference : HostReference) : Value :=
  .mk .host (runtime,reference)

@[no_expose, export odp_lean_host_token]
def ffiHostToken (v : Value) (runtime : UInt8) : Option UInt64 := do
  let (owner,reference) ← v.as .host
  if owner = runtime then some (reference ()) else none

def Value.listTag : UInt64 := 14
def Value.queryableTag : UInt64 := 15
def Value.optionalTag : UInt64 := 23

def Value.tag : Value → UInt64
  | .mk c _ => c.tag
  | .product _ _ => (Code.pair .nat .nat).tag
  | .list _ => Value.listTag
  | .queryable _ => Value.queryableTag
  | .odometer _ => 16
  | .realizedLoss _ => 17
  | .optional _ => Value.optionalTag

/-- The canonical compatibility proposition determines whether a domain
    and metric may be combined. -/
def SpaceKey.compatibleDecidable (k : SpaceKey) (d : k.D) (m : k.M) :
    Decidable (MetricSpace.compatible d m) := by
  rcases k with ⟨dk,mk⟩
  cases dk <;> cases mk <;>
    first
    | exact isTrue True.intro
    | exact isFalse (fun h => h)
    | change Decidable (_ = false)
      infer_instance
    | change Decidable (0 < (_ : Nat))
      infer_instance
    | change Decidable (0 < (_ : Nat) ∧ _ = false)
      infer_instance

@[no_expose] def checkedSpace (k : SpaceKey) (d : k.D) (m : k.M) : Option PackedSpace :=
  letI := k.compatibleDecidable d m
  if h : @MetricSpace.compatible k.D k.M k.domainInst k.metricInst k.spaceInst d m then
    some ⟨k,d,m,h⟩
  else none

def makeSpace (dk : DomainKey) (d : dk.spec.D) (selector : UInt8) : Option PackedSpace := do
  let mk ← MetricKey.ofSelector selector
  let m ← mk.spec.value
  checkedSpace ⟨dk,mk⟩ d m

@[export odp_lean_space_new]
def ffiSpaceNew (d : PackedDomain) (metric : UInt8) : Option PackedSpace :=
  makeSpace d.kind d.domain metric

@[export odp_lean_domain_carrier_tag]
def ffiDomainCarrierTag (d : PackedDomain) : Option UInt64 := some d.kind.spec.code.tag

@[export odp_lean_domain_member]
def ffiDomainMember (d : PackedDomain) (v : Value) : Option UInt64 := do
  let raw ← v.as d.kind.spec.code
  return if d.kind.accepts d.domain (cast d.kind.spec.carrier_eq.symm raw) then 1 else 0

def PackedDomain.info (d : PackedDomain) : DomainInfo := d.kind.spec.info d.domain

@[export odp_lean_domain_lower]
def ffiDomainLower (d : PackedDomain) : Option Value := d.info.lower.map (fun x => .mk x.1 x.2)

@[export odp_lean_domain_upper]
def ffiDomainUpper (d : PackedDomain) : Option Value := d.info.upper.map (fun x => .mk x.1 x.2)

@[export odp_lean_domain_integer_width]
def ffiDomainIntegerWidth (d : PackedDomain) : Option UInt64 := some d.info.integerWidth

@[export odp_lean_domain_nan]
def ffiDomainNan (d : PackedDomain) : Option UInt64 := some (if d.info.nan then 1 else 0)

def PackedSpace.info (s : PackedSpace) : DomainInfo := s.kind.domain.spec.info s.domain

@[export odp_lean_space_domain]
def ffiSpaceDomain (s : PackedSpace) : PackedDomain := ⟨s.kind.domain,s.domain⟩

@[export odp_lean_space_member]
def ffiSpaceMember (s : PackedSpace) (v : Value) : Option UInt64 := do
  ffiDomainMember ⟨s.kind.domain,s.domain⟩ v

@[export odp_lean_space_carrier_tag]
def ffiSpaceCarrierTag (s : PackedSpace) : Option UInt64 := some s.kind.code.tag

@[export odp_lean_space_distance_tag]
def ffiSpaceDistanceTag (s : PackedSpace) : Option UInt64 := some s.kind.distance.tag

@[export odp_lean_space_metric_tag]
def ffiSpaceMetricTag (s : PackedSpace) : Option UInt64 := some s.kind.metric.spec.tag

@[export odp_lean_space_lower]
def ffiSpaceLower (s : PackedSpace) : Option Value := s.info.lower.map (fun x => .mk x.1 x.2)

@[export odp_lean_space_upper]
def ffiSpaceUpper (s : PackedSpace) : Option Value := s.info.upper.map (fun x => .mk x.1 x.2)

@[export odp_lean_space_size]
def ffiSpaceSize (s : PackedSpace) : Option Value :=
  s.info.size.map (fun n => (.mk .nat n))

@[export odp_lean_space_integer_width]
def ffiSpaceIntegerWidth (s : PackedSpace) : Option UInt64 := some s.info.integerWidth

@[export odp_lean_space_nan]
def ffiSpaceNan (s : PackedSpace) : Option UInt64 := some (if s.info.nan then 1 else 0)

def PackedSpace.identity (s : PackedSpace) : s.kind.VerifiedTrans s.kind :=
  OpenDP.identity s.domain s.metric s.compatible

def PackedSpace.same (s t : PackedSpace) : Bool :=
  if h : s.kind = t.kind then
    t.kind.sameDomain (h ▸ s.domain) t.domain &&
      t.kind.sameMetric (h ▸ s.metric) t.metric
  else false

/-- Host descriptor checks compare identity, not mathematical equality. -/
private theorem lowerTransformation_rekey (i : SpaceKey) {k l : SpaceKey} (h : k = l)
    (t : i.VerifiedTrans k) : (show i.Trans l from h ▸ lowerTransformation i k t) =
      lowerTransformation i l (h ▸ t) := by cases h; rfl

@[no_expose] def packTransformation (i o : SpaceKey) (t : i.VerifiedTrans o)
    (momentViews : Option Value := none)
    (rowMomentTerms : Option ((d : MomentFieldDomain) ×
    Array (MomentCoordinate (MomentFieldIndex d)) × Std.HashMap (List Nat) (List (Nat × Rat))) :=
      none) : Packed :=
  ⟨i,o,lowerTransformation i o t,momentViews,rowMomentTerms,i.Builtin ∧ o.Builtin,fun h => ⟨h.1,h.2,t,rfl⟩⟩

@[no_expose] def Packed.withMomentViews (p : Packed) (views : Value) : Packed :=
  { p with momentViews := some views }

@[no_expose] def Packed.withRowMomentTerms (p source : Packed) : Packed :=
  { p with rowMomentTerms := source.rowMomentTerms }

theorem packTransformation_certified (i o : SpaceKey) (t : i.VerifiedTrans o)
    (hi : i.Builtin) (ho : o.Builtin) : (packTransformation i o t).certified := ⟨hi,ho⟩

def SpaceKey.mismatch (a b : SpaceKey) : Error :=
  if a.domain = b.domain then .metricMismatch else .domainMismatch

/-- After the type keys have matched, check the actual descriptors.
    Foreign descriptors are compared by identity, not by a proof of equality. -/
@[no_expose] def SpaceKey.checkDescriptors (k : SpaceKey) (d₁ d₂ : k.D) (m₁ m₂ : k.M) :
    Except Error Unit :=
  if !k.sameDomain d₁ d₂ then .error .domainMismatch
  else if !k.sameMetric m₁ m₂ then .error .metricMismatch
  else .ok ()

/-- The actual dynamic compatibility check establishes typed descriptor
    equality for built-ins, without adding a second executable check. -/
theorem SpaceKey.checkDescriptors_sound (k : SpaceKey)
    (hd : k.domain ≠ .host) (hm : k.metric ≠ .host)
    (d₁ d₂ : k.D) (m₁ m₂ : k.M)
    (h : k.checkDescriptors d₁ d₂ m₁ m₂ = .ok ()) :
    d₁ = d₂ ∧ m₁ = m₂ := by
  cases hD : k.sameDomain d₁ d₂ <;> cases hM : k.sameMetric m₁ m₂ <;>
    simp [SpaceKey.checkDescriptors,hD,hM] at h
  exact ⟨k.sameDomain_sound hd d₁ d₂ hD,k.sameMetric_sound hm m₁ m₂ hM⟩

@[no_expose] def Packed.chain (p q : Packed) : Except Error Packed :=
  if h : p.output = q.input then do
    let f : p.input.Trans q.input := h ▸ p.value
    match hc : q.input.checkDescriptors f.outputDomain q.value.inputDomain f.outputMetric q.value.inputMetric with
    | .error e => .error e
    | .ok () => .ok ⟨p.input,q.output,f.chainUnchecked q.value,none,none,p.certified ∧ q.certified,by
        intro ⟨hp,hq⟩
        obtain ⟨hi,_,t,ht⟩ := p.sound hp
        obtain ⟨hk,ho,u,hu⟩ := q.sound hq
        have ht' : f = lowerTransformation p.input q.input (h ▸ t) :=
          (congrArg (fun a : p.input.Trans p.output => (show p.input.Trans q.input from h ▸ a)) ht).trans
            (lowerTransformation_rekey p.input h t)
        rw [ht',hu] at hc ⊢
        obtain ⟨hd,hm⟩ := q.input.checkDescriptors_sound hk.1 hk.2 _ _ _ _ hc
        exact ⟨hi,ho,chainCompatible (h ▸ t) u hd hm,rfl⟩⟩
  else .error (p.output.mismatch q.input)

theorem Packed.chain_certified (p q r : Packed) (hr : p.chain q = .ok r) :
    r.certified ↔ p.certified ∧ q.certified := by
  unfold Packed.chain at hr
  split at hr <;> try contradiction
  dsimp only at hr
  split at hr <;> cases hr
  rfl

def PackedSpace.readMember (s : PackedSpace) (v : Value) : Except Error (Domain.Carrier s.kind.D) :=
  match v.read s.kind.code with
  | .error e => .error e
  | .ok raw =>
    let x := cast s.kind.carrier_eq.symm raw
    if s.kind.accepts s.domain x then .ok x else .error .failedFunction

/-- The actual boundary check establishes typed membership and the input representation. -/
theorem PackedSpace.readMember_sound (s : PackedSpace) (v : Value)
    (x : Domain.Carrier s.kind.D) (h : s.readMember v = .ok x) :
    (∃ raw : s.kind.code.denote, v = .mk s.kind.code raw ∧
      x = cast s.kind.carrier_eq.symm raw) ∧ Domain.member s.domain x := by
  cases hr : v.read s.kind.code with
  | error e => simp [PackedSpace.readMember, hr] at h
  | ok raw =>
    cases ha : s.kind.accepts s.domain (cast s.kind.carrier_eq.symm raw) with
    | false => simp [PackedSpace.readMember, hr, ha] at h
    | true =>
      have hx : cast s.kind.carrier_eq.symm raw = x := by
        simpa [PackedSpace.readMember, hr, ha] using h
      exact ⟨⟨raw, Value.read_sound v _ raw hr, hx.symm⟩,
        hx ▸ s.kind.accepts_sound s.domain _ ha⟩

/-- Encoding a member of the typed domain cannot introduce a native input
    rejection. The membership decision is the one used by the proof. -/
theorem PackedSpace.readMember_encoded (s : PackedSpace) (x : Domain.Carrier s.kind.D)
    (hx : Domain.member s.domain x) :
    s.readMember (.mk s.kind.code (cast s.kind.carrier_eq x)) = .ok x := by
  have ha : s.kind.accepts s.domain x = true :=
    @decide_eq_true _ (s.kind.domain.spec.memberDecidable s.domain x) hx
  have hr : (Value.mk s.kind.code (cast s.kind.carrier_eq x)).read s.kind.code =
      .ok (cast s.kind.carrier_eq x) := by
    simp [Value.read,Value.as]
  unfold PackedSpace.readMember
  rw [hr]
  change (if s.kind.accepts s.domain
      (cast s.kind.carrier_eq.symm (cast s.kind.carrier_eq x)) then
      Except.ok (cast s.kind.carrier_eq.symm (cast s.kind.carrier_eq x))
    else Except.error Error.failedFunction) = Except.ok x
  simp [ha]

def Packed.inputSpace (p : Packed) : PackedSpace :=
  ⟨p.input,p.value.inputDomain,p.value.inputMetric,p.value.inputCompatible⟩

def Packed.outputSpace (p : Packed) : PackedSpace :=
  ⟨p.output,p.value.outputDomain,p.value.outputMetric,p.value.outputCompatible⟩

def Packed.invoke (p : Packed) (v : Value) : Except Error Value :=
  match p.inputSpace.readMember v with
  | .error e => .error e
  | .ok x =>
    match p.value.eval x with
    | .error e => .error e
    | .ok y => .ok (.mk p.output.code (cast p.output.carrier_eq y))

/-- A successful invocation of a verified leaf preserves the typed output domain
    and returns the exact tagged result of its typed evaluation. -/
theorem packTransformation_invoke_sound (i o : SpaceKey) (t : i.VerifiedTrans o)
    (v result : Value) (h : (packTransformation i o t).invoke v = .ok result) :
    ∃ x : Domain.Carrier i.D,
      (∃ raw : i.code.denote, v = .mk i.code raw ∧ x = cast i.carrier_eq.symm raw) ∧
      Domain.member t.inputDomain x ∧ Domain.member t.outputDomain (t.eval x) ∧
      result = .mk o.code (cast o.carrier_eq (t.eval x)) := by
  cases hr : (packTransformation i o t).inputSpace.readMember v with
  | error e => simp [Packed.invoke, hr] at h
  | ok x =>
    obtain ⟨hrep, hm⟩ := PackedSpace.readMember_sound _ _ _ hr
    have he : Value.mk o.code (cast o.carrier_eq (t.eval x)) = result := by
      rw [Packed.invoke, hr] at h
      change Except.ok (Value.mk o.code (cast o.carrier_eq (t.eval x))) =
        Except.ok result at h
      exact Except.ok.inj h
    exact ⟨x, hrep, hm, t.valid x hm, he.symm⟩

/-- A valid, encoded input to a verified transformation produces the
    encoded typed output without an application error. The output remains
    in the domain required by subsequent typed computations. -/
theorem packTransformation_invoke (i o : SpaceKey) (t : i.VerifiedTrans o)
    (x : Domain.Carrier i.D) (hx : Domain.member t.inputDomain x) :
    (packTransformation i o t).invoke (.mk i.code (cast i.carrier_eq x)) =
      .ok (.mk o.code (cast o.carrier_eq (t.eval x))) ∧
    Domain.member t.outputDomain (t.eval x) := by
  have hr := PackedSpace.readMember_encoded (packTransformation i o t).inputSpace x hx
  change (packTransformation i o t).inputSpace.readMember (.mk i.code (cast i.carrier_eq x)) = .ok x at hr
  refine ⟨?_,t.valid x hx⟩
  unfold Packed.invoke
  rw [hr]
  rfl

def Value.validScalarDistance (metric : MetricKey) : Value → Bool
  | .mk .nat x => (metric.upperExclusive.map (fun hi => decide (x < hi))).getD true
  | .mk .int x => decide (0 ≤ x) &&
      (metric.upperExclusive.map (fun hi => decide (x.toNat < hi))).getD true
  | .mk .float x => radiusCovers x x
  | .mk .float32 x => radiusCovers x x
  | .mk .radius x => radiusCovers x x
  | _ => true

def Value.validDistance (metric : MetricKey) : Value → Bool
  | .mk (.partition q) (_,x,y) =>
    (Value.mk q x).validScalarDistance metric && (Value.mk q y).validScalarDistance metric
  | v => v.validScalarDistance metric

/-- Self-coverage tests precisely the radius precondition in the metric
    semantics, independently of the coordinate cost. -/
theorem radiusCovers_self_iff_partitionRadius [ExactRatCast Q] (x : Q) :
    radiusCovers x x = true ↔ partitionRadius x (fun _ => True) := by
  cases h : ExactRatCast.toRat? x <;> simp [radiusCovers, partitionRadius, h]

theorem Value.validNatDistance_width (metric : MetricKey) (x hi : Nat)
    (hw : metric.upperExclusive = some hi)
    (h : (Value.mk .nat x).validScalarDistance metric = true) : x < hi := by
  simpa [Value.validScalarDistance, hw] using h

theorem Value.validIntDistance_sound (metric : MetricKey) (x : Int)
    (h : (Value.mk .int x).validScalarDistance metric = true) :
    0 ≤ x ∧ ∀ hi, metric.upperExclusive = some hi → x.toNat < hi := by
  change (decide (0 ≤ x) &&
    (metric.upperExclusive.map (fun hi => decide (x.toNat < hi))).getD true) = true at h
  have hh : decide (0 ≤ x) = true ∧
      (metric.upperExclusive.map (fun hi => decide (x.toNat < hi))).getD true = true := by
    simpa only [Bool.and_eq_true] using h
  obtain ⟨hn, hw⟩ := hh
  refine ⟨of_decide_eq_true hn, ?_⟩
  intro hi hhi
  simpa [hhi] using hw

/-- All registered numeric radii satisfy the typed radius precondition;
    integer interchange additionally enforces the width restriction above. -/
theorem Value.validNumericDistance_sound (metric : MetricKey) (q : NumericDType)
    (x : q.code.denote)
    (h : (Value.mk q.code x).validScalarDistance metric = true) :
    partitionRadius x (fun _ => True) := by
  cases q <;> first
  | exact (radiusCovers_self_iff_partitionRadius x).mp h
  | change 0 ≤ (x : Rat) ∧ True
    exact ⟨by positivity, True.intro⟩
  | have hx := (Value.validIntDistance_sound metric x h).1
    change 0 ≤ (x : Rat) ∧ True
    exact ⟨by exact_mod_cast hx, True.intro⟩

theorem Value.validPartitionDistance_sound (metric : MetricKey) (q : NumericDType)
    (d : Nat × q.code.denote × q.code.denote)
    (h : (Value.mk (.partition q.code) d).validDistance metric = true) :
    partitionRadius d.2.1 (fun _ => True) ∧ partitionRadius d.2.2 (fun _ => True) := by
  rcases d with ⟨n,x,y⟩
  change ((Value.mk q.code x).validScalarDistance metric &&
    (Value.mk q.code y).validScalarDistance metric) = true at h
  have hh : (Value.mk q.code x).validScalarDistance metric = true ∧
      (Value.mk q.code y).validScalarDistance metric = true := by
    simpa only [Bool.and_eq_true] using h
  obtain ⟨hx, hy⟩ := hh
  exact ⟨Value.validNumericDistance_sound metric q x hx,
    Value.validNumericDistance_sound metric q y hy⟩

def Value.readDistance (d : Value) (k : SpaceKey) : Except Error k.distance.denote :=
  match d.read k.distance with
  | .error e => .error e
  | .ok raw =>
    if d.validDistance k.metric then .ok raw else .error .invalidDistance

/-- Successful distance decoding preserves both the full code and the
    executable radius/width validation. -/
theorem Value.readDistance_sound (d : Value) (k : SpaceKey)
    (raw : k.distance.denote) (h : d.readDistance k = .ok raw) :
    d = .mk k.distance raw ∧ d.validDistance k.metric = true := by
  cases hr : d.read k.distance with
  | error e => simp [Value.readDistance, hr] at h
  | ok x =>
    cases hv : d.validDistance k.metric with
    | false => simp [Value.readDistance, hr, hv] at h
    | true =>
      have hx : x = raw := by simpa [Value.readDistance, hr, hv] using h
      subst raw
      exact ⟨Value.read_sound d _ x hr, rfl⟩

def Packed.map (p : Packed) (d : Value) : Except Error Value :=
  match d.readDistance p.input with
  | .error e => .error e
  | .ok raw =>
    match p.value.map (cast p.input.distance_eq.symm raw) with
    | .error e => .error e
    | .ok y =>
      let result := Value.mk p.output.distance (cast p.output.distance_eq y)
      if result.validDistance p.output.metric then .ok result else .error .numericError

/-- Successful native map evaluation of a verified leaf retains its exact
    typed map output. An invalid output radius remains an error. -/
theorem packTransformation_map_sound (i o : SpaceKey) (t : i.VerifiedTrans o)
    (d result : Value) (h : (packTransformation i o t).map d = .ok result) :
    ∃ raw : i.distance.denote, d = .mk i.distance raw ∧
      d.validDistance i.metric = true ∧
      result = .mk o.distance (cast o.distance_eq (t.map (cast i.distance_eq.symm raw))) ∧
      result.validDistance o.metric = true := by
  cases hr : d.readDistance i with
  | error e => simp [Packed.map, packTransformation, hr] at h
  | ok raw =>
    obtain ⟨hd, hv⟩ := Value.readDistance_sound d i raw hr
    let out := Value.mk o.distance (cast o.distance_eq (t.map (cast i.distance_eq.symm raw)))
    simp only [Packed.map, packTransformation, hr] at h
    change (if out.validDistance o.metric then Except.ok out else
      Except.error Error.numericError) = Except.ok result at h
    cases ho : out.validDistance o.metric with
    | false => simp [ho] at h
    | true =>
      have he : out = result := by simpa [ho] using h
      exact ⟨raw, hd, hv, he.symm, he ▸ ho⟩

def Value.scalarDistanceLE (a b : Value) : Option Bool :=
  match a with
  | .mk .nat x => (b.as .nat).map (fun y => decide (x ≤ y))
  | .mk .int x => (b.as .int).map (fun y => decide (0 ≤ x ∧ x ≤ y))
  | .mk .bool x => (b.as .bool).map (fun y => !x || y)
  | .mk .radius x => (b.as .radius).map (fun y => decide (0 ≤ x ∧ x ≤ y))
  | .mk .float x => (b.as .float).map (fun y => decide (0 ≤ x ∧ x ≤ y))
  | .mk .float32 x => (b.as .float32).map (fun y => decide (0 ≤ x ∧ x ≤ y))
  | .mk (.pair .nat .nat) x =>
    (b.as (.pair .nat .nat)).map (fun y => decide (x.1 ≤ y.1 ∧ x.2 ≤ y.2))
  | _ => none

def Value.distanceLE (a b : Value) : Option Bool :=
  match a with
  | .mk (.partition q) (n,x,y) => do
    let (m,u,v) ← b.as (.partition q)
    let h₁ ← (Value.mk q x).scalarDistanceLE (.mk q u)
    let h₂ ← (Value.mk q y).scalarDistanceLE (.mk q v)
    return decide (n ≤ m) && h₁ && h₂
  | _ => a.scalarDistanceLE b

/-- A common witness relates the executable computation to the typed privacy
    map and sampler, without storing the typed computation in a handle. -/
theorem MeasurementRefines.postprocess [Domain D] [Metric M] [MetricSpace D M]
    {r : Measurement D M A (Except Error) Release} {m : VerifiedMeasurement D M A}
    (h : MeasurementRefines r m) (f : A → B) :
    MeasurementRefines (r.postprocess f) (m.postprocess f) :=
  ⟨h.domain,h.metric,h.map,fun x => (h.eval x).map f⟩

theorem MeasurementRefines.rekey {k l : SpaceKey} (h : k = l)
    {r : k.Meas A} {m : k.VerifiedMeas A} (hr : k.MeasurementRefines r m) :
    l.MeasurementRefines (h ▸ r) (h ▸ m) := by cases h; exact hr

/-- Direct packing is reserved for external contracts and protocol execution
    (which must not be certified by a one-shot sampler witness). -/
private abbrev PackedMeasurement.withoutSamplerCertificate (k : SpaceKey)
    (value : k.Meas Value) (interactive : Bool) : PackedMeasurement :=
  ⟨k,value,interactive,False,False.elim⟩

/-- When a higher-order mechanism transforms both execution and accounting,
    it must do so for any certified interpretation of its child. -/
private def replaceSamplerAt (k : SpaceKey) {old : k.Meas Value} {cert : Prop}
    (sound : cert → k.Builtin ∧ ∃ m, k.MeasurementRefines old m) (r : k.Meas Value)
    (preserves : ∀ m, k.MeasurementRefines old m → ∃ t, k.MeasurementRefines r t) : PackedMeasurement :=
  ⟨k,r,false,cert,fun hp => by
    obtain ⟨hk,m,hm⟩ := sound hp
    exact ⟨hk,rfl,preserves m hm⟩⟩

private abbrev PackedMeasurement.replaceSampler (p : PackedMeasurement) (r : p.input.Meas Value)
    (preserves : ∀ m, p.input.MeasurementRefines p.value m →
      ∃ t, p.input.MeasurementRefines r t) : PackedMeasurement :=
  replaceSamplerAt p.input (fun h => ⟨(p.sound h).1,(p.sound h).2.2⟩) r preserves

/-- The verified sampler path requires unconditional agreement of the
    executable map and release with the verified sampler. `Builtin` is
    still tracked by the legacy certificate for descriptor consumers; it
    is not a precondition of this construction proof. -/
@[no_expose] def PackedMeasurement.ofVerifiedSampler (k : SpaceKey) (r : k.Meas Value)
    (refines : ∃ m : k.VerifiedMeas Value, k.MeasurementRefines r m) : PackedMeasurement :=
  ⟨k,r,false,k.Builtin,fun hk => ⟨hk,rfl,refines⟩⟩

/-- Lower a verified leaf once. All subsequent composition uses the same
    executable computation type as a trusted foreign leaf. -/
@[no_expose] def packMeasurement (k : SpaceKey) (out : Code) (m : k.VerifiedMeas out.denote) :
    PackedMeasurement :=
  let r : k.Meas out.denote :=
    { inputDomain := m.inputDomain, inputMetric := m.inputMetric,
      inputCompatible := m.inputCompatible, map := fun d => .ok (m.map d),
      eval := fun x => samplerRelease (m.eval x) }
  .ofVerifiedSampler k (r.postprocess (Value.mk out))
    ⟨m.postprocess (Value.mk out), (show k.MeasurementRefines r m from
      ⟨rfl,rfl,fun _ => rfl,fun x => samplerRelease_refines (m.eval x)⟩).postprocess _⟩

theorem packMeasurement_certified (k : SpaceKey) (out : Code) (m : k.VerifiedMeas out.denote)
    (hk : k.Builtin) : (packMeasurement k out m).certified := hk

/-- A packed verified leaf runs the certified buffered driver. The
    public Value encoding is deterministic and consumes no entropy. -/
theorem packMeasurement_eval_refines (k : SpaceKey) (out : Code)
    (m : k.VerifiedMeas out.denote) (x : Domain.Carrier k.D) :
    ∃ hk : (packMeasurement k out m).input = k,
      Release.Refines ((show k.Meas Value from hk ▸ (packMeasurement k out m).value).eval x)
      (Compact.Sampler.map (Value.mk out) (m.eval x)) := by
  exact ⟨by unfold packMeasurement; rfl,(samplerRelease_refines (m.eval x)).map (Value.mk out)⟩

theorem packMeasurement_eval_followsWithin (k : SpaceKey) (out : Code)
    (m : k.VerifiedMeas out.denote) (x : Domain.Carrier k.D) {cap : Nat}
    (bound : (m.eval x).RefillBound cap) :
    ∃ hk : (packMeasurement k out m).input = k,
      Entropy.FollowsWithin ((show k.Meas Value from hk ▸ (packMeasurement k out m).value).eval x)
        ((m.eval x).map (Value.mk out)).logical cap :=
  ⟨by unfold packMeasurement; rfl, Release.followsWithin_map (samplerRelease_followsWithin (m.eval x) bound) _⟩

@[no_expose] def Packed.thenMeasurement (p : Packed) (q : PackedMeasurement) : Except Error PackedMeasurement :=
  if h : p.output = q.input then do
    let f : p.input.Trans q.input := h ▸ p.value
    match hc : q.input.checkDescriptors f.outputDomain q.value.inputDomain f.outputMetric q.value.inputMetric with
    | .error e => .error e
    | .ok () => .ok ⟨p.input,f.thenMeasurementUnchecked q.value
        (fun r k h c => match r with
          | .ok x => k x h c
          | .error e => throw e),q.interactive,p.certified ∧ q.certified,by
        intro ⟨hp,hq⟩
        obtain ⟨hi,_,t,ht⟩ := p.sound hp
        obtain ⟨hk,hni,u,hu⟩ := q.sound hq
        have ht' : f = lowerTransformation p.input q.input (h ▸ t) :=
          (congrArg (fun a : p.input.Trans p.output => (show p.input.Trans q.input from h ▸ a)) ht).trans
            (lowerTransformation_rekey p.input h t)
        rw [ht',hu.domain,hu.metric] at hc
        obtain ⟨hd,hm⟩ := q.input.checkDescriptors_sound hk.1 hk.2 _ _ _ _ hc
        refine ⟨hi,hni,thenMeasurementCompatible (h ▸ t) u hd hm,?_⟩
        rw [ht']
        refine ⟨rfl,rfl,?_,?_⟩
        · intro d
          change q.value.map ((h ▸ t).map d) = .ok (u.map ((h ▸ t).map d))
          exact hu.map _
        · intro x
          change Release.Refines (q.value.eval ((h ▸ t).eval x)) (u.eval ((h ▸ t).eval x))
          exact hu.eval _⟩
  else .error (p.output.mismatch q.input)

@[no_expose] def PackedMeasurement.pair (p q : PackedMeasurement) : Except Error PackedMeasurement :=
  if h : p.input = q.input then do
    let f : q.input.Meas Value := h ▸ p.value
    match hc : q.input.checkDescriptors f.inputDomain q.value.inputDomain f.inputMetric q.value.inputMetric with
    | .error e => .error e
    | .ok () => .ok ⟨q.input,(f.pairUnchecked q.value).postprocess (fun (a,b) => a.pair b),
        p.interactive || q.interactive,p.certified ∧ q.certified,by
        intro ⟨hp,hq⟩
        obtain ⟨_,hnp,t,ht⟩ := p.sound hp
        obtain ⟨hk,hnq,u,hu⟩ := q.sound hq
        have ht' : q.input.MeasurementRefines f (h ▸ t) := ht.rekey h
        rw [ht'.domain,ht'.metric,hu.domain,hu.metric] at hc
        obtain ⟨hd,hm⟩ := q.input.checkDescriptors_sound hk.1 hk.2 _ _ _ _ hc
        let w := pairMeasurementCompatible (h ▸ t) u hd hm
        refine ⟨hk,by simp [hnp,hnq],w.postprocess _,(?_ : q.input.MeasurementRefines _ w).postprocess _⟩
        refine ⟨ht'.domain,ht'.metric,?_,?_⟩
        · intro d
          change (do let a ← f.map d; let b ← q.value.map d; pure (a.product b)) = _
          rw [ht'.map d,hu.map d]; rfl
        · intro x
          exact (ht'.eval x).bind (fun a => (hu.eval x).bind (fun b => Release.Refines.pure (a,b)))⟩
  else .error (p.input.mismatch q.input)

theorem Packed.thenMeasurement_certified (p : Packed) (q r : PackedMeasurement)
    (hr : p.thenMeasurement q = .ok r) : r.certified ↔ p.certified ∧ q.certified := by
  unfold Packed.thenMeasurement at hr
  split at hr <;> try contradiction
  dsimp only at hr
  split at hr <;> cases hr
  rfl

theorem PackedMeasurement.pair_certified (p q r : PackedMeasurement) (hr : p.pair q = .ok r) :
    r.certified ↔ p.certified ∧ q.certified := by
  unfold PackedMeasurement.pair at hr
  split at hr <;> try contradiction
  dsimp only at hr
  split at hr <;> cases hr
  rfl

/-- Lean-defined deterministic postprocessing has a verified pure semantics.
    The exported host-callback operation below deliberately does not use it. -/
@[no_expose] def PackedMeasurement.postprocess (p : PackedMeasurement) (f : Value → Value) :
    Except Error PackedMeasurement :=
  if p.interactive then .error .type
  else .ok (p.replaceSampler (p.value.postprocess f)
    (fun m hm => ⟨m.postprocess f,hm.postprocess f⟩))

theorem PackedMeasurement.postprocess_certified (p r : PackedMeasurement) (f : Value → Value)
    (hr : p.postprocess f = .ok r) : r.certified ↔ p.certified := by
  unfold PackedMeasurement.postprocess at hr
  split at hr <;> cases hr
  rfl

/-- A passing executable reporting check can supply the scalar certificate
    required by the fixed approximate-DP compositor. Retain the original
    representations and use the original map wherever the check fails. -/
private def recordApproxDP (b : ApproxDP) (g : PrivacyGuarantee) : PrivacyGuarantee :=
  if g.allows b then
    ⟨{ g.forward with approxDP := some b },{ g.reverse with approxDP := some b }⟩
  else g

private theorem recordApproxDP_sound (b : ApproxDP) (g : PrivacyGuarantee)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability) :
    (recordApproxDP b g).Holds p q := by
  unfold recordApproxDP
  split
  next h =>
    obtain ⟨hf,hr⟩ := g.allows_sound b p q hg hp hq h
    exact ⟨⟨fun _ he => Option.some.inj he ▸ hf,hg.1.2⟩,
      ⟨fun _ he => Option.some.inj he ▸ hr,hg.2.2⟩⟩
  next => exact hg

@[no_expose, export odp_lean_measure_record_approx_dp]
def ffiMeasureRecordApproxDP (p : PackedMeasurement) (epsilon delta : UInt64) :
    Option PackedMeasurement := do
  if p.interactive then none else
  let d ← decodeFloat (Float.ofBits delta)
  let e := Numerics.ofFloat (Float.ofBits epsilon)
  let _ ← Model.toRat? e
  let b : ApproxDP := ⟨e,d⟩
  return p.replaceSampler { p.value with map := fun r => recordApproxDP b <$> p.value.map r } (by
    intro m hm
    let t : p.input.VerifiedMeas Value := { m with
      map := fun r => recordApproxDP b (m.map r)
      private' := fun x y r hx hy hc =>
        recordApproxDP_sound b (m.map r) _ _ (m.private' x y r hx hy hc)
          (m.normalized x hx) (m.normalized y hy) }
    refine ⟨t,hm.domain,hm.metric,?_,hm.eval⟩
    intro r
    change recordApproxDP b <$> p.value.map r = _
    rw [hm.map r]
    rfl)

private def PackedMeasurement.rekey (k : SpaceKey) (p : PackedMeasurement) :
    Except Error (k.Meas Value) :=
  if h : p.input = k then .ok (h ▸ p.value) else .error (p.input.mismatch k)

private theorem mapError_ok {r : Except E A} {a : A} {f : E → F}
    (h : r.mapError f = .ok a) : r = .ok a := by
  cases r with
  | error e => contradiction
  | ok b => exact Except.ok.inj h ▸ rfl

private theorem mapM_ok_mem {f : A → Except E B} {xs : List A} {ys : List B}
    (h : xs.mapM f = .ok ys) {y : B} (hy : y ∈ ys) : ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases h; simp at hy
  | cons x xs ih =>
    cases hx : f x with
    | error e => simp [List.mapM_cons,hx,Bind.bind,Except.bind] at h
    | ok b =>
      cases ht : xs.mapM f with
      | error e => simp [List.mapM_cons,hx,ht,Bind.bind,Except.bind] at h
      | ok bs =>
        simp [List.mapM_cons,hx,ht,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
        subst ys
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact ⟨x,List.mem_cons_self,hx⟩
        · obtain ⟨a,ha,hfa⟩ := ih ht hmem
          exact ⟨a,List.mem_cons_of_mem _ ha,hfa⟩

private theorem PackedMeasurement.rekey_refines (k : SpaceKey) (p : PackedMeasurement)
    (hp : p.certified) {r : k.Meas Value} (hr : p.rekey k = .ok r) :
    ∃ t : k.VerifiedMeas Value, k.MeasurementRefines r t := by
  obtain ⟨_,_,t,ht⟩ := p.sound hp
  unfold PackedMeasurement.rekey at hr
  split at hr
  next h => cases h; cases hr; exact ⟨t,ht⟩
  next => contradiction

private theorem composeMaps (k : SpaceKey) (d : Metric.Distance k.M)
    (rs : List (k.Meas Value)) (ts : List (k.VerifiedMeas Value))
    (h : List.Forall₂ (fun r t => r.map d = .ok (t.map d)) rs ts) :
    compositionGuaranteeM (F := Except Error) (fun r => r.map d) rs =
      .ok (compositionGuarantee (fun t => t.map d) ts) := by
  induction h with
  | nil => rfl
  | @cons r t rs ts hm ht ih =>
    cases ht with
    | nil => exact hm
    | @cons u v rs ts _ _ =>
      change (do
        let a ← r.map d
        let b ← compositionGuaranteeM (F := Except Error) (fun (m : k.Meas Value) => m.map d) (u :: rs)
        pure (a.product b)) = .ok ((t.map d).product
          (compositionGuarantee (fun (m : k.VerifiedMeas Value) => m.map d) (v :: ts)))
      rw [hm,ih]; rfl

private theorem composeRefines (k : SpaceKey) (first : k.Meas Value)
    (hk : k.Builtin) (ms : List (k.Meas Value))
    (hd : (ms.all fun m => k.sameDomain first.inputDomain m.inputDomain) = true)
    (hm : (ms.all fun m => k.sameMetric first.inputMetric m.inputMetric) = true)
    (hs : ∀ m ∈ ms, ∃ t : k.VerifiedMeas Value, k.MeasurementRefines m t) :
    ∃ t : k.VerifiedMeas (List Value),
      k.MeasurementRefines
        (Measurement.composeUnchecked first.inputDomain first.inputMetric first.inputCompatible ms id) t := by
  classical
  let witness (r : {r // r ∈ ms}) := (hs r.val r.property).choose
  have hw (r : {r // r ∈ ms}) : k.MeasurementRefines r.val (witness r) :=
    (hs r.val r.property).choose_spec
  have compat : ∀ t ∈ ms.attach.map witness,
      first.inputDomain = t.inputDomain ∧ first.inputMetric = t.inputMetric := by
    intro t ht
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨(k.sameDomain_sound hk.1 _ _ (List.all_eq_true.mp hd _ r.property)).trans (hw r).domain,
      (k.sameMetric_sound hk.2 _ _ (List.all_eq_true.mp hm _ r.property)).trans (hw r).metric⟩
  refine ⟨composeMeasurementsCompatible first.inputDomain first.inputMetric first.inputCompatible
    (ms.attach.map witness) compat, rfl,rfl,?_,?_⟩
  · intro d
    have ev : ms.attach.map Subtype.val = ms := List.attach_map_subtype_val ms
    apply composeMaps
    conv => lhs; rw [← ev]
    exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr (fun r _ => (hw r).map d)))
  · intro x
    have ht := Release.Refines.traverseMapped (fun (r : k.Meas Value) => r.eval x)
      Subtype.val (fun r => (witness r).eval x) ms.attach (fun r _ => (hw r).eval x)
    rw [List.attach_map_subtype_val] at ht
    exact ht.congr (by
      funext tape
      exact congrArg Compact.viewResult
        (Compact.Sampler.traverse_map_run (fun (t : k.VerifiedMeas Value) => t.eval x)
          witness ms.attach (Compact.cursor tape)).symm)

/-- A flat composition uses the same executable list traversal for certified
    and external operands; the typed list and all proofs are erased. -/
@[no_expose] def PackedMeasurement.compose (ps : List PackedMeasurement) :
    Except Error PackedMeasurement :=
  match ps with
  | [] => .error .type
  | first :: rest =>
    let k := first.input
    match hu : (first :: rest).mapM (PackedMeasurement.rekey k) with
    | .error e => .error e
    | .ok ms =>
      if hd : (ms.all fun m => k.sameDomain first.value.inputDomain m.inputDomain) = true then
        if hm : (ms.all fun m => k.sameMetric first.value.inputMetric m.inputMetric) = true then
          .ok ⟨k,(Measurement.composeUnchecked first.value.inputDomain first.value.inputMetric
            first.value.inputCompatible ms id).postprocess (fun xs => Value.list xs.toArray),
            (first :: rest).any (·.interactive),∀ p ∈ first :: rest, p.certified,by
            intro hps
            have hk := (first.sound (hps first List.mem_cons_self)).1
            have hni : (first :: rest).any (·.interactive) = false :=
              List.any_eq_false.mpr (fun p hp => by simp [(p.sound (hps p hp)).2.1])
            obtain ⟨t,ht⟩ := composeRefines k first.value hk ms hd hm (by
              intro r hr
              obtain ⟨p,hp,he⟩ := mapM_ok_mem hu hr
              exact p.rekey_refines k (hps p hp) he)
            exact ⟨hk,hni,t.postprocess _,ht.postprocess _⟩⟩
        else .error .metricMismatch
      else .error .domainMismatch

theorem PackedMeasurement.compose_certified (ps : List PackedMeasurement) (r : PackedMeasurement)
    (hr : PackedMeasurement.compose ps = .ok r) : r.certified ↔ ∀ p ∈ ps, p.certified := by
  cases ps with
  | nil => contradiction
  | cons first rest =>
    unfold PackedMeasurement.compose at hr
    dsimp only at hr
    split at hr <;> try contradiction
    split at hr <;> try contradiction
    split at hr <;> cases hr
    rfl

def PackedMeasurement.map (p : PackedMeasurement) (d : Value) : Except Error Value := do
  let raw ← d.readDistance p.input
  let g ← p.value.map (cast p.input.distance_eq.symm raw)
  return .mk .guarantee g

def PackedMeasurement.inputSpace (p : PackedMeasurement) : PackedSpace :=
  ⟨p.input,p.value.inputDomain,p.value.inputMetric,p.value.inputCompatible⟩

def PackedMeasurement.onSpace (p : PackedMeasurement) (s : PackedSpace) (space : p.inputSpace = s) :
    s.kind.Meas Value :=
  let key : p.input = s.kind := congrArg PackedSpace.kind space
  key ▸ p.value

theorem PackedMeasurement.inputSpace_eq (p : PackedMeasurement) (s : PackedSpace) (key : p.input = s.kind)
    (domain : (key ▸ p.value : s.kind.Meas Value).inputDomain = s.domain)
    (metric : (key ▸ p.value : s.kind.Meas Value).inputMetric = s.metric) : p.inputSpace = s := by
  rcases p with ⟨k,m,_,_,_⟩
  rcases s with ⟨l,d,m',_⟩
  change k = l at key
  cases key
  change m.inputDomain = d at domain
  change m.inputMetric = m' at metric
  subst d; subst m'
  rfl

/-- The checked preprocessing path evaluates the verified transformation
    once and passes its actual mapped distance to the original partial map. -/
theorem Packed.thenMeasurement_execution (p : Packed) (q r : PackedMeasurement)
    (builtIn : q.input.Builtin) (cert : p.certified) (h : p.thenMeasurement q = .ok r) :
    ∃ (t : p.input.VerifiedTrans q.input) (space : r.inputSpace = p.inputSpace),
      t.inputDomain = p.value.inputDomain ∧ t.inputMetric = p.value.inputMetric ∧
      t.outputDomain = q.value.inputDomain ∧ t.outputMetric = q.value.inputMetric ∧
      let m := r.onSpace p.inputSpace space
      (∀ x, m.eval x = q.value.eval (t.eval x)) ∧ ∀ d, m.map d = q.value.map (t.map d) := by
  unfold Packed.thenMeasurement at h
  split at h
  next key =>
    dsimp only at h
    split at h
    next => contradiction
    next checked =>
      cases h
      obtain ⟨_,_,t,ht⟩ := p.sound cert
      let f : p.input.VerifiedTrans q.input := key ▸ t
      have lower : (key ▸ p.value : p.input.Trans q.input) = lowerTransformation p.input q.input f :=
        (congrArg (fun a : p.input.Trans p.output => (show p.input.Trans q.input from key ▸ a)) ht).trans
          (lowerTransformation_rekey p.input key t)
      rw [lower] at checked
      obtain ⟨hd,hm⟩ := q.input.checkDescriptors_sound builtIn.1 builtIn.2 _ _ _ _ checked
      have inDesc {k l : SpaceKey} (h : k = l) (v : p.input.VerifiedTrans k) :
          (h ▸ v : p.input.VerifiedTrans l).inputDomain = v.inputDomain ∧
          (h ▸ v : p.input.VerifiedTrans l).inputMetric = v.inputMetric := by cases h; exact ⟨rfl,rfl⟩
      have nativeDesc {k l : SpaceKey} (h : k = l) (v : p.input.Trans k) :
          let u : p.input.Trans l := h ▸ v
          u.inputDomain = v.inputDomain ∧ u.inputMetric = v.inputMetric := by cases h; exact ⟨rfl,rfl⟩
      have sp : (⟨p.input, (key ▸ p.value : p.input.Trans q.input).inputDomain,
          (key ▸ p.value : p.input.Trans q.input).inputMetric,
          (key ▸ p.value : p.input.Trans q.input).inputCompatible⟩ : PackedSpace) = p.inputSpace := by
        rcases nativeDesc key p.value with ⟨domain,metric⟩
        unfold Packed.inputSpace
        congr
      refine ⟨f,sp,?_,?_,hd,hm,?_,?_⟩
      · rw [ht]; exact (inDesc key t).1
      · rw [ht]; exact (inDesc key t).2
      · intro x
        change (show p.input.Meas Value from (key ▸ p.value : p.input.Trans q.input).thenMeasurementUnchecked q.value
          (fun z k h c => match z with | .ok a => k a h c | .error e => throw e)).eval x = _
        rw [lower]
        rfl
      · intro d
        change (show p.input.Meas Value from (key ▸ p.value : p.input.Trans q.input).thenMeasurementUnchecked q.value
          (fun z k h c => match z with | .ok a => k a h c | .error e => throw e)).map d = _
        rw [lower]
        rfl
  next => contradiction

/-- A successful pair keeps both checked operands, in left-to-right release
    order, including when an operand returns a live handle. -/
theorem PackedMeasurement.pair_execution (p q r : PackedMeasurement) (h : p.pair q = .ok r) :
    ∃ (key : p.input = q.input) (out : r.input = q.input),
      let f : q.input.Meas Value := key ▸ p.value
      let m : q.input.Meas Value := out ▸ r.value
      (∀ x, m.eval x = (f.pairUnchecked q.value |>.postprocess (fun (a,b) => a.pair b)).eval x) ∧
      ∀ d, m.map d = (do let a ← f.map d; let b ← q.value.map d; pure (a.product b)) := by
  unfold PackedMeasurement.pair at h
  split at h <;> try contradiction
  next key =>
    dsimp only at h
    split at h <;> cases h
    exact ⟨key,rfl,fun _ => rfl,fun _ => rfl⟩

theorem PackedMeasurement.pair_inputSpace (p q r : PackedMeasurement) (h : p.pair q = .ok r) :
    r.inputSpace = p.inputSpace := by
  have pack {k l : SpaceKey} (key : k = l) (f : k.Meas Value) :
      let g : l.Meas Value := key ▸ f
      (⟨l,g.inputDomain,g.inputMetric,g.inputCompatible⟩ : PackedSpace) =
        ⟨k,f.inputDomain,f.inputMetric,f.inputCompatible⟩ := by cases key; rfl
  unfold PackedMeasurement.pair at h
  split at h <;> try contradiction
  next key =>
    dsimp only at h
    split at h <;> cases h
    exact pack key p.value

theorem PackedMeasurement.compose_inputSpace (p : PackedMeasurement) (ps : List PackedMeasurement)
    (r : PackedMeasurement) (h : PackedMeasurement.compose (p :: ps) = .ok r) : r.inputSpace = p.inputSpace := by
  unfold PackedMeasurement.compose at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> cases h
  rfl

/-- The executable list retains occurrences (not just membership). The
    same ordered list drives both the releases and the partial map fold. -/
theorem PackedMeasurement.compose_execution (p : PackedMeasurement) (ps : List PackedMeasurement)
    (r : PackedMeasurement) (h : PackedMeasurement.compose (p :: ps) = .ok r) :
    ∃ (ms : List (p.input.Meas Value)) (out : r.input = p.input),
      List.Forall₂ (fun operand m => ∃ key : operand.input = p.input, m = key ▸ operand.value) (p :: ps) ms ∧
      let m : p.input.Meas Value := out ▸ r.value
      (∀ x, m.eval x = (Measurement.composeUnchecked p.value.inputDomain p.value.inputMetric
        p.value.inputCompatible ms id |>.postprocess (fun xs => Value.list xs.toArray)).eval x) ∧
      ∀ d, m.map d = compositionGuaranteeM (fun (m : p.input.Meas Value) => m.map d) ms := by
  have ordered : ∀ qs (ms : List (p.input.Meas Value)), qs.mapM (PackedMeasurement.rekey p.input) = .ok ms →
      List.Forall₂ (fun operand m => ∃ key : operand.input = p.input, m = key ▸ operand.value) qs ms := by
    intro qs
    induction qs with
    | nil => intro ms e; cases e; exact .nil
    | cons q qs ih =>
      intro ms e
      simp only [List.mapM_cons, PackedMeasurement.rekey] at e
      split at e
      next key =>
        cases tail : qs.mapM (PackedMeasurement.rekey p.input) with
        | error err => simp [tail,Bind.bind,Except.bind] at e
        | ok rest =>
          simp [tail,Bind.bind,Except.bind,Pure.pure,Except.pure] at e
          subst ms
          exact .cons ⟨key,rfl⟩ (ih _ tail)
      next => contradiction
  unfold PackedMeasurement.compose at h
  dsimp only at h
  split at h <;> try contradiction
  next ms collected =>
    split at h <;> try contradiction
    split at h <;> cases h
    exact ⟨ms,rfl,ordered _ _ collected,fun _ => rfl,fun _ => rfl⟩

/-- Pure native postprocessing keeps the complete executable privacy map. -/
theorem PackedMeasurement.postprocess_map (p r : PackedMeasurement) (f : Value → Value)
    (h : p.postprocess f = .ok r) (d : Value) : r.map d = p.map d := by
  unfold PackedMeasurement.postprocess at h
  split at h <;> cases h
  rfl

def PackedSpace.packIdentity (s : PackedSpace) : Packed :=
  packTransformation s.kind s.kind s.identity

/-- Foreign code supplies an asserted function and map at construction. -/
abbrev ForeignCallback := Value → Option Value

/-- Foreign randomized execution must not be treated as a pure function. -/
abbrev ForeignIOCallback := Value → IO (Option Value)

/-- A trusted foreign transition is separate from an accounted queryable.
    It receives an opaque query and returns an opaque answer. -/
@[no_expose, export odp_lean_new_user_queryable]
def ffiNewUserQueryable (transition : ForeignIOCallback) : Value :=
  .mk .hostQueryable (fun x => do
    let answer ← transition (.mk .host x)
    return answer.bind (fun v => v.as .host))

@[no_expose, export odp_lean_user_queryable_eval]
def ffiUserQueryableEval (v q : Value) : EIO UInt64 Value :=
  EIO.adapt Error.code (do
    let transition ← EIO.ofExcept (v.read .hostQueryable)
    let query ← EIO.ofExcept (q.read .host)
    let answer ← IO.toEIO (fun _ => Error.callback) (transition query)
    let some result := answer | throw .callback
    return .mk .host result : EIO Error Value)

@[no_expose] def PackedSpace.hostMetric? (s : PackedSpace) : Option HostMetric :=
  if h : s.kind.metric = .host then
    some (cast (congrArg (fun k : MetricKey => k.spec.M) h) s.metric)
  else none

/-- The foreign comparator is trusted runtime evidence only. It never
    constructs a proof or a VerifiedTransformation/Measurement. -/
def PackedSpace.compareDistance (s : PackedSpace) (a b : Value) : Option Bool := do
  if let some m := s.hostMetric? then
    let x ← a.as .host
    let y ← b.as .host
    m.le x y
  else if s.kind.domain = .host then a.distanceLE b
  else
    let x ← a.as s.kind.distance
    let y ← b.as s.kind.distance
    return (s.kind.spaceInst.covers (cast s.kind.distance_eq.symm x)
      (cast s.kind.distance_eq.symm y)).val

def PackedSpace.covers (s : PackedSpace) (a b : Metric.Distance s.kind.M) : Bool :=
  if s.kind.metric = .host ∨ s.kind.domain = .host then
    (s.compareDistance (.mk s.kind.distance (cast s.kind.distance_eq a))
      (.mk s.kind.distance (cast s.kind.distance_eq b))).getD false
  else (s.kind.spaceInst.covers a b).val

/-- Built-in runtime coverage is the existing proof-bearing weakening test.
    No claim is made about the foreign comparator. -/
theorem PackedSpace.covers_sound (s : PackedSpace)
    (hd : s.kind.domain ≠ .host) (hm : s.kind.metric ≠ .host)
    (a b : Metric.Distance s.kind.M) (h : s.covers a b = true)
    (x y : Domain.Carrier s.kind.D)
    (hc : MetricSpace.close s.domain s.metric x y a) :
    MetricSpace.close s.domain s.metric x y b := by
  have h' : (s.kind.spaceInst.covers a b).val = true := by
    simpa [PackedSpace.covers, hd, hm] using h
  exact (s.kind.spaceInst.covers a b).property h' _ _ _ _ hc

/-- Native value comparison for built-ins uses the same typed weakening proof. -/
theorem PackedSpace.compareDistance_sound (s : PackedSpace)
    (hd : s.kind.domain ≠ .host) (hm : s.kind.metric ≠ .host)
    (a b : Value) (u v : s.kind.distance.denote)
    (ha : a.as s.kind.distance = some u) (hb : b.as s.kind.distance = some v)
    (h : s.compareDistance a b = some true)
    (x y : Domain.Carrier s.kind.D)
    (hc : MetricSpace.close s.domain s.metric x y (cast s.kind.distance_eq.symm u)) :
    MetricSpace.close s.domain s.metric x y (cast s.kind.distance_eq.symm v) := by
  have h' : (s.kind.spaceInst.covers (cast s.kind.distance_eq.symm u)
      (cast s.kind.distance_eq.symm v)).val = true := by
    simpa [PackedSpace.compareDistance, PackedSpace.hostMetric?, hd, hm, ha, hb] using h
  exact (s.kind.spaceInst.covers _ _).property h' _ _ _ _ hc

@[no_expose, export odp_lean_user_domain]
def ffiUserDomain (descriptor : Value) (member : ForeignCallback) : Option PackedDomain := do
  let d ← descriptor.as .host
  return ⟨.host,⟨d,fun x => ((member (.mk .host x)).bind (fun v => v.as .bool)).getD false⟩⟩

@[export odp_lean_user_domain_descriptor]
def ffiUserDomainDescriptor (d : PackedDomain) : Option Value :=
  match d with
  | ⟨.host,x⟩ => some (.mk .host x.descriptor)
  | _ => none

@[export odp_lean_domain_equal]
def ffiDomainEqual (a b : PackedDomain) : Option UInt64 :=
  some (if h : a.kind = b.kind then
    if b.kind.spec.same (h ▸ a.domain) b.domain then 1 else 0
  else 0)

@[no_expose, export odp_lean_user_metric]
def ffiUserMetric (descriptor : Value) (le : ForeignCallback) : Option Value := do
  let d ← descriptor.as .host
  return .mk .hostMetric ⟨d,fun a b =>
    (le (Value.pair (.mk .host a) (.mk .host b))).bind (fun v => v.as .bool)⟩

@[export odp_lean_user_metric_descriptor]
def ffiUserMetricDescriptor (v : Value) : Option Value := do
  let m ← v.as .hostMetric
  return .mk .host m.descriptor

@[export odp_lean_user_metric_equal]
def ffiUserMetricEqual (a b : Value) : Option UInt64 := do
  let x ← a.as .hostMetric
  let y ← b.as .hostMetric
  return if x.descriptor.same y.descriptor then 1 else 0

@[export odp_lean_user_space_new]
def ffiUserSpaceNew (d : PackedDomain) (v : Value) : Option PackedSpace := do
  let m ← v.as .hostMetric
  checkedSpace ⟨d.kind,.host⟩ d.domain m

@[export odp_lean_space_user_metric]
def ffiSpaceUserMetric (s : PackedSpace) : Option Value :=
  s.hostMetric?.map (.mk .hostMetric)

def Packed.check (p : Packed) (dIn dOut : Value) : Except Error UInt64 :=
  match dOut.readDistance p.output with
  | .error e => .error e
  | .ok _ =>
    match p.map dIn with
    | .error e => .error e
    | .ok actual =>
      match p.outputSpace.compareDistance actual dOut with
      | none => .error .type
      | some ok => .ok (if ok then 1 else 0)

/-- Successful checks use the actual map output and a decoded target. -/
private theorem Packed.check_success (p : Packed) (dIn dOut : Value)
    (h : p.check dIn dOut = .ok 1) :
    ∃ b : p.output.distance.denote, ∃ actual : Value,
      dOut.readDistance p.output = .ok b ∧
      p.map dIn = .ok actual ∧ p.outputSpace.compareDistance actual dOut = some true := by
  unfold Packed.check at h
  cases hr : dOut.readDistance p.output with
  | error e => simp [hr] at h
  | ok b =>
    cases ha : p.map dIn with
    | error e => simp [hr, ha] at h
    | ok actual =>
      cases hc : p.outputSpace.compareDistance actual dOut with
      | none => simp [hr, ha, hc] at h
      | some ok =>
        cases ok with
        | false => simp [hr, ha, hc] at h
        | true => exact ⟨b,actual,rfl,rfl,hc⟩

/-- A successful native check of a verified transformation certifies stability
    at the requested output distance, not merely at its computed map. -/
theorem packTransformation_check_sound (i o : SpaceKey) (t : i.VerifiedTrans o)
    (hd : o.domain ≠ .host) (hm : o.metric ≠ .host)
    (dIn dOut : Value) (h : (packTransformation i o t).check dIn dOut = .ok 1) :
    ∃ a : i.distance.denote, ∃ b : o.distance.denote,
      dIn = .mk i.distance a ∧ dOut = .mk o.distance b ∧
      dIn.validDistance i.metric = true ∧ dOut.validDistance o.metric = true ∧
      ∀ x y : Domain.Carrier i.D, Domain.member t.inputDomain x →
        Domain.member t.inputDomain y →
        MetricSpace.close t.inputDomain t.inputMetric x y (cast i.distance_eq.symm a) →
        MetricSpace.close t.outputDomain t.outputMetric (t.eval x) (t.eval y)
          (cast o.distance_eq.symm b) := by
  obtain ⟨b,actual,hr,ha,hc⟩ := Packed.check_success (packTransformation i o t) dIn dOut h
  let s : PackedSpace := ⟨o,t.outputDomain,t.outputMetric,t.outputCompatible⟩
  change dOut.readDistance o = .ok b at hr
  change s.compareDistance actual dOut = some true at hc
  obtain ⟨a, hin, hv, hout, _⟩ := packTransformation_map_sound i o t dIn actual ha
  obtain ⟨hb, hw⟩ := Value.readDistance_sound dOut o b hr
  refine ⟨a,b,hin,hb,hv,hw,?_⟩
  intro x y hx hy hxy
  let u := cast o.distance_eq (t.map (cast i.distance_eq.symm a))
  have h₁ : actual.as s.kind.distance = some u := by
    change actual.as o.distance = some u
    rw [hout]
    simp [Value.as, u]
  have h₂ : dOut.as s.kind.distance = some b := by
    change dOut.as o.distance = some b
    rw [hb]
    simp [Value.as]
    rfl
  have hclose : MetricSpace.close s.domain s.metric (t.eval x) (t.eval y)
      (cast s.kind.distance_eq.symm u) := by
    change MetricSpace.close t.outputDomain t.outputMetric (t.eval x) (t.eval y)
      (cast o.distance_eq.symm u)
    simpa [u] using t.stable x y _ hx hy hxy
  exact PackedSpace.compareDistance_sound s hd hm actual dOut u b h₁ h₂ hc _ _ hclose

@[no_expose, export odp_lean_make_extrinsic_transformation]
def ffiMakeExtrinsicTransformation (input output : PackedSpace)
    (eval map : ForeignCallback) : Packed :=
  ⟨input.kind,output.kind,{
      inputDomain := input.domain, inputMetric := input.metric,
      outputDomain := output.domain, outputMetric := output.metric,
      inputCompatible := input.compatible, outputCompatible := output.compatible,
      eval := fun x => do
        let some y := eval (.mk input.kind.code (cast input.kind.carrier_eq x)) | throw .callback
        output.readMember y,
      map := fun d => do
        let x : Value := .mk input.kind.distance (cast input.kind.distance_eq d)
        if !x.validDistance input.kind.metric then throw .invalidDistance
        let some r := map x | throw .callback
        let y ← r.readDistance output.kind
        return cast output.kind.distance_eq.symm y
      },none,none,False,False.elim⟩

theorem extrinsicTransformation_not_certified (i o : PackedSpace) (f g : ForeignCallback) :
    ¬ (ffiMakeExtrinsicTransformation i o f g).certified := id

@[export odp_lean_dyn_input_space]
def ffiDynInputSpace (p : Packed) : PackedSpace := p.inputSpace

@[export odp_lean_dyn_output_space]
def ffiDynOutputSpace (p : Packed) : PackedSpace := p.outputSpace

@[export odp_lean_measure_input_space]
def ffiMeasureInputSpace (p : PackedMeasurement) : PackedSpace := p.inputSpace

@[export odp_lean_space_identity]
def ffiSpaceIdentity (s : PackedSpace) : Packed := s.packIdentity

theorem ffiSpaceIdentity_certified (s : PackedSpace) (hs : s.kind.Builtin) :
    (ffiSpaceIdentity s).certified := packTransformation_certified _ _ s.identity hs hs

@[export odp_lean_space_equal]
def ffiSpaceEqual (s t : PackedSpace) : Option UInt64 :=
  some (if s.same t then 1 else 0)

@[export odp_lean_dyn_chain]
def ffiChain (p q : Packed) : Except UInt64 Packed :=
  (p.chain q).mapError Error.code

theorem ffiChain_certified (p q r : Packed) (h : ffiChain p q = .ok r) :
    r.certified ↔ p.certified ∧ q.certified := p.chain_certified q r (mapError_ok h)

@[export odp_lean_dyn_invoke]
def ffiInvoke (p : Packed) (v : Value) : Except UInt64 Value := (p.invoke v).mapError Error.code

@[export odp_lean_dyn_map]
def ffiMap (p : Packed) (d : Value) : Except UInt64 Value := (p.map d).mapError Error.code

@[export odp_lean_dyn_check]
def ffiCheck (p : Packed) (dIn dOut : Value) : Except UInt64 UInt64 :=
  (p.check dIn dOut).mapError Error.code

/-- For a certified transformation, the actual exported evaluation and map
    operate on the same typed descriptors and satisfy the stability bound. -/
theorem Packed.native_stability (p : Packed) (cert : p.certified)
    (v w d mapped : Value) (x y : Domain.Carrier p.input.D) (raw : p.input.distance.denote)
    (hx : p.inputSpace.readMember v = .ok x) (hy : p.inputSpace.readMember w = .ok y)
    (hd : d.readDistance p.input = .ok raw) (hmap : ffiMap p d = .ok mapped)
    (close : MetricSpace.close p.value.inputDomain p.value.inputMetric x y
      (cast p.input.distance_eq.symm raw)) :
    ∃ a b : Domain.Carrier p.output.D, ∃ r : Metric.Distance p.output.M,
      ffiInvoke p v = .ok (.mk p.output.code (cast p.output.carrier_eq a)) ∧
      ffiInvoke p w = .ok (.mk p.output.code (cast p.output.carrier_eq b)) ∧
      mapped = .mk p.output.distance (cast p.output.distance_eq r) ∧
      Domain.member p.value.outputDomain a ∧ Domain.member p.value.outputDomain b ∧
      MetricSpace.close p.value.outputDomain p.value.outputMetric a b r := by
  obtain ⟨_,_,t,ht⟩ := p.sound cert
  have mx := (PackedSpace.readMember_sound p.inputSpace v x hx).2
  have my := (PackedSpace.readMember_sound p.inputSpace w y hy).2
  change Domain.member p.value.inputDomain x at mx
  change Domain.member p.value.inputDomain y at my
  rw [ht] at mx my close
  let r := t.map (cast p.input.distance_eq.symm raw)
  refine ⟨t.eval x,t.eval y,r,?_,?_,?_,?_,?_,?_⟩
  · unfold ffiInvoke Packed.invoke
    rw [hx]
    simp [ht,lowerTransformation,Except.mapError]
  · unfold ffiInvoke Packed.invoke
    rw [hy]
    simp [ht,lowerTransformation,Except.mapError]
  · unfold ffiMap Packed.map at hmap
    rw [hd,ht] at hmap
    let out := Value.mk p.output.distance (cast p.output.distance_eq r)
    change Except.mapError Error.code (if out.validDistance p.output.metric then .ok out
      else .error .numericError) = .ok mapped at hmap
    split at hmap
    · exact (Except.ok.inj hmap).symm
    · contradiction
  · rw [ht]; exact t.valid x mx
  · rw [ht]; exact t.valid y my
  · rw [ht]; exact t.stable x y _ mx my close

/-- Acceptance by the exported stability check certifies the requested
    bound for any certified native transformation, not just a packed leaf. -/
theorem Packed.native_check (p : Packed) (cert : p.certified) (dIn dOut v w : Value)
    (x y : Domain.Carrier p.input.D)
    (hx : p.inputSpace.readMember v = .ok x) (hy : p.inputSpace.readMember w = .ok y)
    (accepted : ffiCheck p dIn dOut = .ok 1) :
    ∃ a : p.input.distance.denote, ∃ b : p.output.distance.denote,
      dIn = .mk p.input.distance a ∧ dOut = .mk p.output.distance b ∧
      (MetricSpace.close p.value.inputDomain p.value.inputMetric x y (cast p.input.distance_eq.symm a) →
        ∃ z z' : Domain.Carrier p.output.D,
          ffiInvoke p v = .ok (.mk p.output.code (cast p.output.carrier_eq z)) ∧
          ffiInvoke p w = .ok (.mk p.output.code (cast p.output.carrier_eq z')) ∧
          MetricSpace.close p.value.outputDomain p.value.outputMetric z z' (cast p.output.distance_eq.symm b)) := by
  obtain ⟨_,hb,_,_⟩ := p.sound cert
  obtain ⟨b,mapped,hb',hm,hcompare⟩ := p.check_success dIn dOut (mapError_ok accepted)
  obtain ⟨a,ha⟩ : ∃ a, dIn.readDistance p.input = .ok a := by
    cases h : dIn.readDistance p.input with
    | error e => simp [Packed.map,h] at hm
    | ok a => exact ⟨a,rfl⟩
  obtain ⟨hIn,_⟩ := Value.readDistance_sound dIn p.input a ha
  obtain ⟨hOut,_⟩ := Value.readDistance_sound dOut p.output b hb'
  have hmap : ffiMap p dIn = .ok mapped := by simp [ffiMap,hm,Except.mapError]
  refine ⟨a,b,hIn,hOut,fun close => ?_⟩
  obtain ⟨z,z',r,hz,hz',hcode,_,_,hstable⟩ := p.native_stability cert v w dIn mapped x y a hx hy ha hmap close
  have h₁ : mapped.as p.output.distance = some (cast p.output.distance_eq r) := by
    rw [hcode]
    simp [Value.as]
  have h₂ : dOut.as p.output.distance = some b := by
    rw [hOut]
    simp [Value.as]
  refine ⟨z,z',hz,hz',?_⟩
  apply PackedSpace.compareDistance_sound p.outputSpace hb.1 hb.2 _ _ _ _ h₁ h₂ hcompare z z'
  change MetricSpace.close p.value.outputDomain p.value.outputMetric z z'
    (cast p.output.distance_eq.symm (cast p.output.distance_eq r))
  simpa only [cast_cast,cast_eq] using hstable

/-- Execute one release with a fresh entropy cursor. -/
def runRelease (p : Release A) : EIO Error A := do
  let h ← IO.toEIO Error.ofEntropyError Entropy.openSource
  let (a,_) ← p h (Compact.cursor [])
  return a

theorem runRelease_open (r : Release A) (w v : Void IO.RealWorld) (h : IO.FS.Handle)
    (he : Entropy.openSource w = .ok h v) :
    runRelease r w = (match r h (Compact.cursor []) v with
      | .ok (a,_) u => .ok a u
      | .error err u => .error err u) := by
  unfold runRelease
  simp only [eioBind_apply,ioAdapt_apply,he,eioPure_apply]
  cases ht : r h (Compact.cursor []) v with
  | error err u => rfl
  | ok pair u => cases pair; rfl

/-- Extract the actual release evaluation from a successful invocation.
    The entropy handle is opened first and the cursor starts empty. -/
theorem runRelease_success (r : Release A) (w : Void IO.RealWorld) (a : A)
    (u : Void IO.RealWorld) (he : runRelease r w = .ok a u) :
    ∃ h v d, IO.toEIO Error.ofEntropyError Entropy.openSource w = .ok h v ∧
      r h (Compact.cursor []) v = .ok (a,d) u := by
  let c := Compact.cursor []
  unfold runRelease at he
  rw [eioBind_apply] at he
  cases hs : IO.toEIO Error.ofEntropyError Entropy.openSource w with
  | error err v =>
    rw [hs] at he
    contradiction
  | ok h v =>
    rw [hs] at he
    change ((r h c >>= fun z => Pure.pure z.1) : EIO Error A) v = .ok a u at he
    rw [eioBind_apply] at he
    cases ht : r h c v with
    | error err t =>
      rw [ht] at he
      contradiction
    | ok z t =>
      obtain ⟨b,d⟩ := z
      rw [ht] at he
      change (Pure.pure b : EIO Error A) t = .ok a u at he
      rw [eioPure_apply] at he
      cases he
      exact ⟨h,v,d,rfl,ht⟩

/-- Successful invocation starts with an empty cursor. Its result is a
    successful observation of the same finite-tape sampler. This is a
    support statement, not an equality of probability laws. -/
theorem runRelease_refines {r : Release A} {p : Compact.Sampler A}
    (hr : Release.Refines r p) (w : Void IO.RealWorld) (a : A)
    (u : Void IO.RealWorld) (he : runRelease r w = .ok a u) :
    ∃ tape rest, p.logical tape = some (a,rest) := by
  obtain ⟨h,v,d,_,ht⟩ := runRelease_success r w a u he
  let c := Compact.cursor []
  obtain ⟨more,hm⟩ := hr.support h c v a d u ht
  exact ⟨c.view ++ more,d.view,hm⟩

def PackedMeasurement.invoke (p : PackedMeasurement) (v : Value) : EIO Error Value :=
  match p.inputSpace.readMember v with
  | .ok x => runRelease (p.value.eval x)
  | .error e => throw e

/-- Successful invocation identifies the actual checked input and release,
    including when the result is an interactive handle rather than a
    finite-tape sampler output. -/
theorem PackedMeasurement.invoke_success (p : PackedMeasurement) (v : Value)
    (w u : Void IO.RealWorld) (a : Value) (he : p.invoke v w = .ok a u) :
    ∃ x, p.inputSpace.readMember v = .ok x ∧
      runRelease (p.value.eval x) w = .ok a u := by
  unfold PackedMeasurement.invoke at he
  cases hr : p.inputSpace.readMember v with
  | error e =>
    rw [hr] at he
    contradiction
  | ok x =>
    rw [hr] at he
    exact ⟨x,rfl,he⟩

/-- The same invocation correspondence applies to an already composed
    measurement; no assumption that it is a single packed leaf is needed. -/
theorem PackedMeasurement.invoke_refines (p : PackedMeasurement)
    (x : Domain.Carrier p.input.D) (hx : Domain.member p.value.inputDomain x)
    (sampler : Compact.Sampler Value) (hr : Release.Refines (p.value.eval x) sampler)
    (w : Void IO.RealWorld) (a : Value) (u : Void IO.RealWorld)
    (he : p.invoke (.mk p.input.code (cast p.input.carrier_eq x)) w = .ok a u) :
    ∃ tape rest, sampler.logical tape = some (a,rest) := by
  have hm := PackedSpace.readMember_encoded p.inputSpace x hx
  change p.inputSpace.readMember (.mk p.input.code (cast p.input.carrier_eq x)) = .ok x at hm
  unfold PackedMeasurement.invoke at he
  rw [hm] at he
  exact runRelease_refines hr w a u he

/-- Once a verified measurement's valid input has been encoded, native
    invocation introduces no additional application-level check. The only
    remaining effect is the buffered sampler and its entropy IO. Its law is
    normalized on this input; normalization is not a runtime or timing bound. -/
theorem packMeasurement_invoke (k : SpaceKey) (out : Code)
    (m : k.VerifiedMeas out.denote) (x : Domain.Carrier k.D)
    (hx : Domain.member m.inputDomain x) :
    (packMeasurement k out m).invoke (.mk k.code (cast k.carrier_eq x)) =
      runRelease (do
        let a ← samplerRelease (m.eval x)
        return .mk out a) ∧ (m.eval x).Normalized := by
  have hr := PackedSpace.readMember_encoded (packMeasurement k out m).inputSpace x hx
  change (packMeasurement k out m).inputSpace.readMember (.mk k.code (cast k.carrier_eq x)) = .ok x at hr
  refine ⟨?_,m.normalized x hx⟩
  unfold PackedMeasurement.invoke
  rw [hr]
  rfl

/-- Both interactive constructors check membership and preserve the cursor
    in the same executable wrapper. The initializer only receives valid input. -/
private def packQueryable (s : PackedSpace)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee)
    (spawn : (x : Domain.Carrier s.kind.D) → Domain.member s.domain x → EIO Error PackedQueryable) :
    PackedMeasurement :=
  PackedMeasurement.withoutSamplerCertificate s.kind {
    inputDomain := s.domain, inputMetric := s.metric, inputCompatible := s.compatible,
    map := fun d => match privacy d with
      | some g => .ok g
      | none => .error .invalidDistance,
    eval := fun x _ cursor => do
      if hx : s.kind.accepts s.domain x = true then
        let q ← spawn x (s.kind.accepts_sound s.domain x hx)
        return (.queryable q,cursor)
      else throw .domainMismatch
    } true

private theorem packQueryable_eval (s : PackedSpace) (privacy)
    (spawn : (x : Domain.Carrier s.kind.D) → Domain.member s.domain x → EIO Error PackedQueryable)
    (x : Domain.Carrier s.kind.D) (h : IO.FS.Handle) (cursor next : Compact.Cursor)
    (w u : Void IO.RealWorld) (q : PackedQueryable)
    (he : (show s.kind.Meas Value from (packQueryable s privacy spawn).value).eval x h cursor w =
      .ok (.queryable q,next) u) :
    next = cursor ∧ ∃ hx, spawn x hx w = .ok q u := by
  dsimp only [packQueryable] at he
  by_cases hx : s.kind.accepts s.domain x = true
  · rw [dite_eq_left hx,eioBind_apply] at he
    cases hs : spawn x (s.kind.accepts_sound s.domain x hx) w with
    | error e v => rw [hs] at he; contradiction
    | ok r v =>
      simp only [hs,eioPure_apply] at he
      cases he
      exact ⟨rfl,_,hs⟩
  · rw [dite_eq_right hx,eioThrow_apply] at he
    contradiction

/-- As with an odometer, all copies of the fixed-budget handle close over
    the same allocation. This handle deliberately exposes no ledger report. -/
@[no_expose] def bindBudgetState (s : PackedSpace) (dIn : Metric.Distance s.kind.M)
    (charge : R → PrivacyGuarantee → Option R)
    (x : Domain.Carrier s.kind.D) (hx : Domain.member s.domain x)
    (state : Std.Mutex (BudgetSlot R)) : PackedQueryable :=
  ⟨s,x,hx,(fun map => do
    let g ← EIO.ofExcept (map dIn)
    reserveBudgetQuery state charge g),none⟩

private def spawnBudgetQueryable (s : PackedSpace) (dIn : Metric.Distance s.kind.M)
    (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (x : Domain.Carrier s.kind.D) (hx : Domain.member s.domain x) : EIO Error PackedQueryable := do
  let state ← Std.Mutex.new (BudgetSlot.initial initial)
  return bindBudgetState s dIn charge x hx state

/-- A fixed composition owns its budget without storing a report ledger. -/
@[no_expose] def packBudgetComposition (s : PackedSpace)
    (dIn : Metric.Distance s.kind.M) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee) : PackedMeasurement :=
  packQueryable s privacy (spawnBudgetQueryable s dIn initial charge)

/-- A fixed composition allocates exactly one slot and installs its
    reservation closure. This identifies the allocation even for nesting. -/
theorem packBudgetComposition_inputSpace (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee) :
    (packBudgetComposition s d initial charge privacy).inputSpace = s := by
  cases s
  rfl

theorem packBudgetComposition_map (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee)
    (key : (packBudgetComposition s d initial charge privacy).input = s.kind) (e : Metric.Distance s.kind.M) :
    (key ▸ (packBudgetComposition s d initial charge privacy).value : s.kind.Meas Value).map e =
      match privacy e with | some g => .ok g | none => .error .invalidDistance := by
  unfold packBudgetComposition packQueryable at *
  change (match privacy e with | some g => Except.ok g | none => Except.error Error.invalidDistance) = _
  rfl

theorem packBudgetComposition_eval_allocated (s : PackedSpace)
    (dIn : Metric.Distance s.kind.M) (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee)
    (x : Domain.Carrier s.kind.D) (valid : Domain.member s.domain x)
    (h : IO.FS.Handle) (cursor : Compact.Cursor) (w : Void IO.RealWorld) :
    ∃ hk : (packBudgetComposition s dIn initial charge privacy).input = s.kind,
      (show s.kind.Meas Value from hk ▸ (packBudgetComposition s dIn initial charge privacy).value).eval x h cursor w =
        (match Std.Mutex.new (BudgetSlot.initial initial) w with
        | .mk state u => .ok (.queryable (bindBudgetState s dIn charge x valid state),cursor) u) := by
  refine ⟨by unfold packBudgetComposition; rfl,?_⟩
  have hx : s.kind.accepts s.domain x = true :=
    @decide_eq_true _ (s.kind.domain.spec.memberDecidable s.domain x) valid
  dsimp only [packBudgetComposition,packQueryable]
  rw [dite_eq_left hx,eioBind_apply]
  unfold spawnBudgetQueryable
  rw [eioBind_apply]
  simp only [liftM,baseIOLift_apply]
  cases Std.Mutex.new (BudgetSlot.initial initial) w
  rfl

/-- Fixed-budget initialization opens the common release source and
    returns the handle bound to the new slot without consuming bytes. -/
theorem packBudgetComposition_runRelease (s : PackedSpace)
    (dIn : Metric.Distance s.kind.M) (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee)
    (x : Domain.Carrier s.kind.D) (valid : Domain.member s.domain x)
    (w v : Void IO.RealWorld) (h : IO.FS.Handle) (opened : Entropy.openSource w = .ok h v) :
    ∃ hk : (packBudgetComposition s dIn initial charge privacy).input = s.kind,
      runRelease ((show s.kind.Meas Value from hk ▸ (packBudgetComposition s dIn initial charge privacy).value).eval x) w =
        (match Std.Mutex.new (BudgetSlot.initial initial) v with
        | .mk state u => .ok (.queryable (bindBudgetState s dIn charge x valid state)) u) := by
  obtain ⟨hk,he⟩ := packBudgetComposition_eval_allocated s dIn initial charge privacy x valid h (Compact.cursor []) v
  refine ⟨hk,?_⟩
  rw [runRelease_open _ _ _ _ opened,he]

/-- Successful composition construction preserves the exact checked input,
    all descriptors, and the unused entropy cursor. -/
theorem packBudgetComposition_eval_stores (s : PackedSpace)
    (dIn : Metric.Distance s.kind.M) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee) :
    ∃ hk : (packBudgetComposition s dIn initial charge privacy).input = s.kind,
      ∀ (x : Domain.Carrier s.kind.D) (h : IO.FS.Handle) (cursor next : Compact.Cursor)
        (w u : Void IO.RealWorld) (q : PackedQueryable),
        (show s.kind.Meas Value from hk ▸ (packBudgetComposition s dIn initial charge privacy).value).eval x h cursor w =
          .ok (.queryable q,next) u →
        next = cursor ∧ ∃ hs : q.input = s, q.Stores (hs.symm ▸ x) := by
  refine ⟨by unfold packBudgetComposition; rfl,?_⟩
  intro x h cursor next w u q he
  obtain ⟨hc,hx,hs⟩ := packQueryable_eval s privacy _ x h cursor next w u q he
  unfold spawnBudgetQueryable at hs
  rw [eioBind_apply] at hs
  simp only [liftM,baseIOLift_apply] at hs
  cases hn : Std.Mutex.new (BudgetSlot.initial initial) w with
  | mk state v =>
    simp only [hn,eioPure_apply] at hs
    cases hs
    exact ⟨hc,rfl,rfl⟩

/-- Fixed approximate DP or zCDP allocations. -/
@[no_expose, export odp_lean_make_adaptive_composition]
def ffiMakeAdaptiveComposition (s : PackedSpace) (d budgets deltas : Value) (concentrated : UInt8) :
    Except UInt64 PackedMeasurement := (do
  let raw ← d.readDistance s.kind
  let xs ← budgets.read .f64Array
  let ys ← deltas.read .f64Array
  let some costs := xs.data.toList.mapM decodeFloat | throw .invalidDistance
  let some slacks := ys.data.toList.mapM decodeFloat | throw .invalidDistance
  if costs.length != slacks.length then throw .invalidDistance
  let dIn := cast s.kind.distance_eq.symm raw
  let covers := fun e => s.covers e dIn
  let slots := List.zip costs slacks
  if ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1 then
    let cost := if concentrated != 0 then PrivacyGuarantee.approxZCDPScalarCost else PrivacyGuarantee.approxDPCost
    let report := if concentrated != 0 then fixedApproxZCDPMap covers slots else fixedApproxDPMap covers slots
    return packBudgetComposition s dIn slots (fixedSlotCharge fun b g => fixedScalarSlotAllows b (cost g)) report
  else throw .invalidDistance : Except Error PackedMeasurement).mapError Error.code

/-- Fixed allocations at one public Rényi order. -/
@[no_expose, export odp_lean_make_adaptive_renyi]
def ffiMakeAdaptiveRenyi (s : PackedSpace) (d budgets deltas : Value) (orderBits : UInt64) :
    Except UInt64 PackedMeasurement := (do
  let raw ← d.readDistance s.kind
  let xs ← budgets.read .f64Array
  let ys ← deltas.read .f64Array
  let some costs := xs.data.toList.mapM decodeFloat | throw .invalidDistance
  let some slacks := ys.data.toList.mapM decodeFloat | throw .invalidDistance
  if costs.length != slacks.length then throw .invalidDistance
  let slots := costs.zip slacks
  let order := Numerics.ofFloat (Float.ofBits orderBits)
  let some alpha := Model.toRat? order | throw .invalidDistance
  if 1 < alpha ∧ (∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) then
    let dIn := cast s.kind.distance_eq.symm raw
    let covers := fun e => s.covers e dIn
    return packBudgetComposition s dIn slots (fixedSlotCharge (fixedApproxRenyiAllows order))
      (fixedApproxRenyiMap order covers slots)
  else throw .invalidDistance : Except Error PackedMeasurement).mapError Error.code

@[no_expose] def PackedQueryable.submit (q : PackedQueryable) (p : PackedMeasurement) :
    EIO Error Value := do
  -- Reserve the entire declared child guarantee before execution.
  -- Interactive releases own independent accounting state.
  if hk : p.input = q.input.kind then
    let m : q.input.kind.Meas Value := hk ▸ p.value
    EIO.ofExcept (q.input.kind.checkDescriptors m.inputDomain q.input.domain m.inputMetric q.input.metric)
    let a ← runReservedQuery (q.reserve m.map) (fun finish => monadLift finish)
      (fun _ => runRelease (m.eval q.data))
    match a with
    | some v => return v
    | none => throw .failedFunction
  else throw (p.input.mismatch q.input.kind)

/-- The native driver distinguishes a public preparation error, a denied
    reservation, and an authorized release with either outcome. Once
    authorized, both release outcomes execute the captured finalizer. -/
private theorem PackedQueryable.submit_apply (q : PackedQueryable) (p : PackedMeasurement)
    (hk : p.input = q.input.kind) (w : Void IO.RealWorld) :
    let m : q.input.kind.Meas Value := hk ▸ p.value
    q.submit p w = match q.input.kind.checkDescriptors m.inputDomain q.input.domain m.inputMetric q.input.metric with
      | .error e => .error e w
      | .ok () => match q.reserve m.map w with
        | .error e s => .error e s
        | .ok none s => .error .failedFunction s
        | .ok (some finish) s => match runRelease (m.eval q.data) s with
          | .ok a t => match finish t with | .mk _ u => .ok a u
          | .error e t => match finish t with | .mk _ u => .error e u := by
  dsimp only
  unfold PackedQueryable.submit
  rw [dite_eq_left hk,eioBind_apply]
  cases q.input.kind.checkDescriptors (hk ▸ p.value : q.input.kind.Meas Value).inputDomain
      q.input.domain (hk ▸ p.value : q.input.kind.Meas Value).inputMetric q.input.metric with
  | error e => rfl
  | ok v =>
    cases v
    simp only [EIO.ofExcept,eioPure_apply,eioBind_apply,runReservedQuery_apply]
    cases q.reserve (hk ▸ p.value : q.input.kind.Meas Value).map w with
    | error e s => rfl
    | ok token s =>
      cases token with
      | none => rfl
      | some f =>
        cases he : runRelease ((hk ▸ p.value : q.input.kind.Meas Value).eval q.data) s with
        | error e t => cases f t; simp [he,baseIOLift_apply]
        | ok a t => cases f t; simp [he,baseIOLift_apply,eioPure_apply]

/-- The fixed-budget closure checks the public map and uses the shared
    reservation driver, but stores no report ledger. -/
private theorem bindBudgetState_reserve_apply (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (charge : R → PrivacyGuarantee → Option R)
    (x : Domain.Carrier s.kind.D) (hx : Domain.member s.domain x)
    (state : Std.Mutex (BudgetSlot R)) (m : Metric.Distance s.kind.M → Except Error PrivacyGuarantee)
    (w : Void IO.RealWorld) :
    (bindBudgetState s d charge x hx state).reserve m w = match m d with
      | .error e => .error e w
      | .ok g => match reserveBudgetQuery state charge g w with
        | .mk finish u => .ok finish u := by
  unfold bindBudgetState
  cases hd : m d <;> simp only [hd,eioBind_apply,EIO.ofExcept,eioPure_apply,eioThrow_apply,liftM,baseIOLift_apply]

/-- The actual checked fixed-budget submission. The release appears only
    after a successful reservation, with a finalizer in both branches. -/
theorem bindBudgetState_submit_apply (s : PackedSpace) (d : Metric.Distance s.kind.M)
    (charge : R → PrivacyGuarantee → Option R)
    (x : Domain.Carrier s.kind.D) (hx : Domain.member s.domain x)
    (state : Std.Mutex (BudgetSlot R)) (p : PackedMeasurement)
    (hk : p.input = s.kind) (w : Void IO.RealWorld) :
    let m : s.kind.Meas Value := hk ▸ p.value
    (bindBudgetState s d charge x hx state).submit p w =
      match s.kind.checkDescriptors m.inputDomain s.domain m.inputMetric s.metric with
      | .error e => .error e w
      | .ok () => match m.map d with
        | .error e => .error e w
        | .ok g => match reserveBudgetQuery state charge g w with
          | .mk none u => .error .failedFunction u
          | .mk (some finish) u => match runRelease (m.eval x) u with
            | .ok a t => match finish t with | .mk _ v => .ok a v
            | .error e t => match finish t with | .mk _ v => .error e v := by
  rw [PackedQueryable.submit_apply (bindBudgetState s d charge x hx state) p hk w]
  dsimp only
  erw [bindBudgetState_reserve_apply s d charge x hx state (hk ▸ p.value : s.kind.Meas Value).map w]
  simp only [bindBudgetState]
  let m : s.kind.Meas Value := hk ▸ p.value
  cases s.kind.checkDescriptors m.inputDomain s.domain m.inputMetric s.metric with
  | error e => rfl
  | ok a =>
    cases a
    cases m.map d with
    | error e => rfl
    | ok g =>
      cases eq : reserveBudgetQuery state charge g w with
      | mk token u =>
        cases token with
        | none => simp [eq]
        | some finish => simp [eq]; rfl

/-- A successful submission identifies the measurement's input key. -/
theorem PackedQueryable.submit_key (q : PackedQueryable) (p : PackedMeasurement)
    (w u : Void IO.RealWorld) (a : Value) (he : q.submit p w = .ok a u) :
    p.input = q.input.kind := by
  by_cases hk : p.input = q.input.kind
  · exact hk
  · unfold PackedQueryable.submit at he
    rw [dite_eq_right hk,eioThrow_apply] at he
    contradiction

private theorem PackedQueryable.submit_success (q : PackedQueryable) (p : PackedMeasurement)
    (hk : p.input = q.input.kind) (w u : Void IO.RealWorld) (a : Value)
    (he : q.submit p w = .ok a u) :
    let m : q.input.kind.Meas Value := hk ▸ p.value
    q.input.kind.checkDescriptors m.inputDomain q.input.domain m.inputMetric q.input.metric = .ok () ∧
    ∃ finish s t, q.reserve m.map w = .ok (some finish) s ∧
      runRelease (m.eval q.data) s = .ok a t ∧ finish t = .mk () u := by
  rw [q.submit_apply p hk w] at he
  dsimp only at he
  split at he
  · contradiction
  · rename_i hc
    split at he
    · contradiction
    · contradiction
    · rename_i finish s hr
      split at he
      · rename_i b t hrelease
        cases hf : finish t with
        | mk val v =>
          cases val
          rw [hf] at he
          cases he
          exact ⟨hc,finish,s,t,hr,hrelease,hf⟩
      · contradiction

/-- A successful native submission passes the actual descriptor check and
    returns an observation of the packed release's sampler. This does not
    assert a probability law for the entropy source. -/
theorem PackedQueryable.submit_refines (q : PackedQueryable) (p : PackedMeasurement)
    (hk : p.input = q.input.kind) (x : Domain.Carrier q.input.kind.D) (hx : q.Stores x)
    (sampler : Compact.Sampler Value)
    (hr : Release.Refines ((show q.input.kind.Meas Value from hk ▸ p.value).eval x) sampler)
    (w u : Void IO.RealWorld) (a : Value)
    (he : q.submit p w = .ok a u) :
    (let m : q.input.kind.Meas Value := hk ▸ p.value
     q.input.kind.checkDescriptors m.inputDomain q.input.domain m.inputMetric q.input.metric = .ok ()) ∧
    ∃ tape rest, sampler.logical tape = some (a,rest) := by
  change q.data = x at hx
  subst x
  obtain ⟨hc,_,s,t,_,hrelease,_⟩ := q.submit_success p hk w u a he
  exact ⟨hc,runRelease_refines hr s a t hrelease⟩

/-- A verified leaf submitted to a built-in queryable runs on the same
    valid input as the typed measurement. The finite-tape observation and
    normalization follow from the leaf's existing certificates. -/
theorem PackedQueryable.submit_verified_refines (q : PackedQueryable) (out : Code)
    (m : q.input.kind.VerifiedMeas out.denote) (x : Domain.Carrier q.input.kind.D)
    (hx : q.Stores x) (hd : q.input.kind.domain ≠ .host) (hm : q.input.kind.metric ≠ .host)
    (w u : Void IO.RealWorld) (a : Value)
    (he : q.submit (packMeasurement q.input.kind out m) w = .ok a u) :
    (∃ tape rest, (Compact.Sampler.map (Value.mk out) (m.eval x)).logical tape = some (a,rest)) ∧
      (m.eval x).Normalized := by
  obtain ⟨hk,hr⟩ := packMeasurement_eval_refines q.input.kind out m x
  obtain ⟨hc,hout⟩ := q.submit_refines _ hk x hx _ hr w u a he
  change q.input.kind.checkDescriptors m.inputDomain q.input.domain m.inputMetric q.input.metric = .ok () at hc
  obtain ⟨hd',_⟩ := q.input.kind.checkDescriptors_sound hd hm _ _ _ _ hc
  refine ⟨hout,m.normalized x ?_⟩
  rw [hd']
  exact q.stored_member x hx

/-- A successful submission of any certified one-shot computation has a
    normalized typed interpretation at the stored input. This is a local
    release fact, not a claim about the enclosing adaptive transcript. -/
theorem PackedQueryable.submit_certified_refines (q : PackedQueryable) (p : PackedMeasurement)
    (cert : p.certified) (hk : p.input = q.input.kind)
    (x : Domain.Carrier q.input.kind.D) (hx : q.Stores x)
    (w u : Void IO.RealWorld) (a : Value) (he : q.submit p w = .ok a u) :
    ∃ m : q.input.kind.VerifiedMeas Value,
      q.input.kind.MeasurementRefines (hk ▸ p.value) m ∧ (m.eval x).Normalized ∧
      ∃ tape rest, (m.eval x).logical tape = some (a,rest) := by
  obtain ⟨hb,_,m,hm⟩ := p.sound cert
  let t : q.input.kind.VerifiedMeas Value := hk ▸ m
  have ht : q.input.kind.MeasurementRefines (hk ▸ p.value) t := hm.rekey hk
  obtain ⟨hc,hout⟩ := q.submit_refines p hk x hx _ (ht.eval x) w u a he
  have hkey : q.input.kind.Builtin := hk ▸ hb
  obtain ⟨hd,_⟩ := q.input.kind.checkDescriptors_sound hkey.1 hkey.2 _ _ _ _ hc
  exact ⟨t,ht,t.normalized x (ht.domain ▸ hd.symm ▸ q.stored_member x hx),hout⟩

@[no_expose, export odp_lean_queryable_eval]
def ffiQueryableEval (v : Value) (p : PackedMeasurement) : EIO UInt64 Value :=
  EIO.adapt Error.code (match v with
    | .queryable q => q.submit p
    | _ => throw .type)


/-- Success at the exported entry point comes from a genuine queryable
    submission. Error-code conversion cannot introduce a successful value. -/
theorem ffiQueryableEval_bound (q : PackedQueryable) (p : PackedMeasurement) :
    ffiQueryableEval (.queryable q) p = EIO.adapt Error.code (q.submit p) := by
  unfold ffiQueryableEval
  rfl

theorem ffiQueryableEval_success (v : Value) (p : PackedMeasurement)
    (w u : Void IO.RealWorld) (a : Value) (he : ffiQueryableEval v p w = .ok a u) :
    ∃ q, v = .queryable q ∧ q.submit p w = .ok a u := by
  unfold ffiQueryableEval at he
  have hs := eioAdapt_success _ _ _ _ _ he
  cases v with
  | queryable q => exact ⟨q,rfl,hs⟩
  | _ =>
    change (throw Error.type : EIO Error Value) w = _ at hs
    rw [eioThrow_apply] at hs
    contradiction

/-- Construct an uncapped odometer. Its queryable records public maps before
    invoking any child, including children whose release fails. -/
@[no_expose, export odp_lean_make_odometer]
def ffiMakeOdometer (s : PackedSpace) : Value :=
  .odometer ⟨s,none⟩

@[no_expose, export odp_lean_make_odometer_at]
def ffiMakeOdometerAt (s : PackedSpace) (d : Value) : Except UInt64 Value := (do
  let raw ← d.readDistance s.kind
  return .odometer ⟨s,some (cast s.kind.distance_eq.symm raw)⟩ :
    Except Error Value).mapError Error.code

/-- Public maps are stored in the ledger, not their private results. -/
abbrev PackedOdometer.ChildMap (o : PackedOdometer) :=
  Metric.Distance o.input.kind.M → Except Error PrivacyGuarantee

/-- An unrestricted odometer accepts any distance; a restricted one
    accepts distances covered by its declared radius. -/
@[no_expose] def PackedOdometer.covers (o : PackedOdometer) (d : Metric.Distance o.input.kind.M) : Bool :=
  o.distance.all (o.input.covers d)

/-- Read the live ledger under the mutex, then evaluate the public maps
    without the mutex. Admission need not have finished executing. -/
@[no_expose] def PackedOdometer.report (o : PackedOdometer)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (d : Metric.Distance o.input.kind.M) :
    EIO Error RealizedPrivacyLoss := do
  if !o.covers d then throw .invalidDistance
  let maps ← mutexSnapshot state (fun slot => slot.budget.2)
  EIO.ofExcept (reportBudgetLedger maps fun m => m d)

/-- Once the public radius check passes, the live snapshot is the only
    input to the accounting report, even while a release is in flight. -/
theorem PackedOdometer.report_apply (o : PackedOdometer)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (d : Metric.Distance o.input.kind.M)
    (hd : o.covers d = true)
    (w : Void IO.RealWorld) :
    o.report state d w = match mutexSnapshot state (fun slot => slot.budget.2) w with
      | .mk maps v => EIO.ofExcept (reportBudgetLedger maps (· d)) v := by
  unfold PackedOdometer.report
  simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    eioBind_apply, liftM, baseIOLift_apply]

/-- Prepare the public cost before committing it and its map together. -/
@[no_expose] def PackedOdometer.reserve (o : PackedOdometer)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (m : o.ChildMap) :
    EIO Error (Option (BaseIO Unit)) := do
  let c ← EIO.ofExcept (prepare m)
  reserveBudgetQuery state (recordBudgetCharge charge) (c,m)

/-- The Lean handle captures one mutex for both reservation and reporting.
    Passing a copy of this value does not run another allocation. -/
@[no_expose] def PackedOdometer.bindState (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) : PackedQueryable :=
  ⟨o.input,x,hx,o.reserve prepare charge state,some (o.report state)⟩

/-- Preparation is public and successful preparation is pure at the Lean
    IO boundary. The same prepared map and cost go to the atomic commit. -/
theorem PackedOdometer.reserve_apply (o : PackedOdometer)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (m : o.ChildMap)
    (w : Void IO.RealWorld) :
    o.reserve prepare charge state m w = match prepare m with
      | .error e => .error e w
      | .ok c => match reserveBudgetQuery state (recordBudgetCharge charge) (c,m) w with
        | .mk finish v => .ok finish v := by
  unfold PackedOdometer.reserve
  cases prepare m <;>
    simp only [eioBind_apply,EIO.ofExcept,eioPure_apply,eioThrow_apply,liftM,baseIOLift_apply]

/-- One odometer execution path, optionally constrained by a verified
    public admission rule. The accounting state and map history are
    reserved together, before invoking the private computation. -/
@[no_expose] def PackedOdometer.spawn (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x) (initial : R)
    (prepare : (Metric.Distance o.input.kind.M → Except Error PrivacyGuarantee) → Except Error C)
    (charge : R → C → Option R) : EIO Error PackedQueryable := do
  let state ← Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap)))
  return o.bindState x hx prepare charge state

/-- The returned handle closes over the very allocation requested by spawn.
    Freshness and initialization of that allocation are runtime contracts. -/
theorem PackedOdometer.spawn_allocated (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x) (initial : R)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (w u : Void IO.RealWorld) (q : PackedQueryable)
    (he : o.spawn x hx initial prepare charge w = .ok q u) :
    ∃ state, Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap))) w = .mk state u ∧
      q = o.bindState x hx prepare charge state := by
  unfold PackedOdometer.spawn at he
  rw [eioBind_apply] at he
  simp only [liftM,baseIOLift_apply] at he
  cases hn : Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap))) w with
  | mk state v =>
    simp only [hn,eioPure_apply] at he
    cases he
    exact ⟨state,rfl,rfl⟩

/-- Spawning an odometer retains the exact checked input and public space. -/
theorem PackedOdometer.spawn_stores (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x) (initial : R)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (w u : Void IO.RealWorld) (q : PackedQueryable)
    (he : o.spawn x hx initial prepare charge w = .ok q u) :
    ∃ hs : q.input = o.input, q.Stores (hs.symm ▸ x) := by
  obtain ⟨_,_,rfl⟩ := o.spawn_allocated x hx initial prepare charge w u q he
  exact ⟨rfl,rfl⟩

@[no_expose] def PackedOdometer.invoke (o : PackedOdometer) (v : Value) : EIO Error Value := do
  match h : o.input.readMember v with
  | .error e => throw e
  | .ok x =>
    let hx := (PackedSpace.readMember_sound o.input v x h).2
    return .queryable (← o.spawn x hx () (fun _ => .ok ()) (fun _ _ => some ()))

/-- Direct odometer invocation binds the checked input to the exact
    allocation returned by the native initializer. -/
theorem PackedOdometer.invoke_allocated (o : PackedOdometer) (v : Value)
    (w u : Void IO.RealWorld) (q : PackedQueryable)
    (he : o.invoke v w = .ok (.queryable q) u) :
    ∃ x, ∃ checked : o.input.readMember v = .ok x,
      ∃ cell, Std.Mutex.new (BudgetSlot.initial ((),([] : List o.ChildMap))) w = .mk cell u ∧
        q = o.bindState x (PackedSpace.readMember_sound o.input v x checked).2
          (fun _ => .ok ()) (fun _ _ => some ()) cell := by
  generalize hi : o.invoke v = action at he
  unfold PackedOdometer.invoke at hi
  split at hi
  · subst action
    rw [eioThrow_apply] at he
    contradiction
  · rename_i x hx
    subst action
    rw [eioBind_apply] at he
    cases hs : o.spawn x (PackedSpace.readMember_sound o.input v x hx).2 ()
      (fun _ => .ok ()) (fun _ _ => some ()) w with
    | error e t =>
      rw [hs] at he
      contradiction
    | ok r t =>
      simp only [hs,eioPure_apply] at he
      cases he
      exact ⟨x,hx,o.spawn_allocated _ _ _ _ _ _ _ _ hs⟩

/-- Direct odometer invocation retains the value certified by the actual
    interchange and membership check. -/
theorem PackedOdometer.invoke_stores (o : PackedOdometer) (v : Value)
    (w u : Void IO.RealWorld) (q : PackedQueryable)
    (he : o.invoke v w = .ok (.queryable q) u) :
    ∃ x, o.input.readMember v = .ok x ∧
      ∃ hs : q.input = o.input, q.Stores (hs.symm ▸ x) := by
  obtain ⟨x,hx,_,_,rfl⟩ := o.invoke_allocated v w u q he
  exact ⟨x,hx,rfl,rfl⟩

@[no_expose, export odp_lean_odometer_invoke]
def ffiOdometerInvoke (o v : Value) : EIO UInt64 Value :=
  EIO.adapt Error.code (match o with
    | .odometer meter => meter.invoke v
    | _ => throw .type)

/-- The FFI entry decodes to the same odometer initializer; retaining
    an alias to the returned handle does not run this initializer again. -/
theorem ffiOdometerInvoke_bound (o : PackedOdometer) (v : Value) :
    ffiOdometerInvoke (.odometer o) v = EIO.adapt Error.code (o.invoke v) := by
  unfold ffiOdometerInvoke
  rfl

/-- A successful exported invocation identifies the live odometer cell.
    Its initial slot is empty and its bound admission is uncapped. -/
theorem ffiOdometerInvoke_allocated (o : PackedOdometer) (v : Value) (w u : Void IO.RealWorld)
    (q : PackedQueryable) (he : ffiOdometerInvoke (.odometer o) v w = .ok (.queryable q) u) :
    ∃ x, ∃ checked : o.input.readMember v = .ok x,
      ∃ cell, Std.Mutex.new (BudgetSlot.initial ((),([] : List o.ChildMap))) w = .mk cell u ∧
        q = o.bindState x (PackedSpace.readMember_sound o.input v x checked).2
          (fun _ => .ok ()) (fun _ _ => some ()) cell := by
  rw [ffiOdometerInvoke_bound] at he
  exact o.invoke_allocated v w u q (eioAdapt_success _ _ _ _ _ he)

/-- A successful native odometer entry point retains the input and
    descriptors from the checked decoding, without exposing that input. -/
theorem ffiOdometerInvoke_stores (o v : Value) (w u : Void IO.RealWorld)
    (q : PackedQueryable) (he : ffiOdometerInvoke o v w = .ok (.queryable q) u) :
    ∃ meter, o = .odometer meter ∧ ∃ x, meter.input.readMember v = .ok x ∧
      ∃ hs : q.input = meter.input, q.Stores (hs.symm ▸ x) := by
  unfold ffiOdometerInvoke at he
  have hs := eioAdapt_success _ _ _ _ _ he
  cases o with
  | odometer meter => exact ⟨meter,rfl,meter.invoke_stores v w u q hs⟩
  | _ =>
    change (throw Error.type : EIO Error Value) w = _ at hs
    rw [eioThrow_apply] at hs
    contradiction

/-- The returned parameters are realized accounting, not a uniform
    privacy guarantee for the adaptively selected transcript. -/
@[no_expose, export odp_lean_odometer_privacy_loss]
def ffiOdometerPrivacyLoss (v d : Value) : EIO UInt64 Value := EIO.adapt Error.code (do
  let .queryable q := v | throw .type
  let some report := q.privacyLoss | throw .type
  let raw ← EIO.ofExcept (d.readDistance q.input.kind)
  let g ← report (cast q.input.kind.distance_eq.symm raw)
  return .realizedLoss g)

/-- Once the distance has been decoded, the exported report uses the
    same mutex as the bound handle. The ABI adds only result tagging and
    error-code conversion to the accounting action. -/
theorem PackedOdometer.ffiReport_bound (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (d : Value)
    (raw : o.input.kind.distance.denote) (hd : d.readDistance o.input.kind = .ok raw) :
    ffiOdometerPrivacyLoss (.queryable (o.bindState x hx prepare charge state)) d =
      EIO.adapt Error.code (do
        let g ← o.report state (cast o.input.kind.distance_eq.symm raw)
        return .realizedLoss g) := by
  unfold ffiOdometerPrivacyLoss
  change EIO.adapt Error.code (do
    let r ← EIO.ofExcept (d.readDistance o.input.kind)
    let g ← o.report state (cast o.input.kind.distance_eq.symm r)
    return Value.realizedLoss g) = _
  rw [hd]
  rfl

/-- The FFI tagging and error conversion are applied to the public
    calculation from a single native ledger snapshot. -/
theorem PackedOdometer.ffiReport_snapshot (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (d : Value)
    (raw : o.input.kind.distance.denote) (hd : d.readDistance o.input.kind = .ok raw)
    (covered : o.covers (cast o.input.kind.distance_eq.symm raw) = true) (w : Void IO.RealWorld) :
    ffiOdometerPrivacyLoss (.queryable (o.bindState x hx prepare charge state)) d w =
      match mutexSnapshot state (fun slot => slot.budget.2) w with
      | .mk maps u => EIO.ofExcept
        (((reportBudgetLedger maps (· (cast o.input.kind.distance_eq.symm raw))).map Value.realizedLoss).mapError Error.code) u := by
  rw [o.ffiReport_bound x hx prepare charge state d raw hd]
  unfold EIO.adapt
  rw [eioBind_apply,o.report_apply state _ covered w]
  cases mutexSnapshot state (fun slot => slot.budget.2) w with
  | mk maps u =>
    dsimp only
    cases reportBudgetLedger maps (· (cast o.input.kind.distance_eq.symm raw)) <;> rfl

/-- A filter may only restrict the odometer's configured radius. -/
@[no_expose] def PackedOdometer.filterDistance (o : PackedOdometer) (d : Value) :
    Except Error (Metric.Distance o.input.kind.M) := do
  let raw ← d.readDistance o.input.kind
  let dIn := cast o.input.kind.distance_eq.symm raw
  if !o.covers dIn then throw .invalidDistance
  return dIn

private def PackedOdometer.restrict (o : PackedOdometer)
    (d : Metric.Distance o.input.kind.M) : PackedOdometer :=
  {o with distance := some d}

/-- The state captured by a filter additionally limits reporting to its
    configured radius. The input space and the accounting type do not change. -/
@[no_expose] def PackedOdometer.bindFilterState (o : PackedOdometer)
    (d : Metric.Distance o.input.kind.M) (x : Domain.Carrier o.input.kind.D)
    (hx : Domain.member o.input.domain x) (charge : R → PrivacyGuarantee → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) : PackedQueryable :=
  (o.restrict d).bindState x hx (fun m => m d) charge state

/-- Routing a subsequent submission to the child uses the same slot,
    checked input and configured charge as `bindState`. The restriction
    changes only what can be reported, not which submit path runs. -/
theorem PackedOdometer.bindFilterState_submit (o : PackedOdometer)
    (d : Metric.Distance o.input.kind.M) (x : Domain.Carrier o.input.kind.D)
    (hx : Domain.member o.input.domain x) (charge : R → PrivacyGuarantee → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (p : PackedMeasurement) :
    (o.bindFilterState d x hx charge state).submit p = (o.bindState x hx (· d) charge state).submit p := by
  unfold PackedQueryable.submit PackedOdometer.bindFilterState PackedOdometer.bindState
    PackedOdometer.reserve PackedOdometer.restrict
  rfl

/-- An exported filter report uses its restricted public radius and
    reads the exact cell captured by the filter handle. -/
theorem PackedOdometer.ffiFilterReport_snapshot (o : PackedOdometer)
    (radius : Metric.Distance o.input.kind.M) (x : Domain.Carrier o.input.kind.D)
    (hx : Domain.member o.input.domain x) (charge : R → PrivacyGuarantee → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (d : Value)
    (raw : o.input.kind.distance.denote) (hd : d.readDistance o.input.kind = .ok raw)
    (covered : o.input.covers (cast o.input.kind.distance_eq.symm raw) radius = true)
    (w : Void IO.RealWorld) :
    ffiOdometerPrivacyLoss (.queryable (o.bindFilterState radius x hx charge state)) d w =
      match mutexSnapshot state (fun slot => slot.budget.2) w with
      | .mk maps u => EIO.ofExcept
        (((reportBudgetLedger maps (· (cast o.input.kind.distance_eq.symm raw))).map Value.realizedLoss).mapError Error.code) u := by
  exact (o.restrict radius).ffiReport_snapshot x hx (· radius) charge state d raw hd covered w

/-- Attach a certified cap to an odometer's admission transition.
    The queryable still owns and reports its actual accepted map history. -/
@[no_expose] def packOdometerFilter (o : PackedOdometer)
    (dIn : Metric.Distance o.input.kind.M) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee) : PackedMeasurement :=
  packQueryable o.input privacy (fun x hx =>
    (o.restrict dIn).spawn x hx initial (fun m => m dIn) charge)

theorem packOdometerFilter_inputSpace (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee) :
    (packOdometerFilter o d initial charge privacy).inputSpace = o.input := by
  cases o
  cases ‹PackedSpace›
  rfl

theorem packOdometerFilter_map (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee)
    (key : (packOdometerFilter o d initial charge privacy).input = o.input.kind)
    (e : Metric.Distance o.input.kind.M) :
    (key ▸ (packOdometerFilter o d initial charge privacy).value : o.input.kind.Meas Value).map e =
      match privacy e with | some g => .ok g | none => .error .invalidDistance := by
  unfold packOdometerFilter packQueryable at *
  change (match privacy e with | some g => Except.ok g | none => Except.error Error.invalidDistance) = _
  rfl

/-- The initializer allocates a fresh slot without advancing the shared
    cursor (which need not be empty inside a product release). -/
theorem packOdometerFilter_eval_allocated (o : PackedOdometer)
    (dIn : Metric.Distance o.input.kind.M) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee)
    (x : Domain.Carrier o.input.kind.D) (valid : Domain.member o.input.domain x)
    (h : IO.FS.Handle) (c : Compact.Cursor) (v : Void IO.RealWorld) :
    ∃ hk : (packOdometerFilter o dIn initial charge privacy).input = o.input.kind,
      (show o.input.kind.Meas Value from hk ▸ (packOdometerFilter o dIn initial charge privacy).value).eval x h c v =
        (match Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap))) v with
        | .mk state u => .ok (.queryable (o.bindFilterState dIn x valid charge state),c) u) := by
  refine ⟨by unfold packOdometerFilter; rfl,?_⟩
  have hx : o.input.kind.accepts o.input.domain x = true :=
    @decide_eq_true _ (o.input.kind.domain.spec.memberDecidable o.input.domain x) valid
  dsimp only [packOdometerFilter,packQueryable]
  rw [dite_eq_left hx,eioBind_apply]
  unfold PackedOdometer.spawn
  rw [eioBind_apply]
  simp only [liftM,baseIOLift_apply]
  cases hnew : Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap))) v
  simp only [eioPure_apply]
  unfold PackedOdometer.bindFilterState
  exact congrArg (fun out => EST.Out.ok (Value.queryable
    ((o.restrict dIn).bindState x valid (fun m => m dIn) charge out.val),c) out.state) hnew

/-- Forward initialization equation for a checked filter. A successful
    source opening is sufficient; the initializer consumes no bytes. -/
theorem packOdometerFilter_runRelease (o : PackedOdometer)
    (dIn : Metric.Distance o.input.kind.M) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee)
    (x : Domain.Carrier o.input.kind.D) (valid : Domain.member o.input.domain x)
    (w v : Void IO.RealWorld) (h : IO.FS.Handle) (opened : Entropy.openSource w = .ok h v) :
    ∃ hk : (packOdometerFilter o dIn initial charge privacy).input = o.input.kind,
      runRelease ((show o.input.kind.Meas Value from hk ▸ (packOdometerFilter o dIn initial charge privacy).value).eval x) w =
        (match Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap))) v with
        | .mk state u => .ok (.queryable (o.bindFilterState dIn x valid charge state)) u) := by
  obtain ⟨key,he⟩ := packOdometerFilter_eval_allocated o dIn initial charge privacy x valid h (Compact.cursor []) v
  refine ⟨key,?_⟩
  rw [runRelease_open _ _ _ _ opened,he]

/-- Filter construction preserves the checked input, its public space,
    and the unused entropy cursor. -/
theorem packOdometerFilter_eval_stores (o : PackedOdometer)
    (dIn : Metric.Distance o.input.kind.M) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee) :
    ∃ hk : (packOdometerFilter o dIn initial charge privacy).input = o.input.kind,
      ∀ (x : Domain.Carrier o.input.kind.D) (h : IO.FS.Handle) (cursor next : Compact.Cursor)
        (w u : Void IO.RealWorld) (q : PackedQueryable),
        (show o.input.kind.Meas Value from hk ▸ (packOdometerFilter o dIn initial charge privacy).value).eval x h cursor w =
          .ok (.queryable q,next) u →
        next = cursor ∧ ∃ hs : q.input = o.input, q.Stores (hs.symm ▸ x) := by
  refine ⟨by unfold packOdometerFilter; rfl,?_⟩
  intro x h cursor next w u q he
  obtain ⟨hc,_,hs⟩ := packQueryable_eval o.input privacy _ x h cursor next w u q he
  exact ⟨hc,(o.restrict dIn).spawn_stores _ _ _ _ _ _ _ _ hs⟩

/-- Submitting a built-in filter to a parent allocates a new child on the
    parent's exact stored input after the parent's reservation. The returned
    child closes over that allocation, not the parent's state. The allocation
    primitive's freshness is a runtime contract, not an equality of pointers
    established by Lean. -/
theorem PackedQueryable.submit_odometerFilter (parent : PackedQueryable) (o : PackedOdometer)
    (hd : parent.input.kind.domain ≠ .host) (hm : parent.input.kind.metric ≠ .host)
    (dIn : Metric.Distance o.input.kind.M) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee)
    (x : Domain.Carrier parent.input.kind.D) (hx : parent.Stores x)
    (w u : Void IO.RealWorld) (child : PackedQueryable)
    (he : parent.submit (packOdometerFilter o dIn initial charge privacy) w = .ok (.queryable child) u) :
    ∃ space : parent.input = o.input,
      ∃ (valid : Domain.member o.input.domain (space ▸ x)), ∃ state s t,
        Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap))) s = .mk state t ∧
        child = o.bindFilterState dIn (space ▸ x) valid charge state := by
  have hk := parent.submit_key (packOdometerFilter o dIn initial charge privacy) w u (.queryable child) he
  obtain ⟨hcheck,_,s,t,_,hr,_⟩ := parent.submit_success _ hk w u (.queryable child) he
  have space : parent.input = o.input := by
    rcases parent with ⟨⟨pk,pd,pm,pc⟩,_,_,_,_⟩
    rcases o with ⟨⟨ok,od,om,oc⟩,_⟩
    change ok = pk at hk
    cases hk
    obtain ⟨hD,hM⟩ := pk.checkDescriptors_sound hd hm od pd om pm hcheck
    cases hD
    cases hM
    rfl
  obtain ⟨h,v,c,_,hc⟩ := runRelease_success _ s _ t hr
  have hroute : (show o.input.kind.Meas Value from (packOdometerFilter o dIn initial charge privacy).value).eval
      (space ▸ x) h ⟨ByteArray.empty,0,Nat.zero_le _⟩ v = .ok (.queryable child,c) t := by
    change parent.data = x at hx
    subst x
    cases parent
    cases o
    cases space
    exact hc
  obtain ⟨_,hx',hs⟩ := packQueryable_eval o.input privacy _ _ h _ c v t child hroute
  obtain ⟨state,hnew,hq⟩ := (o.restrict dIn).spawn_allocated
    _ hx' initial (fun m => m dIn) charge v t child hs
  exact ⟨space,hx',state,v,t,hnew,hq⟩

/-- The actual call on an odometer-backed handle uses the bound state
    and the submitted map, including when rejection or release fails. -/
theorem PackedOdometer.submit_apply (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (p : PackedMeasurement)
    (hk : p.input = o.input.kind) (w : Void IO.RealWorld) :
    let m : o.input.kind.Meas Value := hk ▸ p.value
    (o.bindState x hx prepare charge state).submit p w =
      match o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric with
      | .error e => .error e w
      | .ok () => match o.reserve prepare charge state m.map w with
        | .error e s => .error e s
        | .ok none s => .error .failedFunction s
        | .ok (some finish) s => match runRelease (m.eval x) s with
          | .ok a t => match finish t with | .mk _ u => .ok a u
          | .error e t => match finish t with | .mk _ u => .error e u :=
  (o.bindState x hx prepare charge state).submit_apply p hk w

/-- For an odometer-backed parent the successful submission uses that
    handle's exact state and the submitted child's checked map. This is
    the reservation observation used by `PackedOdometer.reserve_replay`. -/
theorem PackedOdometer.submit_reserved (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (p : PackedMeasurement)
    (w u : Void IO.RealWorld) (a : Value)
    (he : (o.bindState x hx prepare charge state).submit p w = .ok a u) :
    ∃ hk : p.input = o.input.kind,
      let m : o.input.kind.Meas Value := hk ▸ p.value
      ∃ finish s t, o.reserve prepare charge state m.map w = .ok (some finish) s ∧
        runRelease (m.eval x) s = .ok a t ∧ finish t = .mk () u := by
  have hk : p.input = o.input.kind := PackedQueryable.submit_key _ p w u a he
  obtain ⟨_,hs⟩ := PackedQueryable.submit_success _ p hk w u a he
  exact ⟨hk,hs⟩

/-- Fixed total approximate DP or zCDP cap. Admission spends actual certified cost. -/
@[no_expose, export odp_lean_make_scalar_privacy_filter]
def ffiMakeScalarPrivacyFilter (v d : Value) (bits deltaBits : UInt64)
    (concentrated : UInt8) : Except UInt64 PackedMeasurement := (do
  let .odometer o := v | throw .type
  let dIn ← o.filterDistance d
  let s := o.input
  let some budget := decodeFloat (Float.ofBits bits) | throw .invalidDistance
  let some delta := decodeFloat (Float.ofBits deltaBits) | throw .invalidDistance
  if 0 ≤ budget ∧ 0 ≤ delta ∧ delta < 1 then
    let covers := fun e => s.covers e dIn
    let cost := if concentrated != 0 then PrivacyGuarantee.approxZCDPScalarCost else PrivacyGuarantee.approxDPCost
    let report := if concentrated != 0 then approxZCDPBudgetMap covers (budget,delta)
      else approxDPBudgetMap covers (budget,delta)
    return packOdometerFilter o dIn (budget,1)
      (fun r g => (cost g).bind (scalarMassCharge (1-delta) r)) report
  else throw .invalidDistance : Except Error PackedMeasurement).mapError Error.code

/-- Native exact-RDP filter. Keep grid validation, admission and the
    declared-cap privacy map in the same verified accounting module. -/
@[no_expose, export odp_lean_make_exact_rdp_filter]
def ffiMakeExactRDPFilter (v d grid bounds : Value) (deltaBits : UInt64) :
    Except UInt64 PackedMeasurement := (do
  let .odometer o := v | throw .type
  let dIn ← o.filterDistance d
  let s := o.input
  let xs ← grid.read .f64Array
  let ys ← bounds.read .f64Array
  let orders := xs.data.map Numerics.ofFloat
  let some rs := ys.data.toList.mapM decodeFloat | throw .invalidDistance
  let values := rs.toArray
  if h : values.size = orders.size then
    let caps : Vector Rat orders.size := ⟨values,h⟩
    let some delta := decodeFloat (Float.ofBits deltaBits) | throw .invalidDistance
    let some initial := exactRDPInitial orders caps delta | throw .invalidDistance
    let covers := fun e => s.covers e dIn
    return packOdometerFilter o dIn initial (fun state g => state.addRDPWithin g caps delta)
      (fun e => exactRDPFilterMap orders caps covers e delta)
  else throw .invalidDistance : Except Error PackedMeasurement).mapError Error.code

/-- A foreign leaf shares the executable measurement and composition
    of a native leaf, without consuming the native entropy cursor. -/
private def makeExtrinsicMeasurement (input : PackedSpace) (eval : ForeignIOCallback)
    (map : ForeignCallback) (interactive : Bool) : PackedMeasurement :=
  PackedMeasurement.withoutSamplerCertificate input.kind {
    inputDomain := input.domain, inputMetric := input.metric,
    inputCompatible := input.compatible,
    eval := fun x _ c => do
      let v ← IO.toEIO (fun _ => Error.callback) (eval (.mk input.kind.code (cast input.kind.carrier_eq x)))
      let some y := v | throw .callback
      if interactive != (y.as .hostQueryable).isSome then throw .type
      return (y,c),
    map := fun d => do
      let x : Value := .mk input.kind.distance (cast input.kind.distance_eq d)
      if !x.validDistance input.kind.metric then throw .invalidDistance
      let some v := map x | throw .callback
      let g : PrivacyGuarantee ← v.read .guarantee
      return if interactive then g.exactAccounting else g
    } interactive

@[no_expose, export odp_lean_make_extrinsic_measurement]
def ffiMakeExtrinsicMeasurement (input : PackedSpace) (eval : ForeignIOCallback)
    (map : ForeignCallback) : PackedMeasurement :=
  makeExtrinsicMeasurement input eval map false

/-- The supplied map must cover the whole adaptive transcript. Native
    accounting retains only zero-slack certificates from a foreign
    interactive map, since positive slack needs a stronger protocol
    witness. No claim about the foreign transition is proved here. -/
@[no_expose, export odp_lean_make_extrinsic_queryable_measurement]
def ffiMakeExtrinsicQueryableMeasurement (input : PackedSpace) (eval : ForeignIOCallback)
    (map : ForeignCallback) : PackedMeasurement :=
  makeExtrinsicMeasurement input eval map true

/-- The host continuation consumes no bytes through the release cursor.
    Its external effects are not assumed to preserve an entropy session. -/
def hostPostprocessStep (f : ForeignIOCallback) (a : Value) : Release Value := fun _ c => do
  let b ← IO.toEIO (fun _ => Error.callback) (f a)
  let some b := b | throw .callback
  return (b,c)

theorem hostPostprocessStep_apply (f : ForeignIOCallback) (a : Value) (h : IO.FS.Handle)
    (c : Compact.Cursor) (w : Void IO.RealWorld) :
    hostPostprocessStep f a h c w = (match f a w with
      | .ok (some b) u => .ok (b,c) u
      | .ok none u | .error _ u => .error .callback u) := by
  simp only [hostPostprocessStep,eioBind_apply,ioAdapt_apply]
  cases hf : f a w with
  | error e u => rfl
  | ok b u => cases b <;> rfl

theorem hostPostprocessStep_pure (finish : Value → Value) (a : Value) :
    Release.Refines (hostPostprocessStep (fun v => pure (some (finish v))) a)
      (Compact.Sampler.pure (finish a)) := by
  have eq : hostPostprocessStep (fun v => pure (some (finish v))) a =
      (pure (finish a) : Release Value) := by
    funext h c w
    rw [hostPostprocessStep_apply,releasePure_apply]
    rfl
  rw [eq]
  exact Release.Refines.pure _

/-- Running a terminal callback starts at the parent's actual return
    world, not at the input world of the release. -/
theorem runRelease_hostPostprocess (r : Release Value) (f : ForeignIOCallback) (w : Void IO.RealWorld) :
    runRelease (r >>= hostPostprocessStep f) w = (match runRelease r w with
      | .error e u => .error e u
      | .ok a u => match f a u with
        | .ok (some b) v => .ok b v
        | .ok none v | .error _ v => .error .callback v) := by
  cases opened : Entropy.openSource w with
  | error e u => simp [runRelease,eioBind_apply,ioAdapt_apply,opened]
  | ok h u =>
    rw [runRelease_open _ _ _ _ opened,runRelease_open _ _ _ _ opened,releaseBind_apply]
    cases result : r h (Compact.cursor []) u with
    | error e v => rfl
    | ok pair v =>
      obtain ⟨a,c⟩ := pair
      simp only [hostPostprocessStep_apply]
      cases f a v with
      | error e z => rfl
      | ok b z => cases b <;> rfl

/-- The same executable postprocessing is used with or without a
    sampler witness. The callback runs inside the parent's session. -/
@[no_expose] def PackedMeasurement.hostPostprocessValue (p : PackedMeasurement)
    (f : ForeignIOCallback) : p.input.Meas Value where
  inputDomain := p.value.inputDomain
  inputMetric := p.value.inputMetric
  inputCompatible := p.value.inputCompatible
  map := p.value.map
  eval := fun x => p.value.eval x >>= hostPostprocessStep f

/-- A callback checked against a pure continuation can be composed inside
    a certified sampler; terminal agreement only at the outer ABI does
    not suffice. -/
theorem PackedMeasurement.hostPostprocessValue_refines (p : PackedMeasurement) (f : ForeignIOCallback)
    {m : p.input.VerifiedMeas Value} (parent : p.input.MeasurementRefines p.value m)
    (finish : Value → Value)
    (callback : ∀ a, Release.Refines (hostPostprocessStep f a) (Compact.Sampler.pure (finish a))) :
    p.input.MeasurementRefines (p.hostPostprocessValue f) (m.postprocess finish) :=
  ⟨parent.domain,parent.metric,parent.map,fun x => (parent.eval x).bind callback⟩

/-- Internal checked host postprocessing. It adds no new executable
    check or provenance bit; a caller must supply the live-session
    refinement of the callback. The foreign ABI does not supply it. -/
@[no_expose] def PackedMeasurement.postprocessVerifiedCallback (p : PackedMeasurement)
    (f : ForeignIOCallback) (finish : Value → Value)
    (parent : ∃ m, p.input.MeasurementRefines p.value m)
    (callback : ∀ a, Release.Refines (hostPostprocessStep f a) (Compact.Sampler.pure (finish a))) :
    PackedMeasurement :=
  .ofVerifiedSampler p.input (p.hostPostprocessValue f) (by
    obtain ⟨m,hm⟩ := parent
    exact ⟨m.postprocess finish,p.hostPostprocessValue_refines f hm finish callback⟩)

/-- Materialize deterministic host postprocessing inside the release
    effect. Higher-order mechanisms must see the postprocessed value on
    every invocation; no extra privacy cost is charged. -/
@[no_expose, export odp_lean_measure_postprocess]
def ffiMeasurementPostprocess (p : PackedMeasurement) (f : ForeignIOCallback) :
    Except UInt64 PackedMeasurement := ((do
  if p.interactive then throw Error.type
  return PackedMeasurement.withoutSamplerCertificate p.input (p.hostPostprocessValue f) false) :
    Except Error PackedMeasurement).mapError Error.code

/-- Certified packing does not change the foreign builder's executable
    result. This equality also covers unsuccessful invocations and maps. -/
theorem PackedMeasurement.postprocessVerifiedCallback_execution (p r : PackedMeasurement)
    (f : ForeignIOCallback) (made : ffiMeasurementPostprocess p f = .ok r)
    (finish : Value → Value) (parent : ∃ m, p.input.MeasurementRefines p.value m)
    (callback : ∀ a, Release.Refines (hostPostprocessStep f a) (Compact.Sampler.pure (finish a))) :
    let s := p.postprocessVerifiedCallback f finish parent callback
    r.invoke = s.invoke ∧ r.map = s.map := by
  unfold ffiMeasurementPostprocess at made
  cases hi : p.interactive <;> simp [hi,Bind.bind,Except.bind,throw,Pure.pure,Except.pure,Except.mapError] at made
  subst r
  unfold postprocessVerifiedCallback ofVerifiedSampler withoutSamplerCertificate
    PackedMeasurement.invoke PackedMeasurement.map PackedMeasurement.inputSpace
  constructor
  · funext v
    dsimp only
    split <;> rename_i h <;> simp only [h]
  · rfl

/-- Built-in descriptors also keep the existing fast-path certificate. -/
theorem PackedMeasurement.postprocessVerifiedCallback_certified (p : PackedMeasurement)
    (f : ForeignIOCallback) (finish : Value → Value)
    (parent : ∃ m, p.input.MeasurementRefines p.value m)
    (callback : ∀ a, Release.Refines (hostPostprocessStep f a) (Compact.Sampler.pure (finish a)))
    (builtin : p.input.Builtin) : (p.postprocessVerifiedCallback f finish parent callback).certified :=
  builtin

theorem extrinsicMeasurement_not_certified (s : PackedSpace) (f : ForeignIOCallback) (g : ForeignCallback) :
    ¬ (ffiMakeExtrinsicMeasurement s f g).certified := id

theorem PackedMeasurement.interactive_not_certified (p : PackedMeasurement) (h : p.interactive = true) :
    ¬ p.certified := fun hp => Bool.noConfusion (h.symm.trans (p.sound hp).2.1)

theorem ffiMeasurementPostprocess_not_certified (p r : PackedMeasurement) (f : ForeignIOCallback)
    (h : ffiMeasurementPostprocess p f = .ok r) : ¬ r.certified := by
  unfold ffiMeasurementPostprocess at h
  cases hi : p.interactive <;> simp [hi,Bind.bind,Except.bind,throw,Pure.pure,Except.pure,Except.mapError] at h
  subst r
  exact id

/-- A host postprocessor is usable inside certified release composition
    only if its own continuation refines a pure sampler on the live
    entropy session. A deterministic answer alone does not imply this
    framing property. This premise is not asserted by the ABI. -/
theorem ffiMeasurementPostprocess_refines (p r : PackedMeasurement) (f : ForeignIOCallback)
    (made : ffiMeasurementPostprocess p f = .ok r)
    (m : p.input.VerifiedMeas Value) (parent : p.input.MeasurementRefines p.value m)
    (finish : Value → Value)
    (callback : ∀ a, Release.Refines (hostPostprocessStep f a) (Compact.Sampler.pure (finish a))) :
    ∃ n : r.input.VerifiedMeas Value, r.input.MeasurementRefines r.value n := by
  unfold ffiMeasurementPostprocess at made
  cases hi : p.interactive <;> simp [hi,Bind.bind,Except.bind,throw,Pure.pure,Except.pure,Except.mapError] at made
  subst r
  exact ⟨m.postprocess finish,p.hostPostprocessValue_refines f parent finish callback⟩

@[export odp_lean_then_measurement]
def ffiThenMeasurement (p : Packed) (q : PackedMeasurement) :
    Except UInt64 PackedMeasurement := (p.thenMeasurement q).mapError Error.code

/-- Interpret the shared sampling continuation using the existing buffered
    cursor. The child runs exactly once, on the sampled carrier, and receives
    the unused randomness. Entropy and child errors propagate unchanged. -/
private def poissonSampleThen (sample : Compact.Sampler (List A))
    (k : List A → Release B) : Release B := samplerRelease sample >>= k

/-- The native sampling continuation is sequential composition of the
    certified buffered driver and the child's release. -/
private theorem poissonSampleThen_refines (sample : Compact.Sampler (List A))
    (k : List A → Release B) (q : List A → Compact.Sampler B)
    (hk : ∀ xs, Release.Refines (k xs) (q xs)) :
    Release.Refines (poissonSampleThen sample k) (sample.bind q) :=
  (samplerRelease_refines sample).bind hk

/-- The executable counterpart of makePoissonExact. The child may itself
    be composed or trusted; its privacy contract is not established here. -/
private def poissonRuntime [Domain D] [MetricSpace D SymmetricDistance]
    (m : Measurement D SymmetricDistance Value (Except Error) Release)
    (size : Option Nat) (unpack : Domain.Carrier D → List A)
    (pack : List A → Domain.Carrier D) (rate : Rat) :
    Except Error (Measurement D SymmetricDistance Value (Except Error) Release) := do
  if size.isSome then throw .domainMismatch
  if hr : 0 ≤ rate ∧ rate ≤ 1 then
    let zero ← m.map (0 : Nat)
    if !zero.forward.zeroBound then throw .invalidDistance
    let num := rate.num.toNat
    let den := rate.den
    let unit ← if num = den ∨ num = 0 then pure zero else m.map (1 : Nat)
    return m.poissonUnchecked unpack pack num den rate.den_pos
      (poissonRate_le rate hr.1 hr.2) unit.forward poissonSampleThen
  else throw .invalidDistance

/-- The native map uses the same constructor and exact rational rate as
    its pure interpretation, conditional on agreement of the child maps.
    The sequential buffered execution contract is separate. -/
private theorem poissonRuntime_map [Domain D] [MetricSpace D SymmetricDistance]
    (m : Measurement D SymmetricDistance Value (Except Error) Release)
    (g : Measurement D SymmetricDistance B Id Compact.Sampler)
    (hzeroMap : m.map (0 : Nat) = .ok (g.map (0 : Nat)))
    (size : Option Nat) (hsize : size = none)
    (unpack : Domain.Carrier D → List A) (pack : List A → Domain.Carrier D)
    (rate : Rat) (hr : 0 ≤ rate ∧ rate ≤ 1)
    (hzero : (g.map (0 : Nat)).forward.zeroBound = true) (n : Nat)
    (hfull : rate.num.toNat = rate.den → m.map n = .ok (g.map n))
    (hunit : rate.num.toNat ≠ rate.den → rate.num.toNat ≠ 0 →
      m.map (1 : Nat) = .ok (g.map (1 : Nat))) :
    (do
      let out ← poissonRuntime m size unpack pack rate
      out.map n) =
      .ok ((g.poissonUnchecked unpack pack rate.num.toNat rate.den rate.den_pos
        (poissonRate_le rate hr.1 hr.2) (g.map (1 : Nat)).forward
        (fun s k => s.bind k)).map n) := by
  by_cases hf : rate.num.toNat = rate.den
  · simp_all [poissonRuntime,Measurement.poissonUnchecked,Bind.bind,Pure.pure,Except.bind,Except.pure]
  · by_cases hz : rate.num.toNat = 0
    · simp_all [poissonRuntime,Measurement.poissonUnchecked,Measurement.poissonZeroUnchecked,
        Bind.bind,Pure.pure,Except.bind,Except.pure,Ne.symm (Nat.ne_of_gt rate.den_pos)]
      have hnum : rate.num.toNat = 0 := by simpa using hz
      have hne : rate.num.toNat ≠ rate.den := by
        rw [hnum]
        exact Ne.symm (Nat.ne_of_gt rate.den_pos)
      simp only [hne,ite_false]
    · simp_all [poissonRuntime,Measurement.poissonUnchecked,Measurement.poissonInteriorUnchecked,
        Bind.bind,Pure.pure,Except.bind,Except.pure]
      simp only [not_le.mpr hz,ite_false]

/-- On successful native construction, release execution refines the same
    typed constructor, provided the child's release has that correspondence. -/
private theorem poissonRuntime_eval_refines [Domain D] [MetricSpace D SymmetricDistance]
    (m : Measurement D SymmetricDistance Value (Except Error) Release)
    (g : Measurement D SymmetricDistance Value Id Compact.Sampler)
    (size : Option Nat) (hsize : size = none)
    (unpack : Domain.Carrier D → List A) (pack : List A → Domain.Carrier D)
    (rate : Rat) (hr : 0 ≤ rate ∧ rate ≤ 1)
    (out : Measurement D SymmetricDistance Value (Except Error) Release)
    (h : poissonRuntime m size unpack pack rate = .ok out)
    (hg : ∀ x, Release.Refines (m.eval x) (g.eval x))
    (x : Domain.Carrier D) :
    Release.Refines (out.eval x)
      ((g.poissonUnchecked unpack pack rate.num.toNat rate.den rate.den_pos
        (poissonRate_le rate hr.1 hr.2) (g.map (1 : Nat)).forward
        (fun s k => s.bind k)).eval x) := by
  cases hzero : m.map (0 : Nat) with
  | error e =>
    simp [poissonRuntime,hsize,hr,hzero,Bind.bind,Except.bind] at h
  | ok zero =>
    by_cases hzcert : zero.forward.zeroBound = true
    · by_cases hf : rate.num.toNat = rate.den
      · simp_all [poissonRuntime,Measurement.poissonUnchecked,Bind.bind,Pure.pure,Except.bind,Except.pure]
      · by_cases hz : rate.num.toNat = 0
        · simp only [Measurement.poissonUnchecked,hz,Ne.symm (Nat.ne_of_gt rate.den_pos),
            ite_false,ite_true,Measurement.poissonZeroUnchecked]
          simp [poissonRuntime,hsize,hr,hzero,hzcert,Bind.bind,Pure.pure,Except.bind,
            Except.pure,hz,Ne.symm (Nat.ne_of_gt rate.den_pos),
            Measurement.poissonUnchecked,Measurement.poissonZeroUnchecked] at h
          subst out
          exact hg (pack [])
        · cases hu : m.map (1 : Nat) with
          | error e =>
            simp_all [poissonRuntime,Bind.bind,Except.bind]
          | ok unit =>
            simp only [Measurement.poissonUnchecked,hf,hz,ite_false,
              Measurement.poissonInteriorUnchecked]
            simp [poissonRuntime,hsize,hr,hzero,hzcert,Bind.bind,Pure.pure,Except.bind,
              Except.pure,hf,hz,hu,Measurement.poissonUnchecked,
              Measurement.poissonInteriorUnchecked] at h
            subst out
            exact poissonSampleThen_refines _ _ _ (fun ys => hg (pack ys))
    · have hzfalse : zero.forward.zeroBound = false := Bool.eq_false_of_not_eq_true hzcert
      simp [poissonRuntime,hsize,hr,hzero,hzfalse,Bind.bind,Pure.pure,Except.bind,Except.pure] at h

private theorem poissonRuntime_shape [Domain D] [MetricSpace D SymmetricDistance]
    {m out : Measurement D SymmetricDistance Value (Except Error) Release}
    {size : Option Nat} {unpack : Domain.Carrier D → List A} {pack : List A → Domain.Carrier D}
    {rate : Rat} (he : poissonRuntime m size unpack pack rate = .ok out) :
    size = none ∧ (0 ≤ rate ∧ rate ≤ 1) ∧
      (∃ zero, m.map (0 : Nat) = .ok zero ∧ zero.forward.zeroBound = true) ∧
      out.inputDomain = m.inputDomain ∧ out.inputMetric = m.inputMetric := by
  cases size with
  | some n => simp [poissonRuntime,Bind.bind,Except.bind,throw] at he
  | none =>
    by_cases hr : 0 ≤ rate ∧ rate ≤ 1
    · cases hz : m.map (0 : Nat) with
      | error e => simp [poissonRuntime,hr,hz,Bind.bind,Except.bind] at he
      | ok zero =>
        cases hc : zero.forward.zeroBound with
        | false => simp [poissonRuntime,hr,hz,hc,Bind.bind,Except.bind] at he
        | true =>
          refine ⟨rfl,hr,⟨zero,rfl,hc⟩,?_⟩
          have shape (u) :
              (m.poissonUnchecked unpack pack rate.num.toNat rate.den rate.den_pos
                (poissonRate_le rate hr.1 hr.2) u poissonSampleThen).inputDomain = m.inputDomain ∧
              (m.poissonUnchecked unpack pack rate.num.toNat rate.den rate.den_pos
                (poissonRate_le rate hr.1 hr.2) u poissonSampleThen).inputMetric = m.inputMetric := by
            unfold Measurement.poissonUnchecked
            split
            · exact ⟨rfl,rfl⟩
            · split <;> exact ⟨rfl,rfl⟩
          simp only [poissonRuntime,Option.isSome_none,Bool.false_eq_true,ite_false,dite_eq_left hr,
            hz,hc,Bool.not_true,Bind.bind,Except.bind,Pure.pure,Except.pure] at he
          split at he
          · cases he; exact shape _
          · cases h1 : m.map (1 : Nat) with
            | error e => simp [h1] at he
            | ok unit =>
              simp only [h1] at he
              cases he
              exact shape _
    · simp [poissonRuntime,hr,throw] at he

private theorem poissonRuntime_certifies [Domain D] [MetricSpace D SymmetricDistance]
    {m out : Measurement D SymmetricDistance Value (Except Error) Release}
    {g : VerifiedMeasurement D SymmetricDistance Value} (hg : MeasurementRefines m g)
    (size : D → Option Nat) (unpack : Domain.Carrier D → List A) (pack : List A → Domain.Carrier D)
    (rate : Rat) (he : poissonRuntime m (size m.inputDomain) unpack pack rate = .ok out)
    (typed : ∀ (_ : size g.inputDomain = none) (hr : 0 ≤ rate ∧ rate ≤ 1)
      (_ : (g.map (0 : Nat)).forward.zeroBound = true),
      ∃ t : VerifiedMeasurement D SymmetricDistance Value,
        t.toMeasurement = g.toMeasurement.poissonUnchecked unpack pack rate.num.toNat rate.den
          rate.den_pos (poissonRate_le rate hr.1 hr.2) (g.map (1 : Nat)).forward (fun s k => s.bind k)) :
    ∃ t, MeasurementRefines out t := by
  obtain ⟨hs,hr,⟨zero,hz,hz'⟩,hd,hm⟩ := poissonRuntime_shape he
  have hz'' : (g.map (0 : Nat)).forward.zeroBound = true := by
    rw [hg.map (0 : Nat)] at hz
    cases hz
    exact hz'
  obtain ⟨t,ht⟩ := typed (hg.domain ▸ hs) hr hz''
  have desc : t.inputDomain = g.inputDomain ∧ t.inputMetric = g.inputMetric := by
    rw [ht]
    unfold Measurement.poissonUnchecked
    split
    · exact ⟨rfl,rfl⟩
    · split <;> exact ⟨rfl,rfl⟩
  refine ⟨t,hd.trans (hg.domain.trans desc.1.symm),hm.trans (hg.metric.trans desc.2.symm),?_,?_⟩
  · intro d
    have map := poissonRuntime_map m g.toMeasurement (hg.map (0 : Nat)) _ hs unpack pack rate hr hz'' d
      (fun _ => hg.map d) (fun _ _ => hg.map (1 : Nat))
    rw [he,← ht] at map
    exact map
  · intro x
    have ev := poissonRuntime_eval_refines m g.toMeasurement _ hs unpack pack rate hr out he hg.eval x
    rw [← ht] at ev
    exact ev

private def PackedMeasurement.poisson (p : PackedMeasurement) (rate : Rat) :
    Except Error {r : PackedMeasurement // r.certified ↔ p.certified} :=
  match p with
  | ⟨⟨.natList,.symmetric⟩,m,_,_,sound⟩ =>
    match he : poissonRuntime m m.inputDomain.size id id rate with
    | .error e => throw e
    | .ok r => return ⟨replaceSamplerAt ⟨.natList,.symmetric⟩ (fun h => ⟨(sound h).1,(sound h).2.2⟩) r (fun t ht =>
      poissonRuntime_certifies ht (·.size) id id rate he (fun hs hr hz =>
        ⟨_,makePoissonExact_toMeasurement t hs _ _ _ (poissonRate_le rate hr.1 hr.2) hz⟩)),Iff.rfl⟩
  | ⟨⟨.intList,.symmetric⟩,m,_,_,sound⟩ =>
    match he : poissonRuntime m m.inputDomain.size id id rate with
    | .error e => throw e
    | .ok r => return ⟨replaceSamplerAt ⟨.intList,.symmetric⟩ (fun h => ⟨(sound h).1,(sound h).2.2⟩) r (fun t ht =>
      poissonRuntime_certifies ht (·.size) id id rate he (fun hs hr hz =>
        ⟨_,makePoissonExact_toMeasurement t hs _ _ _ (poissonRate_le rate hr.1 hr.2) hz⟩)),Iff.rfl⟩
  | ⟨⟨.f32List,.symmetric⟩,m,_,_,sound⟩ =>
    match he : poissonRuntime m m.inputDomain.size id id rate with
    | .error e => throw e
    | .ok r => return ⟨replaceSamplerAt ⟨.f32List,.symmetric⟩ (fun h => ⟨(sound h).1,(sound h).2.2⟩) r (fun t ht =>
      poissonRuntime_certifies ht (·.size) id id rate he (fun hs hr hz =>
        ⟨_,makePoissonExact_toMeasurement t hs _ _ _ (poissonRate_le rate hr.1 hr.2) hz⟩)),Iff.rfl⟩
  | ⟨⟨.f64Array,.symmetric⟩,m,_,_,sound⟩ =>
    match he : poissonRuntime m m.inputDomain.size (fun xs => xs.data.toList) packFloatPopulation rate with
    | .error e => throw e
    | .ok r => return ⟨replaceSamplerAt ⟨.f64Array,.symmetric⟩ (fun h => ⟨(sound h).1,(sound h).2.2⟩) r (fun t ht =>
      poissonRuntime_certifies ht (·.size) (fun xs => xs.data.toList) packFloatPopulation rate he (fun hs hr hz =>
        ⟨_,makePoissonFloatArrayExact_toMeasurement t hs _ _ _ (poissonRate_le rate hr.1 hr.2) hz⟩)),Iff.rfl⟩
  | _ => throw .type

@[no_expose, export odp_lean_make_poisson]
def ffiMakePoisson (p : PackedMeasurement) (bits : UInt64) : Except UInt64 PackedMeasurement := (do
  if p.interactive then throw .type
  let some rate := Model.toRat? (Numerics.ofFloat (Float.ofBits bits)) | throw .invalidDistance
  return (← p.poisson rate).val : Except Error PackedMeasurement).mapError Error.code

theorem ffiMakePoisson_certified (p r : PackedMeasurement) (bits : UInt64)
    (he : ffiMakePoisson p bits = .ok r) : r.certified ↔ p.certified := by
  unfold ffiMakePoisson at he
  cases hi : p.interactive <;> cases hb : Model.toRat? (Numerics.ofFloat (Float.ofBits bits)) <;>
    simp [hi,hb,Bind.bind,Except.bind,throw,Except.mapError] at he
  rename_i rate
  cases hp : p.poisson rate with
  | error e => simp [hp] at he
  | ok q =>
    simp [hp,Pure.pure,Except.pure] at he
    subst r
    exact q.property

@[export odp_lean_measure_compose]
def ffiMeasureCompose (ps : Array PackedMeasurement) : Except UInt64 PackedMeasurement :=
  (PackedMeasurement.compose ps.toList).mapError Error.code

@[export odp_lean_measure_pair]
def ffiMeasurePair (p q : PackedMeasurement) : Except UInt64 PackedMeasurement :=
  (p.pair q).mapError Error.code

theorem ffiThenMeasurement_certified (p : Packed) (q r : PackedMeasurement)
    (h : ffiThenMeasurement p q = .ok r) : r.certified ↔ p.certified ∧ q.certified :=
  p.thenMeasurement_certified q r (mapError_ok h)

theorem ffiMeasurePair_certified (p q r : PackedMeasurement) (h : ffiMeasurePair p q = .ok r) :
    r.certified ↔ p.certified ∧ q.certified := p.pair_certified q r (mapError_ok h)

theorem ffiMeasureCompose_certified (ps : Array PackedMeasurement) (r : PackedMeasurement)
    (h : ffiMeasureCompose ps = .ok r) : r.certified ↔ ∀ p ∈ ps.toList, p.certified :=
  PackedMeasurement.compose_certified ps.toList r (mapError_ok h)

@[export odp_lean_measure_invoke]
def ffiMeasureInvoke (p : PackedMeasurement) (v : Value) : EIO UInt64 Value :=
  EIO.adapt Error.code (p.invoke v)

theorem ffiMeasureInvoke_ok (p : PackedMeasurement) (v : Value) (x : Domain.Carrier p.input.D)
    (hx : p.inputSpace.readMember v = .ok x) (w u : Void IO.RealWorld) (a : Value) :
    ffiMeasureInvoke p v w = .ok a u ↔ runRelease (p.value.eval x) w = .ok a u := by
  unfold ffiMeasureInvoke PackedMeasurement.invoke
  simp only [hx]
  constructor
  · exact eioAdapt_success _ _ _ _ _
  · intro he
    unfold EIO.adapt
    simp only [he]

/-- Starting the exported fixed-budget invocation on valid encoded data
    yields the same bound handle and new cell as the initializer. -/
theorem ffiMeasureInvoke_budgetComposition (s : PackedSpace)
    (d : Metric.Distance s.kind.M) (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee)
    (x : Domain.Carrier s.kind.D) (valid : Domain.member s.domain x)
    (w v u : Void IO.RealWorld) (h : IO.FS.Handle) (opened : Entropy.openSource w = .ok h v)
    (cell : Std.Mutex (BudgetSlot R)) (allocated : Std.Mutex.new (BudgetSlot.initial initial) v = .mk cell u) :
    ffiMeasureInvoke (packBudgetComposition s d initial charge privacy)
      (.mk s.kind.code (cast s.kind.carrier_eq x)) w =
        .ok (.queryable (bindBudgetState s d charge x valid cell)) u := by
  let p := packBudgetComposition s d initial charge privacy
  have he := PackedSpace.readMember_encoded s x valid
  change p.inputSpace.readMember (.mk s.kind.code (cast s.kind.carrier_eq x)) = .ok x at he
  apply (ffiMeasureInvoke_ok p _ x he w u _).mpr
  obtain ⟨hk,hr⟩ := packBudgetComposition_runRelease s d initial charge privacy x valid w v h opened
  rw [allocated] at hr
  exact hr

/-- Successful measurement invocation at the exported boundary preserves
    the actual checked input and executed release. -/
theorem ffiMeasureInvoke_success (p : PackedMeasurement) (v : Value)
    (w u : Void IO.RealWorld) (a : Value) (he : ffiMeasureInvoke p v w = .ok a u) :
    ∃ x, p.inputSpace.readMember v = .ok x ∧
      runRelease (p.value.eval x) w = .ok a u :=
  p.invoke_success v w u a (eioAdapt_success _ _ _ _ _ he)

@[export odp_lean_measure_map]
def ffiMeasureMap (p : PackedMeasurement) (d : Value) : Except UInt64 Value := (p.map d).mapError Error.code

/-- Integral scores are accepted only when exactly representable in binary64. -/
private def exactCandidateScore (q : Rat) : Option Float :=
  let x := Numerics.roundUp q
  if Model.toRat? x = some q then some (Numerics.toFloat x) else none

private def candidateScore : Value → Option Float
  | .mk .float x => some x
  | .mk .nat x => exactCandidateScore x
  | .mk .int x => exactCandidateScore x
  | _ => none

/-- Validation is total postprocessing of a child release. An invalid shape,
    inexact integer score or NaN is an ordinary rejected candidate, not an
    observable exception. -/
private def scoredCandidate (a : Value) : Option (Float × Value) := do
  let (score,candidate) ← match a with
    | .list xs => do
      if xs.size != 2 then none else
        pure (← xs[0]?, ← xs[1]?)
    | .mk (.pair _ _) _ | .product _ _ => do
      pure (← a.first, ← a.second)
    | _ => none
  let score ← candidateScore score
  if score.isNaN then none else some (score,Value.pair (.mk .float score) candidate)

private def scoredCandidateRank : Option (Float × Value) → Nat :=
  optionalCandidateRank (fun a => candidateFloatRank a.1)

private def scoredCandidatePasses (threshold : Float) (a : Option (Float × Value)) : Bool :=
  a.any (fun b => candidatePasses threshold b.1)

open Compact (Sampler) in
private theorem maximumFoldRelease_refines [LE S] [DecidableLE S]
    {r : Release A} {p : Sampler A} (hr : Release.Refines r p)
    (score : A → S) (n : Nat) (b : A) :
    Release.Refines (fun h => maximumFoldRun (r h) score n b)
      (Sampler.repeatCount (fun a => Sampler.map (latestMaximum score a) p) n b) := by
  induction n generalizing b with
  | zero =>
    apply (Release.Refines.pure b).congr
    funext xs
    unfold Sampler.logical
    rw [Sampler.run_pure,Sampler.repeatCount_run_zero]
  | succ n ih =>
    let step := fun b => Sampler.map (latestMaximum score b) p
    have he : (p.bind fun a => Sampler.repeatCount step n (latestMaximum score b a)).logical =
        (Sampler.repeatCount step (n+1) b).logical := by
      funext xs
      unfold Sampler.logical
      rw [Sampler.repeatCount_run_succ,Sampler.run_bind,Sampler.run_bind]
      unfold step Sampler.map
      rw [Sampler.run_bind]
      cases h : p.run (Compact.cursor xs) with
      | none => rfl
      | some z => obtain ⟨a,d⟩ := z; rfl
    have hbind := hr.bind (fun a => ih (latestMaximum score b a))
    exact hbind.congr he

open Compact (Sampler) in
private theorem maximumAtCountRelease_refines [LE S] [DecidableLE S]
    {r : Release A} {p : Sampler A} (hr : Release.Refines r p)
    (score : A → S) (n : Nat) :
    Release.Refines (fun h => maximumAtCountRun (r h) score n)
      (match n with
      | 0 => Sampler.pure none
      | k+1 => Sampler.map some (positiveMaximumFold p score k)) := by
  cases n with
  | zero => exact Release.Refines.pure none
  | succ n =>
    let step := fun b => Sampler.map (latestMaximum score b) p
    have he : (p.bind fun a => Sampler.map some (Sampler.repeatCount step n a)).logical =
        (Sampler.map some (positiveMaximumFold p score n)).logical := by
      simp only [Sampler.map,positiveMaximumFold,Sampler.logical_bind,bind_assoc]
      rfl
    have hbind := hr.bind (fun a => (maximumFoldRelease_refines hr score n a).map some)
    exact hbind.congr he

open Compact (Sampler) in
private theorem firstPassingRelease_refines
    {r : Release A} {p : Sampler A} (hr : Release.Refines r p)
    (keep : A → Bool) (n : Nat) :
    Release.Refines (fun h => firstPassingAtCountRun (r h) keep n)
      (firstPassingAtCount p keep n) := by
  induction n with
  | zero => exact Release.Refines.pure none
  | succ n ih =>
    rw [firstPassingAtCount]
    have hbind : Release.Refines
        (r >>= fun a => if keep a then pure (some a) else
          (fun h => firstPassingAtCountRun (r h) keep n))
        (p.bind fun a => if keep a then Sampler.pure (some a) else firstPassingAtCount p keep n) := by
      apply hr.bind
      intro a
      cases h : keep a
      · simpa only [h,Bool.false_eq_true,ite_false] using ih
      · simpa only [h,ite_true] using Release.Refines.pure (some a)
    have he : (fun h => firstPassingAtCountRun (r h) keep (n+1)) =
        (r >>= fun a => if keep a then pure (some a) else
          (fun h => firstPassingAtCountRun (r h) keep n)) := by
      funext h c
      rw [firstPassingAtCountRun]
      change (r h c >>= fun (a,d) =>
        if keep a then pure (some a,d) else firstPassingAtCountRun (r h) keep n d) =
        (r h c >>= fun (a,d) =>
          (if keep a then (pure (some a) : Release (Option A)) else
            (fun h => firstPassingAtCountRun (r h) keep n)) h d)
      congr 1
      funext z
      obtain ⟨a,d⟩ := z
      cases ha : keep a
      · simp [ha]
      · simp [ha]
        rfl
    rw [he]
    exact hbind

open Compact (Sampler) in
private theorem countedSelectionRelease_refines [LE S] [DecidableLE S]
    {r : Release A} {p : Sampler A} (hr : Release.Refines r p)
    (count : Sampler Nat) (score : A → S) (keep : Option (A → Bool)) :
    Release.Refines (fun h => countedSelectionRun ((samplerRelease count) h) (r h) score keep)
      (match keep with
      | none => randomMaximumFold count p score
      | some f => randomFirstPassing count p f) := by
  cases keep with
  | none =>
    exact (samplerRelease_refines count).bind (maximumAtCountRelease_refines hr score)
  | some f =>
    exact (samplerRelease_refines count).bind (firstPassingRelease_refines hr f)

/-- Total candidate decoding is applied to each completed child release. -/
private def scoredCandidateRelease (draw : Release Value) : Release (Option (Float × Value)) :=
  fun h c => do
    let (a,d) ← draw h c
    return (scoredCandidate a,d)

/-- The generic cursor-threading loops refine the typed counted samplers
    when each draw is interpreted as its finite-tape execution. -/
private def countedCandidateRelease (draw : Release Value) (count : Compact.Sampler Nat)
    (threshold : Option Float) : Release (Option Value) := fun h c => do
  let (result,c) ← countedSelectionRun
    (samplerRelease count h)
    (scoredCandidateRelease draw h) scoredCandidateRank (threshold.map scoredCandidatePasses) c
  return (result.join.map Prod.snd,c)

open Compact (Sampler) in
/-- The actual counted IO release refines its typed sampler, conditional on
    the child release refining its sampler. The count comes from the
    certified driver; decoding and selecting the payload are pure maps. -/
private theorem countedCandidateRelease_refines
    {draw : Release Value} {p : Sampler Value} (hr : Release.Refines draw p)
    (count : Sampler Nat) (threshold : Option Float) :
    Release.Refines (countedCandidateRelease draw count threshold)
      (Sampler.map (fun a => a.join.map Prod.snd)
        (match threshold with
        | none => randomMaximumFold count (Sampler.map scoredCandidate p) scoredCandidateRank
        | some t => randomFirstPassing count (Sampler.map scoredCandidate p) (scoredCandidatePasses t))) := by
  have hd : Release.Refines (scoredCandidateRelease draw) (Sampler.map scoredCandidate p) :=
    hr.map scoredCandidate
  cases threshold with
  | none =>
    exact (countedSelectionRelease_refines hd count scoredCandidateRank none).map
      (fun a => a.join.map Prod.snd)
  | some t =>
    exact (countedSelectionRelease_refines hd count scoredCandidateRank
      (some (scoredCandidatePasses t))).map (fun a => a.join.map Prod.snd)

/-- A completed native action, with its evaluation witness erased at runtime. -/
private def observedRelease (r : Release A) (h : IO.FS.Handle) (c : Compact.Cursor) :
    EIO Error { z : A × Compact.Cursor //
      ∃ w u : Void IO.RealWorld, r h c w = .ok z u } :=
  fun w =>
    match he : r h c w with
    | .ok z u => .ok ⟨z,⟨w,u,he⟩⟩ u
    | .error e u => .error e u

/-- A successful retry consists of zero or more continuations followed by
    a completed release. Only the proposition records the history. -/
private inductive ReleaseRetryRun (r : Release (Sum A Unit)) (h : IO.FS.Handle) :
    Compact.Cursor → A → Compact.Cursor → Prop where
  | done {c a d}
      (he : ∃ w u : Void IO.RealWorld, r h c w = .ok (.inl a,d) u) :
      ReleaseRetryRun r h c a d
  | next {c d a e}
      (he : ∃ w u : Void IO.RealWorld, r h c w = .ok (.inr (),d) u)
      (rest : ReleaseRetryRun r h d a e) : ReleaseRetryRun r h c a e

private abbrev RetryCursor (r : Release (Sum A Unit)) (h : IO.FS.Handle)
    (initial : Compact.Cursor) :=
  { c : Compact.Cursor // ∀ a d, ReleaseRetryRun r h c a d → ReleaseRetryRun r h initial a d }

local instance : Nonempty Error := ⟨.failedFunction⟩

/-- Native retry uses the actual release with a proof-erased prefix invariant. -/
private def retryLoop (r : Release (Sum A Unit)) (h : IO.FS.Handle) (initial : Compact.Cursor)
    (cur : RetryCursor r h initial) :
    EIO Error { z : A × Compact.Cursor // ReleaseRetryRun r h initial z.1 z.2 } := do
  let z ← observedRelease r h cur.val
  match he : z.val with
  | (.inl a,d) =>
    return ⟨(a,d),by
      have hz := z.property
      rw [he] at hz
      exact cur.property a d (.done hz)⟩
  | (.inr (),d) =>
    retryLoop r h initial ⟨d,by
      have hz := z.property
      rw [he] at hz
      intro a e hrest
      exact cur.property a e (.next hz hrest)⟩
partial_fixpoint

private def retryReleaseCertified (r : Release (Sum A Unit)) (h : IO.FS.Handle)
    (initial : Compact.Cursor) :
    EIO Error { z : A × Compact.Cursor // ReleaseRetryRun r h initial z.1 z.2 } :=
  retryLoop r h initial ⟨initial,fun _ _ he => he⟩

private def retryRelease (r : Release (Sum A Unit)) : Release A :=
  fun h c => do
    return (← retryReleaseCertified r h c).val

open Compact (Sampler) in
private theorem ReleaseRetryRun.sound {r : Release (Sum A Unit)} {h : IO.FS.Handle}
    {body : Sampler (Sum A Unit)} {p : Sampler A}
    (hr : Release.Refines r body)
    (step : ∀ xs, p.logical xs =
      match body.logical xs with
      | none => none
      | some (.inl a,rest) => some (a,rest)
      | some (.inr (),rest) => p.logical rest)
    {c d : Compact.Cursor} {a : A} (run : ReleaseRetryRun r h c a d) :
    ∃ more, p.logical (c.view ++ more) = some (a,d.view) := by
  induction run with
  | @done c a d he =>
    obtain ⟨w,u,he⟩ := he
    obtain ⟨xs,hx⟩ := hr.support h c w (.inl a) d u he
    exact ⟨xs,by rw [step,hx]⟩
  | @next c d a e he rest ih =>
    obtain ⟨w,u,he⟩ := he
    obtain ⟨xs,hx⟩ := hr.support h c w (.inr ()) d u he
    obtain ⟨ys,hy⟩ := ih
    refine ⟨xs ++ ys,?_⟩
    rw [← List.append_assoc,step,body.extend hx ys]
    exact hy

private theorem retryLoop_follows {r : Release (Sum A Unit)}
    {body : Compact.Sampler (Sum A Unit)} {p : Compact.Sampler A}
    (hr : Entropy.Follows r body.logical)
    (step : ∀ xs, p.logical xs = match body.logical xs with
      | none => none
      | some (.inl a,rest) => some (a,rest)
      | some (.inr (),rest) => p.logical rest)
    (progress : body.logical [] ≠ some (.inr (),[]))
    (reads : Entropy.Reads h ω offsets) (initial : Compact.Cursor) (cur : RetryCursor r h initial)
    (i j : Nat) (w : Void IO.RealWorld) (hc : Entropy.CursorAt ω i j cur.val) (hw : offsets j w)
    (a : A) (t : Sampling.Trace p.logical a) (ht : Entropy.slice ω i t.val.length = t.val) :
    ∃ z u k, retryLoop r h initial cur w = .ok z u ∧ z.val.1 = a ∧ j ≤ k ∧
      Entropy.CursorAt ω (i + t.val.length) k z.val.2 ∧ offsets k u := by
  generalize hn : t.val.length = n
  induction n using Nat.strong_induction_on generalizing cur i j w t with
  | ind n ih =>
    have htape := t.property
    rw [step] at htape
    cases hb : body.logical t.val with
    | none => rw [hb] at htape; contradiction
    | some z =>
      obtain ⟨b,rest⟩ := z
      obtain ⟨used,hs,hu⟩ := body.logical_causal _ _ _ hb
      let trace : Sampling.Trace body.logical b := ⟨used,by simpa using hu []⟩
      rw [hs,List.length_append,← Entropy.slice_append] at ht
      obtain ⟨hused,hrest⟩ := List.append_inj ht (by simp)
      obtain ⟨d,v,k,he,hjk,hd,hv⟩ := hr h ω offsets reads i j cur.val w hc hw b trace hused
      have hobs : observedRelease r h cur.val w = .ok ⟨(b,d),⟨w,v,he⟩⟩ v := by
        unfold observedRelease
        split
        · rename_i z u hz
          rw [he] at hz
          cases hz
          rfl
        · rename_i err u hz
          rw [he] at hz
          contradiction
      rw [retryLoop,eioBind_apply,hobs]
      rw [hb] at htape
      cases b with
      | inl b =>
        have heq := Option.some.inj htape
        have hab : b = a := congrArg Prod.fst heq
        have hn' : rest = [] := congrArg Prod.snd heq
        subst b
        subst rest
        refine ⟨_,v,k,rfl,rfl,hjk,?_,hv⟩
        simpa only [← hn,hs,List.append_nil,trace] using hd
      | inr cont =>
        cases cont
        have hpos : 0 < used.length := by
          by_contra! hzero
          have hnil : used = [] := List.length_eq_zero_iff.mp (by omega)
          exact progress (by simpa only [hnil,List.nil_append] using hu [])
        have hlt : rest.length < n := by rw [← hn,hs,List.length_append]; omega
        let nextTrace : Sampling.Trace p.logical a := ⟨rest,htape⟩
        let next : RetryCursor r h initial := ⟨d,fun b e ht => cur.property b e (.next ⟨w,v,he⟩ ht)⟩
        obtain ⟨z,u,l,hrun,ha,hkl,hz,hu⟩ := ih rest.length hlt next (i+used.length) k v hd hv
          nextTrace hrest rfl
        refine ⟨z,u,l,hrun,ha,hjk.trans hkl,?_,hu⟩
        simpa only [← hn,hs,List.length_append,Nat.add_assoc,nextTrace] using hz

open Compact (Sampler) in
private theorem retryRelease_refines {r : Release (Sum A Unit)}
    {body : Sampler (Sum A Unit)} {p : Sampler A}
    (hr : Release.Refines r body)
    (step : ∀ xs, p.logical xs =
      match body.logical xs with
      | none => none
      | some (.inl a,rest) => some (a,rest)
      | some (.inr (),rest) => p.logical rest)
    (progress : body.logical [] ≠ some (.inr (),[])) :
    Release.Refines (retryRelease r) p := by
  constructor
  · intro h c w a d u he
    unfold retryRelease at he
    simp only [eioBind_apply,eioPure_apply] at he
    cases hs : retryReleaseCertified r h c w with
    | error err t => rw [hs] at he; contradiction
    | ok z t =>
      obtain ⟨⟨b,e⟩,hz⟩ := z
      rw [hs] at he
      cases he
      exact hz.sound hr step
  · intro h ω offsets reads i j c w hc hw a t ht
    let start : RetryCursor r h c := ⟨c,fun _ _ he => he⟩
    obtain ⟨z,u,k,he,ha,hjk,hz,hu⟩ := retryLoop_follows hr.follows step progress reads c start
      i j w hc hw a t ht
    refine ⟨z.val.2,u,k,?_,hjk,hz,hu⟩
    unfold retryRelease retryReleaseCertified
    change ((retryLoop r h c start) >>= fun out => pure out.val) w = _
    simp only [eioBind_apply,eioPure_apply,he]
    exact congrArg (fun b => EST.Out.ok (b,z.val.2) u) ha

private def geometricCandidateTrialRelease (draw : Release Value) (stop : Compact.Sampler Bool)
    (threshold : Float) : Release (Sum (Option (Option (Float × Value))) Unit) :=
  fun h => geometricTrialRun (scoredCandidateRelease draw h) (samplerRelease stop h)
    (scoredCandidatePasses threshold)

/-- Draw the stopping coin and the child once per trial, stopping immediately
    on the first passing candidate or a true stopping coin. -/
private def geometricCandidateRelease (draw : Release Value) (stop : Compact.Sampler Bool)
    (threshold : Float) : Release (Option Value) := do
  let result ← retryRelease (geometricCandidateTrialRelease draw stop threshold)
  return result.join.map Prod.snd

open Compact (Sampler) in
private theorem geometricCandidateRelease_refines
    {draw : Release Value} {p : Sampler Value} (hr : Release.Refines draw p)
    (stop : Sampler Bool) (threshold : Float)
    (hc : ∀ c b d, stop.run c = some (b,d) → d.view.length < c.view.length) :
    Release.Refines (geometricCandidateRelease draw stop threshold)
      (Sampler.map (fun a => a.join.map Prod.snd)
        (geometricCandidate (Sampler.map scoredCandidate p) (scoredCandidatePasses threshold)
          stop hc)) := by
  have hd : Release.Refines (scoredCandidateRelease draw) (Sampler.map scoredCandidate p) :=
    hr.map scoredCandidate
  have ht : Release.Refines (geometricCandidateTrialRelease draw stop threshold)
      (geometricCandidateBody (Sampler.map scoredCandidate p) (scoredCandidatePasses threshold) stop) :=
    (samplerRelease_refines stop).bind (fun b =>
      hd.map (candidateTrial (scoredCandidatePasses threshold) b))
  apply (retryRelease_refines ht ?_ ?_).map
  · intro xs
    have he := geometricCandidate_logical_step (Sampler.map scoredCandidate p)
      (scoredCandidatePasses threshold) stop hc xs
    cases hs : (geometricCandidateBody (Sampler.map scoredCandidate p)
        (scoredCandidatePasses threshold) stop).logical xs with
    | none => simpa only [hs] using he
    | some z =>
      obtain ⟨z,rest⟩ := z
      cases z with
      | inl a => simpa only [hs] using he
      | inr u =>
        cases u
        simpa only [hs] using he
  · let body := geometricCandidateBody (Sampler.map scoredCandidate p) (scoredCandidatePasses threshold) stop
    have hp := geometricCandidateProgress (Sampler.map scoredCandidate p) (scoredCandidatePasses threshold) stop hc
    intro he
    change body.logical [] = _ at he
    rw [Compact.Sampler.logical] at he
    cases hs : body.run (Compact.cursor []) with
    | none => simp [Compact.viewResult,hs] at he
    | some z =>
      obtain ⟨b,d⟩ := z
      have hb : b = .inr () := (by simpa [Compact.viewResult,hs] using he : b = .inr () ∧ d.view = []).1
      subst b
      have hlen := hp () (Compact.cursor []) () d hs
      simp at hlen

/-- The executable selection and accountant are chosen together. The witness
    relates them to a verified measurement for every verified child, and
    is erased at runtime. -/
private structure CandidateSelectionPlan where
  select : Release Value → Release (Option Value)
  privacy : PrivacyGuarantee → PrivacyGuarantee
  certified : ∀ (k : SpaceKey) (m : k.VerifiedMeas Value),
    ∃ v : k.VerifiedMeas (Option Value),
      v.inputDomain = m.inputDomain ∧ v.inputMetric = m.inputMetric ∧
      (∀ d, v.map d = privacy (m.map d)) ∧
      ∀ x draw, Release.Refines draw (m.eval x) → Release.Refines (select draw) (v.eval x)

private def countedSelectionPlan (plan : CandidateCountPlan) (threshold : Option Float) :
    CandidateSelectionPlan where
  select draw := countedCandidateRelease draw plan.count threshold
  privacy := plan.privacy
  certified := by
    intro k m
    let scored := m.postprocess scoredCandidate
    cases threshold with
    | none =>
      let selected := makeCountedMaximum scored scoredCandidateRank plan.count plan.normalized
        plan.privacy (fun g p q hp hq hg => plan.sound g p q scoredCandidateRank hp hq hg)
      refine ⟨selected.postprocess (fun a => a.join.map Prod.snd),rfl,rfl,fun _ => rfl,?_⟩
      intro x draw hr
      exact countedCandidateRelease_refines hr plan.count none
    | some t =>
      let keep := scoredCandidatePasses t
      let selected := makeCountedFirst scored keep plan.count plan.normalized
        plan.privacy (fun g p q hp hq hg => plan.sound g p q (passScore keep) hp hq hg)
      refine ⟨selected.postprocess (fun a => a.join.map Prod.snd),rfl,rfl,fun _ => rfl,?_⟩
      intro x draw hr
      exact countedCandidateRelease_refines hr plan.count (some t)

/-- A single repetition is just deterministic postprocessing. -/
private def singleSelectionPlan (threshold : Option Float) : CandidateSelectionPlan :=
  let f := fun a : Value =>
    let candidate := scoredCandidate a
    if threshold.any (fun t => !scoredCandidatePasses t candidate) then none
    else candidate.map Prod.snd
  { select := fun draw => draw >>= fun a => pure (f a)
    privacy := id
    certified := by
      intro k m
      exact ⟨m.postprocess f,rfl,rfl,fun _ => rfl,fun _ _ hr => hr.map f⟩ }

open Compact (Sampler) in
private def geometricSelectionPlan (num den : Nat) (hd : 0 < den)
    (hn : 0 < num ∧ num < den) (threshold : Float) : CandidateSelectionPlan where
  select draw := geometricCandidateRelease draw (Sampler.bernoulliConsuming num den hd) threshold
  privacy g := geometricCandidateFullGuarantee g ((den : Rat)/num)
  certified := by
    intro k m
    let selected := makeGeometricCandidate (m.postprocess scoredCandidate)
      (scoredCandidatePasses threshold) num den hd ⟨hn.1,hn.2.le⟩
    let out := selected.postprocess (fun a => a.join.map Prod.snd)
    have hne := Nat.ne_of_lt hn.2
    refine ⟨out,?_,?_,?_,?_⟩
    · simp only [out,selected,makeGeometricCandidate,hne,ite_false]
      rfl
    · simp only [out,selected,makeGeometricCandidate,hne,ite_false]
      rfl
    · intro d
      simp only [out,selected,makeGeometricCandidate,hne,ite_false]
      rfl
    · intro x draw hr
      simp only [out,selected,makeGeometricCandidate,hne,ite_false]
      exact geometricCandidateRelease_refines hr (Sampler.bernoulliConsuming num den hd) threshold
        (Sampler.bernoulliConsuming_consumes num den hd)

private def packCandidate (p : PackedMeasurement) (plan : CandidateSelectionPlan) :
    PackedMeasurement :=
  p.replaceSampler {
    inputDomain := p.value.inputDomain
    inputMetric := p.value.inputMetric
    inputCompatible := p.value.inputCompatible
    map := fun d => plan.privacy <$> p.value.map d
    eval := fun x h c => do
      let (a,next) ← plan.select (p.value.eval x) h c
      return (.optional a,next)
  } (by
    intro m hm
    obtain ⟨t,hd,hk,hmap,heval⟩ := plan.certified p.input m
    refine ⟨t.postprocess Value.optional,hm.domain.trans hd.symm,hm.metric.trans hk.symm,?_,?_⟩
    · intro d
      change plan.privacy <$> p.value.map d = .ok (t.map d)
      rw [hm.map d,hmap d]; rfl
    · intro x
      exact (heval x _ (hm.eval x)).map Value.optional)

private def candidateSelectionPlan (mean eta : Float) (threshold : Option Float)
    (distribution : UInt8) : Except Error CandidateSelectionPlan := do
  let some m := Model.toRat? (Numerics.ofFloat mean) | throw .numericError
  if m < 1 then throw .numericError
  if threshold.any (fun t => (Model.toRat? (Numerics.ofFloat t)).isNone) then
    throw .numericError
  if distribution = 1 then
    if hd : 0 < m.den then
      return countedSelectionPlan (poissonCandidateCount m.num.toNat m.den hd) threshold
    throw .numericError
  if distribution != 0 then throw .numericError
  let some e := Model.toRat? (Numerics.ofFloat eta) | throw .numericError
  if e ≤ -1 || 1 < e then throw .numericError
  if m = 1 then return singleSelectionPlan threshold
  if e = 1 then
    if let some t := threshold then
      let num := m.den
      let den := m.num.toNat
      if hd : 0 < den then
        if hn : 0 < num ∧ num < den then
          return geometricSelectionPlan num den hd hn t
      throw .numericError
  let some plan := negativeBinomialCandidateCount m e | throw .numericError
  return countedSelectionPlan plan threshold

@[no_expose] def PackedMeasurement.selectPrivateCandidate (p : PackedMeasurement)
    (mean eta : Float) (threshold : Option Float) (distribution : UInt8) :
    Except Error PackedMeasurement :=
  if p.interactive then .error .type
  else (candidateSelectionPlan mean eta threshold distribution).map (packCandidate p)

theorem PackedMeasurement.selectPrivateCandidate_certified (p r : PackedMeasurement)
    (mean eta : Float) (threshold : Option Float) (distribution : UInt8)
    (hr : p.selectPrivateCandidate mean eta threshold distribution = .ok r) :
    r.certified ↔ p.certified := by
  unfold PackedMeasurement.selectPrivateCandidate at hr
  split at hr <;> try contradiction
  cases he : candidateSelectionPlan mean eta threshold distribution <;>
    rw [he] at hr <;> cases hr
  rfl

@[export odp_lean_make_select_private_candidate_best]
def ffiSelectPrivateCandidateBest (p : PackedMeasurement) (mean eta : UInt64)
    (distribution : UInt8) : Except UInt64 PackedMeasurement :=
  (p.selectPrivateCandidate (Float.ofBits mean) (Float.ofBits eta) none distribution).mapError Error.code

@[export odp_lean_make_select_private_candidate_at_least]
def ffiSelectPrivateCandidateAtLeast (p : PackedMeasurement) (mean threshold eta : UInt64)
    (distribution : UInt8) : Except UInt64 PackedMeasurement :=
  (p.selectPrivateCandidate (Float.ofBits mean) (Float.ofBits eta)
    (some (Float.ofBits threshold)) distribution).mapError Error.code

theorem ffiSelectPrivateCandidateBest_certified (p r : PackedMeasurement) (mean eta : UInt64)
    (distribution : UInt8) (h : ffiSelectPrivateCandidateBest p mean eta distribution = .ok r) :
    r.certified ↔ p.certified := p.selectPrivateCandidate_certified r _ _ _ _ (mapError_ok h)

theorem ffiSelectPrivateCandidateAtLeast_certified (p r : PackedMeasurement)
    (mean threshold eta : UInt64) (distribution : UInt8)
    (h : ffiSelectPrivateCandidateAtLeast p mean threshold eta distribution = .ok r) :
    r.certified ↔ p.certified := p.selectPrivateCandidate_certified r _ _ _ _ (mapError_ok h)

end OpenDP.Dynamic
