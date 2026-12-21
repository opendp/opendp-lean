module

public import OpenDP.Dynamic.Registry
public import OpenDP.Samplers
import all Init.System.IO
import all Init.System.ST
import all Init.Control.State

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

/-- A completed release commits its unused cursor. Foreign execution is
    outside the replayable finite-tape sampler. -/
abbrev Release := ReaderT IO.FS.Handle (StateT Compact.Cursor (EIO Error))

/-- The dynamic execution certificate retains unconditional support inclusion
    and proves pathwise execution on successful prefixes of a faithful source.
    It does not assume an output distribution. -/
structure Release.Refines (r : Release A) (p : Compact.Sampler A) : Prop where
  support : ∀ (h : IO.FS.Handle) (c : Compact.Cursor) (w : Void IO.RealWorld)
    (a : A) (d : Compact.Cursor) (u : Void IO.RealWorld),
    r h c w = .ok (a,d) u →
      ∃ more : List Sampling.Byte, p.logical (c.view ++ more) = some (a,d.view)
  follows : Entropy.Follows r p.logical

/-- These operational equations use private imports only in their proofs.
    They describe Lean's actual monad, not a replacement IO model. -/
private theorem ioAdapt_apply (f : IO.Error → E) (r : IO A) (w : Void IO.RealWorld) :
    IO.toEIO f r w = (match r w with
      | .ok a v => .ok a v
      | .error err v => .error (f err) v) := by
  unfold IO.toEIO EIO.adapt
  cases r w <;> rfl

private theorem eioPure_apply (a : A) (w : Void IO.RealWorld) :
    (Pure.pure a : EIO E A) w = .ok a w := rfl

private theorem eioBind_apply (r : EIO E A) (f : A → EIO E B) (w : Void IO.RealWorld) :
    (r >>= f) w = (match r w with
      | .ok a v => f a v
      | .error err v => .error err v) := by
  change EST.bind r f w = _
  unfold EST.bind
  cases r w <;> rfl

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

/-- The terminal conversion to an exception in the executable release. -/
def Release.raiseOutcome (body : Release (Except Error A)) : Release A :=
  fun h c => body h c >>= fun (a,d) => EIO.ofExcept (a.map (·, d))

theorem Release.raiseOutcome_bind (r : Release A) (f : A → Release (Except Error B)) :
    (r >>= f : Release (Except Error B)).raiseOutcome = (r >>= fun a => (f a).raiseOutcome : Release B) := by
  funext h c w
  simp only [Release.raiseOutcome,releaseBind_apply,eioBind_apply]
  cases r h c w with
  | error e u => rfl
  | ok z u => cases z; rfl

/-- Materialize a declared outcome only at the invocation boundary. The
    body still returns its actual residual cursor on either declared outcome;
    failures of the body itself are not interpreted as declared outcomes. -/
def runReleaseOutcome (body : Release (Except Error A)) : EIO Error A := do
  EIO.ofExcept (← runRelease body)

theorem runReleaseOutcome_apply (body : Release (Except Error A))
    (w : Void IO.RealWorld) :
    runReleaseOutcome body w = (match runRelease body w with
      | .ok (.ok a) u => .ok a u
      | .ok (.error e) u => .error e u
      | .error e u => .error e u) := by
  unfold runReleaseOutcome
  rw [eioBind_apply]
  cases runRelease body w with
  | error e u => rfl
  | ok a u => cases a <;> rfl

theorem runRelease_raiseOutcome (body : Release (Except Error A)) :
    runRelease body.raiseOutcome = runReleaseOutcome body := by
  funext w
  rw [runReleaseOutcome_apply]
  unfold runRelease
  simp only [eioBind_apply]
  cases hs : IO.toEIO Error.ofEntropyError Entropy.openSource w with
  | error e v => rfl
  | ok h v =>
    simp only [Release.raiseOutcome,eioBind_apply]
    cases body h (Compact.cursor []) v with
    | error e u => rfl
    | ok z u => obtain ⟨a,d⟩ := z; cases a <;> rfl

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

#print axioms Release.raiseOutcome_bind
#print axioms runReleaseOutcome_apply
#print axioms runRelease_raiseOutcome

end OpenDP.Dynamic
