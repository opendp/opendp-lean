module

public import OpenDP.Dynamic.RegistryNesting

@[expose] public section

namespace OpenDP

set_option warningAsError true

private theorem Law.push_bind_right (p : Law A) (f : A → Law B) (g : B → C) :
    (p.bind f).push g = p.bind (fun a => (f a).push g) := by
  classical
  funext c
  unfold Law.push Law.bind
  calc
    (∑' b, if g b = c then ∑' a, p a * f a b else 0) =
        ∑' b, ∑' a, if g b = c then p a * f a b else 0 := by
      apply tsum_congr
      intro b
      by_cases h : g b = c <;> simp [h]
    _ = ∑' a, ∑' b, if g b = c then p a * f a b else 0 := tsum_comm
    _ = ∑' a, p a * ∑' b, if g b = c then f a b else 0 := by
      apply tsum_congr
      intro a
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro b
      by_cases h : g b = c <;> simp [h]

/-- A deterministic client can rewrite requests using its public
    history while retaining the analyst's original requests in the
    observed transcript. There is no extra private action in this wrapper. -/
noncomputable def Protocol.rewriteQueries (p : Protocol X Q A) (rewrite : History Q A → Q → Q) : Protocol X Q A where
  State := History Q A × p.State
  init x := (p.init x).push (fun s => ([],s))
  step x s q := (p.step x s.2 (rewrite s.1 q)).push (fun (t,a) => (((q,a)::s.1,t),a))
  init_probability x := (p.init x).push_probability (p.init_probability x) _
  step_probability x s q := (p.step x s.2 (rewrite s.1 q)).push_probability (p.step_probability x s.2 _) _

/-- Recover original requests by replaying the original analyst on
    the unchanged answers of the canonical transcript. -/
def restoreClientQueries (analyst : Analyst Q A) : History Q A → History Q A
  | [] => []
  | (q,a)::h => let t := restoreClientQueries analyst h; ((analyst t).getD q,a)::t

theorem Protocol.rewriteQueries_view (p : Protocol X Q A) (rewrite : History Q A → Q → Q)
    (x : X) (analyst : Analyst Q A) (n : Nat) :
    let restore := restoreClientQueries analyst
    let drive := fun h => (analyst (restore h)).map (rewrite (restore h))
    (p.rewriteQueries rewrite).view x analyst n = (p.view x drive n).push restore := by
  let restore := restoreClientQueries analyst
  let drive := fun h => (analyst (restore h)).map (rewrite (restore h))
  have run (h : History Q A) (s : p.State) :
      (p.rewriteQueries rewrite).run x analyst n (restore h,s) (restore h) = (p.run x drive n s h).push restore := by
    induction n generalizing h s with
    | zero => simp only [Protocol.run,Law.dirac_push]
    | succ n ih =>
      simp only [Protocol.run]
      cases decide : analyst (restore h) with
      | none => simp only [drive,decide,Option.map_none,Law.dirac_push]
      | some q =>
        have answer (a : A) : restore ((rewrite (restore h) q,a)::h) = (q,a)::restore h := by
          change ((analyst (restore h)).getD (rewrite (restore h) q),a)::restore h = _
          rw [decide]
          rfl
        simp only [drive,decide,Option.map_some,Protocol.rewriteQueries,Law.push_bind,Law.push_bind_right]
        congr 1
        funext z
        obtain ⟨t,a⟩ := z
        simpa only [Function.comp_def,answer,Protocol.rewriteQueries,drive] using ih ((rewrite (restore h) q,a)::h) t
  dsimp only
  rw [Protocol.view,Protocol.view,Law.push_bind_right]
  change ((p.init x).push (fun s => ([],s))).bind _ = _
  erw [Law.push_bind]
  congr 1
  funext s
  exact run [] s

/-- A verified transcript guarantee survives public policy rewrites of
    requests. This does not implement a physical reference release. -/
theorem Protocol.rewriteQueries_private (p : Protocol X Q A) (rewrite : History Q A → Q → Q)
    (x y : X) (g : PrivacyGuarantee) (h : p.TranscriptPrivate x y g) : (p.rewriteQueries rewrite).TranscriptPrivate x y g := by
  intro analyst n
  rw [p.rewriteQueries_view rewrite x analyst n,p.rewriteQueries_view rewrite y analyst n]
  exact g.push_sound _ _ _ (h _ n) (p.view_probability x _ n) (p.view_probability y _ n)

/-- Rewriting requests transports a uniform good protocol provided the
    core relation permits deterministic transcript postprocessing. -/
theorem Protocol.rewriteQueries_strongMixture (p : Protocol X Q A) (rewrite : History Q A → Q → Q)
    (x y : X) (h : p.StrongMixture x y delta core)
    (closed : ∀ a b (f : History Q A → History Q A), a.IsProbability → b.IsProbability →
      core a b → core (a.push f) (b.push f)) : (p.rewriteQueries rewrite).StrongMixture x y delta core := by
  have lower {L : Type} (a b : Law L) (f : L → L) (c : ENNReal) (h : ∀ t, c * a t ≤ b t) :
      ∀ t, c * a.push f t ≤ b.push f t := by
    classical
    intro t
    unfold Law.push
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro j
    by_cases eq : f j = t <;> simp [eq,h]
  obtain ⟨hn,hp,good,hgood⟩ := h
  refine ⟨hn,hp,good.rewriteQueries rewrite,fun analyst n => ?_⟩
  rw [good.rewriteQueries_view,good.rewriteQueries_view,p.rewriteQueries_view,p.rewriteQueries_view]
  let restore := restoreClientQueries analyst
  let drive := fun h => (analyst (restore h)).map (rewrite (restore h))
  obtain ⟨hx,hy,hcore⟩ := hgood drive n
  exact ⟨lower _ _ _ _ hx,lower _ _ _ _ hy,
    closed _ _ restore (good.view_probability false drive n) (good.view_probability true drive n) hcore⟩

end OpenDP

namespace OpenDP.Dynamic

/-- A client dispatches only occupied logical indices. All other
    requests are translated to the first out-of-range index of the
    unchanged logical registry; no FFI call is made for them. -/
def clientIndex (names : List (Option H)) (k : Nat) : Nat :=
  match names[k]? with
  | some (some _) => k
  | _ => names.length

def LiveRegistry.clientIndex {I H : Type} {Slot : I → Type} (cs : LiveRegistry H Slot) (k : Nat) : Nat :=
  Dynamic.clientIndex cs.names k

/-- The roster projected by the client is public and determined by the
    original request/answer prefix. Retirement is not a private draw. -/
def retirementPolicy (roster : History (ConcurrentQuery I Q) (ConcurrentAnswer A) → List (Option H))
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) : ConcurrentQuery I Q → ConcurrentQuery I Q
  | .inl i => .inl i
  | .inr (k,q) => .inr (clientIndex (roster h) k,q)

/-- No logical child or budget is removed from the verified dispatcher
    when a client retires its last usable reference. A request at that
    index is a public no-op denial, not a stale-pointer submission. -/
theorem LiveRegistry.retired_step {I H X Q A R : Type} {Slot : I → Type}
    (cs : LiveRegistry H Slot) (child : I → Protocol X Q A) (f : ∀ i, Slot i → (child i).State)
    (charge : R → I → Option R) (initial r : R) (x : X) (k : Nat) (q : Q) :
    let retired := cs.forget k
    (concurrentProtocol child charge initial).step x (r,retired.project f) (.inr (retired.clientIndex k,q)) =
      Law.dirac ((r,cs.project f),none) := by
  have retiredIndex : (cs.forget k).clientIndex k = (cs.forget k).length := by
    unfold LiveRegistry.clientIndex Dynamic.clientIndex
    have len : (cs.forget k).names.length = (cs.forget k).length := by simp [LiveRegistry.names]
    rw [cs.forget_names] at len
    rw [cs.forget_names,List.getElem?_set_self']
    cases cs.names[k]? <;> exact len
  have noChild : ((cs.forget k).project f)[(cs.forget k).length]? = none := by
    apply List.getElem?_eq_none
    simp [LiveRegistry.project]
  rw [LiveRegistry.forget_project] at noChild
  simp only [retiredIndex,concurrentProtocol,concurrentStep,LiveRegistry.forget_project,noChild]

/-- In the public rewrite protocol, a retired lookup records the
    analyst's original index and the public denial. Alignment of the
    client roster with the ghost registry is an explicit premise. -/
theorem LiveRegistry.retired_client_step {I H X Q A R : Type} {Slot : I → Type}
    (cs : LiveRegistry H Slot) (child : I → Protocol X Q A) (f : ∀ i, Slot i → (child i).State)
    (charge : R → I → Option R) (initial r : R) (x : X) (k : Nat) (q : Q)
    (roster : History (ConcurrentQuery I Q) (ConcurrentAnswer A) → List (Option H))
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) (aligned : roster h = (cs.forget k).names) :
    let p := concurrentProtocol child charge initial
    (p.rewriteQueries (retirementPolicy roster)).step x (h,(r,cs.project f)) (.inr (k,q)) =
      Law.dirac (((.inr (k,q),none)::h,(r,cs.project f)),none) := by
  dsimp only [Protocol.rewriteQueries,retirementPolicy]
  rw [aligned]
  have retired := cs.retired_step child f charge initial r x k q
  dsimp only at retired
  rw [LiveRegistry.forget_project] at retired
  change ((concurrentProtocol child charge initial).step x (r,cs.project f)
    (.inr ((cs.forget k).clientIndex k,q))).push _ = _
  rw [retired]
  erw [Law.dirac_push]
  rfl

/-- A surviving name still reaches the same logical index and actual
    exported submission, even when an earlier binding was retired. -/
theorem LiveRegistry.retired_route_other {I H : Type} [DecidableEq H] {Slot : I → Type}
    (cs : LiveRegistry H Slot) (valid : DistinctLiveHandles cs.names) (k j : Nat) (other : k ≠ j)
    (i : I) (s : Slot i) (b : LiveBinding H (Slot i)) (hit : cs[j]? = some ⟨i,⟨s,some b⟩⟩)
    (request : PackedMeasurement) :
    (cs.forget k).clientIndex j = j ∧
    ((resolveLogicalHandle (cs.forget k).names b.name).bind (fun n => (cs.forget k)[n]?.bind fun e =>
      e.2.binding.map (fun live => ffiQueryableEval (.queryable live.queryable) request))) =
    some (ffiQueryableEval (.queryable b.queryable) request) := by
  have names : (cs.forget k).names[j]? = some (some b.name) := by
    rw [cs.forget_names,List.getElem?_set_ne other]
    simp [LiveRegistry.names,List.getElem?_map,hit]
  have here : (cs.forget k)[j]? = some ⟨i,⟨s,some b⟩⟩ := by
    unfold LiveRegistry.forget
    split
    · exact hit
    · rwa [List.getElem?_set_ne other]
  refine ⟨by simp only [LiveRegistry.clientIndex,Dynamic.clientIndex,names],(cs.forget k).route ?_ _ j i s b here rfl request⟩
  rw [cs.forget_names]
  exact distinctLiveHandles_drop _ valid k

end OpenDP.Dynamic
