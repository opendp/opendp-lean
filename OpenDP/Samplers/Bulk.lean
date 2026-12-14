module

public import OpenDP.Samplers

@[expose] public section

namespace OpenDP.Compact.Sampler

open OpenDP.Sampling (Byte)

set_option warningAsError true

/-- The ordinary product sampler, generalized to different scalar
    samplers at each coordinate. Its law is the existing product law. -/
def traverse (p : X → Sampler A) : List X → Sampler (List A)
  | [] => pure []
  | x::xs => map (fun (a,as) => a::as) (pair (p x) (traverse p xs))

def traverseM {M : Type → Type v} [Monad M] {X : Type u} {A : Type}
    (p : X → M A) : List X → M (List A)
  | [] => Pure.pure []
  | x::xs => (do
      let a ← p x
      let as ← traverseM p xs
      Pure.pure (a,as)) >>= fun (a,as) => Pure.pure (a::as)

/-- Finite execution of the generic fold follows the monadic recursion. -/
theorem foldl_run_cons (f : B → X → Sampler B) (b : B) (x : X)
    (xs : List X) (c : Cursor) :
    (foldl f b (x::xs)).run c =
      ((f b x).run c >>= fun (a,d) => (foldl f a xs).run d) := by
  rw [foldl_run f b (x::xs) c,List.foldlM_cons]
  change ((f b x).run c >>= fun (a,d) =>
    (xs.foldlM (fun b x => (f b x).spec (f b x).initial) a).run d) = _
  simp_rw [foldl_run]

/-- Iterative traversal with a reversed accumulator. -/
def traverseAcc (p : X → Sampler A) (acc : List A) (xs : List X) : Sampler (List A) :=
  map List.reverse (foldl (fun acc x => map (fun a => a::acc) (p x)) acc xs)

theorem traverseAcc_run (p : X → Sampler A) (acc : List A) (xs : List X) (c : Cursor) :
    (traverseAcc p acc xs).run c =
      ((traverse p xs).run c).map (fun (as,d) => (acc.reverse ++ as,d)) := by
  induction xs generalizing acc c with
  | nil =>
    simp only [traverseAcc,map,run_bind,foldl_run,traverse,run_pure]
    change some (acc.reverse,c) = some (acc.reverse ++ [],c)
    rw [List.append_nil]
  | cons x xs ih =>
    have he : (traverseAcc p acc (x::xs)).run c =
        ((p x).run c >>= fun (a,d) => (traverseAcc p (a::acc) xs).run d) := by
      simp only [traverseAcc,map,run_bind,foldl_run_cons,run_pure]
      cases h : (p x).run c with
      | none => rfl
      | some z => cases z; rfl
    rw [he]
    simp only [traverse,map,pair,run_bind,run_pure]
    cases h : (p x).run c with
    | none => rfl
    | some z =>
      obtain ⟨a,d⟩ := z
      change (traverseAcc p (a::acc) xs).run d = _
      rw [ih]
      cases htail : (traverse p xs).run d with
      | none => simp [htail]
      | some z =>
        obtain ⟨as,e⟩ := z
        simp [htail,List.reverse_cons,List.append_assoc]

/-- Stack-safe product traversal, with the same tape law as ordinary binds. -/
def traverseFold (p : X → Sampler A) (xs : List X) : Sampler (List A) :=
  traverseAcc p [] xs

theorem traverseFold_run (p : X → Sampler A) (xs : List X) (c : Cursor) :
    (traverseFold p xs).run c = (traverse p xs).run c := by
  rw [traverseFold,traverseAcc_run]
  cases h : (traverse p xs).run c with
  | none => rfl
  | some z => cases z; rfl

theorem traverseFold_law (p : X → Sampler A) (xs : List X) :
    (traverseFold p xs).law = (traverse p xs).law := by
  unfold law
  congr 1
  funext tape
  unfold logical
  rw [traverseFold_run]

theorem traverseM_sampler (p : X → Sampler A) (xs : List X) :
    traverseM p xs = traverse p xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change map (fun (a,as) => a::as) (pair (p x) (traverseM p xs)) =
      map (fun (a,as) => a::as) (pair (p x) (traverse p xs))
    rw [ih]

theorem traverse_map (p : Y → Sampler A) (f : X → Y) (xs : List X) :
    traverse p (xs.map f) = traverse (p ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,traverse,ih,Function.comp_apply]

theorem map_id (p : Sampler A) : (map id p).logical = p.logical := by
  funext xs
  unfold logical map
  rw [run_bind]
  cases p.run (cursor xs) with
  | none => rfl
  | some z => cases z; rfl

/-- On finite refill input, return the unused part of the current
    buffer and the chunks not yet fetched, separately. -/
def replayOne (p : Sampler A) (xs : List Byte) :
    List (List Byte) → Option (A × (List Byte × List (List Byte)))
  | [] => (p.logical xs).map fun (a,rest) => (a,(rest,[]))
  | chunk::chunks =>
    match p.logical xs with
    | some (a,rest) => some (a,(rest,chunk::chunks))
    | none => replayOne p (xs++chunk) chunks

theorem replayOne_eq (p : Sampler A) (xs : List Byte) (chunks : List (List Byte)) :
    (replayOne p xs chunks).map (fun (a,rest,more) => (a,rest++more.flatten)) =
      p.logical (xs++chunks.flatten) := by
  induction chunks generalizing xs with
  | nil => cases h : p.logical xs <;> simp [replayOne,h]
  | cons chunk chunks ih =>
    cases h : p.logical xs with
    | none => simp [replayOne,h,ih,List.append_assoc]
    | some z =>
      obtain ⟨a,rest⟩ := z
      rw [replayOne,h,p.extend h]
      rfl

/-- Shared traversal of independent scalar draws. The state in the
    finite interpreter is an entropy buffer and unread chunks; the
    state in the runtime interpreter is the packed cursor. -/
def traverseWith [Monad M] (draw : X → S → M (A × S)) :
    List X → S → M (List A × S)
  | [], s => Pure.pure ([],s)
  | x::xs, s => do
    let (a,t) ← draw x s
    let (as,u) ← traverseWith draw xs t
    return (a::as,u)

def replayTraverse (p : X → Sampler A) (xs : List X)
    (buf : List Byte) (chunks : List (List Byte)) :
    Option (List A × (List Byte × List (List Byte))) :=
  traverseWith (fun x s => replayOne (p x) s.1 s.2) xs (buf,chunks)

private theorem traverse_logical_cons (p : X → Sampler A) (x : X)
    (xs : List X) (tape : List Byte) :
    (traverse p (x::xs)).logical tape =
      ((p x).logical tape >>= fun (a,rest) =>
        ((traverse p xs).logical rest >>= fun (as,tail) => some (a::as,tail))) := by
  have hpure {B : Type} (a : B) (tape : List Byte) :
      (pure a).logical tape = some (a,tape) := by
    simp [logical,run_pure,viewResult]
  simp only [traverse,map,pair,logical_bind]
  change (((p x).logical tape >>= fun (a,rest) =>
    ((traverse p xs).logical rest >>= fun (as,tail) => (pure (a,as)).logical tail)) >>=
    fun (z,tail) => (pure (z.1::z.2)).logical tail) = _
  simp_rw [hpure]
  cases h : (p x).logical tape with
  | none => rfl
  | some z =>
    obtain ⟨a,rest⟩ := z
    change (((traverse p xs).logical rest >>= fun (as,tail) => some ((a,as),tail)) >>=
      fun (v,tail) => some (v.1::v.2,tail)) =
      ((traverse p xs).logical rest >>= fun (as,tail) => some (a::as,tail))
    cases (traverse p xs).logical rest <;> rfl

/-- Committing a coordinate before refilling for the next coordinate
    preserves both the complete result and the entire unused suffix.
    In particular the finite-tape law, including its minimal successful
    traces, agrees with the ordinary product sampler. -/
theorem replayTraverse_eq (p : X → Sampler A) (xs : List X)
    (buf : List Byte) (chunks : List (List Byte)) :
    (replayTraverse p xs buf chunks).map (fun (as,rest,more) => (as,rest++more.flatten)) =
      (traverse p xs).logical (buf++chunks.flatten) := by
  induction xs generalizing buf chunks with
  | nil =>
    change some ([],buf++chunks.flatten) =
      viewResult ((pure ([] : List A)).run (cursor (buf++chunks.flatten)))
    simp [run_pure,viewResult]
  | cons x xs ih =>
    rw [traverse_logical_cons,← replayOne_eq (p x) buf chunks]
    change (Option.map (fun (as,rest,more) => (as,rest++more.flatten))
      (replayOne (p x) buf chunks >>= fun (a,s) =>
        (replayTraverse p xs s.1 s.2 >>= fun (as,t) => some (a::as,t)))) = _
    cases h : replayOne (p x) buf chunks with
    | none => rfl
    | some z =>
      obtain ⟨a,rest,more⟩ := z
      change (Option.map (fun (as,tail,later) => (as,tail++later.flatten))
          (replayTraverse p xs rest more >>= fun (as,t) => some (a::as,t))) =
        ((traverse p xs).logical (rest++more.flatten) >>= fun (as,tail) => some (a::as,tail))
      rw [← ih rest more]
      cases replayTraverse p xs rest more <;> rfl

/-- Finite refill execution uses the same state-transformer bind as
    the native release driver. Keep unread chunks as part of the state. -/
abbrev RefillState := List Byte × List (List Byte)
abbrev Refill := StateT RefillState Option

def RefillRefines (r : Refill A) (p : Sampler A) : Prop :=
  ∀ state, (r.run state).map (fun (a,next) => (a,next.1 ++ next.2.flatten)) =
    p.logical (state.1 ++ state.2.flatten)

theorem refillOne_refines (p : Sampler A) :
    RefillRefines (fun state => replayOne p state.1 state.2) p :=
  fun state => replayOne_eq p state.1 state.2

theorem refillTraverse_refines (p : X → Sampler A) (xs : List X) :
    RefillRefines (fun state => replayTraverse p xs state.1 state.2) (traverse p xs) :=
  fun state => replayTraverse_eq p xs state.1 state.2

theorem refillPure_refines (a : A) : RefillRefines (Pure.pure a) (Sampler.pure a) := by
  intro state
  change some (a,state.1 ++ state.2.flatten) = (Sampler.pure a).logical _
  simp [logical,run_pure,viewResult]

/-- Completing one release before starting the next preserves the law and
    the entire unused entropy suffix, also for optimized bulk leaves. -/
theorem refillBind_refines (p : Sampler A) (f : A → Sampler B)
    (r : Refill A) (g : A → Refill B)
    (hp : RefillRefines r p) (hg : ∀ a, RefillRefines (g a) (f a)) :
    RefillRefines (r >>= g) (p.bind f) := by
  intro state
  rw [logical_bind]
  change ((r.run state >>= fun (a,next) => (g a).run next).map
      (fun (b,next) => (b,next.1 ++ next.2.flatten))) =
    (p.logical (state.1 ++ state.2.flatten) >>= fun (a,rest) => (f a).logical rest)
  rw [← hp state]
  cases h : r.run state with
  | none => rfl
  | some z =>
    obtain ⟨a,next⟩ := z
    exact hg a next

/-- The runtime commits scalar results, and never refills for a
    coordinate that has already succeeded. The same traversal is used
    in the finite-refill correspondence above. OS errors remain outside
    the ideal tape model, just as in the scalar buffered driver. -/
def runBufferedTraverse (p : X → Sampler A) (xs : List X)
    (h : IO.FS.Handle) (initial : Cursor) : IO (List A × Cursor) :=
  traverseWith (fun x c => (p x).runBuffered h c) xs initial

end OpenDP.Compact.Sampler
