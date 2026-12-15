module

public import OpenDP.Samplers

@[expose] public section

namespace OpenDP.Compact.Sampler

open OpenDP.Sampling (Byte)

set_option warningAsError true

/-- The ordinary product sampler, generalized to different scalar
    samplers at each coordinate. Its law is the existing product law. -/
private def traverseSpec {X : Type u} (p : X → Sampler A) : List X → Sampler (List A)
  | [] => pure []
  | x::xs => map (fun (a,as) => a::as) (pair (p x) (traverseSpec p xs))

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
private def traverseAcc (p : X → Sampler A) (acc : List A) (xs : List X) : Sampler (List A) :=
  map List.reverse (foldl (fun acc x => map (fun a => a::acc) (p x)) acc xs)

private theorem traverseAcc_run (p : X → Sampler A) (acc : List A) (xs : List X) (c : Cursor) :
    (traverseAcc p acc xs).run c =
      ((traverseSpec p xs).run c).map (fun (as,d) => (acc.reverse ++ as,d)) := by
  induction xs generalizing acc c with
  | nil =>
    simp only [traverseAcc,map,run_bind,foldl_run,traverseSpec,run_pure]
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
    simp only [traverseSpec,map,pair,run_bind,run_pure]
    cases h : (p x).run c with
    | none => rfl
    | some z =>
      obtain ⟨a,d⟩ := z
      change (traverseAcc p (a::acc) xs).run d = _
      rw [ih]
      cases htail : (traverseSpec p xs).run d with
      | none => simp [htail]
      | some z =>
        obtain ⟨as,e⟩ := z
        simp [htail,List.reverse_cons,List.append_assoc]

private theorem traverseAcc_initial (p : X → Sampler A) (xs : List X) (c : Cursor) :
    (traverseAcc p [] xs).run c = (traverseSpec p xs).run c := by
  rw [traverseAcc_run]
  cases h : (traverseSpec p xs).run c with
  | none => rfl
  | some z => cases z; rfl

private theorem traverseSpec_map {X : Type u} {Y : Type v}
    (p : Y → Sampler A) (f : X → Y) (xs : List X) :
    traverseSpec p (xs.map f) = traverseSpec (p ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,traverseSpec,ih,Function.comp_apply]

/-- Store only small indices in the checkpoint state. The input array may
    contain values in any universe, including verified measurements. -/
@[no_expose] def traverse {X : Type u} (p : X → Sampler A) (xs : List X) : Sampler (List A) :=
  let arr := xs.toArray
  traverseAcc (fun i : Fin xs.length => p (arr[i.val]'(by simp [arr])))
    [] (List.finRange xs.length)

private theorem traverseSpec_run {X : Type u} (p : X → Sampler A) (xs : List X) (c : Cursor) :
    (traverse p xs).run c = (traverseSpec p xs).run c := by
  unfold traverse
  rw [traverseAcc_initial]
  let f := fun i : Fin xs.length => xs.toArray[i.val]'(by simp)
  change (traverseSpec (p ∘ f) (List.finRange xs.length)).run c = _
  rw [← traverseSpec_map]
  have he : (List.finRange xs.length).map f = xs := by
    simp [f,List.finRange,Function.comp_def]
  rw [he]

/-- Mapping input coordinates before traversal preserves its exact execution. -/
theorem traverse_map_run {X : Type u} {Y : Type v}
    (p : Y → Sampler A) (f : X → Y) (xs : List X) (c : Cursor) :
    (traverse p (xs.map f)).run c = (traverse (p ∘ f) xs).run c := by
  rw [traverseSpec_run,traverseSpec_run,traverseSpec_map]

private theorem traverseSpec_law (p : X → Sampler A) (xs : List X) :
    (traverse p xs).law = (traverseSpec p xs).law := by
  unfold law
  congr 1
  funext tape
  unfold logical
  rw [traverseSpec_run]

theorem traverse_run_nil (p : X → Sampler A) (c : Cursor) :
    (traverse p []).run c = (pure ([] : List A)).run c := by
  rw [traverseSpec_run]
  rfl

theorem traverse_nil (p : X → Sampler A) :
    (traverse p []).law = (pure ([] : List A)).law := by
  rw [traverseSpec_law]
  rfl

/-- The public traversal executes a head release followed by the tail,
    without exposing its internal checkpoint representation. -/
theorem traverse_run_cons (p : X → Sampler A) (x : X) (xs : List X) (c : Cursor) :
    (traverse p (x::xs)).run c =
      (map (fun (a,as) => a::as) (pair (p x) (traverse p xs))).run c := by
  simp only [traverseSpec_run,traverseSpec,map,pair,run_bind,run_pure]

/-- Successful sequential releases have the same finite-tape meaning as
    optimized flat traversal, including the unconsumed suffix. -/
theorem traverse_logical_cons (p : X → Sampler A) (x : X) (xs : List X)
    (tape more : List Byte) (a : A) (as : List A) (rest final : List Byte)
    (h : (p x).logical tape = some (a,rest))
    (ht : (traverse p xs).logical (rest ++ more) = some (as,final)) :
    (traverse p (x::xs)).logical (tape ++ more) = some (a::as,final) := by
  have he : (traverse p (x::xs)).logical =
      (map (fun (a,as) => a::as) (pair (p x) (traverse p xs))).logical := by
    funext tape
    exact congrArg viewResult (traverse_run_cons p x xs (cursor tape))
  rw [he]
  simp only [map,pair,logical_bind]
  change (((p x).logical (tape ++ more) >>=
      fun (b,tail) => ((traverse p xs).logical tail >>= fun (bs,s) =>
        (pure (b,bs)).logical s)) >>= fun (ab,s) =>
          (pure (ab.1::ab.2)).logical s) = _
  rw [(p x).extend h more]
  change (((traverse p xs).logical (rest ++ more) >>= fun (bs,s) =>
      (pure (a,bs)).logical s) >>= fun (ab,s) =>
        (pure (ab.1::ab.2)).logical s) = _
  rw [ht]
  change (((pure (a,as)).logical final) >>= fun (ab,s) =>
    (pure (ab.1::ab.2)).logical s) = _
  have hp : (pure (a,as)).logical final = some ((a,as),final) := by
    change some ((a,as),(cursor final).view) = _
    rw [view_cursor]
  rw [hp]
  change some (a::as,(cursor final).view) = _
  rw [view_cursor]

/-- A finite replay is a specialization of the successful traversal theorem. -/
theorem traverse_replay_cons (p : X → Sampler A) (x : X) (xs : List X)
    (buf : List Byte) (chunks more : List (List Byte))
    (a : A) (as : List A) (rest final : List Byte)
    (h : (p x).replay buf chunks = some (a,rest))
    (ht : (traverse p xs).replay rest more = some (as,final)) :
    (traverse p (x::xs)).replay buf (chunks ++ more) = some (a::as,final) := by
  rw [replay_eq] at h ht ⊢
  rw [List.flatten_append,← List.append_assoc]
  exact traverse_logical_cons p x xs _ _ a as rest final h ht

theorem traverse_cons (p : X → Sampler A) (x : X) (xs : List X) :
    (traverse p (x::xs)).law =
      (map (fun (a,as) => a::as) (pair (p x) (traverse p xs))).law := by
  unfold law
  congr 1
  funext tape
  unfold logical
  rw [traverseSpec_run]
  simp only [traverseSpec,map,pair,run_bind,run_pure,traverseSpec_run]

theorem traverse_singleton (p : X → Sampler A) (x : X) :
    (traverse p [x]).law = (map (fun a => [a]) (p x)).law := by
  rw [traverseSpec_law]
  unfold law
  congr 1
  funext xs
  unfold logical
  simp only [traverseSpec,map,pair,run_bind,run_pure]
  cases (p x).run (cursor xs) with
  | none => rfl
  | some z => cases z; rfl

theorem map_id (p : Sampler A) : (map id p).logical = p.logical := by
  funext xs
  unfold logical map
  rw [run_bind]
  cases p.run (cursor xs) with
  | none => rfl
  | some z => cases z; rfl

end OpenDP.Compact.Sampler
