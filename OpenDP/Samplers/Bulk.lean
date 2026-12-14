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

end OpenDP.Compact.Sampler
