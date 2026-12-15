module

public import OpenDP.Domains
public import OpenDP.Samplers.Uniform

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

/-- Independent exact rational inclusion decisions, one per record position. -/
def poissonMask (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (n : Nat) : Sampler (List Bool) :=
  Sampler.traverse (fun _ : Unit => Sampler.bernoulli num den hd hn)
    (List.replicate n ())

theorem poissonMask_normalized (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (n : Nat) : (poissonMask num den hd hn n).Normalized :=
  composition_normalized _ _ (fun _ _ => Sampler.bernoulli_normalized num den hd hn)

/-- A mask has the product of its independent inclusion probabilities,
    and masks of any other length have probability zero. -/
theorem poissonMask_law (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (n : Nat) (bs : List Bool) :
    (poissonMask num den hd hn n).law bs =
      if bs.length = n then
        (bs.map (Sampler.bernoulli num den hd hn).law).prod else 0 := by
  classical
  induction n generalizing bs with
  | zero =>
    cases bs <;> simp [poissonMask,Sampler.traverse_nil,Sampler.law_pure]
  | succ n ih =>
    have hs : (poissonMask num den hd hn (n+1)).law =
        (Sampler.map (fun (b,cs) => b::cs)
          (Sampler.pair (Sampler.bernoulli num den hd hn)
            (poissonMask num den hd hn n))).law := by
      unfold poissonMask
      rw [List.replicate_succ,Sampler.traverse_cons]
    rw [hs]
    cases bs with
    | nil =>
      simp [Sampler.map,Sampler.law_bind,Sampler.law_pure]
    | cons b bs =>
      rw [Sampler.map,Sampler.law_bind,tsum_eq_single (b,bs)]
      · rw [Sampler.law_pure,ite_eq_left rfl,mul_one,Sampler.pair_law,ih]
        by_cases h : bs.length = n <;> simp [h]
      · rintro ⟨c,cs⟩ h
        have he : b::bs ≠ c::cs := by
          intro he
          simp only [List.cons.injEq] at he
          exact h (Prod.ext he.1.symm he.2.symm)
        simp [Sampler.law_pure,he]

/-- The mask refers to positions, not record values. Duplicate records are
    sampled independently, and selected records retain their input order. -/
def selectMask : List A → List Bool → List A
  | x::xs, b::bs => if b then x::selectMask xs bs else selectMask xs bs
  | _, _ => []

theorem selectMask_mem (xs : List A) (bs : List Bool) (a : A)
    (h : a ∈ selectMask xs bs) : a ∈ xs := by
  induction xs generalizing bs with
  | nil => simp [selectMask] at h
  | cons x xs ih =>
    cases bs with
    | nil => simp [selectMask] at h
    | cons b bs =>
      cases b with
      | false =>
        exact List.mem_cons_of_mem _ (ih bs (by simpa [selectMask] using h))
      | true =>
        rcases List.mem_cons.mp (show a ∈ x::selectMask xs bs from by
          simpa [selectMask] using h) with he | ht
        · exact List.mem_cons.mpr (Or.inl he)
        · exact List.mem_cons_of_mem _ (ih bs ht)

/-- Native reference Poisson sampling, using the canonical resumable
    traversal and no additional randomness interface. -/
def poissonSample (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (xs : List A) : Sampler (List A) :=
  Sampler.map (selectMask xs) (poissonMask num den hd hn xs.length)

theorem poissonSample_normalized (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (xs : List A) : (poissonSample num den hd hn xs).Normalized :=
  Sampler.map_normalized _ _ (poissonMask_normalized num den hd hn xs.length)

/-- Sum over all masks producing the same list, including collisions
    caused by duplicate records. -/
theorem poissonSample_law (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (xs ys : List A) :
    (poissonSample num den hd hn xs).law ys =
      Law.push (poissonMask num den hd hn xs.length).law (selectMask xs) ys := by
  rw [poissonSample,Sampler.map_law_push]

/-- Poisson sampling preserves element membership, but not fixed size. -/
theorem poissonSample_member [Domain D] (domain : VectorDomain D)
    (hsize : domain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (xs ys : List (Domain.Carrier D)) (hx : Domain.member domain xs)
    (hy : (poissonSample num den hd hn xs).law ys ≠ 0) :
    Domain.member domain ys := by
  classical
  refine ⟨by simp [hsize],?_⟩
  intro a ha
  apply hx.2 a
  by_contra hnot
  apply hy
  rw [poissonSample_law]
  unfold Law.push
  apply tsum_eq_zero_iff.mpr
  intro bs
  have he : selectMask xs bs ≠ ys := by
    intro he
    exact hnot (selectMask_mem xs bs a (he.symm ▸ ha))
  simp [he]

/-- Every successful buffered sample belongs to the original variable-size
    population domain. The driver's finite trace has positive ideal mass. -/
theorem poissonSample_buffered_member [Domain D] (domain : VectorDomain D)
    (hsize : domain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (xs ys : List (Domain.Carrier D)) (hx : Domain.member domain xs)
    {c d : Compact.Cursor} {chunks : List ByteArray}
    (h : Sampler.BufferedRun (poissonSample num den hd hn xs)
      (poissonSample num den hd hn xs).initial c chunks ys d) :
    Domain.member domain ys := by
  let p := poissonSample num den hd hn xs
  have he : p.logical (c.view ++ (chunks.map fun b =>
      (⟨b,0,Nat.zero_le _⟩ : Compact.Cursor).view).flatten) = some (ys,d.view) :=
    h.sound
  obtain ⟨used,_,ht⟩ := p.logical_causal _ ys d.view he
  let u : Sampling.Trace p.logical ys := ⟨used,by simpa using ht []⟩
  apply poissonSample_member domain hsize num den hd hn xs ys hx
  intro hz
  have hw : Sampling.weight u.val = 0 := (tsum_eq_zero_iff.mp hz) u
  simp [Sampling.weight] at hw

end OpenDP
