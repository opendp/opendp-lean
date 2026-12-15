module

public import OpenDP.Metrics

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- A public roster yields one output per key, including empty buckets.
    This separates grouping geometry from the statistic evaluated on a
    complete bucket. -/
def momentGroupMap {A K B : Type} [DecidableEq K] (keys : List K)
    (key : A → K) (f : List A → B) (xs : List A) : List B :=
  keys.map (fun k => f (xs.filter (fun x => key x == k)))

/-- A common key contributes the same value to both output multisets.
    A touched key contributes at most one unmatched value on each side. -/
private theorem momentGroupWitness {K B : Type} (keys : List K)
    (bad : K → Bool) (f g : K → B)
    (h : ∀ k ∈ keys, bad k = false → f k = g k) :
    SymmetricClose (keys.map f) (keys.map g) (2 * (keys.filter bad).length) := by
  induction keys with
  | nil => exact ⟨[],[],[],by simp,by simp,by simp⟩
  | cons k ks ih =>
    obtain ⟨c,a,b,hx,hy,hd⟩ := ih (fun j hj => h j (by simp [hj]))
    cases hk : bad k with
    | false =>
      have he := h k (by simp) hk
      refine ⟨f k :: c,a,b,?_,?_,?_⟩
      · simpa only [List.map_cons,List.cons_append] using hx.cons (f k)
      · simpa only [List.map_cons,List.cons_append,he] using hy.cons (g k)
      · simpa [hk] using hd
    | true =>
      refine ⟨c,f k :: a,g k :: b,?_,?_,?_⟩
      · simp only [List.map_cons]
        exact (hx.cons (f k)).trans (List.perm_middle.symm)
      · simp only [List.map_cons]
        exact (hy.cons (g k)).trans (List.perm_middle.symm)
      · simp only [List.filter_cons,hk,ite_true,List.length_cons]
        omega

/-- Grouping raw row neighbors into a fixed public roster changes at most
    one complete bucket per insertion/deletion. The bucket evaluator must
    respect permutations: a mere order-sensitive list representation
    does not satisfy multiset adjacency at distance zero. -/
theorem momentGroupMap_close {A K B : Type} [DecidableEq K]
    (keys : List K) (hkeys : keys.Nodup) (key : A → K)
    (f : List A → B) (hf : ∀ xs ys, xs.Perm ys → f xs = f ys)
    (xs ys : List A) (d : Nat) (hxy : SymmetricClose xs ys d) :
    SymmetricClose (momentGroupMap keys key f xs)
      (momentGroupMap keys key f ys) (2*d) := by
  obtain ⟨c,a,b,hx,hy,hd⟩ := hxy
  let touched := (a ++ b).map key
  let bad (k : K) : Bool := decide (k ∈ touched)
  have hcount : (keys.filter bad).length ≤ touched.length := by
    have hn := hkeys.filter bad
    apply hn.length_le_of_subset
    intro k hk
    exact of_decide_eq_true (List.mem_filter.mp hk).2
  have hsame (k : K) (_ : k ∈ keys) (hk : bad k = false) :
      f (xs.filter (fun x => key x == k)) =
      f (ys.filter (fun x => key x == k)) := by
    have hnot : k ∉ touched := of_decide_eq_false hk
    have hnil (zs : List A) (hz : ∀ x ∈ zs, x ∈ a ++ b) :
        zs.filter (fun x => key x == k) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hm
      have hmem := List.mem_filter.mp hm
      have he : key x = k := beq_iff_eq.mp hmem.2
      apply hnot
      exact List.mem_map.mpr ⟨x,hz x hmem.1,he⟩
    have ha := hnil a (fun x hx => List.mem_append_left b hx)
    have hb := hnil b (fun x hx => List.mem_append_right a hx)
    have px := hx.filter (fun x => key x == k)
    have py := hy.filter (fun x => key x == k)
    rw [List.filter_append,ha,List.append_nil] at px
    rw [List.filter_append,hb,List.append_nil] at py
    exact hf _ _ (px.trans py.symm)
  apply SymmetricClose.weaken (momentGroupWitness keys bad _ _ hsame)
  have ht : touched.length = a.length + b.length := by simp [touched]
  omega

end OpenDP
