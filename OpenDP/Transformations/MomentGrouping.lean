module

public import OpenDP.Transformations.BoundedVectorSum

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

/-- A roster sum changes only its edited bucket. No assumption that
    the bucket's full diameter is small is needed. -/
theorem momentGroupSum_cons {A K V : Type} [DecidableEq K] [NormedAddCommGroup V]
    (keys : List K) (hk : keys.Nodup) (key : A → K) (f : List A → V)
    (xs : List A) (r : A) :
    (momentGroupMap keys key f (r::xs)).sum - (momentGroupMap keys key f xs).sum =
      if key r ∈ keys then
        f (r :: xs.filter (fun x => key x == key r)) -
          f (xs.filter (fun x => key x == key r))
      else 0 := by
  induction keys with
  | nil => simp [momentGroupMap]
  | cons k ks ih =>
    have hn := List.nodup_cons.mp hk
    have ht := ih hn.2
    by_cases he : key r = k
    · subst k
      have htail : (momentGroupMap ks key f (r::xs)).sum =
          (momentGroupMap ks key f xs).sum :=
        sub_eq_zero.mp (by simpa [hn.1] using ht)
      have hhead : (r::xs).filter (fun x => key x == key r) =
          r :: xs.filter (fun x => key x == key r) := by simp
      change f ((r::xs).filter (fun x => key x == key r)) +
        (momentGroupMap ks key f (r::xs)).sum -
        (f (xs.filter (fun x => key x == key r)) + (momentGroupMap ks key f xs).sum) = _
      rw [hhead,htail]
      simp only [List.mem_cons,true_or,ite_true]
      abel
    · have hhead : (r::xs).filter (fun x => key x == k) =
          xs.filter (fun x => key x == k) := by simp [he]
      change f ((r::xs).filter (fun x => key x == k)) +
        (momentGroupMap ks key f (r::xs)).sum -
        (f (xs.filter (fun x => key x == k)) + (momentGroupMap ks key f xs).sum) = _
      rw [hhead,show ∀ a b c : V, a+b-(a+c) = b-c from fun a b c => by abel]
      simpa only [List.mem_cons,he,false_or] using ht

/-- Lift a permutation-invariant dataset statistic's single-record insertion
    bound through a multiset edit witness. Intermediate datasets need only
    satisfy the individual record predicate, not an exact-size constraint. -/
theorem momentDatasetEdit_close {A V : Type} [NormedAddCommGroup V]
    (F : List A → V) (valid : A → Prop) (C : ℝ) (hC : 0 ≤ C)
    (hp : ∀ as bs, as.Perm bs → F as = F bs)
    (hs : ∀ r zs, valid r → (∀ x ∈ zs, valid x) → ‖F (r::zs)-F zs‖ ≤ C)
    (xs ys : List A) (d : Nat) (hx : ∀ x ∈ xs, valid x)
    (hy : ∀ y ∈ ys, valid y) (hxy : SymmetricClose xs ys d) :
    ‖F xs-F ys‖ ≤ (d : ℝ)*C := by
  have happ (as cs : List A) (ha : ∀ x ∈ as, valid x) (hc : ∀ x ∈ cs, valid x) :
      ‖F (as++cs)-F cs‖ ≤ (as.length : ℝ)*C := by
    induction as with
    | nil => simp
    | cons r as ih =>
      have htail := ih (fun x hx => ha x (by simp [hx]))
      have hlocal := hs r (as++cs) (ha r (by simp)) (fun x hx => by
        rcases List.mem_append.mp hx with h | h
        · exact ha x (by simp [h])
        · exact hc x h)
      change ‖F (r::(as++cs))-F cs‖ ≤ _
      rw [show F (r::(as++cs))-F cs =
        (F (r::(as++cs))-F (as++cs))+(F (as++cs)-F cs) by abel]
      exact (norm_add_le _ _).trans (by
        simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
        linarith)
  obtain ⟨c,a,b,px,py,hd⟩ := hxy
  have hc : ∀ x ∈ c, valid x := fun x hx' => hx x (px.mem_iff.mpr (by simp [hx']))
  have ha := happ a c (fun x hx' => hx x (px.mem_iff.mpr (by simp [hx']))) hc
  have hb := happ b c (fun x hy' => hy x (py.mem_iff.mpr (by simp [hy']))) hc
  have hpx : F xs = F (a++c) := hp _ _ (px.trans List.perm_append_comm)
  have hpy : F ys = F (b++c) := hp _ _ (py.trans List.perm_append_comm)
  change ‖F xs-F ys‖ ≤ _
  rw [hpx,hpy,show F (a++c)-F (b++c) =
    (F (a++c)-F c)+(F c-F (b++c)) by abel]
  calc
    _ ≤ ‖F (a++c)-F c‖+‖F c-F (b++c)‖ := norm_add_le _ _
    _ ≤ (a.length : ℝ)*C+(b.length : ℝ)*C := by
      rw [norm_sub_rev (F c) (F (b++c))]
      exact add_le_add ha hb
    _ ≤ (d : ℝ)*C := by
      rw [← add_mul,← Nat.cast_add]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hC


/-- Lift a per-bucket insertion certificate to multiset row adjacency.
    The common witness is traversed without requiring an intermediate
    dataset to satisfy a public exact-size constraint. -/
theorem momentGroupSum_close {A K V : Type} [DecidableEq K] [NormedAddCommGroup V]
    (keys : List K) (hk : keys.Nodup) (key : A → K) (f : List A → V)
    (valid : A → Prop) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ xs ys, xs.Perm ys → f xs = f ys)
    (hstep : ∀ r xs, valid r → (∀ x ∈ xs, valid x) → key r ∈ keys →
      ‖f (r::xs) - f xs‖ ≤ C)
    (xs ys : List A) (d : Nat)
    (hx : ∀ x ∈ xs, valid x) (hy : ∀ y ∈ ys, valid y)
    (hxy : SymmetricClose xs ys d) :
    ‖(momentGroupMap keys key f xs).sum - (momentGroupMap keys key f ys).sum‖ ≤
      (d : ℝ)*C := by
  let F (zs : List A) := (momentGroupMap keys key f zs).sum
  have hp (as bs : List A) (h : as.Perm bs) : F as = F bs := by
    unfold F momentGroupMap
    congr 1
    exact List.map_congr_left (fun k _ => hf _ _ (h.filter (fun x => key x == k)))
  have hs (r : A) (zs : List A) (hr : valid r) (hz : ∀ x ∈ zs, valid x) :
      ‖F (r::zs)-F zs‖ ≤ C := by
    change ‖(momentGroupMap keys key f (r::zs)).sum -
      (momentGroupMap keys key f zs).sum‖ ≤ C
    rw [momentGroupSum_cons keys hk key f zs r]
    split
    next h =>
      exact hstep r _ hr (fun x hx => hz x (List.mem_filter.mp hx).1) h
    next _ => simpa using hC
  exact momentDatasetEdit_close F valid C hC hp hs xs ys d hx hy hxy

end OpenDP
