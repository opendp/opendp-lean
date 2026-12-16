module

public import OpenDP.Transformations.MomentPairProgram
public import OpenDP.Transformations.MomentPersonCalendar

@[expose] public section

namespace OpenDP

open scoped BigOperators
set_option warningAsError true

abbrev MomentLagRow := Nat × MomentPairObservation

def MomentLagAtom.valid (features : Nat) (a : MomentLagAtom) : Bool :=
  a.divisor != .dataset && (a.divisor != .key || a.key.isSome) && (a.left ++ a.right).all (· < features)

def momentLagSelect {A : Type} (rows : List A) : Option A :=
  match rows with
  | [r] => some r
  | _ => none

theorem momentLagSelect_mem {A : Type} {rows : List A} {r : A}
    (h : momentLagSelect rows = some r) : r ∈ rows := by
  cases rows with
  | nil => simp [momentLagSelect] at h
  | cons x xs => cases xs <;> simp_all [momentLagSelect]

def MomentLagAtom.contract (a : MomentLagAtom) (x y : MomentPairObservation) : Rat :=
  if a.key.all (fun k => x.key k == y.key k) then
    (a.left.map x.value).prod * (a.right.map y.value).prod
  else 0

abbrev MomentLagEdge := MomentPairObservation × MomentPairObservation

def momentLagForward (bucket : Nat → List MomentPairObservation) (t : Nat) : Option MomentLagEdge := do
  return (← momentLagSelect (bucket t),← momentLagSelect (bucket (t+1)))

def MomentLagAtom.sample (a : MomentLagAtom) (bucket : Nat → List MomentPairObservation)
    (r : MomentLagRow) : Rat :=
  match momentLagSelect (bucket r.1), momentLagSelect (bucket (r.1+1)) with
  | some x, some y => a.contract x y
  | _,_ => 0

/-- Keep every source row for mass accounting and attach at most one
    forward edge. All selected contractions share this traversal. -/
def momentLagPrepare (rows : List MomentLagRow) :
    List (MomentPairObservation × Option MomentLagEdge) :=
  let byTime := momentKeyBuckets rows
  rows.map fun (t,r) => (r,momentLagForward (fun j => byTime[j]?.getD []) t)

def MomentLagAtom.preparedSamples (a : MomentLagAtom)
    (rows : List (MomentPairObservation × Option MomentLagEdge)) : List (Nat × Rat) :=
  rows.map fun (r,edge) => (a.key.elim 0 r.key,
    edge.elim 0 (fun (x,y) => a.contract x y))

def MomentLagAtom.samples (a : MomentLagAtom) (rows : List MomentLagRow) : List (Nat × Rat) :=
  a.preparedSamples (momentLagPrepare rows)

theorem MomentLagAtom.samples_eq (a : MomentLagAtom) (rows : List MomentLagRow) :
    a.samples rows = rows.map (fun r =>
      (a.key.elim 0 r.2.key,a.sample (fun j => momentKeyBucket j rows) r)) := by
  simp only [MomentLagAtom.samples,MomentLagAtom.preparedSamples,momentLagPrepare,
    momentKeyBuckets_getD,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro r _
  simp only [MomentLagAtom.sample,momentLagForward]
  cases momentLagSelect (momentKeyBucket r.1 rows) <;>
    cases momentLagSelect (momentKeyBucket (r.1+1) rows) <;> rfl

theorem momentLagBucket_mem {A : Type} {rows : List (Nat × A)} {t : Nat} {x : A}
    (hx : x ∈ momentKeyBucket t rows) : (t,x) ∈ rows := by
  obtain ⟨⟨k,y⟩,hr,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hm,he⟩ := List.mem_filter.mp hr
  simp only [decide_eq_true_eq] at he
  rwa [← he]

theorem momentLagPrepare_endpoints {rows : List MomentLagRow} {r x y : MomentPairObservation}
    (h : (r,some (x,y)) ∈ momentLagPrepare rows) :
    (∃ t, (t,x) ∈ rows) ∧ ∃ t, (t,y) ∈ rows := by
  obtain ⟨⟨t,w⟩,_,he⟩ := List.mem_map.mp h
  have he' := congrArg Prod.snd he
  simp only [momentLagForward,momentKeyBuckets_getD] at he'
  cases hx : momentLagSelect (momentKeyBucket t rows) <;>
    cases hy : momentLagSelect (momentKeyBucket (t+1) rows) <;>
    simp [hx,hy] at he'
  obtain ⟨rfl,rfl⟩ := he'
  exact ⟨⟨t,momentLagBucket_mem (momentLagSelect_mem hx)⟩,
    ⟨t+1,momentLagBucket_mem (momentLagSelect_mem hy)⟩⟩

def momentLagEdgeMatrix {p : Nat} (key : Option Nat)
    (left right : MomentPairObservation → Fin p → Rat) (edge : Option MomentLagEdge)
    (i : Fin (p*p)) : Rat :=
  edge.elim 0 fun (x,y) =>
    if key.all (fun k => x.key k == y.key k) then
      momentOuterProduct (left x) (right y) i + momentOuterProduct (left y) (right x) i
    else 0

def momentLagMatrix {p : Nat} (rows : List MomentLagRow) (key : Option Nat)
    (left right : MomentPairObservation → Fin p → Rat) (i : Fin (p*p)) : Rat :=
  ((momentLagPrepare rows).map (fun r => momentLagEdgeMatrix key left right r.2 i)).sum

set_option maxHeartbeats 800000 in
/-- Each source has at most one forward edge. Adding its transpose
    costs at most two outer products. -/
theorem momentLagFrobenius {p : Nat} (rows : List MomentLagRow) (key : Option Nat)
    (left right : MomentPairObservation → Fin p → Rat) (L R : Rat) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hl : ∀ x ∈ rows, (List.ofFn (fun j => (left x.2 j)^2)).sum ≤ L^2)
    (hr : ∀ x ∈ rows, (List.ofFn (fun j => (right x.2 j)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentLagMatrix rows key left right i)^2)).sum ≤ (2*rows.length*L*R)^2 := by
  have hC : 0 ≤ 2*L*R := by positivity
  have hb (e : MomentPairObservation × Option MomentLagEdge) (hm : e ∈ momentLagPrepare rows) :
      (List.ofFn (fun i => (momentLagEdgeMatrix key left right e.2 i)^2)).sum ≤ (2*L*R)^2 := by
    obtain ⟨source,edge⟩ := e
    cases edge with
    | none => simpa [momentLagEdgeMatrix] using sq_nonneg (2*L*R)
    | some edge =>
      obtain ⟨x,y⟩ := edge
      obtain ⟨⟨tx,hx⟩,⟨ty,hy⟩⟩ := momentLagPrepare_endpoints hm
      by_cases he : key.all (fun k => x.key k == y.key k) = true
      · let outer (b : Bool) := if b then momentOuterProduct (left x) (right y)
          else momentOuterProduct (left y) (right x)
        have h (b : Bool) (_ : b ∈ [true,false]) :
            (List.ofFn (fun i => (outer b i)^2)).sum ≤ (L*R)^2 := by
          cases b
          · exact momentOuterProduct_energy _ _ _ _ (hl _ hy) (hr _ hx)
          · exact momentOuterProduct_energy _ _ _ _ (hl _ hx) (hr _ hy)
        have hs := momentSumEnergy_le [true,false] outer (fun _ => L*R)
          (fun _ _ => mul_nonneg hL hR) h
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,outer,
          ite_true,ite_false,Bool.false_eq_true] at hs
        simp only [momentLagEdgeMatrix,Option.elim_some,he,ite_true]
        convert hs using 1
        ring
      · simpa [momentLagEdgeMatrix,he] using sq_nonneg (2*L*R)
  have hs := momentSumEnergy_le (momentLagPrepare rows)
    (fun r => momentLagEdgeMatrix key left right r.2) (fun _ => 2*L*R) (fun _ _ => hC) hb
  have hlen : (momentLagPrepare rows).length = rows.length := by simp [momentLagPrepare]
  rw [List.map_const',List.sum_replicate,nsmul_eq_mul,hlen,
    show (rows.length : Rat)*(2*L*R) = 2*rows.length*L*R by ring] at hs
  exact hs

theorem momentLagFrobenius_person {p : Nat} (rows : List MomentLagRow) (key : Option Nat)
    (left right : MomentPairObservation → Fin p → Rat) (L R : Rat) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hl : ∀ x ∈ rows, (List.ofFn (fun j => (left x.2 j)^2)).sum ≤ L^2)
    (hr : ∀ x ∈ rows, (List.ofFn (fun j => (right x.2 j)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentLagMatrix rows key left right i / (rows.length : Rat))^2)).sum ≤
      (2*L*R)^2 := by
  by_cases hz : rows.length = 0
  · simpa [hz] using sq_nonneg (2*L*R)
  · have hp : 0 < (rows.length : Rat) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    have hs := momentLagFrobenius rows key left right L R hL hR hl hr
    rw [List.sum_ofFn] at hs ⊢
    simp_rw [div_pow,← Finset.sum_div]
    apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
    convert hs using 1
    ring

def momentLagAverage (xs : List Rat) : Rat := xs.sum / (xs.length : Rat)

def momentLagKeyAverage (rows : List (Nat × Rat)) : Rat :=
  ((momentKeyBuckets rows).toList.map (fun r => momentLagAverage r.2)).sum

theorem momentLagKeyAverage_eq (rows : List (Nat × Rat)) :
    momentLagKeyAverage rows =
      (((rows.map Prod.fst).dedup).map (fun k => momentLagAverage (momentKeyBucket k rows))).sum := by
  let m := momentKeyBuckets rows
  rw [← ((momentKeyBuckets_keys rows).map (fun k => momentLagAverage (momentKeyBucket k rows))).sum_eq]
  unfold momentLagKeyAverage
  rw [← Std.TreeMap.map_fst_toList_eq_keys]
  simp only [List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro r hr
  have he : m[r.1]? = some r.2 := by
    rw [← Std.TreeMap.mem_toList_iff_getElem?_eq_some]
    exact hr
  change momentLagAverage r.2 = momentLagAverage (momentKeyBucket r.1 rows)
  rw [← momentKeyBuckets_getD,show (momentKeyBuckets rows)[r.1]? = some r.2 from he]
  rfl

def MomentLagAtom.reduce (a : MomentLagAtom) (samples : List (List (Nat × Rat))) : Rat :=
  match a.divisor with
  | .none => (samples.flatten.map Prod.snd).sum
  | .person => (samples.map fun rows => momentLagAverage (rows.map Prod.snd)).sum
  | .key => momentLagKeyAverage samples.flatten
  | .dataset => momentLagAverage (samples.flatten.map Prod.snd)

def MomentLagAtom.value (a : MomentLagAtom) (units : List (List MomentLagRow)) : Rat :=
  a.reduce (units.map a.samples)

def momentLagRequestValue (r : MomentLagRequest) (units : List (List MomentLagRow)) : Rat :=
  (r.map (fun (q,a) => q*a.value units)).sum

def momentLagPreparedValue (r : MomentLagRequest)
    (units : List (List (MomentPairObservation × Option MomentLagEdge))) : Rat :=
  (r.map (fun (q,a) => q*a.reduce (units.map a.preparedSamples))).sum

theorem momentLagPreparedValue_eq (r : MomentLagRequest) (units : List (List MomentLagRow)) :
    momentLagPreparedValue r (units.map momentLagPrepare) = momentLagRequestValue r units := by
  simp only [momentLagPreparedValue,momentLagRequestValue,MomentLagAtom.value,
    List.map_map,Function.comp_def]
  rfl

theorem momentLagKeyAverage_perm {xs ys : List (Nat × Rat)} (h : xs.Perm ys) :
    momentLagKeyAverage xs = momentLagKeyAverage ys := by
  rw [momentLagKeyAverage_eq,momentLagKeyAverage_eq]
  rw [((h.map Prod.fst).dedup.map (fun k => momentLagAverage (momentKeyBucket k xs))).sum_eq]
  congr 1
  apply List.map_congr_left
  intro k _
  have hp : (momentKeyBucket k xs).Perm (momentKeyBucket k ys) :=
    by
      unfold momentKeyBucket
      exact (h.filter (fun r : Nat × Rat => decide (r.1 = k))).map Prod.snd
  exact congrArg₂ (fun x y : Rat => x / y) hp.sum_eq (by rw [hp.length_eq])

theorem MomentLagAtom.perm (a : MomentLagAtom) {xs ys : List (List MomentLagRow)}
    (h : xs.Perm ys) : a.value xs = a.value ys := by
  cases ha : a.divisor with
  | none => simpa only [MomentLagAtom.value,MomentLagAtom.reduce,ha] using ((h.map a.samples).flatten.map Prod.snd).sum_eq
  | person =>
    simpa only [MomentLagAtom.value,MomentLagAtom.reduce,ha,List.map_map,Function.comp_def] using
      (h.map (fun rows => momentLagAverage ((a.samples rows).map Prod.snd))).sum_eq
  | dataset =>
    simp only [MomentLagAtom.value,MomentLagAtom.reduce,ha,momentLagAverage]
    rw [((h.map a.samples).flatten.map Prod.snd).sum_eq,((h.map a.samples).flatten.map Prod.snd).length_eq]
  | key =>
    simpa only [MomentLagAtom.value,MomentLagAtom.reduce,ha] using momentLagKeyAverage_perm (h.map a.samples).flatten

theorem momentLagAverage_bounds (xs : List Rat) (lo hi : Rat)
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (hx : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) :
    lo ≤ momentLagAverage xs ∧ momentLagAverage xs ≤ hi := by
  cases xs with
  | nil => simpa [momentLagAverage] using And.intro hlo hhi
  | cons x xs =>
    have hp : 0 < ((x::xs).length : Rat) := Nat.cast_pos.mpr (by simp)
    constructor
    · apply (le_div_iff₀ hp).mpr
      simpa [mul_comm, mul_add,add_comm] using (List.sum_le_sum (l := x::xs) (f := fun _ => lo)
        (g := id) (fun y hy => (hx y hy).1))
    · apply (div_le_iff₀ hp).mpr
      simpa [mul_comm, mul_add,add_comm] using (List.sum_le_sum (l := x::xs) (f := id)
        (g := fun _ => hi) (fun y hy => (hx y hy).2))

/-- A bucket's average changes by the fraction of incoming rows times
    the difference of the two averages. A singleton with no edge is zero. -/
theorem momentLagAverage_insert (xs ys : List Rat) (lo hi : Rat)
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    (hx : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi)
    (hy : ∀ y ∈ ys, lo ≤ y ∧ y ≤ hi)
    (hsingle : ∀ x, xs = [x] → x = 0) :
    |momentLagAverage (xs ++ ys) - momentLagAverage ys| ≤
      (xs.length : Rat)*(hi-lo)/2 := by
  by_cases ha : xs = []
  · simp [ha]
  by_cases hb : 2 ≤ xs.length + ys.length
  · let a : Rat := xs.length
    let n : Rat := ys.length
    have han : 2 ≤ a+n := by
      simpa only [a,n,Nat.cast_add,Nat.cast_ofNat] using (Nat.cast_le (α := Rat)).mpr hb
    have ha0 : 0 ≤ a := by dsimp [a]; positivity
    have hp : 0 < a+n := by linarith
    have hsum (zs : List Rat) : momentLagAverage zs * (zs.length : Rat) = zs.sum := by
      cases zs with
      | nil => simp [momentLagAverage]
      | cons z zs =>
        unfold momentLagAverage
        exact div_mul_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr (by simp)))
    have he : momentLagAverage (xs ++ ys) - momentLagAverage ys =
        a/(a+n)*(momentLagAverage xs - momentLagAverage ys) := by
      change (xs ++ ys).sum / ((xs ++ ys).length : Rat) - momentLagAverage ys = _
      rw [List.sum_append,List.length_append,Nat.cast_add,← hsum xs,← hsum ys]
      change (momentLagAverage xs*a + momentLagAverage ys*n)/(a+n) - momentLagAverage ys = _
      field_simp
      ring
    rw [he,abs_mul,abs_of_nonneg (div_nonneg ha0 (le_of_lt hp))]
    have hdiff : |momentLagAverage xs - momentLagAverage ys| ≤ hi-lo := by
      obtain ⟨hx1,hx2⟩ := momentLagAverage_bounds xs lo hi hlo hhi hx
      obtain ⟨hy1,hy2⟩ := momentLagAverage_bounds ys lo hi hlo hhi hy
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    apply (mul_le_mul_of_nonneg_left hdiff (div_nonneg ha0 (le_of_lt hp))).trans
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg ha0 (by linarith)) (by norm_num) han
  · obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil ha
    have hn : xs.length = 0 ∧ ys.length = 0 := by simp only [List.length_cons] at hb; omega
    simp [List.length_eq_zero_iff.mp hn.1,List.length_eq_zero_iff.mp hn.2] at *
    rw [hsingle]
    simp only [momentLagAverage,List.sum_cons,List.sum_nil,
      List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_one,Nat.cast_zero,
      add_zero,zero_div,sub_zero,abs_zero]
    linarith

def MomentLagAtom.countOnly (a : MomentLagAtom) : Bool := a.left.isEmpty && a.right.isEmpty

def MomentLagAtom.magnitude (B : Nat → Rat) (a : MomentLagAtom) : Rat :=
  momentPairProductMagnitude B a.left * momentPairProductMagnitude B a.right

def MomentLagAtom.lower (a : MomentLagAtom) (B : Nat → Rat) : Rat :=
  if a.countOnly then 0 else -a.magnitude B

theorem MomentLagAtom.magnitude_nonneg (a : MomentLagAtom) (B : Nat → Rat)
    (hB : ∀ j, 0 ≤ B j) : 0 ≤ a.magnitude B :=
  mul_nonneg (momentPairProductMagnitude_nonneg B hB _) (momentPairProductMagnitude_nonneg B hB _)

theorem MomentLagAtom.lower_nonpos (a : MomentLagAtom) (B : Nat → Rat)
    (hB : ∀ j, 0 ≤ B j) : a.lower B ≤ 0 := by
  unfold MomentLagAtom.lower
  split
  · rfl
  · exact neg_nonpos.mpr (a.magnitude_nonneg B hB)

theorem MomentLagAtom.samples_bounds (a : MomentLagAtom) (B : Nat → Rat)
    (hB : ∀ j, 0 ≤ B j) (rows : List MomentLagRow)
    (hb : ∀ r ∈ rows, ∀ j, |r.2.value j| ≤ B j) :
    ∀ x ∈ a.samples rows, a.lower B ≤ x.2 ∧ x.2 ≤ a.magnitude B := by
  intro x hx
  rw [a.samples_eq] at hx
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  have hz : a.lower B ≤ 0 ∧ 0 ≤ a.magnitude B :=
    ⟨a.lower_nonpos B hB,a.magnitude_nonneg B hB⟩
  change a.lower B ≤ a.sample _ r ∧ a.sample _ r ≤ a.magnitude B
  unfold MomentLagAtom.sample
  split
  · next u v hu hv =>
    have hleft := hb _ (momentLagBucket_mem (momentLagSelect_mem hu))
    have hright := hb _ (momentLagBucket_mem (momentLagSelect_mem hv))
    unfold MomentLagAtom.contract
    split
    · by_cases hc : a.countOnly = true
      · have hl : a.left = [] ∧ a.right = [] := by simpa [MomentLagAtom.countOnly] using hc
        simp [MomentLagAtom.lower,hc,MomentLagAtom.magnitude,momentPairProductMagnitude,hl.1,hl.2]
      · have hm : |(a.left.map u.value).prod * (a.right.map v.value).prod| ≤ a.magnitude B := by
          rw [abs_mul]
          exact mul_le_mul (momentPairProductMagnitude_bound B hB _ hleft _)
            (momentPairProductMagnitude_bound B hB _ hright _) (abs_nonneg _)
            (momentPairProductMagnitude_nonneg B hB _)
        simpa [MomentLagAtom.lower,hc] using abs_le.mp hm
    · exact hz
  · exact hz

theorem MomentLagAtom.samples_singleton (a : MomentLagAtom) (k : Nat) (hk : a.key = some k)
    (rows : List MomentLagRow) (site : Nat) (q : Rat)
    (h : momentKeyBucket site (a.samples rows) = [q]) : q = 0 := by
  rw [a.samples_eq] at h
  have hbucket : momentKeyBucket site (rows.map (fun r =>
      (r.2.key k,a.sample (fun j => momentKeyBucket j rows) r))) =
      ((rows.filter (fun r => decide (r.2.key k = site))).map
        (a.sample (fun j => momentKeyBucket j rows))) := by
    simp [momentKeyBucket,List.filter_map,List.map_map,Function.comp_def]
  simp only [hk,Option.elim_some,hbucket] at h
  obtain ⟨r,hr,hq⟩ := List.mem_map.mp (show q ∈ List.map _ (rows.filter _) by rw [h]; simp)
  rw [← hq]
  unfold MomentLagAtom.sample
  split
  · next u v hu hv =>
    have hru := momentLagBucket_mem (momentLagSelect_mem hu)
    have hrv := momentLagBucket_mem (momentLagSelect_mem hv)
    have he : u = r.2 := by
      have hh : r.2 ∈ momentKeyBucket r.1 rows :=
        List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨(List.mem_filter.mp hr).1,by simp⟩,rfl⟩
      cases hb : momentKeyBucket r.1 rows with
      | nil => simp [hb] at hh
      | cons x xs =>
        cases xs with
        | nil => simp [hb,momentLagSelect] at hu hh; exact hu.symm.trans hh.symm
        | cons y ys => simp [hb,momentLagSelect] at hu
    unfold MomentLagAtom.contract
    simp only [hk,Option.all_some]
    split
    · next heq =>
      have hrsite : r.2.key k = site := of_decide_eq_true (List.mem_filter.mp hr).2
      have hvsite : v.key k = site := (beq_iff_eq.mp heq).symm.trans (he ▸ hrsite)
      have hvm : (r.1+1,v) ∈ rows.filter (fun r => decide (r.2.key k = site)) :=
        List.mem_filter.mpr ⟨hrv,decide_eq_true hvsite⟩
      have hlen : (rows.filter (fun r => decide (r.2.key k = site))).length = 1 := by
        simpa only [List.length_map,List.length_singleton] using congrArg List.length h
      have hr' : (r.1+1,v) = r := by
        obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hlen
        rw [hx] at hvm hr
        exact (List.mem_singleton.mp hvm).trans (List.mem_singleton.mp hr).symm
      have ht := congrArg Prod.fst hr'
      dsimp at ht
      omega
    · rfl
  · rfl

theorem momentLagKeyAverage_roster (xs : List (Nat × Rat)) (keys : Finset Nat)
    (hk : ∀ r ∈ xs, r.1 ∈ keys) :
    momentLagKeyAverage xs = ∑ k ∈ keys, momentLagAverage (momentKeyBucket k xs) := by
  rw [momentLagKeyAverage_eq]
  let ks := (xs.map Prod.fst).toFinset
  have he : ks.toList.Perm (xs.map Prod.fst).dedup := by
    apply List.perm_ext_iff_of_nodup ks.nodup_toList (List.nodup_dedup _ ) |>.mpr
    intro k
    simp [ks]
  rw [← (he.map _).sum_eq,Finset.sum_map_toList]
  apply Finset.sum_subset
  · intro k hk'
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk')
    exact hk r hr
  · intro k _ hn
    have hb := momentKeyBucket_absent xs k (fun h => hn (List.mem_toFinset.mpr h))
    simp [hb,momentLagAverage]

theorem momentLagMass_roster (xs : List (Nat × Rat)) (keys : Finset Nat)
    (hk : ∀ r ∈ xs, r.1 ∈ keys) :
    (∑ k ∈ keys, (momentKeyBucket k xs).length) = xs.length := by
  induction xs with
  | nil => simp [momentKeyBucket]
  | cons r xs ih =>
    have hmem : r.1 ∈ keys := hk _ (by simp)
    simp only [List.length_cons]
    rw [← ih (fun s hs => hk s (List.mem_cons_of_mem r hs))]
    conv_rhs =>
      rw [show (1 : Nat) = ∑ k ∈ keys, if k = r.1 then 1 else 0 by simp [hmem]]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases he : r.1 = k <;> simp [momentKeyBucket,he,eq_comm (a := k) (b := r.1)]

theorem momentLagKeyAverage_insert (xs ys : List (Nat × Rat)) (lo hi : Rat)
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    (hx : ∀ r ∈ xs, lo ≤ r.2 ∧ r.2 ≤ hi)
    (hy : ∀ r ∈ ys, lo ≤ r.2 ∧ r.2 ≤ hi)
    (hsingle : ∀ k x, momentKeyBucket k xs = [x] → x = 0) :
    |momentLagKeyAverage (xs ++ ys) - momentLagKeyAverage ys| ≤
      (xs.length : Rat)*(hi-lo)/2 := by
  let keys := ((xs ++ ys).map Prod.fst).toFinset
  have hk : ∀ r ∈ xs ++ ys, r.1 ∈ keys :=
    fun r hr => List.mem_toFinset.mpr (List.mem_map_of_mem hr)
  have hm := momentLagMass_roster xs keys (fun r hr => hk r (List.mem_append_left _ hr))
  rw [momentLagKeyAverage_roster _ _ hk,
    momentLagKeyAverage_roster ys keys (fun r hr => hk r (List.mem_append_right _ hr)),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ keys, ((momentKeyBucket k xs).length : Rat)*(hi-lo)/2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [momentKeyBucket_append]
      exact momentLagAverage_insert _ _ lo hi hlo hhi
        (fun _ hr => hx _ (momentLagBucket_mem hr)) (fun _ hr => hy _ (momentLagBucket_mem hr))
        (hsingle k)
    _ = _ := by rw [← Finset.sum_div,← Finset.sum_mul,← Nat.cast_sum,hm]

def MomentLagAtom.radius (a : MomentLagAtom) (B : Nat → Rat) (b : Nat) : Rat :=
  match a.divisor with
  | .none => b*a.magnitude B
  | .person => a.magnitude B
  | .key => b*(a.magnitude B-a.lower B)/2
  | .dataset => 0

theorem MomentLagAtom.radius_nonneg (a : MomentLagAtom) (B : Nat → Rat)
    (hB : ∀ j, 0 ≤ B j) (b : Nat) : 0 ≤ a.radius B b := by
  have hm := a.magnitude_nonneg B hB
  have hl := a.lower_nonpos B hB
  unfold MomentLagAtom.radius
  cases a.divisor with
  | none => exact mul_nonneg (Nat.cast_nonneg _) hm
  | person => exact hm
  | key => exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hl.trans hm))) (by norm_num)
  | dataset => exact le_rfl

theorem MomentLagAtom.insert (a : MomentLagAtom) (B : Nat → Rat) (hB : ∀ j, 0 ≤ B j)
    (hv : a.divisor ≠ .dataset ∧ (a.divisor = .key → a.key.isSome))
    (u : List MomentLagRow) (us : List (List MomentLagRow)) (b : Nat) (hu : u.length ≤ b)
    (hb : ∀ rows ∈ u::us, ∀ r ∈ rows, ∀ j, |r.2.value j| ≤ B j) :
    |a.value (u::us) - a.value us| ≤ a.radius B b := by
  have hR := a.magnitude_nonneg B hB
  have hlo := a.lower_nonpos B hB
  have hl : -(a.magnitude B) ≤ a.lower B := by
    unfold MomentLagAtom.lower
    split
    · exact neg_nonpos.mpr hR
    · rfl
  have hnew := a.samples_bounds B hB u (hb u (by simp))
  have hold (x : Nat × Rat) (hx : x ∈ (us.map a.samples).flatten) :
      a.lower B ≤ x.2 ∧ x.2 ≤ a.magnitude B := by
    obtain ⟨ys,hy,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨rows,hr,rfl⟩ := List.mem_map.mp hy
    exact a.samples_bounds B hB rows (hb rows (List.mem_cons_of_mem _ hr)) x hx
  have hnew' (x : Rat) (hx : x ∈ (a.samples u).map Prod.snd) :
      a.lower B ≤ x ∧ x ≤ a.magnitude B := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact hnew r hr
  have hm : (a.samples u).length = u.length := by simp [a.samples_eq]
  have hlen : ((a.samples u).length : Rat) ≤ b := by rw [hm]; exact_mod_cast hu
  cases hd : a.divisor with
  | dataset => exact (hv.1 hd).elim
  | none =>
    simp only [MomentLagAtom.value,MomentLagAtom.reduce,MomentLagAtom.radius,hd,List.map_cons,List.flatten_cons,
      List.map_append,List.sum_append,add_sub_cancel_right]
    let zs := (a.samples u).map Prod.snd
    have hs (x : Rat) (hx : x ∈ zs) : -(a.magnitude B) ≤ x ∧ x ≤ a.magnitude B :=
      ⟨hl.trans (hnew' x hx).1,(hnew' x hx).2⟩
    have hlen' : (zs.length : Rat) ≤ b := by simpa [zs] using hlen
    have hupper := List.sum_le_sum (l := zs) (f := id) (g := fun _ => a.magnitude B)
      (fun x hx => (hs x hx).2)
    have hlower := List.sum_le_sum (l := zs) (f := fun _ => -a.magnitude B) (g := id)
      (fun x hx => (hs x hx).1)
    have hmul := mul_le_mul_of_nonneg_right hlen' hR
    apply abs_le.mpr
    simp only [List.map_id,List.map_const',List.sum_replicate,nsmul_eq_mul,mul_neg] at hupper hlower
    exact ⟨(neg_le_neg hmul).trans hlower,hupper.trans hmul⟩
  | person =>
    simp only [MomentLagAtom.value,MomentLagAtom.reduce,MomentLagAtom.radius,hd,List.map_cons,List.sum_cons,add_sub_cancel_right]
    obtain ⟨hx,hy⟩ := momentLagAverage_bounds _ _ _ hlo hR hnew'
    exact abs_le.mpr ⟨hl.trans hx,hy⟩
  | key =>
    obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (hv.2 hd)
    simp only [MomentLagAtom.value,MomentLagAtom.reduce,MomentLagAtom.radius,hd,List.map_cons,List.flatten_cons]
    refine (momentLagKeyAverage_insert _ _ _ _ hlo hR hnew hold
      (a.samples_singleton k hk u)).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlen (sub_nonneg.mpr (hlo.trans hR))) (by norm_num)

def momentLagRequestTerms (r : MomentLagRequest) (s : Rat) : List (Rat × Multiset MomentLagAtom) :=
  r.map fun (q,a) => (s*q,{ {a with left := momentPairSort a.left,right := momentPairSort a.right} })

theorem momentLagSort_sound (a : MomentLagAtom) (xs : List (List MomentLagRow)) :
    ({a with left := momentPairSort a.left, right := momentPairSort a.right} : MomentLagAtom).value xs =
      a.value xs := by
  have hp (f : Nat → Rat) (l : List Nat) :
      ((momentPairSort l).map f).prod = (l.map f).prod :=
    ((List.mergeSort_perm l _).map f).prod_eq
  have hs (rows : List MomentLagRow) :
      ({a with left := momentPairSort a.left,right := momentPairSort a.right} : MomentLagAtom).samples rows =
        a.samples rows := by
    rw [MomentLagAtom.samples_eq,MomentLagAtom.samples_eq]
    apply List.map_congr_left
    intro r _
    simp only [MomentLagAtom.sample,MomentLagAtom.contract,hp]
  let sorted : MomentLagAtom := { a with
    left := momentPairSort a.left
    right := momentPairSort a.right }
  have he : xs.map sorted.samples = xs.map a.samples :=
    List.map_congr_left (fun rows _ => hs rows)
  change sorted.value xs = a.value xs
  simp only [MomentLagAtom.value,he]
  rfl

theorem momentLagRequestTerms_sound (r : MomentLagRequest) (s : Rat) (xs : List (List MomentLagRow)) :
    momentMonomialsValue (momentLagRequestTerms r s) (fun a => a.value xs) =
      s*momentLagRequestValue r xs := by
  simp only [momentLagRequestTerms,momentLagRequestValue,momentMonomialsValue,List.map_map,
    Function.comp_def,Multiset.map_singleton,Multiset.prod_singleton,momentLagSort_sound,
    mul_assoc,List.sum_map_mul_left]

structure CertifiedMomentLagView (physical : Array MomentLagRequest) (logical : MomentLagRequest) where
  weights : List (Fin physical.size × Rat)
  sound (xs : List (List MomentLagRow)) :
    momentLagRequestValue logical xs =
      (weights.map (fun (j,s) => s*momentLagRequestValue physical[j.val] xs)).sum

def certifyMomentLagView? (physical : Array MomentLagRequest) (logical : MomentLagRequest)
    (weights : List (Nat × Rat)) : Option (CertifiedMomentLagView physical logical) := do
  let ws ← certifyMomentSymbolicView? physical logical momentLagRequestTerms weights
  return ⟨ws.val,fun xs => by
    simpa only [momentLagRequestTerms_sound,one_mul] using ws.property (fun a => a.value xs)⟩

structure CertifiedMomentLagLayout (logical : Array MomentLagRequest) where
  physical : Array MomentLagRequest
  views (i : Fin logical.size) : CertifiedMomentLagView physical logical[i.val]

theorem CertifiedMomentLagLayout.adjoint {logical : Array MomentLagRequest}
    (layout : CertifiedMomentLagLayout logical) (u : Fin logical.size → Rat)
    (z : Fin layout.physical.size → Rat) :
    (∑ i, u i*((layout.views i).weights.map (fun w => w.2*z w.1)).sum) =
    ∑ j, (∑ i, u i*((layout.views i).weights.map (fun w => if w.1 = j then w.2 else 0)).sum)*z j :=
  momentSparse_adjoint (fun i => (layout.views i).weights) u z

attribute [local instance] lexOrd

def momentLagCanonical (r : MomentLagRequest) : MomentLagRequest :=
  let terms := r.map fun (q,a) =>
    (q,{a with left := momentPairSort a.left,right := momentPairSort a.right})
  let keys := (terms.map Prod.snd).dedup.mergeSort (fun a b => (compare a b).isLE)
  keys.filterMap fun a =>
    let q := ((terms.filter (fun (_,b) => b == a)).map Prod.fst).sum
    if q = 0 then none else some (q,a)

def compileMomentLagViews? (logical : Array MomentLagRequest) (seeds : Array MomentLagRequest := #[]) :
    Option (CertifiedMomentLagLayout logical) := do
  let key (r : MomentLagRequest) := (r.length,r.map fun (q,a) => (a,q.num,q.den))
  let (physical,rows) := proposeMomentLinearViews (logical.map momentLagCanonical) key (fun r => momentLagRequestTerms r 1) seeds
  let check (i : Fin logical.size) := certifyMomentLagView? physical logical[i.val] (rows[i.val]?.getD [])
  if h : ∀ i, (check i).isSome then
    return ⟨physical,fun i => (check i).get (h i)⟩
  else none

def momentLagRequestRadius (r : MomentLagRequest) (B : Nat → Rat) (b : Nat) : Rat :=
  (r.map fun (q,a) => |q| * a.radius B b).sum

theorem momentLagRequestRadius_nonneg (r : MomentLagRequest) (B : Nat → Rat)
    (hB : ∀ j, 0 ≤ B j) (b : Nat) : 0 ≤ momentLagRequestRadius r B b := by
  apply List.sum_nonneg
  intro q hq
  obtain ⟨⟨q,a⟩,_,rfl⟩ := List.mem_map.mp hq
  exact mul_nonneg (abs_nonneg q) (a.radius_nonneg B hB b)

theorem momentLagRequest_insert (r : MomentLagRequest) (B : Nat → Rat) (hB : ∀ j, 0 ≤ B j)
    (hv : ∀ qa ∈ r, qa.2.divisor ≠ .dataset ∧ (qa.2.divisor = .key → qa.2.key.isSome))
    (u : List MomentLagRow) (us : List (List MomentLagRow)) (b : Nat) (hu : u.length ≤ b)
    (hb : ∀ rows ∈ u::us, ∀ r ∈ rows, ∀ j, |r.2.value j| ≤ B j) :
    |momentLagRequestValue r (u::us) - momentLagRequestValue r us| ≤ momentLagRequestRadius r B b := by
  induction r with
  | nil => simp [momentLagRequestValue,momentLagRequestRadius]
  | cons qa r ih =>
    obtain ⟨q,a⟩ := qa
    have ha := a.insert B hB (hv (q,a) (by simp)) u us b hu hb
    have hr := ih (fun qa hqa => hv qa (List.mem_cons_of_mem _ hqa))
    simp only [momentLagRequestValue,momentLagRequestRadius,List.map_cons,List.sum_cons] at hr ⊢
    rw [show q*a.value (u::us)+(r.map (fun (q,a) => q*a.value (u::us))).sum -
        (q*a.value us+(r.map (fun (q,a) => q*a.value us)).sum) =
        q*(a.value (u::us)-a.value us) +
          ((r.map (fun (q,a) => q*a.value (u::us))).sum -
            (r.map (fun (q,a) => q*a.value us)).sum) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ hr)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

def momentLagLift {d : MomentFieldDomain} (time slots : Nat) (features : Array (MomentFieldIndex d))
    (rows : List (List Nat × Array FloatArray)) : List MomentLagRow :=
  rows.map (fun r => (r.1[time]?.getD slots,momentPairLift (fun k j => k[j]?.getD 0) features r))

set_option maxHeartbeats 1000000 in
def compileMomentLagReduction? (d : MomentGroupedDomain (List Nat))
    (features : Array (MomentFieldIndex d.vector.elementDomain.vector.elementDomain.row))
    (physical : Array MomentLagRequest) : Option (MomentDatasetProgram d) := do
  let some (.key time slots) := d.vector.elementDomain.vector.elementDomain.time | none
  let B := momentPairMagnitude features
  let fieldOK (j : Fin features.size) : Prop :=
    0 ≤ momentFieldMagnitude d.vector.elementDomain.vector.elementDomain.row features[j.val]
  letI : DecidablePred fieldOK := fun _ => inferInstance
  letI : Decidable (∀ j, fieldOK j) := Fintype.decidableForallFintype
  let atoms := physical.toList.flatten.map Prod.snd
  if hf : ∀ j, fieldOK j then
    if ha : ∀ a ∈ atoms, a.valid features.size = true then
      let radius := fun r => momentLagRequestRadius r B d.vector.elementDomain.maxRows
      let energy := ∑ i : Fin physical.size, (radius physical[i.val])^2
      let lift := momentLagLift time slots features
      let exact (xs : List (List (List Nat × Array FloatArray))) (i : Fin physical.size) :=
        momentLagRequestValue physical[i.val] (xs.map lift)
      let hB := momentPairMagnitude_nonneg features hf
      let compute (xs : List (List (List Nat × Array FloatArray))) :=
        let units := (xs.map lift).map momentLagPrepare
        Vector.ofFn (fun i : Fin physical.size => momentLagPreparedValue physical[i.val] units)
      compileExactMomentDataset? d exact compute
        (fun _ _ => by simp only [compute,exact,Vector.getElem_ofFn,momentLagPreparedValue_eq]) energy
        (fun _ _ hp => funext fun i => by
          unfold exact momentLagRequestValue
          congr 1
          apply List.map_congr_left
          intro ⟨q,a⟩ _
          exact congrArg (q * ·) (a.perm (hp.map lift)))
        (fun u xs hu hx => by
          apply Finset.sum_le_sum
          intro i _
          have hi := momentLagRequest_insert physical[i.val] B hB
            (fun qa hqa => by
              have hv := ha qa.2 (List.mem_map.mpr ⟨qa,
                List.mem_flatten.mpr ⟨physical[i.val], by simp, hqa⟩,rfl⟩)
              simp only [MomentLagAtom.valid,Bool.and_eq_true,Bool.or_eq_true,
                bne_iff_ne] at hv
              exact ⟨hv.1.1,fun hd => hv.1.2.resolve_left (fun h => h hd)⟩)
            (lift u) (xs.map lift) d.vector.elementDomain.maxRows
            (by simpa only [lift,momentLagLift,List.length_map] using hu.2)
            (fun rows hrows r hr j => by
              rw [← List.map_cons] at hrows
              obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hrows
              have hdom : Domain.member d.vector.elementDomain v := by
                rcases List.mem_cons.mp hv with rfl | hm
                · exact hu
                · exact hx v hm
              change r ∈ v.map _ at hr
              obtain ⟨x,hm,rfl⟩ := List.mem_map.mp hr
              exact momentPairLift_bound (fun k j => k[j]?.getD 0) features x (hdom.1.2 x hm).1 j)
          have hs := (sq_le_sq₀ (abs_nonneg _) (momentLagRequestRadius_nonneg _ B hB _)).mpr hi
          simpa only [sq_abs,exact,List.map_cons] using hs)
        (fun i => by
          have hz (a : MomentLagAtom) : a.value [] = 0 := by
            cases ha : a.divisor <;> simp [MomentLagAtom.value,MomentLagAtom.reduce,ha,momentLagKeyAverage_eq,momentLagAverage]
          simp [exact,momentLagRequestValue,hz])
    else none
  else none

end OpenDP
