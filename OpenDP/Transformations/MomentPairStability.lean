module

public import OpenDP.Transformations.MomentPairReduction
public import OpenDP.Transformations.MomentGroupedProgram

@[expose] public section

namespace OpenDP

open scoped BigOperators
set_option warningAsError true
set_option maxHeartbeats 2000000

/-- Projection of a whole-vector squared-energy certificate. -/
theorem momentEnergy_coordinate {n : Nat} (f : Fin n → Rat) (C : Rat) (hC : 0 ≤ C)
    (he : (List.ofFn (fun i => (f i)^2)).sum ≤ C^2) (i : Fin n) : |f i| ≤ C := by
  rw [List.sum_ofFn] at he
  apply (sq_le_sq₀ (abs_nonneg _) hC).mp
  rw [sq_abs]
  exact (Finset.single_le_sum (fun j _ => sq_nonneg (f j)) (Finset.mem_univ i)).trans he

/-- Singleton inner buckets are fresh under every inserted row. Telescope
    their whole-vector certificates rather than charging each coordinate. -/
theorem momentGroupedOccupied_singletons_insert_energy {p : Nat}
    (new old : List (Nat × (Fin p → Rat))) (R : Rat) (hR : 0 ≤ R)
    (hn : ∀ r ∈ new, (List.ofFn (fun j => (r.2 j)^2)).sum ≤ R^2)
    (ho : ∀ r ∈ old, (List.ofFn (fun j => (r.2 j)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentGroupedOccupied ((new++old).map (fun x => [x])) i -
      momentGroupedOccupied (old.map (fun x => [x])) i)^2)).sum ≤ ((new.length : Rat)*R^2)^2 := by
  induction new with
  | nil => simp
  | cons r rs ih =>
    let before := (rs++old).map (fun x => [x])
    have hbefore : ∀ rows ∈ before, ∀ x ∈ rows, (List.ofFn (fun j => (x.2 j)^2)).sum ≤ R^2 := by
      intro rows hr x hx
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
      simp only [List.mem_singleton] at hx
      subst x
      exact (List.mem_append.mp hz).elim (fun h => hn z (by simp [h])) (ho z)
    have he := momentGroupedOccupied_insert_energy before [r] 1 (by simp) R hR hbefore (by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst x
      exact hn r (by simp))
    have ht := ih (fun x hx => hn x (by simp [hx]))
    simp only [Nat.cast_one,one_mul] at he
    have hs := momentAddScaledEnergy_le
      (fun i => momentGroupedOccupied ([r]::before) i - momentGroupedOccupied before i)
      (fun i => momentGroupedOccupied before i - momentGroupedOccupied (old.map (fun x => [x])) i)
      1 1 (R^2) ((rs.length : Rat)*R^2) (sq_nonneg R) (by positivity) he ht
    simp only [abs_one,one_mul] at hs
    have hdiff (i : Fin (p*p)) :
        momentGroupedOccupied (((r::rs)++old).map (fun x => [x])) i -
          momentGroupedOccupied (old.map (fun x => [x])) i =
        (momentGroupedOccupied ([r]::before) i - momentGroupedOccupied before i) +
          (momentGroupedOccupied before i - momentGroupedOccupied (old.map (fun x => [x])) i) := by
      simp only [List.cons_append,List.map_cons,before]
      ring
    rw [show ((r::rs).length : Rat)*R^2 = R^2+(rs.length : Rat)*R^2 by
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; ring]
    simpa only [hdiff] using hs

theorem momentGroupedOccupied_singletons_insert {p : Nat}
    (new old : List (Nat × (Fin p → Rat))) (R : Rat) (hR : 0 ≤ R)
    (hn : ∀ r ∈ new, (List.ofFn (fun j => (r.2 j)^2)).sum ≤ R^2)
    (ho : ∀ r ∈ old, (List.ofFn (fun j => (r.2 j)^2)).sum ≤ R^2) (i : Fin (p*p)) :
    |momentGroupedOccupied ((new++old).map (fun x => [x])) i -
      momentGroupedOccupied (old.map (fun x => [x])) i| ≤ (new.length : Rat)*R^2 :=
  momentEnergy_coordinate _ _ (by positivity)
    (momentGroupedOccupied_singletons_insert_energy new old R hR hn ho) i

def MomentPairGroup.structural : MomentPairGroup → Bool
  | .privacyUnit | .singleton => true
  | _ => false

def momentPairInsertionFactor (g h : MomentPairGroup) : Rat :=
  if g.structural || h.structural then 1 else 3

theorem momentPairInsertionFactor_nonneg (g h : MomentPairGroup) :
    0 ≤ momentPairInsertionFactor g h := by
  unfold momentPairInsertionFactor
  split <;> decide

theorem momentPairProtected_perm (g h : MomentPairGroup) (l r : List Nat)
    (us vs : List (List MomentPairObservation)) (hp : us.Perm vs) :
    momentPairValue (momentPairProtectedData us) g h l r =
      momentPairValue (momentPairProtectedData vs) g h l r := by
  have hs (h : MomentPairGroup) : momentPairValue (momentPairProtectedData us) .singleton h l r =
      momentPairValue (momentPairProtectedData vs) .singleton h l r := by
    rw [momentPairSingletonOuter_eq,momentPairSingletonOuter_eq]
    exact (hp.flatten.map _).sum_eq
  have ho (g h : Option Nat) : momentPairValue (momentPairProtectedData us) (momentPairSharedGroup g)
      (momentPairSharedGroup h) l r = momentPairValue (momentPairProtectedData vs)
      (momentPairSharedGroup g) (momentPairSharedGroup h) l r := by
    rw [momentPairOrdinary_eq,momentPairOrdinary_eq]
    exact momentSharedGram_perm _ _ (hp.flatten.map _) _
  have hi (g : Option Nat) : momentPairValue (momentPairProtectedData us) (momentPairSharedGroup g)
      .privacyUnit l r = momentPairValue (momentPairProtectedData vs) (momentPairSharedGroup g) .privacyUnit l r := by
    rw [momentPairProtectedInner_eq,momentPairProtectedInner_eq]
    exact momentGroupedOccupied_perm _ _ (hp.map _) _
  have hu (h : Option Nat) : momentPairValue (momentPairProtectedData us) .privacyUnit
      (momentPairSharedGroup h) l r = momentPairValue (momentPairProtectedData vs) .privacyUnit (momentPairSharedGroup h) l r := by
    rw [momentPairProtectedOuter_eq,momentPairProtectedOuter_eq]
    exact ((hp.map _).map _).sum_eq
  have hd (g : Option Nat) : momentPairValue (momentPairProtectedData us) (momentPairSharedGroup g)
      .singleton l r = momentPairValue (momentPairProtectedData vs) (momentPairSharedGroup g) .singleton l r := by
    rw [momentPairOrdinarySingleton_eq,momentPairOrdinarySingleton_eq]
    exact momentGroupedOccupied_perm _ _ ((hp.map _).flatten.map _) _
  have hdu : momentPairValue (momentPairProtectedData us) .privacyUnit .singleton l r =
      momentPairValue (momentPairProtectedData vs) .privacyUnit .singleton l r := by
    rw [momentPairProtectedSingleton_eq,momentPairProtectedSingleton_eq]
    exact (hp.map _).sum_eq
  have huu : momentPairValue (momentPairProtectedData us) .privacyUnit .privacyUnit l r =
      momentPairValue (momentPairProtectedData vs) .privacyUnit .privacyUnit l r := by
    rw [momentPairValue_same,momentPairValue_same]
    exact hu none
  cases g <;> cases h
  case all.all => exact ho none none
  case all.key k => exact ho none (some k)
  case all.privacyUnit => exact hi none
  case all.singleton => exact hd none
  case key.all k => exact ho (some k) none
  case key.key g h => exact ho (some g) (some h)
  case key.privacyUnit k => exact hi (some k)
  case key.singleton k => exact hd (some k)
  case privacyUnit.all => exact hu none
  case privacyUnit.key k => exact hu (some k)
  case privacyUnit.privacyUnit => exact huu
  case privacyUnit.singleton => exact hdu
  case singleton.all => exact hs .all
  case singleton.key k => exact hs (.key k)
  case singleton.privacyUnit => exact hs .privacyUnit
  case singleton.singleton => exact hs .singleton

theorem momentPairProtected_insert (g h : MomentPairGroup) (l r : List Nat)
    (us : List (List MomentPairObservation)) (unit : List MomentPairObservation)
    (b : Nat) (hb : unit.length ≤ b) (R : Rat) (hR : 0 ≤ R)
    (ho : ∀ u ∈ us, ∀ row ∈ u, (List.ofFn (fun j =>
      (momentPairObservationFeature l r row j)^2)).sum ≤ R^2)
    (hn : ∀ row ∈ unit, (List.ofFn (fun j =>
      (momentPairObservationFeature l r row j)^2)).sum ≤ R^2) :
    |momentPairValue (momentPairProtectedData (unit::us)) g h l r -
      momentPairValue (momentPairProtectedData us) g h l r|
      ≤ momentPairInsertionFactor g h*(b : Rat)*R^2 := by
  have hb' : (unit.length : Rat) ≤ b := by exact_mod_cast hb
  have hrow : ∀ row ∈ unit, |((l++r).map row.value).prod| ≤ R^2 := by
    intro row hr
    let f := momentPairObservationFeature l r row
    have he := momentGroupedGram_energy [[f]] R hR (by
      intro x hx
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton] at hx
      subst x
      exact hn row hr)
    have hc := momentEnergy_coordinate _ _ (by positivity) he (finProdFinEquiv (0,1))
    simpa [momentGroupedGram,momentGroupedNumerator,momentGroupedBucketLift,momentGroupedBucketSum,
      momentOuterProduct,momentPairObservationFeature,f,List.map_append,List.prod_append] using hc
  have hs (h : MomentPairGroup) : |momentPairValue (momentPairProtectedData (unit::us)) .singleton h l r -
      momentPairValue (momentPairProtectedData us) .singleton h l r| ≤ (b : Rat)*R^2 := by
    rw [momentPairSingletonOuter_eq,momentPairSingletonOuter_eq]
    simp only [List.flatten_cons,List.map_append,List.sum_append,add_sub_cancel_right]
    let f (row : MomentPairObservation) := ((l++r).map row.value).prod
    have hsum (rows : List MomentPairObservation) (hr : ∀ row ∈ rows, |f row| ≤ R^2) :
        |(rows.map f).sum| ≤ (rows.length : Rat)*R^2 := by
      induction rows with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
        refine (abs_add_le _ _).trans ((add_le_add (hr x (by simp)) (ih (fun y hy => hr y (by simp [hy])))).trans ?_)
        ring_nf
        exact le_rfl
    simpa only [f,List.map_append] using (hsum unit hrow).trans (mul_le_mul_of_nonneg_right hb' (sq_nonneg R))
  have hordinary (g h : Option Nat) : |momentPairValue (momentPairProtectedData (unit::us))
      (momentPairSharedGroup g) (momentPairSharedGroup h) l r -
      momentPairValue (momentPairProtectedData us) (momentPairSharedGroup g) (momentPairSharedGroup h) l r|
      ≤ 3*(b : Rat)*R^2 := by
    rw [momentPairOrdinary_eq,momentPairOrdinary_eq]
    let f (row : MomentPairObservation) := (g.elim 0 row.key,h.elim 0 row.key,momentPairObservationFeature l r row)
    have he := momentSharedGram_append_energy (unit.map f) (us.flatten.map f) R hR
      (fun x hx => by obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hx; exact hn row hr)
      (fun x hx => by
        obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hx
        obtain ⟨u,hu,hrow⟩ := List.mem_flatten.mp hr
        exact ho u hu row hrow)
    have hc := momentEnergy_coordinate _ _ (by positivity) he (finProdFinEquiv (0,1))
    simp only [List.length_map] at hc
    change |momentSharedGram ((unit++us.flatten).map f) _ - momentSharedGram (us.flatten.map f) _| ≤ _
    rw [List.map_append]
    exact hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' (by decide)) (sq_nonneg R))
  have hdiagonal (g : Option Nat) : |momentPairValue (momentPairProtectedData (unit::us))
      (momentPairSharedGroup g) .singleton l r -
      momentPairValue (momentPairProtectedData us) (momentPairSharedGroup g) .singleton l r|
      ≤ (b : Rat)*R^2 := by
    rw [momentPairOrdinarySingleton_eq,momentPairOrdinarySingleton_eq]
    let f (row : MomentPairObservation) := (g.elim 0 row.key,momentPairObservationFeature l r row)
    have he := momentGroupedOccupied_singletons_insert (unit.map f) (us.flatten.map f) R hR
      (fun x hx => by obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hx; exact hn row hr)
      (fun x hx => by
        obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hx
        obtain ⟨u,hu,hrow⟩ := List.mem_flatten.mp hr
        exact ho u hu row hrow) (finProdFinEquiv (0,1))
    simp only [List.length_map] at he
    have hflat (xs : List (List MomentPairObservation)) :
        (momentPairProtectedFeatures g l r xs).flatten = xs.flatten.map f := by
      simp [momentPairProtectedFeatures,f,List.map_flatten]
    rw [hflat,hflat,List.flatten_cons,List.map_append]
    exact he.trans (mul_le_mul_of_nonneg_right hb' (sq_nonneg R))
  have hdu : |momentPairValue (momentPairProtectedData (unit::us)) .privacyUnit .singleton l r -
      momentPairValue (momentPairProtectedData us) .privacyUnit .singleton l r| ≤ (b : Rat)*R^2 := by
    rw [momentPairProtectedSingleton_eq,momentPairProtectedSingleton_eq]
    simp only [List.map_cons,List.sum_cons,add_sub_cancel_right]
    let bs := unit.map (fun row => [momentPairObservationFeature l r row])
    have he := momentGroupedGram_energy bs R hR (by
      intro x hx
      obtain ⟨bucket,hbucket,hx⟩ := List.mem_flatten.mp hx
      obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hbucket
      simp only [List.mem_singleton] at hx
      subst x
      exact hn row hr)
    have hc := momentEnergy_coordinate _ _ (by positivity) he (finProdFinEquiv (0,1))
    have hm : bs.flatten.length = unit.length := by
      simp [bs,List.length_flatten,List.map_map,Function.comp_def]
    rw [hm] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right hb' (sq_nonneg R))
  have huu : |momentPairValue (momentPairProtectedData (unit::us)) .privacyUnit .privacyUnit l r -
      momentPairValue (momentPairProtectedData us) .privacyUnit .privacyUnit l r| ≤ (b : Rat)*R^2 := by
    rw [momentPairValue_same,momentPairValue_same]
    exact momentPairProtectedOuter_insert none l r us unit b hb R hR hn
  cases g <;> cases h <;> simp [momentPairInsertionFactor,MomentPairGroup.structural]
  case all.all => exact hordinary none none
  case all.key k => exact hordinary none (some k)
  case all.privacyUnit => exact momentPairProtectedInner_insert none l r us unit b hb R hR ho hn
  case all.singleton => exact hdiagonal none
  case key.all k => exact hordinary (some k) none
  case key.key g h => exact hordinary (some g) (some h)
  case key.privacyUnit k => exact momentPairProtectedInner_insert (some k) l r us unit b hb R hR ho hn
  case key.singleton k => exact hdiagonal (some k)
  case privacyUnit.all => exact momentPairProtectedOuter_insert none l r us unit b hb R hR hn
  case privacyUnit.key k => exact momentPairProtectedOuter_insert (some k) l r us unit b hb R hR hn
  case privacyUnit.privacyUnit => exact huu
  case privacyUnit.singleton => exact hdu
  case singleton.all => exact hs .all
  case singleton.key k => exact hs (.key k)
  case singleton.privacyUnit => exact hs .privacyUnit
  case singleton.singleton => exact hs .singleton

private theorem momentAbsListSum_le {α : Type} (xs : List α) (f bound : α → Rat)
    (h : ∀ x ∈ xs, |f x| ≤ bound x) : |(xs.map f).sum| ≤ (xs.map bound).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons,List.sum_cons] using (abs_add_le (f x) (xs.map f).sum).trans
      (add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy]))))

private theorem momentGroupedGram_cross_le (bs : List (List (Fin 2 → Rat))) (A B : Rat)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : ∀ x ∈ bs.flatten, |x 0| ≤ A ∧ |x 1| ≤ B) :
    |momentGroupedGram bs (finProdFinEquiv (0,1))| ≤ (bs.flatten.length : Rat)*A*B := by
  let n : Rat := bs.flatten.length
  by_cases hn : n = 0
  · change |momentGroupedNumerator bs (finProdFinEquiv (0,1)) / n| ≤ n*A*B
    simp [hn]
  have hn' : 0 < n := lt_of_le_of_ne (by positivity) (Ne.symm hn)
  rw [momentGroupedGram,abs_div,abs_of_nonneg (le_of_lt hn'),div_le_iff₀ hn']
  unfold momentGroupedNumerator
  refine (momentAbsListSum_le bs _ (fun s => (s.length : Rat)*n*A*B) ?_).trans ?_
  · intro s hs
    have hm : (s.length : Rat) ≤ n := by
      have hsub : List.Sublist [s] bs := List.singleton_sublist.mpr hs
      change (s.length : Rat) ≤ (bs.flatten.length : Rat)
      exact_mod_cast (show s.length ≤ bs.flatten.length from by simpa using hsub.flatten.length_le)
    have h0 := momentAbsListSum_le s (fun x => x 0) (fun _ => A) (fun x h => (hx x (List.mem_flatten.mpr ⟨s,hs,h⟩)).1)
    have h1 := momentAbsListSum_le s (fun x => x 1) (fun _ => B) (fun x h => (hx x (List.mem_flatten.mpr ⟨s,hs,h⟩)).2)
    simp [nsmul_eq_mul] at h0 h1
    simp only [momentGroupedBucketLift,momentOuterProduct,Equiv.symm_apply_apply,
      momentGroupedBucketSum,abs_mul]
    have h := mul_le_mul h0 h1 (abs_nonneg _) (by positivity)
    calc
      _ ≤ ((s.length : Rat)*A)*((s.length : Rat)*B) := h
      _ ≤ ((s.length : Rat)*A)*(n*B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hB) (by positivity)
      _ = _ := by ring
  · clear hx
    have hsum (ys : List (List (Fin 2 → Rat))) :
        (ys.map (fun s => (s.length : Rat)*n*A*B)).sum =
          (ys.flatten.length : Rat)*n*A*B := by
      induction ys with
      | nil => simp
      | cons y ys ih =>
        simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.length_append,Nat.cast_add,ih]
        ring
    rw [hsum]
    change n*n*A*B ≤ n*A*B*n
    ring_nf
    exact le_rfl

def momentPairScalarRadius (g h : MomentPairGroup) (l r : List Nat) (b : Nat)
    (A B R : Rat) : Rat :=
  if g = .privacyUnit ∧ h = .singleton ∧ l = [] ∧ r = [] then min 1 (b : Rat)
  else if g = .singleton ∨ g = .privacyUnit then (b : Rat)*A*B
  else momentPairInsertionFactor g h*(b : Rat)*R^2

theorem momentPairScalarRadius_nonneg (g h : MomentPairGroup) (l r : List Nat) (b : Nat)
    (A B R : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ momentPairScalarRadius g h l r b A B R := by
  unfold momentPairScalarRadius
  split
  · exact le_min (by decide) (Nat.cast_nonneg _)
  split
  · positivity
  exact mul_nonneg (mul_nonneg (momentPairInsertionFactor_nonneg _ _) (Nat.cast_nonneg _)) (sq_nonneg _)

theorem momentPairProtected_insert_scalar (g h : MomentPairGroup) (l r : List Nat)
    (us : List (List MomentPairObservation)) (unit : List MomentPairObservation)
    (b : Nat) (hb : unit.length ≤ b) (A B R : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (ho : ∀ u ∈ us, ∀ row ∈ u, (List.ofFn (fun j =>
      (momentPairObservationFeature l r row j)^2)).sum ≤ R^2)
    (hn : ∀ row ∈ unit, (List.ofFn (fun j =>
      (momentPairObservationFeature l r row j)^2)).sum ≤ R^2)
    (hard : ∀ row ∈ unit, |momentPairObservationFeature l r row 0| ≤ A ∧
      |momentPairObservationFeature l r row 1| ≤ B) :
    |momentPairValue (momentPairProtectedData (unit::us)) g h l r -
      momentPairValue (momentPairProtectedData us) g h l r| ≤ momentPairScalarRadius g h l r b A B R := by
  have hb' : (unit.length : Rat) ≤ b := by exact_mod_cast hb
  unfold momentPairScalarRadius
  split
  · rename_i hs
    rcases hs with ⟨rfl,rfl,rfl,rfl⟩
    rw [momentPairProtectedSingleton_eq,momentPairProtectedSingleton_eq]
    simp only [List.map_cons,List.sum_cons,add_sub_cancel_right]
    have hnum : ∀ xs : List MomentPairObservation,
        momentGroupedNumerator (xs.map (fun row => [momentPairObservationFeature [] [] row]))
          (finProdFinEquiv (0,1)) = (xs.length : Rat) := by
      intro xs
      induction xs with
      | nil => simp [momentGroupedNumerator]
      | cons x xs ih =>
        simp only [momentGroupedNumerator,List.map_cons,List.sum_cons] at ih ⊢
        rw [ih]
        simp [momentGroupedBucketLift,momentOuterProduct,momentGroupedBucketSum,
          momentPairObservationFeature,Nat.cast_add,add_comm]
    have hlen : (unit.map (fun row => [momentPairObservationFeature [] [] row])).flatten.length =
        unit.length := by simp [List.length_flatten,List.map_map,Function.comp_def]
    rw [momentGroupedGram,hnum,hlen]
    by_cases hu : unit.length = 0
    · simp [hu,le_min]
    have hpos : (1 : Rat) ≤ unit.length := by exact_mod_cast (show 1 ≤ unit.length by omega)
    rw [div_self (by exact_mod_cast hu),abs_one]
    exact le_min le_rfl (hpos.trans hb')
  split
  · rename_i hg
    rcases hg with hg | hg <;> subst g
    · rw [momentPairSingletonOuter_eq,momentPairSingletonOuter_eq]
      simp only [List.flatten_cons,List.map_append,List.sum_append,add_sub_cancel_right]
      refine (momentAbsListSum_le unit _ (fun _ => A*B) ?_).trans ?_
      · intro row hr
        simp only [List.prod_append,abs_mul]
        exact mul_le_mul (hard row hr).1 (hard row hr).2 (abs_nonneg _) hA
      · simp [List.sum_replicate,nsmul_eq_mul,mul_assoc,
          mul_le_mul_of_nonneg_right hb' (mul_nonneg hA hB)]
    · have hgram (bs : List (List (Fin 2 → Rat))) (hm : bs.flatten.length = unit.length)
          (hx : ∀ x ∈ bs.flatten, |x 0| ≤ A ∧ |x 1| ≤ B) :
          |momentGroupedGram bs (finProdFinEquiv (0,1))| ≤ (b : Rat)*A*B := by
        refine (momentGroupedGram_cross_le bs A B hA hB hx).trans ?_
        rw [hm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb' hA) hB
      have hshared (key : Option Nat) :
          |momentPairValue (momentPairProtectedData (unit::us)) .privacyUnit (momentPairSharedGroup key) l r -
            momentPairValue (momentPairProtectedData us) .privacyUnit (momentPairSharedGroup key) l r|
            ≤ (b : Rat)*A*B := by
        rw [momentPairProtectedOuter_eq,momentPairProtectedOuter_eq]
        simp only [momentPairProtectedFeatures,List.map_cons,List.sum_cons,add_sub_cancel_right]
        let rows := unit.map (fun row => (key.elim 0 row.key,momentPairObservationFeature l r row))
        let keys := (rows.map Prod.fst).dedup
        have hk : keys.Nodup := List.nodup_dedup _
        have hc : rows.map Prod.fst ⊆ keys := fun _ h => List.mem_dedup.mpr h
        change |momentSharedInner rows _| ≤ _
        rw [momentSharedInner_roster rows keys hk hc]
        apply hgram
        · rw [momentKeyRoster_mass rows keys hk hc]
          simp [rows]
        intro x hm
        obtain ⟨bucket,hb,hmem⟩ := List.mem_flatten.mp hm
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
        obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hmem
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
        exact hard u hu
      cases h
      · exact hshared none
      · exact hshared (some _)
      · rw [momentPairValue_same,momentPairValue_same]
        exact hshared none
      · rw [momentPairProtectedSingleton_eq,momentPairProtectedSingleton_eq]
        simp only [List.map_cons,List.sum_cons,add_sub_cancel_right]
        apply hgram
        · simp [List.length_flatten,List.map_map,Function.comp_def]
        intro x hx
        obtain ⟨rows,hrs,hxr⟩ := List.mem_flatten.mp hx
        obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hrs
        simp only [List.mem_singleton] at hxr
        rw [hxr]
        exact hard row hr
  exact momentPairProtected_insert g h l r us unit b hb R hR ho hn

end OpenDP
