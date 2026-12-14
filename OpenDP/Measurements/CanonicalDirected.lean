module

public import OpenDP.Measurements.CanonicalJump
public import OpenDP.Measurements.CanonicalProfile

@[expose] public section

namespace OpenDP.Canonical

set_option warningAsError true

def doubleBracket (a g : Rat) (p : Rat × Rat) : Rat × Rat :=
  (gridDown g (p.1*(2+a*p.1)),gridUp g (p.2*(2+a*p.2)))

/-- Compose two blocks of affine iterations with outward rounding. -/
def addBracket (a g : Rat) (p q : Rat × Rat) : Rat × Rat :=
  (gridDown g (p.1+q.1+a*p.1*q.1),gridUp g (p.2+q.2+a*p.2*q.2))

theorem addBracket_sound (a g : Rat) (ha : 0 ≤ a) (hg : 0 < g)
    (n m : Nat) (p q : Rat × Rat)
    (hp : 0 ≤ p.1 ∧ p.1 ≤ geom a n ∧ geom a n ≤ p.2)
    (hq : 0 ≤ q.1 ∧ q.1 ≤ geom a m ∧ geom a m ≤ q.2) :
    0 ≤ (addBracket a g p q).1 ∧
    (addBracket a g p q).1 ≤ geom a (n+m) ∧
    geom a (n+m) ≤ (addBracket a g p q).2 := by
  have hn := geom_nonneg a ha n
  have hm := geom_nonneg a ha m
  have hlow := mul_le_mul (mul_le_mul_of_nonneg_left hp.2.1 ha) hq.2.1
    hq.1 (mul_nonneg ha hn)
  have hhigh := mul_le_mul (mul_le_mul_of_nonneg_left hp.2.2 ha) hq.2.2
    hm (mul_nonneg ha (hn.trans hp.2.2))
  unfold addBracket
  dsimp only
  rw [geom_add]
  exact ⟨gridDown_nonneg g _ hg (add_nonneg (add_nonneg hp.1 hq.1) (mul_nonneg (mul_nonneg ha hp.1) hq.1)),
    (gridDown_le g _ hg).trans (by linarith [hp.2.1,hq.2.1]),
    (show geom a n+geom a m+a*geom a n*geom a m ≤ p.2+q.2+a*p.2*q.2
      by linarith [hp.2.2,hq.2.2]).trans (le_gridUp g _ hg)⟩

/-- Build dyadic powers once, then greedily combine them on the return
    path. Each accepted block is wholly inside the affine segment. -/
def largestBlock (a g limit : Rat) : Nat → Nat → (Rat × Rat) → Option (Nat × (Rat × Rat))
  | 0, k, p => if p.2 ≤ limit then some (2^k,p) else none
  | fuel+1, k, p =>
    if p.2 ≤ limit then
      match largestBlock a g limit fuel (k+1) (doubleBracket a g p) with
      | none => some (2^k,p)
      | some (n,q) =>
        let r := addBracket a g p q
        if r.2 ≤ limit then some (2^k+n,r) else some (n,q)
    else none

theorem largestBlock_sound (a g limit : Rat) (ha : 0 ≤ a) (hg : 0 < g)
    (fuel k : Nat) (p : Rat × Rat)
    (hp : p = geomBracket a g k) (j : Nat) (q : Rat × Rat)
    (h : largestBlock a g limit fuel k p = some (j,q)) :
    (0 ≤ q.1 ∧ q.1 ≤ geom a j ∧ geom a j ≤ q.2) ∧ q.2 ≤ limit := by
  induction fuel generalizing k p j q with
  | zero =>
    have hpow : 0 ≤ p.1 ∧ p.1 ≤ geom a (2^k) ∧ geom a (2^k) ≤ p.2 := by
      rw [hp]
      exact geomBracket_sound a g ha hg k
    simp only [largestBlock] at h
    split at h
    · rename_i he
      cases Option.some.inj h
      exact ⟨hpow,he⟩
    · contradiction
  | succ fuel ih =>
    have hpow : 0 ≤ p.1 ∧ p.1 ≤ geom a (2^k) ∧ geom a (2^k) ≤ p.2 := by
      rw [hp]
      exact geomBracket_sound a g ha hg k
    simp only [largestBlock] at h
    split at h
    next he =>
      cases hr : largestBlock a g limit fuel (k+1) (doubleBracket a g p) with
      | none =>
        rw [hr] at h
        cases Option.some.inj h
        exact ⟨hpow,he⟩
      | some z =>
        obtain ⟨n,r⟩ := z
        rw [hr] at h
        have hp' : doubleBracket a g p = geomBracket a g (k+1) := by
          rw [hp]
          rfl
        have hnext := ih (k+1) (doubleBracket a g p) hp' n r hr
        dsimp only at h
        split at h
        · rename_i hfit
          cases Option.some.inj h
          exact ⟨addBracket_sound a g ha hg _ _ _ _ hpow hnext.1,hfit⟩
        · cases Option.some.inj h
          exact hnext
    · contradiction

def selectBlock (s : Constraints) (u g : Rat) : Option (Nat × (Rat × Rat)) :=
  let l := s.active u
  let limit := (s.nextEnd u-u)/l.eval u
  largestBlock l.a g limit ((requiredFuel s u).log2+1) 0 (1,1)

theorem selectBlock_sound (s : Constraints) (hs : s.Valid) (hc : s.fixed < 1/2)
    (u g : Rat) (hu : 0 < u) (huc : u < s.fixed) (hg : 0 < g) (k : Nat) (p : Rat × Rat)
    (h : selectBlock s u g = some (k,p)) :
    (0 ≤ p.1 ∧ p.1 ≤ geom (s.active u).a k ∧ geom (s.active u).a k ≤ p.2) ∧
      u+(s.active u).eval u*p.2 ≤ s.nextEnd u := by
  have hpos : 0 < (s.active u).eval u := by
    rw [s.active_eval]
    exact s.drift_pos hs hc u hu huc.le
  obtain ⟨he,hb⟩ := largestBlock_sound _ _ _ (hs _ (s.active_mem u)).1 hg _ 0 (1,1) rfl k p h
  have hh := (le_div_iff₀ hpos).mp hb
  exact ⟨he,by linarith⟩

def roundedBlockEnd (s : Constraints) (u g : Rat) (upper : Bool) (p : Rat × Rat) : Rat :=
  let l := s.active u
  if upper then min (s.nextEnd u) (gridUp g (u+l.eval u*p.2))
  else gridDown g (u+l.eval u*p.1)

/-- Accept a rounded block only when it makes at least the progress of
    one exact step. This retains the existing reference fuel bound. -/
def directedStep (s : Constraints) (u g : Rat) (upper : Bool) : Rat × Nat :=
  match selectBlock s u g with
  | some (k,p) =>
    let q := roundedBlockEnd s u g upper p
    if s.step u ≤ q then (q,k) else (s.step u,1)
  | none => (s.step u,1)

def directionLe (upper : Bool) (x y : Rat) : Prop :=
  if upper then x ≤ y else y ≤ x

theorem directionLe_refl (upper : Bool) (x : Rat) : directionLe upper x x := by
  cases upper <;> exact le_rfl

theorem directionLe_trans (upper : Bool) (x y z : Rat)
    (h : directionLe upper x y) (h' : directionLe upper y z) :
    directionLe upper x z := by
  cases upper
  · exact le_trans h' h
  · exact le_trans h h'

theorem directionLe_sub (upper : Bool) (x y z : Rat) (h : directionLe upper x y) :
    directionLe upper (x-z) (y-z) := by
  cases upper <;> exact sub_le_sub_right h z

theorem directedStep_sound (s : Constraints) (hs : s.Valid) (hc : s.fixed < 1/2)
    (u g : Rat) (upper : Bool) (hu : 0 < u) (huc : u < s.fixed) (hg : 0 < g) :
    let r := directedStep s u g upper
    s.step u ≤ r.1 ∧ r.1 ≤ 1-s.fixed ∧
      directionLe upper (lowerQuantile s u) (lowerQuantile s r.1-(r.2 : Rat)) := by
  dsimp only
  have hstep : 0 < s.step u := by
    unfold Constraints.step
    linarith [s.drift_pos hs hc u hu huc.le]
  have hdefault : s.step u ≤ s.step u ∧ s.step u ≤ 1-s.fixed ∧
      directionLe upper (lowerQuantile s u) (lowerQuantile s (s.step u)-(1 : Rat)) := by
    refine ⟨le_rfl,s.step_le hs u huc.le,?_⟩
    rw [← lowerQuantile_tail s hs hc u hu huc]
    exact directionLe_refl _ _
  unfold directedStep
  cases h : selectBlock s u g with
  | none => exact hdefault
  | some z =>
    obtain ⟨k,p⟩ := z
    dsimp only
    split
    next hq =>
      obtain ⟨hb,hend⟩ := selectBlock_sound s hs hc u g hu huc hg k p h
      let l := s.active u
      obtain ⟨h0,hlo,hhi⟩ := hb
      have hd : 0 < l.eval u := by
        change 0 < (s.active u).eval u
        rw [s.active_eval]
        exact s.drift_pos hs hc u hu huc.le
      let lo := u+l.eval u*p.1
      let hi := u+l.eval u*p.2
      have hle : lo ≤ hi := by
        dsimp [lo,hi]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hlo.trans hhi) hd.le) _
      have hhiend : hi ≤ s.nextEnd u := hend
      have hupper : hi ≤ 1-s.fixed := by
        have hh := hhiend.trans (s.nextEnd_le_fixed u)
        linarith
      have hj := lowerQuantile_bracket_jump s hs hc u hu huc k p ⟨h0,hlo,hhi⟩ hend
      dsimp only at hj
      let q := roundedBlockEnd s u g upper p
      have hq0 : 0 < q := hstep.trans_le hq
      have mono (x y : Rat) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1-s.fixed) :
          lowerQuantile s x ≤ lowerQuantile s y := by
        rcases lt_or_eq_of_le hxy with ht | ht
        · exact (lowerQuantile_strict s hs hc x y hx ht hy).le
        · rw [ht]
      refine ⟨hq,?_,?_⟩
      · cases upper
        · change gridDown g lo ≤ _
          exact (gridDown_le g lo hg).trans (hle.trans hupper)
        · change min (s.nextEnd u) (gridUp g hi) ≤ _
          have h' := (min_le_left (s.nextEnd u) (gridUp g hi)).trans (s.nextEnd_le_fixed u)
          linarith
      · cases upper
        · change lowerQuantile s q-(k : Rat) ≤ lowerQuantile s u
          have hqlo : q ≤ lo := gridDown_le g lo hg
          exact (sub_le_sub_right (mono q lo hq0 hqlo (hle.trans hupper)) _).trans hj.1
        · change lowerQuantile s u ≤ lowerQuantile s q-(k : Rat)
          have hhiq : hi ≤ q := le_min hhiend (le_gridUp g hi hg)
          have hqr : q ≤ 1-s.fixed := by
            have h' : q ≤ s.nextEnd u := min_le_left _ _
            have h'' := h'.trans (s.nextEnd_le_fixed u)
            linarith
          have hhi0 : 0 < hi := by
            have hlow : 0 < lo := by dsimp [lo]; positivity
            exact hlow.trans_le hle
          exact hj.2.trans (sub_le_sub_right (mono hi q hhi0 hhiq hqr) _)
    next => exact hdefault

/-- The zero-fuel clause is a reference fallback, not an approximation
    or a failure of the mechanism. In normal traversal the fuel bound
    is sufficient because every step advances by at least one recurrence. -/
def lowerBoundAt (s : Constraints) (g : Rat) (upper : Bool) : Nat → Rat → Rat
  | 0,u => lowerQuantile s u
  | n+1,u =>
    if u < s.fixed then
      let r := directedStep s u g upper
      lowerBoundAt s g upper n r.1-(r.2 : Rat)
    else centralQuantile s u

theorem lowerBoundAt_sound (s : Constraints) (hs : s.Valid) (hc : s.fixed < 1/2)
    (g : Rat) (hg : 0 < g) (upper : Bool) (n : Nat) (u : Rat)
    (hu : 0 < u) :
    directionLe upper (lowerQuantile s u) (lowerBoundAt s g upper n u) := by
  induction n generalizing u with
  | zero => exact directionLe_refl _ _
  | succ n ih =>
    by_cases h : u < s.fixed
    · rw [lowerBoundAt,ite_eq_left h]
      obtain ⟨hp,_,he⟩ := directedStep_sound s hs hc u g upper hu h hg
      have hp0 : 0 < (directedStep s u g upper).1 := by
        have hh := s.drift_pos hs hc u hu h.le
        unfold Constraints.step at hp
        linarith
      exact directionLe_trans upper _ _ _ he
        (directionLe_sub upper _ _ _ (ih _ hp0))
    · rw [lowerBoundAt,ite_eq_right h,lowerQuantile_central s u (le_of_not_gt h)]
      exact directionLe_refl _ _

def quantileGrid (s : Constraints) (u : Rat) (refinements : Nat) : Rat :=
  (2 : Rat)^(2*(u.den.log2+s.width.den.log2+2)+64+refinements)

def directedQuantile (s : Constraints) (u : Rat) (upper : Bool) (refinements : Nat) : Rat :=
  let v := if u ≤ 1/2 then u else 1-u
  let g := quantileGrid s v refinements
  let b := lowerBoundAt s g (if u ≤ 1/2 then upper else !upper) (requiredFuel s v) v
  if u ≤ 1/2 then b else -b

theorem directedQuantile_sound (s : Constraints) (hs : s.Valid) (hc : s.fixed < 1/2)
    (u : Rat) (hu : 0 < u) (hu1 : u < 1) (upper : Bool) (refinements : Nat) :
    directionLe upper (quantile s u) (directedQuantile s u upper refinements) := by
  unfold directedQuantile quantile
  by_cases h : u ≤ 1/2
  · simp only [ite_eq_left h]
    exact lowerBoundAt_sound s hs hc _ (by unfold quantileGrid; positivity) upper _ _ hu
  · simp only [ite_eq_right h]
    have hb := lowerBoundAt_sound s hs hc (quantileGrid s (1-u) refinements)
      (by unfold quantileGrid; positivity) (!upper) (requiredFuel s (1-u)) (1-u) (by linarith)
    cases upper <;> exact neg_le_neg hb

/-- The pruned constraints follow exactly the same reference recurrence
    at positive probabilities, including the final central step. -/
theorem prune_advance (s : Constraints) (hs : s.Valid) (hc0 : 0 < s.fixed)
    (hc : s.fixed < 1/2) (n : Nat) (u : Rat) (hu : 0 < u) :
    advance (prune s) n u = advance s n u := by
  have hf := prune_fixed s hs hc0
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    by_cases h : u < s.fixed
    · have ht : u < (prune s).fixed := by rwa [hf]
      have he : (prune s).step u = s.step u := by
        unfold Constraints.step
        rw [prune_drift s hc0 u hu.le h.le]
      have hp : 0 < s.step u := by
        unfold Constraints.step
        linarith [s.drift_pos hs hc u hu h.le]
      simp only [advance,ite_eq_left ht,ite_eq_left h,he,ih _ hp]
    · have ht : ¬ u < (prune s).fixed := by rwa [hf]
      simp [advance,h,ht]

theorem prune_lowerQuantile (s : Constraints) (hs : s.Valid) (hc0 : 0 < s.fixed)
    (hc : s.fixed < 1/2) (u : Rat) (hu : 0 < u) :
    lowerQuantile (prune s) u = lowerQuantile s u := by
  have hf := prune_fixed s hs hc0
  have hw : (prune s).width = s.width := by simp [Constraints.width,hf]
  unfold lowerQuantile quantileAt requiredFuel centralQuantile
  rw [hf,hw,prune_advance s hs hc0 hc _ u hu]

theorem prune_quantile (s : Constraints) (hs : s.Valid) (hc0 : 0 < s.fixed)
    (hc : s.fixed < 1/2) (u : Rat) (hu : 0 < u) (hu1 : u < 1) :
    quantile (prune s) u = quantile s u := by
  by_cases h : u ≤ 1/2
  · simp only [quantile,ite_eq_left h,prune_lowerQuantile s hs hc0 hc u hu]
  · simp only [quantile,ite_eq_right h,prune_lowerQuantile s hs hc0 hc (1-u) (by linarith)]

end OpenDP.Canonical
