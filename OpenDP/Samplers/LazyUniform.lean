module

public import OpenDP.Samplers.Block
public meta import Mathlib.Algebra.Order.Floor.Semiring
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public meta import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open scoped ENNReal
open MeasureTheory

namespace OpenDP.Compact.Sampler

open OpenDP.Sampling (Byte)

set_option warningAsError true

/-- A prefix of a uniform real in [0,1), in base 256. The digits already
    observed are retained; a refinement samples only the next byte. -/
structure UniformPrefix where
  length : Nat
  digits : Fin (blockSize length)
  deriving DecidableEq

namespace UniformPrefix

def empty : UniformPrefix := ⟨0, ⟨0, by decide⟩⟩

def append (p : UniformPrefix) (b : Byte) : UniformPrefix :=
  ⟨p.length+1, appendByte (p.digits,b)⟩

def refine (p : UniformPrefix) : Sampler UniformPrefix :=
  map p.append byte

def lower (p : UniformPrefix) : Rat :=
  (p.digits.val : Rat) / blockSize p.length

def upper (p : UniformPrefix) : Rat :=
  ((p.digits.val : Rat)+1) / blockSize p.length

theorem den_pos (p : UniformPrefix) : 0 < blockSize p.length := by
  rw [blockSize_eq_pow]
  positivity

theorem refine_normalized (p : UniformPrefix) : p.refine.Normalized := by
  apply map_normalized
  change (∑' b : Byte, byte.law b) = 1
  simp only [law_byte, tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

theorem refine_consumes (p : UniformPrefix) (c : Cursor) (q : UniformPrefix) (d : Cursor)
    (h : p.refine.run c = some (q,d)) : d.view.length < c.view.length :=
  bind_left_consumes byte (fun b => pure (p.append b))
    (fun _ _ _ h => Cursor.read_progress (by simpa only [run_byte] using h)) c q d h

/-- Half-open cells give a unique interpretation even at dyadic boundaries.
    This predicate is proof-only; the executable comparisons use exact
    rational endpoints, whose denominators are powers of two. -/
def contains (p : UniformPrefix) (x : ℝ) : Prop :=
  (p.digits.val : ℝ) ≤ x * (blockSize p.length : ℝ) ∧
    x * (blockSize p.length : ℝ) < (p.digits.val : ℝ)+1

theorem contains_bounds (p : UniformPrefix) (x : ℝ) :
    p.contains x ↔ (p.lower : ℝ) ≤ x ∧ x < (p.upper : ℝ) := by
  have hd : (0 : ℝ) < blockSize p.length := by exact_mod_cast p.den_pos
  unfold contains lower upper
  push_cast
  rw [div_le_iff₀ hd, lt_div_iff₀ hd]

theorem lower_nonneg (p : UniformPrefix) : 0 ≤ (p.lower : ℝ) := by
  unfold lower
  push_cast
  positivity

theorem contains_append (p : UniformPrefix) (b : Byte) (x : ℝ) :
    (p.append b).contains x ↔
      (b.val : ℝ) ≤ 256 * (x * (blockSize p.length : ℝ) - p.digits.val) ∧
      256 * (x * (blockSize p.length : ℝ) - p.digits.val) < (b.val : ℝ)+1 := by
  unfold contains append appendByte
  simp only [blockSize, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> intro h <;> constructor <;> nlinarith [h.1,h.2]

theorem parent_contains (p : UniformPrefix) (b : Byte) (x : ℝ)
    (h : (p.append b).contains x) : p.contains x := by
  rw [contains_append] at h
  have hb : (b.val : ℝ) < 256 := by exact_mod_cast b.isLt
  have h0 : (0 : ℝ) ≤ b.val := by positivity
  have hb' : (b.val : ℝ)+1 ≤ 256 := by
    exact_mod_cast (show b.val+1 ≤ 256 by omega)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem unique_child (p : UniformPrefix) (x : ℝ) (h : p.contains x) :
    ∃! b : Byte, (p.append b).contains x := by
  let t : ℝ := 256 * (x * (blockSize p.length : ℝ) - p.digits.val)
  have h0 : 0 ≤ t := by dsimp [t]; linarith [h.1]
  have h1 : t < 256 := by dsimp [t]; linarith [h.2]
  let b : Byte := ⟨Nat.floor t, (Nat.floor_lt h0).2 (by norm_num; exact h1)⟩
  refine ⟨b, ?_, ?_⟩
  · change (p.append b).contains x
    rw [contains_append]
    exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one t⟩
  · intro c hc
    change (p.append c).contains x at hc
    rw [contains_append] at hc
    apply Fin.ext
    exact ((Nat.floor_eq_iff h0).2 hc).symm

/-- Density of the conditional uniform on a prefix cell. The probability
    of a child is exactly 1/256 and its density is 256 times the parent's. -/
noncomputable def density (p : UniformPrefix) (x : ℝ) : ℝ≥0∞ := by
  classical
  exact if p.contains x then (blockSize p.length : ℝ≥0∞) else 0

theorem refine_density (p : UniformPrefix) (x : ℝ) :
    (∑ b : Byte, byte.law b * (p.append b).density x) = p.density x := by
  classical
  by_cases h : p.contains x
  · obtain ⟨b, hchild, huniq⟩ := p.unique_child x h
    rw [Finset.sum_eq_single b]
    · rw [law_byte,density,ite_eq_left hchild,density,ite_eq_left h]
      change (1/256 : ℝ≥0∞) * (↑(blockSize p.length * 256) : ℝ≥0∞) = _
      simp only [Nat.cast_mul,Nat.cast_ofNat,one_div]
      calc
        _ = (256 : ℝ≥0∞)⁻¹ * 256 * (blockSize p.length : ℝ≥0∞) := by ac_rfl
        _ = _ := by rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]
    · intro c _ hc
      have hn : ¬ (p.append c).contains x := fun he => hc (huniq c he)
      simp [density,hn]
    · simp
  · have hn (b : Byte) : ¬ (p.append b).contains x :=
      fun he => h (p.parent_contains b x he)
    simp [density,h,hn]

end UniformPrefix

/-- Compare m U < X or m U < X², without sampling either real to
    completion. These are the only comparisons needed for the two
    exponential factories. All executable arithmetic is exact dyadic. -/
def lazyTrialDecision (m : Nat) (square : Bool) (u x : UniformPrefix) : Option Bool :=
  let lower := if square then x.lower*x.lower else x.lower
  let upper := if square then x.upper*x.upper else x.upper
  if (m : Rat)*u.upper ≤ lower then some true
  else if upper ≤ (m : Rat)*u.lower then some false
  else none

theorem lazyTrialDecision_sound (m : Nat) (hm : 0 < m) (square : Bool)
    (u x : UniformPrefix) (v w : ℝ) (hu : u.contains v) (hx : x.contains w)
    (b : Bool) (h : lazyTrialDecision m square u x = some b) :
    b = true ↔ (m : ℝ)*v < (if square then w*w else w) := by
  have hv := (u.contains_bounds v).1 hu
  have hw := (x.contains_bounds w).1 hx
  have h0 := x.lower_nonneg
  have hw0 := h0.trans hw.1
  have hupper0 := hw0.trans hw.2.le
  have hlow : (if square then (x.lower : ℝ)*(x.lower : ℝ) else (x.lower : ℝ)) ≤
      (if square then w*w else w) := by
    cases square
    · exact hw.1
    · exact mul_le_mul hw.1 hw.1 h0 hw0
  have hhigh : (if square then w*w else w) ≤
      (if square then (x.upper : ℝ)*(x.upper : ℝ) else (x.upper : ℝ)) := by
    cases square
    · exact hw.2.le
    · exact mul_le_mul hw.2.le hw.2.le hw0 hupper0
  let lo := if square then x.lower*x.lower else x.lower
  let hi := if square then x.upper*x.upper else x.upper
  have hlo : (lo : ℝ) ≤ (if square then w*w else w) := by
    cases square <;> simpa [lo] using hlow
  have hhi : (if square then w*w else w) ≤ (hi : ℝ) := by
    cases square <;> simpa [hi] using hhigh
  change (if (m : Rat)*u.upper ≤ lo then some true
    else if hi ≤ (m : Rat)*u.lower then some false else none) = some b at h
  by_cases hl : (m : Rat)*u.upper ≤ lo
  · rw [ite_eq_left hl] at h
    have he : b = true := (Option.some.inj h).symm
    subst b
    have hl' : (m : ℝ)*(u.upper : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hl
    exact ⟨fun _ => (mul_lt_mul_of_pos_left hv.2 (by exact_mod_cast hm)).trans_le
      (hl'.trans hlo), fun _ => rfl⟩
  · rw [ite_eq_right hl] at h
    by_cases hr : hi ≤ (m : Rat)*u.lower
    · rw [ite_eq_left hr] at h
      have he : b = false := (Option.some.inj h).symm
      subst b
      have hr' : (hi : ℝ) ≤ (m : ℝ)*(u.lower : ℝ) := by exact_mod_cast hr
      have hnot := hhi.trans (hr'.trans (mul_le_mul_of_nonneg_left hv.1 (by positivity)))
      exact ⟨fun h => Bool.noConfusion h, fun h => (not_lt_of_ge hnot h).elim⟩
    · rw [ite_eq_right hr] at h
      contradiction

abbrev TrialState := UniformPrefix × UniformPrefix

def lazyTrialBody (m : Nat) (square : Bool) (s : TrialState) :
    Sampler (Sum (Bool × TrialState) TrialState) :=
  match lazyTrialDecision m square s.1 s.2 with
  | some b => pure (.inl (b,s))
  | none => map (fun (a,b) => .inr (s.1.append a,s.2.append b)) (pair byte byte)

theorem lazyTrialProgress (m : Nat) (square : Bool) :
    Progress (lazyTrialBody m square) := by
  intro s c t d h
  change (lazyTrialBody m square s).run c = some (.inr t,d) at h
  cases he : lazyTrialDecision m square s.1 s.2 with
  | some b => simp [lazyTrialBody,he] at h
  | none =>
    simp only [lazyTrialBody,he] at h
    exact bind_left_consumes (pair byte byte)
      (fun z => pure (Sum.inr (s.1.append z.1,s.2.append z.2) : Sum (Bool × TrialState) TrialState))
      (fun c z d h => bind_left_consumes byte
        (fun a => byte.bind fun b => pure (a,b))
        (fun _ _ _ h => Cursor.read_progress (by simpa only [run_byte] using h)) c z d h)
      c (Sum.inr t) d h

/-- Return both updated prefixes, not just the Boolean: future trials must
    retain the already observed digits of X. -/
def lazyTrial (m : Nat) (square : Bool) (u x : UniformPrefix) :
    Sampler (Bool × TrialState) :=
  loop (lazyTrialBody m square) (lazyTrialProgress m square) (u,x)

/-- One step of the logical execution, exposing exactly the two new
    digits read on an unresolved comparison. -/
theorem lazyTrial_step (m : Nat) (square : Bool) (s : TrialState) (xs : List Byte) :
    (lazyTrial m square s.1 s.2).logical xs =
      match lazyTrialDecision m square s.1 s.2 with
      | some b => some ((b,s),xs)
      | none => match xs with
        | a::b::rest => (lazyTrial m square (s.1.append a) (s.2.append b)).logical rest
        | _ => none := by
  let next : Sum (Bool × TrialState) TrialState → Sampler (Bool × TrialState) := fun
    | .inl v => pure v
    | .inr t => lazyTrial m square t.1 t.2
  have he : (lazyTrial m square s.1 s.2).logical =
      ((lazyTrialBody m square s).bind next).logical := by
    funext tape
    unfold logical
    rw [run_bind]
    change viewResult (loopRun (lazyTrialBody m square) (lazyTrialProgress m square) s
      (cursor tape)) = viewResult ((lazyTrialBody m square s).run (cursor tape) >>= fun (z,d) =>
        (next z).run d)
    rw [loopRun_eq]
    cases hr : (lazyTrialBody m square s).run (cursor tape) with
    | none => rfl
    | some r =>
      obtain ⟨z,d⟩ := r
      cases z <;> rfl
  have hpure {A : Type} (a : A) (tape : List Byte) :
      (pure a).logical tape = some (a,tape) := by
    change some (a,(cursor tape).view) = _
    rw [view_cursor]
  have hbyte : byte.logical = Sampling.readByte := by
    funext tape
    unfold logical
    rw [run_byte,read_refines,view_cursor]
  rw [he,logical_bind]
  cases hd : lazyTrialDecision m square s.1 s.2 with
  | some b =>
    rw [show lazyTrialBody m square s = pure (.inl (b,s)) by simp [lazyTrialBody,hd]]
    change ((pure (.inl (b,s)) : Sampler (Sum (Bool × TrialState) TrialState)).logical xs >>=
      fun (z,rest) => (next z).logical rest) = _
    rw [hpure]
    change (pure (b,s)).logical xs = _
    exact hpure _ _
  | none =>
    rw [show lazyTrialBody m square s =
      map (fun (a,b) => Sum.inr (s.1.append a,s.2.append b)) (pair byte byte) by
        simp [lazyTrialBody,hd]]
    simp only [map,pair,logical_bind,hbyte]
    cases xs with
    | nil => rfl
    | cons a xs =>
      cases xs with
      | nil => rfl
      | cons b rest =>
        change ((pure (a,b)).logical rest >>= fun (ab,tail) =>
          (pure (Sum.inr (s.1.append ab.1,s.2.append ab.2) :
            Sum (Bool × TrialState) TrialState)).logical tail) >>= (fun (z,tail) =>
              (next z).logical tail) = _
        rw [hpure]
        change ((pure (Sum.inr (s.1.append a,s.2.append b) :
          Sum (Bool × TrialState) TrialState)).logical rest >>= fun (z,tail) =>
            (next z).logical tail) = _
        rw [hpure]
        rfl

/-- A compatible successful trace certifies the real predicate, retains
    both latent numbers and consumes precisely the appended digits. -/
theorem lazyTrial_trace (m : Nat) (hm : 0 < m) (square : Bool)
    (s t : TrialState) (xs : List Byte) (b : Bool) (v w : ℝ)
    (hr : (lazyTrial m square s.1 s.2).logical xs = some ((b,t),[]))
    (hv : t.1.contains v) (hw : t.2.contains w) :
    s.1.contains v ∧ s.2.contains w ∧
      (b = true ↔ (m : ℝ)*v < (if square then w*w else w)) ∧
      s.1.length+s.2.length+xs.length = t.1.length+t.2.length := by
  cases hd : lazyTrialDecision m square s.1 s.2 with
  | some z =>
    simp only [lazyTrial_step,hd] at hr
    have he := Option.some.inj hr
    have hz : z = b := congrArg (fun a => a.1.1) he
    have ht : s = t := congrArg (fun a => a.1.2) he
    have hxs : xs = [] := congrArg Prod.snd he
    subst t
    subst z
    subst xs
    exact ⟨hv,hw,lazyTrialDecision_sound m hm square s.1 s.2 v w hv hw b hd,by simp⟩
  | none =>
    simp only [lazyTrial_step,hd] at hr
    cases xs with
    | nil => contradiction
    | cons a xs =>
      cases xs with
      | nil => contradiction
      | cons c rest =>
        obtain ⟨h1,h2,hb,hlen⟩ := lazyTrial_trace m hm square
          (s.1.append a,s.2.append c) t rest b v w hr hv hw
        refine ⟨s.1.parent_contains a v h1,s.2.parent_contains c w h2,hb,?_⟩
        simp only [UniformPrefix.append,List.length_cons] at hlen ⊢
        omega
termination_by xs.length

/-- Given two latent reals, at most one successful minimal entropy trace
    can retain both. Each unresolved step selects their unique children. -/
theorem lazyTrial_trace_unique (m : Nat) (hm : 0 < m) (square : Bool)
    (s t t' : TrialState) (xs ys : List Byte) (b b' : Bool) (v w : ℝ)
    (hx : (lazyTrial m square s.1 s.2).logical xs = some ((b,t),[]))
    (hy : (lazyTrial m square s.1 s.2).logical ys = some ((b',t'),[]))
    (hv : t.1.contains v) (hw : t.2.contains w)
    (hv' : t'.1.contains v) (hw' : t'.2.contains w) : xs = ys := by
  cases hd : lazyTrialDecision m square s.1 s.2 with
  | some z =>
    simp only [lazyTrial_step,hd] at hx hy
    exact (congrArg Prod.snd (Option.some.inj hx)).trans
      (congrArg Prod.snd (Option.some.inj hy)).symm
  | none =>
    simp only [lazyTrial_step,hd] at hx hy
    cases xs with
    | nil => contradiction
    | cons a xs =>
      cases xs with
      | nil => contradiction
      | cons c rest =>
        cases ys with
        | nil => contradiction
        | cons a' ys =>
          cases ys with
          | nil => contradiction
          | cons c' rest' =>
            obtain ⟨h1,h2,_,_⟩ := lazyTrial_trace m hm square
              (s.1.append a,s.2.append c) t rest b v w hx hv hw
            obtain ⟨h1',h2',_,_⟩ := lazyTrial_trace m hm square
              (s.1.append a',s.2.append c') t' rest' b' v w hy hv' hw'
            obtain ⟨d,_,hu⟩ := s.1.unique_child v (s.1.parent_contains a v h1)
            obtain ⟨e,_,hwuniq⟩ := s.2.unique_child w (s.2.parent_contains c w h2)
            have ha := (hu a h1).trans (hu a' h1').symm
            have hc := (hwuniq c h2).trans (hwuniq c' h2').symm
            subst a'
            subst c'
            have hrest := lazyTrial_trace_unique m hm square
              (s.1.append a,s.2.append c) t t' rest rest' b b' v w hx hy hv hw hv' hw'
            rw [hrest]
termination_by xs.length

theorem UniformPrefix.upper_le_one (p : UniformPrefix) : (p.upper : ℝ) ≤ 1 := by
  have hd : (0 : ℝ) < blockSize p.length := by exact_mod_cast p.den_pos
  unfold UniformPrefix.upper
  push_cast
  apply (div_le_iff₀ hd).2
  rw [one_mul]
  exact_mod_cast (Nat.succ_le_of_lt p.digits.isLt)

theorem UniformPrefix.width (p : UniformPrefix) :
    (p.upper : ℝ) - (p.lower : ℝ) = 1 / (blockSize p.length : ℝ) := by
  unfold UniformPrefix.lower UniformPrefix.upper
  push_cast
  rw [add_div,add_sub_cancel_left]

private theorem blockSize_ge_succ (n : Nat) : n+1 ≤ blockSize n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change n+1+1 ≤ blockSize n * 256
    omega

/-- Sufficiently long prefixes have arbitrarily small width, uniformly
    over their digits. No numerical approximation enters the comparison. -/
theorem prefix_width_eventually (e : ℝ) (he : 0 < e) :
    ∃ n : Nat, ∀ p : UniformPrefix, n ≤ p.length →
      (p.upper : ℝ)-(p.lower : ℝ) < e := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/e)
  refine ⟨n,fun p hp => ?_⟩
  have hd : (0 : ℝ) < blockSize p.length := by exact_mod_cast p.den_pos
  have hnd : (n : ℝ) ≤ blockSize p.length := by
    exact_mod_cast hp.trans ((Nat.le_succ _).trans (blockSize_ge_succ p.length))
  rw [UniformPrefix.width]
  apply (div_lt_iff₀ hd).2
  have hh := (div_lt_iff₀ he).1 (hn.trans_le hnd)
  simpa [mul_comm] using hh

/-- Every sufficiently refined prefix containing an interior point lies
    within its prescribed neighborhood. -/
theorem prefix_inside_eventually (l w u : ℝ) (hl : l < w) (hu : w < u) :
    ∃ n : Nat, ∀ p : UniformPrefix, p.contains w → n ≤ p.length →
      l ≤ (p.lower : ℝ) ∧ (p.upper : ℝ) ≤ u := by
  obtain ⟨n,hn⟩ := prefix_width_eventually (min (w-l) (u-w))
    (lt_min (sub_pos.mpr hl) (sub_pos.mpr hu))
  refine ⟨n,fun p hp hlen => ?_⟩
  have h := (p.contains_bounds w).mp hp
  have hw := hn p hlen
  constructor
  · linarith [min_le_left (w-l) (u-w)]
  · linarith [min_le_right (w-l) (u-w)]

/-- For a strict comparison, every sufficiently refined compatible pair
    must decide. Equality is the only possible nonterminating real pair. -/
theorem lazyTrial_eventual (m : Nat) (hm : 0 < m) (square : Bool)
    (v w : ℝ) (hne : (m : ℝ)*v ≠ (if square then w*w else w)) :
    ∃ n : Nat, ∀ s : TrialState, s.1.contains v → s.2.contains w →
      n ≤ s.1.length → n ≤ s.2.length →
      lazyTrialDecision m square s.1 s.2 ≠ none := by
  let f : ℝ := if square then w*w else w
  let e := |(m : ℝ)*v-f| / ((m : ℝ)+3)
  have hne' : (m : ℝ)*v-f ≠ 0 := sub_ne_zero.mpr hne
  have he : 0 < e := div_pos (abs_pos.mpr hne') (by positivity)
  have heq : e*((m : ℝ)+3) = |(m : ℝ)*v-f| :=
    div_mul_cancel₀ _ (by positivity)
  obtain ⟨n,hn⟩ := prefix_width_eventually e he
  refine ⟨n,fun s hv hw hu hx hnone => ?_⟩
  have huv := (s.1.contains_bounds v).1 hv
  have hxw := (s.2.contains_bounds w).1 hw
  have huw := hn s.1 hu
  have hxwidth := hn s.2 hx
  have hl0 := s.2.lower_nonneg
  have hh1 := s.2.upper_le_one
  have hw0 : 0 ≤ w := hl0.trans hxw.1
  have hw1 : w ≤ 1 := hxw.2.le.trans hh1
  have hlow : f - (if square then (s.2.lower : ℝ)*(s.2.lower : ℝ)
        else (s.2.lower : ℝ)) ≤ 2*e := by
    cases square
    · dsimp [f]
      linarith [hxw.2]
    · dsimp [f]
      nlinarith [mul_nonneg (show 0 ≤ e-(w-(s.2.lower : ℝ)) by linarith)
          (show 0 ≤ w+(s.2.lower : ℝ) by positivity),
        mul_nonneg he.le (show 0 ≤ 2-(w+(s.2.lower : ℝ)) by linarith)]
  have hhigh : (if square then (s.2.upper : ℝ)*(s.2.upper : ℝ)
        else (s.2.upper : ℝ)) - f ≤ 2*e := by
    cases square
    · dsimp [f]
      linarith [hxw.1]
    · dsimp [f]
      nlinarith [mul_nonneg (show 0 ≤ e-((s.2.upper : ℝ)-w) by linarith)
          (show 0 ≤ (s.2.upper : ℝ)+w by linarith),
        mul_nonneg he.le (show 0 ≤ 2-((s.2.upper : ℝ)+w) by linarith)]
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hleft := mul_le_mul_of_nonneg_left
    (show (s.1.upper : ℝ)-v ≤ e by linarith [huv.1]) hm0.le
  have hright := mul_le_mul_of_nonneg_left
    (show v-(s.1.lower : ℝ) ≤ e by linarith [huv.2]) hm0.le
  let lo := if square then s.2.lower*s.2.lower else s.2.lower
  let hi := if square then s.2.upper*s.2.upper else s.2.upper
  have hlo : f-(lo : ℝ) ≤ 2*e := by cases square <;> simpa [lo] using hlow
  have hhi : (hi : ℝ)-f ≤ 2*e := by cases square <;> simpa [hi] using hhigh
  change (if (m : Rat)*s.1.upper ≤ lo then some true
    else if hi ≤ (m : Rat)*s.1.lower then some false else none) = none at hnone
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hh : (m : ℝ)*v < f := hlt
    rw [abs_of_neg (sub_neg.mpr hh)] at heq
    have hr : (m : ℝ)*(s.1.upper : ℝ) ≤ (lo : ℝ) := by nlinarith [heq,he]
    have hr' : (m : Rat)*s.1.upper ≤ lo := by exact_mod_cast hr
    rw [ite_eq_left hr'] at hnone
    contradiction
  · have hh : f < (m : ℝ)*v := hgt
    rw [abs_of_pos (sub_pos.mpr hh)] at heq
    have hr : (hi : ℝ) ≤ (m : ℝ)*(s.1.lower : ℝ) := by nlinarith [heq,he]
    have hr' : hi ≤ (m : Rat)*s.1.lower := by exact_mod_cast hr
    by_cases h : (m : Rat)*s.1.upper ≤ lo
    · rw [ite_eq_left h] at hnone
      contradiction
    · rw [ite_eq_right h,ite_eq_left hr'] at hnone
      contradiction

/-- Every compatible non-boundary real pair has a successful minimal
    trace. Together with trace uniqueness this identifies the conditional
    law without assuming termination or independence of revealed digits. -/
theorem lazyTrial_trace_exists (m : Nat) (hm : 0 < m) (square : Bool)
    (s : TrialState) (v w : ℝ) (hv : s.1.contains v) (hw : s.2.contains w)
    (hne : (m : ℝ)*v ≠ (if square then w*w else w)) :
    ∃ (xs : List Byte) (b : Bool) (t : TrialState),
      (lazyTrial m square s.1 s.2).logical xs = some ((b,t),[]) ∧
      t.1.contains v ∧ t.2.contains w := by
  obtain ⟨n,hn⟩ := lazyTrial_eventual m hm square v w hne
  have hbounded (fuel : Nat) (s : TrialState) (hv : s.1.contains v) (hw : s.2.contains w)
      (hu : n ≤ s.1.length+fuel) (hx : n ≤ s.2.length+fuel) :
      ∃ (xs : List Byte) (b : Bool) (t : TrialState),
        (lazyTrial m square s.1 s.2).logical xs = some ((b,t),[]) ∧
        t.1.contains v ∧ t.2.contains w := by
    induction fuel generalizing s with
    | zero =>
      cases hd : lazyTrialDecision m square s.1 s.2 with
      | none => exact (hn s hv hw (by simpa using hu) (by simpa using hx) hd).elim
      | some b => exact ⟨[],b,s,by rw [lazyTrial_step,hd],hv,hw⟩
    | succ fuel ih =>
      cases hd : lazyTrialDecision m square s.1 s.2 with
      | some b => exact ⟨[],b,s,by rw [lazyTrial_step,hd],hv,hw⟩
      | none =>
        obtain ⟨a,ha,_⟩ := s.1.unique_child v hv
        obtain ⟨c,hc,_⟩ := s.2.unique_child w hw
        obtain ⟨xs,b,t,ht,hv',hw'⟩ := ih (s.1.append a,s.2.append c) ha hc
          (by change n ≤ s.1.length+1+fuel; omega)
          (by change n ≤ s.2.length+1+fuel; omega)
        exact ⟨a::c::xs,b,t,by rw [lazyTrial_step,hd]; exact ht,hv',hw'⟩
  exact hbounded n s hv hw (by omega) (by omega)

/-- A compatible minimal trace has exactly the probability of its
    refined cell relative to the starting cell. -/
private theorem lazyTrial_trace_weight (m : Nat) (hm : 0 < m) (square : Bool)
    (s t : TrialState) (xs : List Byte) (b : Bool) (v w : ℝ)
    (hr : (lazyTrial m square s.1 s.2).logical xs = some ((b,t),[]))
    (hv : t.1.contains v) (hw : t.2.contains w) :
    Sampling.weight xs * t.1.density v * t.2.density w =
      s.1.density v * s.2.density w := by
  obtain ⟨hs,hs',_,hlen⟩ := lazyTrial_trace m hm square s t xs b v w hr hv hw
  simp only [UniformPrefix.density,ite_eq_left hv,ite_eq_left hw,
    ite_eq_left hs,ite_eq_left hs',Sampling.weight,blockSize_eq_pow,Nat.cast_pow,
    Nat.cast_ofNat,one_div]
  rw [mul_assoc,← pow_add,← hlen,pow_add,pow_add]
  calc
    _ = ((256 : ℝ≥0∞)⁻¹)^xs.length * (256^xs.length) *
          (256^s.1.length * 256^s.2.length) := by ac_rfl
    _ = _ := by
      rw [← mul_pow,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_pow,one_mul]

/-- The comparison partitions the product of the two conditional uniform
    densities. The new prefixes retain the conditional distribution of
    each real, including the dependence of the result on both numbers.
    The excluded graph is a null set for the product uniform law. -/
theorem lazyTrial_density (m : Nat) (hm : 0 < m) (square : Bool)
    (s : TrialState) (b : Bool) (v w : ℝ)
    (hne : (m : ℝ)*v ≠ (if square then w*w else w)) :
    (∑' t : TrialState, (lazyTrial m square s.1 s.2).law (b,t) *
      t.1.density v * t.2.density w) =
      if (b = true ↔ (m : ℝ)*v < (if square then w*w else w)) then
        s.1.density v * s.2.density w else 0 := by
  classical
  let p := lazyTrial m square s.1 s.2
  let T := Σ t : TrialState, Sampling.Trace p.logical (b,t)
  let f (z : T) := Sampling.weight z.2.val * z.1.1.density v * z.1.2.density w
  have he : (∑' t : TrialState, p.law (b,t)*t.1.density v*t.2.density w) =
      ∑' z : T, f z := by
    rw [tsum_sigma']
    apply tsum_congr
    intro t
    simp only [f,law,Sampling.denote,ENNReal.tsum_mul_right]
  change (∑' t : TrialState, p.law (b,t)*t.1.density v*t.2.density w) = _
  rw [he]
  let ok := b = true ↔ (m : ℝ)*v < (if square then w*w else w)
  by_cases h : s.1.contains v ∧ s.2.contains w ∧ ok
  · obtain ⟨xs,b',t,hr,hv,hw⟩ := lazyTrial_trace_exists m hm square s v w h.1 h.2.1 hne
    have hb' := (lazyTrial_trace m hm square s t xs b' v w hr hv hw).2.2.1
    have hb : b' = true ↔ b = true := hb'.trans h.2.2.symm
    have hb'' : b' = b := by cases b <;> cases b' <;> simp_all
    subst b'
    let z : T := ⟨t,⟨xs,hr⟩⟩
    rw [tsum_eq_single z]
    · change Sampling.weight xs * t.1.density v * t.2.density w =
        if ok then s.1.density v*s.2.density w else 0
      rw [lazyTrial_trace_weight m hm square s t xs b v w hr hv hw,ite_eq_left h.2.2]
    · rintro ⟨t',tr⟩ hn
      by_cases hv' : t'.1.contains v
      · by_cases hw' : t'.2.contains w
        · have hx : tr.val = xs := lazyTrial_trace_unique m hm square s t' t
            tr.val xs b b v w tr.property hr hv' hw' hv hw
          have hrun := tr.property
          change (lazyTrial m square s.1 s.2).logical tr.val = some ((b,t'),[]) at hrun
          rw [hx,hr] at hrun
          have ht : t' = t := (congrArg (fun a => a.1.2) (Option.some.inj hrun)).symm
          subst t'
          have htape : tr = (⟨xs,hr⟩ : Sampling.Trace p.logical (b,t)) := Subtype.ext hx
          subst tr
          exact (hn rfl).elim
        · simp [f,UniformPrefix.density,hw']
      · simp [f,UniformPrefix.density,hv']
  · have hz (z : T) : f z = 0 := by
      by_cases hv : z.1.1.contains v
      · by_cases hw : z.1.2.contains w
        · obtain ⟨hs,hs',hb,_⟩ := lazyTrial_trace m hm square s z.1 z.2.val b v w
            z.2.property hv hw
          exact (h ⟨hs,hs',hb⟩).elim
        · simp [f,UniformPrefix.density,hw]
      · simp [f,UniformPrefix.density,hv]
    simp only [hz,tsum_zero]
    by_cases hok : ok
    · rw [ite_eq_left hok]
      by_cases hv : s.1.contains v
      · have hw : ¬ s.2.contains w := fun hw => h ⟨hv,hw,hok⟩
        simp [UniformPrefix.density,hw]
      · simp [UniformPrefix.density,hv]
    · exact (ite_eq_right hok).symm

namespace UniformPrefix

instance : Countable UniformPrefix := by
  apply Function.Injective.countable (f := fun p : UniformPrefix => (p.length,p.digits.val))
  rintro ⟨n,a⟩ ⟨k,b⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  have he : a = b := Fin.ext h
  subst b
  rfl

theorem density_indicator (p : UniformPrefix) :
    p.density = (Set.Ico (p.lower : ℝ) (p.upper : ℝ)).indicator
      (fun _ => (blockSize p.length : ℝ≥0∞)) := by
  classical
  funext x
  simp only [UniformPrefix.density,contains_bounds,Set.indicator,Set.mem_Ico]

theorem measurable_density (p : UniformPrefix) : Measurable p.density := by
  rw [density_indicator]
  exact measurable_const.indicator measurableSet_Ico

theorem density_integral (p : UniformPrefix) : MeasureTheory.lintegral volume p.density = 1 := by
  rw [density_indicator,MeasureTheory.lintegral_indicator_const measurableSet_Ico,
    Real.volume_Ico,width]
  have hd : (0 : ℝ) < blockSize p.length := by exact_mod_cast p.den_pos
  rw [ENNReal.ofReal_div_of_pos hd,ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div]
  exact ENNReal.mul_inv_cancel (by simp [blockSize_eq_pow]) (by simp)

end UniformPrefix

/-- Marginalize the fresh comparison uniform. This is the kernel identity
    needed for a sequence of Bernoulli trials on the *same* latent X. -/
theorem lazyTrial_marginal (m : Nat) (hm : 0 < m) (square : Bool)
    (x : UniformPrefix) (b : Bool) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (∑' t : TrialState, (lazyTrial m square UniformPrefix.empty x).law (b,t) *
      t.2.density w) =
      ENNReal.ofReal (if b then (if square then w*w else w)/(m : ℝ)
        else 1-(if square then w*w else w)/(m : ℝ)) * x.density w := by
  classical
  let f : ℝ := if square then w*w else w
  let q : ℝ := f / (m : ℝ)
  let I : Set ℝ := if b then Set.Ico 0 q else Set.Ico q 1
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hf0 : 0 ≤ f := by
    cases square
    · exact hw0
    · exact mul_nonneg hw0 hw0
  have hf1 : f ≤ 1 := by
    cases square
    · exact hw1
    · exact (mul_le_mul hw1 hw1 hw0 (by norm_num)).trans_eq (one_mul _)
  have hq0 : 0 ≤ q := div_nonneg hf0 hm'.le
  have hq1 : q ≤ 1 := (div_le_iff₀ hm').2 (by linarith)
  let p := lazyTrial m square UniformPrefix.empty x
  have hI : MeasurableSet I := by cases b <;> exact measurableSet_Ico
  have hAE : ∀ᵐ v : ℝ ∂(volume : Measure ℝ), v ≠ q := by
    rw [ae_iff]
    simp
  calc
    (∑' t : TrialState, p.law (b,t)*t.2.density w) =
        ∑' t : TrialState, MeasureTheory.lintegral volume
          (fun v => p.law (b,t)*t.1.density v*t.2.density w) := by
      apply tsum_congr
      intro t
      calc
        _ = p.law (b,t) * MeasureTheory.lintegral volume t.1.density * t.2.density w := by
          rw [t.1.density_integral,mul_one]
        _ = MeasureTheory.lintegral volume
            ((fun _ : ℝ => p.law (b,t)) * t.1.density) * t.2.density w := by
          exact congrArg (fun a : ℝ≥0∞ => a * t.2.density w)
            (MeasureTheory.lintegral_const_mul (p.law (b,t)) t.1.measurable_density).symm
        _ = _ := (MeasureTheory.lintegral_mul_const _
          (measurable_const.mul t.1.measurable_density)).symm
    _ = MeasureTheory.lintegral volume (fun v =>
          ∑' t : TrialState, p.law (b,t)*t.1.density v*t.2.density w) := by
      symm
      exact MeasureTheory.lintegral_tsum (fun t =>
        ((measurable_const.mul t.1.measurable_density).mul measurable_const).aemeasurable)
    _ = MeasureTheory.lintegral volume (I.indicator fun _ => x.density w) := by
      apply MeasureTheory.lintegral_congr_ae
      filter_upwards [hAE] with v hv
      have hne : (m : ℝ)*v ≠ f := by
        intro he
        apply hv
        exact (eq_div_iff hm'.ne').2 (by linarith)
      rw [show (∑' t : TrialState, p.law (b,t)*t.1.density v*t.2.density w) =
          if (b = true ↔ (m : ℝ)*v < f) then UniformPrefix.empty.density v*x.density w
          else 0 from lazyTrial_density m hm square (UniformPrefix.empty,x) b v w hne]
      have hcmp : (m : ℝ)*v < f ↔ v < q := by
        change (m : ℝ)*v < f ↔ v < f/(m : ℝ)
        rw [lt_div_iff₀ hm',mul_comm (m : ℝ) v]
      have hcell : UniformPrefix.empty.contains v ↔ 0 ≤ v ∧ v < 1 := by
        simp [UniformPrefix.contains,UniformPrefix.empty,blockSize]
      have hsize : (blockSize UniformPrefix.empty.length : ℝ≥0∞) = 1 := by
        norm_num [UniformPrefix.empty,blockSize]
      have hden : UniformPrefix.empty.density v = if 0 ≤ v ∧ v < 1 then 1 else 0 := by
        simp only [UniformPrefix.density,hcell,hsize]
      rw [hden]
      simp only [hcmp]
      cases b <;> simp [I,Set.indicator]
      · by_cases ha : q ≤ v
        · by_cases hb : v < 1
          · have hc : 0 ≤ v := hq0.trans ha
            simp [ha,hb,hc]
          · simp [ha,hb]
        · simp [ha]
      · by_cases ha : v < q
        · by_cases hb : 0 ≤ v
          · have hc : v < 1 := ha.trans_le hq1
            simp [ha,hb,hc]
          · simp [ha,hb]
        · simp [ha]
    _ = _ := by
      rw [MeasureTheory.lintegral_indicator_const hI,mul_comm]
      cases b
      · simp [I,Real.volume_Ico,q,f]
      · simp [I,Real.volume_Ico,q,f]

end OpenDP.Compact.Sampler
