module

public import OpenDP.PLD.Convolution
public import OpenDP.Accounting

@[expose] public section

open scoped ENNReal

namespace OpenDP.PLD

/-- A symmetric range of logarithmic grid indices. The likelihood ratio
    of bin i is base^(i-radius), not a separately stored floating value. -/
structure Grid where
  base : Rat
  radius : Nat
  scale : Nat
  base_gt : 1 < base
  scale_pos : 0 < scale

def Grid.size (g : Grid) : Nat := 2*g.radius+1

/-- Fixed-point P masses. Finite Q masses are determined by the likelihood
    ratios. All missing mass is assigned to the corresponding singular
    atom; the two singular masses need not be stored. -/
structure State (g : Grid) where
  masses : Array Nat
  length_eq : masses.size = g.size

def Grid.ratio (g : Grid) (i : Nat) : Rat :=
  g.base ^ ((i : Int)-(g.radius : Int))

def State.identity (g : Grid) : State g :=
  ⟨Array.replicate g.radius 0 ++ #[g.scale] ++ Array.replicate g.radius 0,by
    simp [Grid.size]; omega⟩

/-- Convolve without intermediate rounding. Keep the configured range and
    round each surviving coefficient down once. Both discarded tails and
    the rounding residual go to singular mass in the pair semantics. -/
def State.compose {g : Grid} (a b : State g) : State g :=
  let raw := convolve a.masses.toList b.masses.toList
  let out := ((raw.drop g.radius).take g.size).map (· / g.scale)
  ⟨out.toArray,by
    have h : raw.length = g.size+g.size := by
      simp [raw,convolve_eq,directConvolve_length,a.length_eq,b.length_eq]
    simp only [List.size_toArray,out,List.length_map,List.length_take,List.length_drop,h]
    unfold Grid.size
    omega⟩

theorem Grid.ratio_pos (g : Grid) (i : Nat) : 0 < g.ratio i := by
  unfold Grid.ratio
  exact zpow_pos (by linarith [g.base_gt]) _

/-- Use the same fixed-point finite mass in the executable evaluator and
    the mathematical pair. Only the denominator and the grid are shared. -/
def State.finiteMass {g : Grid} (a : State g) (reverse : Bool) (i : Fin g.size) : Rat :=
  let p : Rat := (a.masses[i.val]! : Rat)/g.scale
  if reverse then p/g.ratio i.val else p

theorem State.finiteMass_nonneg {g : Grid} (a : State g) (reverse : Bool) (i : Fin g.size) :
    0 ≤ a.finiteMass reverse i := by
  unfold State.finiteMass
  dsimp only
  have hp : 0 ≤ (a.masses[i.val]! : Rat)/g.scale := by positivity
  split
  · exact div_nonneg hp (g.ratio_pos _).le
  · exact hp

def State.total {g : Grid} (a : State g) (reverse : Bool) : Rat :=
  ∑ i : Fin g.size,a.finiteMass reverse i

def State.Valid {g : Grid} (a : State g) : Prop :=
  a.total false ≤ 1 ∧ a.total true ≤ 1

instance {g : Grid} (a : State g) : Decidable a.Valid :=
  inferInstanceAs (Decidable (a.total false ≤ 1 ∧ a.total true ≤ 1))

/-- Exact reference evaluator. The two missing masses reside on distinct
    singular atoms, so neither contributes to common overlap. -/
def State.deltaAt {g : Grid} (a : State g) (reverse : Bool) (t : Rat) : Rat :=
  max 0 (1-∑ i : Fin g.size,min (a.finiteMass reverse i) (t*a.finiteMass (!reverse) i))

/-- Complete each finite subprobability distribution at a distinct atom. -/
noncomputable def State.law {g : Grid} (a : State g) (reverse : Bool) :
    Law (Fin g.size ⊕ Bool) :=
  fun x => match x with
  | .inl i => slack (a.finiteMass reverse i)
  | .inr b => if b = reverse then slack (1-a.total reverse) else 0

theorem State.law_probability {g : Grid} (a : State g) (h : a.Valid) (reverse : Bool) :
    (a.law reverse).IsProbability := by
  have ht : a.total reverse ≤ 1 := by cases reverse; exact h.1; exact h.2
  have hn : 0 ≤ a.total reverse :=
    Finset.sum_nonneg fun i _ => a.finiteMass_nonneg reverse i
  have hsum : (∑ i : Fin g.size,slack (a.finiteMass reverse i)) = slack (a.total reverse) := by
    unfold slack State.total
    push_cast
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro i _
    exact_mod_cast a.finiteMass_nonneg reverse i
  unfold Law.IsProbability
  rw [tsum_fintype,Fintype.sum_sum_type]
  simp only [State.law,Function.comp_def]
  rw [hsum,Fintype.sum_bool]
  cases reverse <;> simp only [Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,
    zero_add,add_zero]
  all_goals
    unfold slack
    rw [← ENNReal.ofReal_add (by exact_mod_cast hn) (by exact_mod_cast sub_nonneg.mpr ht)]
    push_cast
    ring_nf
    exact ENNReal.ofReal_one

/-- Hockey-stick divergence equals one minus common overlap. -/
theorem hockeyStick_eq_overlap (p q : Law A) (hp : p.IsProbability) (c : ℝ≥0∞) :
    (∑' x,(p x-c*q x)) = 1-∑' x,min (p x) (c*q x) := by
  have hsum : (∑' x,(p x-c*q x))+(∑' x,min (p x) (c*q x)) = 1 := by
    rw [← tsum_add,← hp]
    apply tsum_congr
    intro x
    rcases le_total (p x) (c*q x) with h | h
    · rw [tsub_eq_zero_of_le h,min_eq_left h,zero_add]
    · rw [min_eq_right h,tsub_add_cancel_of_le h]
  exact ENNReal.eq_sub_of_add_eq' (by simp) hsum

theorem State.deltaAt_sound {g : Grid} (a : State g) (h : a.Valid)
    (reverse : Bool) (t : Rat) (ht : 0 ≤ t) :
    (∑' x,((a.law reverse) x-slack t*(a.law (!reverse)) x)) =
      slack (a.deltaAt reverse t) := by
  rw [hockeyStick_eq_overlap _ _ (a.law_probability h reverse)]
  have hpoint (i : Fin g.size) :
      min (slack (a.finiteMass reverse i)) (slack t*slack (a.finiteMass (!reverse) i)) =
        slack (min (a.finiteMass reverse i) (t*a.finiteMass (!reverse) i)) := by
    unfold slack
    rw [Rat.cast_min,Rat.cast_mul,← ENNReal.ofReal_mul (show 0 ≤ (t : ℝ) by exact_mod_cast ht)]
    rcases le_total (a.finiteMass reverse i) (t*a.finiteMass (!reverse) i) with h | h
    · rw [min_eq_left (by exact_mod_cast h : (a.finiteMass reverse i : ℝ) ≤
          (t : ℝ)*(a.finiteMass (!reverse) i : ℝ)),
        min_eq_left (ENNReal.ofReal_le_ofReal (by exact_mod_cast h :
          (a.finiteMass reverse i : ℝ) ≤ (t : ℝ)*(a.finiteMass (!reverse) i : ℝ)))]
    · rw [min_eq_right (by exact_mod_cast h : (t : ℝ)*(a.finiteMass (!reverse) i : ℝ) ≤
          (a.finiteMass reverse i : ℝ)),
        min_eq_right (ENNReal.ofReal_le_ofReal (by exact_mod_cast h :
          (t : ℝ)*(a.finiteMass (!reverse) i : ℝ) ≤ (a.finiteMass reverse i : ℝ)))]
  have hs (i : Fin g.size) : 0 ≤ min (a.finiteMass reverse i) (t*a.finiteMass (!reverse) i) :=
    le_min (a.finiteMass_nonneg _ _) (mul_nonneg ht (a.finiteMass_nonneg _ _))
  have hsum : (∑ i : Fin g.size,slack (min (a.finiteMass reverse i)
      (t*a.finiteMass (!reverse) i))) =
      slack (∑ i : Fin g.size,min (a.finiteMass reverse i) (t*a.finiteMass (!reverse) i)) := by
    unfold slack
    push_cast
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro i _
    exact_mod_cast hs i
  rw [tsum_fintype,Fintype.sum_sum_type]
  simp only [Function.comp_def,State.law,hpoint]
  rw [hsum,Fintype.sum_bool]
  have hs' : 0 ≤ (∑ i : Fin g.size,min (a.finiteMass reverse i) (t*a.finiteMass (!reverse) i) : Rat) :=
    Finset.sum_nonneg fun i _ => hs i
  have hzero (b : Bool) :
      min (if b = reverse then slack (1-a.total reverse) else 0)
        (slack t*(if b = !reverse then slack (1-a.total (!reverse)) else 0)) = 0 := by
    cases b <;> cases reverse <;> simp
  rw [hzero,hzero,add_zero,add_zero]
  unfold State.deltaAt slack
  rw [Rat.cast_max,Rat.cast_sub,Rat.cast_one,Rat.cast_zero,
    ENNReal.ofReal_max,ENNReal.ofReal_zero]
  rw [max_eq_right (show (0 : ℝ≥0∞) ≤ _ from bot_le)]
  rw [ENNReal.ofReal_sub _ (show 0 ≤ (↑(∑ i : Fin g.size,min (a.finiteMass reverse i)
    (t*a.finiteMass (!reverse) i)) : ℝ) by exact_mod_cast hs'),ENNReal.ofReal_one]

structure Dot where
  index : Nat
  t : Rat
  d : Rat

def slope (a b : Dot) : Rat := (b.d-a.d)/(b.t-a.t)

/-- Maintain the lower convex hull of upper-bound samples. The stack is
    in reverse threshold order; each point is pushed and popped at most once. -/
def pushDot (p : Dot) : List Dot → List Dot
  | b::a::rest =>
    if slope a b ≥ slope b p then pushDot p (a::rest) else p::b::a::rest
  | stack => p::stack

def dotMass (g : Grid) (a b : Dot) (rightSlope : Rat) : Nat :=
  (((g.scale : Rat)*b.t*(rightSlope-slope a b)).floor).toNat

/-- Slope changes are finite Q masses. Multiply by the corresponding
    likelihood ratio and round down to obtain finite fixed-point P masses. -/
def hullMasses (g : Grid) : List Dot → Array Nat → Array Nat
  | a::b::c::rest, out =>
    hullMasses g (b::c::rest) (out.set! (b.index-1) (dotMass g a b (slope b c)))
  | [a,b], out => out.set! (b.index-1) (dotMass g a b 0)
  | _, out => out

/-- Construct a pessimistic PLD from upper bounds on D(t) at the grid
    thresholds, including t below one. Use the monotone prefix minimum,
    anchor D(0)=1, and extend the hull constantly to the right.

    This is the executable reference conversion. Its domination theorem
    is required before connecting it to MultiDP's public accountant. -/
def State.ofSamples (g : Grid) (samples : Array Rat) : Option (State g) := do
  if samples.size != g.size then none else
    let mut stack : List Dot := [⟨0,0,1⟩]
    let mut ratio := g.ratio 0
    let mut upper : Rat := 1
    for i in [:samples.size] do
      upper := min upper (max (max 0 (1-ratio)) samples[i]!)
      stack := pushDot ⟨i+1,ratio,upper⟩ stack
      ratio := ratio*g.base
    let out := hullMasses g stack.reverse (Array.replicate g.size 0)
    if h : out.size = g.size then
      some ⟨out,h⟩
    else none

end OpenDP.PLD
