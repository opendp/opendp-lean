module

public import OpenDP.Measurements.CanonicalSegments
public import OpenDP.Measurements.CanonicalQuantile

@[expose] public section

namespace OpenDP.Canonical

set_option warningAsError true

def jumpValue (l : Line) (n : Nat) (u : Rat) : Rat :=
  u+l.eval u*geom l.a n

theorem jumpValue_succ (l : Line) (n : Nat) (u : Rat) :
    jumpValue l (n+1) u = jumpValue l n (affineStep l u) := by
  rw [jumpValue,geom,jumpValue]
  unfold affineStep Line.eval
  ring

/-- A block that ends inside a certified affine segment is exactly the
    corresponding number of reference quantile steps. -/
theorem lowerQuantile_jump (s : Constraints) (hs : s.Valid) (hc : s.fixed < 1/2)
    (l : Line) (hl : l.Valid) (L R : Rat) (hR : R ≤ s.fixed)
    (hseg : ∀ v, L ≤ v → v ≤ R → s.drift v = l.eval v)
    (n : Nat) (u : Rat) (hu : 0 < u) (hLu : L ≤ u) (huR : u ≤ R)
    (hj : jumpValue l n u ≤ R) :
    lowerQuantile s u = lowerQuantile s (jumpValue l n u)-(n : Rat) := by
  induction n generalizing u with
  | zero => simp [jumpValue,geom]
  | succ n ih =>
    have he := hseg u hLu huR
    have hd := s.drift_pos hs hc u hu (huR.trans hR)
    have hlpos : 0 < l.eval u := by rwa [he] at hd
    have ha := hl.1
    have hg := geom_nonneg l.a ha n
    have hg1 : 1 ≤ geom l.a (n+1) := by
      rw [geom]
      linarith [mul_nonneg (show 0 ≤ 1+l.a by linarith) hg]
    have hinc : u+l.eval u ≤ jumpValue l (n+1) u := by
      unfold jumpValue
      nlinarith [mul_le_mul_of_nonneg_left hg1 hlpos.le]
    have hu' : u < R := by linarith
    have hstep : s.step u = affineStep l u := by
      unfold Constraints.step affineStep
      rw [he]
    have hstepR : s.step u ≤ R := by rw [hstep]; exact hinc.trans hj
    have hstepL : L ≤ s.step u := by unfold Constraints.step; linarith
    have hstep0 : 0 < s.step u := by unfold Constraints.step; linarith
    have hj' : jumpValue l n (s.step u) ≤ R := by
      rw [hstep,← jumpValue_succ]
      exact hj
    rw [lowerQuantile_tail s hs hc u hu (hu'.trans_le hR),
      ih (s.step u) hstep0 hstepL hstepR hj',hstep,← jumpValue_succ]
    push_cast
    ring

theorem lowerQuantile_active_jump (s : Constraints) (hs : s.Valid) (hc : s.fixed < 1/2)
    (n : Nat) (u : Rat) (hu : 0 < u) (huc : u < s.fixed)
    (hj : jumpValue (s.active u) n u ≤ s.nextEnd u) :
    lowerQuantile s u = lowerQuantile s (jumpValue (s.active u) n u)-(n : Rat) :=
  lowerQuantile_jump s hs hc (s.active u) (hs _ (s.active_mem u)) u (s.nextEnd u)
    (s.nextEnd_le_fixed u) (s.active_segment u) n u hu le_rfl
    (s.lt_nextEnd u huc).le hj

/-- Outward dyadic rounding keeps intermediate rationals bounded by a
    common denominator, even when the block length is enormous. -/
def gridDown (g q : Rat) : Rat := (Int.floor (q*g) : Rat)/g

def gridUp (g q : Rat) : Rat := (Int.ceil (q*g) : Rat)/g

theorem gridDown_le (g q : Rat) (hg : 0 < g) : gridDown g q ≤ q := by
  apply (div_le_iff₀ hg).mpr
  exact Int.floor_le _

theorem le_gridUp (g q : Rat) (hg : 0 < g) : q ≤ gridUp g q := by
  apply (le_div_iff₀ hg).mpr
  exact Int.le_ceil _

theorem gridDown_nonneg (g q : Rat) (hg : 0 < g) (hq : 0 ≤ q) :
    0 ≤ gridDown g q := by
  unfold gridDown
  apply div_nonneg _ hg.le
  exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hq hg.le)

/-- Enclose the geometric sum at block lengths 1,2,4,..., without ever
    constructing the exact sum at the larger lengths. -/
def geomBracket (a g : Rat) : Nat → Rat × Rat
  | 0 => (1,1)
  | n+1 =>
    let p := geomBracket a g n
    (gridDown g (p.1*(2+a*p.1)),gridUp g (p.2*(2+a*p.2)))

theorem geomBracket_sound (a g : Rat) (ha : 0 ≤ a) (hg : 0 < g) (n : Nat) :
    0 ≤ (geomBracket a g n).1 ∧
    (geomBracket a g n).1 ≤ geom a (2^n) ∧
    geom a (2^n) ≤ (geomBracket a g n).2 := by
  induction n with
  | zero => simp [geomBracket,geom]
  | succ n ih =>
    obtain ⟨h0,hl,hh⟩ := ih
    have hge := geom_nonneg a ha (2^n)
    have hlow := double_mono a _ _ ha h0 hl
    have hhigh := double_mono a _ _ ha hge hh
    simp only [geomBracket]
    rw [pow_succ, Nat.mul_two,geom_double]
    exact ⟨gridDown_nonneg g _ hg (by positivity),
      (gridDown_le g _ hg).trans hlow,hhigh.trans (le_gridUp g _ hg)⟩

/-- A directed enclosure is certified before changing the quantile
    offset. Its exact endpoint never leaves the selected segment. -/
theorem lowerQuantile_bracket_jump (s : Constraints) (hs : s.Valid)
    (hc : s.fixed < 1/2) (u g : Rat) (hu : 0 < u) (huc : u < s.fixed)
    (hg : 0 < g) (n : Nat)
    (hj : u+(s.active u).eval u*(geomBracket (s.active u).a g n).2 ≤ s.nextEnd u) :
    let l := s.active u
    let p := geomBracket l.a g n
    let lo := u+l.eval u*p.1
    let hi := u+l.eval u*p.2
    lowerQuantile s lo-((2^n : Nat) : Rat) ≤ lowerQuantile s u ∧
      lowerQuantile s u ≤ lowerQuantile s hi-((2^n : Nat) : Rat) := by
  dsimp only
  let l := s.active u
  let p := geomBracket l.a g n
  have ha := (hs l (s.active_mem u)).1
  obtain ⟨h0,hl,hh⟩ := geomBracket_sound l.a g ha hg n
  have hd : 0 < l.eval u := by
    change 0 < (s.active u).eval u
    rw [s.active_eval]
    exact s.drift_pos hs hc u hu huc.le
  have hlo : 0 < u+l.eval u*p.1 := by dsimp [p]; positivity
  have h1 : u+l.eval u*p.1 ≤ jumpValue l (2^n) u := by
    unfold jumpValue
    exact add_le_add_right (mul_le_mul_of_nonneg_left hl hd.le) _
  have h2 : jumpValue l (2^n) u ≤ u+l.eval u*p.2 := by
    unfold jumpValue
    exact add_le_add_right (mul_le_mul_of_nonneg_left hh hd.le) _
  have hend : u+l.eval u*p.2 ≤ 1-s.fixed := by
    have h := hj.trans (s.nextEnd_le_fixed u)
    linarith
  have hm : 0 < jumpValue l (2^n) u := hlo.trans_le h1
  have mono (x y : Rat) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1-s.fixed) :
      lowerQuantile s x ≤ lowerQuantile s y := by
    rcases lt_or_eq_of_le hxy with h | h
    · exact (lowerQuantile_strict s hs hc x y hx h hy).le
    · rw [h]
  have h := lowerQuantile_active_jump s hs hc (2^n) u hu huc (h2.trans hj)
  rw [h]
  exact ⟨sub_le_sub_right (mono _ _ hlo h1 (h2.trans hend)) _,
    sub_le_sub_right (mono _ _ hm h2 hend) _⟩

end OpenDP.Canonical
