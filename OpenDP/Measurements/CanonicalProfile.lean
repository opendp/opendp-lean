module

public import OpenDP.Measurements.CanonicalSegments

@[expose] public section

set_option warningAsError true

namespace OpenDP.Canonical

def slopeRank (ls : List Line) (a : Rat) : Nat :=
  (ls.filter (fun l => l.a < a)).length

theorem slopeRank_le_length (ls : List Line) (a : Rat) :
    slopeRank ls a ≤ ls.length := by
  exact List.length_filter_le _ _

theorem slopeRank_mono (ls : List Line) (a b : Rat) (hab : a ≤ b) :
    slopeRank ls a ≤ slopeRank ls b := by
  induction ls with
  | nil => simp [slopeRank]
  | cons l ls ih =>
    by_cases ha : l.a < a
    · have hb : l.a < b := ha.trans_le hab
      simpa [slopeRank,ha,hb] using Nat.succ_le_succ ih
    · by_cases hb : l.a < b
      · simpa [slopeRank,ha,hb] using ih.trans (Nat.le_succ _)
      · simpa [slopeRank,ha,hb] using ih

theorem slopeRank_drop (ls : List Line) (l : Line) (b : Rat)
    (hl : l ∈ ls) (hb : l.a < b) :
    slopeRank ls l.a < slopeRank ls b := by
  induction ls with
  | nil => simp at hl
  | cons m ms ih =>
    rcases List.mem_cons.mp hl with h | hm
    · subst m
      have he := slopeRank_mono ms l.a b hb.le
      simpa [slopeRank,hb] using Nat.lt_succ_of_le he
    · have he := ih hm
      by_cases ha : m.a < l.a
      · have hm' : m.a < b := ha.trans hb
        simpa [slopeRank,ha,hm'] using Nat.succ_lt_succ he
      · by_cases hm' : m.a < b
        · simpa [slopeRank,ha,hm'] using he.trans (Nat.lt_succ_self _)
        · simpa [slopeRank,ha,hm'] using he

structure Segment where
  left : Rat
  right : Rat
  line : Line
  deriving Repr

def compileFrom (s : Constraints) (u : Rat) : Nat → List Segment
  | 0 => []
  | n+1 =>
    if u < s.fixed then
      let r := s.nextEnd u
      ⟨u,r,s.active u⟩ :: compileFrom s r n
    else []

/-- Compilation needs at most one segment per input line. The direct
    active-line scan shares the same exact lower-envelope semantics as
    the sorted-stack implementation in Rust. -/
def compile (s : Constraints) : List Segment :=
  compileFrom s 0 ((s.head :: s.tail).length+1)

def Segment.ValidFor (seg : Segment) (s : Constraints) : Prop :=
  0 ≤ seg.left ∧ seg.left < seg.right ∧ seg.right ≤ s.fixed ∧
    ∀ v, seg.left ≤ v → v ≤ seg.right → s.drift v = seg.line.eval v

theorem compileFrom_sound (s : Constraints) (u : Rat) (n : Nat) (hu : 0 ≤ u) :
    ∀ seg ∈ compileFrom s u n, seg.ValidFor s := by
  induction n generalizing u with
  | zero => simp [compileFrom]
  | succ n ih =>
    by_cases h : u < s.fixed
    · rw [compileFrom,ite_eq_left h]
      intro seg hm
      have hr := s.lt_nextEnd u h
      rcases List.mem_cons.mp hm with he | he
      · subst seg
        exact ⟨hu,hr,s.nextEnd_le_fixed u,fun v hv hvr => s.active_segment u v hv hvr⟩
      · exact ih _ (hu.trans hr.le) seg he
    · simp [compileFrom,h]

theorem compileFrom_cover (s : Constraints) (u v : Rat) (n : Nat)
    (huv : u ≤ v) (hv : v ≤ s.fixed) (hu : u < s.fixed)
    (hf : slopeRank (s.head :: s.tail) (s.active u).a < n) :
    ∃ seg ∈ compileFrom s u n, seg.left ≤ v ∧ v ≤ seg.right := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    rw [compileFrom,ite_eq_left hu]
    by_cases h : v ≤ s.nextEnd u
    · exact ⟨⟨u,s.nextEnd u,s.active u⟩,by simp,huv,h⟩
    · have hr : s.nextEnd u < v := lt_of_not_ge h
      have hr' := hr.trans_le hv
      have hdrop := s.active_slope_drop u hu hr'
      have hrank := slopeRank_drop (s.head :: s.tail) (s.active (s.nextEnd u))
        (s.active u).a (s.active_mem _) hdrop
      obtain ⟨seg,hm,hl,hr⟩ := ih _ hr.le hr' (by omega)
      exact ⟨seg,List.mem_cons.mpr (Or.inr hm),hl,hr⟩

theorem compile_sound (s : Constraints) :
    ∀ seg ∈ compile s, seg.ValidFor s :=
  compileFrom_sound s 0 _ le_rfl

theorem compile_cover (s : Constraints) (hc : 0 < s.fixed)
    (v : Rat) (hv : 0 ≤ v) (hvc : v ≤ s.fixed) :
    ∃ seg ∈ compile s, seg.left ≤ v ∧ v ≤ seg.right :=
  compileFrom_cover s 0 v _ hv hvc hc
    (Nat.lt_succ_of_le (slopeRank_le_length _ _))

/-- Retain just the lines that define nonempty segments of the lower
    envelope. The original constraints remain the reference semantics. -/
def prune (s : Constraints) : Constraints :=
  match (compile s).map Segment.line with
  | [] => s
  | l :: ls => ⟨l,ls⟩

theorem compileFrom_line_mem (s : Constraints) (u : Rat) (n : Nat) :
    ∀ seg ∈ compileFrom s u n, seg.line ∈ s.head :: s.tail := by
  induction n generalizing u with
  | zero => simp [compileFrom]
  | succ n ih =>
    by_cases h : u < s.fixed
    · rw [compileFrom,ite_eq_left h]
      intro seg hm
      rcases List.mem_cons.mp hm with he | he
      · subst seg
        exact s.active_mem u
      · exact ih _ seg he
    · simp [compileFrom,h]

theorem prune_lines (s : Constraints) (hc : 0 < s.fixed) :
    (prune s).head :: (prune s).tail = (compile s).map Segment.line := by
  obtain ⟨seg,hm,_,_⟩ := compile_cover s hc 0 le_rfl hc.le
  have hn : (compile s).map Segment.line ≠ [] := by
    intro he
    have hm' : seg.line ∈ (compile s).map Segment.line :=
      List.mem_map.mpr ⟨seg,hm,rfl⟩
    rw [he] at hm'
    simp at hm'
  unfold prune
  cases he : (compile s).map Segment.line with
  | nil => exact (hn he).elim
  | cons l ls => rfl

theorem prune_mem (s : Constraints) (hc : 0 < s.fixed) (l : Line)
    (hm : l ∈ (prune s).head :: (prune s).tail) :
    l ∈ s.head :: s.tail := by
  rw [prune_lines s hc] at hm
  obtain ⟨seg,hseg,rfl⟩ := List.mem_map.mp hm
  exact compileFrom_line_mem s 0 _ seg hseg

theorem prune_valid (s : Constraints) (hs : s.Valid) (hc : 0 < s.fixed) :
    (prune s).Valid :=
  fun l hm => hs l (prune_mem s hc l hm)

theorem prune_drift (s : Constraints) (hc : 0 < s.fixed)
    (u : Rat) (hu : 0 ≤ u) (huc : u ≤ s.fixed) :
    (prune s).drift u = s.drift u := by
  apply le_antisymm
  · obtain ⟨seg,hm,hl,hr⟩ := compile_cover s hc u hu huc
    have hmem : seg.line ∈ (prune s).head :: (prune s).tail := by
      rw [prune_lines s hc]
      exact List.mem_map.mpr ⟨seg,hm,rfl⟩
    rw [(compile_sound s seg hm).2.2.2 u hl hr]
    exact (prune s).drift_le u seg.line hmem
  · exact (prune s).le_drift u _ (fun l hm => s.drift_le u l (prune_mem s hc l hm))

theorem prune_fixed (s : Constraints) (hs : s.Valid) (hc : 0 < s.fixed) :
    (prune s).fixed = s.fixed := by
  obtain ⟨l,hm,he⟩ := crossing_attained (prune s).head (prune s).tail
  have hle : (prune s).fixed ≤ s.fixed := by
    change (prune s).fixed = l.cross at he
    rw [he]
    exact cross_le_crossing s.head s.tail l (prune_mem s hc l hm)
  have h := (prune s).drift_mono (prune_valid s hs hc) hle
  rw [(prune s).drift_fixed (prune_valid s hs hc),prune_drift s hc _ hc.le le_rfl,
    s.drift_fixed hs] at h
  unfold Constraints.width at h
  exact le_antisymm hle (by linarith)

def objective (s : Constraints) (a u : Rat) : Rat :=
  s.drift u - a*u

def Segment.objective (seg : Segment) (a : Rat) : Rat :=
  max (seg.line.eval seg.left-a*seg.left) (seg.line.eval seg.right-a*seg.right)

theorem Segment.objective_bound (seg : Segment) (s : Constraints)
    (hs : seg.ValidFor s) (a u : Rat) (hl : seg.left ≤ u) (hr : u ≤ seg.right) :
    OpenDP.Canonical.objective s a u ≤ seg.objective a := by
  unfold OpenDP.Canonical.objective Segment.objective
  rw [hs.2.2.2 u hl hr]
  by_cases h : a ≤ seg.line.a
  · apply le_trans _ (le_max_right _ _)
    have hm := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr)
    unfold Line.eval
    linarith
  · apply le_trans _ (le_max_left _ _)
    have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hl)
    unfold Line.eval
    linarith

theorem Segment.objective_le (seg : Segment) (s : Constraints)
    (hs : seg.ValidFor s) (a d : Rat)
    (h : ∀ u, 0 ≤ u → u ≤ s.fixed → OpenDP.Canonical.objective s a u ≤ d) :
    seg.objective a ≤ d := by
  unfold Segment.objective
  apply max_le
  · have he := h seg.left hs.1 (hs.2.1.le.trans hs.2.2.1)
    unfold OpenDP.Canonical.objective at he
    rwa [hs.2.2.2 seg.left le_rfl hs.2.1.le] at he
  · have he := h seg.right (hs.1.trans hs.2.1.le) hs.2.2.1
    unfold OpenDP.Canonical.objective at he
    rwa [hs.2.2.2 seg.right hs.2.1.le le_rfl] at he

def maxObjective (a z : Rat) : List Segment → Rat
  | [] => z
  | seg :: ss => max (seg.objective a) (maxObjective a z ss)

theorem maxObjective_ge (a z : Rat) (ss : List Segment) (seg : Segment)
    (hm : seg ∈ ss) : seg.objective a ≤ maxObjective a z ss := by
  induction ss with
  | nil => simp at hm
  | cons t ts ih =>
    rw [maxObjective]
    rcases List.mem_cons.mp hm with h | h
    · subst t
      exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem maxObjective_ge_initial (a z : Rat) (ss : List Segment) :
    z ≤ maxObjective a z ss := by
  induction ss with
  | nil => exact le_rfl
  | cons t ts ih =>
    rw [maxObjective]
    exact ih.trans (le_max_right _ _)

theorem maxObjective_le (a z d : Rat) (ss : List Segment) (hz : z ≤ d)
    (h : ∀ seg ∈ ss, seg.objective a ≤ d) : maxObjective a z ss ≤ d := by
  induction ss with
  | nil => exact hz
  | cons t ts ih =>
    rw [maxObjective]
    exact max_le (h t (by simp)) (ih (fun seg hm => h seg (List.mem_cons.mpr (Or.inr hm))))

/-- Exact finite hockey-stick objective, before subtracting the slack or
    rounding its logarithm. The compiled segments can be reused across
    queries. -/
def profile (s : Constraints) (a : Rat) : Rat :=
  maxObjective a (s.drift 0) (compile s)

theorem profile_bound (s : Constraints) (hc : 0 < s.fixed)
    (a u : Rat) (hu : 0 ≤ u) (huc : u ≤ s.fixed) :
    OpenDP.Canonical.objective s a u ≤ profile s a := by
  obtain ⟨seg,hm,hl,hr⟩ := compile_cover s hc u hu huc
  exact (seg.objective_bound s (compile_sound s seg hm) a u hl hr).trans
    (maxObjective_ge a (s.drift 0) _ seg hm)

theorem profile_le (s : Constraints) (hc : 0 ≤ s.fixed) (a d : Rat)
    (h : ∀ u, 0 ≤ u → u ≤ s.fixed → OpenDP.Canonical.objective s a u ≤ d) :
    profile s a ≤ d := by
  apply maxObjective_le
  · simpa [OpenDP.Canonical.objective] using h 0 le_rfl hc
  · intro seg hm
    exact seg.objective_le s (compile_sound s seg hm) a d h

theorem slack_le_profile (s : Constraints) (a : Rat) : s.drift 0 ≤ profile s a :=
  maxObjective_ge_initial a _ _

theorem profile_sample_bound (s : Constraints) (hc : 0 ≤ s.fixed)
    (l : Line) (hl : l ∈ s.head :: s.tail) : profile s l.a ≤ l.delta := by
  apply profile_le s hc
  intro u _ _
  have he := s.drift_le u l hl
  unfold OpenDP.Canonical.objective Line.eval at *
  linarith

end OpenDP.Canonical
