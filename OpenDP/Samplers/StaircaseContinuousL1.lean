module

public import OpenDP.Samplers.Staircase
public import OpenDP.Samplers.ContinuousRounding
public meta import Mathlib.Data.Rat.Floor

@[expose] public section

open scoped ENNReal

namespace OpenDP.Compact.Sampler

open OpenDP.Numerics
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- A piecewise-constant Laplace proposal. The magnitude of a coordinate
    in units of the grid width is k+U, where k is geometric with rate
    epsilon/n and U is a fresh uniform. Keep U as an unrefined prefix. -/
def staircaseCell (n en ed : Nat) (hn : 0 < n) (he : 0 < en)
    (hed : 0 < ed) : Sampler LazyDeviate :=
  (laplaceMagnitude (ed*n) en (Nat.mul_pos hed hn) he).bind fun k =>
    map (fun b => ⟨b,(k,UniformPrefix.empty)⟩) (expTrial 1 2 (by decide) 0)

theorem staircaseCell_normalized (n en ed : Nat) (hn : 0 < n)
    (he : 0 < en) (hed : 0 < ed) :
    (staircaseCell n en ed hn he hed).Normalized :=
  normalized_bind _ _ (laplaceMagnitude_normalized _ _ _ _) fun _ =>
    map_normalized _ _ (expTrial_normalized 1 2 (by decide) (by decide) 0)

def staircaseMagnitudeSum (zs : List LazyDeviate) : Nat :=
  (zs.map fun z => z.magnitude.1).sum

def staircaseFractionLower (zs : List LazyDeviate) : Rat :=
  (zs.map fun z => z.magnitude.2.lower).sum

def staircaseFractionUpper (zs : List LazyDeviate) : Rat :=
  (zs.map fun z => z.magnitude.2.upper).sum

/-- Classify a continuous L1 shell without approximating its boundary.
    The grid width is delta/n, so only dimension and the rational
    ratio r/delta are needed for this decision. -/
def continuousShellLevel (n delta r : Nat) (v : Rat) : Int :=
  (v/n+((delta-r : Nat) : Rat)/delta).floor

def continuousShellDecision (n delta r : Nat) (zs : List LazyDeviate) : Option Nat :=
  let k : Rat := staircaseMagnitudeSum zs
  let lo := continuousShellLevel n delta r (k+staircaseFractionLower zs)
  let hi := continuousShellLevel n delta r (k+staircaseFractionUpper zs)
  if lo = hi then some lo.toNat else none

theorem continuousShellDecision_sound (n delta r : Nat) (hn : 0 < n)
    (zs : List LazyDeviate) (v : Rat)
    (hv : (staircaseMagnitudeSum zs : Rat)+staircaseFractionLower zs ≤ v ∧
      v ≤ (staircaseMagnitudeSum zs : Rat)+staircaseFractionUpper zs)
    (k : Nat) (h : continuousShellDecision n delta r zs = some k) :
    (continuousShellLevel n delta r v).toNat = k := by
  unfold continuousShellDecision at h
  dsimp only at h
  split at h
  next he =>
    have hk := Option.some.inj h
    have hnp : 0 < (n : Rat) := by positivity
    have hlo := add_le_add_right (div_le_div_of_nonneg_right hv.1 hnp.le)
      (((delta-r : Nat) : Rat)/delta)
    have hhi := add_le_add_right (div_le_div_of_nonneg_right hv.2 hnp.le)
      (((delta-r : Nat) : Rat)/delta)
    have hmono (a b : Rat) (hab : a ≤ b) : a.floor ≤ b.floor := by
      apply Rat.le_floor_iff.mpr
      exact (Rat.floor_le a).trans hab
    have h₁ := hmono _ _ (by simpa only [add_comm] using hlo : ( (staircaseMagnitudeSum zs : Rat)+staircaseFractionLower zs)/n+((delta-r : Nat) : Rat)/delta ≤ v/n+((delta-r : Nat) : Rat)/delta)
    have h₂ := hmono _ _ (by simpa only [add_comm] using hhi : v/n+((delta-r : Nat) : Rat)/delta ≤ ((staircaseMagnitudeSum zs : Rat)+staircaseFractionUpper zs)/n+((delta-r : Nat) : Rat)/delta)
    unfold continuousShellLevel at he hk ⊢
    rw [← he] at h₂
    rw [le_antisymm h₂ h₁,hk]
  next => contradiction

/-- Refine the same uniforms together, retaining their sign and integer
    magnitude. An empty vector is deterministic and reads no bytes. -/
def continuousShellBody (n delta r : Nat) (zs : List LazyDeviate) :
    Sampler (Sum (Nat × List LazyDeviate) (List LazyDeviate)) :=
  match continuousShellDecision n delta r zs with
  | some k => pure (.inl (k,zs))
  | none =>
    match zs with
    | [] => pure (.inl (0,[]))
    | z::rest => map Sum.inr (traverse LazyDeviate.refine (z::rest))

theorem continuousShellProgress (n delta r : Nat) :
    Progress (continuousShellBody n delta r) := by
  intro zs c t d h
  change (continuousShellBody n delta r zs).run c = some (.inr t,d) at h
  cases hd : continuousShellDecision n delta r zs with
  | some k => simp [continuousShellBody,hd] at h
  | none =>
    cases zs with
    | nil => simp [continuousShellBody,hd] at h
    | cons z rest =>
      have hconsume (a : Cursor) (q : List LazyDeviate) (b : Cursor)
          (ht : (traverse LazyDeviate.refine (z::rest)).run a = some (q,b)) :
          b.view.length < a.view.length := by
        rw [traverse_run_cons] at ht
        apply bind_left_consumes _ _ ?_ a q b ht
        intro a v b hv
        unfold pair at hv
        apply bind_left_consumes _ _ ?_ a v b hv
        intro a v b hv
        unfold LazyDeviate.refine map at hv
        exact bind_left_consumes _ _ z.magnitude.2.refine_consumes a v b hv
      exact bind_left_consumes (traverse LazyDeviate.refine (z::rest))
        (fun q => pure (Sum.inr q : Sum (Nat × List LazyDeviate) (List LazyDeviate)))
        hconsume c (.inr t) d (by simpa [continuousShellBody,hd,map] using h)

def continuousShell (n delta r : Nat) (zs : List LazyDeviate) :
    Sampler (Nat × List LazyDeviate) :=
  loop (continuousShellBody n delta r) (continuousShellProgress n delta r) zs

/-- Once the shell is known, the piecewise-constant proposal's correction
    is a rational exponent. No exponential factory on a sum of lazy
    real numbers is required. The shift by one shell makes the exponent
    nonnegative; a smaller public shift may be chosen as an optimization. -/
def continuousL1Correction (n en : Nat) (a : Nat × List LazyDeviate) : Nat :=
  en*(n*(a.1+1)-staircaseMagnitudeSum a.2)

def continuousL1Proposal (n delta r en ed : Nat)
    (hn : 0 < n) (he : 0 < en) (hed : 0 < ed) :
    Sampler (Nat × List LazyDeviate) :=
  (traverse (fun _ : Unit => staircaseCell n en ed hn he hed)
    (List.replicate n ())).bind (continuousShell n delta r)

/-- The latent sample is retained until all coordinates can be rounded
    against their own input location. This is a development sampler;
    the joint stopped-prefix density and almost-sure termination must
    be established before exposing a verified measurement constructor. -/
def continuousL1Deviates (n delta r en ed : Nat)
    (hn : 0 < n) (he : 0 < en) (hed : 0 < ed) :
    Sampler (List LazyDeviate) :=
  map Prod.snd (expTilt (continuousL1Proposal n delta r en ed hn he hed)
    (continuousL1Correction n en) (ed*n) (Nat.mul_pos hed hn))

/-- Conditional on a latent prefix, continue refining for exact
    floating-point rounding. The same uniform prefix used for the shell
    is passed to rounding, rather than resampling a fractional part. -/
def continuousL1Round (fmt : ReleaseFormat) (delta rd : Nat)
    (locations : List Rat) (zs : List LazyDeviate) : Sampler (List (Model fmt.val)) :=
  traverse (fun p => roundDeviate fmt p.1
    ((delta : Rat)/(rd*locations.length)) p.2) (locations.zip zs)

#print axioms continuousShellDecision_sound
#print axioms continuousShellProgress
#print axioms staircaseCell_normalized


/-- The latent fractional coordinates are retained throughout refinement. -/
def shellContains (zs : List LazyDeviate) (ws : List ℝ) : Prop :=
  List.Forall₂ (fun z w => z.magnitude.2.contains w) zs ws

def shellDepth (zs : List LazyDeviate) : Nat :=
  (zs.map fun z => z.magnitude.2.length).sum

def shellAppend (z : LazyDeviate) (b : Sampling.Byte) : LazyDeviate :=
  ⟨z.negative,(z.magnitude.1,z.magnitude.2.append b)⟩

/-- A refinement round consumes exactly one byte per coordinate, in order. -/
def shellRefineTape : List LazyDeviate → Sampling.Tape (List LazyDeviate)
  | [], xs => some ([],xs)
  | _::_, [] => none
  | z::zs, b::bs => (shellRefineTape zs bs).map fun (qs,rest) =>
      (shellAppend z b::qs,rest)

theorem shellRefineTape_eq (zs : List LazyDeviate) (xs : List Sampling.Byte) :
    (traverse LazyDeviate.refine zs).logical xs = shellRefineTape zs xs := by
  have hpure {A : Type} (a : A) (tape : List Sampling.Byte) :
      (pure a).logical tape = some (a,tape) := by
    change some (a,(cursor tape).view) = _
    rw [view_cursor]
  have hbyte : byte.logical = Sampling.readByte := by
    funext tape
    unfold logical
    rw [run_byte,read_refines,view_cursor]
  induction zs generalizing xs with
  | nil =>
    have h : (traverse LazyDeviate.refine []).logical xs =
        (pure ([] : List LazyDeviate)).logical xs := by
      unfold logical
      rw [traverse_run_nil]
    rw [h,hpure]
    rfl
  | cons z zs ih =>
    have h : (traverse LazyDeviate.refine (z::zs)).logical xs =
        (map (fun (a,as) => a::as) (pair z.refine (traverse LazyDeviate.refine zs))).logical xs := by
      unfold logical
      rw [traverse_run_cons]
    rw [h]
    simp only [map,pair,LazyDeviate.refine,UniformPrefix.refine,logical_bind,hbyte]
    cases xs with
    | nil => rfl
    | cons b bs =>
      change ((((pure (z.magnitude.2.append b)).logical bs >>= fun (p,tail) =>
        (pure (⟨z.negative,(z.magnitude.1,p)⟩ : LazyDeviate)).logical tail) >>=
        fun (a,tail) => (traverse LazyDeviate.refine zs).logical tail >>= fun (as,tail) =>
          (pure (a,as)).logical tail) >>= fun (v,tail) =>
        (pure (v.1::v.2)).logical tail) = _
      rw [hpure]
      change (((pure (shellAppend z b)).logical bs >>= fun (a,tail) =>
        (traverse LazyDeviate.refine zs).logical tail >>= fun (as,tail) =>
          (pure (a,as)).logical tail) >>= fun (v,tail) =>
        (pure (v.1::v.2)).logical tail) = _
      rw [hpure]
      change (((traverse LazyDeviate.refine zs).logical bs >>= fun (as,tail) =>
        (pure (shellAppend z b,as)).logical tail) >>= fun (v,tail) =>
        (pure (v.1::v.2)).logical tail) = _
      rw [ih]
      cases ht : shellRefineTape zs bs with
      | none => simp [shellRefineTape,ht]
      | some t =>
        obtain ⟨qs,tail⟩ := t
        change ((pure (shellAppend z b,qs)).logical tail >>= fun (v,tail) =>
          (pure (v.1::v.2)).logical tail) = _
        rw [hpure]
        change (pure (shellAppend z b::qs)).logical tail = _
        rw [hpure]
        simp [shellRefineTape,ht]

/-- A compatible refined cell determines its parent, and the number of
    newly revealed digits equals the number of consumed bytes. -/
theorem shellRefineTape_spec (zs qs : List LazyDeviate) (xs rest : List Sampling.Byte)
    (h : shellRefineTape zs xs = some (qs,rest)) :
    qs.length = zs.length ∧ staircaseMagnitudeSum qs = staircaseMagnitudeSum zs ∧
    shellDepth qs = shellDepth zs + zs.length ∧
    xs.length = rest.length + zs.length ∧
    (∀ ws, shellContains qs ws → shellContains zs ws) := by
  induction zs generalizing qs xs rest with
  | nil =>
    simp only [shellRefineTape,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    simp
  | cons z zs ih =>
    cases xs with
    | nil => contradiction
    | cons b bs =>
      simp only [shellRefineTape] at h
      cases ht : shellRefineTape zs bs with
      | none => simp [ht] at h
      | some t =>
        obtain ⟨ts,tail⟩ := t
        simp only [ht,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨hl,hm,hd,hbytes,hparent⟩ := ih ts bs tail ht
        refine ⟨by simp [hl], ?_, ?_, by simp only [List.length_cons]; omega, ?_⟩
        · simp [staircaseMagnitudeSum,shellAppend] at hm ⊢
          omega
        · simp [shellDepth,shellAppend,UniformPrefix.append] at hd ⊢
          omega
        · intro ws hw
          cases hw with
          | cons hz hws =>
            exact List.Forall₂.cons (z.magnitude.2.parent_contains b _ hz) (hparent _ hws)



theorem shellContains_bounds (zs : List LazyDeviate) (ws : List ℝ)
    (hs : shellContains zs ws) :
    (staircaseFractionLower zs : ℝ) ≤ ws.sum ∧ ws.sum ≤ (staircaseFractionUpper zs : ℝ) := by
  induction hs with
  | nil => simp [staircaseFractionLower,staircaseFractionUpper]
  | cons hz _ ih =>
    have hb := (UniformPrefix.contains_bounds _ _).1 hz
    simp only [staircaseFractionLower,staircaseFractionUpper,List.map_cons,List.sum_cons,
      Rat.cast_add] at ih ⊢
    exact ⟨add_le_add hb.1 ih.1,add_le_add hb.2.le ih.2⟩

theorem shellFractionWidth (zs : List LazyDeviate) (e : ℝ)
    (h : ∀ z ∈ zs, (z.magnitude.2.upper : ℝ) - (z.magnitude.2.lower : ℝ) ≤ e) :
    (staircaseFractionUpper zs : ℝ) - (staircaseFractionLower zs : ℝ) ≤
      (zs.length : ℝ)*e := by
  induction zs with
  | nil => simp [staircaseFractionLower,staircaseFractionUpper]
  | cons z zs ih =>
    have hz := h z (by simp)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [staircaseFractionLower,staircaseFractionUpper,List.map_cons,List.sum_cons,
      Rat.cast_add,List.length_cons,Nat.cast_add,Nat.cast_one] at ht ⊢
    linarith

theorem continuousShellLevel_cast (n delta r : Nat) (v : Rat) :
    continuousShellLevel n delta r v =
      ⌊(v : ℝ)/n+((delta-r : Nat) : ℝ)/delta⌋ := by
  unfold continuousShellLevel
  have h := Rat.floor_cast (α := ℝ) (v/n+((delta-r : Nat) : Rat)/delta)
  change ⌊((v/n+((delta-r : Nat) : Rat)/delta : Rat) : ℝ)⌋ =
    (v/n+((delta-r : Nat) : Rat)/delta).floor at h
  rw [← h]
  push_cast
  rfl

/-- The real shell index, rather than a rational approximation, is
    certified by any successful interval comparison. -/
theorem continuousShellDecision_real_sound (n delta r : Nat) (hn : 0 < n)
    (zs : List LazyDeviate) (ws : List ℝ) (hs : shellContains zs ws)
    (k : Nat) (h : continuousShellDecision n delta r zs = some k) :
    (⌊((staircaseMagnitudeSum zs : ℝ)+ws.sum)/n+((delta-r : Nat) : ℝ)/delta⌋ : Int).toNat = k := by
  unfold continuousShellDecision at h
  dsimp only at h
  split at h
  next he =>
    have hk := Option.some.inj h
    rw [continuousShellLevel_cast,continuousShellLevel_cast] at he
    rw [continuousShellLevel_cast] at hk
    push_cast at he hk
    obtain ⟨hlo,hhi⟩ := shellContains_bounds zs ws hs
    have h₁ := Int.floor_mono (add_le_add_left
      (div_le_div_of_nonneg_right (add_le_add_right hlo (staircaseMagnitudeSum zs : ℝ)) (show (0 : ℝ) ≤ n by positivity))
      (((delta-r : Nat) : ℝ)/delta))
    have h₂ := Int.floor_mono (add_le_add_left
      (div_le_div_of_nonneg_right (add_le_add_right hhi (staircaseMagnitudeSum zs : ℝ)) (show (0 : ℝ) ≤ n by positivity))
      (((delta-r : Nat) : ℝ)/delta))
    rw [← he] at h₂
    rw [le_antisymm h₂ h₁,hk]
  next => contradiction

/-- Away from the shell boundaries, all sufficiently fine compatible
    prefixes decide. The excluded set depends only on the latent sum. -/
theorem continuousShell_eventual (n delta r K : Nat) (hn : 0 < n)
    (ws : List ℝ)
    (hne : ((K : ℝ)+ws.sum)/n+((delta-r : Nat) : ℝ)/delta ∉ Set.range (Int.cast : Int → ℝ)) :
    ∃ d : Nat, ∀ zs : List LazyDeviate, zs.length = n →
      staircaseMagnitudeSum zs = K → shellContains zs ws →
      (∀ z ∈ zs, d ≤ z.magnitude.2.length) →
      continuousShellDecision n delta r zs ≠ none := by
  let a : ℝ := ((K : ℝ)+ws.sum)/n+((delta-r : Nat) : ℝ)/delta
  let e : ℝ := min (a-(⌊a⌋ : ℝ)) ((⌊a⌋ : ℝ)+1-a)/2
  have hl : (⌊a⌋ : ℝ) < a := Int.floor_lt_self_iff.mpr hne
  have hu := Int.lt_floor_add_one a
  have he : 0 < e := by
    dsimp [e]
    exact div_pos (lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)) (by norm_num)
  have hel : e ≤ (a-(⌊a⌋ : ℝ))/2 := by
    dsimp [e]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have heu : e ≤ ((⌊a⌋ : ℝ)+1-a)/2 := by
    dsimp [e]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  obtain ⟨d,hd⟩ := prefix_width_eventually e he
  refine ⟨d,fun zs hlen hK hs hdepth hnone => ?_⟩
  obtain ⟨hlo,hhi⟩ := shellContains_bounds zs ws hs
  have hw := shellFractionWidth zs e (fun z hz => (hd z.magnitude.2 (hdepth z hz)).le)
  rw [hlen] at hw
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let l : ℝ := ((K : ℝ)+(staircaseFractionLower zs : ℝ))/n+((delta-r : Nat) : ℝ)/delta
  let u : ℝ := ((K : ℝ)+(staircaseFractionUpper zs : ℝ))/n+((delta-r : Nat) : ℝ)/delta
  have hla : l ≤ a := by
    dsimp [l,a]
    gcongr
  have hau : a ≤ u := by
    dsimp [u,a]
    gcongr
  have hle : a-e ≤ l := by
    have h := (div_le_iff₀ hn').2 (show ws.sum-(staircaseFractionLower zs : ℝ) ≤ e*n by
      rw [mul_comm]; linarith)
    have heq : a-l = (ws.sum-(staircaseFractionLower zs : ℝ))/n := by
      dsimp [a,l]; ring
    linarith
  have hue : u ≤ a+e := by
    have h := (div_le_iff₀ hn').2 (show (staircaseFractionUpper zs : ℝ)-ws.sum ≤ e*n by
      rw [mul_comm]; linarith)
    have heq : u-a = ((staircaseFractionUpper zs : ℝ)-ws.sum)/n := by
      dsimp [a,u]; ring
    linarith
  have hflo : ⌊l⌋ = ⌊a⌋ := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  have hfhi : ⌊u⌋ = ⌊a⌋ := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  have hf : continuousShellLevel n delta r ((staircaseMagnitudeSum zs : Rat)+staircaseFractionLower zs) =
      continuousShellLevel n delta r ((staircaseMagnitudeSum zs : Rat)+staircaseFractionUpper zs) := by
    rw [continuousShellLevel_cast,continuousShellLevel_cast]
    push_cast
    rw [hK]
    exact hflo.trans hfhi.symm
  simp [continuousShellDecision,hf] at hnone



/-- A refinement does not change the sign or integer magnitude of any
    coordinate. Only the number of observed fractional digits changes. -/
def shellCells (zs : List LazyDeviate) : List (Bool × Nat) :=
  zs.map fun z => (z.negative,z.magnitude.1)

theorem shellRefineTape_cells (zs qs : List LazyDeviate)
    (xs rest : List Sampling.Byte) (h : shellRefineTape zs xs = some (qs,rest)) :
    shellCells qs = shellCells zs ∧
    List.Forall₂ (fun q z : LazyDeviate => q.magnitude.2.length = z.magnitude.2.length+1)
      qs zs := by
  induction zs generalizing qs xs rest with
  | nil =>
    simp only [shellRefineTape,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,.nil⟩
  | cons z zs ih =>
    cases xs with
    | nil => contradiction
    | cons b bs =>
      simp only [shellRefineTape] at h
      cases ht : shellRefineTape zs bs with
      | none => simp [ht] at h
      | some t =>
        obtain ⟨ts,tail⟩ := t
        simp only [ht,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨hc,hd⟩ := ih ts bs tail ht
        refine ⟨?_,.cons rfl hd⟩
        change (z.negative,z.magnitude.1)::shellCells ts = (z.negative,z.magnitude.1)::shellCells zs
        rw [hc]

theorem shellRefineTape_exists (zs : List LazyDeviate) (ws : List ℝ)
    (h : shellContains zs ws) :
    ∃ (xs : List Sampling.Byte) (qs : List LazyDeviate),
      shellRefineTape zs xs = some (qs,[]) ∧ shellContains qs ws := by
  induction h with
  | nil => exact ⟨[],[],rfl,.nil⟩
  | cons hz hws ih =>
    rename_i z w zs ws
    obtain ⟨b,hb,_⟩ := z.magnitude.2.unique_child w hz
    obtain ⟨xs,qs,hq,hw⟩ := ih
    exact ⟨b::xs,shellAppend z b::qs,by simp [shellRefineTape,hq],.cons hb hw⟩

theorem shellRefineTape_unique (zs qs qs' : List LazyDeviate)
    (xs ys rest rest' : List Sampling.Byte) (ws : List ℝ)
    (hx : shellRefineTape zs xs = some (qs,rest))
    (hy : shellRefineTape zs ys = some (qs',rest'))
    (hq : shellContains qs ws) (hq' : shellContains qs' ws) :
    qs = qs' ∧ ∃ used, xs = used++rest ∧ ys = used++rest' := by
  induction zs generalizing qs qs' xs ys rest rest' ws with
  | nil =>
    simp only [shellRefineTape,Option.some.injEq,Prod.mk.injEq] at hx hy
    obtain ⟨rfl,rfl⟩ := hx
    obtain ⟨rfl,rfl⟩ := hy
    exact ⟨rfl,[],by simp,by simp⟩
  | cons z zs ih =>
    cases xs with
    | nil => contradiction
    | cons b bs =>
      cases ys with
      | nil => contradiction
      | cons c cs =>
        simp only [shellRefineTape] at hx hy
        cases htx : shellRefineTape zs bs with
        | none => simp [htx] at hx
        | some t =>
          obtain ⟨ts,tail⟩ := t
          simp only [htx,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hx
          obtain ⟨rfl,rfl⟩ := hx
          cases hty : shellRefineTape zs cs with
          | none => simp [hty] at hy
          | some t' =>
            obtain ⟨us,tail'⟩ := t'
            simp only [hty,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hy
            obtain ⟨rfl,rfl⟩ := hy
            cases hq with
            | cons hb hbs =>
              cases hq' with
              | cons hc hcs =>
                have hparent := z.magnitude.2.parent_contains b _ hb
                obtain ⟨a,_,hu⟩ := z.magnitude.2.unique_child _ hparent
                have he : b = c := (hu b hb).trans (hu c hc).symm
                subst c
                obtain ⟨rfl,used,hx,hy⟩ := ih ts us bs cs tail tail' _ htx hty hbs hcs
                exact ⟨rfl,b::used,by simp [hx],by simp [hy]⟩

theorem continuousShell_step (n delta r : Nat) (zs : List LazyDeviate)
    (xs : List Sampling.Byte) :
    (continuousShell n delta r zs).logical xs =
      match continuousShellDecision n delta r zs with
      | some k => some ((k,zs),xs)
      | none => match zs with
        | [] => some ((0,[]),xs)
        | _::_ => (shellRefineTape zs xs).bind fun (qs,tail) =>
          (continuousShell n delta r qs).logical tail := by
  let next : Sum (Nat × List LazyDeviate) (List LazyDeviate) →
      Sampler (Nat × List LazyDeviate) := fun
    | .inl a => pure a
    | .inr qs => continuousShell n delta r qs
  have he : (continuousShell n delta r zs).logical =
      ((continuousShellBody n delta r zs).bind next).logical := by
    funext tape
    unfold logical
    rw [run_bind]
    change viewResult (loopRun (continuousShellBody n delta r)
      (continuousShellProgress n delta r) zs (cursor tape)) = _
    rw [loopRun_eq]
    cases hr : (continuousShellBody n delta r zs).run (cursor tape) with
    | none => rfl
    | some t =>
      obtain ⟨a,d⟩ := t
      cases a <;> rfl
  have hpure {A : Type} (a : A) (tape : List Sampling.Byte) :
      (pure a).logical tape = some (a,tape) := by
    change some (a,(cursor tape).view) = _
    rw [view_cursor]
  rw [he,logical_bind]
  cases hd : continuousShellDecision n delta r zs with
  | some k =>
    rw [show continuousShellBody n delta r zs = pure (.inl (k,zs)) by
      simp [continuousShellBody,hd]]
    change ((pure (.inl (k,zs)) : Sampler (Sum (Nat × List LazyDeviate) (List LazyDeviate))).logical xs >>= fun (a,tail) => (next a).logical tail) = _
    rw [hpure]
    exact hpure _ _
  | none =>
    cases zs with
    | nil =>
      rw [show continuousShellBody n delta r [] = pure (.inl (0,[])) by
        simp [continuousShellBody,hd]]
      change ((pure (.inl (0,[])) : Sampler (Sum (Nat × List LazyDeviate) (List LazyDeviate))).logical xs >>= fun (a,tail) => (next a).logical tail) = _
      rw [hpure]
      exact hpure _ _
    | cons z zs =>
      rw [show continuousShellBody n delta r (z::zs) =
        map Sum.inr (traverse LazyDeviate.refine (z::zs)) by simp [continuousShellBody,hd]]
      simp only [map,logical_bind]
      change (((traverse LazyDeviate.refine (z::zs)).logical xs >>= fun (a,tail) =>
        (pure (Sum.inr a : Sum (Nat × List LazyDeviate) (List LazyDeviate))).logical tail)
        >>= fun (a,tail) => (next a).logical tail) = _
      rw [shellRefineTape_eq]
      cases h : shellRefineTape (z::zs) xs with
      | none => rfl
      | some t =>
        obtain ⟨qs,tail⟩ := t
        change ((pure (Sum.inr qs : Sum (Nat × List LazyDeviate) (List LazyDeviate))).logical tail >>=
          fun (a,tail) => (next a).logical tail) = _
        rw [hpure]
        rfl

/-- The stopped trace retains the same cells, certifies the final shell,
    and consumes exactly the newly revealed fractional digits. -/
theorem continuousShell_trace (n delta r : Nat) (zs qs : List LazyDeviate)
    (xs : List Sampling.Byte) (ws : List ℝ) (k : Nat) (hz : 0 < zs.length)
    (hr : (continuousShell n delta r zs).logical xs = some ((k,qs),[]))
    (hw : shellContains qs ws) :
    shellCells qs = shellCells zs ∧ shellDepth qs = shellDepth zs + xs.length ∧
    shellContains zs ws ∧ continuousShellDecision n delta r qs = some k := by
  cases hd : continuousShellDecision n delta r zs with
  | some a =>
    rw [continuousShell_step,hd] at hr
    have he := Option.some.inj hr
    have ha : a = k := congrArg (fun v => v.1.1) he
    have hq : zs = qs := congrArg (fun v => v.1.2) he
    have hx : xs = [] := congrArg Prod.snd he
    subst qs
    subst xs
    subst a
    exact ⟨rfl,by simp,hw,hd⟩
  | none =>
    cases zs with
    | nil => simp at hz
    | cons z zs =>
      rw [continuousShell_step,hd] at hr
      cases ht : shellRefineTape (z::zs) xs with
      | none => simp [ht] at hr
      | some t =>
        obtain ⟨ts,tail⟩ := t
        have hrun : (continuousShell n delta r ts).logical tail = some ((k,qs),[]) := by
          simpa [ht] using hr
        obtain ⟨hlen,_,hdepth,hbytes,hparent⟩ := shellRefineTape_spec _ _ _ _ ht
        obtain ⟨hc,_⟩ := shellRefineTape_cells _ _ _ _ ht
        have hlt : tail.length < xs.length := by omega
        obtain ⟨hc',hd',hw',hk⟩ := continuousShell_trace n delta r ts qs tail ws k
          (by omega) hrun hw
        exact ⟨hc'.trans hc,by omega,hparent _ hw',hk⟩
termination_by xs.length

theorem continuousShell_trace_unique (n delta r : Nat) (zs qs qs' : List LazyDeviate)
    (xs ys : List Sampling.Byte) (ws : List ℝ) (k k' : Nat) (hz : 0 < zs.length)
    (hx : (continuousShell n delta r zs).logical xs = some ((k,qs),[]))
    (hy : (continuousShell n delta r zs).logical ys = some ((k',qs'),[]))
    (hw : shellContains qs ws) (hw' : shellContains qs' ws) : xs = ys := by
  cases hd : continuousShellDecision n delta r zs with
  | some a =>
    rw [continuousShell_step,hd] at hx hy
    exact (congrArg Prod.snd (Option.some.inj hx)).trans
      (congrArg Prod.snd (Option.some.inj hy)).symm
  | none =>
    cases zs with
    | nil => simp at hz
    | cons z zs =>
      rw [continuousShell_step,hd] at hx hy
      cases ht : shellRefineTape (z::zs) xs with
      | none => simp [ht] at hx
      | some t =>
        obtain ⟨ts,tail⟩ := t
        have hr : (continuousShell n delta r ts).logical tail = some ((k,qs),[]) := by
          simpa [ht] using hx
        obtain ⟨hlen,_,_,hbytes,_⟩ := shellRefineTape_spec _ _ _ _ ht
        have hlt : tail.length < xs.length := by omega
        cases ht' : shellRefineTape (z::zs) ys with
        | none => simp [ht'] at hy
        | some t' =>
          obtain ⟨us,tail'⟩ := t'
          have hr' : (continuousShell n delta r us).logical tail' = some ((k',qs'),[]) := by
            simpa [ht'] using hy
          obtain ⟨hlen',_,_,_,_⟩ := shellRefineTape_spec _ _ _ _ ht'
          have hts := (continuousShell_trace n delta r ts qs tail ws k
            (by omega) hr hw).2.2.1
          have hus := (continuousShell_trace n delta r us qs' tail' ws k'
            (by omega) hr' hw').2.2.1
          obtain ⟨rfl,used,he,he'⟩ := shellRefineTape_unique _ _ _ _ _ _ _ _ ht ht' hts hus
          have hh := continuousShell_trace_unique n delta r ts qs qs' tail tail' ws k k'
            (by omega) hr hr' hw hw'
          rw [he,he',hh]
termination_by xs.length



theorem shellRefineTape_depth (zs qs : List LazyDeviate)
    (xs rest : List Sampling.Byte) (h : shellRefineTape zs xs = some (qs,rest))
    (d fuel : Nat) (hd : ∀ z ∈ zs, d ≤ z.magnitude.2.length+(fuel+1)) :
    ∀ q ∈ qs, d ≤ q.magnitude.2.length+fuel := by
  have hp := (shellRefineTape_cells zs qs xs rest h).2
  clear h
  induction hp with
  | nil => simp
  | @cons a b l₁ l₂ he _ ih =>
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · have h := hd b (by simp)
      omega
    · exact ih (fun z hz => hd z (List.mem_cons_of_mem _ hz)) q hq

theorem continuousShell_trace_exists (n delta r : Nat) (hn : 0 < n)
    (zs : List LazyDeviate) (ws : List ℝ) (hlen : zs.length = n)
    (hw : shellContains zs ws)
    (hne : ((staircaseMagnitudeSum zs : ℝ)+ws.sum)/n+((delta-r : Nat) : ℝ)/delta
      ∉ Set.range (Int.cast : Int → ℝ)) :
    ∃ (xs : List Sampling.Byte) (k : Nat) (qs : List LazyDeviate),
      (continuousShell n delta r zs).logical xs = some ((k,qs),[]) ∧
      shellContains qs ws := by
  let K := staircaseMagnitudeSum zs
  obtain ⟨d,hd⟩ := continuousShell_eventual n delta r K hn ws hne
  have hbounded (fuel : Nat) (zs : List LazyDeviate) (hlen : zs.length = n)
      (hK : staircaseMagnitudeSum zs = K) (hw : shellContains zs ws)
      (hdepth : ∀ z ∈ zs, d ≤ z.magnitude.2.length+fuel) :
      ∃ (xs : List Sampling.Byte) (k : Nat) (qs : List LazyDeviate),
        (continuousShell n delta r zs).logical xs = some ((k,qs),[]) ∧
        shellContains qs ws := by
    induction fuel generalizing zs with
    | zero =>
      cases hd' : continuousShellDecision n delta r zs with
      | none => exact (hd zs hlen hK hw (by simpa using hdepth) hd').elim
      | some k => exact ⟨[],k,zs,by rw [continuousShell_step,hd'],hw⟩
    | succ fuel ih =>
      cases hd' : continuousShellDecision n delta r zs with
      | some k => exact ⟨[],k,zs,by rw [continuousShell_step,hd'],hw⟩
      | none =>
        obtain ⟨xs,qs,hq,hqw⟩ := shellRefineTape_exists zs ws hw
        obtain ⟨hl,hm,_,_,_⟩ := shellRefineTape_spec _ _ _ _ hq
        have hdep := shellRefineTape_depth zs qs xs [] hq d fuel hdepth
        obtain ⟨ys,k,ts,ht,htw⟩ := ih qs (hl.trans hlen) (hm.trans hK) hqw hdep
        have hr : (traverse LazyDeviate.refine zs).logical xs = some (qs,[]) := by
          rw [shellRefineTape_eq,hq]
        have hex := Sampling.trace_extend (traverse LazyDeviate.refine zs).logical_causal
          (⟨xs,hr⟩ : Sampling.Trace (traverse LazyDeviate.refine zs).logical qs) ys
        rw [shellRefineTape_eq] at hex
        refine ⟨xs++ys,k,ts,?_,htw⟩
        cases zs with
        | nil => simp at hlen; omega
        | cons z rest =>
          rw [continuousShell_step,hd']
          simpa [hex] using ht
  exact hbounded d zs hlen rfl hw (fun _ _ => by omega)

/-- Conditional joint density of the fractional coordinates. The
    interval cells are disjoint at each fixed prefix depth. -/
noncomputable def shellDensity (zs : List LazyDeviate) (ws : List ℝ) : ℝ≥0∞ := by
  classical
  exact if shellContains zs ws then (blockSize (shellDepth zs) : ℝ≥0∞) else 0

private theorem continuousShell_trace_weight (n delta r : Nat) (zs qs : List LazyDeviate)
    (xs : List Sampling.Byte) (ws : List ℝ) (k : Nat) (hz : 0 < zs.length)
    (hr : (continuousShell n delta r zs).logical xs = some ((k,qs),[]))
    (hw : shellContains qs ws) :
    Sampling.weight xs * shellDensity qs ws = shellDensity zs ws := by
  obtain ⟨_,hdepth,hparent,_⟩ := continuousShell_trace n delta r zs qs xs ws k hz hr hw
  simp only [shellDensity,ite_eq_left hw,ite_eq_left hparent,Sampling.weight,blockSize_eq_pow,
    Nat.cast_pow,Nat.cast_ofNat,one_div,hdepth,pow_add]
  push_cast
  calc
    _ = ((256 : ℝ≥0∞)⁻¹)^xs.length * 256^xs.length * 256^(shellDepth zs) := by ac_rfl
    _ = _ := by rw [← mul_pow,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_pow,one_mul]

theorem shellCells_magnitude (zs : List LazyDeviate) :
    staircaseMagnitudeSum zs = ((shellCells zs).map Prod.snd).sum := by
  simp [staircaseMagnitudeSum,shellCells,List.map_map,Function.comp_def]

theorem shellCells_length (zs : List LazyDeviate) : (shellCells zs).length = zs.length := by
  simp [shellCells]

/-- Stopping at a shell boundary leaves exactly the original product
    density restricted to that shell. Only the real boundary hyperplanes
    are excluded, not any representable interval or rounding cell. -/
theorem continuousShell_density (n delta r : Nat) (hn : 0 < n)
    (zs : List LazyDeviate) (ws : List ℝ) (hlen : zs.length = n)
    (k : Nat)
    (hne : ((staircaseMagnitudeSum zs : ℝ)+ws.sum)/n+((delta-r : Nat) : ℝ)/delta
      ∉ Set.range (Int.cast : Int → ℝ)) :
    (∑' qs : List LazyDeviate, (continuousShell n delta r zs).law (k,qs)*shellDensity qs ws) =
      if (⌊((staircaseMagnitudeSum zs : ℝ)+ws.sum)/n+((delta-r : Nat) : ℝ)/delta⌋ : Int).toNat = k
      then shellDensity zs ws else 0 := by
  classical
  let p := continuousShell n delta r zs
  let T := Σ qs : List LazyDeviate, Sampling.Trace p.logical (k,qs)
  let f (t : T) := Sampling.weight t.2.val * shellDensity t.1 ws
  let ok := (⌊((staircaseMagnitudeSum zs : ℝ)+ws.sum)/n+((delta-r : Nat) : ℝ)/delta⌋ : Int).toNat = k
  have hlevel (qs : List LazyDeviate) (xs : List Sampling.Byte) (a : Nat)
      (hr : p.logical xs = some ((a,qs),[])) (hw : shellContains qs ws) :
      shellContains zs ws ∧
        (⌊((staircaseMagnitudeSum zs : ℝ)+ws.sum)/n+((delta-r : Nat) : ℝ)/delta⌋ : Int).toNat = a := by
    obtain ⟨hc,_,hp,hd⟩ := continuousShell_trace n delta r zs qs xs ws a (by omega) hr hw
    have hm : staircaseMagnitudeSum qs = staircaseMagnitudeSum zs := by
      rw [shellCells_magnitude,shellCells_magnitude,hc]
    refine ⟨hp,?_⟩
    rw [← hm]
    exact continuousShellDecision_real_sound n delta r hn qs ws hw a hd
  have he : (∑' qs : List LazyDeviate, p.law (k,qs)*shellDensity qs ws) = ∑' t : T, f t := by
    rw [tsum_sigma']
    apply tsum_congr
    intro qs
    simp only [f,law,Sampling.denote,ENNReal.tsum_mul_right]
  change (∑' qs : List LazyDeviate, p.law (k,qs)*shellDensity qs ws) =
    if ok then shellDensity zs ws else 0
  rw [he]
  by_cases h : shellContains zs ws ∧ ok
  · obtain ⟨xs,a,qs,hr,hw⟩ := continuousShell_trace_exists n delta r hn zs ws hlen h.1 hne
    have ha := (hlevel qs xs a hr hw).2
    have hk : a = k := ha.symm.trans h.2
    rw [hk] at hr
    let t : T := ⟨qs,⟨xs,hr⟩⟩
    rw [tsum_eq_single t]
    · change Sampling.weight xs * shellDensity qs ws = _
      rw [continuousShell_trace_weight n delta r zs qs xs ws k (by omega) hr hw,ite_eq_left h.2]
    · rintro ⟨ts,tr⟩ ht
      by_cases hts : shellContains ts ws
      · have hx : tr.val = xs := continuousShell_trace_unique n delta r zs ts qs tr.val xs ws k k
          (by omega) tr.property hr hts hw
        have hrun := tr.property
        change p.logical tr.val = some ((k,ts),[]) at hrun
        rw [hx,hr] at hrun
        have hq : ts = qs := (congrArg (fun a => a.1.2) (Option.some.inj hrun)).symm
        subst ts
        have htr : tr = (⟨xs,hr⟩ : Sampling.Trace p.logical (k,qs)) := Subtype.ext hx
        subst tr
        exact (ht rfl).elim
      · simp [f,shellDensity,hts]
  · have hz (t : T) : f t = 0 := by
      by_cases ht : shellContains t.1 ws
      · exact (h (hlevel t.1 t.2.val k t.2.property ht)).elim
      · simp [f,shellDensity,ht]
    simp only [hz,tsum_zero]
    by_cases hok : ok
    · have hn' : ¬ shellContains zs ws := fun hw => h ⟨hw,hok⟩
      simp [hok,shellDensity,hn']
    · simp [hok]


end OpenDP.Compact.Sampler
