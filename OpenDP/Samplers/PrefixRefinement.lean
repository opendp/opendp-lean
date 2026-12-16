module

public import OpenDP.Samplers.LazyExponential
public meta import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import OpenDP.Numerics.ReleaseRounding

@[expose] public section

open scoped ENNReal

namespace OpenDP.Compact.Sampler

open OpenDP.Numerics
open OpenDP.Sampling (Byte)
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Refine a latent cell until an observation is decided, retaining the
    final cell for the correctness proof. -/
def refineUntilBody (decideAt : S → Option A) (advance : S → Sampler S) (p : S) :
    Sampler (Sum (A × S) S) :=
  match decideAt p with
  | some r => pure (.inl (r,p))
  | none => map Sum.inr (advance p)

theorem refineUntilProgress (decideAt : S → Option A) (advance : S → Sampler S)
    (consume : ∀ p, decideAt p = none → ∀ c q d,
      (advance p).run c = some (q,d) → d.view.length < c.view.length) :
    Progress (refineUntilBody decideAt advance) := by
  intro p c q d h
  change (refineUntilBody decideAt advance p).run c = some (.inr q,d) at h
  cases hd : decideAt p with
  | some r => simp [refineUntilBody,hd] at h
  | none =>
    simp only [refineUntilBody,hd] at h
    exact bind_left_consumes (advance p)
      (fun x => pure (Sum.inr x : Sum (A × S) S))
      (consume p hd) c (.inr q) d h

def refineUntil (decideAt : S → Option A) (advance : S → Sampler S)
    (consume : ∀ p, decideAt p = none → ∀ c q d,
      (advance p).run c = some (q,d) → d.view.length < c.view.length) (p : S) :
    Sampler (A × S) :=
  loop (refineUntilBody decideAt advance) (refineUntilProgress decideAt advance consume) p

theorem refineUntil_step (decideAt : S → Option A) (advance : S → Sampler S)
    (consume : ∀ p, decideAt p = none → ∀ c q d,
      (advance p).run c = some (q,d) → d.view.length < c.view.length)
    (p : S) (xs : List Byte) :
    (refineUntil decideAt advance consume p).logical xs =
      match decideAt p with
      | some r => some ((r,p),xs)
      | none => (advance p).logical xs >>= fun (q,tail) =>
          (refineUntil decideAt advance consume q).logical tail := by
  let next : Sum (A × S) S → Sampler (A × S) := fun
    | .inl v => pure v
    | .inr q => refineUntil decideAt advance consume q
  have he : (refineUntil decideAt advance consume p).logical =
      ((refineUntilBody decideAt advance p).bind next).logical := by
    funext tape
    unfold logical
    rw [run_bind]
    change viewResult (loopRun (refineUntilBody decideAt advance)
      (refineUntilProgress decideAt advance consume) p (cursor tape)) = _
    rw [loopRun_eq]
    cases hr : (refineUntilBody decideAt advance p).run (cursor tape) with
    | none => rfl
    | some t =>
      obtain ⟨z,d⟩ := t
      cases z <;> rfl
  have hpure {B : Type} (b : B) (tape : List Byte) :
      (pure b).logical tape = some (b,tape) := by
    change some (b,(cursor tape).view) = _
    rw [view_cursor]
  rw [he,logical_bind]
  cases hd : decideAt p with
  | some r =>
    rw [show refineUntilBody decideAt advance p = pure (.inl (r,p)) by
      simp [refineUntilBody,hd]]
    change ((pure (.inl (r,p)) : Sampler (Sum (A × S) S)).logical xs >>= fun (z,tail) =>
      (next z).logical tail) = _
    rw [hpure]
    exact hpure _ _
  | none =>
    rw [show refineUntilBody decideAt advance p = map Sum.inr (advance p) by
      simp [refineUntilBody,hd]]
    simp only [map,logical_bind]
    change (((advance p).logical xs >>= fun (q,tail) =>
      (pure (Sum.inr q : Sum (A × S) S)).logical tail) >>= fun (z,tail) =>
        (next z).logical tail) = _
    cases h : (advance p).logical xs with
    | none => rfl
    | some t =>
      obtain ⟨q,tail⟩ := t
      change ((pure (Sum.inr q : Sum (A × S) S)).logical tail >>= fun (z,rest) =>
        (next z).logical rest) = _
      rw [hpure]
      rfl

/-- Induction over a finite stopped refinement trace. -/
theorem refineUntil_trace_induction (decideAt : S → Option A) (advance : S → Sampler S)
    (consume : ∀ p, decideAt p = none → ∀ c q d,
      (advance p).run c = some (q,d) → d.view.length < c.view.length)
    (P : S → S → List Byte → A → Prop)
    (stop : ∀ p r, decideAt p = some r → P p p [] r)
    (step : ∀ p t q xs tail r, decideAt p = none →
      (advance p).logical xs = some (t,tail) → P t q tail r → P p q xs r)
    (p q : S) (xs : List Byte) (r : A)
    (hr : (refineUntil decideAt advance consume p).logical xs = some ((r,q),[])) :
    P p q xs r := by
  rw [refineUntil_step] at hr
  cases hd : decideAt p with
  | some a =>
    rw [hd] at hr
    have he := Option.some.inj hr
    have ha : a = r := congrArg (fun z => z.1.1) he
    have hp : p = q := congrArg (fun z => z.1.2) he
    have hx : xs = [] := congrArg Prod.snd he
    subst q
    subst xs
    subst a
    exact stop p r hd
  | none =>
    rw [hd] at hr
    cases ht : (advance p).logical xs with
    | none => simp [ht] at hr
    | some v =>
      obtain ⟨t,tail⟩ := v
      have hrun : (refineUntil decideAt advance consume t).logical tail = some ((r,q),[]) := by
        simpa [ht] using hr
      -- Progress is needed before the recursive call, independently of compatibility.
      have hlt : tail.length < xs.length := by
        unfold logical at ht
        cases hh : (advance p).run (cursor xs) with
        | none => simp [hh,viewResult] at ht
        | some v =>
          obtain ⟨a,d⟩ := v
          have htail : d.view = tail := congrArg Prod.snd (Option.some.inj
            (show some (a,d.view) = some (t,tail) by simpa [hh,viewResult] using ht))
          rw [← htail,← view_cursor xs]
          exact consume p hd _ _ _ hh
      exact step p t q xs tail r hd ht
        (refineUntil_trace_induction decideAt advance consume P stop step t q tail r hrun)
termination_by xs.length

/-- Compatible stopped traces inherit compatibility and the exact total
    increase in revealed digits from a single refinement round. -/
theorem refineUntil_trace (decideAt : S → Option A) (advance : S → Sampler S)
    (consume : ∀ p, decideAt p = none → ∀ c q d,
      (advance p).run c = some (q,d) → d.view.length < c.view.length)
    (contains : S → Prop) (depth : S → Nat)
    (step : ∀ p q xs tail, decideAt p = none →
      (advance p).logical xs = some (q,tail) → contains q →
      contains p ∧ depth q + tail.length = depth p + xs.length ∧ tail.length < xs.length)
    (p q : S) (xs : List Byte) (r : A)
    (hr : (refineUntil decideAt advance consume p).logical xs = some ((r,q),[]))
    (hq : contains q) :
    contains p ∧ depth q = depth p + xs.length ∧ decideAt q = some r := by
  refine refineUntil_trace_induction decideAt advance consume
    (fun p q xs r => contains q → contains p ∧ depth q = depth p + xs.length ∧
      decideAt q = some r) ?_ ?_ p q xs r hr hq
  · intro p r hd h
    exact ⟨h,by simp,hd⟩
  · intro p t q xs tail r hd ht ih hq
    obtain ⟨htc,hdep,hdec⟩ := ih hq
    obtain ⟨hp,hs,_⟩ := step p t xs tail hd ht htc
    exact ⟨hp,by omega,hdec⟩

/-- A compatible round is unique, so two compatible stopped traces
    reveal the same bytes. -/
theorem refineUntil_trace_unique (decideAt : S → Option A) (advance : S → Sampler S)
    (consume : ∀ p, decideAt p = none → ∀ c q d,
      (advance p).run c = some (q,d) → d.view.length < c.view.length)
    (contains : S → Prop) (depth : S → Nat)
    (step : ∀ p q xs tail, decideAt p = none →
      (advance p).logical xs = some (q,tail) → contains q →
      contains p ∧ depth q + tail.length = depth p + xs.length ∧ tail.length < xs.length)
    (unique : ∀ p t u xs ys tail rest,
      (advance p).logical xs = some (t,tail) →
      (advance p).logical ys = some (u,rest) → contains t → contains u →
      t = u ∧ ∃ used, xs = used ++ tail ∧ ys = used ++ rest)
    (p q q' : S) (xs ys : List Byte) (r r' : A)
    (hx : (refineUntil decideAt advance consume p).logical xs = some ((r,q),[]))
    (hy : (refineUntil decideAt advance consume p).logical ys = some ((r',q'),[]))
    (hq : contains q) (hq' : contains q') : xs = ys := by
  rw [refineUntil_step] at hx hy
  cases hd : decideAt p with
  | some a =>
    rw [hd] at hx hy
    exact (congrArg Prod.snd (Option.some.inj hx)).trans
      (congrArg Prod.snd (Option.some.inj hy)).symm
  | none =>
    rw [hd] at hx hy
    cases ht : (advance p).logical xs with
    | none => simp [ht] at hx
    | some v =>
      obtain ⟨t,tail⟩ := v
      have hrun : (refineUntil decideAt advance consume t).logical tail = some ((r,q),[]) := by
        simpa [ht] using hx
      cases hu : (advance p).logical ys with
      | none => simp [hu] at hy
      | some v' =>
        obtain ⟨u,rest⟩ := v'
        have hrun' : (refineUntil decideAt advance consume u).logical rest = some ((r',q'),[]) := by
          simpa [hu] using hy
        have htc := (refineUntil_trace decideAt advance consume contains depth step t q tail r hrun hq).1
        have huc := (refineUntil_trace decideAt advance consume contains depth step u q' rest r' hrun' hq').1
        have hlt := (step p t xs tail hd ht htc).2.2
        obtain ⟨rfl,used,he,he'⟩ := unique p t u xs ys tail rest ht hu htc huc
        have hh := refineUntil_trace_unique decideAt advance consume contains depth step unique
          t q q' tail rest r r' hrun hrun' hq hq'
        rw [he,he',hh]
termination_by xs.length

/-- A compatible latent cell has a finite stopped trace whenever each
    continuing refinement reduces a natural-valued bound on the remaining
    rounds. The bound is proof-only and need not be computable by the sampler. -/
theorem refineUntil_trace_exists (decideAt : S → Option A) (advance : S → Sampler S)
    (consume : ∀ p, decideAt p = none → ∀ c q d,
      (advance p).run c = some (q,d) → d.view.length < c.view.length)
    (contains : S → Prop) (rank : S → Nat)
    (next : ∀ p, contains p → decideAt p = none →
      ∃ xs q, (advance p).logical xs = some (q,[]) ∧ contains q ∧ rank q < rank p)
    (p : S) (hp : contains p) :
    ∃ xs r q, (refineUntil decideAt advance consume p).logical xs =
      some ((r,q),[]) ∧ contains q := by
  cases hd : decideAt p with
  | some r =>
    exact ⟨[],r,p,by rw [refineUntil_step,hd],hp⟩
  | none =>
    obtain ⟨xs,t,ht,htc,hlt⟩ := next p hp hd
    obtain ⟨ys,r,q,hq,hqc⟩ :=
      refineUntil_trace_exists decideAt advance consume contains rank next t htc
    have he := Sampling.trace_extend (advance p).logical_causal
      (⟨xs,ht⟩ : Sampling.Trace (advance p).logical t) ys
    exact ⟨xs++ys,r,q,by rw [refineUntil_step,hd,he]; exact hq,hqc⟩
termination_by rank p

/-- The scalar case advances by revealing one more byte. -/
def refinePrefix (fmt : ReleaseFormat) (decideAt : UniformPrefix → Option (Model fmt.val)) (p : UniformPrefix) :
    Sampler ((Model fmt.val) × UniformPrefix) :=
  refineUntil decideAt UniformPrefix.refine (fun q _ => q.refine_consumes) p

theorem uniformPrefix_refine_logical (p : UniformPrefix) :
    p.refine.logical = fun xs => match xs with
      | [] => none
      | b::rest => some (p.append b,rest) := by
  funext xs
  have hbyte : byte.logical = Sampling.readByte := by
    funext tape
    unfold logical
    rw [run_byte,read_refines,view_cursor]
  simp only [UniformPrefix.refine,map,logical_bind,hbyte]
  cases xs with
  | nil => rfl
  | cons b rest =>
    change (pure (p.append b)).logical rest = _
    change some (p.append b,(cursor rest).view) = _
    rw [view_cursor]

theorem refinePrefix_step (fmt : ReleaseFormat) (decideAt : UniformPrefix → Option (Model fmt.val)) (p : UniformPrefix) (xs : List Byte) :
    (refinePrefix fmt decideAt p).logical xs =
      match decideAt p with
      | some r => some ((r,p),xs)
      | none => match xs with
        | a::rest => (refinePrefix fmt decideAt (p.append a)).logical rest
        | _ => none := by
  unfold refinePrefix
  rw [refineUntil_step]
  cases hd : decideAt p with
  | some r => rfl
  | none =>
    rw [uniformPrefix_refine_logical]
    cases xs <;> rfl

private theorem prefix_refine_compatible (w : ℝ) (p q : UniformPrefix)
    (xs tail : List Byte) (h : p.refine.logical xs = some (q,tail))
    (hq : q.contains w) :
    p.contains w ∧ q.length + tail.length = p.length + xs.length ∧ tail.length < xs.length := by
  rw [uniformPrefix_refine_logical] at h
  cases xs with
  | nil => contradiction
  | cons b rest =>
    have he := Option.some.inj h
    have hq' : p.append b = q := congrArg Prod.fst he
    have ht : rest = tail := congrArg Prod.snd he
    subst q
    subst tail
    exact ⟨p.parent_contains b w hq,by simp [UniformPrefix.append]; omega,by simp⟩

private theorem prefix_refine_unique (w : ℝ) (p q q' : UniformPrefix)
    (xs ys tail rest : List Byte)
    (hx : p.refine.logical xs = some (q,tail))
    (hy : p.refine.logical ys = some (q',rest))
    (hq : q.contains w) (hq' : q'.contains w) :
    q = q' ∧ ∃ used, xs = used ++ tail ∧ ys = used ++ rest := by
  rw [uniformPrefix_refine_logical] at hx hy
  cases xs with
  | nil => contradiction
  | cons b bs =>
    cases ys with
    | nil => contradiction
    | cons c cs =>
      have he := Option.some.inj hx
      have he' := Option.some.inj hy
      have hq₁ : p.append b = q := congrArg Prod.fst he
      have hq₂ : p.append c = q' := congrArg Prod.fst he'
      have ht : bs = tail := congrArg Prod.snd he
      have ht' : cs = rest := congrArg Prod.snd he'
      subst q
      subst q'
      subst tail
      subst rest
      obtain ⟨d,_,hu⟩ := p.unique_child w (p.parent_contains b w hq)
      have hbc := (hu b hq).trans (hu c hq').symm
      subst c
      exact ⟨rfl,[b],rfl,rfl⟩

/-- Every compatible successful trace produces the reference rounding
    and reads exactly the additional uniform digits. -/
theorem refinePrefix_trace (fmt : ReleaseFormat) (decideAt : UniformPrefix → Option (Model fmt.val))
    (target : ℝ → ℝ) (sound : ∀ p w r, p.contains w → decideAt p = some r → Model.toReal r = target w) (p q : UniformPrefix)
    (xs : List Byte) (r : (Model fmt.val)) (w : ℝ)
    (hr : (refinePrefix fmt decideAt p).logical xs = some ((r,q),[]))
    (hw : q.contains w) :
    p.contains w ∧ Model.toReal r = target w ∧
      p.length+xs.length = q.length := by
  obtain ⟨hp,hdepth,hdec⟩ := refineUntil_trace decideAt UniformPrefix.refine
    (fun p _ => p.refine_consumes) (fun p => p.contains w) UniformPrefix.length
    (fun p q xs tail _ => prefix_refine_compatible w p q xs tail) p q xs r hr hw
  exact ⟨hp,sound q w r hw hdec,hdepth.symm⟩

theorem refinePrefix_trace_exists (fmt : ReleaseFormat) (decideAt : UniformPrefix → Option (Model fmt.val)) (p : UniformPrefix) (w : ℝ)
    (hp : p.contains w) (eventual : ∃ n : Nat, ∀ p : UniformPrefix, p.contains w → n ≤ p.length → decideAt p ≠ none) :
    ∃ (xs : List Byte) (r : (Model fmt.val)) (q : UniformPrefix),
      (refinePrefix fmt decideAt p).logical xs = some ((r,q),[]) ∧ q.contains w := by
  obtain ⟨n,hn⟩ := eventual
  apply refineUntil_trace_exists decideAt UniformPrefix.refine
    (fun p _ => p.refine_consumes) (fun p => p.contains w)
    (fun p => n-p.length) ?_ p hp
  intro q hq hd
  obtain ⟨b,hb,_⟩ := q.unique_child w hq
  have hlt : q.length < n := by
    by_contra h
    exact hn q hq (by omega) hd
  refine ⟨[b],q.append b,?_,hb,?_⟩
  · rw [uniformPrefix_refine_logical]
  · change n-(q.length+1) < n-q.length
    omega

/-- The unique compatible successful trace follows the digits of the
    same real throughout refinement. -/
theorem refinePrefix_trace_unique (fmt : ReleaseFormat) (decideAt : UniformPrefix → Option (Model fmt.val))
    (target : ℝ → ℝ) (_sound : ∀ p w r, p.contains w → decideAt p = some r → Model.toReal r = target w) (p q q' : UniformPrefix)
    (xs ys : List Byte) (r r' : (Model fmt.val)) (w : ℝ)
    (hx : (refinePrefix fmt decideAt p).logical xs = some ((r,q),[]))
    (hy : (refinePrefix fmt decideAt p).logical ys = some ((r',q'),[]))
    (hw : q.contains w) (hw' : q'.contains w) : xs = ys := by
  exact refineUntil_trace_unique decideAt UniformPrefix.refine
    (fun p _ => p.refine_consumes) (fun p => p.contains w) UniformPrefix.length
    (fun p q xs tail _ => prefix_refine_compatible w p q xs tail)
    (prefix_refine_unique w) p q q' xs ys r r' hx hy hw hw'

private theorem refinePrefix_trace_weight (fmt : ReleaseFormat) (decideAt : UniformPrefix → Option (Model fmt.val))
    (target : ℝ → ℝ) (sound : ∀ p w r, p.contains w → decideAt p = some r → Model.toReal r = target w) (p q : UniformPrefix)
    (xs : List Byte) (r : (Model fmt.val)) (w : ℝ)
    (hr : (refinePrefix fmt decideAt p).logical xs = some ((r,q),[]))
    (hw : q.contains w) :
    Sampling.weight xs * q.density w = p.density w := by
  obtain ⟨hp,_,hlen⟩ := refinePrefix_trace fmt decideAt target sound p q xs r w hr hw
  simp only [UniformPrefix.density,ite_eq_left hp,ite_eq_left hw,
    Sampling.weight,blockSize_eq_pow,Nat.cast_pow,Nat.cast_ofNat,one_div]
  rw [← hlen,pow_add]
  calc
    _ = ((256 : ℝ≥0∞)⁻¹)^xs.length * 256^xs.length * 256^p.length := by ac_rfl
    _ = _ := by
      rw [← mul_pow,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_pow,one_mul]

/-- A latent point determines at most one compatible stopped entropy trace.
    Its trace weight cancels the refinement of its cell density.  This
    converts trace correctness to a pointwise pushforward identity,
    independent of the dimension or the representation of a cell. -/
theorem refinement_trace_density (a : Sampler (A × S))
    (contains : S → Prop) (density : S → ℝ≥0∞) (p : S)
    (observe : A → ℝ≥0∞) (target : ℝ≥0∞)
    (outside : ∀ q, ¬ contains q → density q = 0)
    (existsTrace : contains p → ∃ xs r q,
      a.logical xs = some ((r,q),[]) ∧ contains q)
    (uniqueTrace : ∀ xs ys r r' q q',
      a.logical xs = some ((r,q),[]) → a.logical ys = some ((r',q'),[]) →
      contains q → contains q' → xs = ys)
    (sound : ∀ xs r q, a.logical xs = some ((r,q),[]) → contains q →
      contains p ∧ Sampling.weight xs * density q = density p ∧ observe r = target) :
    (∑' z : A × S, a.law z * density z.2 * observe z.1) = density p * target := by
  classical
  let T := Σ z : A × S, Sampling.Trace a.logical z
  let f (z : T) := Sampling.weight z.2.val * density z.1.2 * observe z.1.1
  have he : (∑' z : A × S, a.law z * density z.2 * observe z.1) = ∑' z : T, f z := by
    rw [tsum_sigma']
    apply tsum_congr
    intro z
    simp only [f,law,Sampling.denote,ENNReal.tsum_mul_right]
  rw [he]
  by_cases hp : contains p
  · obtain ⟨xs,r,q,hr,hq⟩ := existsTrace hp
    let t : T := ⟨(r,q),⟨xs,hr⟩⟩
    rw [tsum_eq_single t]
    · change Sampling.weight xs * density q * observe r = _
      rw [(sound xs r q hr hq).2.1,(sound xs r q hr hq).2.2]
    · rintro ⟨⟨r',q'⟩,tr⟩ hn
      by_cases hq' : contains q'
      · have hx : tr.val = xs := uniqueTrace tr.val xs r' r q' q tr.property hr hq' hq
        have hrun := tr.property
        change a.logical tr.val = some ((r',q'),[]) at hrun
        rw [hx,hr] at hrun
        have heq : (r',q') = (r,q) :=
          (congrArg Prod.fst (Option.some.inj hrun)).symm
        have hr' : r' = r := congrArg Prod.fst heq
        have hq'' : q' = q := congrArg Prod.snd heq
        subst r'
        subst q'
        have htape : tr = (⟨xs,hr⟩ : Sampling.Trace a.logical (r,q)) := Subtype.ext hx
        subst tr
        exact (hn rfl).elim
      · simp [f,outside q' hq']
  · have hz (z : T) : f z = 0 := by
      by_cases hq : contains z.1.2
      · exact (hp (sound z.2.val z.1.1 z.1.2 z.2.property hq).1).elim
      · simp [f,outside _ hq]
    simp [hz,outside p hp]

/-- Pointwise pushforward identity for any nonnegative observation of
    the rounded real. In particular, the constant observation proves
    normalization and singleton indicators recover output probabilities. -/
theorem refinePrefix_density (fmt : ReleaseFormat) (decideAt : UniformPrefix → Option (Model fmt.val))
    (target : ℝ → ℝ) (sound : ∀ p w r, p.contains w → decideAt p = some r → Model.toReal r = target w) (p : UniformPrefix)
    (w : ℝ) (eventual : ∃ n : Nat, ∀ p : UniformPrefix, p.contains w → n ≤ p.length → decideAt p ≠ none)
    (g : ℝ → ℝ≥0∞) :
    (∑' z : (Model fmt.val) × UniformPrefix, (refinePrefix fmt decideAt p).law z *
      z.2.density w * g (Model.toReal z.1)) =
      p.density w * g (target w) := by
  apply refinement_trace_density (refinePrefix fmt decideAt p)
    (fun q => q.contains w) (fun q => q.density w) p
    (fun r => g (Model.toReal r)) (g (target w))
  · intro q hq
    simp [UniformPrefix.density,hq]
  · intro hp
    exact refinePrefix_trace_exists fmt decideAt p w hp eventual
  · intro xs ys r r' q q' hx hy hw hw'
    exact refinePrefix_trace_unique fmt decideAt target sound p q q' xs ys r r' w hx hy hw hw'
  · intro xs r q hr hw
    obtain ⟨hp,hvalue,_⟩ := refinePrefix_trace fmt decideAt target sound p q xs r w hr hw
    exact ⟨hp,refinePrefix_trace_weight fmt decideAt target sound p q xs r w hr hw,
      congrArg g hvalue⟩

/-- The executable refinement has the reference pushforward law. The
    caller proves that refinement eventually succeeds almost everywhere. -/
theorem refinePrefix_integral (fmt : ReleaseFormat) (decideAt : UniformPrefix → Option (Model fmt.val))
    (target : ℝ → ℝ) (sound : ∀ p w r, p.contains w → decideAt p = some r → Model.toReal r = target w)
    (eventual : ∀ᵐ w : ℝ ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), ∃ n : Nat, ∀ p : UniformPrefix, p.contains w → n ≤ p.length → decideAt p ≠ none)
    (p : UniformPrefix) (g : ℝ → ℝ≥0∞) :
    (∑' z : (Model fmt.val) × UniformPrefix, (refinePrefix fmt decideAt p).law z *
      g (Model.toReal z.1)) =
      MeasureTheory.lintegral MeasureTheory.volume (fun w =>
        p.density w * g (target w)) := by
  let _ : Countable (Model fmt.val) := Function.Injective.countable Model.toNatBits_injective
  let a := refinePrefix fmt decideAt p
  calc
    _ = ∑' z : (Model fmt.val) × UniformPrefix, MeasureTheory.lintegral MeasureTheory.volume
        (fun w => a.law z * z.2.density w * g (Model.toReal z.1)) := by
      apply tsum_congr
      intro z
      calc
        _ = a.law z * MeasureTheory.lintegral MeasureTheory.volume z.2.density *
            g (Model.toReal z.1) := by rw [z.2.density_integral,mul_one]
        _ = MeasureTheory.lintegral MeasureTheory.volume
            ((fun _ : ℝ => a.law z) * z.2.density) * g (Model.toReal z.1) :=
          congrArg (fun b : ℝ≥0∞ => b*g (Model.toReal z.1))
            (MeasureTheory.lintegral_const_mul _ z.2.measurable_density).symm
        _ = _ := (MeasureTheory.lintegral_mul_const _
          (measurable_const.mul z.2.measurable_density)).symm
    _ = MeasureTheory.lintegral MeasureTheory.volume
        (fun w => ∑' z : (Model fmt.val) × UniformPrefix,
          a.law z * z.2.density w * g (Model.toReal z.1)) := by
      symm
      exact MeasureTheory.lintegral_tsum (fun z =>
        ((measurable_const.mul z.2.measurable_density).mul measurable_const).aemeasurable)
    _ = _ := by
      apply MeasureTheory.lintegral_congr_ae
      filter_upwards [eventual] with w hw
      exact refinePrefix_density fmt decideAt target sound p w hw g

theorem refinePrefix_normalized (fmt : ReleaseFormat) (decideAt : UniformPrefix → Option (Model fmt.val))
    (target : ℝ → ℝ) (sound : ∀ p w r, p.contains w → decideAt p = some r → Model.toReal r = target w)
    (eventual : ∀ᵐ w : ℝ ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), ∃ n : Nat, ∀ p : UniformPrefix, p.contains w → n ≤ p.length → decideAt p ≠ none)
    (p : UniformPrefix) : (refinePrefix fmt decideAt p).Normalized := by
  have h := refinePrefix_integral fmt decideAt target sound eventual p (fun _ => 1)
  simpa [Normalized,p.density_integral] using h

theorem refinePrefix_range (fmt : ReleaseFormat) (decideAt : UniformPrefix → Option (Model fmt.val))
    (rangeSound : ∀ p r, decideAt p = some r → r ∈ Set.range (roundRelease fmt)) (p q : UniformPrefix) (xs : List OpenDP.Sampling.Byte)
    (r : Model fmt.val)
    (hr : (refinePrefix fmt decideAt p).logical xs =
      some ((r,q),[])) : r ∈ Set.range (roundRelease fmt) := by
  apply rangeSound q r
  exact refineUntil_trace_induction decideAt UniformPrefix.refine
    (fun p _ => p.refine_consumes) (fun _ q _ r => decideAt q = some r)
    (fun _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h) p q xs r hr

theorem refinePrefix_outside (fmt : ReleaseFormat) (decideAt : UniformPrefix → Option (Model fmt.val))
    (rangeSound : ∀ p r, decideAt p = some r → r ∈ Set.range (roundRelease fmt)) (r : Model fmt.val) (p q : UniformPrefix)
    (hr : r ∉ Set.range (roundRelease fmt)) :
    (refinePrefix fmt decideAt p).law (r,q) = 0 := by
  unfold law Sampling.denote
  apply tsum_eq_zero_iff.mpr
  intro t
  exact (hr (refinePrefix_range fmt decideAt rangeSound p q t.val r t.property)).elim

end OpenDP.Compact.Sampler
