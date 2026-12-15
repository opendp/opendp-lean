module

public import OpenDP.Samplers.PrefixRefinement
public import OpenDP.Samplers.Bulk
public import OpenDP.Samplers.JointDensity
@[expose] public section

open OpenDP.Compact
open OpenDP.Compact.Sampler
open OpenDP.Sampling (Byte)
open scoped ENNReal BigOperators
open MeasureTheory
set_option warningAsError true

namespace OpenDP.Compact.Sampler

def jointPrefixContains (ps : List UniformPrefix) (ws : List ℝ) : Prop :=
  List.Forall₂ UniformPrefix.contains ps ws

def jointPrefixDepth (ps : List UniformPrefix) : Nat :=
  (ps.map UniformPrefix.length).sum

def jointPrefixTape : List UniformPrefix → Sampling.Tape (List UniformPrefix)
  | [], xs => some ([],xs)
  | _::_, [] => none
  | p::ps, b::bs => (jointPrefixTape ps bs).map fun (qs,rest) => (p.append b::qs,rest)

theorem jointPrefixTape_eq (ps : List UniformPrefix) (xs : List Byte) :
    (traverse UniformPrefix.refine ps).logical xs = jointPrefixTape ps xs := by
  have hpure {A : Type} (a : A) (tape : List Byte) :
      (pure a).logical tape = some (a,tape) := by
    change some (a,(cursor tape).view) = _
    rw [view_cursor]
  have hbyte : byte.logical = Sampling.readByte := by
    funext tape
    unfold logical
    rw [run_byte,read_refines,view_cursor]
  induction ps generalizing xs with
  | nil =>
    unfold logical
    rw [traverse_run_nil]
    change (pure ([] : List UniformPrefix)).logical xs = _
    rw [hpure]
    rfl
  | cons p ps ih =>
    have h : (traverse UniformPrefix.refine (p::ps)).logical xs =
        (map (fun (a,as) => a::as) (pair p.refine (traverse UniformPrefix.refine ps))).logical xs := by
      unfold logical
      rw [traverse_run_cons]
    rw [h]
    simp only [map,pair,UniformPrefix.refine,logical_bind,hbyte]
    cases xs with
    | nil => rfl
    | cons b bs =>
      change (((pure (p.append b)).logical bs >>= fun (a,tail) =>
        (traverse UniformPrefix.refine ps).logical tail >>= fun (as,tail) =>
          (pure (a,as)).logical tail) >>= fun (v,tail) =>
        (pure (v.1::v.2)).logical tail) = _
      rw [hpure]
      change (((traverse UniformPrefix.refine ps).logical bs >>= fun (as,tail) =>
        (pure (p.append b,as)).logical tail) >>= fun (v,tail) =>
        (pure (v.1::v.2)).logical tail) = _
      rw [ih]
      cases ht : jointPrefixTape ps bs with
      | none => simp [jointPrefixTape,ht]
      | some t =>
        obtain ⟨qs,tail⟩ := t
        change ((pure (p.append b,qs)).logical tail >>= fun (v,tail) =>
          (pure (v.1::v.2)).logical tail) = _
        rw [hpure]
        change (pure (p.append b::qs)).logical tail = _
        rw [hpure]
        simp [jointPrefixTape,ht]

theorem jointPrefixTape_spec (ps qs : List UniformPrefix) (xs rest : List Byte)
    (h : jointPrefixTape ps xs = some (qs,rest)) :
    List.Forall₂ (fun q p : UniformPrefix => q.length = p.length+1) qs ps ∧
    jointPrefixDepth qs = jointPrefixDepth ps + ps.length ∧
    xs.length = rest.length + ps.length ∧
    (∀ ws, jointPrefixContains qs ws → jointPrefixContains ps ws) := by
  induction ps generalizing qs xs rest with
  | nil =>
    simp only [jointPrefixTape,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨.nil,by simp,by simp,fun _ h => h⟩
  | cons p ps ih =>
    cases xs with
    | nil => contradiction
    | cons b bs =>
      simp only [jointPrefixTape] at h
      cases ht : jointPrefixTape ps bs with
      | none => simp [ht] at h
      | some t =>
        obtain ⟨ts,tail⟩ := t
        simp only [ht,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨hl,hd,hbytes,hparent⟩ := ih ts bs tail ht
        refine ⟨.cons rfl hl,?_,by simp only [List.length_cons]; omega,?_⟩
        · simp [jointPrefixDepth,UniformPrefix.append] at hd ⊢
          omega
        · intro ws hw
          cases hw with
          | cons hp hws =>
            exact .cons (p.parent_contains b _ hp) (hparent _ hws)

theorem jointPrefixTape_exists (zs : List UniformPrefix) (ws : List ℝ)
    (h : jointPrefixContains zs ws) :
    ∃ (xs : List Sampling.Byte) (qs : List UniformPrefix),
      jointPrefixTape zs xs = some (qs,[]) ∧ jointPrefixContains qs ws := by
  induction h with
  | nil => exact ⟨[],[],rfl,.nil⟩
  | cons hz hws ih =>
    rename_i z w zs ws
    obtain ⟨b,hb,_⟩ := z.unique_child w hz
    obtain ⟨xs,qs,hq,hw⟩ := ih
    exact ⟨b::xs,z.append b::qs,by simp [jointPrefixTape,hq],.cons hb hw⟩

theorem jointPrefixTape_unique (zs qs qs' : List UniformPrefix)
    (xs ys rest rest' : List Sampling.Byte) (ws : List ℝ)
    (hx : jointPrefixTape zs xs = some (qs,rest))
    (hy : jointPrefixTape zs ys = some (qs',rest'))
    (hq : jointPrefixContains qs ws) (hq' : jointPrefixContains qs' ws) :
    qs = qs' ∧ ∃ used, xs = used++rest ∧ ys = used++rest' := by
  induction zs generalizing qs qs' xs ys rest rest' ws with
  | nil =>
    simp only [jointPrefixTape,Option.some.injEq,Prod.mk.injEq] at hx hy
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
        simp only [jointPrefixTape] at hx hy
        cases htx : jointPrefixTape zs bs with
        | none => simp [htx] at hx
        | some t =>
          obtain ⟨ts,tail⟩ := t
          simp only [htx,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hx
          obtain ⟨rfl,rfl⟩ := hx
          cases hty : jointPrefixTape zs cs with
          | none => simp [hty] at hy
          | some t' =>
            obtain ⟨us,tail'⟩ := t'
            simp only [hty,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hy
            obtain ⟨rfl,rfl⟩ := hy
            cases hq with
            | cons hb hbs =>
              cases hq' with
              | cons hc hcs =>
                have hparent := z.parent_contains b _ hb
                obtain ⟨a,_,hu⟩ := z.unique_child _ hparent
                have he : b = c := (hu b hb).trans (hu c hc).symm
                subst c
                obtain ⟨rfl,used,hx,hy⟩ := ih ts us bs cs tail tail' _ htx hty hbs hcs
                exact ⟨rfl,b::used,by simp [hx],by simp [hy]⟩


/-- Empty input must stop; every continuing nonempty refinement reads a byte. -/
theorem jointPrefix_consumes (decideAt : List UniformPrefix → Option A)
    (empty : decideAt [] ≠ none) (ps : List UniformPrefix) (hd : decideAt ps = none)
    (c : Cursor) (qs : List UniformPrefix) (d : Cursor)
    (h : (traverse UniformPrefix.refine ps).run c = some (qs,d)) :
    d.view.length < c.view.length := by
  cases ps with
  | nil => exact (empty hd).elim
  | cons p ps =>
    rw [traverse_run_cons] at h
    apply bind_left_consumes _ _ ?_ c qs d h
    intro a v b hv
    unfold pair at hv
    exact bind_left_consumes _ _ p.refine_consumes a v b hv

theorem jointPrefix_compatible (decideAt : List UniformPrefix → Option A)
    (empty : decideAt [] ≠ none) (ws : List ℝ)
    (ps qs : List UniformPrefix) (xs tail : List Byte) (hd : decideAt ps = none)
    (h : (traverse UniformPrefix.refine ps).logical xs = some (qs,tail))
    (hq : jointPrefixContains qs ws) :
    jointPrefixContains ps ws ∧ jointPrefixDepth qs + tail.length =
      jointPrefixDepth ps + xs.length ∧ tail.length < xs.length := by
  rw [jointPrefixTape_eq] at h
  obtain ⟨_,hdepth,hbytes,hparent⟩ := jointPrefixTape_spec _ _ _ _ h
  have hp : 0 < ps.length := by
    cases ps with
    | nil => exact (empty hd).elim
    | cons p ps => simp
  exact ⟨hparent _ hq,by omega,by omega⟩

noncomputable def jointPrefixDensity (ps : List UniformPrefix) (ws : List ℝ) : ℝ≥0∞ := by
  classical
  exact if jointPrefixContains ps ws then (blockSize (jointPrefixDepth ps) : ℝ≥0∞) else 0

theorem jointPrefixDensity_cons (p : UniformPrefix) (ps : List UniformPrefix)
    (w : ℝ) (ws : List ℝ) :
    jointPrefixDensity (p::ps) (w::ws) = p.density w * jointPrefixDensity ps ws := by
  classical
  have hc : jointPrefixContains (p::ps) (w::ws) ↔ p.contains w ∧ jointPrefixContains ps ws := by
    constructor
    · intro h
      cases h with
      | cons h₁ h₂ => exact ⟨h₁,h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact .cons h₁ h₂
  by_cases h₁ : p.contains w <;> by_cases h₂ : jointPrefixContains ps ws <;>
    simp [jointPrefixDensity,UniformPrefix.density,hc,h₁,h₂,jointPrefixDepth,blockSize_eq_pow,pow_add]

theorem jointPrefixDensity_ofFn {n : Nat} (p : Fin n → UniformPrefix) (w : Fin n → ℝ) :
    jointPrefixDensity (List.ofFn p) (List.ofFn w) = ∏ i, (p i).density (w i) := by
  induction n with
  | zero => simp [jointPrefixDensity,jointPrefixContains,jointPrefixDepth,blockSize]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,jointPrefixDensity_cons,Fin.prod_univ_succ,ih]

theorem jointPrefixDensity_wrong_length (ps : List UniformPrefix) (ws : List ℝ)
    (h : ps.length ≠ ws.length) : jointPrefixDensity ps ws = 0 := by
  classical
  exact ite_eq_right (fun hc : jointPrefixContains ps ws => h hc.length_eq)

theorem jointPrefixDensity_measurable (n : Nat) (ps : List UniformPrefix) :
    Measurable (fun u : Fin n → ℝ => jointPrefixDensity ps (List.ofFn u)) := by
  by_cases h : ps.length = n
  · subst n
    have he : (fun u : Fin ps.length → ℝ => jointPrefixDensity ps (List.ofFn u)) =
        fun u => ∏ i, (ps.get i).density (u i) := by
      funext u
      simpa only [List.ofFn_get] using jointPrefixDensity_ofFn (fun i => ps.get i) u
    rw [he]
    exact measurable_fin_product _ (fun i => (ps.get i).measurable_density)
  · have he : (fun u : Fin n → ℝ => jointPrefixDensity ps (List.ofFn u)) = fun _ => 0 := by
      funext u
      exact jointPrefixDensity_wrong_length _ _ (by simpa using h)
    rw [he]
    exact measurable_const

theorem jointPrefixDensity_integral (n : Nat) (ps : List UniformPrefix) (h : ps.length = n) :
    (∫⁻ u : Fin n → ℝ, jointPrefixDensity ps (List.ofFn u)) = 1 := by
  subst n
  have he (u : Fin ps.length → ℝ) :
      jointPrefixDensity ps (List.ofFn u) = ∏ i, (ps.get i).density (u i) := by
    simpa only [List.ofFn_get] using jointPrefixDensity_ofFn (fun i => ps.get i) u
  simp_rw [he,lintegral_fin_product _ (fun i => (ps.get i).measurable_density),
    UniformPrefix.density_integral,Finset.prod_const_one]

/-- Integrate a pointwise refinement law. The length-mismatched cells
    have zero density; normalization follows once the output law has no
    mass on such cells. -/
theorem jointPrefix_integral (a : Sampler (A × List UniformPrefix))
    (n : Nat) (ps : List UniformPrefix) (observe : A → ℝ≥0∞)
    (target : (Fin n → ℝ) → ℝ≥0∞)
    (hlen : ∀ z : A × List UniformPrefix, z.2.length ≠ n → a.law z = 0)
    (hpoint : ∀ᵐ u : Fin n → ℝ ∂volume,
      (∑' z : A × List UniformPrefix, a.law z * jointPrefixDensity z.2 (List.ofFn u) * observe z.1) =
        jointPrefixDensity ps (List.ofFn u) * target u)
    [Countable A] :
    (∑' z : A × List UniformPrefix, a.law z * observe z.1) =
      ∫⁻ u : Fin n → ℝ, jointPrefixDensity ps (List.ofFn u) * target u := by
  calc
    _ = ∑' z : A × List UniformPrefix, ∫⁻ u : Fin n → ℝ,
        a.law z * jointPrefixDensity z.2 (List.ofFn u) * observe z.1 := by
      apply tsum_congr
      intro z
      by_cases h : z.2.length = n
      · have hm : Measurable (fun u : Fin n → ℝ => a.law z * jointPrefixDensity z.2 (List.ofFn u)) :=
          measurable_const.mul (jointPrefixDensity_measurable n z.2)
        rw [lintegral_mul_const (observe z.1) hm,
          lintegral_const_mul _ (jointPrefixDensity_measurable n z.2),
          jointPrefixDensity_integral n z.2 h,mul_one]
      · simp [hlen z h]
    _ = ∫⁻ u : Fin n → ℝ, ∑' z : A × List UniformPrefix,
        a.law z * jointPrefixDensity z.2 (List.ofFn u) * observe z.1 := by
      symm
      exact lintegral_tsum (fun z =>
        ((measurable_const.mul (jointPrefixDensity_measurable n z.2)).mul measurable_const).aemeasurable)
    _ = _ := lintegral_congr_ae hpoint


/-- The prefix list retains its shape and uniform refinement depth
    throughout a stopped computation. This holds for every successful
    entropy trace, not merely almost everywhere. -/
def jointPrefixShape (n : Nat) (ps : List UniformPrefix) : Prop :=
  ps.length = n ∧ ∃ d : Nat, ∀ p ∈ ps, p.length = d

theorem jointPrefixShape_round (n : Nat) (ps qs : List UniformPrefix)
    (xs tail : List Byte) (hp : jointPrefixShape n ps)
    (h : jointPrefixTape ps xs = some (qs,tail)) : jointPrefixShape n qs := by
  obtain ⟨hrel,_,_,_⟩ := jointPrefixTape_spec _ _ _ _ h
  obtain ⟨hlen,d,hd⟩ := hp
  refine ⟨hrel.length_eq.trans hlen,d+1,?_⟩
  intro q hq
  have aux (as bs : List UniformPrefix)
      (hrel : List.Forall₂ (fun q p : UniformPrefix => q.length = p.length+1) as bs) :
      ∀ q ∈ as, ∃ p ∈ bs, q.length = p.length+1 := by
    induction hrel with
    | nil => simp
    | cons h₁ h₂ ih =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨_,by simp,h₁⟩
      · obtain ⟨p,hp,h⟩ := ih q hq
        exact ⟨p,List.mem_cons_of_mem _ hp,h⟩
  have hmem := aux qs ps hrel
  obtain ⟨p,hp,hqp⟩ := hmem q hq
  rw [hqp,hd p hp]

theorem jointPrefixShape_trace (decideAt : List UniformPrefix → Option A)
    (empty : decideAt [] ≠ none) (n : Nat) (ps qs : List UniformPrefix)
    (xs : List Byte) (a : A) (hp : jointPrefixShape n ps)
    (hr : (refineUntil decideAt (traverse UniformPrefix.refine)
      (jointPrefix_consumes decideAt empty) ps).logical xs = some ((a,qs),[])) :
    jointPrefixShape n qs := by
  rw [refineUntil_step] at hr
  cases hd : decideAt ps with
  | some v =>
    rw [hd] at hr
    have he : ps = qs := congrArg (fun z => z.1.2) (Option.some.inj hr)
    exact he ▸ hp
  | none =>
    rw [hd,jointPrefixTape_eq] at hr
    cases ht : jointPrefixTape ps xs with
    | none => simp [ht] at hr
    | some t =>
      obtain ⟨p,tail⟩ := t
      have hrun : (refineUntil decideAt (traverse UniformPrefix.refine)
        (jointPrefix_consumes decideAt empty) p).logical tail = some ((a,qs),[]) := by
        simpa [ht] using hr
      obtain ⟨_,_,hbytes,_⟩ := jointPrefixTape_spec _ _ _ _ ht
      have hpos : 0 < ps.length := by
        cases ps with
        | nil => exact (empty hd).elim
        | cons p ps => simp
      have hlt : tail.length < xs.length := by omega
      exact jointPrefixShape_trace decideAt empty n p qs tail a
        (jointPrefixShape_round n ps p xs tail hp ht) hrun
termination_by xs.length

theorem jointPrefixShape_law_zero (decideAt : List UniformPrefix → Option A)
    (empty : decideAt [] ≠ none) (n : Nat) (ps : List UniformPrefix)
    (hp : jointPrefixShape n ps) (z : A × List UniformPrefix)
    (hz : ¬ jointPrefixShape n z.2) :
    (refineUntil decideAt (traverse UniformPrefix.refine)
      (jointPrefix_consumes decideAt empty) ps).law z = 0 := by
  unfold law Sampling.denote
  apply tsum_eq_zero_iff.mpr
  intro t
  exact (hz (jointPrefixShape_trace decideAt empty n ps z.2 t.val z.1 hp t.property)).elim

/-- A shape-restricted pointwise law. The invariant is needed only on
    reachable cells, so malformed states do not constrain the decision. -/
theorem jointPrefix_density_shape (decideAt : List UniformPrefix → Option A)
    (empty : decideAt [] ≠ none) (n : Nat) (ws : List ℝ)
    (rank : List UniformPrefix → Nat)
    (next : ∀ ps, jointPrefixShape n ps → jointPrefixContains ps ws → decideAt ps = none →
      ∃ xs qs, jointPrefixTape ps xs = some (qs,[]) ∧
        jointPrefixContains qs ws ∧ rank qs < rank ps)
    (observe : A → ℝ≥0∞) (target : ℝ≥0∞)
    (sound : ∀ ps a, jointPrefixShape n ps → jointPrefixContains ps ws →
      decideAt ps = some a → observe a = target)
    (ps : List UniformPrefix) (hp : jointPrefixShape n ps) :
    (∑' z : A × List UniformPrefix,
      (refineUntil decideAt (traverse UniformPrefix.refine)
        (jointPrefix_consumes decideAt empty) ps).law z *
        jointPrefixDensity z.2 ws * observe z.1) = jointPrefixDensity ps ws * target := by
  classical
  let a := refineUntil decideAt (traverse UniformPrefix.refine)
    (jointPrefix_consumes decideAt empty) ps
  apply refinement_trace_density a (fun qs => jointPrefixContains qs ws)
    (fun qs => jointPrefixDensity qs ws) ps observe target
  · intro qs hq
    simp [jointPrefixDensity,hq]
  · intro hpc
    obtain ⟨xs,r,q,hr,hq⟩ := refineUntil_trace_exists decideAt (traverse UniformPrefix.refine)
      (jointPrefix_consumes decideAt empty)
      (fun qs => jointPrefixShape n qs ∧ jointPrefixContains qs ws) rank
      (fun p h hd => by
        obtain ⟨xs,q,hq,hc,hr⟩ := next p h.1 h.2 hd
        exact ⟨xs,q,by rw [jointPrefixTape_eq,hq],
          ⟨jointPrefixShape_round n p q xs [] h.1 hq,hc⟩,hr⟩)
      ps ⟨hp,hpc⟩
    exact ⟨xs,r,q,hr,hq.2⟩
  · intro xs ys r r' q q' hx hy hq hq'
    apply refineUntil_trace_unique decideAt (traverse UniformPrefix.refine)
      (jointPrefix_consumes decideAt empty) (fun qs => jointPrefixContains qs ws)
      jointPrefixDepth (jointPrefix_compatible decideAt empty ws) ?_ ps q q'
      xs ys r r' hx hy hq hq'
    intro p t u xs ys tail rest ht hu htc huc
    rw [jointPrefixTape_eq] at ht hu
    exact jointPrefixTape_unique _ _ _ _ _ _ _ _ ht hu htc huc
  · intro xs r q hr hq
    obtain ⟨hpc,hdepth,hdec⟩ := refineUntil_trace decideAt (traverse UniformPrefix.refine)
      (jointPrefix_consumes decideAt empty) (fun qs => jointPrefixContains qs ws)
      jointPrefixDepth (jointPrefix_compatible decideAt empty ws) ps q xs r hr hq
    have hshape := jointPrefixShape_trace decideAt empty n ps q xs r hp hr
    refine ⟨hpc,?_,sound q r hshape hq hdec⟩
    simp only [jointPrefixDensity,ite_eq_left hpc,ite_eq_left hq,Sampling.weight,
      blockSize_eq_pow,Nat.cast_pow,Nat.cast_ofNat,one_div,hdepth,pow_add]
    push_cast
    calc
      _ = ((256 : ℝ≥0∞)⁻¹)^xs.length * 256^xs.length * 256^(jointPrefixDepth ps) := by ac_rfl
      _ = _ := by rw [← mul_pow,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_pow,one_mul]

end OpenDP.Compact.Sampler
