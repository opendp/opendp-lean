module

public import OpenDP.ConcurrentAccounting

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- Public admission invariants depend only on the sequence of spawned
    identities, not their local transcripts. -/
theorem concurrentReplay_invariant (admit : R → I → Option R) (initial : R)
    (P : R → List I → Prop) (hinit : P initial [])
    (hcharge : ∀ r ids i next, P r ids → admit r i = some next → P next (ids ++ [i]))
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (r : R) (hs : List (I × History Q A))
    (hr : concurrentReplay admit initial h = some (r,hs)) :
    P r (hs.map Prod.fst) := by
  induction h generalizing r hs with
  | nil =>
    change some (initial,[]) = some (r,hs) at hr
    cases hr
    exact hinit
  | cons qa h ih =>
    obtain ⟨q,a⟩ := qa
    rw [concurrentReplay] at hr
    cases he : concurrentReplay admit initial h with
    | none => simp [he] at hr
    | some s =>
      obtain ⟨prev,localHistories⟩ := s
      have hp := ih prev localHistories he
      rw [he] at hr
      change concurrentReplayStep admit (prev,localHistories) q a = some (r,hs) at hr
      cases q with
      | inl i =>
        cases hadmit : admit prev i with
        | none =>
          cases a with
          | none =>
            simp only [concurrentReplayStep,hadmit] at hr
            cases hr
            exact hp
          | some a => simp [concurrentReplayStep,hadmit] at hr
        | some next =>
          cases a with
          | none => simp [concurrentReplayStep,hadmit] at hr
          | some a =>
            cases a with
            | inr a => simp [concurrentReplayStep,hadmit] at hr
            | inl k =>
              by_cases hk : k = localHistories.length
              · have hn := hcharge prev (localHistories.map Prod.fst) i next hp hadmit
                simp only [concurrentReplayStep,hadmit,ite_eq_left hk] at hr
                cases hr
                simpa only [List.map_append,List.map_cons,List.map_nil] using hn
              · simp [concurrentReplayStep,hadmit,hk] at hr
      | inr kq =>
        obtain ⟨k,q⟩ := kq
        cases hk : localHistories[k]? with
        | none =>
          cases a with
          | none =>
            simp only [concurrentReplayStep,hk] at hr
            cases hr
            exact hp
          | some a => simp [concurrentReplayStep,hk] at hr
        | some e =>
          obtain ⟨i,g⟩ := e
          cases a with
          | none => simp [concurrentReplayStep,hk] at hr
          | some a =>
            cases a with
            | inl a => simp [concurrentReplayStep,hk] at hr
            | inr a =>
              simp only [concurrentReplayStep,hk] at hr
              cases hr
              have hmap : (localHistories.set k (i,(q,a)::g)).map Prod.fst =
                  localHistories.map Prod.fst := by
                clear he hp ih
                induction localHistories generalizing k with
                | nil => simp at hk
                | cons e rest ih =>
                  cases k with
                  | zero =>
                    have he : e = (i,g) := Option.some.inj hk
                    simp [he]
                  | succ k =>
                    simp only [List.set_cons_succ,List.map_cons]
                    rw [ih k hk]
              rwa [hmap]

/-- Children that cannot occur in a successful public replay do not affect
    its probability. The hidden state types of the replacements may differ. -/
theorem concurrentProtocol_view_point_congr (child other : I → Protocol X Q A)
    (admit : R → I → Option R) (initial : R) (x : X)
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat)
    (out : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (agree : ∀ r hs, concurrentReplay admit initial out = some (r,hs) →
      ∀ e ∈ hs, child e.1 = other e.1) :
    (concurrentProtocol child admit initial).view x analyst n out =
      (concurrentProtocol other admit initial).view x analyst n out := by
  classical
  let p := concurrentProtocol child admit initial
  let q := concurrentProtocol other admit initial
  by_cases hl : transcriptLeaf analyst n [] out
  · rw [p.view_at_prefix x analyst n out hl,q.view_at_prefix x analyst n out hl]
    change p.prefixWeight x out = q.prefixWeight x out
    rw [concurrent_prefixWeight_eq,concurrent_prefixWeight_eq]
    cases hr : concurrentReplay admit initial out with
    | none => simp [concurrentPrefixProduct,hr]
    | some s =>
      obtain ⟨r,hs⟩ := s
      simp only [concurrentPrefixProduct,hr]
      congr 1
      apply List.map_congr_left
      intro e he
      rw [agree r hs hr e he]
  · change p.prefixRun x analyst n [] out = q.prefixRun x analyst n [] out
    rw [p.prefixRun_leaf,q.prefixRun_leaf]
    simp [hl]

/-- A rejected child needs no privacy certificate: replacing every child
    that is never admitted leaves the entire adaptive view unchanged. -/
theorem concurrentProtocol_view_congr_of_admit (child other : I → Protocol X Q A)
    (admit : R → I → Option R) (initial : R)
    (agree : ∀ r i next, admit r i = some next → child i = other i)
    (x : X) (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    (concurrentProtocol child admit initial).view x analyst n =
      (concurrentProtocol other admit initial).view x analyst n := by
  funext out
  apply concurrentProtocol_view_point_congr child other admit initial x analyst n out
  intro r hs hr e he
  have hi := concurrentReplay_invariant admit initial
    (fun _ ids => ∀ i ∈ ids, child i = other i)
    (by simp) (by
      intro r ids i next hprev hnext j hj
      simp only [List.mem_append,List.mem_singleton] at hj
      rcases hj with hj | rfl
      · exact hprev j hj
      · exact agree r j next hnext) out r hs hr
  exact hi e.1 (List.mem_map.mpr ⟨e,he,rfl⟩)

/-- Admission-equivalent children share the same mechanism-level witness,
    not merely the same per-analyst privacy bounds. -/
theorem concurrentProtocol_strongMixture_of_admit (child other : I → Protocol X Q A)
    (admit : R → I → Option R) (initial : R)
    (agree : ∀ r i next, admit r i = some next → child i = other i)
    (x y : X) (delta : Rat)
    (core : Law (History (ConcurrentQuery I Q) (ConcurrentAnswer A)) →
      Law (History (ConcurrentQuery I Q) (ConcurrentAnswer A)) → Prop)
    (h : (concurrentProtocol other admit initial).StrongMixture x y delta core) :
    (concurrentProtocol child admit initial).StrongMixture x y delta core := by
  obtain ⟨hd,hd1,v,w,hw⟩ := h
  refine ⟨hd,hd1,v,w,?_⟩
  intro analyst n
  rw [concurrentProtocol_view_congr_of_admit child other admit initial agree x analyst n,
    concurrentProtocol_view_congr_of_admit child other admit initial agree y analyst n]
  exact hw analyst n

/-- Exact directional DP as a likelihood-ratio bound on probability
    laws; the factor is public. -/
def PureRatioBound (c : ℝ≥0∞) (p q : Law A) : Prop :=
  ∀ a, p a ≤ c*q a

theorem PureRatioBound.push (c : ℝ≥0∞) (p q : Law A)
    (h : PureRatioBound c p q) (f : A → B) :
    PureRatioBound c (p.push f) (q.push f) := by
  classical
  intro b
  unfold Law.push
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro a
  by_cases he : f a = b
  · simpa [he] using h a
  · simp [he]

theorem PureRatioBound.mass (c : ℝ≥0∞) (p q : Law A)
    (h : PureRatioBound c p q) (event : A → Bool) :
    p.mass event ≤ c*q.mass event := by
  unfold Law.mass
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro a
  cases he : event a
  · simp [he]
  · simpa [he] using h a

/-- The existing symmetric pure-DP to zCDP conversion preserves the
    stronger transcript semantics at zero slack. -/
theorem Protocol.strongPure_to_zCDP (p : Protocol X Q A) (x y : X) (e : Rat)
    (he : 0 ≤ e)
    (hf : p.StrongMixture x y 0 (PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ)))))
    (hr : p.StrongMixture y x 0 (PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ))))) :
    p.StrongMixture x y 0 (ZCDP.Holds (e^2/2)) := by
  obtain ⟨hd,hd1,v,w,hv⟩ := hf
  refine ⟨hd,hd1,v,w,fun analyst n => ?_⟩
  obtain ⟨hx,hy,hcore⟩ := hv analyst n
  refine ⟨hx,hy,?_⟩
  have hx' : p.view x analyst n = v.view false analyst n := by
    rw [hx]
    funext out
    simp [Law.mixture,slack]
  have hy' : p.view y analyst n = v.view true analyst n := by
    rw [hy]
    funext out
    simp [Law.mixture,slack]
  have hrev : PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ)))
      (v.view true analyst n) (v.view false analyst n) := by
    have hh := Protocol.StrongMixture.view p y x 0 _ hr analyst n
    simpa [hy',hx'] using hh.2.2
  exact pureDP_zCDP _ _ (v.view_probability false analyst n)
    (v.view_probability true analyst n) e he
    (PureRatioBound.mass _ _ _ hcore) (PureRatioBound.mass _ _ _ hrev)

private theorem product_ratio_bound (child : I → Protocol X Q A) (x y : X)
    (factor : I → ℝ≥0∞)
    (hbound : ∀ i h, (child i).prefixWeight x h ≤ factor i*(child i).prefixWeight y h)
    (hs : List (I × History Q A)) :
    (hs.map (fun e => (child e.1).prefixWeight x e.2)).prod ≤
      (hs.map (fun e => factor e.1)).prod *
        (hs.map (fun e => (child e.1).prefixWeight y e.2)).prod := by
  induction hs with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons,List.prod_cons]
    calc
      _ ≤ (factor e.1*(child e.1).prefixWeight y e.2) *
          ((rest.map (fun e => factor e.1)).prod *
            (rest.map (fun e => (child e.1).prefixWeight y e.2)).prod) :=
        mul_le_mul' (hbound e.1 e.2) ih
      _ = _ := by ac_rfl

/-- Exact adaptive concurrent pure DP follows from pointwise prefix
    ratios and the public product-budget invariant. -/
theorem concurrent_exactPureDP (child : I → Protocol X Q A) (x y : X)
    (factor : I → ℝ≥0∞) (remaining : R → ℝ≥0∞)
    (admit : R → I → Option R) (initial : R) (valid : R → Prop)
    (hinit : valid initial) (hrem : ∀ r, valid r → 1 ≤ remaining r)
    (hcharge : ∀ r i next, valid r → admit r i = some next →
      valid next ∧ factor i*remaining next ≤ remaining r)
    (hcost : ∀ i analyst n, PureRatioBound (factor i)
      ((child i).view x analyst n) ((child i).view y analyst n))
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    PureRatioBound (remaining initial)
      ((concurrentProtocol child admit initial).view x analyst n)
      ((concurrentProtocol child admit initial).view y analyst n) := by
  classical
  have hbound (i : I) (h : History Q A) :
      (child i).prefixWeight x h ≤ factor i*(child i).prefixWeight y h := by
    obtain ⟨a,ha⟩ := transcriptLeaf_exists ([] : History Q A) h.reverse
    have hl : transcriptLeaf a h.length [] h := by simpa using ha
    have he := hcost i a h.length h
    rw [(child i).view_at_prefix x a h.length h hl,
      (child i).view_at_prefix y a h.length h hl] at he
    exact he
  intro out
  by_cases hleaf : transcriptLeaf analyst n [] out
  · rw [(concurrentProtocol child admit initial).view_at_prefix x analyst n out hleaf,
      (concurrentProtocol child admit initial).view_at_prefix y analyst n out hleaf,
      concurrent_prefixWeight_eq child admit initial x out,
      concurrent_prefixWeight_eq child admit initial y out]
    cases hr : concurrentReplay admit initial out with
    | none => simp [concurrentPrefixProduct,hr]
    | some s =>
      obtain ⟨r,hs⟩ := s
      have hp := concurrentReplay_invariant admit initial
        (fun r ids => valid r ∧ (ids.map factor).prod*remaining r ≤ remaining initial)
        ⟨hinit,by simp⟩ (by
          intro r ids i next hv ha
          obtain ⟨hn,hc⟩ := hcharge r i next hv.1 ha
          refine ⟨hn,?_⟩
          simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,
            List.prod_cons,List.prod_nil,mul_one,mul_assoc]
          exact (mul_le_mul' le_rfl hc).trans hv.2) out r hs hr
      have hprod : (hs.map (fun e => factor e.1)).prod ≤ remaining initial := by
        have he := hp.2
        simp only [List.map_map] at he
        exact (by
          calc
            _ = (hs.map (fun e => factor e.1)).prod*1 := by rw [mul_one]
            _ ≤ _ := mul_le_mul' le_rfl (hrem r hp.1)
            _ ≤ _ := he)
      simp only [concurrentPrefixProduct,hr]
      exact (product_ratio_bound child x y factor hbound hs).trans (mul_le_mul' hprod le_rfl)
  · change (concurrentProtocol child admit initial).prefixRun x analyst n [] out ≤
      remaining initial*(concurrentProtocol child admit initial).prefixRun y analyst n [] out
    rw [Protocol.prefixRun_leaf,Protocol.prefixRun_leaf]
    simp [hleaf]

/-- Directional strong approximate DP closure with the same mixture
    decomposition and multiplicative slack as approximate Rényi. -/
theorem concurrent_strongDP (child : I → Protocol X Q A) (x y : X)
    (factor : I → ℝ≥0∞) (remaining : R → ℝ≥0∞)
    (delta : I → Rat) (slackRemaining : R → ℝ≥0∞)
    (admit : R → I → Option R) (initial : R) (valid : R → Prop)
    (D : Rat) (hD0 : 0 ≤ D) (hD1 : D < 1)
    (hinit : valid initial) (hD : 1-slack D ≤ slackRemaining initial)
    (hrange : ∀ r, valid r → slackRemaining r ≤ 1)
    (hrem : ∀ r, valid r → 1 ≤ remaining r)
    (hcharge : ∀ r i next, valid r → admit r i = some next →
      valid next ∧ slackRemaining r ≤ (1-slack (delta i))*slackRemaining next ∧
      factor i*remaining next ≤ remaining r)
    (hcost : ∀ i, (child i).StrongMixture x y (delta i) (PureRatioBound (factor i))) :
    (concurrentProtocol child admit initial).StrongMixture x y D
      (PureRatioBound (remaining initial)) := by
  classical
  choose good hx hy hc using fun i =>
    Protocol.StrongMixture.prefixDomination (child i) x y (delta i)
      (PureRatioBound (factor i)) (hcost i)
  apply concurrent_strongMixture_of_exact child good x y admit initial delta
    slackRemaining valid D hD0 hD1 hinit hD hrange
    (fun r i next hv h => ⟨(hcharge r i next hv h).1,(hcharge r i next hv h).2.1⟩) hx hy
  exact concurrent_exactPureDP good false true factor remaining admit initial valid hinit hrem
    (fun r i next hv ha => ⟨(hcharge r i next hv ha).1,(hcharge r i next hv ha).2.2⟩) hc

/-- Complete a dominated sublaw to any intermediate mass, without
    increasing it past the original normalized law. -/
private theorem Law.extendSubprob (q l : Law A) (t : ℝ≥0∞)
    (hq : q.IsProbability) (ht : t ≤ 1)
    (hl : ∀ a, l a ≤ q a) (hm : (∑' a, l a) ≤ t) :
    ∃ g : Law A, (∑' a, g a) = t ∧ ∀ a, l a ≤ g a ∧ g a ≤ q a := by
  let m := ∑' a, l a
  have hm1 : m ≤ 1 := hm.trans ht
  have hmf : m ≠ ∞ := ne_top_of_le_ne_top (by simp) hm1
  by_cases he : m = 1
  · have ht' : t = 1 := le_antisymm ht (he ▸ hm)
    exact ⟨l,he.trans ht'.symm,fun a => ⟨le_rfl,hl a⟩⟩
  let d := 1-m
  have hd0 : d ≠ 0 := by
    intro hz
    have hh : 1 ≤ m := tsub_eq_zero_iff_le.mp hz
    exact he (le_antisymm hm1 hh)
  have hdf : d ≠ ∞ := ne_top_of_le_ne_top (by simp) tsub_le_self
  let k := (t-m)*d⁻¹
  have hk : k ≤ 1 := by
    calc
      _ ≤ d*d⁻¹ := mul_le_mul' (tsub_le_tsub_right ht m) le_rfl
      _ = 1 := ENNReal.mul_inv_cancel hd0 hdf
  let residual : Law A := fun a => q a - l a
  have hs : m+(∑' a, residual a) = 1 := by
    calc
      _ = ∑' a, (l a+residual a) := by rw [tsum_add]
      _ = ∑' a, q a := by
        apply tsum_congr
        intro a
        unfold residual
        rw [add_comm]
        exact tsub_add_cancel_of_le (hl a)
      _ = 1 := hq
  have hres : (∑' a, residual a) = d := by
    apply (ENNReal.add_right_inj hmf).mp
    exact hs.trans (by
      change 1 = m+(1-m)
      rw [add_comm,tsub_add_cancel_of_le hm1])
  let g : Law A := fun a => l a + k*residual a
  refine ⟨g,?_,?_⟩
  · change (∑' a, (l a + k*residual a)) = t
    rw [tsum_add,ENNReal.tsum_mul_left,hres]
    change m+((t-m)*d⁻¹)*d = t
    rw [mul_assoc,ENNReal.inv_mul_cancel hd0 hdf,mul_one,add_comm]
    exact tsub_add_cancel_of_le hm
  · intro a
    refine ⟨le_add_right le_rfl,?_⟩
    calc
      _ ≤ l a+1*residual a := add_le_add le_rfl (mul_le_mul' hk le_rfl)
      _ = q a := by
        unfold residual
        rw [one_mul,add_comm,tsub_add_cancel_of_le (hl a)]

/-- Ordinary directional approximate DP admits a common-weight mixture
    with an exact pure-DP core. No increase in the declared slack is needed. -/
theorem WithMixture.of_approxDP (e d : Rat) (p q : Law A)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hd1 : d < 1)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (h : ApproxDPBound e d p q) :
    WithMixture d p q (PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ)))) := by
  let c := ENNReal.ofReal (Real.exp (e : ℝ))
  let t := 1-slack d
  have hc : 1 ≤ c := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by exact_mod_cast he))
  have hc0 : c ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp) hc)
  have hcf : c ≠ ∞ := by simp [c]
  have ht : t ≤ 1 := tsub_le_self
  have htf : t ≠ ∞ := ne_top_of_le_ne_top (by simp) ht
  have ht0 : t ≠ 0 := by
    have hreal : t = ENNReal.ofReal (1-(d : ℝ)) := by
      unfold t slack
      rw [ENNReal.ofReal_sub _ (by exact_mod_cast hd),ENNReal.ofReal_one]
    rw [hreal]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr (by exact_mod_cast hd1)))
  let u : Law A := fun a => min (p a) (c*q a)
  let m := ∑' a, u a
  have hu : ∀ a, u a ≤ p a := fun a => min_le_left _ _
  have hv : ∀ a, u a ≤ c*q a := fun a => min_le_right _ _
  have hm : m ≤ 1 := (tsum_le_tsum hu).trans_eq hp
  have hmf : m ≠ ∞ := ne_top_of_le_ne_top (by simp) hm
  have htrim : (∑' a, (p a - c*q a)) ≤ slack d := hockeyStick_le p q hq c (slack d) hcf h
  have hs : m+(∑' a, (p a - c*q a)) = 1 := by
    calc
      _ = ∑' a, (u a+(p a - c*q a)) := by rw [tsum_add]
      _ = ∑' a, p a := by
        apply tsum_congr
        intro a
        by_cases ha : c*q a ≤ p a
        · change min (p a) (c*q a)+(p a - c*q a) = p a
          rw [min_eq_right ha,add_comm,tsub_add_cancel_of_le ha]
        · have hh : p a ≤ c*q a := le_of_not_ge ha
          change min (p a) (c*q a)+(p a - c*q a) = p a
          rw [min_eq_left hh,tsub_eq_zero_of_le hh,add_zero]
      _ = 1 := hp
  have htm : t ≤ m := tsub_le_iff_right.mpr
    (hs.symm.trans_le (add_le_add le_rfl htrim))
  have hm0 : m ≠ 0 := by
    intro hz
    rw [hz] at htm
    exact ht0 (nonpos_iff_eq_zero.mp htm)
  let pg : Law A := fun a => m⁻¹*u a
  have hpg : pg.IsProbability := by
    change (∑' a, m⁻¹*u a) = 1
    rw [ENNReal.tsum_mul_left,show (∑' a, u a) = m from rfl,ENNReal.inv_mul_cancel hm0 hmf]
  have hscale (a : A) : t*pg a ≤ u a := by
    calc
      _ ≤ m*pg a := mul_le_mul' htm le_rfl
      _ = _ := ENNReal.mul_inv_cancel_left hm0 hmf
  let l : Law A := fun a => c⁻¹*(t*pg a)
  have hl (a : A) : l a ≤ q a := by
    calc
      _ ≤ c⁻¹*(c*q a) := mul_le_mul' le_rfl ((hscale a).trans (hv a))
      _ = _ := by rw [← mul_assoc,ENNReal.inv_mul_cancel hc0 hcf,one_mul]
  have hls : (∑' a, l a) ≤ t := by
    change (∑' a, c⁻¹*(t*pg a)) ≤ t
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,hpg,mul_one]
    calc
      _ = c⁻¹*(1*t) := by rw [one_mul]
      _ ≤ c⁻¹*(c*t) := mul_le_mul' le_rfl (mul_le_mul' hc le_rfl)
      _ = _ := by rw [← mul_assoc,ENNReal.inv_mul_cancel hc0 hcf,one_mul]
  obtain ⟨g,hg,hdom⟩ := Law.extendSubprob q l t hq ht hl hls
  let qg : Law A := fun a => t⁻¹*g a
  have hqg : qg.IsProbability := by
    change (∑' a, t⁻¹*g a) = 1
    rw [ENNReal.tsum_mul_left,hg,ENNReal.inv_mul_cancel ht0 htf]
  apply WithMixture.of_dominated d p q pg qg _ hd hd1.le hp hq hpg hqg
  · exact fun a => (hscale a).trans (hu a)
  · intro a
    change t*(t⁻¹*g a) ≤ q a
    rw [ENNReal.mul_inv_cancel_left ht0 htf]
    exact (hdom a).2
  · intro a
    change pg a ≤ c*qg a
    calc
      _ = t⁻¹*(t*pg a) := by rw [← mul_assoc,ENNReal.inv_mul_cancel ht0 htf,one_mul]
      _ = t⁻¹*(c*l a) := by
        change _ = t⁻¹*(c*(c⁻¹*(t*pg a)))
        rw [ENNReal.mul_inv_cancel_left hc0 hcf]
      _ ≤ t⁻¹*(c*g a) := mul_le_mul' le_rfl (mul_le_mul' le_rfl (hdom a).1)
      _ = _ := by unfold qg; ac_rfl

/-- Recover ordinary approximate DP from a strong pure-core mixture. -/
theorem WithMixture.approxDP_of_pureRatio (e d : Rat) (p q : Law A)
    (h : WithMixture d p q (PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ)))))
    (hd1 : d < 1) : ApproxDPBound e d p q := by
  let c := ENNReal.ofReal (Real.exp (e : ℝ))
  intro event
  by_cases hz : d = 0
  · have hh : PureRatioBound c p q := by simpa [hz] using h.2.2
    exact (PureRatioBound.mass c p q hh event).trans (le_add_right le_rfl)
  obtain ⟨pg,qg,pb,qb,_,_,hpb,_,hp,hq,hH⟩ :
    ∃ (pg qg pb qb : Law A),
      pg.IsProbability ∧ qg.IsProbability ∧ pb.IsProbability ∧ qb.IsProbability ∧
      p = Law.mixture d pg pb ∧ q = Law.mixture d qg qb ∧ PureRatioBound c pg qg := by
    simpa [hz,ne_of_lt hd1] using h.2.2
  rw [hp,hq,Law.mixture_mass,Law.mixture_mass]
  calc
    _ ≤ (1-slack d)*(c*qg.mass event)+slack d*1 :=
      add_le_add (mul_le_mul' le_rfl (PureRatioBound.mass c pg qg hH event))
        (mul_le_mul' le_rfl (pb.mass_le_one_of_probability hpb event))
    _ = c*((1-slack d)*qg.mass event)+slack d := by rw [mul_one]; ac_rfl
    _ ≤ _ := add_le_add (mul_le_mul' le_rfl (le_add_right le_rfl)) le_rfl

theorem revealProtocol_strongDP (Q : Type) (reply : X → Law A)
    (hreply : ∀ x, (reply x).IsProbability) (x y : X) (e d : Rat)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hd1 : d < 1)
    (h : ApproxDPBound e d (reply x) (reply y)) :
    (revealProtocol Q reply hreply).StrongMixture x y d
      (PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ)))) :=
  revealProtocol_strongMixture Q reply hreply x y d _ _
    (WithMixture.of_approxDP e d _ _ he hd hd1 (hreply x) (hreply y) h) hd1
    (fun p q _ _ hh f => PureRatioBound.push _ p q hh f)

/-- Specialize the exact and mixture budgets to the existing approximate
    DP scalar admission rule, with no change in numerical accounting. -/
theorem concurrent_scalarDPFilter_of_charge (child : I → Protocol X Q A) (x y : X)
    (cost : I → Rat × Rat) (budget : Rat × Rat)
    (admit : (Rat × Rat) → I → Option (Rat × Rat))
    (hcharge : ∀ r i next, admit r i = some next → scalarBudgetCharge r (cost i) = some next)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ i, (child i).StrongMixture x y (cost i).2
      (PureRatioBound (ENNReal.ofReal (Real.exp ((cost i).1 : ℝ))))) :
    (concurrentProtocol child admit budget).StrongMixture
      x y budget.2 (PureRatioBound (ENNReal.ofReal (Real.exp (budget.1 : ℝ)))) := by
  let valid : Rat × Rat → Prop := fun r => 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.2 ≤ 1
  apply concurrent_strongDP child x y
    (fun i => ENNReal.ofReal (Real.exp ((cost i).1 : ℝ)))
    (fun r => ENNReal.ofReal (Real.exp (r.1 : ℝ)))
    (fun i => (cost i).2) (fun r => 1-slack r.2)
    admit budget valid budget.2 hb.2.1 hb.2.2
    ⟨hb.1,hb.2.1,hb.2.2.le⟩ le_rfl (fun _ _ => tsub_le_self) ?_ ?_ hcost
  · intro r hr
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by exact_mod_cast hr.1))
  · intro r i next hr h
    have hn := scalarBudgetCharge_sound r (cost i) next (hcharge r i next h)
    refine ⟨hn.1,?_,?_⟩
    · have hd := hcost i
      rw [← hn.2.2,productSlack_weight _ _ hd.1 hd.2.1.le hn.1.2.1 hn.1.2.2]
    · rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      have he : ((cost i).1 : ℝ)+(next.1 : ℝ) = (r.1 : ℝ) := by exact_mod_cast hn.2.1
      rw [he]

theorem concurrent_scalarDPFilter (child : I → Protocol X Q A) (x y : X)
    (cost : I → Rat × Rat) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ i, (child i).StrongMixture x y (cost i).2
      (PureRatioBound (ENNReal.ofReal (Real.exp ((cost i).1 : ℝ))))) :
    (concurrentProtocol child (fun r i => scalarBudgetCharge r (cost i)) budget).StrongMixture
      x y budget.2 (PureRatioBound (ENNReal.ofReal (Real.exp (budget.1 : ℝ)))) :=
  concurrent_scalarDPFilter_of_charge child x y cost budget _ (fun _ _ _ h => h) hb hcost

/-- Fixed approximate DP pays the public slot and discards its unused
    capacity, just as the existing one-shot admission rule does. -/
theorem concurrent_fixedDP (child : I → Protocol X Q A) (x y : X)
    (cost : I → Rat × Rat) (slots : List (Rat × Rat))
    (admit : (Rat × Rat) → I → Bool)
    (hv : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1)
    (hD : (scalarMixtureTotal slots).2 < 1)
    (hfit : ∀ b i, admit b i = true → (cost i).1 ≤ b.1 ∧ (cost i).2 ≤ b.2)
    (hcost : ∀ i, (child i).StrongMixture x y (cost i).2
      (PureRatioBound (ENNReal.ofReal (Real.exp ((cost i).1 : ℝ))))) :
    (concurrentProtocol child (fixedSlotCharge admit) slots).StrongMixture x y
      (scalarMixtureTotal slots).2
      (PureRatioBound (ENNReal.ofReal (Real.exp ((scalarMixtureTotal slots).1 : ℝ)))) := by
  let valid : List (Rat × Rat) → Prop := fun r => ∀ b ∈ r, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1
  apply concurrent_strongDP child x y
    (fun i => ENNReal.ofReal (Real.exp ((cost i).1 : ℝ)))
    (fun r => ENNReal.ofReal (Real.exp ((scalarMixtureTotal r).1 : ℝ)))
    (fun i => (cost i).2) (fun r => 1-slack (scalarMixtureTotal r).2)
    (fixedSlotCharge admit) slots valid _ (scalarMixtureTotal_valid slots hv).2.1 hD
    hv le_rfl (fun _ _ => tsub_le_self) ?_ ?_ hcost
  · intro r hr
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
      (by exact_mod_cast (scalarMixtureTotal_valid r hr).1))
  · intro r i next hr h
    cases r with
    | nil => simp [fixedSlotCharge] at h
    | cons b rest =>
      by_cases hb : admit b i = true
      · have hn : rest = next := by simpa [fixedSlotCharge,hb] using h
        subst next
        have hbv := hr b (by simp)
        have hrest : valid rest := fun c hc => hr c (by simp [hc])
        have ht := scalarMixtureTotal_valid rest hrest
        have hf := hfit b i hb
        refine ⟨hrest,?_,?_⟩
        · change 1-slack (productSlack b.2 (scalarMixtureTotal rest).2) ≤ _
          rw [productSlack_weight _ _ hbv.2.1 hbv.2.2 ht.2.1 ht.2.2]
          exact mul_le_mul' (tsub_le_tsub_left
            (ENNReal.ofReal_le_ofReal (by exact_mod_cast hf.2)) _) le_rfl
        · rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          change ((cost i).1 : ℝ) + ((scalarMixtureTotal rest).1 : ℝ) ≤
            ((b.1+(scalarMixtureTotal rest).1 : Rat) : ℝ)
          exact_mod_cast (add_le_add hf.1 (le_refl (scalarMixtureTotal rest).1))
      · simp [fixedSlotCharge,hb] at h

end OpenDP
