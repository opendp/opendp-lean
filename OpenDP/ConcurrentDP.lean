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

end OpenDP
