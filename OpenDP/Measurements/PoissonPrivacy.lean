module

public import OpenDP.Core
public import OpenDP.Reporting
public import OpenDP.Metrics
public import OpenDP.Measurements.PoissonRelease

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- The child kernel used by the Poisson accountant. It makes no claim
    about releases outside the input domain and does not prescribe execution. -/
structure PoissonAccountingInput (D B : Type) [Domain D] where
  inputDomain : VectorDomain D
  eval : List (Domain.Carrier D) → Law B
  map : Nat → PrivacyGuarantee
  normalized : ∀ xs, Domain.member inputDomain xs → (eval xs).IsProbability
  private' : ∀ xs ys n, Domain.member inputDomain xs → Domain.member inputDomain ys →
    SymmetricClose xs ys n → (map n).Holds (eval xs) (eval ys)

noncomputable def Measurement.poissonAccountingInput [Domain D]
    (m : Measurement (VectorDomain D) SymmetricDistance B Id Compact.Sampler) :
    PoissonAccountingInput D B :=
  ⟨m.inputDomain,fun xs => (m.eval xs).law,m.map,m.normalized,m.private'⟩

/-- An exact zero-privacy certificate on a symmetric metric implies invariance
    under reordering, on the declared input domain. -/
theorem PoissonAccountingInput.perm_law [Domain D]
    (m : PoissonAccountingInput D B)
    (hzero : (m.map (0 : Nat)).forward.zeroBound = true)
    (hsize : m.inputDomain.size = none)
    (u v : List (Domain.Carrier D)) (h : u.Perm v)
    (hu : Domain.member m.inputDomain u) : m.eval u = m.eval v := by
  have hv : Domain.member m.inputDomain v := by
    refine ⟨by simp [hsize],?_⟩
    intro a ha
    exact hu.2 a (h.mem_iff.mpr ha)
  have hclose : SymmetricClose u v 0 :=
    ⟨u,[],[],by simp,by simpa using h.symm,by simp⟩
  have hclose' : SymmetricClose v u 0 :=
    ⟨u,[],[],by simpa using h.symm,by simp,by simp⟩
  have hf := (m.map (0 : Nat)).forward.zeroBound_sound _ _
    (m.normalized u hu) (m.normalized v hv)
    (m.private' u v (0 : Nat) hu hv hclose).1 hzero
  have hr := (m.map (0 : Nat)).forward.zeroBound_sound _ _
    (m.normalized v hv) (m.normalized u hu)
    (m.private' v u (0 : Nat) hv hu hclose').1 hzero
  funext z
  apply le_antisymm
  · have he := Law.point_le_mul (m.eval u) (m.eval v)
      1 (by simpa using hf) z
    simpa using he
  · have he := Law.point_le_mul (m.eval v) (m.eval u)
      1 (by simpa using hr) z
    simpa using he

/-- In a variable-size domain, inserting a valid record preserves membership. -/
theorem poissonNeighbor_cons_member [Domain D] (domain : VectorDomain D)
    (hsize : domain.size = none) (x : Domain.Carrier D)
    (hx : Domain.member domain.elementDomain x) (u : List (Domain.Carrier D))
    (hu : Domain.member domain u) : Domain.member domain (x::u) := by
  refine ⟨by simp [hsize],?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with h | h
  · simpa [h] using hx
  · exact hu.2 y h

/-- The shared latent subsample and its one-record extension are valid
    neighboring inputs in both orientations. -/
theorem poissonNeighbor_supported [Domain D] (domain : VectorDomain D)
    (hsize : domain.size = none) (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (x : Domain.Carrier D) (xs u : List (Domain.Carrier D))
    (hx : Domain.member domain.elementDomain x) (hxs : Domain.member domain xs)
    (hu : (poissonSample num den hd hn xs).law u ≠ 0) :
    Domain.member domain u ∧ Domain.member domain (x::u) ∧
      SymmetricClose u (x::u) 1 ∧ SymmetricClose (x::u) u 1 := by
  have hm := poissonSample_member domain hsize num den hd hn xs u hxs hu
  refine ⟨hm,poissonNeighbor_cons_member domain hsize x hx u hm,?_,?_⟩
  · exact ⟨u,[],[x],by simp,by simpa using
      (List.perm_append_comm : ([x]++u).Perm (u++[x])),by simp⟩
  · exact ⟨u,[x],[],by simpa using
      (List.perm_append_comm : ([x]++u).Perm (u++[x])),by simp,by simp⟩

/-- Both conditional releases are normalized before mixing the added record. -/
theorem poissonNeighbor_normalized [Domain D]
    (m : PoissonAccountingInput D B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (x : Domain.Carrier D) (xs : List (Domain.Carrier D))
    (hx : Domain.member m.inputDomain.elementDomain x)
    (hxs : Domain.member m.inputDomain xs) :
    (poissonKernel num den hd hn xs m.eval).IsProbability ∧
      (poissonKernel num den hd hn xs (fun u => m.eval (x::u))).IsProbability :=
  ⟨poissonKernel_normalized m.inputDomain hsize num den hd hn xs m.eval hxs m.normalized,
    poissonKernel_normalized m.inputDomain hsize num den hd hn xs
      (fun u => m.eval (x::u)) hxs
      (fun u hu => m.normalized _ (poissonNeighbor_cons_member m.inputDomain hsize x hx u hu))⟩

/-- Amplify any uniform neighboring event bound, independently of the
    representation used to certify it. -/
theorem poissonRelease_neighbor_bound [Domain D]
    (m : PoissonAccountingInput D B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (e : Rat) (d : ℝ) (he : 0 ≤ e) (hdelta : 0 ≤ d)
    (hbound : ∀ u v, Domain.member m.inputDomain u → Domain.member m.inputDomain v →
      SymmetricClose u v 1 → ∀ event,
      Law.mass (m.eval u) event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*
        Law.mass (m.eval v) event+ENNReal.ofReal d)
    (x : Domain.Carrier D) (xs : List (Domain.Carrier D))
    (hx : Domain.member m.inputDomain.elementDomain x)
    (hxs : Domain.member m.inputDomain xs) (event : B → Bool) :
    let q : Rat := (num : Rat)/den
    let c := ENNReal.ofReal (1+(q : ℝ)*(Real.exp (e : ℝ)-1))
    let d := ENNReal.ofReal ((q : ℝ)*d)
    let p := poissonKernel num den hd hn xs m.eval
    let r := poissonKernel num den hd hn (x::xs) m.eval
    r.mass event ≤ c*p.mass event+d ∧ p.mass event ≤ c*r.mass event+d := by
  dsimp only
  let q : Rat := (num : Rat)/den
  have hq : 0 ≤ q := div_nonneg (by positivity) (by positivity)
  have hq1 : q ≤ 1 := (div_le_one (by exact_mod_cast hd : (0 : Rat) < den)).mpr (by exact_mod_cast hn)
  have he' : 0 ≤ (e : ℝ) := by exact_mod_cast he
  let p := poissonKernel num den hd hn xs m.eval
  let r := poissonKernel num den hd hn xs (fun u => m.eval (x::u))
  obtain ⟨hp,hr⟩ := poissonNeighbor_normalized m hsize num den hd hn x xs hx hxs
  have hrp : r.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*p.mass event+ENNReal.ofReal d := by
    apply poissonKernel_bound
    intro u hu
    obtain ⟨hm,hcons,_,hc⟩ :=
      poissonNeighbor_supported m.inputDomain hsize num den hd hn x xs u hx hxs hu
    exact hbound _ _ hcons hm hc event
  have hpr : p.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*r.mass event+ENNReal.ofReal d := by
    apply poissonKernel_bound
    intro u hu
    obtain ⟨hm,hcons,hc,_⟩ :=
      poissonNeighbor_supported m.inputDomain hsize num den hd hn x xs u hx hxs hu
    exact hbound _ _ hm hcons hc event
  have h := Law.poissonAmplify q (Real.exp (e : ℝ)) d p r
    hq hq1 (by simpa using Real.exp_le_exp.mpr he') hdelta hp hr event hrp hpr
  rw [poissonKernel_cons_mixture]
  simpa only [q,p,r] using h

end OpenDP
