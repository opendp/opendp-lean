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

/-- An exact zero-privacy certificate on a symmetric metric implies invariance
    under reordering, on the declared input domain. -/
theorem VerifiedMeasurement.perm_law [Domain D]
    (m : VerifiedMeasurement (VectorDomain D) SymmetricDistance B)
    (hzero : (m.map (0 : Nat)).forward.zeroBound = true)
    (hsize : m.inputDomain.size = none)
    (u v : List (Domain.Carrier D)) (h : u.Perm v)
    (hu : Domain.member m.inputDomain u) : (m.eval u).law = (m.eval v).law := by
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
  · have he := Law.point_le_mul (m.eval u).law (m.eval v).law
      1 (by simpa using hf) z
    simpa using he
  · have he := Law.point_le_mul (m.eval v).law (m.eval u).law
      1 (by simpa using hr) z
    simpa using he

/-- Amplify any uniform neighboring event bound, independently of the
    representation used to certify it. -/
theorem poissonRelease_neighbor_bound [Domain D]
    (m : VerifiedMeasurement (VectorDomain D) SymmetricDistance B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (e : Rat) (d : ℝ) (he : 0 ≤ e) (hdelta : 0 ≤ d)
    (hbound : ∀ u v, Domain.member m.inputDomain u → Domain.member m.inputDomain v →
      SymmetricClose u v 1 → ∀ event,
      Law.mass (m.eval u).law event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*
        Law.mass (m.eval v).law event+ENNReal.ofReal d)
    (x : Domain.Carrier D) (xs : List (Domain.Carrier D))
    (hx : Domain.member m.inputDomain.elementDomain x)
    (hxs : Domain.member m.inputDomain xs) (event : B → Bool) :
    let q : Rat := (num : Rat)/den
    let c := ENNReal.ofReal (1+(q : ℝ)*(Real.exp (e : ℝ)-1))
    let d := ENNReal.ofReal ((q : ℝ)*d)
    let p : Law B := ((poissonSample num den hd hn xs).bind m.eval).law
    let r : Law B := ((poissonSample num den hd hn (x::xs)).bind m.eval).law
    r.mass event ≤ c*p.mass event+d ∧ p.mass event ≤ c*r.mass event+d := by
  dsimp only
  let q : Rat := (num : Rat)/den
  have hq : 0 ≤ q := div_nonneg (by positivity) (by positivity)
  have hq1 : q ≤ 1 := (div_le_one (by exact_mod_cast hd : (0 : Rat) < den)).mpr (by exact_mod_cast hn)
  have hcons (u : List (Domain.Carrier D)) (hu : Domain.member m.inputDomain u) :
      Domain.member m.inputDomain (x::u) := by
    refine ⟨by simp [hsize],?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · simpa [h] using hx
    · exact hu.2 a h
  have he' : 0 ≤ (e : ℝ) := by exact_mod_cast he
  let p : Law B := ((poissonSample num den hd hn xs).bind m.eval).law
  let r : Law B := ((poissonSample num den hd hn xs).bind (fun u => m.eval (x::u))).law
  have hp : p.IsProbability :=
    poissonRelease_normalized m.inputDomain hsize num den hd hn xs m.eval hxs m.normalized
  have hr : r.IsProbability :=
    poissonRelease_normalized m.inputDomain hsize num den hd hn xs
      (fun u => m.eval (x::u)) hxs (fun u hu => m.normalized _ (hcons u hu))
  have hrp : r.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*p.mass event+ENNReal.ofReal d := by
    apply poissonRelease_bound
    intro u hu
    have hm := poissonSample_member _ hsize _ _ hd hn xs u hxs hu
    have hc : SymmetricClose (x::u) u 1 :=
      ⟨u,[x],[],by simpa using (List.perm_append_comm : ([x]++u).Perm (u++[x])),by simp,by simp⟩
    exact hbound _ _ (hcons u hm) hm hc event
  have hpr : p.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*r.mass event+ENNReal.ofReal d := by
    apply poissonRelease_bound
    intro u hu
    have hm := poissonSample_member _ hsize _ _ hd hn xs u hxs hu
    have hc : SymmetricClose u (x::u) 1 :=
      ⟨u,[],[x],by simp,by simpa using (List.perm_append_comm : ([x]++u).Perm (u++[x])),by simp⟩
    exact hbound _ _ hm (hcons u hm) hc event
  have h := Law.poissonAmplify q (Real.exp (e : ℝ)) d p r
    hq hq1 (by simpa using Real.exp_le_exp.mpr he') hdelta hp hr event hrp hpr
  rw [poissonRelease_cons_mixture]
  simpa only [q,p,r] using h


/-- The forward sample-level certificate applies in both directions
    because insertion/deletion adjacency is symmetric. -/
theorem poissonRelease_neighbor [Domain D]
    (m : VerifiedMeasurement (VectorDomain D) SymmetricDistance B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (b : ApproxDP) (hb : (m.map (1 : Nat)).forward.approxDP = some b)
    (e : Rat) (he : Model.toRat? b.epsilon = some e)
    (x : Domain.Carrier D) (xs : List (Domain.Carrier D))
    (hx : Domain.member m.inputDomain.elementDomain x)
    (hxs : Domain.member m.inputDomain xs) (event : B → Bool) :
    let q : Rat := (num : Rat)/den
    let c := ENNReal.ofReal (1+(q : ℝ)*(Real.exp (e : ℝ)-1))
    let d := slack (q*b.delta)
    let p : Law B := ((poissonSample num den hd hn xs).bind m.eval).law
    let r : Law B := ((poissonSample num den hd hn (x::xs)).bind m.eval).law
    r.mass event ≤ c*p.mass event+d ∧ p.mass event ≤ c*r.mass event+d := by
  have hself : SymmetricClose xs xs 1 := ⟨xs,[],[],by simp,by simp,by simp⟩
  have hv := (m.private' xs xs (1 : Nat) hxs hxs hself).1.1 b hb
  have he0 : 0 ≤ e := by
    have hh := hv.2.1
    rw [decode_epsilon _ _ he] at hh
    exact_mod_cast hh
  have hd0 : 0 ≤ (b.delta : ℝ) := by exact_mod_cast hv.2.2.1
  have hbound (u v : List (Domain.Carrier D)) (hu : Domain.member m.inputDomain u)
      (hv : Domain.member m.inputDomain v) (hc : SymmetricClose u v 1) (ev : B → Bool) :
      Law.mass (m.eval u).law ev ≤ ENNReal.ofReal (Real.exp (e : ℝ)) *
        Law.mass (m.eval v).law ev+ENNReal.ofReal (b.delta : ℝ) :=
    ((m.private' u v (1 : Nat) hu hv hc).1.1 b hb).2.2.2.2 _
      (by rw [decode_epsilon _ _ he]) ev
  simpa only [slack,Rat.cast_mul] using
    poissonRelease_neighbor_bound m hsize num den hd hn e (b.delta : ℝ) he0 hd0 hbound x xs hx hxs event

end OpenDP
