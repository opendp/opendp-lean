module

public import OpenDP.Transformations.MomentBlocks
public import OpenDP.Transformations.MomentDecoder

public section

namespace OpenDP

set_option warningAsError true

private def jointPairs : List I → List (I × I)
  | [] => []
  | i :: is => is.map (i, ·) ++ jointPairs is

private theorem jointPair_mem (p : I × I) {is : List I} (hp : p ∈ jointPairs is) :
    p.1 ∈ is ∧ p.2 ∈ is := by
  induction is with
  | nil => simp [jointPairs] at hp
  | cons j js ih =>
    simp only [jointPairs,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨k,hk,rfl⟩ | h
    · exact ⟨by simp,by simp [hk]⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,List.mem_cons_of_mem _ (ih h).2⟩

private theorem jointPairs_some (is : List I) :
    jointPairs (is.map some) = (jointPairs is).map (fun p => (some p.1,some p.2)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,jointPairs,List.map_append,List.map_map,ih,Function.comp_def]

private def jointSum (is : List I) (f : I → Rat) : Rat := (is.map f).sum

private theorem jointSum_congr (is : List I) {f g : I → Rat}
    (h : ∀ i ∈ is, f i = g i) : jointSum is f = jointSum is g :=
  congrArg List.sum (List.map_congr_left h)

private theorem jointSum_le (is : List I) {f g : I → Rat}
    (h : ∀ i ∈ is, f i ≤ g i) : jointSum is f ≤ jointSum is g :=
  List.sum_le_sum h

private theorem jointSum_const (is : List I) (c : Rat) :
    jointSum is (fun _ => c) = (is.length : Rat) * c := by
  simp [jointSum,List.sum_replicate,nsmul_eq_mul]

private theorem jointSum_add (is : List I) (f g : I → Rat) :
    jointSum is (fun i => f i + g i) = jointSum is f + jointSum is g := by
  simp [jointSum,List.sum_map_add]

private theorem jointSum_sub (is : List I) (f g : I → Rat) :
    jointSum is (fun i => f i - g i) = jointSum is f - jointSum is g := by
  induction is with
  | nil => simp [jointSum]
  | cons i is ih =>
    simp only [jointSum,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem jointSum_mul (is : List I) (c : Rat) (f : I → Rat) :
    jointSum is (fun i => c * f i) = c * jointSum is f := by
  induction is with
  | nil => simp [jointSum]
  | cons i is ih =>
    simp only [jointSum,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem jointSum_abs (is : List I) (f : I → Rat) :
    |jointSum is f| ≤ jointSum is (fun i => |f i|) := by
  induction is with
  | nil => simp [jointSum]
  | cons i is ih =>
    change |f i + jointSum is f| ≤ |f i| + jointSum is (fun i => |f i|)
    calc
      _ ≤ |f i| + |jointSum is f| := abs_add_le _ _
      _ ≤ _ := add_le_add (le_refl _) ih

private theorem jointPairs_inner (is : List I) (f : I → Rat) :
    2 * jointSum (jointPairs is) (fun (i,j) => f i * f j) =
      jointSum is f ^ 2 - jointSum is (fun i => f i ^ 2) := by
  induction is with
  | nil => simp [jointPairs,jointSum]
  | cons i is ih =>
    have hc : jointSum (jointPairs (i :: is)) (fun (i,j) => f i * f j) =
        f i * jointSum is f + jointSum (jointPairs is) (fun (i,j) => f i * f j) := by
      simpa [jointPairs,jointSum,Function.comp_def] using jointSum_mul is (f i) f
    rw [hc]
    simp only [jointSum,List.map_cons,List.sum_cons] at ih ⊢
    linear_combination ih

private theorem jointPairs_difference (is : List I) (x y : I → Rat) :
    2 * jointSum (jointPairs is) (fun (i,j) => (x i * x j - y i * y j)^2) =
      jointSum is (fun i => x i ^ 2)^2 + jointSum is (fun i => y i ^ 2)^2 -
      2 * jointSum is (fun i => x i * y i)^2 -
      jointSum is (fun i => (x i ^ 2 - y i ^ 2)^2) := by
  have hp := jointSum_congr (jointPairs is) (f := fun (i,j) => (x i*x j-y i*y j)^2)
    (g := fun (i,j) => x i^2*x j^2 + y i^2*y j^2 - 2*(x i*y i*(x j*y j))) (by
      rintro ⟨i,j⟩ _
      ring)
  have hd := jointSum_congr is (f := fun i => (x i^2-y i^2)^2)
    (g := fun i => (x i^2)^2 + (y i^2)^2 - 2*(x i*y i)^2) (by intros; ring)
  simp only [jointSum_sub,jointSum_add,jointSum_mul] at hp hd
  rw [hp,hd]
  linarith only [jointPairs_inner is (fun i => x i^2),jointPairs_inner is (fun i => y i^2),
    jointPairs_inner is (fun i => x i*y i)]

private theorem jointDeficit_bounds {x : Rat} (hx : |x| ≤ 1) :
    0 ≤ 1-x^2 ∧ 1-x^2 ≤ 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  constructor
  · nlinarith only [mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 1+x by linarith)]
  · linarith only [sq_nonneg x]

private theorem jointDeficit_diff {a b : Rat}
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : (a-b)^2 ≤ a+b := by
  nlinarith only [mul_nonneg ha.1 (sub_nonneg.mpr ha.2),mul_nonneg hb.1 (sub_nonneg.mpr hb.2),
    mul_nonneg ha.1 hb.1]

private theorem jointSigns (is : List I) (f : I → Rat) :
    ∃ z : Int, jointSum is (fun i => if 0 ≤ f i then 1 else -1) =
      2 * (z : Rat) - (is.length : Rat) := by
  induction is with
  | nil => exact ⟨0,by simp [jointSum]⟩
  | cons i is ih =>
    obtain ⟨z,hz⟩ := ih
    simp only [jointSum,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at hz ⊢
    split
    · refine ⟨z+1,?_⟩
      push_cast
      linarith
    · exact ⟨z,by linarith⟩

private theorem jointSign_gap (is : List I) (x y : I → Rat)
    (he : is.length % 2 = 0)
    (hx : ∀ i ∈ is, |x i| ≤ 1) (hy : ∀ i ∈ is, |y i| ≤ 1) :
    1 - jointSum is (fun i => (1-x i^2) + (1-y i^2)) ≤
      |1 + jointSum is (fun i => x i*y i)| := by
  let f (i : I) := x i*y i
  let s (i : I) : Rat := if 0 ≤ f i then 1 else -1
  obtain ⟨z,hz⟩ := jointSigns is f
  have hs : 1 ≤ |1 + jointSum is s| := by
    change _ ≤ |1 + jointSum is (fun i => if 0 ≤ f i then 1 else -1)|
    rw [hz]
    obtain ⟨n,hn⟩ : ∃ n, is.length = 2*n := ⟨is.length/2,by omega⟩
    rw [hn]
    push_cast
    rcases le_or_gt z (n : Int) with h | h
    · rcases eq_or_lt_of_le h with h | h
      · simp [h]
      · have h' : (z : Rat) + 1 ≤ n := by exact_mod_cast (show z+1 ≤ (n : Int) by omega)
        exact le_abs.mpr (Or.inr (by linarith))
    · have h' : (n : Rat) ≤ z := by exact_mod_cast h.le
      exact le_abs.mpr (Or.inl (by linarith))
  have herr : |jointSum is s - jointSum is f| ≤
      jointSum is (fun i => (1-x i^2) + (1-y i^2)) := by
    rw [← jointSum_sub]
    apply (jointSum_abs is _).trans
    apply jointSum_le
    intro i hi
    have x1 := hx i hi
    have y1 := hy i hi
    have hf : |f i| ≤ 1 := by
      rw [show f i = x i*y i by rfl,abs_mul]
      exact (mul_le_mul_of_nonneg_right x1 (abs_nonneg _)).trans (by simpa using y1)
    have heq : |s i-f i| = 1-|f i| := by
      unfold s
      split
      next h =>
        rw [abs_of_nonneg h, abs_of_nonneg]
        exact sub_nonneg.mpr (le_of_abs_le hf)
      next h =>
        rw [abs_of_neg (lt_of_not_ge h),abs_of_nonpos]
        · ring
        · have hh := neg_le_of_abs_le hf
          linarith
    rw [heq,show f i = x i*y i by rfl,abs_mul]
    have bx : (x i)^2 ≤ |x i| := by
      rw [← sq_abs]
      nlinarith only [mul_nonneg (abs_nonneg (x i)) (sub_nonneg.mpr x1)]
    have by' : (y i)^2 ≤ |y i| := by
      rw [← sq_abs]
      nlinarith only [mul_nonneg (abs_nonneg (y i)) (sub_nonneg.mpr y1)]
    nlinarith only [bx,by',mul_nonneg (sub_nonneg.mpr x1) (sub_nonneg.mpr y1)]
  have htri := abs_add_le (1 + jointSum is f) (jointSum is s - jointSum is f)
  rw [show 1 + jointSum is f + (jointSum is s - jointSum is f) = 1 + jointSum is s by ring] at htri
  linarith only [hs,htri,herr]

def jointParity (q : Nat) : Rat := if q % 2 = 0 then 1 else 0

def jointSquareLimit (q : Nat) : Rat := ((q : Rat)+3)/2-jointParity q/q

private theorem jointReplacement (is : List I) (x y : I → Rat) (k : Rat)
    (hq : 3 ≤ is.length) (hk : 1 ≤ k) (hlim : k ≤ jointSquareLimit is.length)
    (hx : ∀ i ∈ is, |x i| ≤ 1) (hy : ∀ i ∈ is, |y i| ≤ 1) :
    jointSum (jointPairs (none :: is.map some)) (fun (i,j) =>
      ((i.elim 1 x) * (j.elim 1 x) - (i.elim 1 y) * (j.elim 1 y))^2) +
      k * jointSum is (fun i => (x i^2-y i^2)^2)
      ≤ ((is.length : Rat)+1)^2-jointParity is.length := by
  let q : Rat := is.length
  let H := jointSum is (fun i => 1-x i^2)
  let J := jointSum is (fun i => 1-y i^2)
  let U := H+J
  let t := 1+jointSum is (fun i => x i*y i)
  let d := jointSum is (fun i => (x i^2-y i^2)^2)
  have hq3 : 3 ≤ q := by dsimp [q]; exact_mod_cast hq
  have hH : 0 ≤ H ∧ H ≤ q := by
    constructor
    · rw [← show jointSum is (fun _ => 0) = 0 by simp [jointSum_const]]
      exact jointSum_le is (fun i hi => (jointDeficit_bounds (hx i hi)).1)
    · rw [← show jointSum is (fun _ => 1) = q by simp [jointSum_const,q]]
      exact jointSum_le is (fun i hi => (jointDeficit_bounds (hx i hi)).2)
  have hJ : 0 ≤ J ∧ J ≤ q := by
    constructor
    · rw [← show jointSum is (fun _ => 0) = 0 by simp [jointSum_const]]
      exact jointSum_le is (fun i hi => (jointDeficit_bounds (hy i hi)).1)
    · rw [← show jointSum is (fun _ => 1) = q by simp [jointSum_const,q]]
      exact jointSum_le is (fun i hi => (jointDeficit_bounds (hy i hi)).2)
  have hd : d ≤ U := by
    unfold U H J
    rw [← jointSum_add]
    apply jointSum_le
    intro i hi
    rw [show x i^2-y i^2 = -((1-x i^2)-(1-y i^2)) by ring,neg_sq]
    exact jointDeficit_diff (jointDeficit_bounds (hx i hi)) (jointDeficit_bounds (hy i hi))
  have hpx : jointSum (none :: is.map some) (fun i => (i.elim 1 x)^2) = q+1-H := by
    unfold H
    rw [jointSum_sub,jointSum_const]
    simp [jointSum,Function.comp_def,q]
  have hpy : jointSum (none :: is.map some) (fun i => (i.elim 1 y)^2) = q+1-J := by
    unfold J
    rw [jointSum_sub,jointSum_const]
    simp [jointSum,Function.comp_def,q]
  have he := jointPairs_difference (none :: is.map some) (fun i => i.elim 1 x) (fun i => i.elim 1 y)
  rw [hpx,hpy] at he
  have ht : jointSum (none :: is.map some) (fun i => i.elim 1 x * i.elim 1 y) = t := by
    simp [jointSum,t,Function.comp_def]
  have hd' : jointSum (none :: is.map some) (fun i => ((i.elim 1 x)^2-(i.elim 1 y)^2)^2) = d := by
    simp [jointSum,d,Function.comp_def]
  rw [ht,hd'] at he
  change _ + k*d ≤ (q+1)^2-jointParity is.length
  have hgap : jointParity is.length ≤ t^2 + (q+1)*U - (H^2+J^2)/2 - (k-1/2)*d := by
    have hU : 0 ≤ U := add_nonneg hH.1 hJ.1
    have hcap : H^2+J^2 ≤ U * min q U := by
      have hmH : H ≤ min q U := le_min hH.2 (by dsimp [U]; linarith [hJ.1])
      have hmJ : J ≤ min q U := le_min hJ.2 (by dsimp [U]; linarith [hH.1])
      dsimp [U] at *
      nlinarith only [mul_le_mul_of_nonneg_left hmH hH.1,mul_le_mul_of_nonneg_left hmJ hJ.1]
    have ha := mul_le_mul_of_nonneg_left hd (show 0 ≤ k-1/2 by linarith)
    have hb := mul_le_mul_of_nonneg_left hlim hU
    have hlocal : jointParity is.length ≤
        t^2+U*((q-min q U)/2+jointParity is.length/q) := by
      unfold jointParity
      split
      next heven =>
        have hq4 : 4 ≤ q := by dsimp [q]; exact_mod_cast (show 4 ≤ is.length by omega)
        have hq0 : 0 < q := by linarith
        rcases le_or_gt q U with hu | hu
        · rw [min_eq_left hu,sub_self,zero_div,zero_add]
          have h1 : 1 ≤ U * (1/q) := by
            rw [mul_one_div,le_div_iff₀ hq0,one_mul]
            exact hu
          linarith only [sq_nonneg t,h1]
        · rw [min_eq_right hu.le]
          by_cases hU1 : 1 ≤ U
          · have hqinv : 1/q ≤ 1/2 := by
              rw [div_le_div_iff₀ hq0 (by norm_num : (0:Rat)<2)]
              linarith
            have hprod := mul_nonneg (sub_nonneg.mpr hu.le)
              (show 0 ≤ U/2-1/q by linarith)
            have hid : U*((q-U)/2+1/q)-1 = (q-U)*(U/2-1/q) := by
              field_simp
              ring
            linarith only [hprod,hid,sq_nonneg t]
          · have hs := jointSign_gap is x y heven hx hy
            rw [jointSum_add] at hs
            have hs' : 1-U ≤ |t| := by simpa [U,t,H,J] using hs
            have hsq : (1-U)^2 ≤ t^2 := by
              rw [← sq_abs t]
              exact pow_le_pow_left₀ (by linarith) hs' 2
            have hprod := mul_nonneg hU
              (show 0 ≤ q/2+U/2+1/q-2 by linarith only [hq4,hU,show 0 ≤ 1/q by positivity])
            nlinarith only [hsq,hprod]
      next _ =>
        rw [zero_div,add_zero]
        exact add_nonneg (sq_nonneg _) (mul_nonneg hU (by linarith [min_le_left q U]))
    unfold jointSquareLimit at hb
    change U * k ≤ U * ((q+3)/2-jointParity is.length/q) at hb
    nlinarith only [hlocal,hcap,ha,hb]
  dsimp [U] at hgap
  generalize jointPairs (none :: is.map some) = ps at he ⊢
  generalize jointSum ps (fun (i,j) =>
    ((i.elim 1 x) * (j.elim 1 x) - (i.elim 1 y) * (j.elim 1 y))^2) = P at he ⊢
  have heq : (q+1)^2-(P+k*d) =
      t^2+(q+1)*(H+J)-(H^2+J^2)/2-(k-1/2)*d := by
    linear_combination -he/2
  linarith only [hgap,heq]

private def jointPairTerm (p : Option I × Option I) : MomentTerm I :=
  ⟨1,[p.1,p.2].filterMap id⟩

private def jointOffTerms (is : List I) : List (MomentTerm I) :=
  (jointPairs (none :: is.map some)).map jointPairTerm

private theorem jointOffTerms_exact (p : Option I × Option I) (x : I → Rat) :
    (jointPairTerm p).exact x =
      p.1.elim 1 x * p.2.elim 1 x := by
  have one : decodeFloat 1 = some 1 := by
    change some (FloatLib.Numerics.Dyadic.mk false (2^52) (-52)).toRat = some 1
    rw [FloatLib.Numerics.Dyadic.toRat_mk_false]
    norm_num
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp [jointPairTerm,MomentTerm.exact,one,Option.elim]

private theorem jointOffEnergy {is : List I} {x : I → Rat} (hx : ∀ i ∈ is, |x i| ≤ 1) :
    jointSum (jointOffTerms is) (fun t => (t.exact x)^2) ≤
      (is.length : Rat)*((is.length : Rat)+1)/2 := by
  let js : List (Option I) := none :: is.map some
  have habs (i : Option I) (hi : i ∈ js) : |i.elim 1 x| ≤ 1 := by
    cases i with
    | none => simp [Option.elim]
    | some i =>
      have h : i ∈ is := by simpa [js] using hi
      exact hx i h
  have hc := jointPairs_inner js (fun _ => 1)
  simp only [one_pow,jointSum_const,mul_one] at hc
  have hlen : (js.length : Rat) = (is.length : Rat)+1 := by simp [js]
  rw [hlen] at hc
  calc
    _ = jointSum (jointPairs js) (fun p => (p.1.elim 1 x * p.2.elim 1 x)^2) := by
      simp [jointOffTerms,jointSum,js,Function.comp_def,jointOffTerms_exact]
    _ ≤ jointSum (jointPairs js) (fun _ => 1) := by
      apply jointSum_le
      intro p hp
      rw [← one_pow 2,← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (habs _ (jointPair_mem p hp).1) (abs_nonneg _)).trans
        (by simpa using habs _ (jointPair_mem p hp).2)
    _ = _ := by
      have h : ((is.length : Rat)+1)^2-((is.length : Rat)+1) =
          (is.length : Rat)*((is.length : Rat)+1) := by ring
      rw [jointSum_const,mul_one]
      linear_combination (hc+h)/2

private theorem jointSquare_exact (s : Float) (k : Rat) (hs : decodeFloat s = some k)
    (x : I → Rat) (i : I) :
    (⟨s,[i,i]⟩ : MomentTerm I).exact x = k*x i^2 := by
  simp [MomentTerm.exact,hs]
  ring

/-- The ordered fixed-size program contains the distinct pairs of (1,z),
    followed by one equally scaled square per field. -/
def certifyJointReplacement (d : MomentFieldDomain) (is : List (MomentFieldIndex d))
    (hq : 3 ≤ is.length) (hu : ∀ i ∈ is, momentFieldMagnitude d i = 1)
    (s : Float) (v : Rat) (hs : decodeFloat s = some v)
    (hv : 1 ≤ v^2) (hk : v^2 ≤ jointSquareLimit is.length) : CertifiedMomentBlock d := by
  let exact (xs : Array FloatArray) (i : MomentFieldIndex d) :=
    (decodeFloat (momentFieldCoordinate d xs i)).getD 0
  have row (xs : Array FloatArray) (hx : Domain.member d xs) (i) (hi : i ∈ is) :
      |exact xs i| ≤ 1 := by
    rw [← hu i hi]
    exact (momentRow_decode _ _ (hx.2 i.1) i.2).2
  let sq := is.map (fun i => (⟨s,[i,i]⟩ : MomentTerm _))
  refine certifyMomentTerms (jointOffTerms is ++ sq)
    ((is.length : Rat)*((is.length : Rat)+1)/2 + is.length*v^2)
    (((is.length : Rat)+1)^2-jointParity is.length) ?_ ?_
  · intro xs hx
    simp only [List.map_append,List.sum_append]
    apply add_le_add (jointOffEnergy (row xs hx))
    have h := jointSum_le is (f := fun i => (v * (exact xs i)^2)^2) (g := fun _ => v^2) (by
      intro i hi
      rw [mul_pow]
      have hsi := (jointDeficit_bounds (row xs hx i hi)).1
      have hsq : ((exact xs i)^2)^2 ≤ 1 := by
        have hh := pow_le_pow_left₀ (sq_nonneg (exact xs i)) (show (exact xs i)^2 ≤ 1 by linarith) 2
        simpa using hh
      simpa using mul_le_mul_of_nonneg_left hsq (sq_nonneg v))
    rw [jointSum_const] at h
    simpa [jointSum,sq,Function.comp_def,jointSquare_exact s v hs,exact] using h
  · intro xs ys hx hy
    have hp := jointReplacement is (exact xs) (exact ys) (v^2) hq hv hk (row xs hx) (row ys hy)
    have hoff : jointSum (jointOffTerms is) (fun c => (c.exact (exact xs)-c.exact (exact ys))^2) =
        jointSum (jointPairs (none :: is.map some)) (fun (i,j) =>
          ((i.elim 1 (exact xs))*(j.elim 1 (exact xs))-
            (i.elim 1 (exact ys))*(j.elim 1 (exact ys)))^2) := by
      simp [jointOffTerms,jointSum,Function.comp_def,jointOffTerms_exact]
    have hsq : jointSum sq (fun c => (c.exact (exact xs)-c.exact (exact ys))^2) =
        v^2 * jointSum is (fun i => ((exact xs i)^2-(exact ys i)^2)^2) := by
      rw [← jointSum_mul]
      simp only [jointSum,sq,List.map_map,Function.comp_def,jointSquare_exact s v hs]
      congr 1
      apply List.map_congr_left
      intros
      ring
    change jointSum (jointOffTerms is ++ sq) _ ≤ _
    rw [show ∀ f, jointSum (jointOffTerms is ++ sq) f =
      jointSum (jointOffTerms is) f + jointSum sq f by intro f; simp [jointSum]]
    rw [hoff,hsq]
    exact hp

/-- Local slack for a pair of normalized field energies, independently of
    the field widths or the weights of the surrounding workload. -/
theorem momentPairDeficit (u v : Rat) :
    1-u*v = ((1-u)^2+(1-v)^2+(u-v)^2)/2 + u*(1-u)+v*(1-v) := by
  ring

theorem momentWeightedDeficits (u v a b c : Rat)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a+b)*(1-u)^2 + c*((1-u)^2+(1-v)^2+(u-v)^2)/2 ≤
      a*(1-u)+b*(1-u^2)+c*(1-u*v) := by
  have h₁ : 1-u = (1-u)^2+u*(1-u) := by ring
  have h₂ : 1-u^2 = (1-u)^2+2*u*(1-u) := by ring
  have h := momentPairDeficit u v
  have un := mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
  have vn := mul_nonneg hv.1 (sub_nonneg.mpr hv.2)
  calc
    _ ≤ (a+b)*(1-u)^2+c*((1-u)^2+(1-v)^2+(u-v)^2)/2 +
        a*(u*(1-u))+b*(2*(u*(1-u)))+c*(u*(1-u))+c*(v*(1-v)) := by
      linarith only [mul_nonneg ha un,mul_nonneg hb (mul_nonneg (by norm_num : (0:Rat)≤2) un),
        mul_nonneg hc un,mul_nonneg hc vn]
    _ = _ := by nth_rw 2 [h₁]; rw [h₂,h]; ring

private theorem jointPairEndpoints (is : List I) (f : I → Rat) :
    jointSum (jointPairs is) (fun (i,j) => f i+f j) = ((is.length : Rat)-1)*jointSum is f := by
  induction is with
  | nil => simp [jointPairs,jointSum]
  | cons i is ih =>
    have hc : jointSum (jointPairs (i :: is)) (fun (i,j) => f i+f j) =
        (is.length : Rat)*f i + jointSum is f +
          jointSum (jointPairs is) (fun (i,j) => f i+f j) := by
      have h := jointSum_add is (fun _ => f i) f
      rw [jointSum_const] at h
      simp only [jointSum,jointPairs,List.map_append,List.sum_append,List.map_map,Function.comp_def] at h ⊢
      rw [h]
    rw [hc,ih]
    simp only [jointSum,List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons]
    ring

def jointAddRadiusSq (q : Nat) : Rat := ((q : Rat)+1)*((q : Rat)+2)/2

private theorem jointAddSlack (is : List I) (u : I → Rat) (hu : ∀ i ∈ is, 0 ≤ u i ∧ u i ≤ 1) :
    1 + jointSum is u + jointSum (jointPairs is) (fun (i,j) => u i*u j) +
      jointSum is (fun i => u i^2) +
      ((is.length : Rat)+3/2)*jointSum is (fun i => (1-u i)^2) -
      jointSum is (fun i => 1-u i)^2/2 ≤ jointAddRadiusSq is.length := by
  let h (i : I) := 1-u i
  have one : 2 * jointSum is (fun i => h i^2) ≤
      jointSum is (fun i => 1-u i + (1-u i^2)) := by
    rw [← jointSum_mul]
    exact jointSum_le is (fun i hi => by
      have hw := momentWeightedDeficits (u i) (u i) 1 1 0 (hu i hi) (hu i hi)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num at hw
      exact hw)
  have pair := jointSum_le (jointPairs is)
    (f := fun (i,j) => h i^2+h j^2-h i*h j)
    (g := fun (i,j) => 1-u i*u j) (by
      rintro ⟨i,j⟩ hp
      obtain ⟨hi,hj⟩ := jointPair_mem (i,j) hp
      have hw := momentWeightedDeficits (u i) (u j) 0 0 1 (hu i hi) (hu j hj)
        (by norm_num) (by norm_num) (by norm_num)
      dsimp [h]
      linarith only [hw,show ((1-u i)^2+(1-u j)^2+(u i-u j)^2)/2 =
        (1-u i)^2+(1-u j)^2-(1-u i)*(1-u j) by ring])
  simp only [jointSum_add,jointSum_sub,jointSum_const,mul_one] at one
  change jointSum (jointPairs is) (fun p => (h p.1^2+h p.2^2)-h p.1*h p.2) ≤
    jointSum (jointPairs is) (fun p => 1-u p.1*u p.2) at pair
  rw [jointSum_sub, jointPairEndpoints is (fun i => h i^2),jointSum_sub,jointSum_const,mul_one] at pair
  have hcross := jointPairs_inner is h
  change 2*jointSum (jointPairs is) (fun p => h p.1*h p.2) = _ at hcross
  have hcount := jointPairs_inner is (fun _ => (1 : Rat))
  simp only [one_pow,jointSum_const,mul_one] at hcount
  unfold jointAddRadiusSq
  change 1+jointSum is u+jointSum (jointPairs is) (fun p => u p.1*u p.2)+
    jointSum is (fun i => u i^2)+((is.length : Rat)+3/2)*jointSum is (fun i => h i^2) -
    jointSum is h^2/2 ≤ _
  linear_combination one + pair + hcross/2 + hcount/2

def jointMassScale (q a : Rat) : Rat := 1+q*(q+1)*a

def jointContrastScale (q b : Rat) : Rat := 1+q*b

private theorem jointBasisNorm (is : List I) (S : I → Rat) (M a b : Rat)
    (hq : 0 < is.length) :
    let q : Rat := is.length
    let T := jointSum is S
    let L := T-q*M
    let A := jointMassScale q a
    let B := jointContrastScale q b
    let W := jointSum is (fun i => S i^2)
    (M-q*a*L)^2 + jointSum is (fun i => (S i+a*L+b*(q*S i-T))^2) -
      (M^2+W) = (A^2-1)/(q*(q+1))*L^2+(B^2-1)*(W-T^2/q) := by
  dsimp only
  let q : Rat := is.length
  let T := jointSum is S
  let L := T-q*M
  let B := jointContrastScale q b
  let r := a*L-b*T
  let W := jointSum is (fun i => S i^2)
  have hqr : (0 : Rat) < q := by dsimp [q]; exact_mod_cast hq
  have he := jointSum_congr is
    (f := fun i => (S i+a*L+b*(q*S i-T))^2)
    (g := fun i => B^2*S i^2+(2*B*r)*S i+r^2) (by intros; dsimp [r,B,jointContrastScale]; ring)
  simp only [jointSum_add,jointSum_mul,jointSum_const] at he
  change _ = B^2*W+(2*B*r)*T+q*r^2 at he
  rw [he]
  change (M-q*a*L)^2+(B^2*W+2*B*r*T+q*r^2)-(M^2+W) =
    (jointMassScale q a^2-1)/(q*(q+1))*L^2+(B^2-1)*(W-T^2/q)
  dsimp [r,L,B,jointMassScale,jointContrastScale]
  field_simp [ne_of_gt hqr,show q+1 ≠ 0 by linarith]
  ring

/-- The two public eigenvalues are checked over rationals; the proof uses
    only the expansion of the total square and the contrast square. -/
private theorem jointAddBound (is : List I) (x : I → Rat) (a b : Rat)
    (hq : 0 < is.length)
    (ha : jointMassScale is.length a ^ 2 ≤ 1+((is.length : Rat)+1)*((is.length : Rat)+3)/2)
    (hb : jointContrastScale is.length b ^ 2 ≤ (is.length : Rat)+5/2)
    (hx : ∀ i ∈ is, |x i| ≤ 1) :
    let q : Rat := is.length
    let u (i : I) := x i^2
    let T := jointSum is u
    let L := T-q
    jointSum (jointOffTerms is) (fun t => (t.exact x)^2) +
      ((1-q*a*L)^2 + jointSum is (fun i => (u i+a*L+b*(q*u i-T))^2)) ≤
        jointAddRadiusSq is.length := by
  dsimp only
  let q : Rat := is.length
  let u (i : I) := x i^2
  let T := jointSum is u
  let L := T-q
  let W := jointSum is (fun i => u i^2)
  let H := jointSum is (fun i => 1-u i)
  let Z := jointSum is (fun i => (1-u i)^2)
  have hqr : (0 : Rat) < q := by dsimp [q]; exact_mod_cast hq
  have hu (i) (hi : i ∈ is) : 0 ≤ u i ∧ u i ≤ 1 :=
    ⟨sq_nonneg _,by linarith only [(jointDeficit_bounds (hx i hi)).1]⟩
  have hslack := jointAddSlack is u hu
  have hz : Z = q-2*T+W := by
    have h := jointSum_congr is (f := fun i => (1-u i)^2)
      (g := fun i => 1-2*u i+u i^2) (by intros; ring)
    simpa only [Z,T,W,q,jointSum_add,jointSum_sub,jointSum_const,jointSum_mul,mul_one] using h
  have hc : 0 ≤ W-T^2/q := by
    have h := jointSum_congr is (f := fun i => (u i-T/q)^2)
      (g := fun i => u i^2+(-2*(T/q))*u i+(T/q)^2) (by intros; ring)
    simp only [jointSum_add,jointSum_mul,jointSum_const] at h
    have hr : W+(-2*(T/q))*T+q*(T/q)^2 = W-T^2/q := by
      field_simp [ne_of_gt hqr]
      ring
    rw [hr] at h
    rw [← h,← show jointSum is (fun _ => 0) = 0 by simp [jointSum_const]]
    exact jointSum_le is (fun _ _ => sq_nonneg _)
  have hA : (jointMassScale q a ^ 2-1)/(q*(q+1)) ≤ (q+3)/(2*q) := by
    have hp : 0 < q*(q+1) := by positivity
    rw [div_le_iff₀ hp]
    rw [show (q+3)/(2*q)*(q*(q+1)) = (q+1)*(q+3)/2 by
      field_simp [ne_of_gt hqr]]
    linarith only [ha]
  have hB : jointContrastScale q b ^ 2-1 ≤ q+3/2 := by
    linarith only [hb]
  have he := jointBasisNorm is u 1 a b hq
  dsimp only at he
  rw [mul_one] at he
  change (1-q*a*L)^2+(jointSum is (fun i => (u i+a*L+b*(q*u i-T))^2))-(1^2+W) =
    _ at he
  have hinc : (q+3)/(2*q)*L^2+(q+3/2)*(W-T^2/q) = (q+3/2)*Z-H^2/2 := by
    rw [hz]
    unfold L H
    rw [jointSum_sub,jointSum_const,mul_one]
    field_simp [ne_of_gt hqr]
    ring
  have hoff : jointSum (jointOffTerms is) (fun t => (t.exact x)^2) =
      T+jointSum (jointPairs is) (fun (i,j) => u i*u j) := by
    simp [jointOffTerms,jointPairs,jointSum,Function.comp_def,jointOffTerms_exact,
      jointPairs_some,T,u,Option.elim,mul_pow]
  rw [hoff]
  linarith only [hslack,he,hinc,mul_le_mul_of_nonneg_right hA (sq_nonneg L),
    mul_le_mul_of_nonneg_right hB hc]

def jointLogicalTerms (is : List I) (mass : Bool) : List (MomentCoordinate I) :=
  (jointOffTerms is ++ (if mass then [(⟨1,[]⟩ : MomentTerm I)] else []) ++
    is.map (fun i => (⟨1,[i,i]⟩ : MomentTerm I))).map .term

private def exactMomentCoefficient? (q : Rat) : Option {f : Float // decodeFloat f = some q} :=
  let f := momentDecodeRat q
  if h : decodeFloat f = some q then some ⟨f,h⟩ else none

private theorem jointReplacementFromRadius (ts : List (MomentCoordinate I)) (x y : I → Rat)
    (C : Rat) (hx : jointSum ts (fun t => (t.exact x)^2) ≤ C)
    (hy : jointSum ts (fun t => (t.exact y)^2) ≤ C) :
    jointSum ts (fun t => (t.exact x-t.exact y)^2) ≤ 4*C := by
  have h := jointSum_le ts (f := fun t => (t.exact x-t.exact y)^2)
    (g := fun t => 2*(t.exact x)^2+2*(t.exact y)^2) (by
      intro t _
      nlinarith only [sq_nonneg (t.exact x+t.exact y)])
  rw [jointSum_add,jointSum_mul,jointSum_mul] at h
  linarith only [h,hx,hy]

/-- Same-width add/remove precision. Coefficients used by the scalar
    program must decode to the proved rational values before lowering. -/
def certifyJointDeficit? (d : MomentFieldDomain) (is : List (MomentFieldIndex d))
    (hq : 0 < is.length) (hu : ∀ i ∈ is, momentFieldMagnitude d i = 1)
    (a b : Rat) : Option (CertifiedMomentBlock d) := do
  let q : Rat := is.length
  if h : 0 ≤ a ∧ 0 ≤ b ∧
      jointMassScale q a ^ 2 ≤ 1+(q+1)*(q+3)/2 ∧ jointContrastScale q b ^ 2 ≤ q+5/2 then
    let m ← exactMomentCoefficient? (1+q^2*a)
    let g ← exactMomentCoefficient? (-q*a)
    let k ← exactMomentCoefficient? (jointContrastScale q b)
    let l ← exactMomentCoefficient? (a-b)
    let ms : MomentCoordinate _ := .sum (⟨m.val,[]⟩ :: is.map (fun j => ⟨g.val,[j,j]⟩))
    let sq (i : MomentFieldIndex d) : MomentCoordinate _ :=
      .sum (⟨g.val,[]⟩ :: ⟨k.val,[i,i]⟩ :: is.map (fun j => ⟨l.val,[j,j]⟩))
    let ts := (jointOffTerms is).map MomentCoordinate.term ++ ms :: is.map sq
    have energy (xs : Array FloatArray) (hx : Domain.member d xs) :
        jointSum ts (fun t => (t.exact (fun i =>
          (decodeFloat (momentFieldCoordinate d xs i)).getD 0))^2) ≤ jointAddRadiusSq is.length := by
      let x (i : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d xs i)).getD 0
      let u (i : MomentFieldIndex d) := x i^2
      let T := jointSum is u
      let L := T-q
      have row (i) (hi : i ∈ is) : |x i| ≤ 1 := by
        rw [← hu i hi]
        exact (momentRow_decode _ _ (hx.2 i.1) i.2).2
      have total (s : Float) (v : Rat) (hs : decodeFloat s = some v) :
          jointSum is (fun i => (⟨s,[i,i]⟩ : MomentTerm _).exact x) = v*T := by
        simp only [jointSquare_exact s v hs,jointSum_mul,T,u]
      have hm : ms.exact x = 1-q*a*L := by
        rw [MomentCoordinate.sum_exact]
        simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
        change (⟨m.val,[]⟩ : MomentTerm _).exact x +
          jointSum is (fun i => (⟨g.val,[i,i]⟩ : MomentTerm _).exact x) = _
        rw [total g.val _ g.property]
        simp [MomentTerm.exact,m.property,L]
        ring
      have hs (i) : (sq i).exact x = u i+a*L+b*(q*u i-T) := by
        rw [MomentCoordinate.sum_exact]
        simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
        change (⟨g.val,[]⟩ : MomentTerm _).exact x +
          ((⟨k.val,[i,i]⟩ : MomentTerm _).exact x +
            jointSum is (fun j => (⟨l.val,[j,j]⟩ : MomentTerm _).exact x)) = _
        rw [total l.val _ l.property,jointSquare_exact k.val _ k.property]
        simp [MomentTerm.exact,g.property,L,jointContrastScale,u]
        ring
      have he := jointAddBound is x a b hq h.2.2.1 h.2.2.2 row
      change jointSum ts (fun t => (t.exact x)^2) ≤ _
      simpa [jointSum,ts,Function.comp_def,MomentCoordinate.exact,hm,hs,u,T,L] using he
    return ⟨ts,jointAddRadiusSq is.length,4*jointAddRadiusSq is.length,energy,
      (fun xs ys hx hy => jointReplacementFromRadius ts _ _ _ (energy xs hx) (energy ys hy)),
      MomentProgram.scalar ts⟩
  else none

/-- Public square-root proposal rounded down and checked on the rational
    binary64 value. A predecessor suffices for ordinary binary64 roots. -/
private def jointSqrt? (limit : Rat) : Option Float := do
  let s := (momentDecodeRat limit).sqrt
  let v ← decodeFloat s
  if v ≤ 0 then none else
    if v^2 ≤ limit then some s else some (Float.ofBits (s.toBits-1))

def planJointReplacement? (d : MomentFieldDomain) (is : List (MomentFieldIndex d))
    (hu : ∀ i ∈ is, momentFieldMagnitude d i = 1) :
    Option (CertifiedMomentBlock d × Rat) := do
  let limit := jointSquareLimit is.length
  let s ← jointSqrt? limit
  if h : 3 ≤ is.length then
    match hs : decodeFloat s with
    | some v =>
      if hv : 1 ≤ v ∧ v^2 ≤ limit then
        have hv' : 1 ≤ v^2 := by
          have hp := mul_nonneg (sub_nonneg.mpr hv.1) (show 0 ≤ v+1 by linarith [hv.1])
          nlinarith only [hp]
        some (certifyJointReplacement d is h hu s v hs hv' hv.2, v)
      else none
    | none => none
  else none

/-- Round down to a public dyadic grid, leaving room to assemble the
    polynomial coefficients exactly when converted to binary64. -/
def planJointDeficit? (d : MomentFieldDomain) (is : List (MomentFieldIndex d))
    (hu : ∀ i ∈ is, momentFieldMagnitude d i = 1) :
    Option (CertifiedMomentBlock d × Rat × Rat) := do
  if h : 0 < is.length then
    let q : Rat := is.length
    let A ← decodeFloat (← jointSqrt? (1+(q+1)*(q+3)/2))
    let B ← decodeFloat (← jointSqrt? (q+5/2))
    let grid : Rat := 2^24
    let a : Rat := (Int.floor ((A-1)/(q*(q+1))*grid) : Rat)/grid
    let b : Rat := (Int.floor ((B-1)/q*grid) : Rat)/grid
    return (← certifyJointDeficit? d is h hu a b,a,b)
  else none

end OpenDP
