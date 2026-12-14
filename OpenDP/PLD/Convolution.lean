module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Size

@[expose] public section

namespace OpenDP.PLD

/-- Divide and conquer avoids repeatedly copying a growing big integer.
    The fuel is logarithmic in the input length; the fallback is total. -/
def pack (width : Nat) : Nat → List Nat → Nat
  | 0, xs => Nat.ofDigits (2^width) xs
  | fuel+1, xs =>
    if xs.length ≤ 1 then Nat.ofDigits (2^width) xs
    else
      let k := xs.length/2
      pack width fuel (xs.take k) +
        (pack width fuel (xs.drop k) <<< (width*k))

theorem pack_eq (width fuel : Nat) (xs : List Nat) :
    pack width fuel xs = Nat.ofDigits (2^width) xs := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    simp only [pack]
    split
    · rfl
    · rw [ih,ih,Nat.shiftLeft_eq_mul_pow,pow_mul]
      have h := @Nat.ofDigits_append (2^width) (xs.take (xs.length/2))
        (xs.drop (xs.length/2))
      rw [List.take_append_drop,List.length_take,
        min_eq_left (Nat.div_le_self _ _)] at h
      rw [h]
      ac_rfl

/-- Split a product into two blocks using a power-of-two divisor.
    Unlike successive single-digit division, no full-size operand is
    traversed once per coefficient. -/
def unpack (width : Nat) : Nat → Nat → Nat → List Nat
  | 0, n, x => Nat.digitsAppend (2^width) n x
  | fuel+1, n, x =>
    if n ≤ 1 then Nat.digitsAppend (2^width) n x
    else
      let k := n/2
      let s := width*k
      unpack width fuel k (x % (1 <<< s)) ++
        unpack width fuel (n-k) (x >>> s)

private theorem base_pos (width : Nat) : 0 < 2^width := Nat.pow_pos (by decide)

theorem unpack_ofDigits (width fuel : Nat) (xs : List Nat)
    (hw : 0 < width) (hx : ∀ x ∈ xs, x < 2^width) :
    unpack width fuel xs.length (Nat.ofDigits (2^width) xs) = xs := by
  have hb : 1 < 2^width := by
    cases width with
    | zero => omega
    | succ w => rw [pow_succ]; have := base_pos w; omega
  have fallback (ys : List Nat) (hy : ∀ y ∈ ys, y < 2^width) :
      Nat.digitsAppend (2^width) ys.length (Nat.ofDigits (2^width) ys) = ys :=
    (Nat.setInvOn_digitsAppend_ofDigits hb ys.length).1 ⟨rfl,hy⟩
  induction fuel generalizing xs with
  | zero => exact fallback xs hx
  | succ fuel ih =>
    simp only [unpack]
    split
    · exact fallback xs hx
    · let k := xs.length/2
      have hk : k ≤ xs.length := Nat.div_le_self _ _
      have ht : (xs.take k).length = k := by simp [List.length_take,min_eq_left hk]
      have hd : (xs.drop k).length = xs.length-k := by simp
      change unpack width fuel k (Nat.ofDigits (2^width) xs % (1 <<< (width*k))) ++
        unpack width fuel (xs.length-k) (Nat.ofDigits (2^width) xs >>> (width*k)) = xs
      have hleft := ih (xs.take k) (fun x h => hx x (List.mem_of_mem_take h))
      have hright := ih (xs.drop k) (fun x h => hx x (List.mem_of_mem_drop h))
      rw [ht] at hleft
      rw [hd] at hright
      rw [Nat.shiftLeft_eq_mul_pow,one_mul,Nat.shiftRight_eq_div_pow,pow_mul,
        Nat.ofDigits_mod_pow_eq_ofDigits_take k (base_pos width) xs hx,
        Nat.ofDigits_div_pow_eq_ofDigits_drop k (base_pos width) xs hx,
        hleft,hright,List.take_append_drop]

/-- Reference coefficient addition, padding the shorter input by zero. -/
def addCoeffs : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y)::addCoeffs xs ys

theorem addCoeffs_eval (b : Nat) (xs ys : List Nat) :
    Nat.ofDigits b (addCoeffs xs ys) = Nat.ofDigits b xs + Nat.ofDigits b ys := by
  induction xs generalizing ys with
  | nil => simp [addCoeffs]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addCoeffs]
    | cons y ys => simp only [addCoeffs,Nat.ofDigits_cons,ih]; ring

theorem addCoeffs_length (xs ys : List Nat) :
    (addCoeffs xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [addCoeffs]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addCoeffs]
    | cons y ys => simp only [addCoeffs,List.length_cons,ih]; omega

private theorem scale_eval (b a : Nat) (xs : List Nat) :
    Nat.ofDigits b (xs.map (a*·)) = a*Nat.ofDigits b xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,Nat.ofDigits_cons,ih]; ring

/-- Mathematical reference convolution. One trailing zero is intentional:
    the result always has length equal to the sum of the input lengths. -/
def directConvolve : List Nat → List Nat → List Nat
  | [], ys => List.replicate ys.length 0
  | x::xs, ys => addCoeffs (ys.map (x*·)) (0::directConvolve xs ys)

theorem directConvolve_eval (b : Nat) (xs ys : List Nat) :
    Nat.ofDigits b (directConvolve xs ys) = Nat.ofDigits b xs*Nat.ofDigits b ys := by
  induction xs with
  | nil => simp [directConvolve]
  | cons x xs ih =>
    simp only [directConvolve,addCoeffs_eval,scale_eval,Nat.ofDigits_cons,zero_add,ih]
    ring

theorem directConvolve_length (xs ys : List Nat) :
    (directConvolve xs ys).length = xs.length+ys.length := by
  induction xs with
  | nil => simp [directConvolve]
  | cons x xs ih =>
    simp only [directConvolve,addCoeffs_length,List.length_map,List.length_cons,ih]
    omega

theorem directConvolve_sum (xs ys : List Nat) :
    (directConvolve xs ys).sum = xs.sum*ys.sum := by
  simpa only [Nat.ofDigits_one] using directConvolve_eval 1 xs ys

private theorem coeff_le_sum (xs : List Nat) (x : Nat) (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons,List.sum_cons] at hx ⊢
    rcases hx with rfl | h
    · omega
    · have := ih h
      omega

/-- Exact nonnegative integer convolution via one big integer multiplication.
    Choose the digit width from the product of the total masses, so no
    coefficient can carry into its neighbor. Balanced packing and unpacking
    require only logarithmically many levels of big integer operations. -/
def convolve (xs ys : List Nat) : List Nat :=
  let n := xs.length+ys.length
  let width := max 1 (Nat.size (xs.sum*ys.sum))
  let depth := Nat.size n
  unpack width depth n (pack width depth xs * pack width depth ys)

theorem convolve_eq (xs ys : List Nat) : convolve xs ys = directConvolve xs ys := by
  unfold convolve
  dsimp only
  rw [pack_eq,pack_eq,← directConvolve_eval,← directConvolve_length]
  apply unpack_ofDigits
  · omega
  · intro x hx
    have h := coeff_le_sum (directConvolve xs ys) x hx
    rw [directConvolve_sum] at h
    exact h.trans_lt (Nat.size_le.mp (le_max_right _ _))

end OpenDP.PLD
