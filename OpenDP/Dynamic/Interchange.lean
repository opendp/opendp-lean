module

public import OpenDP.Dynamic.Core
import FloatLib.Floats.Formats.IEEE754.Native.Model.Representation

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

open FloatLib.Floats.Formats.BinaryInterchange

@[export odp_lean_value_nat]
def ffiNat (n : UInt64) : Value := .mk .nat n.toNat

/-- Signed 64-bit interchange is two's-complement in a UInt64 word.
    The internal carrier remains an unbounded mathematical Int. -/
def intOfBits (bits : UInt64) : Int :=
  bits.toInt64.toInt

/-- Public flags: bit 0 denotes a lower bound, bit 1 an upper bound. -/
def publicBounds [LE A] [DecidableRel ((· ≤ ·) : A → A → Prop)]
    (flags : Nat) (lo hi : A) : Option (Bounds A) :=
  if flags % 4 = 3 ∧ ¬ lo ≤ hi then none
  else some ⟨if flags % 2 = 1 then some lo else none,
             if flags / 2 % 2 = 1 then some hi else none⟩

def publicUnsignedDomain (width : UInt8) (flags : Nat) (lo hi : UInt64) :
    Option (IntDomain Nat) := do
  if width != 0 && !supportedSignedWidth width then none else
  let b ← publicBounds flags lo.toNat hi.toNat
  let d : IntDomain Nat := {carrierBounds := if width == 0 then {} else unsignedCarrierBounds width.toNat}
  if (match b.lower with | none => true | some x => acceptsInt d x) &&
      (match b.upper with | none => true | some x => acceptsInt d x) then
    some {d with bounds := b}
  else none

@[export odp_lean_domain_nat]
def ffiDomainNat (width flags : UInt8) (lo hi : UInt64) : Option PackedDomain := do
  if flags.toNat ≥ 4 then none else
  let d ← publicUnsignedDomain width flags.toNat lo hi
  return ⟨.nat,d⟩

def publicSignedDomain (width : UInt8) (flags : Nat) (lo hi : UInt64) :
    Option (IntDomain Int) := do
  if !supportedSignedWidth width then none else
  let b ← publicBounds flags (intOfBits lo) (intOfBits hi)
  let d : IntDomain Int := {carrierBounds := signedCarrierBounds width.toNat}
  if (match b.lower with | none => true | some x => acceptsInt d x) &&
      (match b.upper with | none => true | some x => acceptsInt d x) then
    some {d with bounds := b}
  else none

@[export odp_lean_domain_int]
def ffiDomainInt (width flags : UInt8) (lo hi : UInt64) : Option PackedDomain := do
  if flags.toNat ≥ 4 then none else
  let d ← publicSignedDomain width flags.toNat lo hi
  return ⟨.int,d⟩

/-- Exact-rational intermediate space for noise addition. -/
@[export odp_lean_domain_rat]
def ffiDomainRat (_ : Unit) : PackedDomain := ⟨.rat,{}⟩

@[export odp_lean_value_rat_from_f64_bits]
def ffiRatFromF64Bits (bits : UInt64) : Option Value := do
  let q ← Model.toRat? (Numerics.ofFloat (Float.ofBits bits))
  return (.mk .rat q)

@[export odp_lean_domain_bool]
def ffiDomainBool (_ : Unit) : PackedDomain := ⟨.bool,.all⟩

@[export odp_lean_domain_float]
def ffiDomainFloat (flags nan : UInt8) (lo hi : UInt64) : Option PackedDomain := do
  if flags.toNat ≥ 4 || nan > 1 then none else
  let l := Float.ofBits lo
  let u := Float.ofBits hi
  if (flags.toNat % 2 = 1 && l.isNaN) || (flags.toNat / 2 % 2 = 1 && u.isNaN) then none else
  let b ← publicBounds flags.toNat l u
  return ⟨.float,⟨b,nan == 1⟩⟩

def publicFloat32Domain (flags nan : UInt8) (lo hi : UInt64) :
    Option (FloatDomain Float32) := do
  if nan > 1 || lo > 0xffffffff || hi > 0xffffffff then none else
  let l := Float32.ofBits lo.toUInt32
  let u := Float32.ofBits hi.toUInt32
  if (flags.toNat % 2 = 1 && l.isNaN) || (flags.toNat / 2 % 2 = 1 && u.isNaN) then none else
  let b ← publicBounds flags.toNat l u
  return ⟨b,nan == 1⟩

@[export odp_lean_domain_float32]
def ffiDomainFloat32 (flags nan : UInt8) (lo hi : UInt64) : Option PackedDomain := do
  if flags.toNat ≥ 4 then none else
  let d ← publicFloat32Domain flags nan lo hi
  return ⟨.float32,d⟩

/-- Vector construction reuses the already validated element descriptor. -/
@[export odp_lean_domain_vector]
def ffiDomainVector (element : PackedDomain) (hasSize : UInt8) (size : UInt64) :
    Option PackedDomain := do
  if hasSize > 1 then none else
  let n := if hasSize == 1 then some size.toNat else none
  match element with
  | ⟨.nat,d⟩ => some ⟨.natList,⟨d,n⟩⟩
  | ⟨.int,d⟩ => some ⟨.intList,⟨d,n⟩⟩
  | ⟨.float,d⟩ => some ⟨.f64Array,⟨d,n⟩⟩
  | ⟨.float32,d⟩ => some ⟨.f32List,⟨d,n⟩⟩
  | _ => none

/-- Construct a map descriptor from an integer key and an atomic numerical value domain. -/
@[export odp_lean_domain_map]
def ffiDomainMap (key value : PackedDomain) : Option PackedDomain :=
  match key,value with
  | ⟨.nat,a⟩,⟨.nat,b⟩ => some ⟨.natNatMap,⟨a,b⟩⟩
  | ⟨.nat,a⟩,⟨.int,b⟩ => some ⟨.natIntMap,⟨a,b⟩⟩
  | ⟨.int,a⟩,⟨.nat,b⟩ => some ⟨.intNatMap,⟨a,b⟩⟩
  | ⟨.int,a⟩,⟨.int,b⟩ => some ⟨.intIntMap,⟨a,b⟩⟩
  | ⟨.nat,a⟩,⟨.float,b⟩ => some ⟨.natFloatMap,⟨a,b⟩⟩
  | ⟨.nat,a⟩,⟨.float32,b⟩ => some ⟨.natFloat32Map,⟨a,b⟩⟩
  | ⟨.int,a⟩,⟨.float,b⟩ => some ⟨.intFloatMap,⟨a,b⟩⟩
  | ⟨.int,a⟩,⟨.float32,b⟩ => some ⟨.intFloat32Map,⟨a,b⟩⟩
  | _,_ => none

/-- Return the original descriptors, not a lossy summary of either atom. -/
@[export odp_lean_domain_map_key]
def ffiDomainMapKey (s : PackedDomain) : Option PackedDomain :=
  match s with
  | ⟨.natNatMap,d⟩ => some ⟨.nat,d.keyDomain⟩
  | ⟨.natIntMap,d⟩ => some ⟨.nat,d.keyDomain⟩
  | ⟨.intNatMap,d⟩ => some ⟨.int,d.keyDomain⟩
  | ⟨.intIntMap,d⟩ => some ⟨.int,d.keyDomain⟩
  | ⟨.natFloatMap,d⟩ => some ⟨.nat,d.keyDomain⟩
  | ⟨.natFloat32Map,d⟩ => some ⟨.nat,d.keyDomain⟩
  | ⟨.intFloatMap,d⟩ => some ⟨.int,d.keyDomain⟩
  | ⟨.intFloat32Map,d⟩ => some ⟨.int,d.keyDomain⟩
  | _ => none

@[export odp_lean_domain_map_value]
def ffiDomainMapValue (s : PackedDomain) : Option PackedDomain :=
  match s with
  | ⟨.natNatMap,d⟩ => some ⟨.nat,d.valueDomain⟩
  | ⟨.natIntMap,d⟩ => some ⟨.int,d.valueDomain⟩
  | ⟨.intNatMap,d⟩ => some ⟨.nat,d.valueDomain⟩
  | ⟨.intIntMap,d⟩ => some ⟨.int,d.valueDomain⟩
  | ⟨.natFloatMap,d⟩ => some ⟨.float,d.valueDomain⟩
  | ⟨.natFloat32Map,d⟩ => some ⟨.float32,d.valueDomain⟩
  | ⟨.intFloatMap,d⟩ => some ⟨.float,d.valueDomain⟩
  | ⟨.intFloat32Map,d⟩ => some ⟨.float32,d.valueDomain⟩
  | _ => none

/-- Typed lists reuse the pair representation and preserve the element
    type even when empty. The exemplar supplies only its pair code. -/
@[export odp_lean_value_map_empty]
def ffiMapEmpty : Value → Option Value
  | .mk (.pair k v) _ => some (.mk (.map k v) [])
  | _ => none

@[export odp_lean_value_map_cons]
def ffiMapCons (v xs : Value) : Option Value := do
  match xs with
  | .mk (.map k c) ys =>
    let y ← v.as (.pair k c)
    return .mk (.map k c) (y::ys)
  | _ => none

/-- Convert once to an indexed dynamic list instead of repeatedly
    traversing a linked list through the foreign interface. -/
@[export odp_lean_value_map_to_list]
def ffiMapToList : Value → Option Value
  | .mk (.map k v) xs => some (.list (xs.map (Value.mk (.pair k v))).toArray)
  | _ => none

@[export odp_lean_value_partition]
def ffiValuePartition (n x y : Value) : Option Value := do
  let count ← n.as .nat
  match x with
  | .mk q a =>
    let b ← y.as q
    return .mk (.partition q) (count,a,b)
  | _ => none

/-- Partition packing and projection retain the same three typed coordinates. -/
theorem ffiValuePartition_roundtrip (q : Code) (n : Nat) (a b : q.denote) :
    ffiValuePartition (.mk .nat n) (.mk q a) (.mk q b) =
      some (.mk (.partition q) (n,a,b)) := by
  simp [ffiValuePartition, Value.as]

@[export odp_lean_value_float32_bits]
def ffiFloat32Bits (bits : UInt64) : Option Value :=
  if bits > 0xffffffff then none else some (.mk .float32 (Float32.ofBits bits.toUInt32))

@[export odp_lean_value_as_float32_bits]
def ffiAsFloat32Bits (v : Value) : Option UInt64 := do
  return (← v.as .float32).toBits.toUInt64

@[export odp_lean_value_f32_array]
def ffiF32List (xs : Array UInt64) : Option Value :=
  if xs.any (· > 0xffffffff) then none
  else some (.mk .f32List (xs.toList.map (fun x => Float32.ofBits x.toUInt32)))

@[export odp_lean_value_as_f32_array]
def ffiAsF32List (v : Value) : Except UInt64 (Array UInt64) := do
  let xs ← (v.read .f32List).mapError Error.code
  return (xs.map (fun x => x.toBits.toUInt64)).toArray

/-- Bulk binary32 export preserves order and applies the same word
    normalization as scalar interchange at each position. -/
theorem ffiF32List_roundtrip (xs : Array UInt64)
    (h : xs.any (· > 0xffffffff) = false) :
    (ffiF32List xs).map ffiAsF32List =
      some (.ok (xs.toList.map (fun w => (Float32.ofBits w.toUInt32).toBits.toUInt64)).toArray) := by
  simp [ffiF32List, h, ffiAsF32List, Value.read, Value.as, Except.mapError,
    List.map_map, Function.comp_def]

@[export odp_lean_value_f32_array_len]
def ffiF32ArrayLen (v : Value) : Option UInt64 := do
  let xs ← v.as .f32List
  if xs.length < 18446744073709551616 then some xs.length.toUInt64 else none

@[export odp_lean_value_float_bits]
def ffiFloatBits (bits : UInt64) : Value := .mk .float (Float.ofBits bits)

@[export odp_lean_value_as_float_bits]
def ffiAsFloatBits (v : Value) : Option UInt64 := do
  return (← v.as .float).toBits

section
open Float.Model.UnpackedFloat

/-- Binary64 interchange preserves every bit except NaN signs and payloads,
    which the logical Float carrier identifies with the canonical NaN. -/
theorem ffiFloatBits_roundtrip (bits : UInt64) :
    ffiAsFloatBits (ffiFloatBits bits) =
      some (UInt64.ofBitVec
        (if unpackExponent (spec := Float.Model.Format.binary64) bits.toBitVec = -1#_ ∧
            unpackMantissa (spec := Float.Model.Format.binary64) bits.toBitVec ≠ 0#_ then
          packedNaN Float.Model.Format.binary64
        else bits.toBitVec)) := by
  change some (UInt64.ofBitVec
    (pack Float.Model.Format.binary64 (unpack Float.Model.Format.binary64 bits.toBitVec))) = _
  rw [Model.pack_unpack_eq]

/-- The same logical word correspondence holds at binary32 width. -/
theorem float32Bits_roundtrip (bits : UInt32) :
    (Float32.ofBits bits).toBits =
      UInt32.ofBitVec
        (if unpackExponent (spec := Float.Model.Format.binary32) bits.toBitVec = -1#_ ∧
            unpackMantissa (spec := Float.Model.Format.binary32) bits.toBitVec ≠ 0#_ then
          packedNaN Float.Model.Format.binary32
        else bits.toBitVec) := by
  change UInt32.ofBitVec
    (pack Float.Model.Format.binary32 (unpack Float.Model.Format.binary32 bits.toBitVec)) = _
  rw [Model.pack_unpack_eq]

end

/-- Widening a binary32 input word cannot trigger the ABI range rejection. -/
theorem ffiFloat32Bits_roundtrip (bits : UInt32) :
    (ffiFloat32Bits bits.toUInt64).bind ffiAsFloat32Bits =
      some (Float32.ofBits bits).toBits.toUInt64 := by
  have hb : ¬ bits.toUInt64 > 0xffffffff := by
    rw [show (0xffffffff : UInt64) = (0xffffffff : UInt32).toUInt64 from rfl]
    rw [gt_iff_lt, UInt32.toUInt64_lt]
    intro h
    have hn := UInt32.toNat_lt bits
    have hm : 4294967295 < bits.toNat :=
      UInt32.lt_iff_toNat_lt.mp h
    omega
  simp [ffiFloat32Bits, ffiAsFloat32Bits, hb, Value.as]

@[export odp_lean_value_int64_bits]
def ffiInt64Bits (bits : UInt64) : Value := .mk .int (intOfBits bits)

/-- Bulk interchange uses words, while the internal carrier is mathematical Int. -/
@[export odp_lean_value_int64_array]
def ffiInt64Array (xs : Array UInt64) : Value :=
  .mk .intList (xs.toList.map intOfBits)

@[export odp_lean_value_nat64_array]
def ffiNat64Array (xs : Array UInt64) : Value :=
  .mk .natList (xs.toList.map UInt64.toNat)

@[export odp_lean_value_bool]
def ffiBool (n : UInt8) : Value := .mk .bool (n != 0)

@[export odp_lean_value_pair]
def ffiPair (a b : Value) : Value := a.pair b

@[export odp_lean_value_first]
def ffiFirst (v : Value) : Option Value := v.first

@[export odp_lean_value_second]
def ffiSecond (v : Value) : Option Value := v.second

/-- Partition projection does not reinterpret either numeric coordinate. -/
theorem ffiPartition_projections (q : Code) (n : Nat) (a b : q.denote) :
    ffiFirst (.mk (.partition q) (n,a,b)) = some (.mk .nat n) ∧
    ffiSecond (.mk (.partition q) (n,a,b)) = some (.mk (.pair q q) (a,b)) :=
  ⟨rfl,rfl⟩

@[export odp_lean_value_array]
def ffiArray (xs : FloatArray) : Value := .mk .f64Array xs

@[export odp_lean_value_bytes]
def ffiBytes (bytes : ByteArray) : Value := .mk .bytes bytes

def momentBatchRoles? (roles : Value) : Option (List Nat × List Nat) :=
  (roles.as .natList).map (·,[]) <|> (do
    return (← (← roles.first).as .natList, ← (← roles.second).as .natList))

@[export odp_lean_value_moment_batch]
def ffiMomentBatch (n : UInt64) (schema numeric keys offsets : Value) : Option Value := do
  let fields ← (← schema.first).as .natList
  let (kinds,factors) ← momentBatchRoles? (← schema.second)
  let s ← MomentInputSchema.ofCodes? fields kinds factors
  let os ← if offsets.as .nat == some 0 then some none else some <$> offsets.as .bytes
  let b ← MomentBatch.decode? s n.toNat (← numeric.as .f64Array) (← keys.as .bytes) os
  return .mk .momentBatch b

/-- Binary64 radius interchange is exact, including subnormals.
    Reject nonfinite and negative radii rather than silently changing the budget. -/
@[export odp_lean_value_radius]
def ffiRadius (bits : UInt64) : Option Value := do
  let q ← FloatLib.Floats.Formats.BinaryInterchange.Model.toRat?
    (Numerics.ofFloat (Float.ofBits bits))
  if 0 ≤ q then some (.mk .radius q) else none

@[export odp_lean_value_as_radius]
def ffiAsRadius (v : Value) : Option UInt64 := do
  let q ← v.as .radius
  let x := Numerics.roundUp q
  if 0 ≤ q ∧ FloatLib.Floats.Formats.BinaryInterchange.Model.toRat? x = some q then
    some x.toNatBits.toUInt64
  else none

/-- Nonnegative arbitrary precision radii use little-endian 64-bit limbs.
    This preserves exact public stability maps at the foreign boundary. -/
def radiusLimbs (n : Nat) : List Nat :=
  (List.range (n.log2 / 64 + 1)).map (fun i => (n >>> (64*i)) % 2^64)

def radiusFromLimbs (xs : List Nat) : Option Nat :=
  if xs.all (fun x => x < 2^64) then
    some (xs.foldr (fun x acc => x + 2^64*acc) 0)
  else none

/-- Reconstruction of a sufficiently long little-endian word sequence. -/
private theorem radiusFold_range (k n : Nat) (h : n < (2^64)^k) :
    ((List.range k).map (fun i => (n >>> (64*i)) % 2^64)).foldr
      (fun x acc => x + 2^64*acc) 0 = n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn]
  | succ k ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.foldr_cons, Function.comp_def,
      Nat.mul_zero, Nat.shiftRight_zero]
    have he : (fun i : Nat => (n >>> (64 * i.succ)) % 2^64) =
        (fun i : Nat => ((n >>> 64) >>> (64*i)) % 2^64) := by
      funext i
      rw [show 64 * i.succ = 64 + 64*i by omega, Nat.shiftRight_add]
    have hn : n >>> 64 < (2^64)^k := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide : 0 < 2^64)]
      simpa only [Nat.pow_succ] using h
    rw [he, ih _ hn, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_add_div _ _

/-- The public radius representation contains every bit of the natural,
    with no truncation at the 64-bit limb boundary. -/
theorem radiusFromLimbs_roundtrip (n : Nat) :
    radiusFromLimbs (radiusLimbs n) = some n := by
  have hw : (radiusLimbs n).all (fun x => x < 2^64) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact decide_eq_true (Nat.mod_lt _ (by decide))
  have h : n < (2^64)^(n.log2 / 64 + 1) := by
    rw [← Nat.pow_mul]
    exact Nat.lt_of_lt_of_le (show n < 2^(n.log2+1) from Nat.lt_log2_self)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  unfold radiusFromLimbs
  rw [ite_eq_left hw]
  unfold radiusLimbs
  rw [radiusFold_range _ _ h]

@[export odp_lean_value_radius_parts]
def ffiRadiusParts (v : Value) : Option Value := do
  let q ← v.as .radius
  if q < 0 then none else
  return (.mk (.pair .natList .natList) (radiusLimbs q.num.natAbs,radiusLimbs q.den))

@[export odp_lean_value_radius_from_parts]
def ffiRadiusFromParts (num den : Value) : Option Value := do
  let a ← radiusFromLimbs (← num.as .natList)
  let b ← radiusFromLimbs (← den.as .natList)
  if b = 0 then none else
    some (.mk .radius ((a : Rat) / (b : Rat)))

/-- The exported numerator and denominator reconstruct the exact nonnegative
    rational, even when either component exceeds a machine word. -/
theorem ffiRadiusParts_roundtrip (q : Rat) (hq : 0 ≤ q) :
    (do
      let p ← ffiRadiusParts (.mk .radius q)
      let num ← p.first
      let den ← p.second
      ffiRadiusFromParts num den) = some (.mk .radius q) := by
  have hn : (q.num.natAbs : Int) = q.num := by
    have h := Rat.num_nonneg.mpr hq
    omega
  have hp : ffiRadiusParts (.mk .radius q) =
      some (.mk (.pair .natList .natList) (radiusLimbs q.num.natAbs,radiusLimbs q.den)) := by
    simp [ffiRadiusParts, Value.as, not_lt.mpr hq]
  rw [hp]
  change ffiRadiusFromParts (.mk .natList (radiusLimbs q.num.natAbs))
    (.mk .natList (radiusLimbs q.den)) = _
  have hr : (q.num.natAbs : Rat) / (q.den : Rat) = q := by
    rw [Rat.natCast_div_eq_divInt, hn, Rat.num_divInt_den]
  simpa [ffiRadiusFromParts, Value.as, radiusFromLimbs_roundtrip, q.den_nz] using
    congrArg (fun r : Rat => some (Value.mk .radius r)) hr

/-- The mathematical value is retained until lossless foreign interchange. -/
def natToBits (n : Nat) : Except Error UInt64 :=
  if n < 18446744073709551616 then .ok n.toUInt64 else .error .overflow

/-- A successful machine-word encoding retains the mathematical natural. -/
theorem natToBits_sound (n : Nat) (bits : UInt64) (h : natToBits n = .ok bits) :
    bits.toNat = n := by
  unfold natToBits at h
  split at h
  next hn =>
    have hb := Except.ok.inj h
    rw [← hb]
    exact UInt64.toNat_ofNat_of_lt' hn
  next => contradiction

theorem natToBits_roundtrip (bits : UInt64) : natToBits bits.toNat = .ok bits := by
  have hb : bits.toNat < 18446744073709551616 := bits.toNat_lt
  simp [natToBits, hb]

@[export odp_lean_value_as_nat]
def ffiAsNat (v : Value) : Except UInt64 UInt64 :=
  (v.read .nat >>= natToBits).mapError Error.code

/-- Failure means the already-computed value does not fit signed 64 bits;
    neither sampling nor the privacy map is restricted to that range. -/
def intToBits (n : Int) : Except Error UInt64 :=
  if -2^63 ≤ n ∧ n < 2^63 then .ok (Int64.ofInt n).toUInt64 else .error .overflow

/-- Decoding two's-complement produces an integer in the signed word range. -/
theorem intOfBits_range (bits : UInt64) :
    -2^63 ≤ intOfBits bits ∧ intOfBits bits < 2^63 :=
  ⟨bits.toInt64.le_toInt, bits.toInt64.toInt_lt⟩

/-- A successful signed encoding cannot truncate or wrap the mathematical integer. -/
theorem intToBits_sound (n : Int) (bits : UInt64) (h : intToBits n = .ok bits) :
    intOfBits bits = n := by
  unfold intToBits at h
  split at h
  next hn =>
    rw [← Except.ok.inj h, intOfBits, Int64.toInt64_toUInt64]
    exact Int64.toInt_ofInt_of_le hn.1 hn.2
  next => contradiction

theorem intToBits_roundtrip (bits : UInt64) : intToBits (intOfBits bits) = .ok bits := by
  unfold intToBits
  rw [ite_eq_left (intOfBits_range bits)]
  simp only [intOfBits, Int64.ofInt_toInt, UInt64.toUInt64_toInt64]

@[export odp_lean_value_as_int64_bits]
def ffiAsInt64Bits (v : Value) : Except UInt64 UInt64 :=
  (v.read .int >>= intToBits).mapError Error.code

@[export odp_lean_value_as_int64_array]
def ffiAsInt64Array (v : Value) : Except UInt64 (Array UInt64) :=
  (v.read .intList >>= fun xs => List.toArray <$> xs.mapM intToBits).mapError Error.code

@[export odp_lean_value_as_nat64_array]
def ffiAsNat64Array (v : Value) : Except UInt64 (Array UInt64) :=
  (v.read .natList >>= fun xs => List.toArray <$> xs.mapM natToBits).mapError Error.code

/-- Bulk signed-word transport is the scalar round trip at every position. -/
theorem ffiAsInt64Array_roundtrip (xs : Array UInt64) :
    ffiAsInt64Array (ffiInt64Array xs) = .ok xs := by
  have h : intToBits ∘ intOfBits = (fun w => pure w) :=
    funext intToBits_roundtrip
  change (List.toArray <$> (xs.toList.map intOfBits).mapM intToBits).mapError Error.code = _
  rw [List.mapM_map, h, List.mapM_pure]
  simp
  rfl

/-- Bulk unsigned-word transport preserves order, length, and every word. -/
theorem ffiAsNat64Array_roundtrip (xs : Array UInt64) :
    ffiAsNat64Array (ffiNat64Array xs) = .ok xs := by
  have h : natToBits ∘ UInt64.toNat = (fun w => pure w) :=
    funext natToBits_roundtrip
  change (List.toArray <$> (xs.toList.map UInt64.toNat).mapM natToBits).mapError Error.code = _
  rw [List.mapM_map, h, List.mapM_pure]
  simp
  rfl

@[export odp_lean_value_list_len]
def ffiValueListLen : Value → Option UInt64
  | .list xs => some xs.size.toUInt64
  | _ => none

@[export odp_lean_value_list_get]
def ffiValueListGet (v : Value) (i : UInt64) : Option Value :=
  match v with
  | .list xs => xs[i.toNat]?
  | _ => none

@[export odp_lean_value_option_get]
def ffiValueOptionGet : Value → Option Value
  | .optional a => a
  | _ => none

@[export odp_lean_value_tag]
def ffiValueTag (v : Value) : Option UInt64 := some v.tag

@[export odp_lean_value_array_len]
def ffiValueArrayLen (v : Value) : Option UInt64 := do
  let xs ← v.as .f64Array
  if xs.size < 18446744073709551616 then some xs.size.toUInt64 else none

@[export odp_lean_value_integer_list_len]
def ffiIntegerListLen (v : Value) : Option UInt64 := do
  let n ← match v with
    | .mk .natList xs => some xs.length
    | .mk .intList xs => some xs.length
    | _ => none
  if n < 18446744073709551616 then some n.toUInt64 else none

@[export odp_lean_value_as_bool]
def ffiAsBool (v : Value) : Option UInt64 := do
  let b ← v.as .bool
  return if b then 1 else 0

@[export odp_lean_value_as_array]
def ffiAsArray (v : Value) : Option FloatArray := v.as .f64Array

/-- A public row layout and row cap define the native moments domain. -/
@[export odp_lean_domain_moments]
def ffiDomainMoments (widths radii nonnegative : Value) (n : UInt64) (fixed : UInt8) :
    Option PackedDomain := do
  let ws ← widths.as .natList
  let rs ← radii.as .f64Array
  let ns ← nonnegative.as .natList
  if fixed > 1 || ws.length != rs.size || ws.length != ns.length then none else
  let fields ← ((ws.zip rs.data.toList).zip ns).mapM fun ((w,r),n) => do
    let q ← decodeFloat r
    if 0 ≤ q && n ≤ 1 then
      some ({width := w, radius := q, nonnegative := n == 1} : L2FloatRowDomain)
    else none
  return ⟨.momentRows,momentDatasetDomain ⟨fields.toArray⟩ n.toNat (fixed == 1)⟩

/-- Reuse the public row descriptor, changing only the carrier geometry. -/
@[export odp_lean_domain_moment_calendar]
def ffiDomainMomentCalendar (domain : PackedDomain) (slots : UInt64) : Option PackedDomain := do
  match domain with
  | ⟨.momentRows,d⟩ =>
    return ⟨.momentCalendar,⟨⟨⟨d.vector.elementDomain,slots.toNat⟩,d.vector.size⟩,d.maxRows⟩⟩
  | _ => none

@[export odp_lean_domain_moment_grouped_calendar]
def ffiDomainMomentGroupedCalendar (domain : PackedDomain) (groups : UInt64) : Option PackedDomain := do
  match domain with
  | ⟨.momentCalendar,d⟩ =>
    if d.vector.size.isSome then none else
    return ⟨.momentGroupedCalendar,momentDatasetDomain
      ⟨d.vector.elementDomain,groups.toNat⟩ d.maxRows false⟩
  | _ => none

/-- The outer dataset counts protected units. Each nested unit has its
    own public observation cap; its private keys are not calendar slots. -/
@[export odp_lean_domain_grouped_moments]
def ffiDomainGroupedMoments (domain : PackedDomain) (cap : UInt64) : Option PackedDomain := do
  match domain with
  | ⟨.momentRows,d⟩ =>
    let inner := momentDatasetDomain ({row := d.vector.elementDomain} : MomentKeyedRowDomain) cap.toNat false
    return ⟨.momentGrouped,⟨⟨inner,d.vector.size⟩,d.maxRows⟩⟩
  | _ => none

/-- The same bounded protected units, but each row supplies a private
    outer and inner key rather than using the protected-record identity. -/
@[export odp_lean_domain_shared_grouped_moments]
def ffiDomainSharedGroupedMoments (domain : PackedDomain) (cap : UInt64) : Option PackedDomain := do
  match domain with
  | ⟨.momentRows,d⟩ =>
    let inner := momentDatasetDomain ({row := d.vector.elementDomain} : MomentKeyedRowDomain (List Nat)) cap.toNat false
    return ⟨.momentShared,⟨⟨inner,d.vector.size⟩,d.maxRows⟩⟩
  | _ => none

/-- Attach the public discrete roles and factor field assignments to the domain. -/
@[export odp_lean_domain_moment_batch]
def ffiDomainMomentBatch (domain : PackedDomain) (roles : Value) : Option PackedDomain := do
  let (kinds,factors) ← momentBatchRoles? roles
  let raw (d : MomentFieldDomain) : Option MomentFieldDomain := do
    if factors.eraseDups != factors || !factors.all (fun i => d.fields[i]?.any (·.width == 1)) ||
        (!factors.isEmpty && factors.length != (kinds.filter (· == 2)).length) then none else
    return ⟨factors.foldl (fun fields i => fields.set! i ⟨0,0,false⟩) d.fields⟩
  let schema (d : MomentFieldDomain) := MomentInputSchema.ofCodes? (d.fields.toList.map (·.width)) kinds factors
  match domain with
  | ⟨.momentRows,d⟩ =>
    let fields ← raw d.vector.elementDomain
    return ⟨.momentBatch,.rows {d with vector := {d.vector with elementDomain := fields}} (← schema fields)⟩
  | ⟨.momentGrouped,d⟩ =>
    let unit := d.vector.elementDomain
    let row := unit.vector.elementDomain
    -- Only the protected-unit boundaries are used by person-only reducers.
    if row.time.isSome || !kinds.all (· == 2) then none else
    let fields ← raw row.row
    let packedUnit : MomentDatasetDomain (MomentKeyedRowDomain (List Nat)) :=
      ⟨⟨{row := fields}, unit.vector.size⟩, unit.maxRows⟩
    return ⟨.momentBatch,.units ⟨⟨packedUnit,d.vector.size⟩,d.maxRows⟩ (← schema fields)⟩
  | ⟨.momentShared,d⟩ =>
    let unit := d.vector.elementDomain
    let row := unit.vector.elementDomain
    let fields ← raw row.row
    let s ← schema fields
    if !row.time.all (fun | .key i _ => s.discrete[i]?.isSome &&
        (s.discrete[i]?.map (fun k => decide (k = .index))).getD false) then none else
    let unit := {unit with vector := {unit.vector with elementDomain := {row with row := fields}}}
    return ⟨.momentBatch,.units {d with vector := {d.vector with elementDomain := unit}} s⟩
  | _ => none

@[export odp_lean_domain_moment_time_axis]
def ffiDomainMomentTimeAxis (domain : PackedDomain) (index slots : UInt64) : Option PackedDomain := do
  match domain with
  | ⟨.momentShared,d⟩ =>
    let inner := d.vector.elementDomain
    let row := inner.vector.elementDomain
    if slots == 0 || row.time.isSome then none else
    let row := {row with time := some (.key index.toNat slots.toNat)}
    let inner := {inner with vector := {inner.vector with elementDomain := row}}
    return ⟨.momentShared,{d with vector := {d.vector with elementDomain := inner}}⟩
  | _ => none

@[export odp_lean_space_moment_time_axis]
def ffiSpaceMomentTimeAxis (s : PackedSpace) : Option Value := do
  match s with
  | ⟨⟨.momentShared,_⟩,d,_,_⟩ =>
    let axis ← d.vector.elementDomain.vector.elementDomain.time
    let .key index slots := axis
    return .mk .natList [index,slots]
  | _ => none

@[export odp_lean_space_moment_batch_schema]
def ffiSpaceMomentBatchSchema (space : PackedSpace) : Option Value := do
  let ⟨⟨.momentBatch,_⟩,d,_,_⟩ := space | none
  let (schema,segmented) := match d with
    | .rows _ schema => (schema,false)
    | .units _ schema => (schema,true)
  let roles := schema.discrete.map fun | .equality => 0 | .index => 1 | .factor => 2
  return .product (.mk .bool segmented)
    (.product (.mk .natList schema.fields) (.product (.mk .natList roles) (.mk .natList schema.factorFields)))

@[export odp_lean_space_moment_unit_cap]
def ffiSpaceMomentUnitCap (s : PackedSpace) : Option Value :=
  match s with
  | ⟨⟨.momentGrouped,_⟩,d,_,_⟩ => some (.mk .nat d.vector.elementDomain.maxRows)
  | ⟨⟨.momentShared,_⟩,d,_,_⟩ => some (.mk .nat d.vector.elementDomain.maxRows)
  | _ => none

@[export odp_lean_space_moment_calendar_groups]
def ffiSpaceMomentCalendarGroups (s : PackedSpace) : Option Value :=
  match s with
  | ⟨⟨.momentGroupedCalendar,_⟩,d,_,_⟩ => some (.mk .nat d.vector.elementDomain.groups)
  | _ => none

@[export odp_lean_space_moment_calendar_slots]
def ffiSpaceMomentCalendarSlots (s : PackedSpace) : Option Value :=
  match s with
  | ⟨⟨.momentCalendar,_⟩,d,_,_⟩ => some (.mk .nat d.vector.elementDomain.slots)
  | ⟨⟨.momentGroupedCalendar,_⟩,d,_,_⟩ => some (.mk .nat d.vector.elementDomain.calendar.slots)
  | _ => none

@[export odp_lean_space_moment_widths]
def ffiSpaceMomentWidths (s : PackedSpace) : Option Value :=
  match s with
  | ⟨⟨.momentRows,_⟩,d,_,_⟩ =>
    some (.mk .natList (d.vector.elementDomain.fields.toList.map (·.width)))
  | ⟨⟨.momentCalendar,_⟩,d,_,_⟩ =>
    some (.mk .natList (d.vector.elementDomain.row.fields.toList.map (·.width)))
  | ⟨⟨.momentGroupedCalendar,_⟩,d,_,_⟩ =>
    some (.mk .natList (d.vector.elementDomain.calendar.row.fields.toList.map (·.width)))
  | ⟨⟨.momentGrouped,_⟩,d,_,_⟩ =>
    some (.mk .natList (d.vector.elementDomain.vector.elementDomain.row.fields.toList.map (·.width)))
  | ⟨⟨.momentShared,_⟩,d,_,_⟩ =>
    some (.mk .natList (d.vector.elementDomain.vector.elementDomain.row.fields.toList.map (·.width)))
  | _ => none

@[export odp_lean_space_moment_radii]
def ffiSpaceMomentRadii (s : PackedSpace) : Option Value :=
  match s with
  | ⟨⟨.momentRows,_⟩,d,_,_⟩ =>
    some (.list (d.vector.elementDomain.fields.map fun f => .mk .radius f.radius))
  | ⟨⟨.momentCalendar,_⟩,d,_,_⟩ =>
    some (.list (d.vector.elementDomain.row.fields.map fun f => .mk .radius f.radius))
  | ⟨⟨.momentGroupedCalendar,_⟩,d,_,_⟩ =>
    some (.list (d.vector.elementDomain.calendar.row.fields.map fun f => .mk .radius f.radius))
  | ⟨⟨.momentGrouped,_⟩,d,_,_⟩ =>
    some (.list (d.vector.elementDomain.vector.elementDomain.row.fields.map fun f => .mk .radius f.radius))
  | ⟨⟨.momentShared,_⟩,d,_,_⟩ =>
    some (.list (d.vector.elementDomain.vector.elementDomain.row.fields.map fun f => .mk .radius f.radius))
  | _ => none

@[export odp_lean_space_moment_nonnegative]
def ffiSpaceMomentNonnegative (s : PackedSpace) : Option Value :=
  match s with
  | ⟨⟨.momentRows,_⟩,d,_,_⟩ =>
    some (.mk .natList (d.vector.elementDomain.fields.toList.map
      (fun f => if f.nonnegative then 1 else 0)))
  | ⟨⟨.momentCalendar,_⟩,d,_,_⟩ =>
    some (.mk .natList (d.vector.elementDomain.row.fields.toList.map
      (fun f => if f.nonnegative then 1 else 0)))
  | ⟨⟨.momentGroupedCalendar,_⟩,d,_,_⟩ =>
    some (.mk .natList (d.vector.elementDomain.calendar.row.fields.toList.map
      (fun f => if f.nonnegative then 1 else 0)))
  | ⟨⟨.momentGrouped,_⟩,d,_,_⟩ =>
    some (.mk .natList (d.vector.elementDomain.vector.elementDomain.row.fields.toList.map
      (fun f => if f.nonnegative then 1 else 0)))
  | ⟨⟨.momentShared,_⟩,d,_,_⟩ =>
    some (.mk .natList (d.vector.elementDomain.vector.elementDomain.row.fields.toList.map
      (fun f => if f.nonnegative then 1 else 0)))
  | _ => none

@[export odp_lean_space_moment_max_rows]
def ffiSpaceMomentMaxRows (s : PackedSpace) : Option Value :=
  match s with
  | ⟨⟨.momentRows,_⟩,d,_,_⟩ => some (.mk .nat d.maxRows)
  | ⟨⟨.momentCalendar,_⟩,d,_,_⟩ => some (.mk .nat d.maxRows)
  | ⟨⟨.momentGroupedCalendar,_⟩,d,_,_⟩ =>
    some (.mk .nat d.maxRows)
  | ⟨⟨.momentGrouped,_⟩,d,_,_⟩ => some (.mk .nat d.maxRows)
  | ⟨⟨.momentShared,_⟩,d,_,_⟩ => some (.mk .nat d.maxRows)
  | _ => none

/-- Row-major bulk input with explicit field widths. Shape conversion is
    distinct from membership, which is checked by the registered domain. -/
@[export odp_lean_value_moment_rows]
def ffiMomentRows (widths data : Value) (n : UInt64) : Option Value := do
  let ws ← widths.as .natList
  let flat ← data.as .f64Array
  if flat.size != n.toNat * ws.sum then none else
  let mut offset := 0
  let mut rows : Array (Array FloatArray) := #[]
  for _ in [:n.toNat] do
    let mut row : Array FloatArray := #[]
    for w in ws do
      let mut field := FloatArray.emptyWithCapacity w
      for _ in [:w] do
        let x ← flat.get? offset
        field := field.push x
        offset := offset + 1
      row := row.push field
    rows := rows.push row
  return .mk .momentRows rows.toList

@[export odp_lean_value_as_moment_rows]
def ffiAsMomentRows (v : Value) : Option Value := do
  let rows ← v.as .momentRows
  return .list (rows.toArray.map fun row => .list (row.map fun field => .mk .f64Array field))

/-- Unit lengths and integer timestamps delimit the existing bulk row carrier. -/
@[export odp_lean_value_moment_calendar]
def ffiMomentCalendar (lengths times rows : Value) : Option Value := do
  let ls ← lengths.as .natList
  let ts ← times.as .natList
  let rs ← rows.as .momentRows
  if ls.sum != ts.length || ts.length != rs.length then none else
  let mut rest := ts.zip rs
  let mut units := #[]
  for len in ls do
    units := units.push (rest.take len)
    rest := rest.drop len
  return .mk .momentCalendar units.toList

@[export odp_lean_value_as_moment_calendar]
def ffiAsMomentCalendar (v : Value) : Option Value := do
  let units ← v.as .momentCalendar
  return .list (units.toArray.map fun unit => .list (unit.toArray.map fun (time,row) =>
    .product (.mk .nat time) (.list (row.map fun field => .mk .f64Array field))))

@[export odp_lean_value_moment_grouped_calendar]
def ffiMomentGroupedCalendar (groups times rows : Value) : Option Value := do
  let gs ← groups.as .natList
  let ts ← times.as .natList
  let rs ← rows.as .momentRows
  if gs.length != ts.length || ts.length != rs.length then none else
  return .mk .momentGroupedCalendar (gs.zip (ts.zip rs))

@[export odp_lean_value_as_moment_grouped_calendar]
def ffiAsMomentGroupedCalendar (v : Value) : Option Value := do
  let rows ← v.as .momentGroupedCalendar
  return .list (rows.toArray.map fun (group,time,row) =>
    .product (.mk .nat group) (.product (.mk .nat time)
      (.list (row.map fun field => .mk .f64Array field))))

@[export odp_lean_value_moment_shared_groups]
def ffiMomentSharedGroups (lengths widths keys rows : Value) : Option Value := do
  let ls ← lengths.as .natList
  let ws ← widths.as .natList
  let ks ← keys.as .natList
  let rs ← rows.as .momentRows
  if ls.sum != ws.length || ws.length != rs.length || ws.sum != ks.length then none else
  let mut restKeys := ks
  let mut keyed := #[]
  for (width,row) in ws.zipWithTR Prod.mk rs do
    keyed := keyed.push (restKeys.take width,row)
    restKeys := restKeys.drop width
  let mut rest := keyed.toList
  let mut units := #[]
  for len in ls do
    units := units.push (rest.take len)
    rest := rest.drop len
  return .mk .momentSharedGroups units.toList

@[export odp_lean_value_as_moment_shared_groups]
def ffiAsMomentSharedGroups (v : Value) : Option Value := do
  let units ← v.as .momentSharedGroups
  return .list (units.toArray.map fun unit => .list (unit.toArray.map fun (keys,row) =>
    .product (.mk .natList keys) (.list (row.map fun field => .mk .f64Array field))))

end OpenDP.Dynamic
