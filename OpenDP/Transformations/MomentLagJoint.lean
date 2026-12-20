module

public import OpenDP.Transformations.MomentLagPair
import Mathlib.Data.List.SplitBy

@[expose] public section

namespace OpenDP

open scoped BigOperators
set_option warningAsError true

abbrev MomentPersonRows := List (List Nat × Array FloatArray)

structure MomentLagEnergy (d : MomentGroupedDomain (List Nat))
    (lift : MomentPersonRows → List MomentLagRow) (requests : List MomentLagRequest) where
  sqBound : Rat
  sound (u : MomentPersonRows) (xs : List MomentPersonRows)
    (hu : Domain.member d.vector.elementDomain u)
    (hx : ∀ v ∈ xs, Domain.member d.vector.elementDomain v) :
    (requests.map (fun r =>
      (momentLagRequestValue r (lift u::xs.map lift) -
        momentLagRequestValue r (xs.map lift))^2)).sum ≤ sqBound

def MomentLagEnergy.append {d : MomentGroupedDomain (List Nat)} {lift rs ss}
    (a : MomentLagEnergy d lift rs) (b : MomentLagEnergy d lift ss) :
    MomentLagEnergy d lift (rs++ss) :=
  ⟨a.sqBound+b.sqBound,fun u xs hu hx => by
    rw [List.map_append,List.sum_append]
    exact add_le_add (a.sound u xs hu hx) (b.sound u xs hu hx)⟩

def momentLagScalarEnergy? {d : MomentGroupedDomain (List Nat)} (p : MomentPersonCalendar d)
    (features : Array (MomentFieldIndex p.domain.row))
    (hB : ∀ j, 0 ≤ momentPairMagnitude features j) (requests : List MomentLagRequest)
    (readKey : List Nat → Nat → Nat := fun k j => k[j]?.getD 0) :
    Option (MomentLagEnergy d (fun rows => momentLagLift p.time p.slots features rows readKey) requests) := do
  let B := momentPairMagnitude features
  let b := d.vector.elementDomain.maxRows
  let radius := fun r => momentLagRequestRadius r B b
  let atoms := requests.flatten.map Prod.snd
  if ha : ∀ a ∈ atoms, a.valid features.size = true then
    let lift := fun rows => momentLagLift p.time p.slots features rows readKey
    return ⟨(requests.map (fun r => (radius r)^2)).sum,fun u xs hu hx => by
      apply List.sum_le_sum
      intro r hr
      have hi := momentLagRequest_insert r B hB
        (fun qa hqa => by
          have hv := ha qa.2 (List.mem_map.mpr ⟨qa,List.mem_flatten.mpr ⟨r,hr,hqa⟩,rfl⟩)
          simp only [MomentLagAtom.valid,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at hv
          exact ⟨hv.1.1,fun hd => hv.1.2.resolve_left (fun h => h hd)⟩)
        (lift u) (xs.map lift) b (by simpa only [lift,momentLagLift,List.length_map] using hu.2)
        (fun rows hrows r hr j => by
          rw [← List.map_cons] at hrows
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hrows
          have hdom : Domain.member d.vector.elementDomain v := by
            rcases List.mem_cons.mp hv with rfl | hm
            · exact hu
            · exact hx v hm
          change r ∈ v.map _ at hr
          obtain ⟨x,hm,rfl⟩ := List.mem_map.mp hr
          exact momentPairLift_bound readKey features x (hdom.1.2 x hm).1 j)
      have hs := (sq_le_sq₀ (abs_nonneg _) (momentLagRequestRadius_nonneg _ B hB _)).mpr hi
      simpa only [sq_abs,radius] using hs⟩
  else none

theorem MomentLagAtom.insert_single (a : MomentLagAtom) (u : List MomentLagRow)
    (us : List (List MomentLagRow)) (h : a.divisor = .none ∨ a.divisor = .person) :
    a.value (u::us) - a.value us = a.value [u] := by
  rcases h with h | h <;>
    simp [MomentLagAtom.value,MomentLagAtom.reduce,h]

theorem momentLagSymmetricTerm_single {p : Nat} (key : Option Nat) (person : Bool)
    (features : Fin p → Nat) (u : List MomentLagRow) (i j : Fin p) :
    let z (x : MomentPairObservation) (k : Fin p) := x.value (features k)
    let a := momentLagMatrix u key z z (finProdFinEquiv (i,j))
    momentLagRequestValue
      (momentLagSymmetricTerm key (if person then .person else .none) 1 [features i] [features j]) [u] =
      if person then a/(u.length : Rat) else a := by
  let d := if person then MomentLagDivisor.person else .none
  let l : MomentLagAtom := ⟨key,d,[features i],[features j]⟩
  let r : MomentLagAtom := ⟨key,d,[features j],[features i]⟩
  let rows := momentLagPrepare u
  let z (x : MomentPairObservation) (k : Fin p) := x.value (features k)
  let numerator (a : MomentLagAtom) := ((a.preparedSamples rows).map Prod.snd).sum
  have hn : momentLagMatrix u key z z (finProdFinEquiv (i,j)) = numerator l + numerator r := by
    unfold momentLagMatrix numerator MomentLagAtom.preparedSamples
    simp only [List.map_map,Function.comp_def,← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro ⟨x,e⟩ _
    cases e with
    | none => simp [momentLagEdgeMatrix]
    | some xy =>
      obtain ⟨x,y⟩ := xy
      simp only [momentLagEdgeMatrix,Option.elim_some,MomentLagAtom.contract,l,r,z,
        momentOuterProduct,Equiv.symm_apply_apply,List.map_cons,List.map_nil,List.prod_cons,
        List.prod_nil,mul_one]
      split <;> ring
  have hm (a : MomentLagAtom) : ((a.preparedSamples rows).map Prod.snd).length = u.length := by
    simp [MomentLagAtom.preparedSamples,rows,momentLagPrepare]
  change momentLagRequestValue [(1,l),(1,r)] [u] = _
  simp only [momentLagRequestValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,one_mul,add_zero]
  rw [hn]
  cases person
  · simp [l,r,d,numerator,MomentLagAtom.value,MomentLagAtom.reduce,MomentLagAtom.samples,rows]
  · have hl : l.divisor = .person := rfl
    have hr : r.divisor = .person := rfl
    simp only [MomentLagAtom.value,MomentLagAtom.reduce,hl,hr,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,ite_true]
    change numerator l / (((l.preparedSamples rows).map Prod.snd).length : Rat) +
      numerator r / (((r.preparedSamples rows).map Prod.snd).length : Rat) =
        (numerator l + numerator r) / (u.length : Rat)
    rw [hm,hm,add_div]

theorem momentLagSymmetricTerm_insert {p : Nat} (key : Option Nat) (person : Bool)
    (features : Fin p → Nat) (u : List MomentLagRow) (us : List (List MomentLagRow)) (i j : Fin p) :
    let d := if person then MomentLagDivisor.person else .none
    let r := momentLagSymmetricTerm key d 1 [features i] [features j]
    momentLagRequestValue r (u::us) - momentLagRequestValue r us = momentLagRequestValue r [u] := by
  dsimp only
  let d := if person then MomentLagDivisor.person else .none
  let l : MomentLagAtom := ⟨key,d,[features i],[features j]⟩
  let r : MomentLagAtom := ⟨key,d,[features j],[features i]⟩
  have hl := l.insert_single u us (by cases person <;> simp [l,d])
  have hr := r.insert_single u us (by cases person <;> simp [r,d])
  change momentLagRequestValue [(1,l),(1,r)] (u::us) - momentLagRequestValue [(1,l),(1,r)] us =
    momentLagRequestValue [(1,l),(1,r)] [u]
  simp only [momentLagRequestValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,one_mul,add_zero]
  linarith

abbrev MomentLagSignature (d : MomentFieldDomain) := Fin d.fields.size × Option Nat × Bool

def momentLagEndpointFeatures? {d : MomentFieldDomain} (features : Array (MomentFieldIndex d))
    (r : MomentLagRequest) : Option (MomentLagAtom × MomentFieldIndex d × MomentFieldIndex d) := do
  let (_,a) ← r.head?
  let [l] := a.left | none
  let [r] := a.right | none
  return (a,← features[l]?,← features[r]?)

def momentLagJointSignature {d : MomentFieldDomain} (features : Array (MomentFieldIndex d))
    (r : MomentLagRequest) : Option (MomentLagSignature d) := do
  let normalized := momentLagCanonical r
  let (a,l,r) ← momentLagEndpointFeatures? features normalized
  let expected := momentLagCanonical (momentLagSymmetricTerm a.key a.divisor 1 a.left a.right)
  if l.1 == r.1 && (a.divisor == .none || a.divisor == .person) && normalized == expected then
    some (l.1,a.key,a.divisor == .person)
  else none

def momentLagMatrixRequest {w : Nat} (key : Option Nat) (person : Bool)
    (ids : Fin w → Nat) (i : Fin (w*w)) : MomentLagRequest :=
  let pair := finProdFinEquiv.symm i
  momentLagSymmetricTerm key (if person then .person else .none) 1 [ids pair.1] [ids pair.2]

/-- Check the actual polynomial, including the doubled diagonal. A
    shape or field match alone cannot justify the projection bound. -/
def momentLagCoordinateView? {d : MomentFieldDomain} {w : Nat} (features : Array (MomentFieldIndex d))
    (key : Option Nat) (person : Bool) (ids : Fin w → Nat) (r : MomentLagRequest) :
    Option {i : Fin (w*w) // ∀ xs, momentLagRequestValue r xs =
      momentLagRequestValue (momentLagMatrixRequest key person ids i) xs} := do
  let (_,l,r') ← momentLagEndpointFeatures? features r
  let lo := min l.2.val r'.2.val
  let hi := max l.2.val r'.2.val
  if hlo : lo < w then
    if hhi : hi < w then
      let j := finProdFinEquiv (⟨lo,hlo⟩,⟨hi,hhi⟩)
      let view ← certifyMomentLagView? #[momentLagMatrixRequest key person ids j] r [(0,1)]
      -- Check the row used below even if the proposal machinery changes.
      if h : view.weights = [(⟨0,by simp⟩,1)] then
        return ⟨j,fun xs => by simpa [h] using view.sound xs⟩
      else none
    else none
  else none

set_option maxHeartbeats 1800000 in
def momentLagJointEnergy? {d : MomentGroupedDomain (List Nat)} (p : MomentPersonCalendar d)
    (features : Array (MomentFieldIndex p.domain.row)) (signature : MomentLagSignature p.domain.row)
    (requests : List MomentLagRequest)
    (readKey : List Nat → Nat → Nat := fun k j => k[j]?.getD 0) :
    Option (MomentLagEnergy d (fun rows => momentLagLift p.time p.slots features rows readKey) requests) := do
  let (f,key,person) := signature
  let field := p.domain.row.fields[f.val]
  let w := field.width
  let R := field.radius
  let atField (j : Fin w) : MomentFieldIndex p.domain.row := ⟨f,j⟩
  let indices ← (List.finRange w).mapM (fun j => features.findIdx? (fun x => decide (x = atField j)))
  let ids (j : Fin w) := indices[j.val]?.getD 0
  let good (j : Fin w) : Prop := features[ids j]? = some (atField j)
  letI : DecidablePred good := fun _ => inferInstance
  letI : Decidable (∀ j, good j) := Fintype.decidableForallFintype
  let mapping (i : Fin requests.length) := momentLagCoordinateView? features key person ids requests[i.val]
  letI : Decidable (∀ i, (mapping i).isSome) := Fintype.decidableForallFintype
  if hg : (∀ j, good j) ∧ 0 ≤ R then
    if hm : ∀ i, (mapping i).isSome then
      let view (i : Fin requests.length) := (mapping i).get (hm i)
      let idx (i : Fin requests.length) := (view i).val
      if hn : (List.ofFn idx).Nodup then
        let b := d.vector.elementDomain.maxRows
        let C := if person then 2*R*R else 2*b*R*R
        let lift := fun rows => momentLagLift p.time p.slots features rows readKey
        return ⟨C^2,fun u xs hu _ => by
          let z (x : MomentPairObservation) (j : Fin w) := x.value (ids j)
          let full (j : Fin (w*w)) :=
            let a := momentLagMatrix (lift u) key z z j
            if person then a/((lift u).length : Rat) else a
          have hrow (x : MomentLagRow) (hx : x ∈ lift u) :
              (List.ofFn (fun j => (z x.2 j)^2)).sum ≤ R^2 := by
            change x ∈ u.map _ at hx
            obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
            have hv' := ((hu.1.2 v hv).1.2 f).2.2.2.1
            have hread (j : Fin w) :
                (momentPairLift readKey features v).value (ids j) =
                  momentRowRat (momentField v.2 f.val) j.val := by
              obtain ⟨hj,he⟩ := Array.getElem?_eq_some_iff.mp (hg.1 j)
              simp only [momentPairLift,dite_eq_left hj]
              rw [he]
              rfl
            change (List.ofFn (fun j : Fin w =>
              ((momentPairLift readKey features v).value (ids j))^2)).sum ≤ R^2
            simp_rw [hread]
            exact hv'
          have hfull : (List.ofFn (fun i => (full i)^2)).sum ≤ C^2 := by
            cases hp : person
            · simp only [full,C,hp,Bool.false_eq_true,ite_false]
              have hq := momentLagFrobenius (lift u) key z z R R hg.2 hg.2 hrow hrow
              apply hq.trans
              have hR := hg.2
              apply pow_le_pow_left₀ (by positivity) _ 2
              have hb : ((lift u).length : Rat) ≤ b := by
                exact_mod_cast (show (lift u).length ≤ b by simpa [lift,momentLagLift,b] using hu.2)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hR) hR
            · simpa only [full,C,hp,ite_true] using
                momentLagFrobenius_person (lift u) key z z R R hg.2 hg.2 hrow hrow
          have hcoordinate (i : Fin requests.length) :
              momentLagRequestValue requests[i.val] (lift u::xs.map lift) -
                momentLagRequestValue requests[i.val] (xs.map lift) = full (idx i) := by
            rw [(view i).property,(view i).property]
            let a := (finProdFinEquiv.symm (idx i)).1
            let c := (finProdFinEquiv.symm (idx i)).2
            change momentLagRequestValue (momentLagSymmetricTerm key
                (if person then .person else .none) 1 [ids a] [ids c]) (lift u::xs.map lift) -
              momentLagRequestValue (momentLagSymmetricTerm key
                (if person then .person else .none) 1 [ids a] [ids c]) (xs.map lift) = _
            rw [momentLagSymmetricTerm_insert key person ids _ _ a c,
              momentLagSymmetricTerm_single key person ids _ a c]
            simp only [full,z,a,c,Prod.mk.eta,Equiv.apply_symm_apply]
          have hlist : (requests.map (fun r =>
              (momentLagRequestValue r (lift u::xs.map lift) - momentLagRequestValue r (xs.map lift))^2)) =
              List.ofFn (fun i => (full (idx i))^2) := by
            apply List.ext_getElem
            · simp
            · intro i hi hj
              simpa only [List.getElem_map,List.getElem_ofFn] using
                congrArg (·^2) (hcoordinate ⟨i,by simpa only [List.length_map] using hi⟩)
          rw [hlist,List.sum_ofFn]
          apply le_trans _ hfull
          rw [List.sum_ofFn]
          have hinj : Function.Injective idx := by
            intro i j hij
            have he := List.nodup_iff_injective_get.mp hn
            apply Fin.ext
            let a : Fin (List.ofFn idx).length := ⟨i.val,by simp⟩
            let b : Fin (List.ofFn idx).length := ⟨j.val,by simp⟩
            have eq : a = b := he (by simpa [a,b] using hij)
            exact congrArg (fun k : Fin (List.ofFn idx).length => k.val) eq
          let e : Fin requests.length ↪ Fin (w*w) := ⟨idx,hinj⟩
          change (∑ i, (full (e i))^2) ≤ _
          rw [← Finset.sum_map Finset.univ e (fun j => (full j)^2)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => sq_nonneg _)⟩
      else none
    else none
  else none

def momentLagEnergyForBlocks? {d : MomentGroupedDomain (List Nat)} (p : MomentPersonCalendar d)
    (features : Array (MomentFieldIndex p.domain.row)) (hB : ∀ j, 0 ≤ momentPairMagnitude features j)
    (readKey : List Nat → Nat → Nat) : (blocks : List (List MomentLagRequest)) →
      Option (MomentLagEnergy d (fun rows => momentLagLift p.time p.slots features rows readKey) blocks.flatten)
  | [] => some ⟨0,fun _ _ _ _ => by simp⟩
  | r::rs => do
    let scalar ← momentLagScalarEnergy? p features hB r readKey
    let joint := do
      let first ← r.head?
      let sig ← momentLagJointSignature features first
      momentLagJointEnergy? p features sig r readKey
    let best := match joint with
      | some j => if j.sqBound ≤ scalar.sqBound then j else scalar
      | none => scalar
    let tail ← momentLagEnergyForBlocks? p features hB readKey rs
    return best.append tail

attribute [local instance] lexOrd

def momentLagEnergy? {d : MomentGroupedDomain (List Nat)} (p : MomentPersonCalendar d)
    (features : Array (MomentFieldIndex p.domain.row)) (hB : ∀ j, 0 ≤ momentPairMagnitude features j)
    (requests : List MomentLagRequest) (readKey : List Nat → Nat → Nat := fun k j => k[j]?.getD 0) :
    Option (MomentLagEnergy d (fun rows => momentLagLift p.time p.slots features rows readKey) requests) := do
  let signature := momentLagJointSignature features
  let cmp (a b : MomentLagRequest) := (compare (signature a) (signature b)).isLE
  let ordered := requests.mergeSort cmp
  let blocks := ordered.splitBy (fun a b => decide (signature a = signature b))
  let energy ← momentLagEnergyForBlocks? p features hB readKey blocks
  have hp : blocks.flatten.Perm requests := by
    dsimp only [blocks]
    rw [List.flatten_splitBy]
    exact List.mergeSort_perm requests cmp
  return ⟨energy.sqBound,fun u xs hu hx => by
    rw [← (hp.map _).sum_eq]
    exact energy.sound u xs hu hx⟩

def momentLagEncoding (physical : Array MomentLagRequest) (rows : List (List MomentLagRow)) :
    Vector Rat physical.size :=
  let units := rows.map momentLagPrepare
  Vector.ofFn (fun i : Fin physical.size => momentLagPreparedValue physical[i.val] units)

structure MomentLagProgram (d : MomentGroupedDomain (List Nat))
    (features : Array (MomentFieldIndex d.vector.elementDomain.vector.elementDomain.row))
    (readKey : List Nat → Nat → Nat := fun k j => k[j]?.getD 0) where
  calendar : MomentPersonCalendar d
  program : MomentDatasetProgram d
  run : List (List MomentLagRow) → Array Float
  sound : ∀ xs, run (xs.map (fun rows => momentLagLift calendar.time calendar.slots features rows readKey)) = (program.compute xs).val

set_option maxHeartbeats 1000000 in
def compileMomentLagReductionWithEval? (d : MomentGroupedDomain (List Nat))
    (features : Array (MomentFieldIndex d.vector.elementDomain.vector.elementDomain.row))
    (physical : Array MomentLagRequest) (readKey : List Nat → Nat → Nat := fun k j => k[j]?.getD 0) :
    Option (MomentLagProgram d features readKey) := do
  let p ← momentPersonCalendar? d
  let fieldOK (j : Fin features.size) : Prop :=
    0 ≤ momentFieldMagnitude p.domain.row features[j.val]
  letI : DecidablePred fieldOK := fun _ => inferInstance
  letI : Decidable (∀ j, fieldOK j) := Fintype.decidableForallFintype
  if hf : ∀ j, fieldOK j then do
    let energy ← momentLagEnergy? p features (momentPairMagnitude_nonneg features hf) physical.toList readKey
    let lift := fun rows => momentLagLift p.time p.slots features rows readKey
    let exact (xs : List MomentPersonRows) (i : Fin physical.size) :=
      momentLagRequestValue physical[i.val] (xs.map lift)
    let compute (xs : List MomentPersonRows) := momentLagEncoding physical (xs.map lift)
    let t ← compileExactMomentDatasetWithEval? d exact compute
      (fun _ _ => by simp only [compute,exact,momentLagEncoding,Vector.getElem_ofFn,momentLagPreparedValue_eq])
      energy.sqBound
      (fun _ _ hp => funext fun i => by
        unfold exact momentLagRequestValue
        congr 1
        apply List.map_congr_left
        intro ⟨q,a⟩ _
        exact congrArg (q * ·) (a.perm (hp.map lift)))
      (fun u xs hu hx => by
        have hlist : List.ofFn (fun i : Fin physical.size => (exact (u::xs) i-exact xs i)^2) =
            physical.toList.map (fun r =>
              (momentLagRequestValue r (lift u::xs.map lift) - momentLagRequestValue r (xs.map lift))^2) := by
          apply List.ext_getElem
          · simp
          · intro i hi hj
            simp [exact]
        rw [← List.sum_ofFn,hlist]
        exact energy.sound u xs hu hx)
      (fun i => by
        have hz (a : MomentLagAtom) : a.value [] = 0 := by
          cases ha : a.divisor <;> simp [MomentLagAtom.value,MomentLagAtom.reduce,ha,momentLagKeyAverage_eq,momentLagAverage]
        simp [exact,momentLagRequestValue,hz])
    return ⟨p,t.val,fun rows => (momentRoundVector (momentLagEncoding physical rows)).val,
      fun xs => (t.property xs).symm⟩
  else none

@[inline] def compileMomentLagReduction? (d : MomentGroupedDomain (List Nat))
    (features : Array (MomentFieldIndex d.vector.elementDomain.vector.elementDomain.row))
    (physical : Array MomentLagRequest) : Option (MomentDatasetProgram d) :=
  (compileMomentLagReductionWithEval? d features physical).map (·.program)

end OpenDP
