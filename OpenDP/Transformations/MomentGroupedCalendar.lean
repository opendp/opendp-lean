module

public import OpenDP.Transformations.MomentCalendar
public import OpenDP.Transformations.MomentGrouping

@[expose] public section

namespace OpenDP

set_option warningAsError true

open scoped BigOperators

theorem momentCalendarSelect_perm
    (xs ys : List (Nat × Array FloatArray)) (h : xs.Perm ys) (slot : Nat) :
    momentCalendarSelect xs slot = momentCalendarSelect ys slot := by
  unfold momentCalendarSelect
  have hp := h.filter (fun r => r.1 == slot)
  cases hx : xs.filter (fun r => r.1 == slot) with
  | nil =>
    rw [hx] at hp
    have hl := hp.length_eq
    cases hy : ys.filter (fun r => r.1 == slot) with
    | nil => rfl
    | cons y ys =>
      rw [hy] at hl
      simp at hl
  | cons x tail =>
    rw [hx] at hp
    cases hy : ys.filter (fun r => r.1 == slot) with
    | nil =>
      have hl := hp.length_eq
      rw [hy] at hl
      simp at hl
    | cons y rest =>
      rw [hy] at hp
      have hl := hp.length_eq
      cases tail with
      | nil =>
        cases rest with
        | nil =>
          have hm : x ∈ [y] := hp.mem_iff.mp (by simp)
          have he : x = y := by simpa using hm
          subst y
          rfl
        | cons z rest => simp at hl
      | cons z tail =>
        cases rest with
        | nil => simp at hl
        | cons w rest => rfl

theorem momentCalendarSlot_perm (zero : Array FloatArray)
    (xs ys : List (Nat × Array FloatArray)) (h : xs.Perm ys) (slot : Nat) :
    momentCalendarSlot zero xs slot = momentCalendarSlot zero ys slot := by
  simp only [momentCalendarSlot,momentCalendarSelect_perm xs ys h slot]

theorem momentCalendarSlots_perm (slots : Nat)
    (xs ys : List (Nat × Array FloatArray)) (h : xs.Perm ys) :
    momentCalendarSlots slots xs = momentCalendarSlots slots ys := by
  unfold momentCalendarSlots
  exact List.map_congr_left (fun k _ => momentCalendarSelect_perm xs ys h k)

theorem momentCalendarPack_perm (d : MomentCalendarDomain) (zero : Array FloatArray)
    (xs ys : List (Nat × Array FloatArray)) (h : xs.Perm ys) :
    momentCalendarPack d zero xs = momentCalendarPack d zero ys := by
  unfold momentCalendarPack
  congr 1
  funext i
  rw [momentCalendarSlot_perm zero xs ys h]

/-- Both data and occupancy are invariant under a permutation of the calendar. -/
theorem momentCalendarOutput_perm (d : MomentCalendarDomain) (zero : Array FloatArray)
    (occupancy : Bool) (xs ys : List (Nat × Array FloatArray)) (h : xs.Perm ys) :
    momentCalendarOutput d zero occupancy xs = momentCalendarOutput d zero occupancy ys := by
  cases occupancy
  · exact momentCalendarPack_perm d zero xs ys h
  · unfold momentCalendarOutput
    simp only [ite_true,momentCalendarPack_perm d zero xs ys h]
    congr 1
    unfold momentCalendarOccupancy
    congr 1
    funext k
    rw [momentCalendarSelect_perm xs ys h]

/-- The input metric counts individual rows. The output has a fixed
    public roster of group records, each with a bounded calendar span.
    A group identifier is an integer in the public range [0,groups). -/
structure MomentGroupedCalendarDomain where
  calendar : MomentCalendarDomain
  groups : Nat
  deriving DecidableEq

@[reducible]
instance : Domain MomentGroupedCalendarDomain where
  Carrier := Nat × (Nat × Array FloatArray)
  member d r := r.1 < d.groups ∧ r.2.1 < d.calendar.slots ∧
    Domain.member d.calendar.row r.2.2

def MomentGroupedCalendarDomain.memberDecidable (d : MomentGroupedCalendarDomain)
    (r : Nat × (Nat × Array FloatArray)) : Decidable (Domain.member d r) := by
  change Decidable (r.1 < d.groups ∧ r.2.1 < d.calendar.slots ∧
    Domain.member d.calendar.row r.2.2)
  letI := d.calendar.row.memberDecidable r.2.2
  infer_instance

theorem momentCalendarRecords_perm (slots : Nat)
    (xs ys : List (Nat × Array FloatArray)) (h : xs.Perm ys) :
    momentCalendarRecords slots xs = momentCalendarRecords slots ys := by
  unfold momentCalendarRecords
  apply congrArg (List.filterMap id)
  exact List.map_congr_left (fun k _ => by rw [momentCalendarSelect_perm xs ys h k])

/-- One shared public-roster lift, regardless of whether the downstream
    geometry needs occupied records or a zero-padded field layout. -/
def makeGroupedMomentCalendarMap {E : Type} [Domain E]
    (d : MomentGroupedCalendarDomain) (n : Nat) (target : E)
    (pack : List (Nat × Array FloatArray) → Domain.Carrier E)
    (hpack : ∀ xs, Domain.member d.calendar xs → Domain.member target (pack xs))
    (hperm : ∀ xs ys, xs.Perm ys → pack xs = pack ys) :
    VerifiedTransformation (MomentDatasetDomain MomentGroupedCalendarDomain)
      SymmetricDistance (MomentDatasetDomain E) SymmetricDistance :=
  let keys := List.range d.groups
  let f (rs : List (Nat × (Nat × Array FloatArray))) := pack (rs.map Prod.snd)
  {
    inputDomain := momentDatasetDomain d n false
    inputMetric := .unit
    outputDomain := momentDatasetDomain target d.groups true
    outputMetric := .unit
    eval := momentGroupMap keys Prod.fst f
    map dist := 2*dist
    inputCompatible := True.intro
    outputCompatible := True.intro
    valid xs hx := by
      refine ⟨⟨?_,?_⟩,?_⟩
      · simp [momentGroupMap,keys,momentDatasetDomain]
      · intro y hy
        change y ∈ keys.map (fun k => f (xs.filter (fun r => r.1 == k))) at hy
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp hy
        apply hpack
        intro r hr
        obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hr
        exact (hx.1.2 x (List.mem_filter.mp hx').1).2
      · simp [momentGroupMap,keys,momentDatasetDomain]
    stable xs ys dist _ _ h := by
      exact momentGroupMap_close keys List.nodup_range Prod.fst f
        (fun a b h => hperm _ _ (h.map Prod.snd)) xs ys dist h }

/-- Complete occupied units can feed centered and uncentered workloads
    together, while each raw row edit still changes at most one group. -/
def makeGroupedMomentCalendarUnits (d : MomentGroupedCalendarDomain) (n : Nat) :
    VerifiedTransformation (MomentDatasetDomain MomentGroupedCalendarDomain)
      SymmetricDistance (MomentDatasetDomain MomentCalendarDomain) SymmetricDistance :=
  makeGroupedMomentCalendarMap d n d.calendar (momentCalendarRecords d.calendar.slots)
    (momentCalendarRecords_member d.calendar) (momentCalendarRecords_perm d.calendar.slots)

/-- Ordinary packing retains the optional occupancy layout. -/
def makeGroupedMomentCalendar? (d : MomentGroupedCalendarDomain) (n : Nat)
    (occupancy : Bool := false) :
    Option (VerifiedTransformation (MomentDatasetDomain MomentGroupedCalendarDomain)
      SymmetricDistance (MomentDatasetDomain MomentFieldDomain) SymmetricDistance) :=
  let zero := d.calendar.row.fields.map fun field => (⟨Array.replicate field.width 0⟩ : FloatArray)
  letI := d.calendar.row.memberDecidable zero
  letI (b : Bool) := momentOccupancyDomain.memberDecidable (momentOccupancyValue b)
  if hz : Domain.member d.calendar.row zero then
    if hm : ∀ b, Domain.member momentOccupancyDomain (momentOccupancyValue b) then
      some (makeGroupedMomentCalendarMap d n (momentCalendarOutputLayout d.calendar occupancy)
        (momentCalendarOutput d.calendar zero occupancy)
        (fun xs hx => momentCalendarOutput_member d.calendar zero hz occupancy xs hx hm)
        (momentCalendarOutput_perm d.calendar zero occupancy))
    else none
  else none

/-- Execute the same joint unit kernel on canonical occupied groups, but
    account for one raw row edit using each block's local certificate. -/
def makeGroupedCalendarBlocks? (d : MomentGroupedCalendarDomain) (n : Nat)
    (blocks : List (CertifiedCalendarBlock d.calendar)) :
    Option (VerifiedTransformation (MomentDatasetDomain MomentGroupedCalendarDomain)
      SymmetricDistance FloatArrayDomain (L2Distance Rat)) := do
  let b := CertifiedUnitBlock.concat (blocks.map CertifiedCalendarBlock.unit)
  let k := b.coordinates.length
  let indexed := b.indexed
  let budget (i : Fin k) := (indexed.val i).bounds
  let C2 := (blocks.map CertifiedCalendarBlock.editSqBound).sum
  let E2 := (List.ofFn (fun i => (momentCoordinateError d.groups (budget i))^2)).sum
  let C := momentSqrtUpper C2
  let E := momentSqrtUpper E2
  let group := makeGroupedMomentCalendarUnits d n
  let compute (xs : List (Nat × (Nat × Array FloatArray))) : MomentOutput k :=
    ⟨b.compute.val (group.eval xs),by rw [b.compute.property]; simp [nativeMoments,k]⟩
  let ideal (xs : List (Nat × Array FloatArray)) : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 (fun i => ((b.coordinate i).ideal xs : ℝ))
  let f (rs : List (Nat × (Nat × Array FloatArray))) :=
    ideal (momentCalendarRecords d.calendar.slots (rs.map Prod.snd))
  if h : 0 ≤ C ∧ C2 ≤ C^2 ∧ 0 ≤ E ∧ E2 ≤ E^2 ∧
      (∀ i, 0 ≤ (budget i).rounded) ∧ (∀ i, 0 ≤ (budget i).error) ∧
      momentReductionFactor d.groups ≤ 1 ∧
      (∀ i, momentCoordinateRange d.groups (budget i) ≤ momentMaxFinite) then
    have hstep (r : Nat × (Nat × Array FloatArray))
        (rs : List (Nat × (Nat × Array FloatArray)))
        (hr : Domain.member d r) (hs : ∀ x ∈ rs, Domain.member d x) :
        ‖f (r::rs)-f rs‖ ≤ (C : ℝ) := by
      have hm : Domain.member d.calendar (r.2 :: rs.map Prod.snd) := by
        intro x hx
        rcases List.mem_cons.mp hx with hx | hx
        · subst x
          exact hr.2
        · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
          exact (hs y hy).2
      have he : (List.ofFn (fun i =>
          ((b.coordinate i).ideal (momentCalendarRecords d.calendar.slots (r.2::rs.map Prod.snd)) -
            (b.coordinate i).ideal (momentCalendarRecords d.calendar.slots (rs.map Prod.snd)))^2)).sum ≤ C2 := by
        rw [b.coordinate_sum (fun c =>
          (c.ideal (momentCalendarRecords d.calendar.slots (r.2::rs.map Prod.snd)) -
            c.ideal (momentCalendarRecords d.calendar.slots (rs.map Prod.snd)))^2)]
        unfold b CertifiedUnitBlock.concat C2
        simp only [List.flatMap_map]
        exact blockSum_le blocks (fun b => b.unit.coordinates) _
          CertifiedCalendarBlock.editSqBound (fun b _ => b.edit_energy_le r.2 _ hm)
      rw [List.sum_ofFn] at he
      apply (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast h.1)).mp
      rw [EuclideanSpace.real_norm_sq_eq]
      change (∑ i : Fin k,
        (((b.coordinate i).ideal (momentCalendarRecords d.calendar.slots (r.2::rs.map Prod.snd)) : ℝ) -
          ((b.coordinate i).ideal (momentCalendarRecords d.calendar.slots (rs.map Prod.snd)) : ℝ))^2) ≤ (C : ℝ)^2
      exact_mod_cast he.trans h.2.1
    have hperm (xs ys : List (Nat × (Nat × Array FloatArray))) (hp : xs.Perm ys) :
        f xs = f ys := by
      unfold f
      rw [momentCalendarRecords_perm d.calendar.slots _ _ (hp.map Prod.snd)]
    have hsum (xs : List (Nat × (Nat × Array FloatArray))) :
        ((group.eval xs).map ideal).sum =
          (momentGroupMap (List.range d.groups) Prod.fst f xs).sum := by
      simp only [group,makeGroupedMomentCalendarUnits,makeGroupedMomentCalendarMap,
        momentGroupMap,List.map_map,Function.comp_def,f]
      rfl
    some (makeApproxMoments (momentDatasetDomain d n false) compute
      (fun dist => (dist : Rat)*C) (fun _ => mul_nonneg (Nat.cast_nonneg _) h.1) E h.2.2.1 (by
        refine ⟨fun xs => ((group.eval xs).map ideal).sum,?_,?_⟩
        · intro xs ys dist hx hy hxy
          change ‖((group.eval xs).map ideal).sum - ((group.eval ys).map ideal).sum‖ ≤ _
          rw [hsum,hsum]
          have hc := momentGroupSum_close (List.range d.groups) List.nodup_range
            Prod.fst f (Domain.member d) (C : ℝ) (by exact_mod_cast h.1) hperm
            (fun r rs hr hs _ => hstep r rs hr hs) xs ys dist hx.1.2 hy.1.2 hxy
          simpa only [Rat.cast_mul,Rat.cast_natCast] using hc
        · intro xs hx
          have hg := group.valid xs hx
          exact boundedMoments_decodedError d.calendar d.groups
            (fun x i => (b.coordinate i).eval x)
            (fun x i => (b.coordinate i).ideal x) budget
            (fun x hx i => by
              simpa only [budget,indexed.property] using (b.coordinate i).sound x hx)
            E (by exact_mod_cast h.2.2.1) h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
            h.2.2.2.2.2.2.2 (by exact_mod_cast h.2.2.2.1) b.compute (group.eval xs) hg.2 hg.1.2))
  else none

end OpenDP
