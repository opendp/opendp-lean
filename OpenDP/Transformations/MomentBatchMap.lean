module

public import OpenDP.Transformations.MomentBatchReference
import all Init.Data.FloatArray.Basic

@[expose] public section

set_option warningAsError true

namespace OpenDP

/-- Invert the public row layout. Zero-width fields occupy no columns. -/
def momentColumn (widths : List Nat) (col : Nat) : Nat × Nat :=
  match widths with
  | [] => (0,col)
  | w :: ws => if col < w then (0,col) else
    let (i,j) := momentColumn ws (col-w)
    (i+1,j)

theorem momentColumn_slice (widths : List Nat) (i : Fin widths.length) (j : Nat)
    (h : j < widths[i]) : momentColumn widths ((widths.take i.val).sum+j) = (i.val,j) := by
  induction widths with
  | nil => exact Fin.elim0 i
  | cons w ws ih =>
    refine Fin.cases ?_ (fun i => ?_) i h
    · intro hj
      change j < w at hj
      simp [momentColumn,hj]
    · intro hj
      have hw : ¬ w + (ws.take i.val).sum + j < w := by omega
      have hs : w + (ws.take i.val).sum + j - w = (ws.take i.val).sum+j := by omega
      simp only [Fin.val_succ,List.take_succ_cons,List.sum_cons,momentColumn,ite_eq_right hw,hs]
      rw [ih i hj]

theorem momentSlice_lt (widths : List Nat) (i : Fin widths.length) (j : Nat)
    (h : j < widths[i]) : (widths.take i.val).sum+j < widths.sum := by
  induction widths with
  | nil => exact Fin.elim0 i
  | cons w ws ih =>
    refine Fin.cases ?_ (fun i => ?_) i h
    · intro hj
      change j < w at hj
      simp only [Fin.val_zero,List.take_zero,List.sum_nil,Nat.zero_add,List.sum_cons]
      omega
    · intro hj
      have hi := ih i hj
      simp only [Fin.val_succ,List.take_succ_cons,List.sum_cons]
      omega

/-- Write a guarded row-local map into a new contiguous buffer, retaining
    the checked schema and offsets. Each mapped row is evaluated once. -/
def MomentBatch.mapFields (b : MomentBatch) (f : Array FloatArray → Array FloatArray) : MomentBatch :=
  let width := b.schema.numericWidth
  let cols := Array.ofFn fun j : Fin width => momentColumn b.schema.fields j.val
  let rows := Array.ofFn fun i : Fin b.n => f (b.fieldsAt i.val)
  let buf := FloatArray.mk (Array.ofFn fun k : Fin (b.n*width) =>
    let row := rows[k.val/width]!
    let (i,j) := cols[k.val%width]!
    momentRowCoordinate (momentField row i) j)
  { b with numeric := ⟨buf,by
      change (Array.ofFn _).size = _
      simp [TorchLean.Shape.size,width]⟩ }

theorem MomentBatch.mapFields_fieldsAt (b : MomentBatch) (f : Array FloatArray → Array FloatArray)
    (i : Nat) (hi : i < b.n) (hsize : (f (b.fieldsAt i)).size = b.schema.fields.length)
    (hwidth : ∀ k : Fin b.schema.fields.length,
      (momentField (f (b.fieldsAt i)) k.val).size = b.schema.fields[k]) :
    (b.mapFields f).fieldsAt i = f (b.fieldsAt i) := by
  apply Array.ext
  · simpa [MomentBatch.fieldsAt,MomentBatch.mapFields,momentFieldsAt,MomentInputSchema.fieldSlices_eq] using hsize.symm
  · intro k hk hkr
    have hkl : k < b.schema.fields.length := hsize ▸ hkr
    let field : Fin b.schema.fields.length := ⟨k,hkl⟩
    change ((momentFieldsAt b.schema.fieldSlices (b.mapFields f).numeric.buffer
      (i*b.schema.numericWidth))[k]'hk) = _
    have hw := hwidth field
    rw [show (f (b.fieldsAt i))[k] = momentField (f (b.fieldsAt i)) k from
      (by simp [momentField,Array.getElem?_eq_getElem hkr])]
    simp only [momentFieldsAt,Array.getElem_map,MomentInputSchema.fieldSlices_eq,Array.getElem_ofFn]
    apply congrArg FloatArray.mk
    apply Array.ext
    · change (Array.ofFn _).size = (momentField (f (b.fieldsAt i)) k).data.size
      rw [Array.size_ofFn,Array.getElem_ofFn]
      exact hw.symm
    · intro j hj hj'
      have hjw : j < b.schema.fields[field] := hw ▸ hj'
      let col := (b.schema.fields.take k).sum+j
      let w := b.schema.numericWidth
      have hc : col < w := momentSlice_lt b.schema.fields field j hjw
      have hwpos : 0 < w := by omega
      have hidx : i*w+col < b.n*w := by
        calc
          i*w+col < (i+1)*w := by rw [Nat.add_mul]; omega
          _ ≤ b.n*w := Nat.mul_le_mul_right _ hi
      have hdiv : (i*w+col)/w = i := by
        rw [Nat.mul_comm i w,Nat.mul_add_div hwpos,Nat.div_eq_of_lt hc,Nat.add_zero]
      have hmod : (i*w+col)%w = col := by
        rw [Nat.mul_comm i w,Nat.mul_add_mod,Nat.mod_eq_of_lt hc]
      rw [Array.getElem_ofFn,Nat.add_assoc]
      change (show FloatArray from (b.mapFields f).numeric.buffer)[i*w+col]! = _
      let buf : FloatArray := (b.mapFields f).numeric.buffer
      have hb : i*w+col < buf.size := by
        change i*w+col < (Array.ofFn _).size
        rwa [Array.size_ofFn]
      rw [getElem!_pos buf _ hb]
      change (Array.ofFn _)[i*w+col]'(by simpa only [Array.size_ofFn] using hidx) = _
      rw [Array.getElem_ofFn]
      rw [hdiv,hmod]
      have hrow : (Array.ofFn (fun r : Fin b.n => f (b.fieldsAt r.val)))[i]! = f (b.fieldsAt i) := by
        rw [getElem!_pos _ _ (by simpa only [Array.size_ofFn] using hi),Array.getElem_ofFn]
      have hcol : (Array.ofFn (fun c : Fin w => momentColumn b.schema.fields c.val))[col]! = (k,j) := by
        rw [getElem!_pos _ _ (by simpa only [Array.size_ofFn] using hc),Array.getElem_ofFn]
        exact momentColumn_slice b.schema.fields field j hjw
      rw [hrow,hcol]
      change momentRowCoordinate (momentField (f (b.fieldsAt i)) k) j = _
      change ((momentField (f (b.fieldsAt i)) k).get? j).getD 0 = _
      rw [FloatArray.get?,dite_eq_left (show j < (momentField (f (b.fieldsAt i)) k).size from hj')]
      rfl

/-- Numeric row mapping keeps the private unit count and every discrete lane.
The stability proof applies the very same row map to the adjacency reference. -/
def MomentBatchDomain.mapRowsWith (s : MomentInputSchema) (source target : MomentFieldDomain)
    (n : Nat) (fixed : Bool) (f : Array FloatArray → Array FloatArray)
    (shape : s.fields = target.fields.toList.map (·.width))
    (valid : ∀ x, Domain.member source x → Domain.member target (f x)) :
    Transformation MomentBatchDomain SymmetricDistance MomentBatchDomain SymmetricDistance := by
  let src := momentDatasetDomain source n fixed
  let dst := momentDatasetDomain target n fixed
  have design (b : MomentBatch) (hb : Domain.member (MomentBatchDomain.rows src s) b) :
      (b.mapFields f).designRows s = (b.designRows s).map (fun x => (x.1,f x.2)) := by
    have members := (momentIndexedMember_iff src b.n b.fieldsAt).mpr hb.2.2
    have shape' : b.schema.fields = target.fields.toList.map (·.width) :=
      (congrArg MomentInputSchema.fields hb.1).trans shape
    simp only [MomentBatch.designRows,List.map_map,Function.comp_def]
    change (List.range b.n).map (fun i => ( _, (b.mapFields f).fieldsAt i)) = _
    apply List.map_congr_left
    intro i hi
    have hin := List.mem_range.mp hi
    have hv := valid _ (members.2.2 ⟨i,hin⟩)
    have nfields : b.schema.fields.length = target.fields.size := by simp [shape']
    have hrow := b.mapFields_fieldsAt f i hin (hv.1.trans nfields.symm) (fun k => by
      have hk : k.val < target.fields.size := nfields ▸ k.isLt
      have hwidth := (hv.2 ⟨k.val,hk⟩).1
      change (momentField (f (b.fieldsAt i)) k.val).size = _ at hwidth
      rw [hwidth]
      simp [shape'])
    change ((b.designAt s i).1,(b.mapFields f).fieldsAt i) = ((b.designAt s i).1,f (b.fieldsAt i))
    rw [hrow]
  exact .ofPure (.rows src s) .unit (.rows dst s) .unit (fun b => b.mapFields f)
    id trivial trivial (fun b hb => by
      refine ⟨hb.1,hb.2.1,?_⟩
      have m := (momentIndexedMember_iff src b.n b.fieldsAt).mpr hb.2.2
      change Domain.member dst ((b.mapFields f).rows)
      rw [← MomentBatch.designRows_fields s,design b hb,List.map_map]
      change Domain.member dst ((b.designRows s).map (f ∘ Prod.snd))
      rw [← List.map_map, MomentBatch.designRows_fields]
      rw [MomentBatch.rows,List.map_map]
      exact (momentIndexedMember_iff dst b.n (f ∘ b.fieldsAt)).mp
        ⟨m.1,m.2.1,fun i => valid _ (m.2.2 i)⟩)
    (fun x y k hx hy hc => by
      change SymmetricClose ((x.mapFields f).designRows s) ((y.mapFields f).designRows s) k
      rw [design x hx,design y hy]
      exact hc.mapUnits _)

end OpenDP
