module

public import OpenDP.Transformations.MomentBatch
import all Init.Data.FloatArray.Basic
public import OpenDP.Transformations.MomentTable

@[expose] public section

/-!
# Rowwise maps on the moment table

Column slices, then maps that act on each row and keep the table's bounds.
-/

set_option warningAsError true

/-! ## Column slices -/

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

end OpenDP

set_option warningAsError true

/-! ## Rowwise maps on the moment table

A rowwise map rewrites each row's numeric fields and keeps every key. Bounds
read only keys, so the map preserves the bounds distance exactly: the output
is as close as the input, under the same bounds. -/

namespace OpenDP

/-- Write new numeric fields for each row into a buffer of the target schema,
    keeping the keys and offsets. Each row is evaluated once. -/
def MomentBatch.mapFieldsTo (b : MomentBatch) (s : MomentInputSchema)
    (hd : s.discrete = b.schema.discrete) (f : Nat → Array FloatArray) : MomentBatch :=
  let width := s.numericWidth
  let cols := Array.ofFn fun j : Fin width => momentColumn s.fields j.val
  let rows := Array.ofFn fun i : Fin b.n => f i.val
  let buf := FloatArray.mk (Array.ofFn fun k : Fin (b.n*width) =>
    let row := rows[k.val/width]!
    let (i,j) := cols[k.val%width]!
    momentRowCoordinate (momentField row i) j)
  { n := b.n, schema := s, discrete := b.discrete,
    numeric := ⟨buf,by
      change (Array.ofFn _).size = _
      simp [TorchLean.Shape.size,width]⟩,
    aligned := b.aligned, roles := by rw [hd]; exact b.roles }

theorem MomentBatch.mapFieldsTo_fieldsAt (b : MomentBatch) (s : MomentInputSchema)
    (hd : s.discrete = b.schema.discrete) (f : Nat → Array FloatArray)
    (i : Nat) (hi : i < b.n) (hsize : (f i).size = s.fields.length)
    (hwidth : ∀ k : Fin s.fields.length, (momentField (f i) k.val).size = s.fields[k]) :
    (b.mapFieldsTo s hd f).fieldsAt i = f i := by
  apply Array.ext
  · simpa [MomentBatch.fieldsAt,MomentBatch.mapFieldsTo,momentFieldsAt,MomentInputSchema.fieldSlices_eq] using hsize.symm
  · intro k hk hkr
    have hkl : k < s.fields.length := hsize ▸ hkr
    let field : Fin s.fields.length := ⟨k,hkl⟩
    change ((momentFieldsAt s.fieldSlices (b.mapFieldsTo s hd f).numeric.buffer
      (i*s.numericWidth))[k]'hk) = _
    have hw := hwidth field
    rw [show (f i)[k] = momentField (f i) k from
      (by simp [momentField,Array.getElem?_eq_getElem hkr])]
    simp only [momentFieldsAt,Array.getElem_map,MomentInputSchema.fieldSlices_eq,Array.getElem_ofFn]
    apply congrArg FloatArray.mk
    apply Array.ext
    · change (Array.ofFn _).size = (momentField (f i) k).data.size
      rw [Array.size_ofFn,Array.getElem_ofFn]
      exact hw.symm
    · intro j hj hj'
      have hjw : j < s.fields[field] := hw ▸ hj'
      let col := (s.fields.take k).sum+j
      let w := s.numericWidth
      have hc : col < w := momentSlice_lt s.fields field j hjw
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
      change (show FloatArray from (b.mapFieldsTo s hd f).numeric.buffer)[i*w+col]! = _
      let buf : FloatArray := (b.mapFieldsTo s hd f).numeric.buffer
      have hb : i*w+col < buf.size := by
        change i*w+col < (Array.ofFn _).size
        rwa [Array.size_ofFn]
      rw [getElem!_pos buf _ hb]
      change (Array.ofFn _)[i*w+col]'(by simpa only [Array.size_ofFn] using hidx) = _
      rw [Array.getElem_ofFn]
      rw [hdiv,hmod]
      have hrow : (Array.ofFn (fun r : Fin b.n => f r.val))[i]! = f i := by
        rw [getElem!_pos _ _ (by simpa only [Array.size_ofFn] using hi),Array.getElem_ofFn]
      have hcol : (Array.ofFn (fun c : Fin w => momentColumn s.fields c.val))[col]! = (k,j) := by
        rw [getElem!_pos _ _ (by simpa only [Array.size_ofFn] using hc),Array.getElem_ofFn]
        exact momentColumn_slice s.fields field j hjw
      rw [hrow,hcol]
      change momentRowCoordinate (momentField (f i) k) j = _
      change ((momentField (f i) k).get? j).getD 0 = _
      rw [FloatArray.get?,dite_eq_left (show j < (momentField (f i) k).size from hj')]
      rfl

/-! ## Bounds read only keys -/

theorem momentGroupCount_map (g : MomentKeyedRow → MomentKeyedRow) (hg : ∀ r, (g r).1 = r.1)
    (lanes : List Nat) (D : List MomentKeyedRow) (r : MomentKeyedRow) :
    momentGroupCount lanes (D.map g) (g r) = momentGroupCount lanes D r := by
  simp [momentGroupCount,List.countP_map,Function.comp_def,hg]

theorem momentGroupsTouched_map (g : MomentKeyedRow → MomentKeyedRow) (hg : ∀ r, (g r).1 = r.1)
    (lanes : List Nat) (D : List MomentKeyedRow) :
    momentGroupsTouched lanes (D.map g) = momentGroupsTouched lanes D := by
  simp [momentGroupsTouched,List.map_map,Function.comp_def,hg]

theorem momentBoundsHold_map (g : MomentKeyedRow → MomentKeyedRow) (hg : ∀ r, (g r).1 = r.1)
    {bs : List MomentBound} {D : List MomentKeyedRow} (h : momentBoundsHold bs D) :
    momentBoundsHold bs (D.map g) := by
  intro q hq
  obtain ⟨hp,ht⟩ := h q hq
  refine ⟨fun k hk r hr => ?_, fun k hk => ?_⟩
  · obtain ⟨r',hr',rfl⟩ := List.mem_map.mp hr
    rw [momentGroupCount_map g hg]
    exact hp k hk r' hr'
  · rw [momentGroupsTouched_map g hg]
    exact ht k hk

theorem MomentBoundsClose.map (g : MomentKeyedRow → MomentKeyedRow) (hg : ∀ r, (g r).1 = r.1)
    {x y : List MomentKeyedRow} {bs : List MomentBound} (h : MomentBoundsClose x y bs) :
    MomentBoundsClose (x.map g) (y.map g) bs := by
  obtain ⟨c,a,b,hx,hy,hh,he⟩ := h
  refine ⟨c.map g, a.map g, b.map g, ?_, ?_, ?_, ?_⟩
  · simpa [List.map_append] using hx.map g
  · simpa [List.map_append] using hy.map g
  · simpa [List.map_append] using momentBoundsHold_map g hg hh
  · intro q hq hex r hr s hs
    rw [← List.map_append] at hr
    obtain ⟨r',hr',rfl⟩ := List.mem_map.mp hr
    obtain ⟨s',hs',rfl⟩ := List.mem_map.mp hs
    rw [hg, hg]
    exact he q hq hex r' hr' s' hs'

/-! ## The table map -/

/-- The schema of a table whose numeric fields are `target`'s, with the same keys. -/
def MomentTableDomain.retarget (d : MomentTableDomain) (target : MomentFieldDomain) : MomentTableDomain :=
  { d with schema := { d.schema with fields := target.fields.toList.map (·.width) }, row := target }

/-- Rewrite each row's fields with a map that reads the row's design (its
    factor keys and fields), keeping all keys. The map is the identity on bounds. -/
def MomentTableDomain.mapRows (d : MomentTableDomain) (target : MomentFieldDomain)
    (f : MomentKeyedRow → Array FloatArray)
    (valid : ∀ x, Domain.member d.row x.2 → Domain.member target (f x)) :
    Transformation MomentTableDomain MomentBoundsDistance MomentTableDomain MomentBoundsDistance := by
  let d' := d.retarget target
  have hd : d'.schema.discrete = d.schema.discrete := rfl
  let apply (b : MomentBatch) : MomentBatch :=
    if h : b.schema.discrete = d.schema.discrete then
      b.mapFieldsTo d'.schema (hd.trans h.symm) fun i => f (b.designAt d.schema i)
    else b
  have fields (b : MomentBatch) (hb : Domain.member d b) (i : Nat) (hi : i < b.n) :
      (apply b).fieldsAt i = f (b.designAt d.schema i) := by
    have hs : b.schema.discrete = d.schema.discrete := congrArg _ hb.1
    have hv := valid (b.designAt d.schema i) (hb.2.2.1 i (List.mem_range.mpr hi))
    simp only [apply, dite_eq_left hs]
    apply MomentBatch.mapFieldsTo_fieldsAt _ _ _ _ _ hi
    · simpa [d', MomentTableDomain.retarget] using hv.1
    · intro k
      have hk : k.val < target.fields.size := by
        simpa [d', MomentTableDomain.retarget] using k.isLt
      have h1 := (hv.2 ⟨k.val, hk⟩).1
      have h2 : momentField (f (b.designAt d.schema i)) k.val =
          (f (b.designAt d.schema i))[k.val]'(hv.1 ▸ hk) := by
        simp [momentField, Array.getElem?_eq_getElem (hv.1 ▸ hk)]
      have h3 : d'.schema.fields[k] = target.fields[k.val].width := by
        change (target.fields.toList.map (·.width))[k.val]'(by simpa [d', MomentTableDomain.retarget] using k.isLt) = _
        simp
      rw [h3]; exact h1
  have keys (b : MomentBatch) (hb : Domain.member d b) :
      (apply b).keyedRows = b.keyedRows.map fun r =>
        (r.1, f (d.schema.discrete.zipIdx.map (fun (kind,j) =>
          if kind == .factor then (r.1[j]?).getD 0 else 0), r.2)) := by
    have hs : b.schema.discrete = d.schema.discrete := congrArg _ hb.1
    have hn : (apply b).n = b.n := by simp [apply, dite_eq_left hs, MomentBatch.mapFieldsTo]
    simp only [MomentBatch.keyedRows, List.map_map, hn]
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    simp only [Function.comp_def, MomentBatch.keyedAt]
    rw [fields b hb i hi']
    simp [apply, dite_eq_left hs, MomentBatch.mapFieldsTo, MomentBatch.designAt, MomentBatch.keyAt_eq,
      MomentBatch.keyedAt]
  exact .ofPure d .unit d' .unit apply id trivial trivial
    (fun b hb => by
      have hs : b.schema.discrete = d.schema.discrete := congrArg _ hb.1
      obtain ⟨hsch,hn,hr,hv⟩ := hb
      have hk := keys b ⟨hsch,hn,hr,hv⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [apply, dite_eq_left hs, MomentBatch.mapFieldsTo, d', MomentTableDomain.retarget]
      · simpa [apply, dite_eq_left hs, MomentBatch.mapFieldsTo, d', MomentTableDomain.retarget] using hn
      · intro i hi
        have hi' : i < b.n := by
          simpa [apply, dite_eq_left hs, MomentBatch.mapFieldsTo] using List.mem_range.mp hi
        rw [fields b ⟨hsch,hn,hr,hv⟩ i hi']
        exact valid (b.designAt d.schema i) (hr i (List.mem_range.mpr hi'))
      · intro v hvm
        have hn' : (apply b).n = b.n := by simp [apply, dite_eq_left hs, MomentBatch.mapFieldsTo]
        have hkey : ∀ i, ((apply b).keyedAt i).1 = (b.keyedAt i).1 := by
          intro i; simp [apply, dite_eq_left hs, MomentBatch.mapFieldsTo, MomentBatch.keyedAt]
        have := hv v hvm
        unfold MomentInvariant.Holds at this ⊢
        simp only [hn', hkey]
        exact this)
    (fun x y bs hx hy h => by
      change MomentBoundsClose (apply x).keyedRows (apply y).keyedRows bs
      rw [keys x hx, keys y hy]
      exact h.map (fun r => (r.1, f (d.schema.discrete.zipIdx.map (fun (kind,j) =>
        if kind == .factor then (r.1[j]?).getD 0 else 0), r.2))) (fun _ => rfl))

end OpenDP
