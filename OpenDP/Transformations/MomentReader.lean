module

public import OpenDP.Transformations.MomentStatCompiler

@[expose] public section

/-!
# One reader for moment releases

MOMENT_MODEL_DESIGN.md, "One release and one reader", stage 4.

A release is one record: blocks of physical coordinates (their symbolic
requests, gains folded in), each with its draw and Gaussian scale; the
rewrite the blocks were compiled under, as data; and the visible columns.

**The read.** Given a rational combination of terms, rewrite it as the blocks
were rewritten, express it over the visible columns by exact elimination
with the least noise variance over the identities among the columns
(search, untrusted), check the weights for every interpretation of the atoms
(`certifyMomentStatView?`), decode exactly only the columns it uses, and
return the value and the noise variance σ² Σ (combined weight)². The search
data (`MomentRelease.search`: identities, variances, inverse Gram matrix) is
computed once per release and passed to each read. A read fails
only when the request is outside the visible span or a column it uses is not
finite.

* `MomentReading.sound`: the rewritten request equals the weighted columns on
  every table.
* `MomentRelease.read_value`: the value is the weighted exact decode.
* `MomentRelease.readJoint_spec`: a joint read is the reads of its requests;
  `momentJointCovariance` is their noise covariance.
* `MomentRelease.project_columns`: a projection exposes only kept columns.
* `MomentRelease.ofBlocks_read`: on member tables, a release of blocks
  compiled on one row map reads the request's value plus the weighted noise
  of the columns used. Blocks on different row maps are separate releases.
-/

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-- One block: compiled physical coordinates, their draw and Gaussian scale. -/
structure MomentReleaseBlock where
  physical : Array MomentStatRequest
  draw : FloatArray
  scale : Rat

/-- A release: blocks compiled under one rewrite, and the visible columns as
    (block, coordinate) pairs, all of them when absent. A pair listed twice
    is one column. -/
structure MomentRelease where
  cols : List (List Nat) := []
  slices : List (List Nat × List (List Nat)) := []
  blocks : List MomentReleaseBlock
  visible : Option (List (Nat × Nat)) := none

/-- A visible column: where it lives, its symbolic request, draw and scale. -/
structure MomentReleaseColumn where
  block : Nat
  index : Nat
  request : MomentStatRequest
  draw : Float
  scale : Rat

def MomentRelease.columns (R : MomentRelease) : Array MomentReleaseColumn :=
  let all := R.blocks.zipIdx.flatMap fun (b,i) => (List.range b.physical.size).map fun j => (i,j)
  ((R.visible.getD all).dedup.filterMap fun (i,j) => do
    let b ← R.blocks[i]?
    let r ← b.physical[j]?
    let x ← b.draw.data[j]?
    return ⟨i,j,r,x,b.scale⟩).toArray

def MomentRelease.requests (R : MomentRelease) : Array MomentStatRequest := R.columns.map (·.request)

def MomentRelease.rewrite (R : MomentRelease) (r : MomentStatRequest) : MomentStatRequest :=
  momentApplySlices R.slices (r.hot R.cols)

/-- The exact value of a visible column's draw, if finite. -/
def MomentRelease.columnValue? (R : MomentRelease) (i : Nat) : Option Rat :=
  R.columns[i]?.bind (decodeFloat ·.draw)

/-- Search only: weights over the visible columns from exact elimination with
    the columns as seeds. Every seed stays a column, so a request inside their
    span decodes over seed indices; outside it, it becomes a new pivot. -/
def MomentRelease.solve? (R : MomentRelease) (r : MomentStatRequest) : Option (List (Nat × Rat)) :=
  let cs := R.requests
  let (physical,rows) := proposeMomentStatViews #[R.rewrite r] cs
  if physical.size == cs.size then (rows[0]?).map (·.filter (·.2 != 0)) else none

/-- The noise covariance of two reads with weights `u` and `v` over the
    columns: Σ over columns of σ² times the two combined weights. Columns
    carry independent noise; weights on one column combine first. -/
def momentReadCovariance (cols : Array MomentReleaseColumn) (u v : List (Nat × Rat)) : Rat :=
  ((u.map (·.1) ++ v.map (·.1)).dedup.map fun i =>
    ((cols[i]?.map (·.scale)).getD 0)^2 *
      ((u.filter (·.1 == i)).map (·.2)).sum * ((v.filter (·.1 == i)).map (·.2)).sum).sum

/-- The noise variance of a read: its covariance with itself. -/
def momentReadVariance (cols : Array MomentReleaseColumn) (ws : List (Nat × Rat)) : Rat :=
  momentReadCovariance cols ws ws

/-- A checked read: the certified view of the rewritten request over the
    visible columns, its value and its noise variance. -/
structure MomentReading (R : MomentRelease) (r : MomentStatRequest) where
  view : CertifiedMomentStatView R.requests (R.rewrite r)
  value : Rat
  variance : Rat

def MomentReading.weights {R : MomentRelease} {r : MomentStatRequest} (x : MomentReading R r) :
    List (Nat × Rat) :=
  x.view.weights.map fun w => (w.1.val,w.2)

/-! ## Minimum-variance weights (search) -/

/-- Search only: a basis of the identities among the visible columns, each a
    combination of columns that is zero for every interpretation of the
    atoms. A column that elimination reduces to zero gives one. -/
def MomentRelease.nullSpace (R : MomentRelease) : List (List (Nat × Rat)) := Id.run do
  let cs := R.requests.map (List.map MomentStatTerm.representative)
  let mut pivots : Array (MomentPairPivot MomentTermAtom) := #[]
  let mut nulls : List (List (Nat × Rat)) := []
  for j in [:cs.size] do
    -- invariant: p is the combination ws of the columns, reduced
    let mut p := momentCollectMonomials (MomentStatRequest.terms cs[j]! 1)
    let mut ws : List (Nat × Rat) := [(j,1)]
    for pivot in pivots do
      let q := ((p.find? (fun t => t.2 == pivot.atom)).map Prod.fst).getD 0
      if q != 0 then
        p := momentCollectMonomials (p ++ momentPairScale (-q) pivot.polynomial)
        ws := momentPairCompactWeights (ws ++ momentPairWeightScale (-q) pivot.source)
    match p with
    | [] => nulls := nulls ++ [ws]
    | (q,a)::_ => pivots := pivots.push ⟨a,momentPairScale (1/q) p,momentPairWeightScale (1/q) ws⟩
  return nulls

/-- Solutions `X` of the consistent systems `M X = B` by Gauss-Jordan
    elimination, free variables zero; `B` and `X` are given by rows. -/
def momentSolveExact (M B : Array (Array Rat)) : Array (Array Rat) := Id.run do
  let k := M.size
  let w := k + ((B[0]?.map (·.size)).getD 0)
  let mut A : Array (Array Rat) := (List.range k).toArray.map fun i => M[i]! ++ B[i]!
  let mut pivotCols : Array (Nat × Nat) := #[]
  let mut r := 0
  for c in [:k] do
    match (List.range k).find? (fun i => r ≤ i && (A[i]!)[c]! != 0) with
    | none => pure ()
    | some i =>
      let rowI := A[i]!
      A := (A.set! i A[r]!).set! r rowI
      let piv := (A[r]!)[c]!
      A := A.set! r (A[r]!.map (· / piv))
      for i2 in [:k] do
        if i2 != r then
          let f := (A[i2]!)[c]!
          if f != 0 then
            let pivotRow := A[r]!
            A := A.set! i2 ((List.range w).toArray.map fun j => (A[i2]!)[j]! - f*pivotRow[j]!)
      pivotCols := pivotCols.push (r,c)
      r := r + 1
  let mut X := Array.replicate k (Array.replicate (w-k) (0 : Rat))
  for (row,c) in pivotCols do
    X := X.set! c ((A[row]!).extract k w)
  return X

/-- Search data of a release, computed once: the identities among its columns
    (dense), the noise variance of each column and the inverse Gram matrix of
    the identities under that variance. -/
structure MomentSearch where
  identities : Array (Array Rat)
  variances : Array Rat
  gramInverse : Array (Array Rat)

def MomentRelease.search (R : MomentRelease) : MomentSearch :=
  let m := R.columns.size
  let s2 : Array Rat := R.columns.map (·.scale^2)
  let dense (ws : List (Nat × Rat)) : Array Rat :=
    ws.foldl (fun a (i,q) => a.modify i (· + q)) (Array.replicate m 0)
  let N := R.nullSpace.toArray.map dense
  let dot (u v : Array Rat) : Rat := ((List.range m).map fun j => s2[j]!*u[j]!*v[j]!).sum
  let k := N.size
  let I := (List.range k).toArray.map fun i => (List.range k).toArray.map fun j => if i == j then (1 : Rat) else 0
  ⟨N,s2,momentSolveExact (N.map fun u => N.map fun v => dot u v) I⟩

/-- Search only: among the weights `w0 + N c` that give the same statistic,
    the ones with least noise variance Σ σⱼ² wⱼ² (generalized least squares
    over the known identities). -/
def MomentSearch.minimize (S : MomentSearch) (w0 : List (Nat × Rat)) : List (Nat × Rat) :=
  if S.identities.isEmpty then w0 else
  let N := S.identities
  let g : Array Rat := N.map fun u => -(w0.map fun (j,q) => S.variances[j]!*u[j]!*q).sum
  let c := S.gramInverse.map fun row => ((List.range g.size).map fun b => row[b]!*g[b]!).sum
  let m := S.variances.size
  let w := w0.foldl (fun a (i,q) => a.modify i (· + q)) (Array.replicate m (0 : Rat))
  let w' := (List.range m).map fun j => w[j]! + ((List.range N.size).map fun a => c[a]!*(N[a]!)[j]!).sum
  (w'.zipIdx.filter (·.1 != 0)).map fun (q,j) => (j,q)

/-- The checked weights of a read: the minimum-variance proposal if it checks,
    otherwise the first solution. -/
def MomentRelease.checked? (R : MomentRelease) (S : MomentSearch) (r : MomentStatRequest) :
    Option (CertifiedMomentStatView R.requests (R.rewrite r)) := do
  let ws ← R.solve? r
  (certifyMomentStatView? R.requests (R.rewrite r) (S.minimize ws)).orElse fun _ =>
    certifyMomentStatView? R.requests (R.rewrite r) ws

/-- **The read operation.** `S` is search data, normally `R.search` computed
    once per release; any `S` gives a sound read. -/
def MomentRelease.read? (R : MomentRelease) (S : MomentSearch) (r : MomentStatRequest) :
    Option (MomentReading R r) := do
  let view ← R.checked? S r
  let zs ← view.weights.mapM fun w => (R.columnValue? w.1.val).map (w.2 * ·)
  return ⟨view,zs.sum,momentReadVariance R.columns (view.weights.map fun w => (w.1.val,w.2))⟩

theorem MomentReading.sound {R : MomentRelease} {r : MomentStatRequest} (x : MomentReading R r)
    {n : Nat} (d : MomentTermData n) :
    (R.rewrite r).value d = (x.view.weights.map fun w => w.2 * R.requests[w.1.val].value d).sum :=
  x.view.sound d

private theorem mapM_sum {α : Type} (l : List α) (f : α → Option Rat) (zs : List Rat)
    (h : l.mapM f = some zs) : (∀ a ∈ l, (f a).isSome) ∧ zs.sum = (l.map fun a => (f a).getD 0).sum := by
  induction l generalizing zs with
  | nil => simp at h; subst h; simp
  | cons a l ih =>
    cases ha : f a <;> cases hl : l.mapM f <;> simp [List.mapM_cons,ha,hl] at h
    subst h
    obtain ⟨h1,h2⟩ := ih _ hl
    refine ⟨?_,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · simp [ha]
      · exact h1 b hb
    · simp [ha,h2]

/-- The value is the weighted exact decode of the columns used, each finite;
    the variance is σ² times the combined squared weights. -/
theorem MomentRelease.read_value (R : MomentRelease) (S : MomentSearch) (r : MomentStatRequest) {x : MomentReading R r}
    (h : R.read? S r = some x) :
    (∀ w ∈ x.weights, (R.columnValue? w.1).isSome) ∧
    x.value = (x.weights.map fun w => w.2 * (R.columnValue? w.1).getD 0).sum ∧
    x.variance = momentReadVariance R.columns x.weights := by
  unfold read? at h
  cases hv : R.checked? S r with
  | none => simp [hv] at h
  | some view =>
    simp only [hv,Option.bind_eq_bind,Option.bind_some] at h
    cases hz : view.weights.mapM (fun w => (R.columnValue? w.1.val).map (w.2 * ·)) with
    | none => simp [hz] at h
    | some zs =>
      simp only [hz,Option.bind_some,Option.pure_def,Option.some.injEq] at h
      subst h
      obtain ⟨h1,h2⟩ := mapM_sum _ _ zs hz
      refine ⟨?_,?_,rfl⟩
      · intro w hw
        obtain ⟨w',hw',rfl⟩ := List.mem_map.mp hw
        simpa using h1 w' hw'
      · simp only [MomentReading.weights,List.map_map]
        rw [h2]
        congr 1
        apply List.map_congr_left
        intro w _
        cases hc : R.columnValue? w.1.val <;> simp [hc]

/-! ## Joint reads and projection -/

/-- **Joint read.** Read each request at minimum variance; return the values
    and weights in order. `momentJointCovariance` gives their noise
    covariance. Reading each request separately loses nothing: the
    minimum-variance weights of every combination of the requests are the same
    combination of their minimum-variance weights. -/
def MomentRelease.readJoint? (R : MomentRelease) (S : MomentSearch) (rs : List MomentStatRequest) :
    Option (List (Rat × List (Nat × Rat))) :=
  rs.mapM fun r => (R.read? S r).map fun x => (x.value,x.weights)

/-- The noise covariance matrix of a joint read. -/
def momentJointCovariance (cols : Array MomentReleaseColumn) (xs : List (Rat × List (Nat × Rat))) :
    List (List Rat) :=
  xs.map fun a => xs.map fun b => momentReadCovariance cols a.2 b.2

/-- Each entry of a joint read is the read of its request. -/
theorem MomentRelease.readJoint_spec (R : MomentRelease) (S : MomentSearch) {rs : List MomentStatRequest}
    {xs : List (Rat × List (Nat × Rat))} (h : R.readJoint? S rs = some xs) :
    List.Forall₂ (fun r a => ∃ x : MomentReading R r, R.read? S r = some x ∧ a = (x.value,x.weights)) rs xs := by
  induction rs generalizing xs with
  | nil => simp [readJoint?] at h; subst h; exact .nil
  | cons r rs ih =>
    simp only [readJoint?,List.mapM_cons] at h
    cases hr : R.read? S r with
    | none => simp [hr] at h
    | some x =>
      cases ht : rs.mapM (fun r => (R.read? S r).map fun x => (x.value,x.weights)) with
      | none => simp [hr,ht] at h
      | some ys =>
        simp [hr,ht] at h
        subst h
        exact .cons ⟨x,hr,rfl⟩ (ih ht)

/-- **Projection.** The release exposing only the kept (block, coordinate)
    pairs among its visible ones. -/
def MomentRelease.project (R : MomentRelease) (keep : List (Nat × Nat)) : MomentRelease :=
  let all := R.blocks.zipIdx.flatMap fun (b,i) => (List.range b.physical.size).map fun j => (i,j)
  {R with visible := some ((R.visible.getD all).filter (keep.contains ·))}

/-- A projection's columns are kept pairs. -/
theorem MomentRelease.project_columns (R : MomentRelease) (keep : List (Nat × Nat))
    (c : MomentReleaseColumn) (hc : c ∈ (R.project keep).columns.toList) : (c.block,c.index) ∈ keep := by
  simp only [columns,project,Option.getD_some] at hc
  obtain ⟨⟨i,j⟩,hm,hx⟩ := List.mem_filterMap.mp hc
  have hk := (List.mem_filter.mp (List.mem_dedup.mp hm)).2
  simp only [Option.bind_eq_bind] at hx
  cases hb : R.blocks[i]? <;> simp [hb] at hx
  rename_i b
  cases hr : b.physical[j]? <;> simp [hr] at hx
  cases hd : b.draw.data[j]? <;> simp [hd] at hx
  subst hx
  simpa using hk

/-- On any table data the rewrite is exact on, a read's value is the
    request's value plus the weighted differences of the columns used from
    their requests' values on that data. -/
theorem MomentRelease.read_noise (R : MomentRelease) (S : MomentSearch) (r : MomentStatRequest)
    {x : MomentReading R r} (h : R.read? S r = some x) {n : Nat} (D : MomentTermData n)
    (hrw : (R.rewrite r).value D = r.value D) :
    x.value = r.value D +
      (x.view.weights.map fun w => w.2 * ((R.columnValue? w.1.val).getD 0 - R.requests[w.1.val].value D)).sum := by
  obtain ⟨_,hv,_⟩ := read_value _ S r h
  have hs := hrw.symm.trans (x.sound D)
  rw [hv,hs,← List.sum_map_add]
  simp only [MomentReading.weights,List.map_map]
  congr 1
  apply List.map_congr_left
  intro w _
  simp only [Function.comp_apply]
  ring

/-! ## Releases of compiled programs -/

/-- The compiler keeps the row map it was given. -/
theorem compileMomentTable?_rows {d : MomentTableDomain} {f : MomentFieldDomain}
    {m : MomentBatchRowMap d.schema d.row f} {ind : MomentIndicators m} {logical : Array MomentStatRequest}
    {allocation : Option MomentPairAllocation} {p : MomentTableProgram d logical}
    (h : compileMomentTable? d m ind logical allocation = some p) : ∀ b, d.rows p.map b = d.rows m b := by
  unfold compileMomentTable? at h
  simp only [Option.bind_eq_bind, Option.pure_def, guard] at h
  repeat' split at h
  all_goals try (simp at h; done)
  simp only [Option.bind_some] at h
  obtain ⟨layout,-,h⟩ := Option.bind_eq_some_iff.mp h
  repeat' split at h
  all_goals try (simp at h; done)
  cases h; intro b; rfl

/-- One released block of a compiled program whose rows are those of the row
    map `m`, with its draw and Gaussian scale. Blocks of one release share
    `m`: a column measures its request on those rows and nothing else. -/
structure MomentTableBlock (d : MomentTableDomain) {f : MomentFieldDomain}
    (m : MomentBatchRowMap d.schema d.row f) where
  logical : Array MomentStatRequest
  program : MomentTableProgram d logical
  rows_eq : ∀ b, d.rows program.map b = d.rows m b
  draw : FloatArray
  scale : Rat

/-- Compile a block on the row map `m`, before its draw. -/
def MomentTableBlock.compile? (d : MomentTableDomain) {f : MomentFieldDomain}
    (m : MomentBatchRowMap d.schema d.row f) (ind : MomentIndicators m) (logical : Array MomentStatRequest)
    (allocation : Option MomentPairAllocation := none) :
    Option {p : MomentTableProgram d logical // ∀ b, d.rows p.map b = d.rows m b} :=
  match h : compileMomentTable? d m ind logical allocation with
  | some p => some ⟨p,compileMomentTable?_rows h⟩
  | none => none

/-- The release of blocks on one row map; the first block's rewrite is the
    release's. -/
def MomentRelease.ofBlocks {d : MomentTableDomain} {f : MomentFieldDomain}
    {m : MomentBatchRowMap d.schema d.row f} : List (MomentTableBlock d m) → MomentRelease
  | [] => {blocks := []}
  | p :: bs =>
    { cols := p.program.cols
      slices := p.program.slices
      blocks := (p :: bs).map fun q => ⟨q.program.layout.physical,q.draw,q.scale⟩ }

/-- The noiseless value of coordinate `j` of block `i` on the batch `b`: the
    ideal coordinate its program's transformation is released around. -/
def MomentTableBlock.exact {d : MomentTableDomain} {f : MomentFieldDomain}
    {m : MomentBatchRowMap d.schema d.row f} (bs : List (MomentTableBlock d m)) (b : MomentBatch) (i j : Nat) : Rat :=
  match bs[i]? with
  | some q => if h : j < q.program.layout.physical.size then
      momentStatExact d q.program.map q.program.layout.physical b ⟨j,h⟩ else 0
  | none => 0

theorem MomentRelease.ofBlocks_visible {d : MomentTableDomain} {f : MomentFieldDomain}
    {m : MomentBatchRowMap d.schema d.row f} (bs : List (MomentTableBlock d m)) :
    (ofBlocks bs).visible = none ∧
      (ofBlocks bs).blocks = bs.map fun q => ⟨q.program.layout.physical,q.draw,q.scale⟩ := by
  cases bs <;> simp [ofBlocks]

/-- Each column of a release of blocks measures, on the rows of `m`, the
    noiseless coordinate of its own block. -/
theorem MomentRelease.ofBlocks_column {d : MomentTableDomain} {f : MomentFieldDomain}
    {m : MomentBatchRowMap d.schema d.row f} (bs : List (MomentTableBlock d m)) (b : MomentBatch)
    (c : MomentReleaseColumn) (hc : c ∈ (ofBlocks bs).columns.toList) :
    c.request.value (MomentTermData.ofRows (d.rows m b)) = MomentTableBlock.exact bs b c.block c.index := by
  obtain ⟨hv,hb⟩ := ofBlocks_visible bs
  simp only [columns,hv,hb,Option.getD_none] at hc
  obtain ⟨⟨i,j⟩,_,hx⟩ := List.mem_filterMap.mp hc
  simp only [Option.bind_eq_bind] at hx
  cases hq : bs[i]? with
  | none => simp [hq] at hx
  | some q =>
    simp only [List.getElem?_map,hq,Option.map_some,Option.bind_some] at hx
    cases hr : q.program.layout.physical[j]? with
    | none => simp [hr] at hx
    | some r =>
      cases hd : q.draw.data[j]? <;> simp [hr,hd] at hx
      subst hx
      obtain ⟨hj,rfl⟩ := Array.getElem?_eq_some_iff.mp hr
      simp only [MomentTableBlock.exact,hq,hj,dite_true]
      rw [← q.rows_eq b]
      rfl

/-- **Reader soundness.** On a member table, a successful read of a release of
    blocks on one row map returns the request's value plus the weighted noise
    of the columns it used: each column's decoded draw minus the noiseless
    coordinate of its own block. -/
theorem MomentRelease.ofBlocks_read {d : MomentTableDomain} {f : MomentFieldDomain}
    {m : MomentBatchRowMap d.schema d.row f} (p : MomentTableBlock d m) (bs : List (MomentTableBlock d m))
    (S : MomentSearch) (r : MomentStatRequest) {x : MomentReading (ofBlocks (p :: bs)) r}
    (h : (ofBlocks (p :: bs)).read? S r = some x) {b : MomentBatch} (hb : Domain.member d b) :
    x.value = r.value (MomentTermData.ofRows (d.rows m b)) +
      (x.weights.map fun w => w.2 *
        (((ofBlocks (p :: bs)).columnValue? w.1).getD 0 -
          (((ofBlocks (p :: bs)).columns[w.1]?).elim 0 fun c =>
            MomentTableBlock.exact (p :: bs) b c.block c.index))).sum := by
  have hrw : (ofBlocks (p :: bs)).rewrite r = p.program.rewrite r := by
    rw [p.program.rewrite_eq]; rfl
  have hs : ((ofBlocks (p :: bs)).rewrite r).value (MomentTermData.ofRows (d.rows m b)) =
      r.value (MomentTermData.ofRows (d.rows m b)) := by
    rw [hrw,← p.rows_eq b]; exact p.program.rewrite_sound b hb r
  rw [read_noise _ S r h _ hs]
  congr 1
  simp only [MomentReading.weights,List.map_map]
  congr 1
  apply List.map_congr_left
  intro w _
  simp only [Function.comp_apply]
  have hk : w.1.val < (ofBlocks (p :: bs)).columns.size := by
    have := w.1.isLt; simpa [requests] using this
  rw [Array.getElem?_eq_getElem hk]
  simp only [Option.elim_some]
  rw [← ofBlocks_column (p :: bs) b _ (Array.mem_toList_iff.mpr (Array.getElem_mem hk))]
  simp [requests]

/-- The release of one compiled program. -/
def MomentRelease.ofProgram {d : MomentTableDomain} {logical : Array MomentStatRequest}
    (p : MomentTableProgram d logical) (draw : FloatArray) (scale : Rat) : MomentRelease :=
  ofBlocks [(⟨logical,p,fun _ => rfl,draw,scale⟩ : MomentTableBlock d p.map)]

end OpenDP
