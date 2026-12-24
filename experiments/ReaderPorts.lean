import OpenDP

/-!
Stage 4 step 4: the projection and refit fixtures of
`tests/moment_pair_compiler.lean`, answered by the one read operation.

Each port compiles the fixture's statistics on the moment table, releases
them, and answers the old consumer's reads by `MomentRelease.read?`: the old
consumer asks for its logical statistics by index, and each index is read
from the new release. Checks: the values, the states the old consumer
computes from them, the variance at equal privacy against the old
selection, and which reads are unavailable.

Run with `lake env lean experiments/ReaderPorts.lean`.
-/

open OpenDP OpenDP.Dynamic

namespace ReaderPorts

/-! ## Frozen oracle: values computed by the old modules on 2026-12-23 before stage 7 deleted them

* `mixed*`, `panel*`, `select*`: the old mixed layout (`ffiMakeMixedFitLayout`
  on the person fixture, site intercept, panel 7, gain 1 or 0.5):
  its logical statistics (`mixedEqualityRequests` of `MixedFitLayout.workload? 2`),
  the priority rows of the gain allocation (`slotIndex.tSlot`/`tStride`),
  the old map at distance 1 and the old decoder rows (`fitPlanRows?`); the
  panel selections (`mixedPanelSelection?` masks 6 and 4: `requests?`, decoder
  rows, `panel`); and `MixedFitLayout.select?` (no intercept, no blocks) with
  the submodel's logical statistics.
* `states*`, `grouped{Reads,Slopes,BadReads,BadAvailable}`: the states the old
  consumer (`groupedPanelStatesValue?`, slopes via `linearState?`) computed
  from the new reads, together with the reads they were computed from; the
  experiment checks its reads are still those before using the states.
* `row*`: the old row fit of y1 ~ x and y2 ~ x (`bindFitSingletonProducts?`
  logical statistics, `ffiMakeFitLayout` decoder rows and map at distance 1,
  `summaryReader.select` of y2 ~ x).
* `grouped{Requests,PooledRequests}`: `GroupedLinearLayout.requests?` (panel 7, pooled).
* `clip*`: the old clipped/plain `FitPlanLayout` logical statistics and the
  clip's terms and configuration (`FitRowBlock.workload?` mapping).
* `perfLogical`: workload 2h's logical statistics. -/

def mixedLogical : List MomentPairRequest :=
  [[⟨(.key 0),.all,[],[],(1 : Rat)⟩],
    [⟨(.key 0),.all,[],[0],(1 : Rat)⟩],
    [⟨(.key 0),.all,[],[1],(1 : Rat)⟩],
    [⟨(.key 0),.all,[0],[0],(1 : Rat)⟩],
    [⟨(.key 0),.all,[0],[1],(1 : Rat)⟩],
    [⟨(.key 0),.all,[1],[1],(1 : Rat)⟩],
    [⟨.singleton,.all,[],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[],[0],(1 : Rat)⟩],
    [⟨.singleton,.all,[],[1],(1 : Rat)⟩],
    [⟨.singleton,.all,[0],[0],(1 : Rat)⟩],
    [⟨.singleton,.all,[0],[1],(1 : Rat)⟩],
    [⟨.singleton,.all,[1],[1],(1 : Rat)⟩],
    [⟨(.key 0),(.key 0),[],[],(1 : Rat)⟩],
    [⟨(.key 0),.singleton,[],[],(1 : Rat)⟩],
    [⟨.singleton,(.key 0),[],[],(1 : Rat)⟩],
    [⟨.singleton,.singleton,[],[],(1 : Rat)⟩],
    [⟨.privacyUnit,.all,[0],[0],(1 : Rat)⟩],
    [⟨.privacyUnit,.all,[0],[1],(1 : Rat)⟩],
    [⟨.privacyUnit,.all,[1],[1],(1 : Rat)⟩]]

def mixedGain1Priority : Option (List Nat) :=
  none

def mixedGain1OldMap : Rat :=
  (1598748472993781568783071573857176997923170862379653003749506448262285000701203148557418629152689212753049784249733457586398160980184994520039926938090978247088153890642391268632319260749434259763841673638974847441617406807422900556076901721385435667563036885274583571290192933665881617016371122855859779998014825162300788513958969762713351143/911538712573752842426782752859677773850199784985792622718146407170887258590638016488952397378652867560324736041925982334382221227214279035483801616582432772011525526217827529506531107381223952764452290715900479586245384485644604244665028634016216141654548674372952638143670597724849760504261340328602898679115567105544128168593021011492864 : Rat)

def mixedGain1OldRows : List (List (Nat × Rat)) :=
  [[(7, (1 : Rat))],
    [(8, (1 : Rat))],
    [(11, (1 : Rat))],
    [(0, (1 : Rat))],
    [(1, (1 : Rat))],
    [(2, (1 : Rat))],
    [(7, (1 : Rat))],
    [(8, (1 : Rat))],
    [(11, (1 : Rat))],
    [(9, (1 : Rat))],
    [(10, (1 : Rat))],
    [(12, (1 : Rat))],
    [(7, (1 : Rat))],
    [(3, (1 : Rat))],
    [(7, (1 : Rat))],
    [(7, (1 : Rat))],
    [(4, (1 : Rat))],
    [(5, (1 : Rat))],
    [(6, (1 : Rat))]]

def panel6Requests : List MomentPairRequest :=
  [[⟨.singleton,.all,[],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[1],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0, 0],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0, 1],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[1, 1],[],(1 : Rat)⟩],
    [⟨.privacyUnit,.all,[0],[0],(1 : Rat)⟩],
    [⟨.privacyUnit,.all,[0],[1],(1 : Rat)⟩],
    [⟨.privacyUnit,.all,[1],[1],(1 : Rat)⟩]]

def mixedGain1Panel6Rows : List (List (Nat × Rat)) :=
  [[(7, (1 : Rat))],
    [(8, (1 : Rat))],
    [(11, (1 : Rat))],
    [(9, (1 : Rat))],
    [(10, (1 : Rat))],
    [(12, (1 : Rat))],
    [(4, (1 : Rat))],
    [(5, (1 : Rat))],
    [(6, (1 : Rat))]]

def panel4Requests : List MomentPairRequest :=
  [[⟨.singleton,.all,[],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[1],[],(1 : Rat)⟩],
    [⟨.privacyUnit,.all,[0],[0],(1 : Rat)⟩],
    [⟨.privacyUnit,.all,[0],[1],(1 : Rat)⟩],
    [⟨.privacyUnit,.all,[1],[1],(1 : Rat)⟩]]

def panel4 : Nat :=
  4

def selectNarrow : List Nat :=
  [9, 10, 11, 15]

def selectTarget : List MomentPairRequest :=
  [[⟨.singleton,.all,[0],[0],(1 : Rat)⟩],
    [⟨.singleton,.all,[0],[1],(1 : Rat)⟩],
    [⟨.singleton,.all,[1],[1],(1 : Rat)⟩],
    [⟨.singleton,.singleton,[],[],(1 : Rat)⟩]]

def mixedGain05Priority : Option (List Nat) :=
  some [6, 7, 8, 9, 10]

def mixedGain05OldMap : Rat :=
  (1595138835089198169204959661720003883721825299972999513510793163739726467938251153737406071266408099208366004280718142854234455231623285609269729467299911222151734987299959057892143946959358479762216161093861817152675542708822702035157933339430163476855916890239468318762946967509403055026533360435909753138716067384681299780968003394762617831/911538712573752842426782752859677773850199784985792622718146407170887258590638016488952397378652867560324736041925982334382221227214279035483801616582432772011525526217827529506531107381223952764452290715900479586245384485644604244665028634016216141654548674372952638143670597724849760504261340328602898679115567105544128168593021011492864 : Rat)

def mixedGain05OldRows : List (List (Nat × Rat)) :=
  [[(7, (2 : Rat))],
    [(8, (2 : Rat))],
    [(11, (2 : Rat))],
    [(0, (1 : Rat))],
    [(1, (1 : Rat))],
    [(2, (1 : Rat))],
    [(7, (2 : Rat))],
    [(8, (2 : Rat))],
    [(11, (2 : Rat))],
    [(9, (2 : Rat))],
    [(10, (2 : Rat))],
    [(12, (1 : Rat))],
    [(7, (2 : Rat))],
    [(3, (1 : Rat))],
    [(7, (2 : Rat))],
    [(7, (2 : Rat))],
    [(4, (1 : Rat))],
    [(5, (1 : Rat))],
    [(6, (1 : Rat))]]

def mixedGain05Panel6Rows : List (List (Nat × Rat)) :=
  [[(7, (2 : Rat))],
    [(8, (2 : Rat))],
    [(11, (2 : Rat))],
    [(9, (2 : Rat))],
    [(10, (2 : Rat))],
    [(12, (1 : Rat))],
    [(4, (1 : Rat))],
    [(5, (1 : Rat))],
    [(6, (1 : Rat))]]

def statesGain1Reads : List (Option Rat) :=
  [some (4 : Rat), some (7 : Rat), some (21 : Rat), some (21 : Rat), some (73 : Rat), some (273 : Rat), some (37/2 : Rat), some (121/2 : Rat), some (401/2 : Rat)]

def statesGain1Slopes : List (Option Float) :=
  [some (Float.ofBits 0x4014000000000000), some (Float.ofBits 0x400e666666666666)]

def statesGain1InterleavedReads : List (Option Rat) :=
  [some (4 : Rat), some (7 : Rat), some (21 : Rat), some (21 : Rat), some (73 : Rat), some (273 : Rat), some (29/2 : Rat), some (93/2 : Rat), some (305/2 : Rat)]

def statesGain1InterleavedSlopes : List (Option Float) :=
  [some (Float.ofBits 0x40104ec4ec4ec4ec), some (Float.ofBits 0x4011555555555555)]

def statesGain05Reads : List (Option Rat) :=
  [some (4 : Rat), some (7 : Rat), some (21 : Rat), some (21 : Rat), some (73 : Rat), some (273 : Rat), some (37/2 : Rat), some (121/2 : Rat), some (401/2 : Rat)]

def statesGain05Slopes : List (Option Float) :=
  [some (Float.ofBits 0x4014000000000000), some (Float.ofBits 0x400e666666666666)]

def rowBoth : List MomentPairRequest :=
  [[⟨.singleton,.all,[0, 0],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0, 1],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0, 2],[],(1 : Rat)⟩]]

def rowWanted : List MomentPairRequest :=
  [[⟨.singleton,.all,[0, 0],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0, 2],[],(1 : Rat)⟩]]

def rowOther : List MomentPairRequest :=
  [[⟨.singleton,.all,[0, 0],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0, 1],[],(1 : Rat)⟩]]

def rowOldRows : List (List (Nat × Rat)) :=
  [[(0, (1 : Rat))],
    [(1, (1 : Rat))],
    [(2, (1 : Rat))]]

def rowOldMap : Rat :=
  (32864739550899445555779367596943812528344301054777787816588237704409211613297880430667656597557097219306080027695951720384672117055413903113404723555167151223690009951144813909278327019990363696735812926244968959047649192531367486876870242473587529837039716847195779994004731435209969097050726666433847633799732540423134667068476611953040759895953902199837578434726795777524133823106761778246877381011777851467682642711848212104310079603081090112281950427508609085110132938859109060516789198113749454916509200557982742560950181608874687771520533870066045020237058111655724814914732483224944213952360441607513017505734532595578400046176198917012628696247246461149138927109075707795790562202709330272260963317188035825366174871/1185904139159912536483254776423556786548572397910533299264329258147564245322315842869830520808461845229485612138380683742897957172100303509402018710314585987740187434377918862953381869459426072574250252772824409882936030222451656384828421076713955563790973205173190603353768610911040186069787321183608012792129034424454336414119612881358692322427179564568788961220736568982685463612363582759374948950047248342793334806826247119297202501310418905840521710333840141096823238303430533383611961506868259081823357035092686042028396528440112310912641067186237781633688935920038581952137876533616954996585431703901601239040326503149356096710654944652743223004661665934276549501777033852880526799861071949104389371717179677557653504 : Rat)

def rowKeep : List Nat :=
  [0, 2]

def groupedRequests : List MomentPairRequest :=
  [[⟨.singleton,.all,[0, 0],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0, 1],[],(1 : Rat)⟩],
    [⟨.privacyUnit,.all,[0],[0],(1 : Rat)⟩],
    [⟨.privacyUnit,.all,[0],[1],(1 : Rat)⟩]]

def groupedPooledRequests : List MomentPairRequest :=
  [[⟨.singleton,.all,[0, 0],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0, 1],[],(1 : Rat)⟩]]

def groupedReads : List (Option Rat) :=
  [some (21 : Rat), some (73 : Rat), some (37/2 : Rat), some (121/2 : Rat)]

def groupedSlopes : List (Option Float) :=
  [some (Float.ofBits 0x400bcf3cf3cf3cf4), some (Float.ofBits 0x4014000000000000), some (Float.ofBits 0x400a2983759f2298)]

def groupedBadReads : List (Option Rat) :=
  [some (21 : Rat), some (73 : Rat), none, some (121/2 : Rat)]

def groupedBadAvailable : List Bool :=
  [true, false, false]

def clipPlainLogical : List MomentPairRequest :=
  [[⟨.singleton,.all,[],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[1],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0, 0],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0, 1],[],(1 : Rat)⟩]]

def clip1Logical : List MomentPairRequest :=
  [[⟨.singleton,.all,[],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[2],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[1],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[2, 2],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[1, 2],[],(1 : Rat)⟩]]

def clip1Terms : List LinearTerm :=
  [[(0, 0)]]

def clip1Config : DesignClip :=
  ⟨(1 : Rat),#[(0 : Rat)],#[(1 : Rat)]⟩

def clip2Logical : List MomentPairRequest :=
  [[⟨.singleton,.all,[],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[2],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[1],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[2, 2],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[1, 2],[],(1 : Rat)⟩]]

def clip2Terms : List LinearTerm :=
  [[(0, 0)]]

def clip2Config : DesignClip :=
  ⟨(2 : Rat),#[(0 : Rat)],#[(1 : Rat)]⟩

def perfLogical : List MomentPairRequest :=
  [[⟨.singleton,.all,[],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[1],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[2],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[3],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[4],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[5],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[6],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[7],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[8],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0, 0],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0, 1],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0, 2],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0, 3],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0, 4],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0, 5],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0, 6],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0, 7],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[1, 1],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[1, 2],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[1, 3],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[1, 4],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[1, 5],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[1, 6],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[1, 7],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[2, 2],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[2, 3],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[2, 4],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[2, 5],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[2, 6],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[2, 7],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[3, 3],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[3, 4],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[3, 5],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[3, 6],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[3, 7],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[4, 4],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[4, 5],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[4, 6],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[4, 7],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[5, 5],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[5, 6],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[5, 7],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[6, 6],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[6, 7],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[7, 7],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[0, 8],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[1, 8],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[2, 8],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[3, 8],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[4, 8],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[5, 8],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[6, 8],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[7, 8],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[8, 8],[],(1 : Rat)⟩]]

structure MixedFrozen where
  priority : Option (List Nat)
  oldMap : Rat
  oldRows : List (List (Nat × Rat))
  panel6Rows : List (List (Nat × Rat))

def mixedFrozen (gain : Float) : MixedFrozen :=
  if gain == 1 then ⟨mixedGain1Priority,mixedGain1OldMap,mixedGain1OldRows,mixedGain1Panel6Rows⟩
  else ⟨mixedGain05Priority,mixedGain05OldMap,mixedGain05OldRows,mixedGain05Panel6Rows⟩

def toF (q : Rat) : Float := momentDecodeRat q

def fmt (q : Rat) : String :=
  let x := toF q
  if x == 0 then "0" else toString ((x*1e6).round/1e6)

def keyBytes (cols : List (List Int)) : ByteArray :=
  cols.foldl (fun acc col => col.foldl (fun acc (k : Int) =>
    let w : UInt64 := if k ≥ 0 then k.toNat.toUInt64 else (0 : UInt64) - (-k).toNat.toUInt64
    (List.range 8).foldl (fun acc b => acc.push ((w >>> (8*b).toUInt64) &&& 0xff).toUInt8) acc) acc)
    ByteArray.empty


/-- Squared decoder weight of one sparse row, weights on one coordinate combined. -/
def rowEnergy (row : List (Nat × Rat)) : Rat :=
  (momentPairCompactWeights row).foldl (fun s (_,q) => s+q*q) 0

/-! ## Person fixtures: rows (x, y) = (0,0), (1,1), (2,4), (4,16) -/

def pfFields : MomentFieldDomain := ⟨#[⟨1,4,false⟩,⟨1,16,false⟩]⟩

abbrev PfPerson := List (List Nat × Rat × Rat)

def pfTable (lanes cap people : Nat) : MomentTableDomain :=
  ⟨⟨[1,1],List.replicate (lanes+1) .equality,[]⟩,pfFields,cap*people,[{lanes := [0], maxLength := some cap}]⟩

def pfBatch (lanes : Nat) (persons : List PfPerson) : Option MomentBatch :=
  let rows := persons.zipIdx.flatMap fun (p,i) => p.map fun (ks,x,y) => (i :: ks,x,y)
  MomentBatch.decode? ⟨[1,1],List.replicate (lanes+1) .equality,[]⟩ rows.length
    ⟨(rows.flatMap fun (_,x,y) => [toF x,toF y]).toArray⟩
    (keyBytes ((List.range (lanes+1)).map fun j => rows.map fun (ks,_,_) => ((ks[j]?.getD 0 : Nat) : Int)))

def pfRowsOf (persons : List PfPerson) : MomentTermRows :=
  persons.zipIdx.flatMap fun (p,i) => p.map fun (ks,x,y) => (i :: ks,fun c => if c = 0 then x else y)

def capBounds (k cap : Nat) : List MomentBound :=
  [{lanes := [0], groups := some k, perGroup := some cap, exclusive := true}]

def pfData : List PfPerson := [[([0],0,0),([1],1,1)],[([1],2,4),([0],4,16)]]
def pfInterleaved : List PfPerson := [[([0],0,0),([1],2,4)],[([1],1,1),([0],4,16)]]

/-- A mixed fixture compiled the new way: the release of the old layout's
    logical statistics (scale 1, noiseless draw), with the old map and
    decoder rows (frozen). -/
structure MixedPort where
  logical : Array MomentPairRequest
  release : MomentRelease
  search : MomentSearch
  newMap : Rat
  oldMap : Rat
  rows : List (List (Nat × Rat))

def mixedPort? (persons : List PfPerson) (gain : Float) : Option MixedPort := do
  let fz := mixedFrozen gain
  let logical := mixedLogical.toArray
  let q ← decodeFloat gain
  let allocation : Option MomentPairAllocation := fz.priority.map fun rows => .priority rows q
  let t := pfTable 1 2 3
  let terms := logical.map MomentPairRequest.toTerms
  let p ← compileMomentTable? t (MomentBatchRowMap.identity t.schema t.row) (MomentIndicators.empty _) terms allocation
  let b ← pfBatch 1 persons
  let R := MomentRelease.ofProgram p (p.transformation.eval b) 1
  return ⟨logical,R,R.search,p.transformation.map (capBounds 1 2),fz.oldMap,fz.oldRows⟩

/-- Read the old panel selection's logical statistics from the new release.
    Returns, per statistic: the new reading (value, variance at unit scale)
    and the old decoder row. -/
def panelReads (m : MixedPort) (requests : List MomentPairRequest) (rows : List (List (Nat × Rat))) :
    Array MomentPairRequest × Array (Option (Rat × Rat)) × List (List (Nat × Rat)) :=
  let requests := requests.toArray
  let reads := requests.map fun r =>
    (m.release.read? m.search r.toTerms).map fun x => (x.value,x.variance)
  (requests,reads,rows)

/-- The old consumer's states, frozen with the reads they were computed from:
    available only while the reads are unchanged. -/
def frozenStates (reads : List (Option Rat)) (frozen : List (Option Rat) × List (Option Float)) :
    Option (List (Option Float)) :=
  if reads == frozen.1 then some frozen.2 else none

def unitPort (label : String) (persons : List PfPerson) (gain : Float)
    (within between : Float) (betweenStats : List Rat) (frozen : List (Option Rat) × List (Option Float)) : IO Unit := do
  let some m := mixedPort? persons gain | throw (IO.userError s!"{label}: compile")
  let (requests,reads,rows) := panelReads m panel6Requests (mixedFrozen gain).panel6Rows
  let reference := requests.map fun r =>
    r.toTerms.value (MomentTermData.ofRows (pfRowsOf persons))
  let exact := (List.range reads.size).all fun i => reads[i]!.any (·.1 == reference[i]!)
  let some states := frozenStates (reads.toList.map (·.map (·.1))) frozen
    | throw (IO.userError s!"{label}: reads differ from the frozen states' reads")
  -- variance at equal privacy: (map at distance 1)² × decoder energy
  let newVar := reads.toList.map fun x => m.newMap^2 * (x.map (·.2)).getD 0
  let oldVar := rows.map fun r => m.oldMap^2 * rowEnergy r
  let noLarger := (newVar.zip oldVar).all fun (a,b) => a ≤ b
  let ratio := (newVar.zip oldVar).foldl (fun acc (a,b) => if b == 0 then acc else max acc (a/b)) (0 : Rat)
  let (_,readsB,_) := panelReads m panel4Requests []
  let betweenVals := readsB.toList.drop 3 |>.map (·.map (·.1))
  IO.println s!"| {label} | {reads.size} | {exact} | {states[0]!} (old {within}) | {states[1]!} (old {between}) | {betweenVals == betweenStats.map some} | {noLarger} | {fmt ratio} | {panel4} |"

/-- The overflow branch of `unitParity` (gain 0.5): one physical coordinate
    that no between read uses is set to the largest finite float; the old
    path fails the within state and keeps between. The new reader decodes
    exactly, so a large finite column fails nothing; an infinite one fails
    exactly the reads that use it. -/
def overflowPort : IO Unit := do
  let some m := mixedPort? pfData 0.5 | throw (IO.userError "overflow: compile")
  let requests := panel6Requests.toArray
  let some blk := m.release.blocks[0]? | throw (IO.userError "block")
  let n := blk.physical.size
  let readsAt (R : MomentRelease) := requests.map fun r => (R.read? R.search r.toTerms).map (·.value)
  let base := readsAt m.release
  let weightsOf := requests.map fun r => ((m.release.read? m.search r.toTerms).map (·.weights.map (·.1))).getD []
  let mut largeOk := true
  let mut infOk := true
  for j in List.range n do
    let set (v : Float) : MomentRelease := {m.release with blocks := [{blk with draw := ⟨blk.draw.data.set! j v⟩}]}
    let large := readsAt (set (Float.ofBits 0x7fefffffffffffff))
    let inf := readsAt (set (Float.ofBits 0x7ff0000000000000))
    for i in List.range requests.size do
      let uses := weightsOf[i]!.contains j
      largeOk := largeOk && large[i]!.isSome
      infOk := infOk && (if uses then inf[i]!.isNone else inf[i]! == base[i]!)
  IO.println s!"  unitParity overflow (gain 0.5, {n} columns): the largest finite float in any column fails no read: {largeOk}; an infinite column fails exactly the reads that use it: {infOk}"

/-- `unitParity`'s `MixedFitLayout.select?`: the fixed-effects submodel
    without intercept or random blocks. The old selector returns slot indices
    [9, 10, 11, 15]; here the submodel's own statistics are read. -/
def selectPort : IO Unit := do
  let some m := mixedPort? pfData 1 | throw (IO.userError "select: compile")
  let narrow := selectNarrow
  let target := selectTarget.toArray
  let reads := target.map fun r => (m.release.read? m.search r.toTerms).map fun x => (x.value,x.variance)
  let ref (r : MomentPairRequest) := r.toTerms.value (MomentTermData.ofRows (pfRowsOf pfData))
  let sameStats := (List.range target.size).all fun i =>
    reads[i]!.any (·.1 == ref target[i]!) && ref target[i]! == ref m.logical[narrow[i]!]!
  let newVar := reads.toList.map fun x => m.newMap^2 * ((x.map (·.2)).getD 0)
  let oldVar := narrow.map fun j => m.oldMap^2 * rowEnergy m.rows[j]!
  IO.println s!"  select? (no intercept, no blocks): old slots {narrow}; the submodel's {target.size} statistics read from the release, = the statistics at those slots: {sameStats}; variance new/old {(newVar.zip oldVar).map fun (a,o) => fmt (a/o)}"

def partUnit : IO Unit := do
  IO.println "unitParity: mixed release (site intercept, panel 7); panel reads (mask 6: within, between) from the new release."
  IO.println "| fixture | panel stats | read = reference | within slope | between slope | between stats [18.5, 60.5, 200.5] | variance no larger | max new/old | between panel |"
  IO.println "|---|---|---|---|---|---|---|---|---|"
  unitPort "gain 1" pfData 1 5 (19/5) [37/2,121/2,401/2] (statesGain1Reads,statesGain1Slopes)
  unitPort "gain 1, interleaved" pfInterleaved 1 (53/13) (13/3) [29/2,93/2,305/2] (statesGain1InterleavedReads,statesGain1InterleavedSlopes)
  unitPort "gain 0.5" pfData 0.5 5 (19/5) [37/2,121/2,401/2] (statesGain05Reads,statesGain05Slopes)
  overflowPort
  selectPort

/-! ## Row release: two responses, project to one -/

/-- `rowReleaseSlotChecks`: a release of y1 ~ x and y2 ~ x (no intercept).
    The old test projects to y2 ~ x by index and checks y1 ~ x fails on the
    projection. Here: read y2 ~ x's statistics, project the release to the
    columns those reads use, and read both models again. -/
def rowPort : IO Unit := do
  let fields : MomentFieldDomain := ⟨#[⟨1,4,false⟩,⟨1,4,false⟩,⟨1,4,false⟩]⟩
  let d := momentDatasetDomain fields 4 false
  let logicalOf (rs : List MomentPairRequest) : Array MomentStatRequest := rs.toArray.map MomentPairRequest.toTerms
  let both := logicalOf rowBoth
  let wanted := logicalOf rowWanted
  let other := logicalOf rowOther
  let t := MomentTableDomain.ofRows ⟨[1,1,1],[],[]⟩ d
  let some p := compileMomentTable? t (MomentBatchRowMap.identity t.schema t.row) (MomentIndicators.empty _) both
    | throw (IO.userError "compile")
  let data : List (Rat × Rat × Rat) := [(1,2,3),(-2,1,-1),(3,-1,2),(1/2,2,-3)]
  let some b := MomentBatch.decode? t.schema 4 ⟨(data.flatMap fun (x,y,z) => [toF x,toF y,toF z]).toArray⟩ ByteArray.empty
    | throw (IO.userError "batch")
  let R := MomentRelease.ofProgram p (p.transformation.eval b) 1
  let S := R.search
  let rows : MomentTermRows := data.map fun (x,y,z) => ([],fun c => if c = 0 then x else if c = 1 then y else z)
  let ref (r : MomentStatRequest) := r.value (MomentTermData.ofRows rows)
  let readW := wanted.map fun r => (R.read? S r).map fun x => (x.variance,x.weights)
  let used := (readW.toList.filterMap id).flatMap fun x => x.2.filterMap fun w => (R.columns[w.1]?).map fun c => (0,c.index)
  let P := R.project used
  let PS := P.search
  let onP (r : MomentStatRequest) := (P.read? PS r).map (·.value)
  let wantedOk := wanted.all fun r => onP r == some (ref r)
  let otherGone := other.any fun r => (onP r).isNone
  let sxx := ref wanted[0]!
  let slope := ((onP wanted[1]!).getD 0) / sxx
  let dense := (data.map fun (x,_,z) => x*z).sum / (data.map fun (x,_,_) => x*x).sum
  -- old selection and variance at equal privacy
  let oldRows := rowOldRows
  let oldMap := rowOldMap
  let newMap : Rat := p.transformation.map [{lanes := [], perGroup := some 1}]
  let keep := rowKeep
  let oldVar := keep.map fun j => oldMap^2 * rowEnergy oldRows[j]!
  let newVar := readW.toList.map fun x => newMap^2 * ((x.map (·.1)).getD 0)
  IO.println ""
  IO.println s!"rowReleaseSlotChecks: y1 ~ x and y2 ~ x released ({p.layout.physical.size} columns); old selection {keep.length} slots, new reads {wanted.size}"
  IO.println s!"  projected to the columns y2 ~ x uses ({P.columns.size}): y2 ~ x reads exactly {wantedOk}; y1 ~ x unavailable {otherGone}; slope {fmt slope} = dense {fmt dense}: {slope == dense}"
  IO.println s!"  variance at equal privacy new / old: {(newVar.zip oldVar).map fun (a,o) => fmt (a/o)}"

/-! ## Grouped panel release: project to pooled; a failed column -/

/-- `groupedReleaseSlotChecks`: a grouped panel release (y ~ x, no
    intercept, panel 7); the pooled refit equals the direct pooled fit, and
    an unavailable person product fails the within and between states only. -/
def groupedPort : IO Unit := do
  let requests := groupedRequests.toArray
  let pooledRequests := groupedPooledRequests.toArray
  let t := pfTable 0 2 2
  let some p := compileMomentTable? t (MomentBatchRowMap.identity t.schema t.row) (MomentIndicators.empty _)
      (requests.map MomentPairRequest.toTerms) | throw (IO.userError "compile")
  let some b := pfBatch 0 pfData | throw (IO.userError "batch")
  let R := MomentRelease.ofProgram p (p.transformation.eval b) 1
  let S := R.search
  let readOf (R : MomentRelease) (S : MomentSearch) (rs : Array MomentPairRequest) :=
    rs.map fun r => (R.read? S r.toTerms).map (·.value)
  let panelReads := readOf R S requests
  let pooledReads := readOf R S pooledRequests
  let some ps := frozenStates panelReads.toList (groupedReads,groupedSlopes) | throw (IO.userError "states: reads differ from frozen")
  let direct := toF ((pooledReads[1]!.getD 0) / (pooledReads[0]!.getD 1))
  -- fail the columns of the first person product
  let k := pooledRequests.size
  let used := ((R.read? S requests[k]!.toTerms).map (·.weights.map (·.1))).getD []
  let some blk := R.blocks[0]? | throw (IO.userError "block")
  let bad : MomentRelease := {R with blocks := [{blk with draw := ⟨used.foldl (fun a j => a.set! j (Float.ofBits 0x7ff0000000000000)) blk.draw.data⟩}]}
  let badReads := readOf bad bad.search requests
  let some bs := (if badReads.toList == groupedBadReads then some groupedBadAvailable else none)
    | throw (IO.userError "bad states: reads differ from frozen")
  IO.println ""
  IO.println s!"groupedReleaseSlotChecks: panel 7 release ({requests.size} statistics, {p.layout.physical.size} columns)"
  IO.println s!"  states pooled/within/between: slopes {ps}; pooled model read alone, Sxy/Sxx = {direct}, = panel pooled state: {ps[0]!.any fun v => (v - direct).abs ≤ 1e-12}"
  IO.println s!"  person x·x columns infinite: states available {bs} (old: pooled only)"

/-! ## Clipped and plain blocks -/

/-- The clipped design's row map: the raw fields, then the clip field. -/
def clipMap? (t : MomentTableDomain) (terms : List LinearTerm) (config : DesignClip) :
    Option ((f : MomentFieldDomain) × MomentBatchRowMap t.schema t.row f) :=
  if hr : 0 ≤ config.radius then
    some ⟨_,(MomentBatchRowMap.identity t.schema t.row).append (config.field terms.length)
      (designTermsRow terms config) (fun row => designTermsRow_member terms config row hr)⟩
  else none

/-- `fitRowBlockIsolation`: a clipped and a plain block over the same fields.
    The old test checks that the clipped block's coordinates never serve the
    plain model. Here they are separate releases (`ofBlocks` takes blocks on
    one row map). Two clips of different radius append a field at the same
    index, so their columns have equal symbols and different values; a record
    built around `ofBlocks` would average them. -/
def clipPort : IO Unit := do
  let d := momentDatasetDomain (⟨#[⟨1,4,false⟩,⟨1,4,false⟩]⟩ : MomentFieldDomain) 4 false
  let t := MomentTableDomain.ofRows ⟨[1,1],[],[]⟩ d
  let data : List (Rat × Rat) := [(1,2),(0,1),(2,4)]
  let some b := MomentBatch.decode? t.schema 3 ⟨(data.flatMap fun (x,y) => [toF x,toF y]).toArray⟩ ByteArray.empty
    | throw (IO.userError "batch")
  let plainLogical := clipPlainLogical.toArray.map MomentPairRequest.toTerms
  let some pp := compileMomentTable? t (MomentBatchRowMap.identity t.schema t.row) (MomentIndicators.empty _) plainLogical
    | throw (IO.userError "plain")
  let P := MomentRelease.ofProgram pp (pp.transformation.eval b) 1
  let release (logical : List MomentPairRequest) (terms : List LinearTerm) (config : DesignClip) :
      IO (MomentRelease × Array MomentStatRequest) := do
    let some ⟨_,m⟩ := clipMap? t terms config | throw (IO.userError "clip map")
    let logical := logical.toArray.map MomentPairRequest.toTerms
    let some p := compileMomentTable? t m (MomentIndicators.empty _) logical | throw (IO.userError "clip")
    return (MomentRelease.ofProgram p (p.transformation.eval b) 1,logical)
  let (C1,l1) ← release clip1Logical clip1Terms clip1Config
  let (C2,_) ← release clip2Logical clip2Terms clip2Config
  let readAll (R : MomentRelease) (rs : Array MomentStatRequest) := rs.toList.map fun r => (R.read? R.search r).map (·.value)
  let clipOnPlain := readAll P l1
  let plainOnClip := readAll C1 plainLogical
  let v1 := readAll C1 l1
  let v2 := readAll C2 l1
  let some b1 := C1.blocks[0]? | throw (IO.userError "b1")
  let some b2 := C2.blocks[0]? | throw (IO.userError "b2")
  let mixed : MomentRelease := {C1 with blocks := [b1,b2]}
  let vm := readAll mixed l1
  let differ := (List.range v1.length).filter fun i => v1[i]! != v2[i]!
  IO.println ""
  IO.println s!"fitRowBlockIsolation: plain release {pp.layout.physical.size} columns, radius-1 clip release {C1.columns.size} columns"
  let crossEqual := (List.range l1.size).all fun i => clipOnPlain[i]!.isNone || clipOnPlain[i]! == v1[i]!
  IO.println s!"  clipped statistics read from the plain release: available {clipOnPlain.filter (·.isSome) |>.length} of {l1.size}, each equal to the clipped release's value {crossEqual}; plain statistics from the clipped release: {plainOnClip.filter (·.isSome) |>.length} of {plainLogical.size}"
  IO.println s!"  radius-1 and radius-2 clips: same symbols {l1.size}, different values at {differ.length}; a raw two-block record reads those as {differ.map fun i => (vm[i]!).map fmt} (radius 1: {differ.map fun i => (v1[i]!).map fmt}, radius 2: {differ.map fun i => (v2[i]!).map fmt}); `ofBlocks` cannot hold both"

/-! ## Lagged panels -/

abbrev TRow := Nat × Nat × Int

def pyGroups : List (List (Nat × Int)) :=
  [[(0,1),(1,2),(2,4),(4,8)], [(0,3),(2,5),(3,6),(3,9),(4,7),(5,0)], [(0,-1),(1,0),(2,3),(3,2)]]

def pyRows : List TRow := (pyGroups.zipIdx.flatMap fun (g,p) => g.map fun (t,y) => (p,t,y))

def tSchema : MomentInputSchema := ⟨[1],[.equality,.index],[]⟩
def tTable : MomentTableDomain := ⟨tSchema,⟨#[⟨1,9,false⟩]⟩,24,
  [{lanes := [0], maxLength := some 6},{lanes := [1], keyRange := some [6]}]⟩

def tBatch (rows : List TRow) : Option MomentBatch :=
  MomentBatch.decode? tSchema rows.length ⟨(rows.map fun r => toF r.2.2).toArray⟩
    (keyBytes [rows.map (fun r => (r.1 : Int)),rows.map (fun r => (r.2.1 : Int))])

def tTermRows (rows : List TRow) : MomentTermRows :=
  rows.map fun r => ([r.1,r.2.1],fun j => if j = 0 then (r.2.2 : Rat) else 0)

def complete (lags : List Nat) : Array MomentStatRequest :=
  let cols : List (List MomentFactor) := [[]] ++ lags.map (fun h => [⟨0,h⟩]) ++ [[⟨0,0⟩]]
  let n := cols.length
  ((List.range n).flatMap fun i => (List.range (n-i)).map fun j => (cols[i]!,cols[i+j]!)).toArray.map
    fun (l,r) => [{sample := .windows [0] 1 lags, outer := .singleton, inner := .singleton, left := l, right := r}]

def rawGram : Array MomentStatRequest :=
  #[([],[]),([],[⟨0,0⟩]),([⟨0,0⟩],[⟨0,0⟩])].map fun (l,r) => [{outer := .singleton, inner := .singleton, left := l, right := r}]

/-- y on lag(y,h) with intercept, from the upper Gram of [1, lag, y]. -/
def arSlope (g : Array Rat) : Rat :=
  let n := g[0]!; let sx := g[1]!; let sy := g[2]!; let sxx := g[3]!; let sxy := g[4]!
  (n*sxy - sx*sy) / (n*sxx - sx*sx)

/-- `laggedSiteMoments` at the reader level: a windowed panel release answers
    its own windowed statistics; the same monomials on raw rows and on a
    changed window are unavailable; raw and window samples in one release
    do not alias. -/
def lagPort : IO Unit := do
  let some b := tBatch pyRows | throw (IO.userError "batch")
  let compile (rs : Array MomentStatRequest) :=
    compileMomentTable? tTable (MomentBatchRowMap.identity tTable.schema tTable.row) (MomentIndicators.empty _) rs
  let ref (r : MomentStatRequest) := r.value (MomentTermData.ofRows (tTermRows pyRows))
  let release (rs : Array MomentStatRequest) : IO MomentRelease := do
    let some p := compile rs | throw (IO.userError "refused")
    return MomentRelease.ofProgram p (p.transformation.eval b) 1
  let readAll (R : MomentRelease) (rs : Array MomentStatRequest) := rs.map fun r => (R.read? R.search r).map (·.value)
  let ar1 ← release (complete [1])
  let own := readAll ar1 (complete [1])
  let plain := readAll ar1 (rawGram)
  let changed := readAll ar1 (complete [2])
  let joint ← release (complete [1] ++ complete [2] ++ complete [1,2])
  let fromJoint := readAll joint (complete [1])
  let sampleR ← release (rawGram ++ complete [] ++ complete [1])
  let rawR := readAll sampleR rawGram
  let winR := readAll sampleR (complete [])
  IO.println ""
  IO.println "laggedSiteMoments (reader level), on the Python temporal data (person windows, slots 6):"
  IO.println s!"  ar1 release: own Gram reads exactly {(List.range own.size).all fun i => own[i]! == some (ref (complete [1])[i]!)}; slope {own.toList.mapM id |>.map (fmt ∘ arSlope ∘ List.toArray)}"
  IO.println s!"  raw-row Gram from the ar1 release unavailable: {plain.all (·.isNone)}; lag-2 Gram unavailable: {(changed.filter (·.isSome)).size} of {changed.size} available"
  IO.println s!"  ar1 Gram read from the joint ar1 + gap + ar2 release: exact {(List.range fromJoint.size).all fun i => fromJoint[i]! == some (ref (complete [1])[i]!)}"
  IO.println s!"  raw and window samples in one release: raw [n, Σy, Σy²] {rawR.toList.map (·.map fmt)}, window {winR.toList.map (·.map fmt)}; each = its reference {(List.range 3).all fun i => rawR[i]! == some (ref rawGram[i]!) && winR[i]! == some (ref (complete [])[i]!)}"

/-! ## Performance -/

/-- Workload 2h (complete Gram of [1, x1..x8, y], unit scalars): 55
    statistics. Exact reads of all of them from 1 to 4 copies of the block,
    with the search data's cost separately. -/
def perf : IO Unit := do
  let fields : MomentFieldDomain := ⟨Array.replicate 9 ⟨1,1,false⟩⟩
  let d := momentDatasetDomain fields 64 false
  let logical := perfLogical.toArray.map MomentPairRequest.toTerms
  let t := MomentTableDomain.ofRows ⟨List.replicate 9 1,[],[]⟩ d
  let some p := compileMomentTable? t (MomentBatchRowMap.identity t.schema t.row) (MomentIndicators.empty _) logical
    | throw (IO.userError "compile")
  let rows : List (List Float) := (List.range 64).map fun i => (List.range 9).map fun j =>
    (((i*7919 + j*104729 + 13) % 2001).toFloat - 1000) / 1000
  let some b := MomentBatch.decode? t.schema 64 ⟨(rows.flatMap id).toArray⟩ ByteArray.empty | throw (IO.userError "batch")
  let draw := p.transformation.eval b
  IO.println ""
  IO.println s!"Performance, workload 2h: {logical.size} statistics, {p.layout.physical.size} columns per block."
  IO.println "| copies | columns | identities | search ms | 55 reads ms | all read |"
  IO.println "|---|---|---|---|---|---|"
  for k in [1,2,3,4] do
    let R : MomentRelease := {blocks := (List.range k).map fun i => ⟨p.layout.physical,draw,(i+1 : Nat)⟩}
    let t0 ← IO.monoMsNow
    let S := R.search
    let n := S.identities.size
    let t1 ← IO.monoMsNow
    let mut ok := 0
    for r in logical do
      if (R.read? S r).isSome then ok := ok + 1
    let t2 ← IO.monoMsNow
    IO.println s!"| {k} | {R.columns.size} | {n} | {t1-t0} | {t2-t1} | {ok == logical.size} |"

/-- Identities inside one compile: a factor table with k levels releases
    per-level Σx and Σ1 and the totals; seeded per-level coordinates make the
    totals dependent. Search cost on one block. -/
def perfFactor : IO Unit := do
  IO.println ""
  IO.println "Search on one factor block (identities inside one compile):"
  IO.println "| levels | columns | identities | search ms | reads ms | all read |"
  IO.println "|---|---|---|---|---|---|"
  for k in ([2,5,10,20] : List Nat) do
    let raw : MomentFieldDomain := ⟨#[⟨1,3,false⟩,⟨1,(k : Rat),true⟩]⟩
    let t : MomentTableDomain := ⟨⟨[1,1],[.equality],[]⟩,raw,16,[]⟩
    let fac : FitFactor := ⟨1,"g",(List.range k).map toString,0,k-1⟩
    let ident := MomentBatchRowMap.identity t.schema t.row
    let some ⟨m,ind⟩ := fac.appendIndicators? ident (MomentIndicators.empty _) | throw (IO.userError "factor")
    let term (l : List MomentFactor) : MomentStatRequest := [{outer := .singleton, inner := .all, left := l, right := []}]
    let levels := (List.range k).flatMap fun c => [term [⟨c+2,0⟩], term [⟨c+2,0⟩,⟨0,0⟩]]
    let logical := (levels ++ [term [], term [⟨0,0⟩], term [⟨0,0⟩,⟨0,0⟩]]).toArray
    let some p := compileMomentTable? t m ind logical | throw (IO.userError s!"compile {k}")
    let rows := (List.range 16).map fun i => ((i : Int) % 5 - 2, i % k)
    let some b := MomentBatch.decode? t.schema 16 ⟨(rows.flatMap fun (x,c) => [toF x,c.toFloat]).toArray⟩
        (keyBytes [rows.map fun _ => (0 : Int)]) | throw (IO.userError "batch")
    let R := MomentRelease.ofProgram p (p.transformation.eval b) 1
    let t0 ← IO.monoMsNow
    let S := R.search
    let n := S.identities.size
    let t1 ← IO.monoMsNow
    let mut ok := 0
    for r in logical do
      if (R.read? S r).isSome then ok := ok + 1
    let t2 ← IO.monoMsNow
    IO.println s!"| {k} | {R.columns.size} | {n} | {t1-t0} | {t2-t1} | {ok == logical.size} |"

end ReaderPorts

#eval show IO Unit from do
  ReaderPorts.partUnit
  ReaderPorts.rowPort
  ReaderPorts.groupedPort
  ReaderPorts.clipPort
  ReaderPorts.lagPort
  ReaderPorts.perf
  ReaderPorts.perfFactor
