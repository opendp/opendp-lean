module

public import OpenDP.Dynamic.PersonFit

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

local instance fitReleaseDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance fitReleaseMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance fitReleaseSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

open FloatLib.Floats.Formats.BinaryInterchange

structure BoundMixedRelease where
  moments : BoundMomentRelease MixedFitLayout .physical
  domain : MomentGroupedDomain (List Nat)
  batch : Option MomentInputSchema
  support : Option GroupedWindowSupport
  rawPanel : Option GroupedLinearLayout

def BoundMixedRelease.root (source : BoundMixedRelease) : MixedFitLayout :=
  source.moments.schema

def bindMixedRelease? (p : Packed) : Option BoundMixedRelease := do
  let (d,batch) ← momentUnitSpace? p.inputSpace
  let (tag,width,rows) ← fitPlanRows? p
  let (tag,panel) ← if (← tag.first).as .natList == some [14] then do
    let payload ← tag.second
    pure (← payload.first,some (← readGroupedLinearTag? (← payload.second)))
  else some (tag,none)
  let (tag,header) ← mixedWindowTagParts? tag
  let root ← readMixedFitLayout? tag
  if rows.length < root.covarianceRows || !panel.all (fun l =>
      header.isSome && root.panel == 0 && l.panel != 0 && l.window.isNone && l.carrier == 1 &&
      l.rowCap == d.vector.elementDomain.maxRows && rows.length == root.covarianceRows + l.width) then none else
  let (domain,support) ← match header with
    | none => some (d,none)
    | some h => do
      let ⟨_,p,q,_,_⟩ ← bindMixedWindow? d batch h root.factor
      let (aligned,support) ← bindMixedWindowLayout? p q root
      pure (aligned,some support)
  return ⟨⟨root,⟨width,rows.toArray⟩⟩,domain,batch,support,panel⟩

/-- Bind against the visible layout, then follow its checked references to the root decoder. -/
def BoundMixedRelease.covarianceSelection? (bound : BoundMixedRelease) (visible target : Value) :
    Option (MixedFitLayout × MomentReleaseLayout) := do
  let resolve := fun spec =>
    ((some spec).filter (fun v => v.as .nat != some 0)).mapM
      (mixedFitTarget? bound.domain bound.batch bound.root bound.support)
  let source ← resolve visible
  let chosen ← resolve target
  let view ← bound.moments.selectCovariance? source chosen
  return (view.schema,view.backing)

def mixedFitSelection? (p : Packed) (visible target : Value) :
    Option (MixedFitLayout × MomentReleaseLayout) := do
  (← bindMixedRelease? p).covarianceSelection? visible target

/-- Project a visible rounded cache (0), a mixed decoder (2), or a
    temporal decoder (3). Only temporal targets need a separate target space.
    The physical-draw paths return decoder rows without reading the draw. -/
@[export odp_lean_project_retained_fit]
def ffiProjectRetainedFit (source : Option Packed) (space : Option PackedSpace) (visible target : Value)
    (kind : UInt8) : Option Value := do
  if kind == 0 then
    if source.isNone && space.isNone then projectRoundedFit? target visible else none
  else
    let layout ← match kind,source,space with
      | 2,some p,none => (mixedFitSelection? p visible target).map Prod.snd
      | 3,some p,some s => (temporalReleaseSelection? p s visible target).map Prod.snd
      | _,_,_ => none
    return .list (layout.rows.map momentSparseRowValue)

def mixedFitRead? (l : MixedFitLayout) (rows : Array (List (Nat × Rat)))
    (scale : UInt64) (data : Array Rat) : Option Value := do
  mixedFitValue? l (← rows.mapM (momentDecodeSparse? data)) rows scale

def BoundMixedRelease.panelSelection? (source : BoundMixedRelease) (mask : Nat) :
    Option (GroupedLinearLayout × List (List (Nat × Rat))) := do
  if let some panel := source.rawPanel then
    if mask == 0 || mask &&& panel.panel != mask then none else
    let target := { panel with panel := mask }
    if !target.valid then none else
    let indices ← if target == panel then some (List.range panel.width) else panel.select? target
    let view ← source.moments.select? target ⟨none,indices.map (source.root.covarianceRows + ·)⟩
    return (view.schema,view.backing.rows.toList)
  else
  let (layout,indices) ← source.root.panelSelection? source.domain.vector.elementDomain.maxRows mask
  let layout := { layout with window := source.support }
  if !layout.valid then none else
  let view ← source.moments.select? layout ⟨none,indices.toList⟩
  return (view.schema,view.backing.rows.toList)

def mixedPanelSelection? (p : Packed) (panel : UInt8) :
    Option (GroupedLinearLayout × Nat × List (List (Nat × Rat))) := do
  let bound ← bindMixedRelease? p
  let (layout,rows) ← bound.panelSelection? panel.toNat
  return (layout,bound.moments.backing.physicalWidth,rows)

@[export odp_lean_grouped_within_noise_ratio]
def ffiGroupedWithinNoiseRatio (p : Packed) (release : Value) (scale : UInt64) : Option Value := do
  let (schema,_,rows) ← fitPlanRows? p
  let bound ← bindRoundedFitRelease? release
  let .grouped l := bound.schema | none
  let decoder ← if let some root := readGroupedLinearTag? schema then
      if root != l then none else some rows
    else do
      let (panel,_,decoder) ← mixedPanelSelection? p l.panel.toUInt8
      if panel != l then none else some decoder
  let sigma ← decodeFloat (Float.ofBits scale)
  if bound.backing.size != decoder.length || sigma < 0 then none else
  let (d,rows) ← l.panelView? 1
  let summary ← groupedPanelSummary? d rows (fun i => bound.backing.data[i]? >>= decodeFloat)
  let (diag,_,spectrum) ← fitEquilibrate? (← summary.featureGram)
  let lambda := (← spectrum.back?).value
  if lambda ≤ 0 then none else
  let entries := d.summaryLayout.entries.toList
  let variance ← (entries.zip rows).foldlM (init := (0 : Rat)) fun acc (entry,row) => do
    let .featureProduct x z := entry | return acc
    let pieces ← row.mapM fun (i,q) => do return (← decoder[i]?,q)
    let energy := momentSparseAdjointEnergy (pieces.map Prod.fst).toArray (pieces.map Prod.snd).toArray
    let i := d.design.terms.idxOf x
    let j := d.design.terms.idxOf z
    return acc + (if i == j then 1 else 2) * energy / (diag[i]! * diag[j]!)
  return .mk .float (← fitRound? (sigma*sigma*variance/lambda^2)).sqrt

@[export odp_lean_mixed_panel_projection]
def ffiMixedPanelProjection (p : Packed) (physical : Value) (panel : UInt8) : Option Value := do
  let (l,width,rows) ← mixedPanelSelection? p panel
  let release ← fitDecodedRelease? (groupedLinearTag l) ⟨width,rows.toArray⟩ physical
  return .product release
    (.list (rows.map momentSparseRowValue).toArray)

def mixedPanelStates? (l : GroupedLinearLayout) (rows : List (List (Nat × Rat))) (data : Array Rat) : Option Value :=
  -- Keep the historical binary64 boundary, but fail only the readers of an overflowing row.
  let rounded := momentMapRoundedSlots data rows (·.bind decodeFloat)
  groupedPanelStatesValue? l (fun i => rounded[i]?.join)

def mixedFitStatesValue (l : MixedFitLayout) (covarianceRows : Array (List (Nat × Rat)))
    (panel : Option (GroupedLinearLayout × List (List (Nat × Rat))))
    (scale : UInt64) (data : Option (Array Rat)) : Value :=
  let covariance := Value.optional (data.bind (mixedFitRead? l covarianceRows scale))
  panel.elim covariance fun (plan,rows) =>
    .product covariance (.optional (data.bind (mixedPanelStates? plan rows)))

/-- Checked physical readers. Mixed covariance consumes exact sparse sums.
    Temporal equations and grouped panel consumers round their selected slots. -/
inductive PhysicalFitConsumers where
  | mixed (layout : MixedFitLayout) (release : MomentReleaseLayout)
      (panel : Option (GroupedLinearLayout × List (List (Nat × Rat)))) (scale : UInt64)
  | temporal (parts : List BoundTemporalPart) (release : MomentReleaseLayout) (firstStage : Bool)
      (penalties : Option (List Rat) := none)
  | panel (layout : GroupedLinearLayout) (release : MomentReleaseLayout)

def PhysicalFitConsumers.fit? (request : PhysicalFitConsumers) (draw : Value) : Option Value :=
  match request with
  | .mixed layout release overlay scale =>
    some (mixedFitStatesValue layout release.rows overlay scale (draw.as .f64Array >>= release.physical?))
  | .temporal parts release firstStage penalties => temporalFitRead? parts release draw firstStage penalties
  | .panel layout release => do
    let data ← release.physical? (← draw.as .f64Array)
    mixedPanelStates? layout release.rows.toList data

/-- Bind covariance and any requested panels before decoding the physical draw once.
    A covariance projection cannot recover panel access from its hidden root. -/
def boundMixedConsumers? (p : Packed) (visible target : Value) (mask : UInt8) (scale : UInt64) :
    Option PhysicalFitConsumers := do
  let bound ← bindMixedRelease? p
  let (l,layout) ← bound.covarianceSelection? visible target
  let panel ← if mask == 0 then some none else do
    if visible.as .nat != some 0 then none else
    let (plan,panelRows) ← bound.panelSelection? mask.toNat
    if (if bound.rawPanel.isSome then target.as .nat != some 0 else plan.base != l.base) then none else
    some (some (plan,panelRows))
  return .mixed l layout panel scale

def ffiRefitMixedRelease (p : Packed) (physical : Value) (scale : UInt64)
    (visible target : Value) (mask : UInt8) : Option Value := do
  (← boundMixedConsumers? p visible target mask scale).fit? physical

def boundMixedPanelConsumers? (p : Packed) (visible target : Value) (mask : UInt8) :
    Option PhysicalFitConsumers := do
  if visible.as .nat != some 0 || target.as .nat != some 0 || mask == 0 then none else
  let (layout,width,rows) ← mixedPanelSelection? p mask
  return .panel layout ⟨width,rows.toArray⟩

/-- Refit only through the visible temporal view, while reading the original
    physical draw once. Matching a hidden root window is not sufficient. -/
def ffiFitTemporalRelease (source : Packed) (space : PackedSpace) (visible requested release : Value)
    (firstStage : UInt8) : Option Value := do
  if firstStage > 1 then none else
  let (parts,layout) ← temporalReleaseSelection? source space visible requested
  let (draw,penalties) ← if (release.as .f64Array).isSome then some (release,none) else do
    let draw ← release.first
    let alphas ← release.second
    some (draw,some (← linearPenalties? alphas))
  PhysicalFitConsumers.fit? (.temporal parts layout (firstStage == 1) penalties) draw

/-- Fit a bound view of a retained release. Rounded linear targets (0)
    supply penalties. Row consumers (1) bind in a checked plan or target
    space. Mixed (2), temporal (3), and standalone mixed panel consumers (4)
    read the physical draw. -/
@[export odp_lean_refit_retained_fit]
def ffiRefitRetainedFit (source : Option Packed) (space : Option PackedSpace) (visible target : Value)
    (data : Option Value) (scale : UInt64) (kind mode : UInt8) : Option Value :=
  match kind,source,space,data with
  | 0,none,none,some penalties =>
    if mode == 0 then refitRoundedLinear? target visible penalties else none
  | 1,none,some s,none =>
    if mode == 0 then refitFitConsumers? s visible target else none
  | 1,none,some s,some penalties =>
    if mode == 0 then refitFitConsumerPath? s visible target penalties else none
  | 1,some p,none,none =>
    if mode == 0 then fitPlanReleasedMoments? p visible target else none
  | 2,some p,none,some physical => ffiRefitMixedRelease p physical scale visible target mode
  | 3,some p,some s,some physical => ffiFitTemporalRelease p s visible target physical mode
  | 4,some p,none,some physical => do
    (← boundMixedPanelConsumers? p visible target mode).fit? physical
  | _,_,_,_ => none

def BoundMixedRelease.fitPostprocess? (bound : BoundMixedRelease) (scale : UInt64) : Option FitPostprocess := do
  let l := bound.root
  let mask := bound.rawPanel.elim l.panel (·.panel)
  let panel ← ((some mask).filter (· != 0)).mapM bound.panelSelection?
  let view ← bound.moments.selectCovariance? none none
  let request := PhysicalFitConsumers.mixed l view.backing panel scale
  return fun keep physical =>
    -- A mixed fit keeps its independent covariance / panel result slots.
    let state := (request.fit? physical).getD (.optional none)
    if keep then .product state (fitRetainedReleaseValue none physical) else state

def temporalRootPostprocess? (bound : BoundTemporalFit) : Option FitPostprocess := do
  let _ ← bound.selection? bound
  let request := PhysicalFitConsumers.temporal bound.parts bound.release false
  return fun keep draw => .optional (do
    let states ← request.fit? draw
    return if keep then .product states (fitRetainedReleaseValue none draw) else states)

/-- The checked root supplies both the moments-only decoder and the basis
    for binding a fitting request. It carries no draw or visibility map. -/
inductive BoundFitRoot where
  | rounded (root : BoundRoundedFitRoot)
  | mixed (root : BoundMixedRelease)
  | temporal (root : BoundTemporalFit)

def bindFitRoot? (p : Packed) : Option BoundFitRoot :=
  (bindRoundedFitRoot? p).map .rounded <|> (bindMixedRelease? p).map .mixed <|>
    (bindTemporalFit? p).map .temporal

def BoundFitRoot.fitPostprocess? (root : BoundFitRoot) (specification : Value) (scale : UInt64)
    (kind : UInt8) : Option FitPostprocess :=
  match kind,root with
  | 0,.rounded root => root.fitPostprocess? specification
  | 1,.rounded root => root.linearPostprocess? specification
  | 2,.mixed root => (specification.as .nat).filter (· == 0) >>= fun _ => root.fitPostprocess? scale
  | 3,.temporal root => (specification.as .nat).filter (· == 0) >>= fun _ => temporalRootPostprocess? root
  | _,_ => none

def checkedFitPostprocess? (p : Packed) (specification : Value) (scale : UInt64)
    (kind : UInt8) : Option FitPostprocess := do
  (← bindFitRoot? p).fitPostprocess? specification scale kind

/-- Bind the requested fitting read before building a single Gaussian measurement.
    The kind distinguishes wire result shapes, not unchecked layout assertions. -/
@[export odp_lean_make_checked_fit]
def ffiMakeCheckedFit (p : Packed) (specification : Value) (scale : UInt64) (retain kind : UInt8) :
    Option PackedMeasurement := do
  makeFitMeasurement? p scale retain (← checkedFitPostprocess? p specification scale kind)

theorem ffiMakeCheckedFit_privacy (p : Packed) (specification : Value) (scale : UInt64) (retain kind : UInt8)
    (fitted : PackedMeasurement) (h : ffiMakeCheckedFit p specification scale retain kind = some fitted)
    (d : Value) :
    ∃ gaussian noisy, ffiMakeGaussian p.outputSpace scale = some gaussian ∧
      p.thenMeasurement gaussian = .ok noisy ∧ fitted.map d = noisy.map d ∧
      (fitted.certified ↔ noisy.certified) := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  exact makeFitMeasurement_privacy _ _ _ _ _ h d

inductive FitReleaseDecoder where
  | rounded (schema : Value) (layout : MomentReleaseLayout)
  | physical (width : Nat)

def FitReleaseDecoder.retain? (decoder : FitReleaseDecoder) (draw : Value) : Option Value := do
  match decoder with
  | .rounded schema layout =>
    return fitRetainedReleaseValue (some (← fitDecodedRelease? schema layout draw)) draw
  | .physical width =>
    let data ← draw.as .f64Array
    if data.size != width || !data.data.all Float.isFinite then none else
    return fitRetainedReleaseValue none draw

def BoundFitRoot.decoder : BoundFitRoot → FitReleaseDecoder
  | .rounded root => .rounded root.schema root.release
  | .mixed root => .physical root.moments.backing.physicalWidth
  | .temporal root => .physical root.release.physicalWidth

def fitReleaseDecoder? (p : Packed) : Option FitReleaseDecoder :=
  (bindFitRoot? p).map BoundFitRoot.decoder

@[export odp_lean_decode_fit_moment_release]
def ffiDecodeFitMomentRelease (p : Packed) (draw : Value) : Option Value := do
  (← fitReleaseDecoder? p).retain? draw

@[export odp_lean_make_fit_moment_release]
def ffiMakeFitMomentRelease (p : Packed) (scale : UInt64) : Option PackedMeasurement := do
  let decoder ← fitReleaseDecoder? p
  makeFitMeasurement? p scale 1 (fun _ draw => .optional (decoder.retain? draw))

theorem ffiMakeFitMomentRelease_privacy (p : Packed) (scale : UInt64) (released : PackedMeasurement)
    (h : ffiMakeFitMomentRelease p scale = some released) (d : Value) :
    ∃ gaussian noisy, ffiMakeGaussian p.outputSpace scale = some gaussian ∧
      p.thenMeasurement gaussian = .ok noisy ∧ released.map d = noisy.map d ∧
      (released.certified ↔ noisy.certified) := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  exact makeFitMeasurement_privacy _ _ _ _ _ h d

end OpenDP.Dynamic
