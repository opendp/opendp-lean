module

public import OpenDP.Transformations.MomentTemporal

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Sample identity is independent of the operand axes. In particular a
    current-slot-only sample does not contain duplicate rows, while `rows` does. -/
inductive PersonFitSample where
  | rows
  | windows (lags : List Nat)
  deriving DecidableEq, Repr

structure PersonSampleSpec where
  sample : PersonFitSample
  refs : List (Nat × Nat)

/-- Explicit moment workloads can require lags without reading them.
    Formulae require exact support; covariance windows additionally need a lag. -/
inductive PersonSamplePolicy where
  | moments
  | fixedEffects
  | covariance
  deriving DecidableEq

def PersonSampleSpec.bindFields? (row : MomentFieldDomain) (lags : List Nat)
    (refs : List (Nat × Nat)) (exactLags : Bool) : Option ((w : MomentWindow) × Array (MomentWindowField row w)) := do
  if lags != lags.mergeSort (· ≤ ·) ||
      (exactLags && lags != (((refs.map Prod.snd).filter (· != 0)).mergeSort (· ≤ ·)).eraseDups) ||
      refs != (refs.mergeSort (fun a b => (@compare _ lexOrd a b).isLE)).eraseDups then none else
  if hw : lags.Nodup ∧ ∀ h ∈ lags, 0 < h then
    let w : MomentWindow := ⟨lags,hw.1,hw.2⟩
    let fields ← refs.toArray.mapM fun (field,offset) => do
      if h : field < row.fields.size ∧ (offset = 0 ∨ offset ∈ w.lags) then
        some (⟨⟨field,h.1⟩,offset,h.2⟩ : MomentWindowField row w)
      else none
    return ⟨w,fields⟩
  else none

structure BoundPersonSample (row : MomentFieldDomain) where
  spec : PersonSampleSpec
  window : MomentWindow
  refs : Array (MomentWindowField row window)
  rowCap : Nat

/-- Bind the sample and local axes together, without compiling or evaluating
    a workload. Raw rows keep the original cap even when there are fewer slots. -/
def PersonSampleSpec.bind? {d : MomentGroupedDomain (List Nat)} (spec : PersonSampleSpec)
    (calendar : MomentPersonCalendar d) (policy : PersonSamplePolicy) : Option (BoundPersonSample calendar.domain.row) := do
  let cap := d.vector.elementDomain.maxRows
  let lags ← match spec.sample with
    | .rows => if policy == .fixedEffects then some [] else none
    | .windows lags => if policy == .covariance && lags.isEmpty then none else some lags
  let ⟨w,refs⟩ ← bindFields? calendar.domain.row lags spec.refs (policy != .moments)
  let cap := match spec.sample with
    | .rows => cap
    | .windows _ => w.cap calendar.slots cap
  if cap == 0 then none else return ⟨spec,w,refs,cap⟩

/-- Grouped plans keep the full aligned basis; temporal selection instead
    translates operand axes after matching its `PersonFitSample`. -/
structure GroupedWindowSupport where
  slots : Nat
  lags : List Nat
  refs : List (Nat × Nat)
  deriving DecidableEq

def GroupedWindowSupport.valid (s : GroupedWindowSupport) : Bool :=
  !s.lags.isEmpty && s.lags.Nodup && s.lags.all (fun h => 0 < h && h < s.slots) &&
    s.refs.Nodup && s.refs.all (fun (_,h) => h == 0 || s.lags.contains h)

end OpenDP
