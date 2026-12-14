module

public import OpenDP.Reporting
public import OpenDP.PLD.Profiles
public import OpenDP.PLD.Reporting

@[expose] public section

open scoped ENNReal

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

/-- One optional PLD per accountant, not one per direction. Its grid is
    part of the state so independent accountants can use different grids. -/
abbrev PLD.PackedState := Σ g : PLD.Grid, PLD.State g

def PLD.PackedState.Holds (a : PLD.PackedState) (p q : Law A) : Prop :=
  a.2.Valid ∧ Law.HockeyStickLE p q (a.2.law false) (a.2.law true)

def PLD.PackedState.ofGuarantee (grid : PLD.Grid) (g : PrivacyGuarantee) :
    Option PLD.PackedState :=
  (PLD.State.ofGuarantee grid g).map (fun s => ⟨grid,s⟩)

theorem PLD.PackedState.ofGuarantee_sound (grid : PLD.Grid) (g : PrivacyGuarantee)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (a : PLD.PackedState) (ha : PLD.PackedState.ofGuarantee grid g = some a) :
    a.Holds p q := by
  unfold PLD.PackedState.ofGuarantee at ha
  cases hs : PLD.State.ofGuarantee grid g with
  | none => simp [hs] at ha
  | some s =>
    simp [hs] at ha
    subst a
    exact PLD.State.ofGuarantee_sound g s hs p q hp hq hg

def PLD.PackedState.product (a b : PLD.PackedState) : Option PLD.PackedState :=
  if h : b.1 = a.1 then some ⟨a.1,a.2.compose (h ▸ b.2)⟩ else none

theorem PLD.PackedState.product_sound (a b out : PLD.PackedState)
    (p q : Law A) (r s : Law B) (ha : a.Holds p q) (hb : b.Holds r s)
    (hr : r.IsProbability) (hs : s.IsProbability)
    (ho : a.product b = some out) : out.Holds (p.product r) (q.product s) := by
  rcases a with ⟨ga,u⟩
  rcases b with ⟨gb,v⟩
  unfold PLD.PackedState.product at ho
  split at ho
  next h =>
    change gb = ga at h
    subst gb
    simp at ho
    subst out
    obtain ⟨huv,hud⟩ := ha
    obtain ⟨hvv,hvd⟩ := hb
    refine ⟨u.compose_valid v huv hvv,?_⟩
    have hprod := Law.HockeyStickLE.product p q (u.law false) (u.law true)
      r s (v.law false) (v.law true) hud hvd
      (u.law_probability huv false) (u.law_probability huv true) hr hs
    intro c hc
    exact (hprod c hc).trans (u.compose_sound v huv hvv c hc)
  next => contradiction

structure MultiDPAccountant (orders : Array Numerics.Binary64) where
  forward : DirectionalAccountant orders
  reverse : DirectionalAccountant orders
  pld : Option PLD.PackedState := none

def MultiDPAccountant.baseRepresentation {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) : PrivacyGuarantee :=
  ⟨a.forward.representation,a.reverse.representation⟩

def MultiDPAccountant.Holds {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) (p q : Law A) : Prop :=
  a.baseRepresentation.Holds p q ∧ ∀ s, a.pld = some s → s.Holds p q

def PrivacyGuarantee.accountant (g : PrivacyGuarantee)
    (orders : Array Numerics.Binary64) (grid : Option PLD.Grid := none) : MultiDPAccountant orders :=
  let core := g.withPureZCDP
  ⟨core.forward.accountant orders,core.reverse.accountant orders,
    grid.bind (fun grid => PLD.PackedState.ofGuarantee grid g)⟩

theorem PrivacyGuarantee.accountant_sound (g : PrivacyGuarantee)
    (orders : Array Numerics.Binary64) (p q : Law A) (hg : g.Holds p q)
    (hp : p.IsProbability) (hq : q.IsProbability) (grid : Option PLD.Grid := none) :
    (g.accountant orders grid).Holds p q := by
  have h := g.withPureZCDP_sound p q hg hp hq
  refine ⟨⟨g.withPureZCDP.forward.accountant_sound orders p q h.1,
    g.withPureZCDP.reverse.accountant_sound orders q p h.2⟩,?_⟩
  intro a ha
  cases grid with
  | none => simp [PrivacyGuarantee.accountant] at ha
  | some grid =>
    exact PLD.PackedState.ofGuarantee_sound grid g p q hg hp hq a
      (by simpa [PrivacyGuarantee.accountant] using ha)

/-- Update the existing direct and RDP certificates in the usual way.
    Compose a PLD only if both independent inputs have one. -/
def MultiDPAccountant.update {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) (g : PrivacyGuarantee)
    (right : Option PLD.PackedState) : MultiDPAccountant orders :=
  let core := g.withPureZCDP
  ⟨a.forward.add core.forward,a.reverse.add core.reverse,
    a.pld.bind (fun u => right.bind (u.product))⟩

theorem MultiDPAccountant.update_sound {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) (g : PrivacyGuarantee) (right : Option PLD.PackedState)
    (p q : Law A) (r s : Law B) (ha : a.Holds p q) (hg : g.Holds r s)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hr : r.IsProbability) (hs : s.IsProbability)
    (hRight : ∀ v, right = some v → v.Holds r s) :
    (a.update g right).Holds (p.product r) (q.product s) := by
  have h := g.withPureZCDP_sound r s hg hr hs
  refine ⟨⟨a.forward.add_sound g.withPureZCDP.forward p q r s ha.1.1 h.1 hp hq hr hs,
    a.reverse.add_sound g.withPureZCDP.reverse q p s r ha.1.2 h.2 hq hp hs hr⟩,?_⟩
  intro out ho
  cases hu : a.pld with
  | none => simp [MultiDPAccountant.update,hu] at ho
  | some u =>
    cases hv : right with
    | none => simp [MultiDPAccountant.update,hu,hv] at ho
    | some v =>
      exact PLD.PackedState.product_sound u v out p q r s (ha.2 u hu)
        (hRight v hv) hr hs (by simpa [MultiDPAccountant.update,hu,hv] using ho)

def MultiDPAccountant.add {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) (g : PrivacyGuarantee) : MultiDPAccountant orders :=
  a.update g (a.pld.bind (fun s => PLD.PackedState.ofGuarantee s.1 g))

theorem MultiDPAccountant.add_sound {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) (g : PrivacyGuarantee)
    (p q : Law A) (r s : Law B) (ha : a.Holds p q) (hg : g.Holds r s)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hr : r.IsProbability) (hs : s.IsProbability) :
    (a.add g).Holds (p.product r) (q.product s) := by
  apply a.update_sound g _ p q r s ha hg hp hq hr hs
  intro v hv
  cases hu : a.pld with
  | none => simp [hu] at hv
  | some u =>
    exact PLD.PackedState.ofGuarantee_sound u.1 g r s hg hr hs v (by simpa [hu] using hv)

def MultiDPAccountant.product {orders : Array Numerics.Binary64}
    (a b : MultiDPAccountant orders) : MultiDPAccountant orders :=
  a.update b.baseRepresentation b.pld

theorem MultiDPAccountant.product_sound {orders : Array Numerics.Binary64}
    (a b : MultiDPAccountant orders) (p q : Law A) (r s : Law B)
    (ha : a.Holds p q) (hb : b.Holds r s)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hr : r.IsProbability) (hs : s.IsProbability) :
    (a.product b).Holds (p.product r) (q.product s) :=
  a.update_sound _ _ p q r s ha hb.1 hp hq hr hs hb.2

def MultiDPAccountant.representation {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) : PrivacyGuarantee :=
  let g := a.baseRepresentation
  match a.pld with
  | none => g
  | some s => ⟨{g.forward with profile := some (s.2.profile false)},
               {g.reverse with profile := some (s.2.profile true)}⟩

theorem MultiDPAccountant.representation_sound {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) (p q : Law A) (ha : a.Holds p q)
    (hp : p.IsProbability) (hq : q.IsProbability) :
    a.representation.Holds p q := by
  cases hs : a.pld with
  | none => simpa [MultiDPAccountant.representation,hs] using ha.1
  | some s =>
    obtain ⟨hv,hd⟩ := ha.2 s hs
    have h := s.2.profile_sound hv p q hp hq hd
    have hc := ha.1
    unfold MultiDPAccountant.representation
    rw [hs]
    refine ⟨⟨hc.1.1,?_,hc.1.2.2⟩,⟨hc.2.1,?_,hc.2.2.2⟩⟩
    · intro b hb
      cases hb
      exact h.1
    · intro b hb
      cases hb
      exact h.2

def MultiDPAccountant.logDeltaBatch {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) : Curve :=
  a.representation.logDeltaBatch

theorem MultiDPAccountant.logDeltaBatch_sound {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) (p q : Law A)
    (ha : a.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : a.logDeltaBatch xs = some ys) (i : Fin xs.size) (eps : Rat)
    (he : Model.toRat? xs[i.val] = some eps) (he0 : 0 ≤ eps) :
    LogDeltaHolds eps ys[i.val] p q ∧ LogDeltaHolds eps ys[i.val] q p :=
  a.representation.logDeltaBatch_sound p q (a.representation_sound p q ha hp hq) hp hq xs ys hy i eps he he0

def MultiDPAccountant.epsilonBatch {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) : Curve :=
  a.representation.epsilonBatch

theorem MultiDPAccountant.epsilonBatch_sound {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) (p q : Law A)
    (ha : a.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : a.epsilonBatch xs = some ys) (i : Fin xs.size) (l : Rat)
    (he : Model.toRat? xs[i.val] = some l) :
    EpsilonHolds l ys[i.val] p q ∧ EpsilonHolds l ys[i.val] q p :=
  a.representation.epsilonBatch_sound p q (a.representation_sound p q ha hp hq) hp hq xs ys hy i l he

def MultiDPAccountant.allows {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) (b : ApproxDP) : Bool :=
  a.representation.allows b

theorem MultiDPAccountant.allows_sound {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) (b : ApproxDP) (p q : Law A)
    (ha : a.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (h : a.allows b = true) : b.Holds p q ∧ b.Holds q p :=
  a.representation.allows_sound b p q (a.representation_sound p q ha hp hq) hp hq h

end OpenDP
