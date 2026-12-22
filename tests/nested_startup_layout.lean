module

import OpenDP.Dynamic.ReferenceRouter

open OpenDP OpenDP.Dynamic

set_option warningAsError true

open ReferenceModel in
-- The same native value can lose one of two client tokens without
-- losing its route. The final release disables that route and keeps the
-- unrelated route and both physical read heads unchanged.
private theorem nativeAliasLastRelease {Slot : Bool → Type} {refs : NativeReferences Unit}
    {related : Void IO.RealWorld → World Slot → Prop} {w : World Slot} {nw nu nv : Void IO.RealWorld} {name other : Nat}
    (sim : NativeAliases refs () name related) (entry : related nw w) (good : WellNamed w)
    (owned : w.aliases name = 2) (ne : other ≠ name)
    (first : refs.release () nw nu) (last : refs.release () nu nv) :
    let middle := setAliases w name 1
    let final := setAliases middle name 0
    related nv final ∧ route middle name = route w name ∧ route final name = none ∧
      route final other = route w other ∧ final.head = w.head := by
  let middle := setAliases w name 1
  have one := sim.turn .release (n := 1) entry owned good first
  have two := sim.turn .release (n := 0) one.1 (show middle.aliases name = 1 by simp [middle,setAliases]) one.2.2.1 last
  obtain ⟨_,_,_,_,_,_,_,_,_,frame₁,route₁⟩ := one
  obtain ⟨finish,_,_,_,_,_,_,_,_,frame₂,route₂⟩ := two
  exact ⟨finish,route₁,route₂,(frame₂ other ne).trans (frame₁ other ne),rfl⟩

#print axioms nativeAliasLastRelease

local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

-- Start from the exact successful checked constructors, not an alternate
-- implementation of either product. The middle result may be a queryable:
-- changing the shape must not move it to a different receipt position.
private theorem mixedNestedLayout (ordinary interactive last mid root : PackedMeasurement)
    (inner : PackedMeasurement.compose [interactive,last] = .ok mid)
    (outer : ordinary.pair mid = .ok root) (x : Domain.Carrier mid.input.D) :
    ∃ (key : root.input = mid.input)
      (layout : StartupLayout ((show mid.input.Meas Value from key ▸ root.value).eval x)),
      layout.actions.length = 3 ∧
      ∀ a b c, layout.result [a,b,c] = a.pair (.list #[b,c]) := by
  obtain ⟨ms,midKey,_,_⟩ := PackedMeasurement.compose_execution interactive [last] mid inner
  let xx : Domain.Carrier interactive.input.D := midKey ▸ x
  let ev (m : interactive.input.Meas Value) := m.eval xx
  obtain ⟨ms',key,ls,l,aligned,atoms,actions,result,_⟩ := StartupLayout.checkedCompose interactive [last] mid inner xx
    (fun ms ls => ls = StartupLayout.Roster.atoms ev ms) (fun ms _ => ⟨StartupLayout.Roster.atoms ev ms,rfl⟩)
  subst ls
  have keyEq : midKey = key := Subsingleton.elim _ _
  cases keyEq
  let right : StartupLayout (mid.value.eval x) := StartupLayout.ofKeyAt midKey x l
  have rightLen : right.actions.length = 2 := by
    rw [show right.actions = l.actions by exact StartupLayout.ofKeyAt_actions ..,actions,StartupLayout.Roster.atoms_actions,List.length_map]
    exact aligned.length_eq.symm
  have rightShape (b c : Value) : right.result [b,c] = .list #[b,c] := by
    rw [show right.result = l.result by exact StartupLayout.ofKeyAt_result ..,result]
    change Value.list ((StartupLayout.Roster.atoms ev ms').result [b,c]).toArray = _
    rw [StartupLayout.Roster.atoms_result ev ms' [b,c] aligned.length_eq]
  let left (key : ordinary.input = mid.input) := StartupLayout.leaf ((show mid.input.Meas Value from key ▸ ordinary.value).eval x)
  obtain ⟨key,out,layout,leaves,shape,_⟩ := StartupLayout.checkedPair ordinary mid root outer x left right
  refine ⟨out,layout,?_,?_⟩
  · rw [leaves,List.length_append,rightLen]; rfl
  · intro a b c
    rw [shape]
    change a.pair (right.result [b,c]) = _
    rw [rightShape]

#print axioms mixedNestedLayout

open ReferenceModel
open MeasureTheory

private def Slots : Bool → Type
  | false => Nat
  | true => Bool

private def init : (i : Bool) → Compact.Sampler (Nat × Option (Slots i))
  | false => Compact.Sampler.geom.map fun j => (j,some j)
  | true => Compact.Sampler.pure (0,some true)

private theorem initNormalized : ∀ i, (init i).Normalized
  | false => Compact.Sampler.normalized_bind _ _ Compact.Sampler.geom_normalized (fun _ => Compact.Sampler.pure_normalized _)
  | true => Compact.Sampler.pure_normalized _

private def afterStartup : List Nat → FreshProgram Slots Nat 1
  | 0 :: _ => .stop
  | _ => .draw Compact.Sampler.geom Compact.Sampler.geom_normalized (fun _ w => w)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => .stop)

private theorem startupReopenMixed (xs ys : List Sampling.Byte) (first next : Nat) :
    let w := fun z => advance (seed (Slot := Slots) z) false xs.length
    let vs : StartupValues Slots Nat [false,true] := ((first,some first),(0,some true),())
    let log := if first = 0 then [] else [next]
    coins (history xs ys ∩ {z | ∃ cs d u, StartupPath init 0 [false,true] (Compact.cursor []) (w z) vs cs d u ∧
      (afterStartup [first,0]).exec u log}) =
    coins (history xs ys) * ((startupSampler init [false,true]).law vs *
      (if first = 0 then 1 else Compact.Sampler.geom.law next)) := by
  dsimp only
  have eq := (startup_then_fresh init [false,true] initNormalized xs ys (fun z => advance (seed z) false xs.length)
    (fun z _ => ⟨rfl,by simp [advance,seed,empty]⟩) afterStartup ((first,some first),(0,some true),())
    (if first = 0 then [] else [next])).2
  change _ = coins (history xs ys) * (_ * (if first = 0 then 1 else Compact.Sampler.geom.law next))
  cases first with
  | zero => simpa [startupPublic,afterStartup,FreshProgram.law] using eq
  | succ k => simpa [startupPublic,afterStartup,FreshProgram.law] using eq

#print axioms startupReopenMixed
