import OpenDP.Samplers.Checkpoint

open OpenDP.Compact
open OpenDP.Compact.Sampler
open OpenDP.Sampling (Byte)

def geoBody (n : Nat) : Checkpoint (Sum Nat Nat) :=
  Checkpoint.atomic (geomBody n)

theorem geoProgress : Sampler.Progress (Checkpoint.initialBody geoBody) := by
  intro n c t d h
  change (geoBody n).run c = some (.inr t,d) at h
  rw [geoBody,Checkpoint.run_atomic] at h
  exact geomProgress n c t d h

def afterByte (g : Checkpoint Nat) (n : Nat) : Checkpoint (Sum Nat Nat) :=
  g.bind fun k => Checkpoint.atomic (Sampler.pure (if k == 0 then .inr (n+1) else .inl (n+k)))

def outerBody (g : Checkpoint Nat) (n : Nat) : Checkpoint (Sum Nat Nat) :=
  (Checkpoint.atomic byte).bind fun _ => afterByte g n

theorem outerProgress (g : Checkpoint Nat) :
    Sampler.Progress (Checkpoint.initialBody (outerBody g)) := by
  intro n c t d h
  change (outerBody g n).run c = some (.inr t,d) at h
  rw [outerBody,Checkpoint.run_bind,Checkpoint.run_atomic] at h
  exact bind_left_consumes byte
    (fun _ => (afterByte g n).spec (afterByte g n).initial)
    (fun _ _ _ h => Cursor.read_progress h) c (.inr t) d h

#eval show IO Unit from do
  let g := Checkpoint.loop geoBody geoProgress 0
  let outer := Checkpoint.loop (outerBody g) (outerProgress g) 0
  let p := outer.bind fun n => (Checkpoint.atomic byte).bind fun b =>
    Checkpoint.atomic (Sampler.pure (n,b.val))
  -- First outer iteration completes with a zero geometric count.
  -- Second inner loop suspends after consuming two low bytes.
  -- It resumes twice, then the outer loop and following bind finish.
  let buf : List Byte := [10,200,20,1,2]
  let chunks : List (List Byte) := [[3],[200,99],[42]]
  unless p.replay p.initial buf chunks == some ((4,99),[42]) do
    throw (IO.userError "nested loop/bind replay mismatch")
  match outer.step outer.initial (cursor buf) with
  | .inl _ => throw (IO.userError "loop completed before success")
  | .inr (s,d) =>
    unless d.view.isEmpty && outer.replay s [3,200,99] [] == some (4,[99]) do
      throw (IO.userError "nested iteration state not committed")
