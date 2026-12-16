import OpenDP.Dynamic.AdmissionReplay

open OpenDP OpenDP.Dynamic

-- A first start at the root fixes the selected child's kind, and the
-- nested start is decoded in that child's empty local history. The
-- new token is at the nested path, not another new outer slot.
example {o : PackedOdometer} {I Q A H R : Type} (cfg : RecursiveBranch o I Q A H R)
    {owners : ∀ i, RecursiveOwnership (cfg.child i)} {reports : ∀ i, RecursiveReports o (cfg.child i)}
    (below : ∀ i, RecursiveAdmissions (owners i) (reports i)) (i : I) (q : Q) (a : A) (next : R) (j : Nat)
    (admitted : cfg.charge cfg.initial (cfg.cost i) = some next) (born : (below i).birth [] q a = some [j]) :
    cfg.birth below [(.inl i,some (.inl 0))] (.inr (0,q)) (some (.inr a)) = some [0,j] := by
  simp [RecursiveBranch.birth,concurrentReplay,concurrentReplayStep,admitted,born]