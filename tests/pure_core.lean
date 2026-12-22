import OpenDP.PureCore.LaplaceFilter

open OpenDP OpenDP.PureCore OpenDP.PureCore.Runtime

private abbrev input := integerInput
private def accountant : Accountant := (dpFilter 2 (by decide)).toAccountant
private def fixed : Accountant := (dpFixed [2,2] (by simp)).toAccountant
private def scaleOne : { s : Nat // 0 < s } := ⟨1, by decide⟩

/-- The native startup and routing transcript for these parameters has a
    closed mathematical core: the fixed parent reserves a filter's full
    cap, and the child can select Laplace requests at any history. -/
theorem nestedLaplacePrivacy (analyst : Analyst
    (ConcurrentQuery Unit (ConcurrentQuery LaplaceIndex Unit))
    (ConcurrentAnswer (ConcurrentAnswer (Except LaplaceFailure Int)))) (n : Nat) :
    let m := (nestedSpec 1 fixed accountant).val
    let p := m.machine.protocol
    (PrivacyGuarantee.pureDP (Numerics.roundUp 4)).Holds
      (p.view (input 0) analyst n) (p.view (input 1) analyst n) := by
  apply ((nestedSpec 1 fixed accountant).val.private' (input 0) (input 1) (1 : Nat) _ ?_ ?_).views analyst n
  · change integralRadiusClose (1 : Nat) (integerAbsoluteClose (A := Int) 0 1)
    rw [integralRadiusClose_nat]
    change (0 : Int) ≤ 1+1 ∧ (1 : Int) ≤ 0+1
    decide
  · simp [nestedSpec, composeInteger, compose, fixed, dpFixed, DPAccountant.toAccountant,
      integerCovers]
    norm_num

theorem nestedLaplaceReportsPrivacy :
    let p := (nestedSpec 1 fixed accountant).val.machine.protocol
    (p.withPublicTurns (nestedReportAfter 1 fixed accountant)).TranscriptPrivate
      (input 0) (input 1) (.pureDP (Numerics.roundUp 4)) := by
  exact Protocol.withPublicTurns_private _ _ _ _ _ nestedLaplacePrivacy

#print axioms nestedLaplaceReportsPrivacy

/-- Positive slack: a fixed-slot approximate-zCDP parent admits child
    approximate-zCDP filters, each with positive δ, that in turn admit
    Laplace releases (promoted from pure DP to zCDP). The closure theorem
    must build mechanism-level mixture witnesses for every admitted child. -/
private def zParent : Accountant := (zcdpFixed [(1,1/10),(1,1/10)] (by norm_num)).toAccountant
private def zChild : Accountant := (zcdpFilter (1,1/10) (by norm_num)).toAccountant

theorem nestedZCDPPrivacy :
    let p := (nestedSpec 1 zParent zChild).val.machine.protocol
    InteractivePrivacy p (input 0) (input 1)
      (.symmetric { zcdp := some ⟨2, productSlack (1/10) (productSlack (1/10) 0)⟩ }) := by
  apply (nestedSpec 1 zParent zChild).val.private' (input 0) (input 1) (1 : Nat) _ ?_ ?_
  · change integralRadiusClose (1 : Nat) (integerAbsoluteClose (A := Int) 0 1)
    rw [integralRadiusClose_nat]
    change (0 : Int) ≤ 1+1 ∧ (1 : Int) ≤ 0+1
    decide
  · simp [nestedSpec, composeInteger, compose, zParent, zcdpFixed, ZCDPAccountant.toAccountant,
      integerCovers, scalarMixtureTotal]
    norm_num

theorem nestedZCDPReportsPrivacy :
    let p := (nestedSpec 1 zParent zChild).val.machine.protocol
    (p.withPublicTurns (nestedReportAfter 1 zParent zChild)).TranscriptPrivate (input 0) (input 1)
      (.symmetric { zcdp := some ⟨2, productSlack (1/10) (productSlack (1/10) 0)⟩ }) :=
  Protocol.withPublicTurns_private _ _ _ _ _ nestedZCDPPrivacy.views

#print axioms nestedZCDPReportsPrivacy

/-- Positive slack under adaptive selection: the parent's open catalogue
    lets the analyst pick, after any history, the (ρ, δ) cap of the next
    child filter, with δ > 0. -/
private abbrev ZBudget := { b : Rat × Rat // 0 ≤ b.1 ∧ 0 < b.2 ∧ b.2 < 1 }

private def zChildOf (b : ZBudget) : Accountant :=
  (zcdpFilter b.val ⟨b.property.1, b.property.2.1.le, b.property.2.2⟩).toAccountant

private def adaptiveSpec :=
  composeInteger 1 zParent (fun b : ZBudget => filterSpec 1 (zChildOf b))

theorem adaptiveZCDPPrivacy :
    let p := adaptiveSpec.val.machine.protocol
    InteractivePrivacy p (input 0) (input 1)
      (.symmetric { zcdp := some ⟨2, productSlack (1/10) (productSlack (1/10) 0)⟩ }) := by
  apply adaptiveSpec.val.private' (input 0) (input 1) (1 : Nat) _ ?_ ?_
  · change integralRadiusClose (1 : Nat) (integerAbsoluteClose (A := Int) 0 1)
    rw [integralRadiusClose_nat]
    change (0 : Int) ≤ 1+1 ∧ (1 : Int) ≤ 0+1
    decide
  · simp [adaptiveSpec, composeInteger, compose, zParent, zcdpFixed, ZCDPAccountant.toAccountant,
      integerCovers, scalarMixtureTotal]
    norm_num

#print axioms adaptiveZCDPPrivacy

private def check (p : Bool) (message : String) : IO Unit :=
  unless p do throw (IO.userError message)

private def noEntropy (_ : ByteArray) : IO ByteArray := pure ByteArray.empty

private def drawOnStep : Machine Unit Unit Int where
  State := Unit
  init _ := Compact.Sampler.pure ()
  step _ _ _ := Compact.Sampler.map (fun a => ((),a)) (laplaceAt 1 1 (by decide) (by decide) 0)
  init_normalized _ := Compact.Sampler.pure_normalized _
  step_normalized _ _ _ := Compact.Sampler.map_normalized _ _ (laplaceAt_normalized _ _ _ _ _)

#eval show IO Unit from do
  let root ← openNested systemFill (input 7) 1 fixed accountant
  let sameHandle := root
  let .released first ← root.submit () | throw (IO.userError "first child denied")
  let .released second ← sameHandle.submit () | throw (IO.userError "second child denied")
  let .denied ← root.submit () | throw (IO.userError "alias did not share the parent budget")
  check ((show Option Rat from (← root.report 1)) == some 4) "parent did not reserve both caps"
  let .released failure ← first.submit (scaleOne,.declaredFailure) | throw (IO.userError "failure denied")
  let .released (.error .declared) ← failure.submit () | throw (IO.userError "wrong declared outcome")
  let .released ok ← first.submit (scaleOne,.release) | throw (IO.userError "success after failure denied")
  let .released (.ok _) ← ok.submit () | throw (IO.userError "release failed")
  let .denied ← first.submit (scaleOne,.release) | throw (IO.userError "failure was not charged")
  check ((show Option Rat from (← first.report 1)) == some 2) "incorrect child ledger"
  check ((show Option Rat from (← first.report 0)) == some 0) "report failed to re-evaluate at a different radius"
  check ((show Option Rat from (← second.report 1)) == some 0) "child cells were not independent"
  check ((show Option Rat from (← root.report 1)) == some 4) "child expenditure changed the parent charge"
  let active ← IO.mkRef (none : Option (FilterHandle Rat))
  let observed ← IO.mkRef false
  let busySeen ← IO.mkRef false
  let filter ← openFilter (fun _ => do
    -- The release can snapshot its public ledger while the private
    -- sampler is running. An accounting lock across sampling would deadlock.
    let saved ← active.get
    if let some handle := saved then
      observed.set ((show Option Rat from (← handle.report 1)) == some 1)
      -- A submission while the reserved release runs is busy, not denied.
      if let .busy ← handle.submit (scaleOne,.release) then busySeen.set true
    return ByteArray.empty) (input 7) 1 (dpFilter 1 (by decide)).toAccountant
  active.set (some filter)
  let .infrastructureFailure ← filter.submit (scaleOne,.release) | throw (IO.userError "expected entropy failure")
  active.set none
  check (← observed.get) "reservation was not committed before private computation"
  check (← busySeen.get) "a submission to a busy filter was not reported busy"
  check ((show Option Rat from (← filter.report 1)) == some 1) "entropy failure rolled back the charge"
  let .denied ← filter.submit (scaleOne,.release) | throw (IO.userError "entropy failure restored the budget")
  let machine ← ownMachine noEntropy drawOnStep ()
  let .infrastructureFailure ← machine.submit () | throw (IO.userError "expected step failure")
  let .poisoned ← machine.submit () | throw (IO.userError "failed machine was not poisoned")
  -- Approximate zCDP at runtime: a Laplace release at scale 1 costs ρ = 1/2.
  let z ← openNested systemFill (input 3) 1 zParent zChild
  let .released zc ← z.submit () | throw (IO.userError "zCDP child denied")
  check ((show Option (Rat × Rat) from (← z.report 1)) == some (1, 1/10)) "zCDP parent did not reserve the child's cap"
  let .released _ ← zc.submit (scaleOne,.release) | throw (IO.userError "zCDP release denied")
  let .released _ ← zc.submit (scaleOne,.release) | throw (IO.userError "second zCDP release denied")
  let .denied ← zc.submit (scaleOne,.release) | throw (IO.userError "zCDP filter overspent")
  check ((show Option (Rat × Rat) from (← zc.report 1)) == some (1, 0)) "incorrect zCDP child ledger"
  check ((← zc.report 2).isNone) "report outside the advertised map was served"
  pure ()