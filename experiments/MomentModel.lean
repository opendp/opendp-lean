import OpenDP

/-!
Stage 5 step 1: model requirements against the old families' requests.

For each fixture, the old family's logical requests (translated to terms, as
in stage 3) are compared with the requirements of the equivalent
`MomentEquation`, as sets of requests up to normalization (each request's
collected normalized monomials, up to order).

Run with `lake env lean experiments/MomentModel.lean`.
-/

open OpenDP OpenDP.Dynamic

namespace MomentModelExperiment

/-! ## Frozen oracle: values computed by the old modules on 2026-12-23 before stage 7 deleted them

The old families' logical requests, as printed by the pre-stage-7 version of this
experiment: `rowLogical` (`bindFitSingletonProducts?` over a `FitPlanLayout`'s summary
monomials) for the row and role fixtures (`LinearModelSpec.bind?`), `GroupedLinearLayout.requests?`
for the grouped panel, and `mixedEqualityRequests` of `ffiMakeMixedFitLayout`'s workload for
the mixed fixtures (and its residual T slots for the priority row). -/

/-- 2a vector X, intercept -/
def oldRow2a : List MomentStatRequest := [[⟨.rows,.singleton,(.keys []),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩,⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩]]

/-- 2b vector X, no intercept -/
def oldRow2b : List MomentStatRequest := [[⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩,⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩]]

/-- 2c vector X, response square -/
def oldRow2c : List MomentStatRequest := [[⟨.rows,.singleton,(.keys []),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩,⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨4,0⟩,⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩]]

/-- 2h complete Gram, 8 features -/
def oldRow2h : List MomentStatRequest := [[⟨.rows,.singleton,(.keys []),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨5,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨6,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨7,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨8,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨5,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨6,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨7,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨5,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨6,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨7,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨5,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨6,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨7,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩,⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩,⟨5,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩,⟨6,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩,⟨7,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨4,0⟩,⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨4,0⟩,⟨5,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨4,0⟩,⟨6,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨4,0⟩,⟨7,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨5,0⟩,⟨5,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨5,0⟩,⟨6,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨5,0⟩,⟨7,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨6,0⟩,⟨6,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨6,0⟩,⟨7,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨7,0⟩,⟨7,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨8,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨8,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨8,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩,⟨8,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨4,0⟩,⟨8,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨5,0⟩,⟨8,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨6,0⟩,⟨8,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨7,0⟩,⟨8,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨8,0⟩,⟨8,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩]]

/-- interaction x1·x2 -/
def oldRowInteraction : List MomentStatRequest := [[⟨.rows,.singleton,(.keys []),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨0,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨1,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨1,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩]]

/-- weight w -/
def oldRowWeight : List MomentStatRequest := [[⟨.rows,.singleton,(.keys []),[⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨0,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨1,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩]]

/-- scaler (vector X) -/
def oldRowScaler : List MomentStatRequest := [[⟨.rows,.singleton,(.keys []),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩]]

/-- iv(d, z) -/
def oldIV : List MomentStatRequest := [[⟨.rows,.singleton,(.keys []),[⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩]]

/-- iv(d, z), reduced response square -/
def oldIVResponseSquare : List MomentStatRequest := [[⟨.rows,.singleton,(.keys []),[⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨2,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨2,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩]]

/-- offset(o) -/
def oldOffset : List MomentStatRequest := [[⟨.rows,.singleton,(.keys []),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨3,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨4,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩]]

/-- grouped panel 7 (absorbed person) -/
def oldGroupedPanel : List MomentStatRequest := [[⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩]]

/-- mixed: (1 + x | person) -/
def oldMixedPerson : List MomentStatRequest := [[⟨.rows,(.keys [0]),(.keys []),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨1,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩,⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩,⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩,⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨1,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩,⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩,⟨1,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩],[⟨0,0⟩,⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩,⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩,⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩],[⟨0,0⟩,⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩,⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩,⟨0,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨1,0⟩],[⟨0,0⟩,⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩,⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩,⟨1,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩],[⟨0,0⟩,⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩],[⟨0,0⟩,⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩,⟨0,0⟩],[⟨0,0⟩,⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩,⟨0,0⟩],[⟨0,0⟩,⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩,⟨1,0⟩],[⟨0,0⟩,⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys [0]),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys [0]),[⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩,⟨.rows,(.keys [0]),(.keys [0]),[],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys [0]),[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),.singleton,[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys [0]),[],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩,⟨.rows,(.keys [0]),(.keys [0]),[⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys [0]),[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩,⟨.rows,(.keys [0]),(.keys [0]),[],[⟨0,0⟩,⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩,⟨.rows,(.keys [0]),(.keys [0]),[⟨0,0⟩,⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩,⟨.rows,(.keys [0]),(.keys [0]),[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys [0]),[⟨0,0⟩],[⟨0,0⟩,⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩,⟨.rows,(.keys [0]),(.keys [0]),[⟨0,0⟩,⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),.singleton,[],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩,⟨.rows,(.keys [0]),.singleton,[⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys [0]),[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys [0]),[⟨0,0⟩,⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩,⟨.rows,(.keys [0]),(.keys [0]),[⟨0,0⟩],[⟨0,0⟩,⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys [0]),[⟨0,0⟩,⟨0,0⟩],[⟨0,0⟩,⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),.singleton,[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys [0]),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys [0]),[⟨0,0⟩],[],⟨.rows,none⟩,(1 : Rat)⟩,⟨.rows,.singleton,(.keys [0]),[],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys [0]),[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,.singleton,[],[],⟨.rows,none⟩,(1 : Rat)⟩]]

/-- mixed: (1 | site) -/
def oldMixedSite : List MomentStatRequest := [[⟨.rows,(.keys [1]),(.keys []),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),(.keys []),[],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),(.keys []),[],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),(.keys []),[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),(.keys []),[⟨0,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),(.keys []),[⟨1,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),(.keys [1]),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),.singleton,[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys [1]),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,.singleton,[],[],⟨.rows,none⟩,(1 : Rat)⟩]]

/-- mixed: (1 | site) + (1 | person) -/
def oldMixedSitePerson : List MomentStatRequest := [[⟨.rows,(.keys [1]),(.keys []),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),(.keys []),[],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),(.keys []),[],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),(.keys []),[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),(.keys []),[⟨0,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),(.keys []),[⟨1,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨1,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),(.keys [1]),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),(.keys [0]),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),.singleton,[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys [1]),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys [0]),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),.singleton,[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys [1]),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys [0]),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,.singleton,[],[],⟨.rows,none⟩,(1 : Rat)⟩]]

/-- mixed (1 | site) with panel 7: two equations -/
def oldMixedPanel : List MomentStatRequest := [[⟨.rows,(.keys [1]),(.keys []),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),(.keys []),[],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),(.keys []),[],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),(.keys []),[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),(.keys []),[⟨0,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),(.keys []),[⟨1,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨1,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),(.keys [1]),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [1]),.singleton,[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys [1]),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,.singleton,[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨0,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,(.keys [0]),(.keys []),[⟨1,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩]]

/-- priority (gain 0.5): old slots vs prioritized -/
def oldMixedPriority : List MomentStatRequest := [[⟨.rows,.singleton,(.keys []),[],[],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩],[⟨0,0⟩],⟨.rows,none⟩,(1 : Rat)⟩],
  [⟨.rows,.singleton,(.keys []),[⟨0,0⟩],[⟨1,0⟩],⟨.rows,none⟩,(1 : Rat)⟩]]


def canon (r : MomentStatRequest) : List (Rat × Multiset MomentTermAtom) := momentCollectMonomials (r.terms 1)

def sameRequest (a b : MomentStatRequest) : Bool := (canon a).Perm (canon b) |> decide

def missing (xs ys : List MomentStatRequest) : List MomentStatRequest :=
  xs.filter fun x => !ys.any (sameRequest x)

def line (label : String) (old new : List MomentStatRequest) : IO Unit := do
  let a := missing old new
  let b := missing new old
  IO.println s!"| {label} | {old.length} | {new.length} | {a.length} | {b.length} | {a.isEmpty && b.isEmpty} |"

def v (c : Nat) : MomentModelTerm := [⟨c,0⟩]

def partRows : IO Unit := do
  IO.println "Row family (Part B designs, logical requests of the old summary layout):"
  IO.println "| fixture | old | new | old not in new | new not in old | equal |"
  IO.println "|---|---|---|---|---|---|"
  -- fields: a vector X of 4 coordinates (field 0), then a scalar response (field 1)
  for (label,icpt,rg,old) in [("2a vector X, intercept",true,false,oldRow2a),("2b vector X, no intercept",false,false,oldRow2b),
      ("2c vector X, response square",true,true,oldRow2c)] do
    let e : MomentEquation := {responses := [4], terms := (List.range 4).map v, intercept := icpt, responseGram := rg}
    line label old e.requests
  -- 8 scalar features and a response
  let e2h : MomentEquation := {responses := [8], terms := (List.range 8).map v, responseGram := true}
  line "2h complete Gram, 8 features" oldRow2h e2h.requests
  -- products of terms (interactions) and a weight
  line "interaction x1·x2" oldRowInteraction
    ({responses := [2], terms := [v 0,v 1,[⟨0,0⟩,⟨1,0⟩]]} : MomentEquation).requests
  line "weight w" oldRowWeight
    ({responses := [1], terms := [v 0], weight := some 2} : MomentEquation).requests
  -- scaler: sums and squares of a vector field
  line "scaler (vector X)" oldRowScaler
    ({responses := [], terms := (List.range 4).map v, diagonal := true} : MomentEquation).requests

/-- Instruments and offset: the union of the old bound layouts' requests. -/
def partRoles : IO Unit := do
  IO.println ""
  IO.println "Roles (old `LinearModelSpec.bind?`, union of its layouts' requests):"
  IO.println "| fixture | old | new | old not in new | new not in old | equal |"
  IO.println "|---|---|---|---|---|---|"
  -- fields: x 0, z 1, d 2, y 3, o 4
  line "iv(d, z)" oldIV
    ({responses := [3], terms := [v 0], endogenous := [⟨2,0⟩], instruments := [⟨1,0⟩]} : MomentEquation).requests
  line "iv(d, z), reduced response square" oldIVResponseSquare
    ({responses := [3], terms := [v 0], endogenous := [⟨2,0⟩], instruments := [⟨1,0⟩], responseGram := true} : MomentEquation).requests
  line "offset(o)" oldOffset
    ({responses := [3], terms := [v 0], offset := some 4} : MomentEquation).requests

/-! ## Person fixtures: lanes person 0, site 1; coordinates x 0, y 1 -/

def partPerson : IO Unit := do
  IO.println ""
  IO.println "Grouped and mixed (old person-level layouts; key g is lane g+1, the person lane 0):"
  IO.println "| fixture | old | new | old not in new | new not in old | equal |"
  IO.println "|---|---|---|---|---|---|"
  let base : MomentEquation := {responses := [1], terms := [v 0], responseGram := true}
  -- grouped panel 7 on the person, no intercept
  line "grouped panel 7 (absorbed person)" oldGroupedPanel
    ({responses := [1], terms := [v 0], intercept := false, blocks := [{keys := [0], kind := .absorbed}]} : MomentEquation).requests
  line "mixed: (1 + x | person)" oldMixedPerson
    {base with blocks := [{keys := [0], terms := [[],v 0]}]}.requests
  line "mixed: (1 | site)" oldMixedSite
    {base with blocks := [{keys := [1]}]}.requests
  line "mixed: (1 | site) + (1 | person)" oldMixedSitePerson
    {base with blocks := [{keys := [1]},{keys := [0]}]}.requests
  -- the mixed panel (mode 14): the same model and an absorbed-person equation
  let m : MomentModel := ⟨[("mixed",{base with blocks := [{keys := [1]}]}),
    ("panel",{base with blocks := [{keys := [0], kind := .absorbed}]})]⟩
  line "mixed (1 | site) with panel 7: two equations" oldMixedPanel m.requests
  line "priority (gain 0.5): old slots vs `prioritized`" oldMixedPriority
    {base with blocks := [{keys := [1]}]}.prioritized

/-! ## Temporal: person windows (lanes person 0, slot 1), y coordinate 0 -/

def complete (lags : List Nat) : List MomentStatRequest :=
  let cols : List (List MomentFactor) := [[]] ++ lags.map (fun h => [⟨0,h⟩]) ++ [[⟨0,0⟩]]
  let n := cols.length
  ((List.range n).flatMap fun i => (List.range (n-i)).map fun j => (cols[i]!,cols[i+j]!)).map
    fun (l,r) => [{sample := .windows [0] 1 lags, outer := .singleton, inner := .singleton, left := l, right := r}]

def partTemporal : IO Unit := do
  IO.println ""
  IO.println "Temporal (stage 3 K1, Python complete(lags)):"
  IO.println "| fixture | old | new | old not in new | new not in old | equal |"
  IO.println "|---|---|---|---|---|---|"
  let ar (lags : List Nat) : MomentEquation :=
    {responses := [0], terms := lags.map (fun h => [⟨0,h⟩]), series := some ([0],1), responseGram := true}
  line "ar1 y ~ lag(y,1)" (complete [1]) (ar [1]).requests
  line "ar2 y ~ lag(y,1) + lag(y,2)" (complete [1,2]) (ar [1,2]).requests
  let m : MomentModel := ⟨[("ar1",ar [1]),("gap",ar [2]),("ar2",ar [1,2])]⟩
  line "ar1, gap, ar2 in one model" (complete [1] ++ complete [2] ++ complete [1,2]).dedup m.requests

end MomentModelExperiment

#eval show IO Unit from do
  MomentModelExperiment.partRows
  MomentModelExperiment.partRoles
  MomentModelExperiment.partPerson
  MomentModelExperiment.partTemporal
