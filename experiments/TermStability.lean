import OpenDP

/-!
Stage 3 step 1: one statistic under the bounds distance.

`MomentStatTerm.close_le` (OpenDP/Transformations/MomentTermStability.lean)
bounds how far one term moves between tables that are close under a bounds
set. This file compares its radius with the old per-term radius
(`momentPairScalarRadius`, the tight branch of `momentPairScalarEnergy?`).

* Part A: every outer/inner shape, person-level bounds
  `{by: (id,), num_groups: 1, per_group: b, exclusive}` against the old
  person-level radius with at most `b` rows per person.
* Part B: the stage 0 workloads, row-level bounds `{by: (), per_group: d}`.
  The sum of squared per-term radii is set against the old person family's
  ideal squared radius (which also uses joint certificates) and the row
  family's (which uses structured block certificates). These certificates
  are ported in step 3 (P1–P5), so gaps here are expected and are not losses
  of the term bound.

Run with `lake env lean experiments/TermStability.lean`.
-/

open OpenDP OpenDP.Dynamic

namespace TermStability

/-! ## Frozen oracle: values computed by the old modules on 2026-12-23 before stage 7 deleted them

For each Part B workload: the field domain and the singleton-product pair
requests that the old `FitPlanLayout` / `FitRowBlock.workload?` /
`bindFitSingletonProducts?` chain derived from it, the old person family's
ideal squared radius (`compileEqualityMomentsProfileWithEval?` on those
requests, `program.radiusSq`) and the old row family's (sum of
`planCertifiedRowMoments?` block `sqBound`s on the old row workload), all at
n = 10^4, free size. -/

structure Frozen where
  label : String
  fields : MomentFieldDomain
  requests : List MomentPairRequest
  personSq : Rat
  rowSq : Rat

def frozen : List Frozen := [
  ⟨"1 scaler (vector X, sums + squares)",
    ⟨#[⟨4,(2 : Rat),false⟩]⟩,
    [[⟨.singleton,.all,[],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 0],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 3],[],(1 : Rat)⟩]],
    (2677278067682020558856996335734529/81129638414606681695789005144064 : Rat), (21 : Rat)⟩,
  ⟨"2a Gram, vector X, intercept",
    ⟨#[⟨4,(2 : Rat),false⟩, ⟨1,(1 : Rat),false⟩]⟩,
    [[⟨.singleton,.all,[],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 0],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 4],[],(1 : Rat)⟩]],
    (1014120480182583532463000280672769/20282409603651670423947251286016 : Rat), (26 : Rat)⟩,
  ⟨"2b Gram, vector X, no intercept",
    ⟨#[⟨4,(2 : Rat),false⟩, ⟨1,(1 : Rat),false⟩]⟩,
    [[⟨.singleton,.all,[0, 0],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 4],[],(1 : Rat)⟩]],
    (2596148429267413863486246070604761/81129638414606681695789005144064 : Rat), (20 : Rat)⟩,
  ⟨"2c Gram + response square, vector X",
    ⟨#[⟨4,(2 : Rat),false⟩, ⟨1,(1 : Rat),false⟩]⟩,
    [[⟨.singleton,.all,[],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 0],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[4, 4],[],(1 : Rat)⟩]],
    (4137611559144940876719421592287849/81129638414606681695789005144064 : Rat), (27 : Rat)⟩,
  ⟨"2d Gram, unit scalar fields, intercept",
    ⟨#[⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩]⟩,
    [[⟨.singleton,.all,[],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 0],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 4],[],(1 : Rat)⟩]],
    (1622592768292133711024548924376449/81129638414606681695789005144064 : Rat), (20 : Rat)⟩,
  ⟨"2e Gram, unit scalar fields, no intercept",
    ⟨#[⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩]⟩,
    [[⟨.singleton,.all,[0, 0],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 4],[],(1 : Rat)⟩]],
    (1135814937804493577091722048055129/81129638414606681695789005144064 : Rat), (14 : Rat)⟩,
  ⟨"2g complete Gram (with y²), unit scalars, intercept",
    ⟨#[⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩]⟩,
    [[⟨.singleton,.all,[],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 0],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[4, 4],[],(1 : Rat)⟩]],
    (425930601676685087165557877245369/20282409603651670423947251286016 : Rat), (21 : Rat)⟩,
  ⟨"2h complete Gram (with y²), unit scalars, 8 features",
    ⟨#[⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩]⟩,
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
      [⟨.singleton,.all,[8, 8],[],(1 : Rat)⟩]],
    (1089387234571134652100102354329/19807040628566084398385987584 : Rat), (55 : Rat)⟩,
  ⟨"2f Gram, scalar fields radius 2, intercept",
    ⟨#[⟨1,(2 : Rat),false⟩, ⟨1,(2 : Rat),false⟩, ⟨1,(2 : Rat),false⟩, ⟨1,(2 : Rat),false⟩, ⟨1,(2 : Rat),false⟩]⟩,
    [[⟨.singleton,.all,[],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 0],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 4],[],(1 : Rat)⟩]],
    (4969190352894659313781470151647721/20282409603651670423947251286016 : Rat), (245 : Rat)⟩,
  ⟨"3 clipped design (radius 2 of 4 scalars radius 10)",
    ⟨#[⟨1,(10 : Rat),false⟩, ⟨1,(10 : Rat),false⟩, ⟨1,(10 : Rat),false⟩, ⟨1,(10 : Rat),false⟩, ⟨1,(10 : Rat),false⟩, ⟨4,(2 : Rat),false⟩]⟩,
    [[⟨.singleton,.all,[],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[6],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[7],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[8],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[5, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[5, 6],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[5, 7],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[5, 8],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[6, 6],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[6, 7],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[6, 8],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[7, 7],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[7, 8],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[8, 8],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[4, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[4, 6],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[4, 7],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[4, 8],[],(1 : Rat)⟩]],
    (35149415843128345010463052283838841/20282409603651670423947251286016 : Rat), (521 : Rat)⟩,
  ⟨"4 factor, 5 levels, plus one numeric",
    ⟨#[⟨1,(1 : Rat),false⟩, ⟨1,(4 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨5,(1 : Rat),true⟩]⟩,
    [[⟨.singleton,.all,[],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[6],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[7],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 0],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 6],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 7],[],(1 : Rat)⟩],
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
      [⟨.singleton,.all,[0, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 6],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 7],[],(1 : Rat)⟩]],
    (91270843216432519832385527018281/5070602400912917605986812821504 : Rat), (5 : Rat)⟩,
  ⟨"5 weighted Gram, vector X, weight ≤ 3",
    ⟨#[⟨4,(2 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(3 : Rat),true⟩]⟩,
    [[⟨.singleton,.all,[5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[4, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 0, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 1, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 2, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 3, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 1, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 2, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 3, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 2, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 3, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 3, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 4, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 4, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 4, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 4, 5],[],(1 : Rat)⟩]],
    (8853271791993954157123941414138529/5070602400912917605986812821504 : Rat), (234 : Rat)⟩,
  ⟨"5b weighted Gram, unit scalar fields, weight ≤ 3",
    ⟨#[⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(3 : Rat),true⟩]⟩,
    [[⟨.singleton,.all,[5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[4, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 0, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 1, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 2, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 3, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 1, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 2, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 3, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 2, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 3, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 3, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 4, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 4, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 4, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 4, 5],[],(1 : Rat)⟩]],
    (14603334914629202915843904627716761/81129638414606681695789005144064 : Rat), (180 : Rat)⟩,
  ⟨"5c weighted Gram, scalar fields radius 2, weight ≤ 3",
    ⟨#[⟨1,(2 : Rat),false⟩, ⟨1,(2 : Rat),false⟩, ⟨1,(2 : Rat),false⟩, ⟨1,(2 : Rat),false⟩, ⟨1,(2 : Rat),false⟩, ⟨1,(3 : Rat),true⟩]⟩,
    [[⟨.singleton,.all,[5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[4, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 0, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 1, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 2, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 3, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 1, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 2, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 3, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 2, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 3, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 3, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 4, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 4, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 4, 5],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 4, 5],[],(1 : Rat)⟩]],
    (11180678294012983350269581283654281/5070602400912917605986812821504 : Rat), (2205 : Rat)⟩,
  ⟨"6 IV reduced design (x, d; z1, z2), unit scalars",
    ⟨#[⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩, ⟨1,(1 : Rat),false⟩]⟩,
    [[⟨.singleton,.all,[],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 0],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 1],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 2],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[1, 3],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[0, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[2, 4],[],(1 : Rat)⟩],
      [⟨.singleton,.all,[3, 4],[],(1 : Rat)⟩]],
    (91270843216432519832385527018281/5070602400912917605986812821504 : Rat), (18 : Rat)⟩
]

def toF (q : Rat) : Float := momentDecodeRat q

def fmt (q : Rat) : String :=
  let x := toF q
  if x == 0 then "0" else toString ((x*1e4).round/1e4)

/-! ## Part A: shapes -/

def groupName : MomentPairGroup → String
  | .all => "all" | .key _ => "site" | .privacyUnit => "person" | .singleton => "singleton"

/-- Person lane 0, so `ofPair` maps the person to `keys [0]` and site 0 to `keys [1]`. -/
def personBounds (b : Nat) (k : Nat := 1) : List MomentBound :=
  [{lanes := [0], groups := some k, perGroup := some b, exclusive := true}]

/-- Magnitudes: field 0 at most 2, field 1 at most 1. -/
def mag (j : Nat) : Rat := if j = 0 then 2 else 1

def oldRadius (t : MomentPairTerm) (b : Nat) : Rat :=
  let A := momentPairProductMagnitude mag t.left
  let B := momentPairProductMagnitude mag t.right
  let R := momentSqrtUpper (momentPairTermEnergy mag t)
  min (momentPairInsertionFactor t.outer t.inner*(b : Rat)*R^2)
    (momentPairScalarRadius t.outer t.inner t.left t.right b A B R)

def newRadius (t : MomentPairTerm) (bs : List MomentBound) : Option Rat :=
  (MomentStatTerm.ofPair t).radius? bs (momentPairProductMagnitude mag t.left)
    (momentPairProductMagnitude mag t.right)

def groups : List MomentPairGroup := [.singleton,.all,.key 0,.privacyUnit]

def shapes : List MomentPairTerm :=
  (groups.flatMap fun g => groups.map fun h => ⟨g,h,[0],[1],1⟩) ++
    [⟨.privacyUnit,.singleton,[],[],1⟩,⟨.privacyUnit,.all,[],[],1⟩,⟨.key 0,.singleton,[],[],1⟩]

def shapeLine (t : MomentPairTerm) (b : Nat) : String :=
  let o := oldRadius t b
  let n := newRadius t (personBounds b)
  let n2 := newRadius t (personBounds b 2)
  let atom := match (MomentStatTerm.ofPair t).normalize with
    | .row .. => "row" | .diagonal .. => "diagonal" | .pair .. => "pair"
  let mono := if t.left.isEmpty then "1·1" else "x·y"
  s!"| {groupName t.outer} | {groupName t.inner} | {mono} | {atom} | {b} | {fmt o} | {fmt (2*o)} | {n.map fmt |>.getD "none"} | {n.map (fun q => fmt (if o = 0 then 0 else q/o)) |>.getD ""} | {n2.map fmt |>.getD "none"} | {n2.map (fun q => fmt (if o = 0 then 0 else q/(2*o))) |>.getD ""} |"

/-! ## Part B: stage 0 workloads -/



/-- Coordinate magnitudes in `bindCoordinates` order: each field's radius
    repeated over its width. -/
def coordinateMagnitudes (f : MomentFieldDomain) : Array Rat :=
  f.fields.foldl (fun acc fd => acc ++ Array.replicate fd.width fd.radius) #[]

def requestRadius (bs : List MomentBound) (B : Nat → Rat) (r : MomentPairRequest) : Option Rat :=
  r.foldlM (fun s t => do
    let q ← (MomentStatTerm.ofPair t).radius? bs (momentPairProductMagnitude B t.left)
      (momentPairProductMagnitude B t.right)
    return s + (abs t.coefficient)*q) 0

def rowBounds (d : Nat) : List MomentBound := [{lanes := [], perGroup := some d}]

structure Line where
  label : String
  terms : Nat
  newSq1 : Rat
  newSq2 : Rat
  personSq : Rat
  rowSq : Rat

def line? (w : Frozen) : Option Line := do
  let fields := w.fields
  let requests := w.requests
  let mags := coordinateMagnitudes fields
  let B (j : Nat) : Rat := mags[j]?.getD 0
  let r1 ← requests.mapM (requestRadius (rowBounds 1) B)
  let r2 ← requests.mapM (requestRadius (rowBounds 2) B)
  return ⟨w.label,requests.length,(r1.map (·^2)).sum,(r2.map (·^2)).sum,w.personSq,w.rowSq⟩

end TermStability

open TermStability in
#eval show IO Unit from do
  IO.println "Part A: one term, old person-level radius (≤ b rows per person) vs new radius under {by: (id,), num_groups: 1, per_group: b, exclusive}. |x| ≤ 2, |y| ≤ 1."
  IO.println "| outer | inner | monomials | atom | b | old d=1 | old d=2 | new groups 1 | ratio d=1 | new groups 2 | ratio d=2 |"
  IO.println "|---|---|---|---|---|---|---|---|---|---|---|"
  for b in [1,3] do
    for t in shapes do
      IO.println (shapeLine t b)
  IO.println ""
  IO.println "Part B: stage 0 workloads (n = 10^4, free size), per-term radii under {by: (), per_group: d}."
  IO.println "| workload | statistics | new Σρ² d=1 | person ideal r² d=1 | row ideal r² d=1 | new Σρ² d=2 | new / person | new / row |"
  IO.println "|---|---|---|---|---|---|---|---|"
  for w in frozen do
    match line? w with
    | none => IO.println s!"| {w.label} | FAILED |"
    | some x =>
      IO.println s!"| {x.label} | {x.terms} | {fmt x.newSq1} | {fmt x.personSq} | {fmt x.rowSq} | {fmt x.newSq2} | {fmt (x.newSq1/x.personSq)} | {fmt (x.newSq1/x.rowSq)} |"
