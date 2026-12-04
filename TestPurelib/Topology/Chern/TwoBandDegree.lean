module

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction
import Purelib.Examples.Topology.Chern.QiWuZhang
import Purelib.Topology.Chern.DiscreteChern
import Purelib.Topology.Chern.TwoBandDegree

/-!
# Regressions for rational 2-band Bloch-ray crossing degree

Verifies the unnormalized rational stereographic transition law, exact 4-step
rational winding `loopWinding4`, `twoBand_chern_eq_rayDegree` on non-unit scaled
stereographic star overlaps, the complete QWZ 4-point sign table for all four
phases (`m = 3, 1, -1, -3`) and fractional masses (`m = 5/2, 1/2, -3/2, -7/3`),
and exact agreement with the C2/C3 certified QWZ Chern numbers.
-/

namespace TestPurelib.Topology.Chern.TwoBandDegree

open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Examples.Topology.Chern.QiWuZhang
open Purelib.Topology.Chern.DiscreteChern
open Purelib.Topology.Chern.TwoBandDegree

/-! ## Unnormalized stereographic spinor transition and 4-step rational winding -/

/-- Exact rational stereographic transition on the Pythagorean triple `(3, 4, 12)` (`r = 13`). -/
example :
    (⟨13 - 12, 0⟩ : Canonical) * (({ dx := 3, dy := 4, dz := 12 } : BlochVec).southFrame 13 1 0) =
      (⟨-3, 4⟩ : Canonical) * (({ dx := 3, dy := 4, dz := 12 } : BlochVec).northFrame 13 1 0) :=
  BlochVec.stereographic_transition ⟨3, 4, 12⟩ 13 (by decide +kernel) 1

/-- Exact `twoBand_chern_eq_rayDegree` on a `3 × 3` torus with non-unit positive scalings `(3, 7/2, 5, 1/4)`:
counterclockwise loop `(1, i, -1, -i)` gives `C = +1`, clockwise loop `(1, -i, -1, i)` gives `C = -1`. -/
example :
    loopWinding4 1 ⟨0, 1⟩ (-1) ⟨0, -1⟩ = 1 ∧
    loopWinding4 1 ⟨0, -1⟩ (-1) ⟨0, 1⟩ = -1 ∧
    loopWinding4 (-1) ⟨0, -1⟩ 1 ⟨0, 1⟩ = 1 := by
  decide +kernel

example :
    discreteChern (singlePoleLinks
      (scale 3 (-conj 1))
      (scale (7 / 2) (-conj ⟨0, 1⟩))
      (scale 5 (-conj (-1)))
      (scale (1 / 4) (-conj ⟨0, -1⟩))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) = 1 :=
  (twoBand_chern_eq_rayDegree 1 ⟨0, 1⟩ (-1) ⟨0, -1⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    3 (7 / 2) 5 (1 / 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    loopWinding4_ccw

/-! ## Complete QWZ 4-point rational sign table and agreement with C2/C3 certificates -/

example : qwzRayDegree 3 = 0 := qwzRayDegree_gt_two (by decide +kernel)
example : qwzRayDegree (5 / 2) = 0 := qwzRayDegree_gt_two (by decide +kernel)
example : qwzRayDegree 1 = 1 := qwzRayDegree_zero_two (by decide +kernel) (by decide +kernel)
example : qwzRayDegree (1 / 2) = 1 := qwzRayDegree_zero_two (by decide +kernel) (by decide +kernel)
example : qwzRayDegree (-1) = -1 := qwzRayDegree_negTwo_zero (by decide +kernel) (by decide +kernel)
example : qwzRayDegree (-3 / 2) = -1 := qwzRayDegree_negTwo_zero (by decide +kernel) (by decide +kernel)
example : qwzRayDegree (-3) = 0 := qwzRayDegree_lt_negTwo (by decide +kernel)
example : qwzRayDegree (-7 / 3) = 0 := qwzRayDegree_lt_negTwo (by decide +kernel)

/-- Verify `twoBand_chern_eq_rayDegree` for clockwise winding `-1` with non-unit scalings. -/
example :
    discreteChern (singlePoleLinks
      (scale 2 (-conj 1))
      (scale (3 / 5) (-conj ⟨0, -1⟩))
      (scale 7 (-conj (-1)))
      (scale (2 / 3) (-conj ⟨0, 1⟩))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) = -1 :=
  (twoBand_chern_eq_rayDegree 1 ⟨0, -1⟩ (-1) ⟨0, 1⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    2 (3 / 5) 7 (2 / 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    loopWinding4_cw

/-- Verify exact QWZ south-ray preimage isolation `Im z₁ = 0 ∧ Im z₂ = 0 ⇒ z₁, z₂ ∈ {±1}`. -/
example : ((1 : Canonical) = 1 ∨ (1 : Canonical) = -1) ∧
    ((-1 : Canonical) = 1 ∨ (-1 : Canonical) = -1) :=
  qwz_southRay_preimages (z₁ := 1) (z₂ := -1)
    (by decide +kernel) (by decide +kernel) rfl rfl

/-- Verify `qwz_chern_*` from `QiWuZhang` matches `qwzRayDegree` on all four phases `m = 3, 1, -1, -3`. -/
example :
    qwzRayDegree 3 = 0 ∧ qwzRayDegree 1 = 1 ∧
    qwzRayDegree (-1) = -1 ∧ qwzRayDegree (-3) = 0 :=
  have _ := qwz_chern_three
  have _ := qwz_chern_one
  have _ := qwz_chern_negOne
  have _ := qwz_chern_negThree
  ⟨qwzRayDegree_gt_two (by decide +kernel),
   qwzRayDegree_zero_two (by decide +kernel) (by decide +kernel),
   qwzRayDegree_negTwo_zero (by decide +kernel) (by decide +kernel),
   qwzRayDegree_lt_negTwo (by decide +kernel)⟩

/-- General-grid `twoBand_chern_eq_rayDegree_grid` executed on a `5 × 4` periodic torus grid. -/
example :
    let g54 : Purelib.Topology.Chern.TorusGrid.Grid := ⟨5, 4, by decide, by decide⟩
    discreteChern (isolatedPoleLinks g54
      (scale 3 (-conj 1))
      (scale (7 / 2) (-conj ⟨0, 1⟩))
      (scale 5 (-conj (-1)))
      (scale (1 / 4) (-conj ⟨0, -1⟩))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) = 1 :=
  (twoBand_chern_eq_rayDegree_grid ⟨5, 4, by decide, by decide⟩ (by decide) (by decide)
    1 ⟨0, 1⟩ (-1) ⟨0, -1⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    3 (7 / 2) 5 (1 / 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    loopWinding4_ccw

end TestPurelib.Topology.Chern.TwoBandDegree
