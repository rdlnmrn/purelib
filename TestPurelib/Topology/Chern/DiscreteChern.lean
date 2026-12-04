module

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Constants
import Purelib.Data.Gaussian.Scale
import Purelib.Topology.Chern.DiscreteChern
import Purelib.Topology.Chern.RayCocycle
import Purelib.Topology.Chern.TorusGrid

/-!
# Rational ray 2-cocycle and discrete torus Chern regressions

Verifies exact cocycle laws (branch-cut links `-1`, non-unit rational scaling,
associativity, sector quadruple triviality), executable discrete Chern numbers
`C ∈ {-1, 0, +1, +2}` on `2 × 2` and `3 × 3` torus link tables, invariance under
non-unit rational vertex gauge transformations, orientation reversal, and
row/column subdivision.
-/

namespace TestPurelib.Topology.Chern.DiscreteChern

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Constants (imaginaryUnit)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Topology.Chern.DiscreteChern
open Purelib.Topology.Chern.RayCocycle
open Purelib.Topology.Chern.TorusGrid

/-! ## Ray cocycle algebraic spot checks (including branch-cut `-1`) -/

example : rayCocycle (-1) (-1) = 1 := by decide +kernel
example : rayCocycle (-imaginaryUnit) (-imaginaryUnit) = -1 := by decide +kernel
example : rayCocycle imaginaryUnit imaginaryUnit = 0 := by decide +kernel
example : rayCocycle (-1 + imaginaryUnit) (-1 + imaginaryUnit) = 1 := by decide +kernel
example : rayCocycle (scale 7 (-1 + imaginaryUnit)) (scale (3 / 5) (-1 + imaginaryUnit)) = 1 := by
  decide +kernel

example : InSmallSector (⟨3, 1⟩ : Canonical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

example : plaquetteCocycle ⟨3, 1⟩ ⟨4, -1⟩ ⟨5, 1⟩ ⟨6, -2⟩ = 0 := by decide +kernel

/-! ## Synthetic `2 × 2` and `3 × 3` torus link configurations with `C ∈ {-1, 0, +1, +2}` -/

private abbrev grid2 : Grid := ⟨2, 2, by decide, by decide⟩
private abbrev grid3 : Grid := ⟨3, 3, by decide, by decide⟩

/-- Trivial flat configuration (`C = 0`). -/
private def cfgZero : LinkConfig grid2 where
  linkX _ _ := 1
  linkY _ _ := 1
  linkX_ne_zero _ _ := by decide +kernel
  linkY_ne_zero _ _ := by decide +kernel

example : discreteChern cfgZero = 0 := by decide +kernel

/-- Unit-Chern (`C = +1`) `2 × 2` Landau-gauge configuration: every plaquette has holonomy `i`
(4 plaquettes × `π/2 = 2π`, so `C = +1`), with an explicit negative-real branch-cut link `-1`. -/
private def cfgPlusOne : LinkConfig grid2 where
  linkX i j :=
    match i.val, j.val with
    | 1, 1 => -1
    | _, _ => 1
  linkY i _ :=
    match i.val with
    | 1 => imaginaryUnit
    | _ => 1
  linkX_ne_zero := by decide
  linkY_ne_zero := by decide

example : discreteChern cfgPlusOne = 1 := by decide +kernel

/-- Inverted Chern (`C = -1`) obtained by transposing `cfgPlusOne`. -/
example : discreteChern cfgPlusOne.transpose = -1 := by decide +kernel

/-- Verify `chern_orientation_neg` theorem on `cfgPlusOne`. -/
example : discreteChern cfgPlusOne.transpose = -discreteChern cfgPlusOne :=
  chern_orientation_neg cfgPlusOne (by decide)

/-- Non-unit rational vertex gauge field (including `-3` and `2 + 5i`) applied to `cfgPlusOne`. -/
private def nonUnitGauge (i j : Fin 2) : Canonical :=
  match i.val, j.val with
  | 0, 0 => ⟨-3, 0⟩
  | 0, 1 => ⟨2, 5⟩
  | 1, 0 => ⟨-1, -4⟩
  | _, _ => ⟨7 / 3, -2 / 5⟩

private theorem nonUnitGauge_ne_zero : ∀ i j : Fin 2, nonUnitGauge i j ≠ 0 := by decide

example : discreteChern (cfgPlusOne.gaugeTransform nonUnitGauge nonUnitGauge_ne_zero) = 1 := by
  rw [chern_gauge_invariant]
  decide +kernel

/-- Charge `+2` configuration on a `3 × 3` torus: 8 plaquettes with holonomy `i` and 1 with `1`. -/
private def cfgPlusTwo : LinkConfig grid3 where
  linkX i j :=
    match i.val, j.val with
    | 2, 1 => imaginaryUnit
    | 2, 2 => -1
    | _, _ => 1
  linkY i _ :=
    match i.val with
    | 1 => imaginaryUnit
    | 2 => -1
    | _ => 1
  linkX_ne_zero := by decide
  linkY_ne_zero := by decide

example : discreteChern cfgPlusTwo = 2 := by decide +kernel

/-- Charge `+1` configuration on `3 × 3` where every plaquette has `Re h_□ > 0`
(8 plaquettes with flux `1 + i` and 1 with `1`). -/
private def cfgPlusOnePosRe : LinkConfig grid3 where
  linkX i j :=
    match i.val, j.val with
    | 2, 1 => ⟨-1, -1⟩
    | 2, 2 => imaginaryUnit
    | _, _ => 1
  linkY i _ :=
    match i.val with
    | 1 => ⟨1, 1⟩
    | 2 => imaginaryUnit
    | _ => 1
  linkX_ne_zero := by decide
  linkY_ne_zero := by decide

example : discreteChern cfgPlusOnePosRe = 1 := by decide +kernel

example : discreteChern
    (cfgPlusOnePosRe.perturb (fun _ _ => ⟨4, 1⟩) (fun _ _ => ⟨5, -1⟩)
      (by decide) (by decide)) = 1 := by
  have h := chern_perturbation_invariant cfgPlusOnePosRe
    (fun _ _ => ⟨4, 1⟩) (fun _ _ => ⟨5, -1⟩)
    (fun _ _ => ⟨by decide, by decide, by decide⟩)
    (fun _ _ => ⟨by decide, by decide, by decide⟩)
    (by decide)
  rw [h]
  decide +kernel

/-- Verify `chern_splitLastRow_invariant` on `cfgPlusOnePosRe` (`3 × 3` to `3 × 4` preserving `C = +1`). -/
example :
    let aY : Fin 3 → Canonical := fun i =>
      match i.val with
      | 1 => ⟨1, 1⟩
      | 2 => imaginaryUnit
      | _ => 1
    let bY : Fin 3 → Canonical := fun _ => 1
    let vX : Fin 3 → Canonical := fun _ => 1
    discreteChern (cfgPlusOnePosRe.splitLastRow aY bY vX
      (by decide) (by decide) (by decide)) = 1 := by
  dsimp only
  have h := chern_splitLastRow_invariant cfgPlusOnePosRe
    (fun i => match i.val with | 1 => ⟨1, 1⟩ | 2 => imaginaryUnit | _ => 1)
    (fun _ => 1) (fun _ => 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h]
  decide +kernel

end TestPurelib.Topology.Chern.DiscreteChern
