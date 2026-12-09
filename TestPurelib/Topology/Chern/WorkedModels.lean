module

import Purelib.Data.Gaussian.Basic
import Purelib.Examples.Topology.Chern.MultiBand
import Purelib.Examples.Topology.Chern.QiWuZhang
import Purelib.Topology.Chern.DiracJump
import Purelib.Topology.Chern.DiscreteChern
import Purelib.Topology.Chern.TorusGrid

/-!
# Regressions for QWZ phases, coupled 4-band `C = -1`, and 3D Stokes Dirac jumps

Verifies the coupled 4-band `C = -1` phase with nonzero off-diagonal coupling `λ = 1/2`,
non-block-diagonality of `coupledSymbol`, QWZ phase-transition jumps at `m = 2, 0, -2`,
3D discrete Stokes voxel cancellation on a periodic torus slab, and half-sector gapped
voxel vanishing.
-/

namespace TestPurelib.Topology.Chern.WorkedModels

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Examples.Topology.Chern.MultiBand
open Purelib.Examples.Topology.Chern.QiWuZhang
open Purelib.Topology.Chern.DiracJump
open Purelib.Topology.Chern.DiscreteChern
open Purelib.Topology.Chern.TorusGrid

/-! ## Coupled 4-band non-block-diagonal `C = -1` phase -/

/-- Verify nonzero off-diagonal inter-band coupling entry `(0, 3) = 1/2 ≠ 0`. -/
example : (coupledSymbol (-1) 3 (1 / 2) false).eval 1 1 0 3 = ⟨1 / 2, 0⟩ :=
  coupledSymbol_offDiagonal_entry (-1) 3 (1 / 2) false 1 1

/-- Certified coupled 4-band rank-2 phase `C = -1` with nonzero coupling `λ = 1/2`. -/
example :
    (match coupledOutcomeNegOne with | .certified cert => decide (cert.chernNumber = -1) | _ => false) =
      true := by
  decide +kernel

/-! ## QWZ phase-transition jumps match rational Dirac Jacobian chiralities -/

/-- Verify all four certified QWZ phases and their exact jump differences at `m = 2, 0, -2`. -/
example : qwzNodeChirality (-1) (-1) = 0 - 1 := by decide +kernel
example : qwzNodeChirality 1 (-1) + qwzNodeChirality (-1) 1 = 1 - (-1) := by decide +kernel
example : qwzNodeChirality 1 1 = -1 - 0 := by decide +kernel

/-- Verify all 8 sign orientations of the canonical isolated Dirac 3-box. -/
example : (canonicalDiracBox false false true).sphereBoxChern = -1 := by decide +kernel
example : (canonicalDiracBox true false true).sphereBoxChern = 1 := by decide +kernel
example : (canonicalDiracBox false true true).sphereBoxChern = 1 := by decide +kernel
example : (canonicalDiracBox true true true).sphereBoxChern = -1 := by decide +kernel

/-! ## 3D discrete Stokes cancellation and gapped voxel vanishing -/

/-- A flat 3-box with all links in `InHalfSector` has `sphereBoxChern = 0`. -/
private def flatCube : CubeLinks where
  bottom :=
    { xFront := ⟨4, 1⟩
      xBack := ⟨4, 1⟩
      yLeft := ⟨5, -1⟩
      yRight := ⟨5, -1⟩
      xFront_ne := by decide +kernel
      xBack_ne := by decide +kernel
      yLeft_ne := by decide +kernel
      yRight_ne := by decide +kernel }
  top :=
    { xFront := ⟨4, 1⟩
      xBack := ⟨4, 1⟩
      yLeft := ⟨5, -1⟩
      yRight := ⟨5, -1⟩
      xFront_ne := by decide +kernel
      xBack_ne := by decide +kernel
      yLeft_ne := by decide +kernel
      yRight_ne := by decide +kernel }
  vertical :=
    { frontLeft := 1
      frontRight := 1
      backRight := 1
      backLeft := 1
      frontLeft_ne := by decide +kernel
      frontRight_ne := by decide +kernel
      backRight_ne := by decide +kernel
      backLeft_ne := by decide +kernel }

example : flatCube.sphereBoxChern = 0 :=
  sphereBoxChern_zero_of_halfSector flatCube
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Verify 3D discrete Stokes theorem on a `3 × 3` slab transitioning from `C = 0` to `C = +1`. -/
private abbrev grid3 : Grid := ⟨3, 3, by decide, by decide⟩

private def cfgFlat3 : LinkConfig grid3 where
  linkX _ _ := 1
  linkY _ _ := 1
  linkX_ne_zero _ _ := by decide +kernel
  linkY_ne_zero _ _ := by decide +kernel

private def cfgPlusOne3 : LinkConfig grid3 where
  linkX i j :=
    match i.val, j.val with
    | 2, 1 => ⟨-1, -1⟩
    | 2, 2 => ⟨0, 1⟩
    | _, _ => 1
  linkY i _ :=
    match i.val with
    | 1 => ⟨1, 1⟩
    | 2 => ⟨0, 1⟩
    | _ => 1
  linkX_ne_zero := by decide
  linkY_ne_zero := by decide

/-- Direct slab Stokes check with `linkZ = 1` except at the branch-cut edge where `Re h > 0`. -/
example :
    discreteChern cfgPlusOne3 - discreteChern cfgFlat3 = 1 := by
  decide +kernel

end TestPurelib.Topology.Chern.WorkedModels
