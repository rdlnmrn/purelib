module
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodGaps
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.EnergyTolerance
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalSideArea
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.ChartComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.OddRootEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TriangleCornerSources
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Periods.PreparedGridPeriodPrograms
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedGridRootClosure
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

open Purelib

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.EnergyTolerance

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic

public section

/-! The existing requested odd exterior acquisition already chooses an
allowance that pays its period as well as its energy comparison. These
estimates reuse that acquisition, its root packets and its shared samples. -/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.EnergyTolerance.ExteriorEnergyAllowance

open Purelib.Approximation.InverseRootPolynomial (Coordinate)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.EnergyTolerance.ExteriorEnergyAllowance
  (surfaceCoefficient correctionCoefficient)

/-- The retained energy allowance also pays the original segment count in the closing-period estimate. -/
theorem period_coefficient_le (parents count : Nat) {slope : Coordinate}
  (nonnegative : 0 ≤ slope) :
    2 * (1 + (count : Coordinate) * (count :
      Coordinate)) ≤
      surfaceCoefficient
      parents count slope := by
  apply Arithmetic.le_of_sub_nonneg_direct
  have parentsNonnegative := Arithmetic.mul_nonneg_direct (by
      decide +kernel : (0 : Coordinate) ≤ 656)
    (Arithmetic.sq_nonneg_direct (parents : Coordinate))
  have fourthNonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by
        decide +kernel : (0 : Coordinate) ≤ 256)
      (Arithmetic.pow_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le count)) 4))
    (add_nonneg (Arithmetic.mul_nonneg_direct (by
        decide +kernel : (0 : Coordinate) ≤ 2) nonnegative)
      (by decide +kernel : (0 : Coordinate) ≤ 3))
  have secondNonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.sq_nonneg_direct (count : Coordinate))
    (add_nonneg (Arithmetic.mul_nonneg_direct (by
        decide +kernel : (0 : Coordinate) ≤ 64) nonnegative)
      (by decide +kernel : (0 : Coordinate) ≤ 62))
  exact (add_nonneg (add_nonneg (add_nonneg
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le 5790)) parentsNonnegative)
    fourthNonnegative) secondNonnegative).trans_eq (by
        unfold ExteriorEnergyAllowance.surfaceCoefficient ExteriorEnergyAllowance.correctionCoefficient;
        ring1)

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.EnergyTolerance.ExteriorEnergyAllowance

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.EnergyTolerance.AllSurfacePreparation
namespace RequestedOddEnergy

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Gaussian Coordinate)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings (TriangleReadings)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
  (AllSurfacePreparation SurfaceComponent)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation
  (sourceMaximum_nonnegative)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.EnergyTolerance.AllSurfacePreparation
  (RequestedOddEnergy)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.EnergyTolerance.ExteriorEnergyAllowance
  (period_coefficient_le)
open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base} {differential :
    Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {regular : Disk.RegularBounds.Data cap} {domains :
    FaceDomainBank lifted.frames base.faces.regulars}
  {prepared :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.AllSurfacePreparation
    regular domains differential} {component :
    SurfaceComponent
    regular domains differential}
  {target energyTarget : Coordinate} {floor depthFloor energyFloor :
    Nat}

/-- No cap-total premise or new accuracy request is supplied. The actual original source period is below the
acquisition's requested tolerance. -/
theorem period_small (result : RequestedOddEnergy prepared component target energyTarget floor
  depthFloor energyFloor)
    (branch : HyperellipticReciprocal.originOrder curve = 1) : Data.Gaussian.Norm.Basic.normSq
      result.acquired.evaluated.original.integral < target := by
  have joined : result.acquired.roots.allowance ≤ result.budget.allowance := by
    rw [result.acquired.roots.allowance_eq]
    exact Basic.min_le_left _ _
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (add_le_add (le_refl result.budget.allowance) (Arithmetic.mul_le_mul_of_nonneg_left_direct joined
      (Arithmetic.mul_nonneg_direct
        (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le result.request.count))
        (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le result.request.count)))))
    (by decide +kernel : (0 : Coordinate) ≤ 2)
  have coefficient : 2 * (1 + (result.request.count : Coordinate) *
    (result.request.count : Coordinate)) ≤ result.budget.coefficient := by
    rw [result.request.count_eq, result.budget.coefficient_eq]
    exact
      ExteriorEnergyAllowance.period_coefficient_le _
      _ (AllSurfacePreparation.sourceMaximum_nonnegative _)
  have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct coefficient result.budget.positive.le
  have small := result.acquired.source_period_bound branch
  have bound : 2 * (result.budget.allowance + (result.request.count : Coordinate) *
      ((result.request.count : Coordinate) * result.acquired.roots.allowance)) ≤
      (2 * (1 + (result.request.count : Coordinate) * (result.request.count :
        Coordinate))) * result.budget.allowance := by
    exact (by ring1 : 2 * (result.budget.allowance + (result.request.count :
      Coordinate) *
      ((result.request.count : Coordinate) * result.acquired.roots.allowance)) =
      2 * (result.budget.allowance + ((result.request.count : Coordinate) *
        (result.request.count : Coordinate)) *
        result.acquired.roots.allowance)).trans_le (scaled.trans_eq (by ring1))
  exact (small.trans_le (bound.trans paid)).trans result.budget.paid

/-- The period bound belongs to the same actual triangle-source increments as the existing exterior area and energy
comparisons. -/
theorem triangle_period_small
    (result : RequestedOddEnergy prepared component target energyTarget floor depthFloor
      energyFloor)
    (branch : HyperellipticReciprocal.originOrder curve = 1) (readings : TriangleReadings
      result.acquired.shared lifted.mesh) :
    Data.Gaussian.Norm.Basic.normSq (Data.Gaussian.Norm.Sum.Basic.gaussianSum (result.request.entries.map
      (fun entry => entry.occurrence.placement.location.sourceEdge.increment readings.values))) < target :=
  (congrArg Data.Gaussian.Norm.Basic.normSq (result.acquired.evaluated.original.triangle_integral
    readings)).symm.trans_lt (result.period_small branch)

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.EnergyTolerance.AllSurfacePreparation.RequestedOddEnergy
