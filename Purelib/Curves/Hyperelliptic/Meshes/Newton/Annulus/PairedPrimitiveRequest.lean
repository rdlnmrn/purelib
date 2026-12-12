module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.Faces
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.LiftedBoundary
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.PrimitiveComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Integration.Path.PairedAreaBlocks
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.ParentBoundary
public import Purelib.Curves.Hyperelliptic.RootContinuation.RequestedNewtonPrimitiveSide
import Init.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Curves.Hyperelliptic.Branches.BranchCellWinding
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Roots.PreparedSheetContinuationCore
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
import Purelib.Roots.Newton.NewtonBandDifferentials
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandFamilies
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedBank
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPrimitiveAreaReadback
import Purelib.Curves.Hyperelliptic.RootContinuation.RequestedNewtonPrimitiveParents
import Purelib.Roots.State.Raw
import Purelib.Roots.State.WindingOne.Basic
import Purelib.Roots.State.WindingOne.Raw
import Purelib.Topology.Polygon.Stokes

public section

/-! A requested paired primitive comparison on the original annular parent
cache. The result retains both full-path summaries, including endpoint
errors; transport to the shared grid primitive values remains explicit. -/

namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.PairedPrimitiveRequest

open Purelib
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.PrimitiveComparison.Lifted
open Purelib.Data.Rat
open Purelib.Integration.Path
open Purelib.Curves.Hyperelliptic.Periods
open Purelib.Curves.Hyperelliptic.RootContinuation

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Paths.PreparedBoundarySegments (ParentOnBoundary)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes (LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation NewtonGrid)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.Faces (AnnularFaces)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.LiftedBoundary (Lifted)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.PrimitiveComparison.Lifted (OuterPreparation)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.PrimitiveComparison.Lifted.OuterPreparation (Comparison)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix (standardDifferential)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchCellBank curve
    branches higher}
  {preparation : NewtonPreparation original} {target
    radius : Rational}
  {grid : NewtonGrid preparation target radius}
    {index : Branches.BranchIsolation.Data.Index branches}
  {annulus : AnnularFaces grid index} {lifted :
    LiftedPuncturedGrid grid.punctured}

namespace Lifted.OuterPreparation.Comparison

variable {region : LiftedBoundary.Lifted annulus lifted} {prepared :
  PrimitiveComparison.Lifted.OuterPreparation region}
  {differential : Fin genus} {domains :
    FaceDomainBank lifted.frames grid.faces.regulars}
  {tolerance : Rational}

/-- Acquire both differential models on the exact parents already used by annular excision. Coverage, properness and
boundary geometry are automatic. -/
@[expose] def pairedPrimitiveRequest (comparison : Comparison prepared differential domains tolerance)
    (other : Fin genus) (areaTarget : Rational) (positive : 0 < areaTarget) :
    RequestedNewtonPrimitiveSide.FullAreaRequest
      (OuterPreparation.band prepared differential) (PeriodMatrix.standardDifferential other) genus
      comparison.parents.parents areaTarget :=
  RequestedNewtonPrimitiveSide.fullAcquire
    (OuterPreparation.band prepared differential) (PeriodMatrix.standardDifferential other)
    ((preparation.profiles.get index).differentials.profiles.get other)
    comparison.parents.covered (fun _ member => comparison.parents_onBoundary member)
    comparison.parents.proper (grid.bands.box index).diagonalSq
    (grid.bands.box index).diagonalSq_nonneg
    (fun _ member => (comparison.parents_onBoundary member).movement_le)
    areaTarget positive

/-- The density charge uses only the original retained parent count and the selected band. Refining the children does
not change this bound. -/
@[expose] def pairedDensityCharge (comparison : Comparison prepared differential domains tolerance)
    (other : Fin genus) : Rational :=
  let band := OuterPreparation.band prepared differential
  let otherProfile := ((preparation.profiles.get index).differentials.profiles.get other)
  let magnitude := (PreparedNewtonBandSamples.Sample.preparedDensity band.sample ((preparation.profiles.get
    index).differentials.profiles.get differential) band.error +
    PreparedNewtonBandSamples.Sample.preparedDensity band.sample otherProfile band.error) * (grid.bands.box
      index).diagonalSq
  let n : Rational := comparison.parents.parents.length
  2 * (n^2 * (4 * magnitude^2) + 4 * (n^2 * magnitude)^2)

/-- Control the full numerical path, including the polygon joining parent endpoints. The bank may retain a different
child depth for every parent. -/
theorem paired_numerical_area_bound
    (comparison : Comparison prepared differential domains tolerance) (other : Fin genus)
    {areaTarget : Rational}
    (sample : RequestedNewtonPrimitiveSide.FullAreaRequest
      (OuterPreparation.band prepared differential) (PeriodMatrix.standardDifferential other) genus
      comparison.parents.parents areaTarget) :
    Data.Gaussian.Norm.Basic.normSq sample.numerical.areaValue ≤

        pairedDensityCharge
        comparison other := by
  let band := OuterPreparation.band prepared differential
  let otherProfile := ((preparation.profiles.get index).differentials.profiles.get other)
  have movements := fun parent member =>
    (comparison.parents_onBoundary (parent := parent) member).movement_le
  have bounds := sample.prepared.bank.block_bounds otherProfile movements
  have nonnegative := Fraction.Order.Arithmetic.mul_nonneg_direct
    (add_nonneg (PreparedNewtonBandSamples.Sample.preparedDensity_nonnegative band.sample ((preparation.profiles.get
      index).differentials.profiles.get differential) band.errorPositive.le)
      (PreparedNewtonBandSamples.Sample.preparedDensity_nonnegative band.sample otherProfile band.errorPositive.le))
    (grid.bands.box index).diagonalSq_nonneg
  have estimate := PairedAreaBlocks.blocks_area_bound sample.prepared.bank.incrementBlocks
    nonnegative (fun block member => (bounds block member).1)
    (fun block member => (bounds block member).2)
  rw [sample.prepared.bank.incrementBlocks_length] at estimate
  rw [sample.numerical.area_eq]
  exact estimate

/-- Transfer the numerical density estimate to the actual requested primitive path on these same parents, paying the
complete area discrepancy. -/
theorem paired_primitive_area_bound
    (comparison : Comparison prepared differential domains tolerance) (other : Fin genus)
    {areaTarget : Rational}
    (sample : RequestedNewtonPrimitiveSide.FullAreaRequest
      (OuterPreparation.band prepared differential) (PeriodMatrix.standardDifferential other) genus
      comparison.parents.parents areaTarget) :
    Data.Gaussian.Norm.Basic.normSq sample.primitive.areaValue ≤
      2 * (areaTarget +
        pairedDensityCharge
        comparison other) := by
  have estimate := (Data.Gaussian.Norm.Bounds.normSq_add_le_two
    (sample.primitive.areaValue - sample.numerical.areaValue) sample.numerical.areaValue).trans
    (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Fraction.Order.Arithmetic.add_le_add_direct sample.area_le

          (paired_numerical_area_bound
          comparison other sample)) (by decide))
  rw [sub_add_cancel] at estimate
  exact estimate

end Lifted.OuterPreparation.Comparison
end Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.PairedPrimitiveRequest
