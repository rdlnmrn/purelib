module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source.FootprintPrepared.Lower

/-! # Positive signed energy of the original ordinary assembly -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian.Corners (lowerLeft)
open Purelib.Riemann.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint
  (targetRow_box targetBox)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Curve.RowPolynomials (FaceEvaluation)
open Curve.RowPolynomials.FaceEvaluation
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive (LeafTriangle)
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive.LeafTriangle (DescendantPayment)
open Mesh.Coordinates (QueryAt firstRow)
open Purelib.Integration.Energy
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

open Exteriors.Sewing.Vertices.Meshes (Incidence)

/-- The actual fully prepared ordinary signed energy is positive. -/
@[expose] public def LeafPrimitives.PreparedOrdinaryPositive : Prop :=
  LeafPrimitives.PreparedOrdinaryEnergy (fun _ actual => 0 < actual)

set_option cleanup.letToHave false in
/-- The exact ordinary assembly has strict positive signed energy from its original paid child.

The protected child gives its signed clipping mass. The prepared meshes
and the actual same-sheet models pay the descendant density at their
selected stages. The original corner table then gives the full ordinary sum.
-/
public theorem LeafPrimitives.prepared_ordinary_energy_positive : LeafPrimitives.PreparedOrdinaryPositive := by
  intro coarseDepth chosenDepth degree DegreeShape curve neighborhoods higher bank faces frames edges cells coarse fine
    exteriors sewing vertices identified meshes coarseCoordinates fineCoordinates savedPolynomial constants ceiling
    sources coarseCurrent coarseStart current start coarseStage extra coefficients rows observationStart floor
    coarseTolerance selected nonzero prepared sourcePolynomial sampledStage sampled value cap neighborhood
    spatialStart spatialCap spatial outer inner outerUnit innerUnit query mixedPayment coefficient retained rootPayment
    rootBounds program canonicalStart tolerance positive coarseOrdered fineOrdered energy observation target centerRead
    within depthRead coarseBank oldRow oldModels newModels old leaf oldMixed oldBounds oldPaid oldRefined oldAfforded
    saved request paidLoss lossReady finePaid primitives footprint assembly table reads
  have positiveReading := mixedPayment.lower_positive.trans_le observation.reading_lower
  have positiveFloor := saved.2.affineFootprintFloor_positive retained.domain.1.property.2
    energy.2.property.2.1 positiveReading
  have lower := LeafPrimitives.prepared_ordinary_energy_lower
    (rows := rows) (coarseCurrent := coarseCurrent) (coarseStart := coarseStart) (current := current)
    (start := start) (floor := floor) (coarseStage := coarseStage) (fine := fine)
    coarseOrdered fineOrdered energy observation target centerRead within depthRead oldMixed oldBounds oldPaid
    oldRefined oldAfforded saved request paidLoss lossReady finePaid primitives footprint assembly table reads
  exact (Field.div_pos_direct positiveFloor (by decide)).trans_le lower


end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
