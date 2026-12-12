module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Affine.Tangent
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host.Density
public import Purelib.Geometry.Rational.Affine
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Order.Arithmetic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Paid ordinary host coefficient at an original signed boundary Point -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Exteriors)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafRefinements LeafPrimitives)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates.LeafPrimitives (hostReciprocalVariation)
open Purelib.Geometry.Rational
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (VertexBank Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace BoundaryGrid.ComponentPoint

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {widths : Option (List Rational)} {payment : OuterRadius retained widths}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

variable {fineDepth : Nat} {fine : Refinement saved.meshes.cells fineDepth}
  {fineExteriors : Exteriors fine}

variable {sewing : fineExteriors.Sewing} {fineVertices : VertexBank fine} {identified : sewing.Vertices fineVertices}
  {meshes : identified.Meshes} {ordinaryCoordinates : Coordinates fine}
  {ordinaryPolynomial : CoefficientPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
  {ceiling : {value : Rational //
    value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
  {sources : BranchGrid.PuncturedFaces.CellMeshes.InverseSources saved.meshes.cells
    ordinaryPolynomial constants ceiling}
  {current modelStart : Nat}
  {models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
    ordinaryCoordinates sources current modelStart}
  {tolerance : Rational}

set_option cleanup.letToHave false in
/-- Choose a finite ordinary coefficient observation at the actual original signed host clock.

The stationary ordinary model and the original signed sheet use their
own saved queries. Every observation beyond this floor pays the complete
weighted reciprocal row discrepancy times the same original tangent.
-/
public def prepareOrdinaryHostCoefficient
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (sheetTail : GeometricApproximation.ApartTail
      (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside) entry.readings))
    (paid : LeafRefinements (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) models tolerance)
    (positiveTolerance : 0 < tolerance)
    (ordinary : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) rows models paid.stage)
    (assembly : Incidence meshes) (cell : Fin saved.meshes.faces.regulars.length)
    {edge : OrientedEdge (fine.mesh cell).vertices.count} (host : LiftedWord.HostEntry (fine.mesh cell) edge)
    (clock : Subdivision.Endpoint)
    (query : Coordinates.SourceQuery fine ordinaryCoordinates assembly
      (Coordinates.sourceOfHost fine assembly cell host) clock.parameter clock.inside)
    (ordered : sources.depth ≤ fineDepth)
    (pointRead : entry.point.val = Affine.line ((fine.mesh cell).vertices.coordinate host.edge.start)
      ((fine.mesh cell).vertices.coordinate host.edge.finish - (fine.mesh cell).vertices.coordinate host.edge.start)
      clock.parameter)
    (sameSheet : NamedEquivalent (Occurrence.Samples.geometric (time := endpoint.parameter)
      (inside := endpoint.inside) entry.readings).toApproximation.toNamed query.get.geometric.toApproximation.toNamed)
    (target : Rational) (positive : 0 < target) :
    let hostPrimitive := LeafPrimitives.atHost (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (rows := rows) (models := models)
      (stage := paid.stage) ordinary cell host
    let allowance := hostReciprocalVariation (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates)
      rows models cell host * (2 * (tolerance + target)) * boundaryTangentBound saved
    {floor : Nat // ∀ stage, floor ≤ stage →
      normSq (hostPrimitive.polynomial.eval entry.point.val * entry.boundaryTangent stage -
        entry.affineBoundaryReading stage * entry.boundaryTangent stage) ≤ allowance} := by
  intro hostPrimitive allowance
  let original := Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside)
    entry.readings
  let variation := hostReciprocalVariation (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates)
    rows models cell host
  let observed := LeafPrimitives.prepareHostReciprocalObservation (curve := curve)
    (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) (refined := fine) (coordinates := ordinaryCoordinates)
    (models := models) paid ordinary assembly cell host clock.parameter clock.inside query ordered original sameSheet
    sheetTail.1 target positive
  refine ⟨observed.1.leftIndex, ?_⟩
  intro stage later
  let tangent := entry.boundaryTangent stage
  let affine := entry.affineBoundaryReading stage * tangent
  let x := hostPrimitive.polynomial.eval entry.point.val * tangent
  let hostSlope := variation * (2 * (tolerance + target))
  have fixedGap := LeafPrimitives.host_affineCoefficient_gap_le (curve := curve)
    (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) (refined := fine) (coordinates := ordinaryCoordinates)
    (models := models) paid ordinary assembly cell host
    clock.parameter clock.inside query ordered original sheetTail.1 target
    observed stage later tangent
  let defect (point : Canonical) := normSq (hostPrimitive.polynomial.eval point * tangent -
    (sumFin fun row => (rows.val row).eval point *
      (original.sample stage)⁻¹ ^ (row.val + 1)) * tangent)
  have ordinaryGap : normSq (x - affine) ≤ hostSlope * normSq tangent :=
    (congrArg defect pointRead).trans_le fixedGap
  have variationNonnegative : 0 ≤ variation :=
    LeafPrimitives.hostReciprocalVariation_nonnegative (curve := curve)
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) (refined := fine) (coordinates := ordinaryCoordinates)
      rows models cell host
  have slopeNonnegative : 0 ≤ hostSlope :=
    mul_nonneg_direct variationNonnegative
      (mul_nonneg_direct (by decide) ((add_pos_of_pos_of_nonneg_direct positiveTolerance positive.le).le))
  show normSq (x - affine) ≤ allowance
  exact ordinaryGap.trans (mul_le_mul_of_nonneg_left_direct (entry.boundaryTangent_le stage) slopeNonnegative)

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
