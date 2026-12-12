module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Affine.Tangent
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host.Density
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Refinement.Host.Observation
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Paid coefficient defect of the same original ordinary host and infinity Point -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Exteriors)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_via normSq_sub_symm)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Track.Neighborhood.Coordinates.Progressive (ValuePreparation)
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

/-- Combine the ordinary, affine, and disk coefficient gaps along their actual common readings. -/
private theorem coefficient_gap (ordinary affine common disk : Canonical)
    (hostBound namedBound diskBound : Rational)
    (hostGap : normSq (ordinary - affine) ≤ hostBound)
    (namedGap : normSq (affine - common) ≤ namedBound)
    (diskGap : normSq (common - disk) ≤ diskBound) :
    normSq (disk - ordinary) ≤ 2 * (hostBound + 2 * (namedBound + diskBound)) := by
  have innerGap := (normSq_sub_le_via affine common disk).trans
    (mul_le_mul_of_nonneg_left_direct (add_le_add_direct namedGap diskGap) (by decide))
  exact (normSq_sub_symm disk ordinary).trans_le ((normSq_sub_le_via ordinary affine disk).trans
    (mul_le_mul_of_nonneg_left_direct (add_le_add_direct hostGap innerGap) (by decide)))

set_option cleanup.letToHave false in
/-- Pay the actual mixed disk polynomial and ordinary host polynomial at one common later clock.

The host query and the signed Point share the same directed affine point
and the original sheet programs. The complete reciprocal and tangent
multipliers depend only on the saved host leaf and rim geometry. The
ordinary tolerance, named comparison target, disk Model and observation
allowances remain separate.
-/
public def prepareHostCoefficientComparison
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (unitFloor : ValuePreparation (charts.coordinates entry.position.val.1))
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
    {modelStage : Nat} (disk : retained.Mixed entry.position.val.1 modelStage)
    (reciprocalTarget readingTarget : Rational) (reciprocalPositive : 0 < reciprocalTarget)
    (readingPositive : 0 < readingTarget) :
    let component := entry.position.val.1
    let hostPrimitive := LeafPrimitives.atHost (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (rows := rows) (models := models)
      (stage := paid.stage) ordinary cell host
    let allowance := hostReciprocalVariation (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates)
      rows models cell host * (2 * (tolerance + reciprocalTarget)) * boundaryTangentBound saved
    {floor : Nat // ∀ stage, floor ≤ stage →
      normSq (disk.polynomial.eval (entry.boundaryParameter.sample stage) -
        hostPrimitive.polynomial.eval entry.point.val * entry.boundaryTangent stage) ≤
        2 * (allowance + 2 * (readingTarget + (quarterRadius (retained.modelScale component) modelStage +
          quarterRadius (retained.readingScale component) stage)))} := by
  intro component hostPrimitive allowance
  let observed := entry.prepareOrdinaryHostCoefficient (fine := fine) (ordinaryCoordinates := ordinaryCoordinates)
    (models := models) sheetTail paid positiveTolerance ordinary assembly cell host clock query ordered pointRead
    sameSheet reciprocalTarget reciprocalPositive
  let compared := entry.prepareAffineBoundaryComparison unitFloor sheetTail readingTarget readingPositive
  let request := (retained.request component).stage
  let inputFloor := Nat.max compared.val request
  let floor := Nat.max observed.val inputFloor
  refine ⟨floor, ?_⟩
  intro stage later
  have observedLater : observed.val ≤ stage := (Purelib.Data.Nat.Order.le_max_left _ _).trans later
  have inputLater : inputFloor ≤ stage := (Purelib.Data.Nat.Order.le_max_right _ _).trans later
  have comparedLater : compared.val ≤ stage := (Purelib.Data.Nat.Order.le_max_left _ _).trans inputLater
  have diskLater : request ≤ stage := (Purelib.Data.Nat.Order.le_max_right _ _).trans inputLater
  let tangent := entry.boundaryTangent stage
  let affine := entry.affineBoundaryReading stage * tangent
  let x := hostPrimitive.polynomial.eval entry.point.val * tangent
  let q := disk.polynomial.eval (entry.boundaryParameter.sample stage)
  let common := entry.mixedBoundaryReading stage
  let diskAllowance := quarterRadius (retained.modelScale component) modelStage +
    quarterRadius (retained.readingScale component) stage
  have affineGap : normSq (x - affine) ≤ allowance := observed.property stage observedLater
  have namedGap : normSq (affine - common) ≤ readingTarget := compared.property stage comparedLater
  have diskGap : normSq (common - q) ≤ diskAllowance :=
    (normSq_sub_symm _ _).trans_le (entry.mixedBoundaryReading_error disk stage diskLater)
  exact coefficient_gap x affine common q allowance readingTarget diskAllowance affineGap namedGap diskGap

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
