module

public import Purelib.Curves.Superelliptic.Charts.Infinity.ComponentSeam.Primitive
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Refinement.Host.Coefficient
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Affine.Tangent
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host.Density
public import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Coordinates
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Refinement.Host

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Coefficient payment for the installed disk and the actual attached signed host -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Exteriors Retains)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Track.Neighborhood.Coordinates.Progressive (ValuePreparation)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafRefinements LeafPrimitives)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates.LeafPrimitives (hostReciprocalVariation)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (VertexBank Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

open BoundaryGrid.ComponentPoint (ChartParameter boundaryTangentBound)

namespace DiskRimPreparation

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
/-- Pay the disk and ordinary coefficients at one actual clock of the attached signed word.

The original fine interval places the point on the retained host
exactly. The same propagated incoming sheet supplies the original
ordinary query comparison. Both coefficient polynomials are the
actual saved primitive inputs at their original Model stages.
-/
public def prepareHostCoefficient
    (entry : BoundaryGrid.ComponentPoint saved payment source coordinates sheet requested endpoint)
    {verticesCount componentCount : Nat} {diskIndex : Fin componentCount}
    {rimWord : List (OrientedEdge verticesCount)} {disk : Disk diskIndex rimWord}
    {chart : Fin prepared.components.components.length}
    (atChart : entry.position.val.1 = chart)
    {rim : Fin rimWord.length → ChartParameter retained chart} {diskObservation modelStage : Nat}
    (installed : retained.DiskRimPreparation chart disk rim diskObservation modelStage)
    (unitFloor : ValuePreparation (charts.coordinates chart))
    (sheetTail : GeometricApproximation.ApartTail
      (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside) entry.readings))
    (paid : LeafRefinements (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) models tolerance)
    (positiveTolerance : 0 < tolerance)
    (ordinary : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) rows models paid.stage)
    (assembly : Incidence meshes)
    {relativeDepth : Nat} {intervals : List Subdivision.ParameterEdge}
    (word : Occurrence.Subdivision fineExteriors (saved.occurrences.get source) relativeDepth sheet intervals)
    (retains : Retains saved.meshes.refined fine) (index : Fin word.edges.length)
    (clock : Subdivision.Endpoint) (atTime : endpoint.parameter = word.localParameter index clock.parameter)
    (anchor : word.EndpointSamples coordinates index (word.selected index).2)
    (host : LiftedWord.HostEntry (fine.mesh (saved.occurrences.get source).face) (word.edges.get index))
    (query : Coordinates.SourceQuery fine ordinaryCoordinates assembly
      (Coordinates.sourceOfHost fine assembly (saved.occurrences.get source).face host) clock.parameter clock.inside)
    (fineCoordinates : EdgeBank.Entry.Coordinates
      (fine.mesh (saved.occurrences.get source).face) (word.selected index).1)
    (fineReadings : EdgeBank.Entry.SignedSamples
      ((saved.meshes.cells.get (saved.occurrences.get source).face).budget.withDepthFloor
        (saved.meshes.cells.get (saved.occurrences.get source).face).comparison.floor |>.withDepthFloor fineDepth)
      (fine.mesh (saved.occurrences.get source).face) (fine.moves (saved.occurrences.get source).face)
      (word.selected index).1 (word.selected_member index) fineCoordinates
      (word.selected index).2 (word.incoming index) clock.parameter clock.inside)
    (ordered : sources.depth ≤ fineDepth)
    (reciprocalTarget readingTarget : Rational) (reciprocalPositive : 0 < reciprocalTarget)
    (readingPositive : 0 < readingTarget) :
    let cell := (saved.occurrences.get source).face
    let hostPrimitive := LeafPrimitives.atHost (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (rows := rows) (models := models)
      (stage := paid.stage) ordinary cell host
    let allowance := hostReciprocalVariation (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates)
      rows models cell host * (2 * (tolerance + reciprocalTarget)) * boundaryTangentBound saved
    {floor : Nat // ∀ stage, floor ≤ stage →
      normSq (installed.2.2.1.1.val.polynomial.eval (entry.boundaryParameter.sample stage) -
        hostPrimitive.polynomial.eval entry.point.val * entry.boundaryTangent stage) ≤
        2 * (allowance + 2 * (readingTarget + (quarterRadius (retained.modelScale chart) modelStage +
          quarterRadius (retained.readingScale chart) stage)))} := by
  subst chart
  let cell := (saved.occurrences.get source).face
  let pointRead := entry.hostPoint_eq word index clock.parameter atTime host
  let sameSheet := entry.hostSheetEquivalent word retains index clock.parameter clock.inside atTime
    anchor host query fineCoordinates fineReadings
  exact entry.prepareHostCoefficientComparison (fine := fine) (ordinaryCoordinates := ordinaryCoordinates)
    (models := models) unitFloor sheetTail paid positiveTolerance ordinary assembly cell host
    clock query ordered pointRead sameSheet installed.2.2.1.1.val
    reciprocalTarget readingTarget reciprocalPositive readingPositive

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
