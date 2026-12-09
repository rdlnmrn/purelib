module

import Purelib.Curves.Superelliptic.Infinity.PaidVertices.RefinedImages
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Refinement
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Points
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Refinement.Images
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.OccurrencesCoordinates.Host
public import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Coordinates
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges

/-! # Paid infinity images at the actual assembled ordinary host -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Exteriors Retains)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (VertexBank Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace BoundaryGrid

open SourceComponentSampling (BranchPayments)

namespace ComponentSampling.PaidVertices

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat} (radius : ParameterRadius retained movementStart)
  (branch : BranchPayments retained radius)
  {degree : Nat.Positive.RootDegree}
  {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
    (saved.framed.bank.radius ^ 2)⁻¹ degree}
  (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
    (sheet := sheet) radius branch initial requested degree budget)
  {fineDepth spatialDepth : Nat} {fine : Refinement saved.meshes.cells fineDepth}
  {fineExteriors : Exteriors fine} {intervals : List Subdivision.ParameterEdge}
  (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
  (additional : Nat) (depthRead : depth radius branch vertices = spatialDepth + additional)
  (word : Occurrence.Subdivision fineExteriors (saved.occurrences.get source) spatialDepth sheet intervals)
  (index : Fin word.edges.length)
  (clock : Fin (Subdivision.dyadicTargets additional .first .last).length)

variable {sewing : fineExteriors.Sewing} {fineVertices : VertexBank fine} {identified : sewing.Vertices fineVertices}
  {meshes : identified.Meshes} {ordinaryCoordinates : Coordinates fine} {assembly : Incidence meshes}

set_option cleanup.letToHave false in
/-- The actual retained paid target images agree with the assembled host at their original signed clock.

The same selected fine edge, propagated label and signed sample packet feed
the original target comparison and both whole-face host comparisons.
-/
public def refinedTargetHostImages (retains : Retains saved.meshes.refined fine)
    (anchor : word.EndpointSamples coordinates index (word.selected index).2)
    (host : LiftedWord.HostEntry (fine.mesh (saved.occurrences.get source).face) (word.edges.get index)) :
    let localClock := (Subdivision.dyadicTargets additional .first .last).get clock
    (query : Coordinates.SourceQuery fine ordinaryCoordinates assembly
      (Coordinates.sourceOfHost fine assembly (saved.occurrences.get source).face host)
      localClock.parameter localClock.inside) →
    (fineCoordinates : EdgeBank.Entry.Coordinates
      (fine.mesh (saved.occurrences.get source).face) (word.selected index).1) →
    (fineReadings : EdgeBank.Entry.SignedSamples
      ((saved.meshes.cells.get (saved.occurrences.get source).face).budget.withDepthFloor
        (saved.meshes.cells.get (saved.occurrences.get source).face).comparison.floor |>.withDepthFloor fineDepth)
      (fine.mesh (saved.occurrences.get source).face) (fine.moves (saved.occurrences.get source).face)
      (word.selected index).1 (word.selected_member index) fineCoordinates (word.selected index).2
      (word.incoming index) localClock.parameter localClock.inside) →
    let selected := targetPoint radius branch vertices
      (refinedTargetIndex radius branch vertices intervals intervalsRead additional depthRead
        (Fin.cast word.intervals_length index) clock)
    NamedEquivalent selected.image.1.name query.get.input.toApproximation.toNamed ×
      NamedEquivalent selected.image.2.name
        (CoherentNamed.ofApproximation query.get.geometric.toApproximation).name := by
  intros localClock query fineCoordinates fineReadings selected
  have paid := refinedTargetImages radius branch vertices intervalsRead additional depthRead word index clock
    retains anchor fineCoordinates fineReadings
  exact ⟨paid.1.trans (word.hostSample_base_equivalent index host query fineCoordinates fineReadings).symm,
    paid.2.trans (word.hostSample_equivalent index host query fineCoordinates fineReadings).symm⟩

end ComponentSampling.PaidVertices
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
