module

import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Refinement.Images
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.OccurrencesCoordinates.Host
public import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Coordinates
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
public import Purelib.Geometry.Rational.Affine

/-! # Original signed Point readings at the retained ordinary host of its fine edge -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Exteriors Retains)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (VertexBank Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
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

variable {fineDepth relativeDepth : Nat} {fine : Refinement saved.meshes.cells fineDepth}
  {fineExteriors : Exteriors fine} {intervals : List Subdivision.ParameterEdge}

/-- The actual signed fine host reads this Point's affine coordinate at its native clock.

The fine word determines the original oriented occurrence, including
its propagated incoming sheet. The given clock is that exact subedge's
local clock inside the original coarse parameter interval.
-/
public theorem hostPoint_eq
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (word : Occurrence.Subdivision fineExteriors (saved.occurrences.get source) relativeDepth sheet intervals)
    (index : Fin word.edges.length) (time : Rational) (atTime : endpoint.parameter = word.localParameter index time)
    (host : LiftedWord.HostEntry (fine.mesh (saved.occurrences.get source).face) (word.edges.get index)) :
    let read := (fine.mesh (saved.occurrences.get source).face).vertices.coordinate
    entry.point.val = Affine.line (read host.edge.start) (read host.edge.finish - read host.edge.start) time := by
  let occurrence := saved.occurrences.get source
  let selected := word.selected index
  let read := (fine.mesh occurrence.face).vertices.coordinate
  let ends (edge : OrientedEdge (fine.mesh occurrence.face).vertices.count) := (read edge.start, read edge.finish)
  let atClock (key : Canonical × Canonical) := Affine.line key.1 (key.2 - key.1) time
  have edgeRead : host.edge = selected.1.indexedEdge selected.2 (word.incoming index) :=
    host.edge_eq.trans ((word.2.val.getElem index).trans
      (congrArg (selected.1.indexedEdge selected.2) (word.incoming_eq index).symm))
  have endsRead := (congrArg ends edgeRead).trans (selected.1.indexedEdge_coordinates selected.2 (word.incoming index))
  have hostRead := (congrArg atClock endsRead).trans (selected.1.signedPoint_eq selected.2 time).symm
  exact entry.point.property.1.trans ((congrArg occurrence.point atTime).trans
    ((word.selected_point index time).symm.trans hostRead.symm))

variable {sewing : fineExteriors.Sewing} {fineVertices : VertexBank fine} {identified : sewing.Vertices fineVertices}
  {meshes : identified.Meshes} {ordinaryCoordinates : Coordinates fine} {assembly : Incidence meshes}

set_option cleanup.letToHave false in
/-- Compare the Point's original signed sheet with the same assembled host query at any native clock.

The fine sample has its original propagated sheet and starting sample.
Both comparisons read that exact fine query with no new infinity Point
or ordinary host query along the chain.
-/
public def hostSheetEquivalent
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (word : Occurrence.Subdivision fineExteriors (saved.occurrences.get source) relativeDepth sheet intervals)
    (retains : Retains saved.meshes.refined fine) (index : Fin word.edges.length)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1)
    (atTime : endpoint.parameter = word.localParameter index time)
    (anchor : word.EndpointSamples coordinates index (word.selected index).2)
    (host : LiftedWord.HostEntry (fine.mesh (saved.occurrences.get source).face) (word.edges.get index))
    (query : Coordinates.SourceQuery fine ordinaryCoordinates assembly
      (Coordinates.sourceOfHost fine assembly (saved.occurrences.get source).face host) time inside)
    (fineCoordinates : EdgeBank.Entry.Coordinates
      (fine.mesh (saved.occurrences.get source).face) (word.selected index).1)
    (fineReadings : EdgeBank.Entry.SignedSamples
      ((saved.meshes.cells.get (saved.occurrences.get source).face).budget.withDepthFloor
        (saved.meshes.cells.get (saved.occurrences.get source).face).comparison.floor |>.withDepthFloor fineDepth)
      (fine.mesh (saved.occurrences.get source).face) (fine.moves (saved.occurrences.get source).face)
      (word.selected index).1 (word.selected_member index) fineCoordinates
      (word.selected index).2 (word.incoming index) time inside) :
    NamedEquivalent (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside)
      entry.readings).toApproximation.toNamed query.get.geometric.toApproximation.toNamed :=
  let fineCompared := entry.fineImageAgreement word retains index time inside atTime anchor fineCoordinates fineReadings
  let hostCompared := word.hostSample_equivalent index host query fineCoordinates fineReadings
  entry.valueAgreement.symm.trans (fineCompared.2.trans hostCompared.symm)

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
