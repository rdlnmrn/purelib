module

import Purelib.Curves.Superelliptic.Infinity.CapRim.Source.Clock
public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame
public import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Chord
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.BaseObservation
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.InversePower

/-! # The exact inverse-power chord bound at an original installed rim host -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Geometry.Rational (Box)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary (descendants)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (inversePowerRemainderBound)
open ComponentSampling (PaidVertices)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (Framed LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}
  {grid : BoundaryGrid retained neighborhoods higher movementStart} {sourceFloor frameRequest : Nat}

variable {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- Bound the native oriented ordinary host's chord at the same retained infinity parameter samples.

The original outer request selects both endpoint programs and their
separate observation tails. The native host keeps its exact directed fine
source and sheet, and its affine endpoints read the same dyadic child.
-/
public theorem rimChildSource_host_chord_le
    (payments : SourcePayments grid (Nat.max sourceFloor fine.1) frameRequest)
    (attached : FrameAttachment fineRealized caps)
    (seed : Fin sheets) (fineSource : Fin attached.2.1.positions.length) (incoming : Fin sheets)
    (paid : {child : Fin grid.sources.positions.length × Fin (2 ^ fine.1) //
      attached.2.1.positions.length = 2 ^ fine.1 * grid.sources.positions.length ∧
        2 ^ fine.1 * child.1.val + child.2.val = fineSource.val})
    (expanded : attached.2.1.keys = grid.sources.keys.flatMap (descendants fine.1))
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last) (firstStage lastStage : Nat) :
    let child := paid.val
    let width := (congrArg List.length intervalsRead).trans (Subdivision.dyadicEdges_length fine.1 .first .last)
    let ordinal := Fin.cast width.symm child.2
    let actual := (atIncoming payments payments.incoming seed child.1).values
    let additional := PaidVertices.depth grid.radius payments.branch actual - fine.1
    let bounded := Purelib.Data.Nat.Order.le_max_right sourceFloor fine.1
    let depthRead := atIncoming_spatialDepth payments seed child.1 bounded
    let first := PaidVertices.leftEndpoint grid.radius payments.branch actual intervals intervalsRead
      additional depthRead ordinal
    let last := PaidVertices.rightEndpoint grid.radius payments.branch actual intervals intervalsRead
      additional depthRead ordinal
    let programs := childRimParameters payments seed child.1 bounded intervals intervalsRead ordinal
    let firstSample := programs.2.1.val.sample firstStage
    let lastSample := programs.2.2.val.sample lastStage
    let domain := (retained.seed (anchorPosition payments seed).1).domain
    let margin := min 1 (grid.framed.bank.ambient.normSqBound⁻¹ / 4)
    let degree : Purelib.Data.Nat.Positive.RootDegree := ⟨curve.infinityBasePower, curve.infinityBasePower_pos⟩
    let tangent := -(degree.value : Canonical) * (lastSample ^ (degree.value + 1))⁻¹
    let firstError := quarterRadius (2 * (first.boundaryBaseErrorScale + 1)) firstStage
    let lastError := quarterRadius (2 * (last.boundaryBaseErrorScale + 1)) lastStage
    let native := attached.2.2.get fineSource
    ∀ host : LiftedWord.HostEntry (fine.2.val.mesh native.face)
        (native.entry.1.indexedEdge native.entry.2 incoming),
      let point := (fine.2.val.mesh native.face).vertices.coordinate
      normSq (point host.edge.start - point host.edge.finish - tangent * (firstSample - lastSample)) ≤
        2 * (2 * (firstError + lastError) +
          inversePowerRemainderBound degree domain margin * normSq (firstSample - lastSample) ^ 2) := by
  intros child width ordinal actual additional bounded depthRead first last programs firstSample lastSample domain
    margin degree tangent firstError lastError native host point
  let interval := intervals.get ordinal
  let coarse := grid.occurrences.get child.1
  have endpoints :
      (point host.edge.start, point host.edge.finish) =
        (coarse.point interval.left.parameter, coarse.point interval.right.parameter) := by
    have joined := rimChildSource_clockPoints grid attached fineSource paid expanded intervals intervalsRead
    let endpoints (edge : OrientedEdge (fine.2.val.mesh native.face).vertices.count) :=
      (point edge.start, point edge.finish)
    exact ((congrArg endpoints host.edge_eq).trans
      (native.entry.1.indexedEdge_coordinates native.entry.2 incoming)).trans joined
  let defect (points : Canonical × Canonical) :=
    normSq (points.1 - points.2 - tangent * (firstSample - lastSample))
  exact (congrArg defect endpoints).trans_le
    (childRimParameters_chord_le payments seed child.1 bounded intervals intervalsRead ordinal firstStage lastStage)

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
