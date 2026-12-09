module

public import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordTerminal
public import Purelib.RootIsolation.Progressive.Power.Traversal.Move
public import Purelib.RootIsolation.Progressive.Power.LiftEdges

/-! # The actual move behind the retained first reverse chord -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection

open Purelib.Data
open Purelib.Geometry.Rational
open BoundaryGrid.SourcePayments.Radial (lowerSuffixEdges)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain (EdgeEntries)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open SourceOccurrences.ReciprocalChordSampling.HomotopyPayment

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested} {sheet : Fin sheets} {index : Fin curve.rootDegree.value}
  {samplerStart bankStart comparisonStart : Nat}

/-- Consume the original paid moving point path at the actual first reversed chord.

The literal reverse ordinal decodes to a moving slot of the original
edge. The structural reader keeps the same normalization, stored flags,
label, request and paid path from the supplied suffix traversal.
-/
@[expose] public def readFirstChordMove
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (requests : EdgeEntries.PointRequests clocked.cache.chain)
    (traversal : clocked.lower.ToEndPointTraversal clocked.cache index clocked.normalization
      clocked.selection.anchorProgram requests)
    {answer : Type u}
    (reader : EdgeEntries.PointTraversal.MoveReader (degree := curve.rootDegree) (degreeTwo := curve.sheetsAtLeastTwo)
      clocked.normalization.denominator.1 clocked.normalization.denominator.2 clocked.selection.anchorProgram
      ((lowerSuffixEdges clocked.lower clocked.cache).get clocked.firstChordOrdinal.rev) answer) :
    answer := by
  let lower := clocked.lower
  let cache := clocked.cache
  let normalized := clocked.normalization
  let selection := clocked.selection
  let ordinal := clocked.firstChordOrdinal.rev
  let phase := cache.chain.liftParameterEdgePhase ordinal
  let initialPoint := (prepared.components.loop.frames.chain.val.sourceVertices.get
    (prepared.components.loop.frames.chainIndex lower.occurrence)).value
  let edge := (Polygon.Chain.edges initialPoint cache.chain.vertices).get phase.1
  have pairRead :
      ((lowerSuffixEdges lower cache).get ordinal) = edge :=
    (cache.chain.liftParameterEdgePhase_get ordinal).trans
      (congrArg (fun slot : Fin 3 => [edge, (edge.2, edge.2), (edge.2, edge.2)].get slot)
        clocked.firstChord_phase)
  exact EdgeEntries.PointTraversal.readMoveAt cache.chain cache.sources cache.target cache.saved.edges cache.roots
    traversal.1 (lower.label index) normalized.denominator.1 normalized.denominator.2 selection.anchorProgram
    requests traversal.2 phase.1
    (fun a b small first last move roots label request packet clocks path endpoints =>
      reader a b small first last move roots label request packet clocks path (pairRead.trans endpoints))

end SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
