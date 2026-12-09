module

public import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordMove
import Purelib.RootIsolation.Progressive.Power.LiftEdges.FinalMove
import Purelib.Tactic.QuotientFreeOmega

/-! # Original move ownership of the first three reversed suffix occurrences -/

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

/-- The original first reversed chord and its two preceding stationary phases use one final forward move.

Each displayed bounded reverse occurrence belongs to the original
three-slot lift of the native final move. The equality is of the original
move ordinal, independently of coincidence of the point coordinates.
-/
public theorem firstChord_move_last
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (slot : Fin (lowerSuffixEdges clocked.lower clocked.cache).length) (initial : slot.val < 3) :
    let lower := clocked.lower
    let cache := clocked.cache
    let start := (prepared.components.loop.frames.chain.val.sourceVertices.get
      (prepared.components.loop.frames.chainIndex lower.occurrence)).value
    (cache.chain.liftParameterEdgePhase slot.rev).1.val + 1 =
      (Polygon.Chain.edges start cache.chain.vertices).length := by
  let lower := clocked.lower
  let cache := clocked.cache
  let count := (lowerSuffixEdges lower cache).length
  have indexBound := slot.isLt
  have lastBlock : count ≤ slot.rev.val + 3 := by
    change count ≤ count - (slot.val + 1) + 3
    omega0
  exact cache.chain.liftParameterEdgePhase_final_move slot.rev lastBlock

end SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
