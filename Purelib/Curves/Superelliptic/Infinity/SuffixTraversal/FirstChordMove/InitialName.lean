module

import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordMove.Ordinal
public import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordMove
import Purelib.RootIsolation.Progressive.Power.LoopTraversal.TerminalProduct.Moving
public import Purelib.RootIsolation.Progressive.Power.LoopTraversal
public import Purelib.RootIsolation.Progressive.Power.Traversal.TerminalProduct.Moving.Edge
import Purelib.RootIsolation.Progressive.Power.LiftEdges

/-! # The incoming name at the actual first reverse chord -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection

open Purelib.Data
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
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

/-- The first chord's incoming product is the reverse-first product of its original directed edge. -/
private theorem firstChord_initialProduct
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (requests : EdgeEntries.PointRequests clocked.cache.chain)
    (traversal : clocked.lower.ToEndPointTraversal clocked.cache index clocked.normalization
      clocked.selection.anchorProgram requests) :
    let lower := clocked.lower
    let cache := clocked.cache
    let normalization := clocked.normalization
    let selected := clocked.selection
    let ordinal := (cache.chain.liftParameterEdgePhase clocked.firstChordOrdinal.rev).1
    clocked.readFirstChordMove requests traversal EdgeEntries.PointTraversal.MoveReader.reversedInitialProduct =
      EdgeEntries.PointTraversal.readMoveAt cache.chain cache.sources cache.target cache.saved.edges cache.roots
        traversal.1 (lower.label index) normalization.denominator.1 normalization.denominator.2 selected.anchorProgram
        requests traversal.2 ordinal EdgeEntries.PointTraversal.MoveReader.reversedInitialProduct := by
  unfold readFirstChordMove EdgeEntries.PointTraversal.MoveReader.reversedInitialProduct
  rfl

/-- The saved first reverse chord carries the original signed anchor name at its first visit.

The initial stationary hops and the first reversed moving visit use the
same final original move. The reference comes from its retained terminal
normalization and the previously saved signed anchor.
-/
public def compareFirstChordInitialAnchor
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (requests : EdgeEntries.PointRequests clocked.cache.chain)
    (traversal : clocked.lower.ToEndPointTraversal clocked.cache index clocked.normalization
      clocked.selection.anchorProgram requests) :
    NamedEquivalent
      (clocked.readFirstChordMove requests traversal EdgeEntries.PointTraversal.MoveReader.reversedInitialProduct).name
      clocked.selection.anchorProgram.name := by
  let lower := clocked.lower
  let cache := clocked.cache
  let normalization := clocked.normalization
  let selection := clocked.selection
  let ordinal := (cache.chain.liftParameterEdgePhase clocked.firstChordOrdinal.rev).1
  have position : clocked.firstChordOrdinal.val < 3 :=
    Eq.mpr (congrArg (fun position : Nat => position < 3) clocked.firstChordOrdinal_val) (by decide)
  let compared := Prepared.SourceOutputs.compareToEndLastMovingProduct lower cache traversal.1 index
    normalization selection.anchorProgram requests traversal.2 ordinal
    (clocked.firstChord_move_last clocked.firstChordOrdinal position) selection.first
  exact (compared.trans selection.firstRead).transport
    (congrArg CoherentNamed.name (firstChord_initialProduct clocked requests traversal)).symm rfl

end SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
