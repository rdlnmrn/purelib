module

public import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordMove
public import Purelib.RootIsolation.Progressive.Power.Traversal.Move.InitialProduct

/-! # The carried product at the end of the actual first reversed chord -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection

open Purelib.Data
open Purelib.Data.Nat.Coprime.Basic (CoprimeCertificate)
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

/-- The actual first reversed chord ends at the original product localized by the chord terminal producer.

Both readers use the same native bounded edge, selected label and
normalized traversal tail. The reverse endpoint readback identifies the
whole carried product at the last reversed visit with the saved source
product of that move.
-/
public theorem firstChord_reversedTerminalProduct
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (reference : clocked.radial.HeldSuffixReference clocked.lower clocked.cache)
    (coprime : CoprimeCertificate sheets curve.polynomial.natDegree)
    (requests : EdgeEntries.PointRequests clocked.cache.chain)
    (traversal : clocked.lower.ToEndPointTraversal clocked.cache index clocked.normalization
      clocked.selection.anchorProgram requests) :
    clocked.readFirstChordMove requests traversal EdgeEntries.PointTraversal.MoveReader.reversedTerminalProduct =
      (clocked.chordEndProduct reference coprime clocked.firstChordOrdinal clocked.firstChord_phase
        requests traversal).1 := by
  let lower := clocked.lower
  let cache := clocked.cache
  let normalized := clocked.normalization
  let selection := clocked.selection
  let ordinal := clocked.firstChordOrdinal.rev
  let phase := cache.chain.liftParameterEdgePhase ordinal
  have agree := EdgeEntries.PointTraversal.moveInitialProductAgreement cache.chain
    cache.sources cache.target cache.saved.edges cache.roots traversal.1 (lower.label index)
    normalized.denominator.1 normalized.denominator.2 selection.anchorProgram requests traversal.2 phase.1
    reference.inverse.val normalized.denominator_unit (anchorPower clocked reference coprime)
  have hEnd := clocked.chordEndProduct_fst_eq reference coprime clocked.firstChordOrdinal
    clocked.firstChord_phase requests traversal
  unfold readFirstChordMove
  exact agree.trans hEnd.symm

end SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
