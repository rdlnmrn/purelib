module

import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordMove.InitialName
public import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordMove
public import Purelib.RootIsolation.Progressive.Power.Traversal.TerminalProduct.Moving.Edge
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStart.Reference
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.QMatching.IndexSpine
import Purelib.Curves.Superelliptic.Infinity.BottomRight.Anchor

/-! # The first reverse chord’s incoming name in the original held strip -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection

open Purelib.Data
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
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

/-- Compare the original first reverse moving product to the retained reference column's prepared seed.

The original saved signed occurrence selects the complete held reference
fibre. The same signed anchor normalizes the supplied suffix and identifies
that actual original prepared root.
-/
public def compareFirstChordInitialMovingColumn
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (reference : clocked.radial.HeldSuffixReference clocked.lower clocked.cache) {searchStart : Nat}
    (strip : reference.Strip clocked.selection.row.val searchStart)
    (requests : EdgeEntries.PointRequests clocked.cache.chain)
    (traversal : clocked.lower.ToEndPointTraversal clocked.cache index clocked.normalization
      clocked.selection.anchorProgram requests) :
    NamedEquivalent
      (clocked.readFirstChordMove requests traversal EdgeEntries.PointTraversal.MoveReader.reversedInitialProduct).name
      (strip.movingReferenceName (anchorIndex payments sheet)) := by
  let signed := anchorIndex payments sheet
  let incoming := compareFirstChordInitialAnchor clocked requests traversal
  let anchored := clocked.selection.anchor_equivalent_radial_first clocked.radial
  have atReference : strip.movingReferenceName signed = clocked.radial.firstPreparedName signed :=
    strip.movingReferenceName_eq signed
  exact (incoming.trans anchored).transport rfl atReference.symm

end SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
