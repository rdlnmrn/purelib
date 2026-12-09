module

import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal
public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.Preparation
public import Purelib.RootIsolation.Progressive.Power.LoopTraversal
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStart.Reference
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.QMatching.IndexSpine
import Purelib.Curves.Superelliptic.Infinity.BottomRight.Anchor

/-! # The normalized suffix’s original first root at the moving reference handoff -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain (EdgeEntries)

/-- Compare the actual first reversed robust product with the prepared root of the moving grid's first column.

The reflected strip belongs to the same saved radial bank, normalized
suffix and bottom-right occurrence as the original paid clocked selection.
Its complete upper endpoint reads the original prepared radial seed.
-/
public def compareSuffixInitialMovingColumn {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
    {payments : SourcePayments saved initial requested} {sheet : Fin sheets} {index : Fin curve.rootDegree.value}
    {samplerStart bankStart comparisonStart : Nat}
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (reference : clocked.radial.HeldSuffixReference clocked.lower clocked.cache) {stripStart : Nat}
    (strip : reference.Strip clocked.selection.row.val stripStart)
    (requests : EdgeEntries.PointRequests clocked.cache.chain)
    (traversal : clocked.lower.ToEndPointTraversal clocked.cache index clocked.normalization
      clocked.selection.anchorProgram requests) :
    (product : CoherentNamed) × NamedEquivalent product.name
      (strip.movingReferenceName (anchorIndex payments sheet)) := by
  let comparison := compareSuffixInitialAnchor clocked requests traversal
  let signed := anchorIndex payments sheet
  let anchor := clocked.selection.anchor_equivalent_radial_first clocked.radial
  have endpointRead : strip.movingReferenceName signed = clocked.radial.firstPreparedName signed :=
    strip.movingReferenceName_eq signed
  exact ⟨comparison.1, (comparison.2.trans anchor).transport rfl endpointRead.symm⟩

end SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
