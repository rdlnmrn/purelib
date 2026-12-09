module

import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal
public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.Preparation
public import Purelib.RootIsolation.Progressive.Power.LoopTraversal
public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Column.Terminal
import Purelib.Curves.Superelliptic.Infinity.BottomRight.Anchor
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.QMatching.IndexSpine

/-! # The normalized suffix's original root at the first reflected column -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain (EdgeEntries)
open BottomRightFirstClockedColumn (AtSource)

/-- Compare the actual first reversed robust product with the saved first column's prepared root.

The terminal forward point uses clock one in its original robust phase.
The corresponding reversed clock zero and final mixing clock read the
original same signed position in the retained column's complete fibre.
-/
public def compareSuffixInitialReflectedColumn {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
    {payments : SourcePayments saved initial requested} {sheet : Fin sheets} {index : Fin curve.rootDegree.value}
    {samplerStart bankStart comparisonStart : Nat}
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (requests : EdgeEntries.PointRequests clocked.cache.chain)
    (traversal : clocked.lower.ToEndPointTraversal clocked.cache index clocked.normalization
      clocked.selection.anchorProgram requests) :
    (product : CoherentNamed) × NamedEquivalent product.name
      (AtSource.terminalPreparedName clocked.firstColumn (anchorIndex payments sheet)) := by
  let radial := clocked.radial
  let selection := clocked.selection
  let column := clocked.firstColumn
  let comparison := compareSuffixInitialAnchor clocked requests traversal
  let signed := anchorIndex payments sheet
  let anchor := selection.anchor_equivalent_radial_first radial
  have terminalRead : AtSource.terminalPreparedName column signed = radial.firstPreparedName signed :=
    AtSource.terminal_name_eq column signed
  exact ⟨comparison.1, (comparison.2.trans anchor).transport rfl terminalRead.symm⟩

end SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
