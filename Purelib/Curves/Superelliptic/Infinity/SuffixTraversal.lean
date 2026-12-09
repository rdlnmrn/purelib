module

public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.Preparation
import Purelib.RootIsolation.Progressive.Power.LoopTraversal.TerminalProduct
public import Purelib.RootIsolation.Progressive.Power.LoopTraversal
import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection

/-! # The point traversal of the clocked selection's original normalized suffix -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain (EdgeEntries)

/-- Prepare the saved normalized circuit suffix's points with the original selected anchor.

The supplied phase bank belongs to the same complete loop, and the
suffix readback identifies the actual cached lower tail. The producer
retains its materialized phase tail and consumes the original normalized
program and each actual per-occurrence request without rebuilding the loop.
-/
public def prepareSuffixTraversal {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
    {payments : SourcePayments saved initial requested} {sheet : Fin sheets} {index : Fin curve.rootDegree.value}
    {samplerStart bankStart comparisonStart : Nat}
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (cacheRead : clocked.cache = Prepared.SourceOutputs.prepareToEnd prepared.components.loop clocked.lower)
    (phases : prepared.components.loop.Phases)
    (aligned : Prepared.Phases.FromPreparation prepared.components.loop phases)
    (requests : EdgeEntries.PointRequests clocked.cache.chain) :
    clocked.lower.ToEndPointTraversal clocked.cache index clocked.normalization
      clocked.selection.anchorProgram requests :=
  Prepared.SourceOutputs.prepareRetainedToEndPointTraversal prepared.components.loop phases aligned
    clocked.lower ⟨clocked.cache, cacheRead⟩ index clocked.normalization clocked.selection.anchorProgram requests

/-- Compare the actual first reversed suffix product to the original signed anchor name.

The traversal supplies the original final forward robust phase at clock
one. The saved selection supplies the actual anchored first product and
its stored equivalence to the original parameter header's signed root.
-/
public def compareSuffixInitialAnchor {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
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
    (product : CoherentNamed) × NamedEquivalent product.name clocked.selection.anchorProgram.name := by
  let lower := clocked.lower
  let cache := clocked.cache
  let normalization := clocked.normalization
  let selection := clocked.selection
  let comparison := Prepared.SourceOutputs.compareToEndPointTraversalFirstProduct lower cache traversal.1 index
    normalization selection.anchorProgram requests traversal.2
    (Prepared.SourceOutputs.toEnd_lower_moves_positive lower cache) selection.first
  exact ⟨comparison.1, comparison.2.trans selection.firstRead⟩

end SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
