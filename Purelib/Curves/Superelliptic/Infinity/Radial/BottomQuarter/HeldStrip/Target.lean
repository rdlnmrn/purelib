module

import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Matching
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Action
import Purelib.Curves.Superelliptic.Infinity.BottomRight.Prefix
public import Purelib.Curves.Superelliptic.Infinity.Radial
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.QMatching.IndexSpine

/-! # The original physical bottom-right target label of the held comparison strip -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial.HeldSuffixReference.Strip

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested} {radial : Radial payments}
  {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
  {suffix : Prepared.SourceOutputs.ToEnd lower} {reference : radial.HeldSuffixReference lower suffix}

/-- The actual initial physical anchor reaches its original bottom-right reflected target label.

The bottom-right target comes from the retained signed occurrence at its
actual incoming physical sheet. Its existing radial boundary action
takes that original q label into the same reflected frame reached by
the complete comparison strip.
-/
public theorem matching_bottomRight {row : saved.sources.BottomRightRow} {searchStart : Nat}
    (strip : reference.Strip row searchStart) (sheet : Fin sheets) :
    let source := row.source (2 ^ saved.meshes.refined.depth) rfl
    let terminal := (atIncoming payments payments.incoming sheet source).qTargetIndex
    strip.matching.forward (anchorIndex payments sheet) =
      (radial.perimeter.boundaryMatching (cyclicSuccessor saved.sources.keys_positive (bottomRightIndex row))).forward
        terminal :=
  (strip.matching_eq (anchorIndex payments sheet)).trans
    ((bottomRight_reflectedPrefix_target payments radial sheet row (2 ^ saved.meshes.refined.depth) rfl).symm)

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference.Strip
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
