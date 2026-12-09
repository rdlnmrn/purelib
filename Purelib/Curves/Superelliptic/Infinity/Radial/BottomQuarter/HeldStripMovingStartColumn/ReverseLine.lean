module

import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStartColumn.Terminal
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStartParameter.Suffix
import Purelib.Geometry.Rational.Affine.Segment

/-! # Exact polynomial along the retained upper reverse chord -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial.HeldSuffixReference

open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Geometry.Rational
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open SourceOccurrences (ReciprocalReflection)
open SourceOccurrences.ReciprocalChordSampling.HomotopyPayment

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested} {radial : Radial payments}
  {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
  {suffix : Prepared.SourceOutputs.ToEnd lower}

/-- The last mix row is the affine polynomial on the same original scaled reverse endpoints.

The actual reversed occurrence supplies both forward endpoint values.
Its retained inverse scales the complete chord without changing its
increasing reverse clock.
-/
public theorem suffixParameter_reverseLine (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (ordinal : Fin (lowerSuffixEdges lower suffix).length)
    (time : Subdivision.Endpoint) :
    let edge := (lowerSuffixEdges lower suffix).get ordinal.rev
    let inverse := reference.inverse.val
    reference.suffixParameterAt row ordinal time Subdivision.Endpoint.last =
      Affine.line (edge.2 * inverse) (edge.1 * inverse - edge.2 * inverse) time.parameter := by
  let edge := (lowerSuffixEdges lower suffix).get ordinal.rev
  let inverse := reference.inverse.val
  exact (reference.suffixParameter_reference row ordinal time).trans
    ((congrArg (fun point : Canonical => point * inverse)
      (Affine.line_reverse edge.1 edge.2 time.parameter).symm).trans
        (Affine.Segment.line_mul_right edge.2 edge.1 inverse time.parameter).symm)

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
