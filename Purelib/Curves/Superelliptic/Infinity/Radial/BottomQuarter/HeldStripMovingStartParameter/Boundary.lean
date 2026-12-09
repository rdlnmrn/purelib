module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStart.Parameter
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation
import Purelib.Tactic.Ring

/-! # The stationary native and moving circuit readings at the same original clocks -/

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
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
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

/-- The lower side of the moving grid reads the original bottom-right native terminal for every clock. -/
public theorem movingParameter_native (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (time : Subdivision.Endpoint) :
    reference.movingParameterAt row time Subdivision.Endpoint.first =
      (radial.perimeter.rows.get (bottomRightIndex row)).2.val.program 1 := by
  let native := (radial.perimeter.rows.get (bottomRightIndex row))
  let fixed : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.last, Subdivision.Endpoint.last⟩
  let moving : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  have clock : (fixed.interpolate time.parameter time.inside).parameter = 1 :=
    (fixed.interpolate_parameter time.parameter time.inside).trans (by
      change (1 - time.parameter) * 1 + time.parameter * 1 = 1
      ring1)
  exact (native.comparisonParameterWithClocks_zero reference.edge.val.2 reference.inverse.val reference.delta.val
    fixed moving time).trans (congrArg native.2.val.program clock)

/-- The upper side reads the same original forward suffix occurrence at the complementary clock.

The bounded retained reversed index selects the complete original pair
of scalar endpoints. Both sides use the same saved reciprocal scale.
-/
public theorem movingParameter_reference (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (time : Subdivision.Endpoint) :
    let edge := (lowerSuffixEdges lower suffix).get reference.index.val.rev
    reference.movingParameterAt row time Subdivision.Endpoint.last =
      Affine.line edge.1 (edge.2 - edge.1) (1 - time.parameter) * reference.inverse.val := by
  let native := (radial.perimeter.rows.get (bottomRightIndex row))
  let fixed : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.last, Subdivision.Endpoint.last⟩
  let moving : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  let clock := (moving.interpolate time.parameter time.inside).parameter
  have clockRead : clock = time.parameter :=
    (moving.interpolate_parameter time.parameter time.inside).trans (by
      change (1 - time.parameter) * 0 + time.parameter * 1 = time.parameter
      ring1)
  let inverse := reference.inverse.val
  let edge := (lowerSuffixEdges lower suffix).get reference.index.val.rev
  have first : reference.edge.val.2 = edge.2 := congrArg Prod.snd reference.edge.property
  have direction : reference.delta.val = edge.1 - edge.2 :=
    reference.delta.property.trans
      (congrArg (fun pair : Canonical × Canonical => pair.1 - pair.2) reference.edge.property)
  have forward := Affine.line_reverse edge.1 edge.2 time.parameter
  exact (native.comparisonParameterWithClocks_one reference.edge.val.2 inverse reference.delta.val
    fixed moving time).trans (congrArg (fun value => value * inverse)
      ((congrArg₂ (fun point delta => Affine.line point delta clock) first direction).trans
        ((congrArg (Affine.line edge.2 (edge.1 - edge.2)) clockRead).trans forward)))

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
