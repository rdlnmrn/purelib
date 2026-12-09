module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Columns
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation.Words

/-! # Original bottom-right parameter at the first moving suffix edge -/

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

/-- Hold the original bottom-right row at its finishing clock while the first reversed suffix edge moves. -/
@[expose] public def movingParameterAt (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) : Subdivision.Endpoint → Subdivision.Endpoint → Canonical :=
  let edge := reference.edge.val
  (radial.perimeter.rows.get (bottomRightIndex row)).comparisonParameterWithClocks edge.2
    reference.inverse.val reference.delta.val
    ⟨Subdivision.Endpoint.last, Subdivision.Endpoint.last⟩
    ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩

/-- The last held column and the first moving column read the same actual native and suffix endpoints. -/
public theorem finish_eq_movingStart (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (mix : Subdivision.Endpoint) :
    reference.parameterAt (bottomRightIndex row) Subdivision.Endpoint.last mix =
      reference.movingParameterAt row Subdivision.Endpoint.first mix := by
  let native := (radial.perimeter.rows.get (bottomRightIndex row)).2.val.program
  let first := Subdivision.Endpoint.first
  let last := Subdivision.Endpoint.last
  let whole : Subdivision.ParameterEdge := ⟨first, last⟩
  let firstHeld : Subdivision.ParameterEdge := ⟨first, first⟩
  let lastHeld : Subdivision.ParameterEdge := ⟨last, last⟩
  let circuit := fun time => Affine.line reference.edge.val.2 reference.delta.val time * reference.inverse.val
  have nativeRead := congrArg (fun endpoint : Subdivision.Endpoint => native endpoint.parameter)
    ((whole.interpolate_one last.inside).trans (lastHeld.interpolate_zero first.inside).symm)
  have circuitRead := congrArg (fun endpoint : Subdivision.Endpoint => circuit endpoint.parameter)
    ((firstHeld.interpolate_one last.inside).trans (whole.interpolate_zero first.inside).symm)
  exact congrArg₂ (fun native circuit => Affine.line native (circuit - native) mix.parameter) nativeRead circuitRead

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
