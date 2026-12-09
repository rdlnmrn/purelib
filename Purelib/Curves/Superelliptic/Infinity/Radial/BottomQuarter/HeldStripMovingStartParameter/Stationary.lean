module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStart.Parameter
import Purelib.RootIsolation.Progressive.Power.LiftEdges
import Purelib.Geometry.Rational.Affine
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring

/-! # The stationary first reversed suffix connector at the retained bottom-right column -/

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

/-- The two endpoints of the actual first reversed occurrence agree at its saved robust connector. -/
public theorem first_edge_stationary (reference : radial.HeldSuffixReference lower suffix) :
    reference.edge.val.1 = reference.edge.val.2 := by
  let edges := lowerSuffixEdges lower suffix
  let initial := reference.index.val
  have initialRead : initial.val = 0 := reference.index.property
  have final : initial.rev.val + 1 = edges.length := by
    change edges.length - (initial.val + 1) + 1 = edges.length
    have bound : 1 ≤ edges.length := Eq.mp (congrArg (fun value => value + 1 ≤ edges.length) initialRead)
      (Nat.succ_le_of_lt initial.isLt)
    exact (congrArg (fun value => edges.length - (value + 1) + 1) initialRead).trans (Nat.sub_add_cancel bound)
  let actual := prepared.components.loop
  let origin := (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
  let phase := suffix.chain.liftParameterEdgePhase initial.rev
  let original := (Polygon.Chain.edges origin suffix.chain.vertices).get phase.1
  have phaseRead : phase.2 = Fin.last 2 := suffix.chain.liftParameterEdgePhase_last initial.rev final
  have edgeRead : reference.edge.val = (original.2, original.2) :=
    reference.edge.property.trans ((suffix.chain.liftParameterEdgePhase_get initial.rev).trans
      (congrArg (fun slot : Fin 3 => [original, (original.2, original.2), (original.2, original.2)].get slot)
        phaseRead))
  exact (congrArg Prod.fst edgeRead).trans (congrArg Prod.snd edgeRead).symm

/-- Every original mixing clock retains the exact first moving column along the initial stationary connector.

The bottom stays at the actual signed native finishing value. The
reference reads the original robust connector, whose two endpoint
parameters coincide. The same reciprocal factor is used throughout.
-/
public theorem movingParameter_stationary (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (time mix : Subdivision.Endpoint) :
    reference.movingParameterAt row time mix =
      reference.movingParameterAt row Subdivision.Endpoint.first mix := by
  let native := (radial.perimeter.rows.get (bottomRightIndex row)).2.val.program
  let fixed : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.last, Subdivision.Endpoint.last⟩
  let unit : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  let nativeValue (clock : Subdivision.Endpoint) := native (fixed.interpolate clock.parameter clock.inside).parameter
  let chordValue (clock : Subdivision.Endpoint) :=
    Affine.line reference.edge.val.2 reference.delta.val
      (unit.interpolate clock.parameter clock.inside).parameter * reference.inverse.val
  have nativeRead (clock : Subdivision.Endpoint) : nativeValue clock = native 1 :=
    congrArg native ((fixed.interpolate_parameter clock.parameter clock.inside).trans (by
      change (1 - clock.parameter) * 1 + clock.parameter * 1 = 1
      ring1))
  have zero : reference.delta.val = 0 :=
    reference.delta.property.trans ((congrArg (fun start : Canonical => start - reference.edge.val.2)
      reference.first_edge_stationary).trans (by ring1))
  have chordRead (clock : Subdivision.Endpoint) : chordValue clock = reference.edge.val.2 * reference.inverse.val := by
    let scalar := (unit.interpolate clock.parameter clock.inside).parameter
    have flat : Affine.line reference.edge.val.2 0 scalar = reference.edge.val.2 := by
      unfold Affine.line
      rw [Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero]
    exact congrArg (fun point : Canonical => point * reference.inverse.val)
      ((congrArg (fun direction : Canonical => Affine.line reference.edge.val.2 direction scalar) zero).trans flat)
  let first := Subdivision.Endpoint.first
  exact congrArg₂ (fun native circuit => Affine.line native (circuit - native) mix.parameter)
    ((nativeRead time).trans (nativeRead first).symm) ((chordRead time).trans (chordRead first).symm)

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
