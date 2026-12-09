module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStart.Parameter
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation.Words

/-! # The original reversed suffix parameters at the retained native bottom-right endpoint -/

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
open Purelib.Data.Rat.Fraction (Rational)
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

/-- At any original reversed occurrence, keep the bottom-right row at its retained finishing clock. -/
@[expose] public def suffixParameterAt (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (ordinal : Fin (lowerSuffixEdges lower suffix).length) :
    Subdivision.Endpoint → Subdivision.Endpoint → Canonical :=
  let edge := (lowerSuffixEdges lower suffix).get ordinal.rev
  (radial.perimeter.rows.get (bottomRightIndex row)).comparisonParameterWithClocks edge.2
    reference.inverse.val (edge.1 - edge.2)
    ⟨Subdivision.Endpoint.last, Subdivision.Endpoint.last⟩
    ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩

/-- The first original reversed ordinal uses the exact already retagged handoff programme. -/
public theorem suffixParameter_first (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (time mix : Subdivision.Endpoint) :
    reference.suffixParameterAt row reference.index.val time mix =
      reference.movingParameterAt row time mix := by
  let native := (radial.perimeter.rows.get (bottomRightIndex row))
  let fixed : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.last, Subdivision.Endpoint.last⟩
  let unit : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  let compare (edge : Canonical × Canonical) (delta : Canonical) :=
    native.comparisonParameterWithClocks edge.2 reference.inverse.val delta fixed unit time mix
  let read := reference.edge.property.symm
  have direction := (congrArg (fun edge : Canonical × Canonical => edge.1 - edge.2) read).trans
    reference.delta.property.symm
  exact congrArg₂ compare read direction

/-- The actual consecutive reversed occurrences have the same complete comparison column at their shared endpoint. -/
public theorem suffixParameter_adjacent (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow)
    (index next : Fin (lowerSuffixEdges lower suffix).length) (following : next.val = index.val + 1)
    (mix : Subdivision.Endpoint) :
    reference.suffixParameterAt row index Subdivision.Endpoint.last mix =
      reference.suffixParameterAt row next Subdivision.Endpoint.first mix := by
  let edges := lowerSuffixEdges lower suffix
  let edge := edges.get index.rev
  let later := edges.get next.rev
  let native := (radial.perimeter.rows.get (bottomRightIndex row)).2.val.program
  let inverse := reference.inverse.val
  let first := Subdivision.Endpoint.first
  let last := Subdivision.Endpoint.last
  let fixed : Subdivision.ParameterEdge := ⟨last, last⟩
  let unit : Subdivision.ParameterEdge := ⟨first, last⟩
  let chord (pair : Canonical × Canonical) (clock : Subdivision.Endpoint) :=
    Affine.line pair.2 (pair.1 - pair.2) (unit.interpolate clock.parameter clock.inside).parameter * inverse
  have nativeRead := congrArg (fun clock : Subdivision.Endpoint => native clock.parameter)
    ((fixed.interpolate_one last.inside).trans (fixed.interpolate_zero first.inside).symm)
  have finishPoint : chord edge last = edge.1 * inverse :=
    congrArg (fun point : Canonical => point * inverse)
      ((congrArg (Affine.line edge.2 (edge.1 - edge.2))
        (congrArg Subdivision.Endpoint.parameter (unit.interpolate_one last.inside))).trans
        (Affine.line_one edge.2 edge.1))
  have startPoint : chord later first = later.2 * inverse :=
    congrArg (fun point : Canonical => point * inverse)
      ((congrArg (Affine.line later.2 (later.1 - later.2))
        (congrArg Subdivision.Endpoint.parameter (unit.interpolate_zero first.inside))).trans
        (Affine.line_zero later.2 (later.1 - later.2)))
  have common := congrArg (fun point : Canonical => point * inverse)
    (lower.toEnd_reversed_adjacent suffix index next following)
  exact congrArg₂ (fun native circuit => Affine.line native (circuit - native) mix.parameter)
    nativeRead (finishPoint.trans (common.trans startPoint.symm))

/-- The same retained bottom-right chart pays its original nonzero floor along every reversed suffix occurrence. -/
public theorem suffixParameter_bounds (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (ordinal : Fin (lowerSuffixEdges lower suffix).length)
    (time mix : Subdivision.Endpoint) :
    radial.reflection.floor ≤ normSq (reference.suffixParameterAt row ordinal time mix) ∧
      normSq (reference.suffixParameterAt row ordinal time mix) ≤ radial.budget.upper := by
  let index := bottomRightIndex row
  let physical := radial.perimeter.rows.get index
  let nativeClock : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.last, Subdivision.Endpoint.last⟩
  let active : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  let width := 2 ^ saved.meshes.refined.depth
  let source := ReciprocalReflection.sourceAt index
  let coordinate := saved.sources.coordinate width rfl source
  let edge := (lowerSuffixEdges lower suffix).get ordinal.rev
  have below := bottomIndex_lt row (Fin.last (bottomRightIndex row).val)
  have bounds := physical.target_native_reversed_lower_clock_bounds width rfl coordinate.1 coordinate.2
    (saved.sources.sourceIndex_coordinate width rfl source).symm
    (saved.sources.coordinate_bottom_of_lt width rfl source below)
    prepared.components.loop lower suffix ordinal edge rfl reference.inverse.val reference.inverse.property
    (edge.1 - edge.2) rfl nativeClock active time mix
  exact ⟨bounds.1, bounds.2.trans_eq radial.budget.upper_eq.symm⟩

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
