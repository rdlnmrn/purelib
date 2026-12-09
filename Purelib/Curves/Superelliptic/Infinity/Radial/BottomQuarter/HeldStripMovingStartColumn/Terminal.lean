module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStartParameter.Suffix
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation
import Purelib.Geometry.Rational.Affine
import Purelib.Tactic.Ring

/-! # The canonical terminal fibre and column of an original moving reference edge -/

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

/-- The lower side reads the complete native bottom-right value at its original finishing clock. -/
public theorem suffixParameter_native (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (ordinal : Fin (lowerSuffixEdges lower suffix).length)
    (time : Subdivision.Endpoint) :
    reference.suffixParameterAt row ordinal time Subdivision.Endpoint.first =
      (radial.perimeter.rows.get (bottomRightIndex row)).2.val.program 1 := by
  let edge := (lowerSuffixEdges lower suffix).get ordinal.rev
  let actual := radial.perimeter.rows.get (bottomRightIndex row)
  let native : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.last, Subdivision.Endpoint.last⟩
  let unit : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  have atLast : (native.interpolate time.parameter time.inside).parameter = 1 :=
    (native.interpolate_parameter time.parameter time.inside).trans (by
      change (1 - time.parameter) * 1 + time.parameter * 1 = 1
      ring1)
  exact (actual.comparisonParameterWithClocks_zero edge.2 reference.inverse.val (edge.1 - edge.2)
    native unit time).trans (congrArg actual.2.val.program atLast)

/-- The original upper row reads the same forward suffix chord at the complementary clock. -/
public theorem suffixParameter_reference (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (ordinal : Fin (lowerSuffixEdges lower suffix).length)
    (time : Subdivision.Endpoint) :
    let edge := (lowerSuffixEdges lower suffix).get ordinal.rev
    reference.suffixParameterAt row ordinal time Subdivision.Endpoint.last =
      Affine.line edge.1 (edge.2 - edge.1) (1 - time.parameter) * reference.inverse.val := by
  let savedEdge := (lowerSuffixEdges lower suffix).get ordinal.rev
  let actual := radial.perimeter.rows.get (bottomRightIndex row)
  let native : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.last, Subdivision.Endpoint.last⟩
  let unit : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  have read : (unit.interpolate time.parameter time.inside).parameter = time.parameter :=
    (unit.interpolate_parameter time.parameter time.inside).trans (by
      change (1 - time.parameter) * 0 + time.parameter * 1 = time.parameter
      ring1)
  have original := actual.clockedSuffix_circuit_forward prepared.components.loop lower suffix ordinal
    reference.inverse.val (savedEdge.1 - savedEdge.2) rfl native unit time
  exact original.trans (congrArg (fun clock =>
    Affine.line savedEdge.1 (savedEdge.2 - savedEdge.1) (1 - clock) * reference.inverse.val) read)

/-- The canonical terminating reference fibre is prepared at the original forward source vertex. -/
public theorem suffixParameter_reference_end (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (ordinal : Fin (lowerSuffixEdges lower suffix).length) :
    let edge := (lowerSuffixEdges lower suffix).get ordinal.rev
    reference.suffixParameterAt row ordinal Subdivision.Endpoint.last Subdivision.Endpoint.last =
      edge.1 * reference.inverse.val :=
  (reference.suffixParameter_reference row ordinal Subdivision.Endpoint.last).trans
    (congrArg (fun point : Canonical => point * reference.inverse.val) (Affine.line_zero _ _))

/-- Prepare the original terminal column using the supplied complete reference fibre.

The native endpoint remains the original paid bottom-right fibre. Both
complete inputs are reused, and only the interior entries of the same
column are prepared by the existing chart-bound producer.
-/
public def prepareSuffixColumnWithTerminal (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (ordinal : Fin (lowerSuffixEdges lower suffix).length)
    {depth : Nat} (word : ClockWord depth)
    (terminal : PointFibre radial.budget
      (reference.suffixParameterAt row ordinal Subdivision.Endpoint.last Subdivision.Endpoint.last)) :
    let parameter := reference.suffixParameterAt row ordinal Subdivision.Endpoint.last
    {value : Column radial.budget depth parameter //
      HEq (value word word.first) (radial.perimeter.rows.get (bottomRightIndex row)).targetLastFibre ∧
      HEq (value word word.last) terminal} := by
  let last := Subdivision.Endpoint.last
  let parameter := reference.suffixParameterAt row ordinal last
  let bounds := reference.suffixParameter_bounds row ordinal last
  let physical := (radial.perimeter.rows.get (bottomRightIndex row)).targetLastFibre
  let initial := Eq.rec (motive := fun point _ => PointFibre radial.budget point) physical
    (reference.suffixParameter_native row ordinal last).symm
  let prepared := Column.prepareWithEnds radial.budget parameter word initial terminal bounds
  let column := Column.ofValues word prepared.val
  have initialRead : HEq initial physical :=
    eqRec_heq (φ := PointFibre radial.budget) (reference.suffixParameter_native row ordinal last).symm physical
  have nativeRead : HEq (column word word.first) physical :=
    (Column.ofValues_data word prepared.val word.first).trans (prepared.property.1.trans initialRead)
  have terminalRead : HEq (column word word.last) terminal :=
    (Column.ofValues_data word prepared.val word.last).trans prepared.property.2
  exact ⟨column, nativeRead, terminalRead⟩

/-- Prepare the complete canonical terminal reference fibre once and keep the original native endpoint.

The directed suffix occurrence supplies the actual right parameter. The
existing column producer retains both complete endpoint fibres. Its
other entries use the same original comparison chart and bounds.
-/
public def prepareSuffixLastColumn (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (ordinal : Fin (lowerSuffixEdges lower suffix).length)
    {depth : Nat} (word : ClockWord depth) :
    let parameter := reference.suffixParameterAt row ordinal Subdivision.Endpoint.last
    (terminal : PointFibre radial.budget (parameter Subdivision.Endpoint.last)) ×
      {value : Column radial.budget depth parameter //
        HEq (value word word.first) (radial.perimeter.rows.get (bottomRightIndex row)).targetLastFibre ∧
        HEq (value word word.last) terminal} :=
  let last := Subdivision.Endpoint.last
  let parameter := reference.suffixParameterAt row ordinal last last
  let bounds := reference.suffixParameter_bounds row ordinal last last
  let terminal := PointFibre.prepare radial.budget parameter bounds.1 bounds.2
  ⟨terminal, reference.prepareSuffixColumnWithTerminal row ordinal word terminal⟩

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
