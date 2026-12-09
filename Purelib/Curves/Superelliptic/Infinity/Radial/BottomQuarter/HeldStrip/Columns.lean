module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldColumn
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Affine.Segment

/-! # Shared columns of the original bottom prefix with its reference clock held -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Geometry.Rational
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
  {payments : SourcePayments saved initial requested}

/-- The final native index of the actual bottom prefix. -/
@[expose] public def bottomRightIndex (row : saved.sources.BottomRightRow) : Fin saved.sources.keys.length :=
  Fin.cast saved.sources.positions_length (row.source (2 ^ saved.meshes.refined.depth) rfl)

/-- Read a bounded position of the actual bottom prefix in original native order. -/
@[expose] public def bottomIndex (row : saved.sources.BottomRightRow)
    (index : Fin ((bottomRightIndex row).val + 1)) : Fin saved.sources.keys.length :=
  Fin.castLE (Nat.succ_le_of_lt (bottomRightIndex row).isLt) index

/-- Each actual native index of the bottom prefix reads an original bottom row. -/
public theorem bottomIndex_lt (row : saved.sources.BottomRightRow)
    (index : Fin ((bottomRightIndex row).val + 1)) :
    (bottomIndex row index).val < (2 ^ saved.meshes.refined.depth) * saved.framed.bank.grid.xIntervals.length :=
  index.isLt.trans_eq (row.source_prefix_last (2 ^ saved.meshes.refined.depth) rfl)

/-- Consecutive positions of the bottom prefix use the original native cyclic successor. -/
public theorem bottomIndex_successor (row : saved.sources.BottomRightRow)
    (index next : Fin ((bottomRightIndex row).val + 1)) (following : next.val = index.val + 1) :
    cyclicSuccessor saved.sources.keys_positive (bottomIndex row index) = bottomIndex row next := by
  have later : (bottomIndex row index).val + 1 < saved.sources.keys.length :=
    following ▸ (bottomIndex row next).isLt
  exact Fin.ext ((congrArg Fin.val
    (Purelib.Data.Fin.Cyclic.Successor.cyclicSuccessor_of_lt saved.sources.keys_positive
      (bottomIndex row index) later)).trans following.symm)

/-- The actual uncopied directed edge positions of the supplied lower-to-terminal suffix. -/
@[expose] public def lowerSuffixEdges
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (suffix : Prepared.SourceOutputs.ToEnd lower) : List (Canonical × Canonical) :=
  Polygon.Chain.edges
    (prepared.components.loop.frames.chain.val.sourceVertices.get
      (prepared.components.loop.frames.chainIndex lower.occurrence)).value
    suffix.chain.liftParameterVertices

set_option genInjectivity false in
/-- Retain the first original reversed suffix edge and the original radial inverse once before the bottom rows.

The edge's bounded ordinal, both scalar values, and the chord direction
keep their exact defining readbacks. This cache keeps the same source
output and suffix as indices for every held-clock comparison.
-/
public structure HeldSuffixReference (radial : Radial payments)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (suffix : Prepared.SourceOutputs.ToEnd lower) where
  /-- The zero ordinal indexing the first reversed edge of the lower suffix. -/
  index : {value : Fin (lowerSuffixEdges lower suffix).length // value.val = 0}
  /-- The first reversed suffix edge read at the retained zero ordinal. -/
  edge : {value : Canonical × Canonical // value = (lowerSuffixEdges lower suffix).get index.val.rev}
  /-- The cached reciprocal base anchor equal to the reflected base inverse. -/
  inverse : {value : Canonical // value = radial.reflection.base⁻¹}
  /-- The affine direction vector of the retained first reversed suffix edge. -/
  delta : {value : Canonical // value = edge.val.1 - edge.val.2}

/-- Cache the original first reversed suffix edge and the saved radial seed's inverse anchor. -/
public def prepareHeldSuffixReference (radial : Radial payments)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (suffix : Prepared.SourceOutputs.ToEnd lower) : radial.HeldSuffixReference lower suffix := by
  let edges := lowerSuffixEdges lower suffix
  let index : Fin edges.length := ⟨0, lower.toEnd_lower_edges_positive suffix⟩
  let edge := edges.get index.rev
  let zero : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
  let inverse := (radial.first.get zero).point
  have first : ReciprocalReflection.sourceAt zero = saved.occurrences.firstSource := Fin.ext rfl
  have read : inverse = radial.reflection.base⁻¹ :=
    (radial.first.get zero).point_eq.trans
      ((congrArg (fun source => ((saved.occurrences.get source).point 0)⁻¹) first).trans
        (congrArg (fun value : Canonical => value⁻¹) radial.reflection.base_eq).symm)
  exact ⟨⟨index, rfl⟩, ⟨edge, rfl⟩, ⟨inverse, read⟩, ⟨edge.1 - edge.2, rfl⟩⟩

variable {radial : Radial payments}
  {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
  {suffix : Prepared.SourceOutputs.ToEnd lower}

namespace HeldSuffixReference

/-- Evaluate the actual two-clock comparison at the original native row with the reference clock held. -/
@[expose] public def parameterAt (reference : radial.HeldSuffixReference lower suffix)
    (index : Fin saved.sources.keys.length) : Subdivision.Endpoint → Subdivision.Endpoint → Canonical :=
  radial.heldSuffixParameter index reference.edge.val reference.inverse.val reference.delta.val

/-- The held comparison's lower row is the actual original reflected target programme at its native clock. -/
public theorem parameterAt_native (reference : radial.HeldSuffixReference lower suffix)
    (index : Fin saved.sources.keys.length) (time : Subdivision.Endpoint) :
    reference.parameterAt index time Subdivision.Endpoint.first = (radial.perimeter.rows.get index).2.val.program
      time.parameter := by
  let rows := radial.perimeter.rows.get index
  let native : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  let held : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.first⟩
  have clock : (native.interpolate time.parameter time.inside).parameter = time.parameter :=
    (native.interpolate_parameter time.parameter time.inside).trans (by
      change (1 - time.parameter) * 0 + time.parameter * 1 = time.parameter
      ring1)
  exact (rows.comparisonParameterWithClocks_zero reference.edge.val.2 reference.inverse.val reference.delta.val
    native held time).trans (congrArg rows.2.val.program clock)

/-- The held comparison's upper row stays at the original reference anchor. -/
public theorem parameterAt_anchor (reference : radial.HeldSuffixReference lower suffix)
    (index : Fin saved.sources.keys.length) (time : Subdivision.Endpoint) :
    reference.parameterAt index time Subdivision.Endpoint.last = radial.reflection.base⁻¹ := by
  let rows := radial.perimeter.rows.get index
  let native : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  let held : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.first⟩
  let edge := reference.edge.val
  let inverse := reference.inverse.val
  let delta := reference.delta.val
  have clock : (held.interpolate time.parameter time.inside).parameter = 0 :=
    (held.interpolate_parameter time.parameter time.inside).trans (by
      change (1 - time.parameter) * 0 + time.parameter * 0 = 0
      ring1)
  have starts : edge.2 = 1 := (congrArg Prod.snd reference.edge.property).trans
    (lower.toEnd_reversed_first_parameter suffix reference.index.val reference.index.property)
  have finish := rows.comparisonParameterWithClocks_one edge.2 inverse delta native held time
  exact finish.trans ((congrArg (fun value => Affine.line edge.2 delta value * inverse) clock).trans
    ((congrArg (· * inverse) ((Affine.line_zero _ _).trans starts)).trans
      ((Purelib.Data.Gaussian.Basic.one_mul inverse).trans reference.inverse.property)))

/-- The initial comparison is stationary on the actual first reflected row. -/
public theorem parameterAt_origin (reference : radial.HeldSuffixReference lower suffix)
    (mix : Subdivision.Endpoint) :
    reference.parameterAt ⟨0, saved.sources.keys_positive⟩ Subdivision.Endpoint.first mix =
      (radial.perimeter.rows.get ⟨0, saved.sources.keys_positive⟩).2.val.program 0 := by
  let zero : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
  let time := Subdivision.Endpoint.first
  let row := radial.perimeter.rows.get zero
  let native : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  let held : Subdivision.ParameterEdge := ⟨time, time⟩
  have origin : ReciprocalReflection.sourceAt zero = saved.occurrences.firstSource := Fin.ext rfl
  have firstRead : row.2.val.program 0 = radial.reflection.base⁻¹ := row.targetFirst_anchor origin
  have nativeTime : (native.interpolate 0 time.inside).parameter = 0 :=
    (native.interpolate_parameter 0 time.inside).trans (by decide)
  have start := (reference.parameterAt_anchor zero time).trans firstRead.symm
  have upper : Affine.line reference.edge.val.2 reference.delta.val
      (held.interpolate 0 time.inside).parameter * reference.inverse.val = row.2.val.program 0 :=
    ((row.comparisonParameterWithClocks_one reference.edge.val.2 reference.inverse.val reference.delta.val
      native held time).symm).trans start
  change Affine.line (row.2.val.program (native.interpolate 0 time.inside).parameter)
    (Affine.line reference.edge.val.2 reference.delta.val (held.interpolate 0 time.inside).parameter *
      reference.inverse.val - row.2.val.program (native.interpolate 0 time.inside).parameter)
    mix.parameter = row.2.val.program 0
  rw [upper, nativeTime]
  exact Affine.Segment.line_self _ _

/-- Prepare the original constant first column from the actual first reflected fibre. -/
public def firstColumn (reference : radial.HeldSuffixReference lower suffix) {depth : Nat} :
    Column radial.budget depth
      (reference.parameterAt ⟨0, saved.sources.keys_positive⟩ Subdivision.Endpoint.first) :=
  Column.constant _ (radial.perimeter.rows.get ⟨0, saved.sources.keys_positive⟩).targetFirstFibre
    reference.parameterAt_origin

/-- Every original clock of the first column reads the complete first reflected fibre. -/
public theorem firstColumn_data (reference : radial.HeldSuffixReference lower suffix) {depth : Nat}
    (word : ClockWord depth) (mix : Fin word.val.length) :
    HEq (reference.firstColumn word mix)
      (radial.perimeter.rows.get ⟨0, saved.sources.keys_positive⟩).targetFirstFibre :=
  Column.constant_data _ _ reference.parameterAt_origin word mix

/-- Prepare each right column once in actual bottom-prefix order at the shared original clock word. -/
public def prepareFinishColumns (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) {depth : Nat} (word : ClockWord depth) :
    DependentVector (fun index : Fin ((bottomRightIndex row).val + 1) =>
      radial.HeldSuffixFinishColumn (bottomIndex row index) reference.edge.val reference.inverse.val
        reference.delta.val word) :=
  DependentVector.ofFn (fun index => radial.prepareHeldSuffixFinishColumnUsing (bottomIndex row index)
    (bottomIndex_lt row index) lower suffix reference.index.val reference.index.property
    reference.edge.val reference.edge.property reference.inverse.val reference.inverse.property
    reference.delta.val reference.delta.property word)

end HeldSuffixReference
end BoundaryGrid.SourcePayments.Radial
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
