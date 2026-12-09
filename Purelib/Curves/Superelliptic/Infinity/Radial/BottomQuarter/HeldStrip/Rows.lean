module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Clocks

/-! # Actual paid clocked rows of the held-reference bottom strip -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial.HeldSuffixReference

open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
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
  {payments : SourcePayments saved initial requested} {radial : Radial payments}
  {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
  {suffix : Prepared.SourceOutputs.ToEnd lower}

/-- Retag exactly the previous row's right moves at the next original left column. -/
public def adjacentMoves (reference : radial.HeldSuffixReference lower suffix)
    (index : Fin saved.sources.keys.length) {depth : Nat} (word : ClockWord depth) (parts : FibreGrid.ClockEdges depth)
    (column : radial.HeldSuffixFinishColumn index reference.edge.val reference.inverse.val reference.delta.val word)
    (moves : FibreGrid.ColumnMoves word parts (reference.parameterAt index Subdivision.Endpoint.last) column.val) :
    let next := cyclicSuccessor saved.sources.keys_positive index
    {value : FibreGrid.ColumnMoves word parts (reference.parameterAt next Subdivision.Endpoint.first)
        (reference.adjacentColumn index word column).val //
      ∀ position, (value.get position).1.matching = (moves.get position).1.matching ∧
        (value.get position).2.matching = (moves.get position).2.matching} := by
  let edge := reference.edge.val
  let inverse := reference.inverse.val
  let delta := reference.delta.val
  let native : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  let held : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.first⟩
  dsimp only [adjacentColumn, adjacentValue]
  exact radial.perimeter.clockedAdjacentColumnMoves index edge inverse delta native native held held
    ⟨rfl, rfl⟩ rfl column.val word parts moves

/-- One actual row grid, its comparison moves and the readbacks of the two supplied boundary move words. -/
@[expose] public def PreparedRow (reference : radial.HeldSuffixReference lower suffix)
    (index : Fin saved.sources.keys.length) {depth : Nat} (word : ClockWord depth) (parts : FibreGrid.ClockEdges depth)
    (left : reference.StartColumn index word)
    (right : radial.HeldSuffixFinishColumn index reference.edge.val reference.inverse.val reference.delta.val word)
    (first : FibreGrid.ColumnMoves word parts (reference.parameterAt index Subdivision.Endpoint.first) left.val)
    (last : FibreGrid.ColumnMoves word parts (reference.parameterAt index Subdivision.Endpoint.last) right.val) :
    Type _ :=
  (grid : {value : FibreGrid radial.budget depth (reference.parameterAt index) left.val right.val //
    value.word = word}) ×
  {moves : FibreGrid.Moves grid.val //
    (∀ label, (moves.column moves.original.word.first).forward label =
      (FibreGrid.ColumnMoves.matching word parts first).forward label) ∧
    (∀ label, (moves.column moves.original.word.last).forward label =
      (FibreGrid.ColumnMoves.matching word parts last).forward label)}

/-- Prepare an original bottom row using the same supplied left and right columns and both directed move words. -/
public def prepareRow (reference : radial.HeldSuffixReference lower suffix)
    (index : Fin saved.sources.keys.length)
    (below : index.val < (2 ^ saved.meshes.refined.depth) * saved.framed.bank.grid.xIntervals.length)
    {start depth : Nat} (clocks : reference.RowClocks index start) (later : clocks.stage ≤ depth)
    (word : ClockWord depth) (parts : FibreGrid.ClockEdges depth) (left : reference.StartColumn index word)
    (right : radial.HeldSuffixFinishColumn index reference.edge.val reference.inverse.val reference.delta.val word)
    (first : FibreGrid.ColumnMoves word parts (reference.parameterAt index Subdivision.Endpoint.first) left.val)
    (last : FibreGrid.ColumnMoves word parts (reference.parameterAt index Subdivision.Endpoint.last) right.val) :
    reference.PreparedRow index word parts left right first last := by
  let record := radial.perimeter.rows.get index
  let coordinate := saved.sources.coordinate (2 ^ saved.meshes.refined.depth) rfl (ReciprocalReflection.sourceAt index)
  let width := 2 ^ saved.meshes.refined.depth
  let edge := reference.edge.val
  let inverse := reference.inverse.val
  let delta := reference.delta.val
  let native : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  let held : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.first⟩
  let grid := record.prepareClockedBottomComparisonGrid width rfl coordinate.1 coordinate.2
    (saved.sources.sourceIndex_coordinate width rfl (ReciprocalReflection.sourceAt index)).symm
    (saved.sources.coordinate_bottom_of_lt width rfl (ReciprocalReflection.sourceAt index) below)
    prepared.components.loop lower suffix reference.index.val edge reference.edge.property
    inverse reference.inverse.property delta reference.delta.property native held word left.val right.val
  let scale := radial.scales.get index
  let moves := record.prepareClockedBottomComparisonMoves scale.val scale.property prepared.components.loop lower
    suffix reference.index.val edge reference.edge.property inverse reference.inverse.property
    delta reference.delta.property
    native held clocks later word left.val right.val grid.val grid.property parts first last
  exact ⟨grid, moves⟩

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
