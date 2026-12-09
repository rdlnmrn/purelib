module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Rows

/-! # The actual finite comparison strip along the saved bottom prefix -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial.HeldSuffixReference

open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Gaussian.UnitCircle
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

/-- An original held strip row's first column and its same two directed move words. -/
@[expose] public def StartBoundary (reference : radial.HeldSuffixReference lower suffix)
    (index : Fin saved.sources.keys.length) {depth : Nat} (word : ClockWord depth)
    (parts : FibreGrid.ClockEdges depth) : Type _ :=
  (column : reference.StartColumn index word) ×
    FibreGrid.ColumnMoves word parts (reference.parameterAt index Subdivision.Endpoint.first) column.val

/-- An original held strip row's last column and its same two directed move words. -/
@[expose] public def FinishBoundary (reference : radial.HeldSuffixReference lower suffix)
    (index : Fin saved.sources.keys.length) {depth : Nat} (word : ClockWord depth)
    (parts : FibreGrid.ClockEdges depth) : Type _ :=
  (column : radial.HeldSuffixFinishColumn index reference.edge.val reference.inverse.val reference.delta.val word) ×
    FibreGrid.ColumnMoves word parts (reference.parameterAt index Subdivision.Endpoint.last) column.val

/-- Read the retained search stage of one held strip row clock selection. -/
@[expose] public def RowClocks.clockStage {reference : radial.HeldSuffixReference lower suffix}
    {index : Fin saved.sources.keys.length} {searchStart : Nat}
    (clock : reference.RowClocks index searchStart) : Nat :=
  clock.stage

/-- Read the start column from a held strip start boundary. -/
@[expose] public def StartBoundary.column {reference : radial.HeldSuffixReference lower suffix}
    {index : Fin saved.sources.keys.length} {depth : Nat} {word : ClockWord depth}
    {parts : FibreGrid.ClockEdges depth}
    (boundary : reference.StartBoundary index word parts) : reference.StartColumn index word :=
  boundary.1

/-- Read the directed move words from a held strip start boundary. -/
@[expose] public def StartBoundary.moves {reference : radial.HeldSuffixReference lower suffix}
    {index : Fin saved.sources.keys.length} {depth : Nat} {word : ClockWord depth}
    {parts : FibreGrid.ClockEdges depth}
    (boundary : reference.StartBoundary index word parts) :
    FibreGrid.ColumnMoves word parts (reference.parameterAt index Subdivision.Endpoint.first) boundary.column.val :=
  boundary.2

/-- Read the finish column from a held strip finish boundary. -/
@[expose] public def FinishBoundary.column {reference : radial.HeldSuffixReference lower suffix}
    {index : Fin saved.sources.keys.length} {depth : Nat} {word : ClockWord depth}
    {parts : FibreGrid.ClockEdges depth}
    (boundary : reference.FinishBoundary index word parts) :
    radial.HeldSuffixFinishColumn index reference.edge.val reference.inverse.val reference.delta.val word :=
  boundary.1

/-- Read the directed move words from a held strip finish boundary. -/
@[expose] public def FinishBoundary.moves {reference : radial.HeldSuffixReference lower suffix}
    {index : Fin saved.sources.keys.length} {depth : Nat} {word : ClockWord depth}
    {parts : FibreGrid.ClockEdges depth}
    (boundary : reference.FinishBoundary index word parts) :
    FibreGrid.ColumnMoves word parts (reference.parameterAt index Subdivision.Endpoint.last) boundary.column.val :=
  boundary.2

section

attribute [local irreducible] StartBoundary FinishBoundary RowClocks RowClocks.clockStage
  StartBoundary.column StartBoundary.moves FinishBoundary.column FinishBoundary.moves
  PreparedRow ClockWord FibreGrid.ClockEdges FibreGrid.ColumnMoves
  bottomRightIndex bottomIndex StartColumn HeldSuffixFinishColumn DependentVector.get

set_option genInjectivity false in
/-- The complete prepared bottom strip with a common depth and its retained comparison rows.

The actual native prefix specifies the bounded row order. Every finish
boundary is prepared once and supplies the following row's left boundary
by exact retagging. The retained comparison grids use those complete
columns and both supplied directed move words.
-/
public structure Strip (reference : radial.HeldSuffixReference lower suffix) (row : saved.sources.BottomRightRow)
    (searchStart : Nat) where
  /-- The per-row clock searches along the native bottom prefix. -/
  clocks : DependentVector (fun index : Fin ((bottomRightIndex row).val + 1) =>
    reference.RowClocks (bottomIndex row index) searchStart)
  /-- The common clock depth dominating the perimeter depth and every row search stage. -/
  depth : {value : Nat // radial.perimeter.depth ≤ value ∧ ∀ index, (clocks.get index).clockStage ≤ value}
  /-- The shared dyadic clock word at the retained common depth. -/
  word : ClockWord depth.val
  /-- The dyadic clock-edge partition matching the shared clock word. -/
  parts : FibreGrid.ClockEdges depth.val
  /-- The prepared right-boundary columns and moves along the bottom prefix. -/
  finishes : DependentVector (fun index : Fin ((bottomRightIndex row).val + 1) =>
    reference.FinishBoundary (bottomIndex row index) word parts)
  /-- The prepared left-boundary columns and moves along the bottom prefix. -/
  starts : DependentVector (fun index : Fin ((bottomRightIndex row).val + 1) =>
    reference.StartBoundary (bottomIndex row index) word parts)
  /-- The prepared comparison rows joining each start and finish boundary. -/
  rows : DependentVector fun index : Fin ((bottomRightIndex row).val + 1) =>
    let left := starts.get index
    let right := finishes.get index
    reference.PreparedRow (bottomIndex row index) word parts left.column right.column left.moves right.moves

end

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
