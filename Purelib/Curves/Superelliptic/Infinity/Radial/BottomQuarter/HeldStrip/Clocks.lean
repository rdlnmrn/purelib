module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Shared
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Order

/-! # Common clock preparation for the held-reference bottom strip -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial.HeldSuffixReference

open Purelib
open Purelib.Data
open Purelib.Approximation.Rational.Geometric
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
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
  {payments : SourcePayments saved initial requested} {radial : Radial payments}
  {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
  {suffix : Prepared.SourceOutputs.ToEnd lower}

/-- The same finite comparison search on a retained physical row and directed reference edge. -/
@[expose] public def RowClocks (reference : radial.HeldSuffixReference lower suffix)
    (index : Fin saved.sources.keys.length) (start : Nat) : Type :=
  Search.Selection (radial.reflection.comparisonClockCoefficient (ReciprocalReflection.sourceAt index)
    (radial.scales.get index).val reference.edge.val.2 reference.edge.val.1) start radial.budget.bound

/-- Select each actual bottom row's search once before taking their common maximum. -/
public def prepareRowClocks (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (start : Nat) :
    DependentVector (fun index : Fin ((bottomRightIndex row).val + 1) =>
      reference.RowClocks (bottomIndex row index) start) :=
  DependentVector.ofFn (fun index =>
    let native := bottomIndex row index
    let scale := radial.scales.get native
    radial.reflection.prepareComparisonClocks (ReciprocalReflection.sourceAt native)
      scale.val scale.property reference.edge.val.2 reference.edge.val.1 radial.budget start)

/-- A common depth bounds every selected search and the existing radial grid's depth. -/
public def commonDepth (reference : radial.HeldSuffixReference lower suffix) (row : saved.sources.BottomRightRow)
    {start : Nat} (clocks : DependentVector (fun index : Fin ((bottomRightIndex row).val + 1) =>
      reference.RowClocks (bottomIndex row index) start)) :
    {depth : Nat // radial.perimeter.depth ≤ depth ∧ ∀ index, (clocks.get index).stage ≤ depth} :=
  let maximum := clocks.maximum (fun _ selection => selection.stage)
  ⟨max radial.perimeter.depth maximum, Purelib.Data.Nat.Order.le_max_left _ _, fun index =>
    (DependentVector.get_le_maximum (fun _ selection => selection.stage) clocks index).trans
      (Purelib.Data.Nat.Order.le_max_right _ _)⟩

/-- The common depth pays the exact held-clock cells of this original row. -/
public theorem cellSmall (reference : radial.HeldSuffixReference lower suffix)
    (index : Fin saved.sources.keys.length) {start depth : Nat} (clocks : reference.RowClocks index start)
    (later : clocks.stage ≤ depth) : FibreGrid.CellSmall radial.budget depth (reference.parameterAt index) := by
  let row := radial.perimeter.rows.get index
  let scale := radial.scales.get index
  let edge := reference.edge.val
  let inverse := reference.inverse.val
  let delta := reference.delta.val
  let native : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  let held : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.first⟩
  have circuitBound {time : Data.Rat.Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
      normSq (Affine.line edge.2 (edge.1 - edge.2) time) ≤ 1 :=
    Eq.mpr (congrArg (fun chord : Canonical × Canonical =>
      normSq (Affine.line chord.2 (chord.1 - chord.2) time) ≤ 1) reference.edge.property)
      (lower.toEnd_reversed_chord_norm_le suffix reference.index.val inside)
  exact row.comparisonParameterWithClocks_cell_small scale.val scale.property edge.2 edge.1 inverse delta
    reference.inverse.property reference.delta.property circuitBound native held clocks depth later

/-- The directed moves on the existing right boundary use the same held-clock column and original payment. -/
public def prepareFinishMoves (reference : radial.HeldSuffixReference lower suffix)
    (index : Fin saved.sources.keys.length) {start depth : Nat} (clocks : reference.RowClocks index start)
    (later : clocks.stage ≤ depth) (word : ClockWord depth) (parts : FibreGrid.ClockEdges depth)
    (column : radial.HeldSuffixFinishColumn index reference.edge.val reference.inverse.val reference.delta.val word) :
    FibreGrid.ColumnMoves word parts (reference.parameterAt index Subdivision.Endpoint.last) column.val :=
  FibreGrid.prepareColumnMovesOfCell word parts (reference.parameterAt index) (reference.cellSmall index clocks later)
    word.last Subdivision.Endpoint.last word.get_last column.val

/-- Read the actual directed moves on the stationary first comparison column. -/
public def prepareInitialMoves (reference : radial.HeldSuffixReference lower suffix)
    {start depth : Nat} (clocks : reference.RowClocks ⟨0, saved.sources.keys_positive⟩ start)
    (later : clocks.stage ≤ depth) (word : ClockWord depth) (parts : FibreGrid.ClockEdges depth) :
    FibreGrid.ColumnMoves word parts (reference.parameterAt ⟨0, saved.sources.keys_positive⟩ Subdivision.Endpoint.first)
      (reference.initialColumn word).val :=
  FibreGrid.prepareColumnMovesOfCell word parts (reference.parameterAt ⟨0, saved.sources.keys_positive⟩)
    (reference.cellSmall ⟨0, saved.sources.keys_positive⟩ clocks later)
    word.first Subdivision.Endpoint.first word.get_first (reference.initialColumn word).val

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
