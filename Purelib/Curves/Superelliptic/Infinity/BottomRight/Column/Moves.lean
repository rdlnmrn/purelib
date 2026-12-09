module

public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Column.Fibres
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
import Purelib.Curves.Superelliptic.Infinity.Radial
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters.Homotopy
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Intervals
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Geometry.Gaussian.UnitCircle.Quarter
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Polygon.Chain.Edges
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Nat.Positive
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Directed moves of the retained bottom-right comparison column

Each move uses the supplied column's actual endpoint fibres, original
edge, cell bound and word.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Geometry.Rational
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Approximation.Rational.Geometric
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open SourceOccurrences (ReciprocalReflection)
open SourceOccurrences.ReciprocalChordSampling (HomotopyPayment)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

namespace SourcePayments.Radial

namespace BottomRightFirstClockedColumn

namespace AtSource

set_option cleanup.letToHave false in
/-- Pay both directed moves of the retained first clocked column.

The selected reversed suffix edge, its saved coefficient search and the
original word determine the cell bound at the first spatial clock. The
move vector reads the supplied column's whole fibres on that exact word.
-/
public def prepareMoves {payments : SourcePayments saved initial requested}
    {radial : Radial payments}
    {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
    {cache : Prepared.SourceOutputs.ToEnd lower} {comparisonStart : Nat}
    {width : {value : Nat // value = 2 ^ saved.meshes.refined.depth}} {row : saved.sources.BottomRightRow}
    (firstColumn : AtSource radial lower cache comparisonStart width row) :
    let depth := firstColumn.depth.val
    let word := firstColumn.word
    let column := firstColumn.fibres.2.2.val
    (parts : HomotopyPayment.FibreGrid.ClockEdges depth) ×
      HomotopyPayment.FibreGrid.ColumnMoves word parts _ column := by
  let key := Fin.cast saved.sources.positions_length (row.source width.val width.property)
  let rows := radial.perimeter.rows.get key
  let scale := radial.scales.get key
  let edgeWord := firstColumn.edgeWord
  let edgeIndex := firstColumn.edgeIndex.val
  let edge := firstColumn.edge
  let inverse := firstColumn.inverse
  let delta := firstColumn.delta
  let clocks := firstColumn.clocks
  let depth := firstColumn.depth
  let word := firstColumn.word
  let column := firstColumn.fibres.2.2.val
  let actual := prepared.components.loop
  let originalEdges := Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
    cache.chain.liftParameterVertices
  have wordRead : edgeWord.val = originalEdges := edgeWord.property
  have countRead := congrArg List.length wordRead
  let originalIndex := Fin.cast countRead edgeIndex
  have reversedOrdinal : edgeIndex.rev.val = originalIndex.rev.val := by
    change edgeWord.val.length - (edgeIndex.val + 1) = originalEdges.length - (edgeIndex.val + 1)
    exact congrArg (fun count : Nat => count - (edgeIndex.val + 1)) countRead
  have edgeRead : edge.val = originalEdges.get originalIndex.rev :=
    edge.property.trans (getElem_congr wordRead reversedOrdinal edgeIndex.rev.isLt)
  let zero : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
  have firstSource : ReciprocalReflection.sourceAt zero = saved.occurrences.firstSource := Fin.ext rfl
  have inverseRead : inverse.val = radial.reflection.base⁻¹ :=
    inverse.property.trans ((radial.first.get zero).point_eq.trans
      ((congrArg (fun source => ((saved.occurrences.get source).point 0)⁻¹) firstSource).trans
        (congrArg (fun point : Canonical => point⁻¹) radial.reflection.base_eq).symm))
  have circuitBound {time : Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
      normSq (Affine.line edge.val.2 (edge.val.1 - edge.val.2) time) ≤ 1 :=
    Eq.mpr (congrArg (fun chord : Canonical × Canonical =>
      normSq (Affine.line chord.2 (chord.1 - chord.2) time) ≤ 1) edgeRead)
      (lower.toEnd_reversed_chord_norm_le cache originalIndex inside)
  let nativeClock : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  let circuitClock : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.first⟩
  let parameterAt := rows.comparisonParameterWithClocks edge.val.2 inverse.val delta.val nativeClock circuitClock
  have small := rows.comparisonParameterWithClocks_cell_small scale.val scale.property edge.val.2 edge.val.1
    inverse.val delta.val inverseRead delta.property circuitBound nativeClock circuitClock clocks depth.val
    depth.property.2
  let parts : HomotopyPayment.FibreGrid.ClockEdges depth.val :=
    ⟨Subdivision.dyadicEdges depth.val Subdivision.Endpoint.first Subdivision.Endpoint.last, rfl⟩
  exact ⟨parts, HomotopyPayment.FibreGrid.prepareColumnMovesOfCell word parts parameterAt small
    word.first Subdivision.Endpoint.first word.get_first column⟩

end AtSource

end BottomRightFirstClockedColumn

end SourcePayments.Radial

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
