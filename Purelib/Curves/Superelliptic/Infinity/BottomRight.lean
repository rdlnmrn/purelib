module

public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Column
import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
import Purelib.Curves.Superelliptic.Infinity.Radial
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters.Homotopy
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters.Homotopy.Circuit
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
import Purelib.Data.Nat.Order
import Purelib.Data.Nat.Positive
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# The retained first comparison column on the bottom-right source

The first reversed suffix edge and original endpoint fibres determine a
column with the held terminal clock. The result retains the independent
clock search and the word dominating both original stage requirements.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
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

/-- Retag one original column endpoint fibre along its exact scalar point equation. -/
@[inline] private def clockFibreAt {floor ceiling : Rational} {degree : Nat.Positive.RootDegree}
    (budget : ParameterBudget floor ceiling degree) {point originalPoint : Canonical}
    (same : point = originalPoint) (value : HomotopyPayment.PointFibre budget originalPoint) :
    {fibre : HomotopyPayment.PointFibre budget point // HEq fibre value} :=
  ⟨Eq.mpr (congrArg (HomotopyPayment.PointFibre budget) same) value, by cases same; rfl⟩

set_option cleanup.letToHave false in
/-- Prepare the clocked column at the selected source row and certified width. -/
private def prepareColumnAtSource {payments : SourcePayments saved initial requested}
    (radial : Radial payments)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (cache : Prepared.SourceOutputs.ToEnd lower) (comparisonStart : Nat)
    (selectedWidth : {value : Nat // value = 2 ^ saved.meshes.refined.depth})
    (row : saved.sources.BottomRightRow) :
    BottomRightFirstClockedColumn.AtSource radial lower cache comparisonStart selectedWidth row := by
  let width := selectedWidth.val
  have widthRead : width = 2 ^ saved.meshes.refined.depth := selectedWidth.property
  have positiveWidth : 0 < width := widthRead.symm ▸ Nat.two_pow_pos _
  let child : Fin width := ⟨width - 1, Nat.sub_lt positiveWidth (by decide : 0 < 1)⟩
  let source := row.source width widthRead
  let key : Fin saved.sources.keys.length := Fin.cast saved.sources.positions_length source
  have sourceRead : ReciprocalReflection.sourceAt key = saved.sources.sourceIndex width widthRead row.val child :=
    Fin.ext rfl
  let rows := radial.perimeter.rows.get key
  let zero : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
  have firstSource : ReciprocalReflection.sourceAt zero = saved.occurrences.firstSource := Fin.ext rfl
  let original := radial.first.get zero
  let retainedInverse : {value : Canonical // value = original.point} := ⟨original.point, rfl⟩
  let inverse := retainedInverse.val
  have inverseRead : inverse = radial.reflection.base⁻¹ :=
    original.point_eq.trans ((congrArg (fun source => ((saved.occurrences.get source).point 0)⁻¹)
      firstSource).trans (congrArg (fun point : Canonical => point⁻¹) radial.reflection.base_eq).symm)
  let edges := Polygon.Chain.edges
    (prepared.components.loop.frames.chain.val.sourceVertices.get
      (prepared.components.loop.frames.chainIndex lower.occurrence)).value cache.chain.liftParameterVertices
  let edgeWord : {value : List (Canonical × Canonical) // value = (Polygon.Chain.edges
      (prepared.components.loop.frames.chain.val.sourceVertices.get
        (prepared.components.loop.frames.chainIndex lower.occurrence)).value cache.chain.liftParameterVertices)} :=
    ⟨edges, rfl⟩
  let retainedIndex : {value : Fin edgeWord.val.length // value.val = 0} :=
    ⟨⟨0, lower.toEnd_lower_edges_positive cache⟩, rfl⟩
  let edgeIndex := retainedIndex.val
  let retainedEdge : {value : Canonical × Canonical // value = edgeWord.val.get edgeIndex.rev} :=
    ⟨edgeWord.val.get edgeIndex.rev, rfl⟩
  let edge := retainedEdge.val
  let originalIndex : Fin (Polygon.Chain.edges
      (prepared.components.loop.frames.chain.val.sourceVertices.get
        (prepared.components.loop.frames.chainIndex lower.occurrence)).value
      cache.chain.liftParameterVertices).length :=
    Fin.cast (congrArg List.length edgeWord.property) edgeIndex
  have edgeRead : edge = (Polygon.Chain.edges
      (prepared.components.loop.frames.chain.val.sourceVertices.get
        (prepared.components.loop.frames.chainIndex lower.occurrence)).value
      cache.chain.liftParameterVertices).get originalIndex.rev := rfl
  have originalFirst : originalIndex.val = 0 := rfl
  have terminalOne : edge.2 = 1 := (congrArg Prod.snd edgeRead).trans
    (lower.toEnd_reversed_first_parameter cache originalIndex originalFirst)
  let retainedDelta : {value : Canonical // value = edge.1 - edge.2} := ⟨edge.1 - edge.2, rfl⟩
  let delta := retainedDelta.val
  let scale := radial.scales.get key
  let clocks := radial.reflection.prepareComparisonClocks (ReciprocalReflection.sourceAt key)
    scale.val scale.property edge.2 edge.1 radial.budget comparisonStart
  let depth := max radial.perimeter.depth clocks.stage
  have depthRead : Nat.max radial.perimeter.depth clocks.stage = depth :=
    (Nat.Order.max_eq_natMax radial.perimeter.depth clocks.stage).symm
  have radialLater : radial.perimeter.depth ≤ depth :=
    Eq.mp (congrArg (fun bound : Nat => radial.perimeter.depth ≤ bound) depthRead)
      (Nat.Order.le_max_left radial.perimeter.depth clocks.stage)
  have clockLater : clocks.stage ≤ depth :=
    Eq.mp (congrArg (fun bound : Nat => clocks.stage ≤ bound) depthRead)
      (Nat.Order.le_max_right radial.perimeter.depth clocks.stage)
  let retainedDepth : {value : Nat // radial.perimeter.depth ≤ value ∧ clocks.stage ≤ value} :=
    ⟨depth, radialLater, clockLater⟩
  let word : HomotopyPayment.ClockWord depth := Subdivision.EndpointWord.build depth
    Subdivision.Endpoint.first Subdivision.Endpoint.last
  let time := Subdivision.Endpoint.first
  let nativeClock : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  let circuitClock : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.first⟩
  have nativeZero : (nativeClock.interpolate time.parameter time.inside).parameter = 0 :=
    (nativeClock.interpolate_parameter time.parameter time.inside).trans (by decide)
  have circuitZero : (circuitClock.interpolate time.parameter time.inside).parameter = 0 :=
    (circuitClock.interpolate_parameter time.parameter time.inside).trans (by decide)
  have nativeRead : rows.2.val.program (nativeClock.interpolate time.parameter time.inside).parameter =
      rows.2.val.program 0 := congrArg rows.2.val.program nativeZero
  have circuitRead :
      Affine.line edge.2 delta (circuitClock.interpolate time.parameter time.inside).parameter * inverse =
      ((saved.occurrences.get (ReciprocalReflection.sourceAt zero)).point 0)⁻¹ := by
    calc
      _ = Affine.line edge.2 delta 0 * inverse :=
        congrArg (fun clock : Rational => Affine.line edge.2 delta clock * inverse) circuitZero
      _ = edge.2 * inverse := congrArg (fun point : Canonical => point * inverse) (Affine.line_zero edge.2 delta)
      _ = 1 * inverse := congrArg (fun point : Canonical => point * inverse) terminalOne
      _ = inverse := Gaussian.Basic.one_mul inverse
      _ = _ := original.point_eq
  let initialFibre := clockFibreAt radial.budget nativeRead rows.targetFirstFibre
  let terminalFibre := clockFibreAt radial.budget circuitRead original
  let column := rows.prepareClockedBottomComparisonColumn width widthRead row.val child sourceRead row.property.1
    prepared.components.loop lower cache originalIndex edge edgeRead inverse inverseRead delta rfl
    nativeClock circuitClock word time initialFibre.val terminalFibre.val
  exact ⟨edgeWord, retainedIndex, retainedEdge, retainedInverse, retainedDelta, clocks, retainedDepth, word,
    ⟨initialFibre, terminalFibre, column⟩⟩

/-- Prepare the original bottom-right row's first held-terminal comparison column. -/
public def prepareBottomRightFirstClockedColumn
    (payments : SourcePayments saved initial requested) (radial : Radial payments) (sheet : Fin sheets)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (cache : Prepared.SourceOutputs.ToEnd lower) (index : Fin curve.rootDegree.value)
    (normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index)
    (samplerStart bankStart comparisonStart : Nat)
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart) :
    BottomRightFirstClockedColumn payments radial sheet lower cache index normalization
      samplerStart bankStart comparisonStart selection :=
  prepareColumnAtSource radial lower cache comparisonStart selection.width selection.row.val

end SourcePayments.Radial

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
