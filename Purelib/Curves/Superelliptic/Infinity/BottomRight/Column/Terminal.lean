module

public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Column
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
import Purelib.Data.Gaussian.Field
import Purelib.Geometry.Gaussian.UnitCircle.Quarter
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Polygon.Chain.Edges
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation
import Purelib.RootIsolation.Power.Frame.Preparation.Budget

/-! # The prepared root name at the first reflected column's terminal clock -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.BottomRightFirstClockedColumn.AtSource

open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open SourceOccurrences (ReciprocalReflection)
open SourceOccurrences.ReciprocalChordSampling (HomotopyPayment)

/-- The supplied held circuit clock reads the original inverse at the terminal unit parameter. -/
private theorem heldTerminal_eq (finish inverse delta : Canonical) (finishRead : finish = 1) :
    let time := Subdivision.Endpoint.first
    let held : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.first⟩
    Affine.line finish delta (held.interpolate time.parameter time.inside).parameter * inverse = inverse := by
  let time := Subdivision.Endpoint.first
  let held : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.first⟩
  have atZero : (held.interpolate time.parameter time.inside).parameter = 0 :=
    (held.interpolate_parameter time.parameter time.inside).trans (by decide)
  have read : Affine.line finish delta (held.interpolate time.parameter time.inside).parameter = finish :=
    (congrArg (Affine.line finish delta) atZero).trans (Affine.line_zero finish delta)
  exact (congrArg (fun point : Canonical => point * inverse) (read.trans finishRead)).trans
    (Gaussian.Basic.one_mul inverse)

/-- Read the same prepared name from completely identified point fibre data. -/
private theorem preparedName_eq_of_heq {gridLower gridUpper : Rational} {degree : RootDegree}
    {budget : ParameterBudget gridLower gridUpper degree} {a b : Canonical}
    (pointRead : a = b) (first : HomotopyPayment.PointFibre budget a) (last : HomotopyPayment.PointFibre budget b)
    (fibreRead : HEq first last) (index : Fin degree.value) :
    (first.fibre.preparedCache index).approximation.val.toNamed =
      (last.fibre.preparedCache index).approximation.val.toNamed := by
  let read (data : (point : Canonical) × PSigma fun paid : gridLower ≤ normSq point =>
      ParameterBudget.FibreAt budget point paid) : Named :=
    (data.2.2.preparedCache index).approximation.val.toNamed
  exact congrArg read (ReciprocalReflection.pointData_of_heq pointRead first last fibreRead)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

/-- Read the actual prepared name at the saved first column's last mixing position. -/
@[expose] public def terminalPreparedName {payments : SourcePayments saved initial requested}
    {radial : Radial payments}
    {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
    {cache : Prepared.SourceOutputs.ToEnd lower} {comparisonStart : Nat}
    {width : {value : Nat // value = 2 ^ saved.meshes.refined.depth}} {row : saved.sources.BottomRightRow}
    (firstColumn : AtSource radial lower cache comparisonStart width row)
    (index : Fin payments.bank.degree.val.value) : Named :=
  let word := firstColumn.word
  let fibres := firstColumn.fibres
  let terminal := fibres.2.2.val word word.last
  (terminal.fibre.preparedCache index).approximation.val.toNamed

/-- The saved first column's terminal prepared name is the original reflected seed's prepared name.

The held first reversed occurrence supplies the exact external scalar
parameter. The two retained fibre readbacks identify the whole original
fibre at the actual last word occurrence with the first reflected seed.
-/
public theorem terminal_name_eq {payments : SourcePayments saved initial requested}
    {radial : Radial payments}
    {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
    {cache : Prepared.SourceOutputs.ToEnd lower} {comparisonStart : Nat}
    {width : {value : Nat // value = 2 ^ saved.meshes.refined.depth}} {row : saved.sources.BottomRightRow}
    (firstColumn : AtSource radial lower cache comparisonStart width row)
    (index : Fin payments.bank.degree.val.value) :
    let zero : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
    terminalPreparedName firstColumn index =
      ((radial.first.get zero).fibre.preparedCache index).approximation.val.toNamed := by
  let key := Fin.cast saved.sources.positions_length (row.source width.val width.property)
  let rows := radial.perimeter.rows.get key
  let edgeWord := firstColumn.edgeWord
  let edgeIndex := firstColumn.edgeIndex
  let edge := firstColumn.edge
  let inverse := firstColumn.inverse
  let delta := firstColumn.delta.val
  let word := firstColumn.word
  let fibres := firstColumn.fibres
  let terminal := fibres.2.2.val word word.last
  let zero : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
  let original := radial.first.get zero
  let actual := prepared.components.loop
  let edges := Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
    cache.chain.liftParameterVertices
  have edgeWordRead : edgeWord.val = edges := edgeWord.property
  let originalIndex := Fin.cast (congrArg List.length edgeWordRead) edgeIndex.val
  have reversedOrdinal : edgeIndex.val.rev.val = originalIndex.rev.val := by
    change edgeWord.val.length - (edgeIndex.val.val + 1) = edges.length - (edgeIndex.val.val + 1)
    exact congrArg (fun count : Nat => count - (edgeIndex.val.val + 1)) (congrArg List.length edgeWordRead)
  have edgeRead : edge.val = edges.get originalIndex.rev :=
    edge.property.trans (getElem_congr edgeWordRead reversedOrdinal edgeIndex.val.rev.isLt)
  have terminalOne : edge.val.2 = 1 := (congrArg Prod.snd edgeRead).trans
    (lower.toEnd_reversed_first_parameter cache originalIndex edgeIndex.property)
  let time := Subdivision.Endpoint.first
  let nativeClock : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  let circuitClock : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.first⟩
  let parameterAt := rows.comparisonParameterWithClocks edge.val.2 inverse.val delta nativeClock circuitClock time
  have circuitRead :
      Affine.line edge.val.2 delta (circuitClock.interpolate time.parameter time.inside).parameter * inverse.val =
      ((saved.occurrences.get (ReciprocalReflection.sourceAt zero)).point 0)⁻¹ :=
    (heldTerminal_eq edge.val.2 inverse.val delta terminalOne).trans (inverse.property.trans original.point_eq)
  have read : parameterAt (word.get word.last) =
      ((saved.occurrences.get (ReciprocalReflection.sourceAt zero)).point 0)⁻¹ :=
    (congrArg parameterAt word.get_last).trans
      ((rows.comparisonParameterWithClocks_one edge.val.2 inverse.val delta nativeClock circuitClock time).trans
        circuitRead)
  exact preparedName_eq_of_heq read terminal original (fibres.2.2.property.2.trans fibres.2.1.property) index

end SourcePayments.Radial.BottomRightFirstClockedColumn.AtSource
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
