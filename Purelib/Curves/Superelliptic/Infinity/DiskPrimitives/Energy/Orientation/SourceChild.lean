module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.PathModel
public import Purelib.Integration.Energy.AffineTriangle.InversePowerOrientation.Join
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Orientation.Join
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation
public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Data.Fin.Cyclic.Successor

/-! # Signed area at the original cached infinity disk corners -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Vector.Basic (vectorOfFn vectorOfFn_apply)
open Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Integration.Energy.AffineTriangle
open Purelib.Geometry.Rational
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Curves.Hyperelliptic.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}

namespace DiskRimPreparation

variable {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

variable {retained : ReciprocalPreparation charts rows start}
  {chart : Fin prepared.components.components.length} {disk : Disk component word}
  {rim : Fin word.length → ChartParameter retained chart} {observationStage modelStage : Nat}

/-- The two samples of an actual signed dyadic source child orient the saved disk face.

Both endpoint errors compare inverse powers with the exact affine readings
of that child. The terminal-to-successor join uses the original cyclic
start from the same saved disk and at the same observation stage.
-/
public theorem cornerArea_pos_of_sourceChild_payment
    (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (depth : Nat) (coarse : Fin grid.sources.positions.length)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges depth .first .last)
    (ordinal : Fin intervals.length)
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (face : Fin disk.1.length) (terminalParam : ChartParameter retained chart)
    (allowance firstError finishError : Rational) :
    let position := Fin.cast disk.word_length face
    let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    let edge := intervals.get ordinal
    let occurrence := grid.occurrences.get coarse
    let baseStart : Canonical := occurrence.point edge.left.parameter
    let baseFinish : Canonical := occurrence.point edge.right.parameter
    let determinant := Affine.Triangle.determinant 0 occurrence.key.1 occurrence.key.2
    let margin : Rational := ((edge.right.parameter - edge.left.parameter) * determinant) / 4
    let degree : Nat.Positive.RootDegree := ⟨curve.infinityBasePower, curve.infinityBasePower_pos⟩
    let box : Box := (retained.seed chart).domain
    let lower : Rational := min 1 (grid.framed.bank.ambient.normSqBound⁻¹ / 4)
    let first := (rim position).val.sample observationStage
    let terminal := terminalParam.val.sample observationStage
    let successor := (rim next).val.sample observationStage
    0 < lower → lower ≤ normSq first → lower ≤ normSq terminal → lower ≤ normSq successor →
    coordinateLength (terminal - successor) ≤ allowance →
    normSq ((first ^ degree.value)⁻¹ - baseStart) ≤ firstError →
    normSq ((terminal ^ degree.value)⁻¹ - baseFinish) ≤ finishError →
    JoinedInversePowerPaid degree box first successor baseStart baseFinish lower allowance firstError finishError
      margin →
    0 < coordinateTriangleArea (saved.cornerPoint face 0) (saved.cornerPoint face 1) (saved.cornerPoint face 2) := by
  intro position next edge occurrence baseStart baseFinish determinant margin degree box lower first terminal successor
    positive firstLower terminalLower successorLower joined startRead finishRead paid
  have leading := BoundaryGrid.SourcePayments.sourceChild_crossEnergy_margin
    (grid := grid) coarse depth intervals intervalsRead ordinal
  exact saved.cornerArea_pos_of_joined_inversePower_payment face terminalParam baseStart baseFinish
    (margin := margin) positive leading.1 leading.2 firstLower terminalLower successorLower joined
    startRead finishRead paid

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
