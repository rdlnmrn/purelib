module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.PathModel
public import Purelib.Integration.Energy.AffineTriangle.InversePowerOrientation.Join
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Orientation
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Tactic.Ring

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
open Purelib.Geometry.Rational (Box)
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

variable {retained : ReciprocalPreparation charts rows start}
  {chart : Fin prepared.components.components.length} {disk : Disk component word}
  {rim : Fin word.length → ChartParameter retained chart} {observationStage modelStage : Nat}

/-- A directed source child and its paid join give a positive area on the held disk face.

Both corner samples use the installed programs at the original observation
stage. The terminal has the same chart support. Its paid join is measured
to the exact cyclic successor of the saved face.
-/
public theorem cornerArea_pos_of_joined_inversePower_payment
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (face : Fin disk.1.length) (terminalParam : ChartParameter retained chart)
    (baseStart baseFinish : Canonical) {lower allowance firstError finishError margin : Rational}
    (positive : 0 < lower) (marginPositive : 0 < margin)
    (sourceLeading : 2 * margin ≤ crossEnergy baseStart baseFinish) :
    let position := Fin.cast disk.word_length face
    let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    let degree : Nat.Positive.RootDegree := ⟨curve.infinityBasePower, curve.infinityBasePower_pos⟩
    let box : Box := (retained.seed chart).domain
    let first := (rim position).val.sample observationStage
    let terminal := terminalParam.val.sample observationStage
    let successor := (rim next).val.sample observationStage
    lower ≤ normSq first → lower ≤ normSq terminal → lower ≤ normSq successor →
    coordinateLength (terminal - successor) ≤ allowance →
    normSq ((first ^ degree.value)⁻¹ - baseStart) ≤ firstError →
    normSq ((terminal ^ degree.value)⁻¹ - baseFinish) ≤ finishError →
    JoinedInversePowerPaid degree box first successor baseStart baseFinish lower allowance firstError finishError
      margin →
    0 < coordinateTriangleArea (saved.cornerPoint face 0) (saved.cornerPoint face 1) (saved.cornerPoint face 2) := by
  intro position next degree box first terminal successor firstLower terminalLower successorLower
    joined startRead finishRead paid
  have firstInside : box.Contains first := (rim position).property observationStage
  have terminalInside : box.Contains terminal := terminalParam.property observationStage
  have successorInside : box.Contains successor := (rim next).property observationStage
  have directed := reverse_crossEnergy_pos_of_joined_inversePower_payment degree box positive marginPositive
    firstInside terminalInside successorInside firstLower terminalLower successorLower joined
    sourceLeading startRead finishRead paid
  have corners := saved.cornerPoint_rimSamples face
  have lastCorner : saved.cornerPoint face 1 = successor := corners.2.1
  have currentCorner : saved.cornerPoint face 2 = first := corners.2.2
  have area : coordinateTriangleArea 0 successor first = crossEnergy successor first := by
    unfold coordinateTriangleArea crossEnergy Gaussian.Basic.conj
    simp only [Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Gaussian.Basic.mul_im,
      Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [corners.1, lastCorner, currentCorner, area]
  exact directed

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
