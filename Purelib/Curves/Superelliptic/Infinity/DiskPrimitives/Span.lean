module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.PathModel
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Geometry.Rational.Affine.Segment.Directions
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Primitive.MovingEndpoints
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Tactic.Ring

/-! # Uniform spans of the original cached infinity disk primitive corners -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_nonneg_direct mul_le_mul_of_nonneg_left_direct)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength coordinateLength_le_of_normSq_le)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates products}

/-- The original chart's fixed domain and initial model pay all of its relative primitive corner spans. -/
public def diskSpanCeiling (retained : ReciprocalPreparation charts rows start)
    (chart : Fin products.components.components.length) (zero : retained.Mixed chart 0) : Rational :=
  1 + 2 * (2 * retained.movingCoefficientBound chart zero * (retained.seed chart).domain.diagonalSq)

/-- Subtracting the same origin from both endpoint readings preserves the directed increment. -/
private theorem sub_center_sub (last first center : Canonical) :
    (last - center) - (first - center) = last - first := by ring1

namespace DiskRimPreparation

variable {retained : ReciprocalPreparation charts rows start}
  {chart : Fin products.components.components.length} {original count : Nat}
  {component : Fin count} {word : List (OrientedEdge original)} {disk : Disk component word}
  {rim : Fin word.length → ChartParameter retained chart} {observationStage modelStage : Nat}

set_option cleanup.letToHave false in
/-- Bound two actual cached corners by the single original reference model.

The same paid disk decoder gives both physical coordinates. Centering
cancels in the difference, and the fixed chart domain pays the original
primitive for all model stages and observation stages.
-/
public theorem corner_span_le (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (zero : retained.Mixed chart 0) (face : Fin disk.1.length) (first last : Fin 3) :
    coordinateLength (saved.2.2.2.val face last - saved.2.2.2.val face first) ≤
      retained.diskSpanCeiling chart zero := by
  let mixed := saved.2.2.1.1.val
  let firstPoint := saved.cornerPoint face first
  let lastPoint := saved.cornerPoint face last
  have firstInside := saved.cornerPoint_inside face first
  have lastInside := saved.cornerPoint_inside face last
  have difference : saved.2.2.2.val face last - saved.2.2.2.val face first =
      mixed.primitive.value.eval lastPoint - mixed.primitive.value.eval firstPoint :=
    (congrArg₂ (fun last first : Canonical => last - first)
      (saved.cornerPoint_value face last) (saved.cornerPoint_value face first)).trans (sub_center_sub _ _ _)
  have coefficientNonnegative := (normSq_nonneg _).trans
    (retained.mixed_coefficient_le_movingBound chart zero mixed firstInside)
  have move := retained.mixed_endpointMove_le chart zero mixed firstInside lastInside
  have diameter := Box.normSq_sub_le_diagonalSq lastInside firstInside
  have scaled := mul_le_mul_of_nonneg_left_direct diameter
    (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) coefficientNonnegative)
  exact (congrArg coordinateLength difference).trans_le (coordinateLength_le_of_normSq_le _ (move.trans scaled))

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
