module

public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.AffineDensity
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlap.Support
import Purelib.Geometry.Rational.Affine.Triangle.Right
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Distance from the saved positive triangle center to an actual clipped descendant anchor -/

namespace Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian.Corners (lowerLeft lowerLeft_inside)
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle (toPoint)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan (Overlaps)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region (Budget)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget (Mesh)

variable {polynomial : CoefficientPolynomial} {box : Box} {primitive : DensePrimitive polynomial box}
  {center reading : Canonical} {radius epsilon : Rational}
  {defining : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell defining ambient}
  {clearance : Clearance.Box.Region.RegionClearance defining cell.box}
  {coarseBudget fineBudget : Budget cell clearance degree} {coarse : Mesh coarseBudget} {fine : Mesh fineBudget}
  {saved : PreparedTriangle primitive center radius epsilon reading} {extra : Nat}
  {depthRead : fineBudget.depth = coarseBudget.depth + extra} {parent : Fin coarse.leaves.length}

/-- Every point of the original right triangle lies within its retained squared step of its center. -/
private theorem right_center_distance (center point : Canonical) (step : Rational)
    (inside : LiesOnTriangle (toPoint point) (toPoint center)
      (toPoint (Affine.Triangle.Right.east center step)) (toPoint (Affine.Triangle.Right.north center step))) :
    normSq (center - point) ≤ step ^ 2 := by
  obtain ⟨a, b, c, aNonnegative, bNonnegative, cNonnegative, total, reading⟩ := inside
  have sum : b + c ≤ 1 :=
    (show b + c = 0 + b + c by ring1).trans_le
      ((Arithmetic.add_le_add_right_direct (Arithmetic.add_le_add_right_direct aNonnegative b) c).trans_eq total)
  have bUnit : b ≤ 1 :=
    ((show b = b + 0 by ring1).trans_le (Arithmetic.add_le_add_direct (Basic.le_refl _) cNonnegative)).trans sum
  have cUnit : c ≤ 1 :=
    ((show c = 0 + c by ring1).trans_le (Arithmetic.add_le_add_right_direct bNonnegative c)).trans sum
  have square (value : Rational) (nonnegative : 0 ≤ value) (unit : value ≤ 1) : value ^ 2 ≤ value :=
    (show value ^ 2 = value * value by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct unit nonnegative).trans_eq (Fraction.Field.mul_one_direct _))
  have units := (Arithmetic.add_le_add_direct (square b bNonnegative bUnit)
    (square c cNonnegative cUnit)).trans sum
  have realRead := congrArg (fun value : Geometry.Plane.Point Rational => value.x) reading
  have imagRead := congrArg (fun value : Geometry.Plane.Point Rational => value.y) reading
  dsimp only [toPoint, Geometry.Plane.Point.Affine.affineCombinationThree, Affine.Triangle.Right.east,
    Affine.Triangle.Right.north, Gaussian.Components.Basic.point] at realRead imagRead
  have real : (center - point).re = -(b * step) := by
    rw [Gaussian.Basic.sub_re, ← realRead]
    calc
      _ = center.re - (a + b + c) * center.re - b * step := by ring1
      _ = _ := by rw [total]; ring1
  have imag : (center - point).im = -(c * step) := by
    rw [Gaussian.Basic.sub_im, ← imagRead]
    calc
      _ = center.im - (a + b + c) * center.im - c * step := by ring1
      _ = _ := by rw [total]; ring1
  calc
    _ = (b ^ 2 + c ^ 2) * step ^ 2 := by rw [normSq, real, imag]; ring1
    _ ≤ step ^ 2 :=
      (Arithmetic.mul_le_mul_of_nonneg_right_direct units (Arithmetic.sq_nonneg_direct _)).trans_eq
        (Fraction.Field.one_mul _)

/-- A positive clip has a point in its actual fine box within the original paid step of the center.

The point is the first vertex of an actual nonzero piece of this same
retained clipping column.
-/
public theorem positive_support (footprint : DescendantFootprint saved coarse fine extra depthRead parent)
    (index : Fin footprint.1.val.length) (positive : 0 < footprint.weight index) :
    ∃ point : Canonical, (targetBox footprint index).Contains point ∧ normSq (center - point) ≤ saved.step ^ 2 := by
  obtain ⟨original, member, piece, _retained, _nonzero, pointInside, pointPaid⟩ :=
    Overlaps.weight_support (sources := [()]) (targets := footprint.1.val)
      (sourceFaces := fun _ => [saved.coordinateTriangle])
      (targetBox := fun leaf => (fine.leaves[leaf.val]'leaf.isLt).1.val)
      footprint.2 0 index positive.ne'
  have originalRead : original = saved.coordinateTriangle := List.Membership.mem_singleton.mp member
  have paid : LiesOnTriangle (toPoint piece.first) (toPoint center)
      (toPoint (Affine.Triangle.Right.east center saved.step))
      (toPoint (Affine.Triangle.Right.north center saved.step)) := by
    rw [originalRead] at pointPaid
    have read := congrArg₂ (fun east north : Canonical =>
      LiesOnTriangle (toPoint piece.first) (toPoint center) (toPoint east) (toPoint north))
      saved.values.east_eq saved.values.north_eq
    exact read.mp pointPaid
  exact ⟨piece.first, pointInside, right_center_distance center piece.first saved.step paid⟩

/-- A positive original clip bounds the distance from its native lower-left anchor to the paid center.

A first point of a nonzero stored fan piece lies in both the saved parent
triangle and that very fine box. The saved step and the actual descendant
box diagonal bound the two parts of the displacement.
-/
public theorem anchor_distance_le (footprint : DescendantFootprint saved coarse fine extra depthRead parent)
    (index : Fin footprint.1.val.length) (positive : 0 < footprint.weight index) :
    normSq (center - lowerLeft (targetBox footprint index)) ≤
      2 * (saved.step ^ 2 + (targetBox footprint index).diagonalSq) := by
  let childBox := targetBox footprint index
  obtain ⟨point, inside, within⟩ := positive_support footprint index positive
  have offset : normSq (point - lowerLeft childBox) ≤ childBox.diagonalSq :=
    Box.normSq_sub_le_diagonalSq inside (lowerLeft_inside childBox)
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via center point (lowerLeft childBox)).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct within offset) (by decide))

end Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint
