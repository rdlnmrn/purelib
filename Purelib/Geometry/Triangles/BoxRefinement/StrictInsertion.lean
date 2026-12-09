module

public import Purelib.Geometry.Triangles.BoxRefinement.LineCuts
public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Original-coordinate interior insertions

The three strict directed side readings give one actual positive
barycentric point. The insertion retains the supplied coordinate and
the same three oriented corners.
-/

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Read either original coordinate after dividing the three directed side readings by one area. -/
private theorem strictCoordinate
    (first second third query area a b c u v w : Rational) (positive : 0 < area)
    (aRead : a * area = u) (bRead : b * area = v) (cRead : c * area = w)
    (balance : u + v + w = area) (reading : query * area = first * area +
      v * (second - first) + w * (third - first)) :
    a * first + b * second + c * third = query := by
  apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
  calc
    _ = first * (a * area) + second * (b * area) + third * (c * area) := by ring1
    _ = first * u + second * v + third * w := by rw [aRead, bRead, cRead]
    _ = first * (u + v + w) + v * (second - first) + w * (third - first) := by ring1
    _ = _ := by rw [balance]; exact reading.symm

/-- Construct an actual interior insertion at a Gaussian point with three strict directed side readings. -/
public def Insertion.strictPoint (parent : CoordinateTriangle) (query : Canonical)
    (first : 0 < Triangle.determinant parent.first parent.second query)
    (second : 0 < Triangle.determinant parent.second parent.third query)
    (third : 0 < Triangle.determinant parent.third parent.first query) :
    { value : InteriorPoint (point parent.first) (point parent.second) (point parent.third) //
      value.point = point query } := by
  let area := Triangle.determinant parent.first parent.second parent.third
  let u := Triangle.determinant parent.second parent.third query
  let v := Triangle.determinant parent.third parent.first query
  let w := Triangle.determinant parent.first parent.second query
  have balance : u + v + w = area := by
    calc
      _ = w + u + v := by ring1
      _ = _ := Triangle.determinant_balance parent.first parent.second parent.third query
  have areaPositive : 0 < area :=
    (Arithmetic.add_pos_of_pos_of_nonneg_direct
      (Arithmetic.add_pos_of_pos_of_nonneg_direct second third.le) first.le).trans_eq balance
  let a := u / area
  let b := v / area
  let c := w / area
  have aRead : a * area = u := Fraction.Field.div_mul_cancel_of_ne _ _ areaPositive.ne'
  have bRead : b * area = v := Fraction.Field.div_mul_cancel_of_ne _ _ areaPositive.ne'
  have cRead : c * area = w := Fraction.Field.div_mul_cancel_of_ne _ _ areaPositive.ne'
  have normalized : a + b + c = 1 := by
    apply Fraction.Field.mul_right_cancel_of_ne areaPositive.ne'
    calc
      _ = a * area + b * area + c * area := by ring1
      _ = area := by rw [aRead, bRead, cRead]; exact balance
      _ = _ := by ring1
  have coordinates := Triangle.determinant_coordinates parent.first parent.second parent.third query
  have same : (point query) =
      Point.Affine.affineCombinationThree a (point parent.first) b (point parent.second) c (point parent.third) := by
    apply Point.ext
    · exact (strictCoordinate parent.first.re parent.second.re parent.third.re query.re area a b c u v w
        areaPositive aRead bRead cRead balance coordinates.1).symm
    · exact (strictCoordinate parent.first.im parent.second.im parent.third.im query.im area a b c u v w
        areaPositive aRead bRead cRead balance coordinates.2).symm
  exact ⟨⟨⟨a, Field.div_pos_direct second areaPositive⟩, ⟨b, Field.div_pos_direct third areaPositive⟩,
    ⟨c, Field.div_pos_direct first areaPositive⟩, normalized, point query, same⟩, rfl⟩

end Purelib.Geometry.Triangles.BoxRefinement
