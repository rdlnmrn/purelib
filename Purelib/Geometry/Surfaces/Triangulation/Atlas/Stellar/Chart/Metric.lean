module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar
public import Purelib.Geometry.Plane.Metric.Field.Admission.BoxCheck
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Hull
import Purelib.Geometry.Rational.Box.Point
import Purelib.Geometry.Triangles.Containment.Decision
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Bounded metric checks on original rational chart triangles -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Metric.Field (Admission)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles (LiesOnTriangle)

/-- The coordinatewise closed enclosure of the three original triangle vertices. -/
public def enclosure (triangle : Triangle) : Box :=
  Box.Hull.hull
    (Box.Hull.hull (Box.Point.pointBox ⟨triangle.first.x, triangle.first.y⟩)
      (Box.Point.pointBox ⟨triangle.second.x, triangle.second.y⟩))
    (Box.Point.pointBox ⟨triangle.third.x, triangle.third.y⟩)

/-- The three ordered original vertices belong to their computed coordinate enclosure. -/
private theorem enclosure_vertices (triangle : Triangle) :
    triangle.enclosure.Contains ⟨triangle.first.x, triangle.first.y⟩ ∧
    triangle.enclosure.Contains ⟨triangle.second.x, triangle.second.y⟩ ∧
    triangle.enclosure.Contains ⟨triangle.third.x, triangle.third.y⟩ :=
  ⟨Box.Hull.hull_contains_left (Box.Hull.hull_contains_left (Box.Point.pointBox_contains _)),
    Box.Hull.hull_contains_left (Box.Hull.hull_contains_right (Box.Point.pointBox_contains _)),
    Box.Hull.hull_contains_right (Box.Point.pointBox_contains _)⟩

/-- A normalized nonnegative three-term average stays between the original occurrence bounds. -/
private theorem weighted_between {lower upper first second third a b c : Rational}
    (nonnegative : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) (sum : a + b + c = 1)
    (x : lower ≤ first ∧ first ≤ upper) (y : lower ≤ second ∧ second ≤ upper)
    (z : lower ≤ third ∧ third ≤ upper) : lower ≤ a * first + b * second + c * third ∧
      a * first + b * second + c * third ≤ upper := by
  have scale (value : Rational) : a * value + b * value + c * value = value := by
    calc
      _ = (a + b + c) * value := by ring1
      _ = value := by rw [sum, Fraction.Field.one_mul]
  have monotone {first next second middle third last : Rational}
      (x : first ≤ next) (y : second ≤ middle) (z : third ≤ last) :
      a * first + b * second + c * third ≤ a * next + b * middle + c * last :=
    Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct x nonnegative.1)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct y nonnegative.2.1))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct z nonnegative.2.2)
  exact ⟨(scale lower).symm.le.trans (monotone x.1 y.1 z.1),
    (monotone x.2 y.2 z.2).trans_eq (scale upper)⟩

/-- Every actual closed parameter point belongs to the computed coordinate enclosure. -/
public theorem enclosed (triangle : Triangle) (point : Point Rational) (inside : triangle.Contains point) :
    triangle.enclosure.Contains ⟨point.x, point.y⟩ := by
  obtain ⟨a, b, c, ha, hb, hc, sum, original⟩ := inside
  rw [← original]
  obtain ⟨first, second, third⟩ := triangle.enclosure_vertices
  have horizontal := weighted_between ⟨ha, hb, hc⟩ sum ⟨first.1, first.2.1⟩
    ⟨second.1, second.2.1⟩ ⟨third.1, third.2.1⟩
  have vertical := weighted_between ⟨ha, hb, hc⟩ sum first.2.2 second.2.2 third.2.2
  exact ⟨horizontal.1, horizontal.2, vertical.1, vertical.2⟩

/-- Positive orientation forces the computed original vertical span to be nonzero. -/
public theorem enclosure_height (triangle : Triangle) : triangle.enclosure.yLower < triangle.enclosure.yUpper := by
  apply Arithmetic.lt_of_not_ge_direct
  intro reverse
  have collapsed := Basic.le_antisymm _ _ triangle.enclosure.y_valid reverse
  obtain ⟨first, second, third⟩ := triangle.enclosure_vertices
  let lower := triangle.enclosure.yLower
  have same (point : Rational) (inside : lower ≤ point ∧ point ≤ triangle.enclosure.yUpper) : point = lower :=
    Basic.le_antisymm _ _ (inside.2.trans_eq collapsed.symm) inside.1
  have zero : Determinant.positionDeterminant (Vector.displacement triangle.first triangle.second)
      (Vector.displacement triangle.first triangle.third) = 0 := by
    dsimp only [Determinant.positionDeterminant, Vector.displacement]
    rw [same triangle.first.y first.2.2, same triangle.second.y second.2.2, same triangle.third.y third.2.2]
    ring1
  exact triangle.positive.ne' zero

set_option genInjectivity false in
/-- A finite original metric inspection retains its triangle or enclosure witness.

A failed expression sampled outside the triangle leaves the chart test
inconclusive. A point in the actual triangle certifies invalidity. The
bounded scan's unresolved quotient checks retain their boxes and margins.
-/
public inductive MetricCheck (triangle : Triangle) (metric : Field) (depth : Nat) where
  /-- All original numerical floors are certified on the computed enclosure. -/
  | certified (saved : metric.Admission (Admission.BoxDomain triangle.enclosure))
  /-- The original metric fails at the same original point of the triangle. -/
  | invalid (witness : Admission.BoxViolation triangle.enclosure metric)
      (inside : triangle.Contains witness.point)
  /-- The enclosure contains an excluded point outside the original chart. -/
  | enclosureObstruction (witness : Admission.BoxViolation triangle.enclosure metric)
      (outside : ¬ triangle.Contains witness.point)
  /-- The enclosure scan exhausted the requested depth with these original obligations. -/
  | inconclusive (report : Admission.BoxAttempt triangle.enclosure metric depth)

/-- Check an original rational chart metric at one finite enclosure depth.

The box metric checker examines the coordinate enclosure directly. Any
violation is classified by checked barycentric membership in the actual triangle.
-/
public def checkMetric (triangle : Triangle) (metric : Field) (depth : Nat) : triangle.MetricCheck metric depth :=
  match Admission.prepareBox triangle.enclosure metric depth with
  | .certified saved => .certified saved
  | .invalid witness =>
    match LiesOnTriangle.decideMembership witness.point triangle.first triangle.second triangle.third with
    | .inside inside => .invalid witness inside.contains
    | .outside outside => .enclosureObstruction witness outside
  | .inconclusive report => .inconclusive report

/-- Transport each original enclosure margin to the actual closed chart triangle. -/
public def metricAdmission (triangle : Triangle) {metric : Field}
    (saved : metric.Admission (Admission.BoxDomain triangle.enclosure)) :
    metric.Admission triangle.Contains :=
  let restrict {read : Point Rational → Rational}
      (floor : Field.FloorOn (Admission.BoxDomain triangle.enclosure) read) :
      Field.FloorOn triangle.Contains read :=
    ⟨floor.val, floor.property.1, fun point inside => floor.property.2 point (triangle.enclosed point inside)⟩
  ⟨restrict saved.xxDenominator, restrict saved.xyDenominator, restrict saved.yyDenominator,
    restrict saved.first, restrict saved.determinant⟩

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle
