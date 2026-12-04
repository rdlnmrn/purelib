module

public import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Comparison
public import Purelib.Geometry.Plane.Metric.Curvature.Values
public import Purelib.Geometry.Plane.Metric.Euclidean
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation
import Purelib.Geometry.Plane.Metric.Curvature.Constant
public import Purelib.Geometry.Plane.Metric.Field.Constant
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform
import Purelib.Tactic.Ring

/-! # Physical Gaussian-area readings of the original flat upper-envelope region -/

namespace Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Tagged)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)

/-- The original ambient flat metric of the physical upper-envelope region. -/
@[expose] public def metric : Field := .constant Gram.euclidean

/-- The original ambient coefficient expressions and their retained ordered partials. -/
@[expose] public def partials : Field.Expressions metric := .ofMetric metric

/-- The ambient connection-expression bank for that same original flat metric. -/
@[expose] public def connection : Connection.Expressions metric partials := .ofPartials partials

/-- Every original rational point belongs to the metric's positive domain. -/
public theorem admitted (point : Point Rational) : metric.Admitted point :=
  Field.constant_admitted Gram.euclidean Gram.euclidean_positive point

/-- The original numeric metric, connection and curvature chain at each actual physical tag. -/
public def curvatureValues (point : Point Rational) :
    Curvature.Values connection point (admitted point) :=
  .ofExpressions connection point (admitted point)

/-- The original ambient Gram determinant has exact positive area factor one. -/
public theorem areaFactor_one (point : Point Rational) : (metric.formAt point).determinant = 1 := by
  unfold metric
  rw [Field.constant_formAt]
  decide +kernel

/-- Observe the actual ambient Gaussian curvature density in Euclidean area coordinates. -/
public def density (point : Canonical) : Rational :=
  (curvatureValues ⟨point.re, point.im⟩).curvature.gaussian

/-- The actual physical Gaussian density vanishes by the original metric's zero coefficient partials. -/
public theorem density_zero (point : Canonical) : density point = 0 :=
  (curvatureValues ⟨point.re, point.im⟩).constant_gaussian

/-- Restrict the original ambient curvature density by actual upper-envelope membership. -/
@[expose] public def restrictedDensity (point : Canonical) : Rational :=
  if Contains point then density point else 0

/-- The actual restriction of the original ambient curvature still reads zero at every physical tag. -/
public theorem restrictedDensity_zero (point : Canonical) : restrictedDensity point = 0 := by
  unfold restrictedDensity
  rw [density_zero]
  split <;> rfl

/-- Read the original physical curvature on the actual retained mesh. -/
public def readArea (mesh : Mesh Box.unit) : Mesh.Observation mesh restrictedDensity :=
  mesh.observe restrictedDensity

/-- The exact original curvature density vanishes on all tags of every original physical cut tree. -/
private theorem zero_tags {box : Box} (mesh : Mesh box) : mesh.reading restrictedDensity = 0 := by
  induction mesh with
  | leaf tag => rw [Mesh.reading, Tagged.reading, restrictedDensity_zero]; ring1
  | vertical _ _ _ _ first last => rw [Mesh.reading, first, last]; decide +kernel
  | horizontal _ _ _ _ first last => rw [Mesh.reading, first, last]; decide +kernel

/-- The original physical curvature observation agrees exactly with the independently flat metric. -/
public theorem readArea_zero (mesh : Mesh Box.unit) : (readArea mesh).total = 0 :=
  (readArea mesh).total_reading.trans (zero_tags mesh)

/-- The original one-cell physical mesh already reads this flat density exactly. -/
@[expose] public def flatMesh : Mesh Box.unit := Mesh.uniform Box.unit 0

end Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean
