module

public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.VariableParameter
public import Purelib.Geometry.Plane.Metric.Field.Pullback.Compatibility
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation.Scale
import Purelib.Geometry.Plane.Metric.Connection.Transport
import Purelib.Geometry.Plane.Metric.Pullback
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The varying-metric geodesic coefficient in original overlapping coordinates -/

namespace Purelib.Geometry.Plane.Metric.Connection.Geodesic

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod

variable {metric : Field} {map : RationalMap} {expressions : RationalMap.Expressions map}
  {point : Point Rational} {mapAdmitted : expressions.Admitted point}
variable (pullback : Field.Pullback metric expressions)
  (mapData : RationalMap.Differential expressions point mapAdmitted)
variable {targetAdmitted : metric.Admitted mapData.image}
  {targetData : Field.Differential metric mapData.image targetAdmitted}
  {sourceAdmitted : pullback.source.Admitted point}
  {sourceData : Field.Differential pullback.source point sourceAdmitted}

/-- The unweighted intrinsic turning coefficient gains the actual signed chart determinant.

The pullback preserves the original metric quadrance. The covariant derivative
transforms with the same Jacobian as the field, so their alternating product
gains that Jacobian's signed determinant.
-/
public theorem covariantTurning_pullback (target : Connection targetData) (source : Connection sourceData)
    (velocity value derivative : Point Rational) :
    covariantTurning target (transform mapData.jacobian velocity) (transform mapData.jacobian value)
      (mapData.pushforwardDerivative velocity value derivative) =
      mapData.factor * covariantTurning source velocity value derivative := by
  have covariant := Connection.pullback_covariantDerivative pullback mapData target source velocity value derivative
  have form := pullback.source_cache mapData targetData sourceData
  rw [covariantTurning, covariantTurning, ← covariant, Point.Vector.transform_determinant,
    ← targetData.form.pullback_quadrance mapData.jacobian value, ← form, mapData.factor_eq]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Positive chart changes preserve the weighted intrinsic turning up to the shared period-grid error.

Both actual determinants belong to one supplied positive interval containing
the Euclidean reference. The retained Jacobian gives the exact determinant
scale. The original unweighted geodesic reading multiplies the uniform
scalar period error, with the same velocity, field and covariant derivative.
-/
public theorem weightedCovariantTurning_pullback_error (target : Connection targetData) (source : Connection sourceData)
    (grid : Quadrature) (domain : Interval.Bounds) (positive : 0 < domain.lower) (unit : domain.Contains 1)
    (first : domain.Contains targetData.form.determinant) (last : domain.Contains sourceData.form.determinant)
    (orientation : 0 < mapData.factor) (velocity value derivative : Point Rational) :
    Fraction.abs (grid.density sourceData.form.determinant * covariantTurning source velocity value derivative -
      grid.density targetData.form.determinant *
        covariantTurning target (transform mapData.jacobian velocity) (transform mapData.jacobian value)
          (mapData.pushforwardDerivative velocity value derivative)) ≤
      (2 * (1 + domain.upper) * ((1 / 2 : Rational) ^ grid.depth * Quadrature.squareScale domain domain.lower)) *
        Fraction.abs (covariantTurning source velocity value derivative) := by
  have sourceForm := pullback.source_cache mapData targetData sourceData
  have determinant : sourceData.form.determinant = mapData.factor ^ 2 * targetData.form.determinant := by
    rw [sourceForm, Gram.pullback_determinant, mapData.factor_eq]
    ring1
  have density := grid.density_scale_error domain positive unit first last orientation determinant
  rw [covariantTurning_pullback pullback mapData target source velocity value derivative]
  rw [show grid.density sourceData.form.determinant * covariantTurning source velocity value derivative -
      grid.density targetData.form.determinant * (mapData.factor * covariantTurning source velocity value derivative) =
    (grid.density sourceData.form.determinant - mapData.factor * grid.density targetData.form.determinant) *
      covariantTurning source velocity value derivative by ring1, Bounds.Abs.abs_mul_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct density (Arithmetic.abs_nonneg_direct _)

/-- Independently supplied compatible chart fields have the same finite weighted geodesic transport.

The three exact coefficient identities preserve the original source metric
and its first jet at the actual chart point. The proof uses that source's
own connection, together with the original target field and map data.
-/
public theorem weightedCovariantTurning_overlap_error
    {sourceMetric : Field} {admitted : sourceMetric.Admitted point}
    {datum : Field.Differential sourceMetric point admitted} (source : Connection datum)
    (target : Connection targetData) (identities : Field.CoefficientIdentities sourceMetric pullback.source)
    (grid : Quadrature) (domain : Interval.Bounds) (positive : 0 < domain.lower) (unit : domain.Contains 1)
    (first : domain.Contains targetData.form.determinant) (last : domain.Contains datum.form.determinant)
    (orientation : 0 < mapData.factor) (velocity value derivative : Point Rational) :
    Fraction.abs (grid.density datum.form.determinant * covariantTurning source velocity value derivative -
      grid.density targetData.form.determinant *
        covariantTurning target (transform mapData.jacobian velocity) (transform mapData.jacobian value)
          (mapData.pushforwardDerivative velocity value derivative)) ≤
      (2 * (1 + domain.upper) * ((1 / 2 : Rational) ^ grid.depth * Quadrature.squareScale domain domain.lower)) *
        Fraction.abs (covariantTurning source velocity value derivative) := by
  let pulledAdmitted := pullback.source_admitted mapData targetAdmitted
  let pulledDatum := Field.Differential.ofPoint (Field.Expressions.ofMetric pullback.source) point pulledAdmitted
  let pulledConnection := Connection.ofDifferential pulledDatum
  have form : datum.form = pulledDatum.form :=
    (pullback.source_cache_of_identities mapData targetData datum identities).trans
      (pullback.source_cache mapData targetData pulledDatum).symm
  have coefficient := covariantTurning_eq_of_identities source pulledConnection identities.1 identities.2.1
    identities.2.2 velocity value derivative
  rw [coefficient, form]
  exact weightedCovariantTurning_pullback_error pullback mapData target pulledConnection grid domain positive unit
    first ((congrArg Gram.determinant form) ▸ last) orientation velocity value derivative

/-- A signed clock change multiplies the same original unweighted geodesic coefficient by its exact speed.

The retained second jet includes the speed derivative. The same metric
and connection data are used at the original chart point.
-/
public theorem covariantTurning_clock {sourceMetric : Field} {admitted : sourceMetric.Admitted point}
    {datum : Field.Differential sourceMetric point admitted} (source : Connection datum)
    (velocity acceleration : Point Rational) (speed speedDerivative : Rational) (nonzero : speed ≠ 0) :
    let scaled : Point Rational := ⟨speed * velocity.x, speed * velocity.y⟩
    let second : Point Rational :=
      ⟨speed * speed * acceleration.x + speedDerivative * velocity.x,
        speed * speed * acceleration.y + speedDerivative * velocity.y⟩
    covariantTurning source scaled scaled second = speed * covariantTurning source velocity velocity acceleration := by
  let coefficients := Expressions.ofPartials datum.expressions
  have same := covariantTurningExpression_eq coefficients rfl source
  dsimp only
  rw [← same, ← same]
  exact covariantTurningExpression_reparameterization coefficients point velocity acceleration speed speedDerivative
    nonzero

/-- Compare original regular chart turning after a possibly decreasing rational clock change.

Each side keeps its own admitted metric and connection. The exact signed
speed accounts for the clock direction. The error uses the same common
period grid and the original source turning coefficient.
-/
public theorem weightedCovariantTurning_overlap_clock_error
    {sourceMetric : Field} {admitted : sourceMetric.Admitted point}
    {datum : Field.Differential sourceMetric point admitted} (source : Connection datum)
    (target : Connection targetData) (identities : Field.CoefficientIdentities sourceMetric pullback.source)
    (grid : Quadrature) (domain : Interval.Bounds) (positive : 0 < domain.lower) (unit : domain.Contains 1)
    (first : domain.Contains targetData.form.determinant) (last : domain.Contains datum.form.determinant)
    (orientation : 0 < mapData.factor) (velocity acceleration : Point Rational)
    (speed speedDerivative : Rational) (nonzero : speed ≠ 0) :
    let scaled : Point Rational := ⟨speed * velocity.x, speed * velocity.y⟩
    let second : Point Rational :=
      ⟨speed * speed * acceleration.x + speedDerivative * velocity.x,
        speed * speed * acceleration.y + speedDerivative * velocity.y⟩
    Fraction.abs (speed * (grid.density datum.form.determinant * covariantTurning source velocity velocity acceleration)
      - grid.density targetData.form.determinant *
        covariantTurning target (transform mapData.jacobian scaled) (transform mapData.jacobian scaled)
          (mapData.pushforwardDerivative scaled scaled second)) ≤
      (2 * (1 + domain.upper) * ((1 / 2 : Rational) ^ grid.depth * Quadrature.squareScale domain domain.lower)) *
        Fraction.abs (speed * covariantTurning source velocity velocity acceleration) := by
  let scaled : Point Rational := ⟨speed * velocity.x, speed * velocity.y⟩
  let second : Point Rational :=
    ⟨speed * speed * acceleration.x + speedDerivative * velocity.x,
      speed * speed * acceleration.y + speedDerivative * velocity.y⟩
  have compared := weightedCovariantTurning_overlap_error pullback mapData source target identities grid domain
    positive unit first last orientation scaled scaled second
  have original : covariantTurning source scaled scaled second =
      speed * covariantTurning source velocity velocity acceleration :=
    covariantTurning_clock source velocity acceleration speed speedDerivative nonzero
  rw [original] at compared
  change Fraction.abs
    (speed * (grid.density datum.form.determinant * covariantTurning source velocity velocity acceleration) - _) ≤ _
  rw [show speed * (grid.density datum.form.determinant * covariantTurning source velocity velocity acceleration) =
      grid.density datum.form.determinant * (speed * covariantTurning source velocity velocity acceleration) by ring1]
  exact compared

end Purelib.Geometry.Plane.Metric.Connection.Geodesic
