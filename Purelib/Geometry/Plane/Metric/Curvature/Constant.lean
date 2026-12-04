module

public import Purelib.Geometry.Plane.Metric.Curvature.Values
public import Purelib.Geometry.Plane.Metric.Curvature.Expressions
public import Purelib.Geometry.Plane.Metric.Curvature.Pullback
public import Purelib.Geometry.Plane.Metric.Field.Constant

/-!
# Actual curvature of original constant metric values

The supplied numeric chain retains its original constant coefficient field,
partial expressions and differentiated connection. Quotient readbacks give
the actual zero first and second banks, then differentiated compatibility
gives zero curvature. No numeric object is reconstructed by these laws.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature.Values

open Purelib.Data.Rat.Fraction (Rational)

variable {form : Gram Rational} {partials : Field.Expressions (Field.constant form)}
variable {expressions : Connection.Expressions (Field.constant form) partials}
variable {point : Point Rational} {admitted : (Field.constant form).Admitted point}

/-- The supplied original constant metric chain reads actual zero quotient first partials. -/
theorem constant_first (values : Values expressions point admitted) (direction : Fin 2) :
    values.data.first.get direction = ⟨0, 0, 0, 0⟩ :=
  (values.data.first_original direction).trans (Field.constant_derivative form point direction)

/-- The same supplied constant metric chain reads actual zero ordered second quotient partials. -/
theorem constant_second (values : Values expressions point admitted) (outer inner : Fin 2) :
    (values.data.second.get outer).get inner = ⟨0, 0, 0, 0⟩ :=
  (values.data.second_original outer inner).trans (Field.constant_secondDerivative form point outer inner)

/-- The original differentiated constant metric chain has zero actual curvature matrix. -/
theorem constant_matrix (values : Values expressions point admitted) :
    values.curvature.matrix = ⟨0, 0, 0, 0⟩ :=
  values.curvature.matrix_zero_of_first_second values.constant_first values.constant_second

/-- The same actual constant metric curvature cache has zero Gaussian curvature. -/
theorem constant_gaussian (values : Values expressions point admitted) : values.curvature.gaussian = 0 :=
  values.curvature.gaussian_zero_of_first_second values.constant_first values.constant_second

end Purelib.Geometry.Plane.Metric.Curvature.Values

namespace Purelib.Geometry.Plane.Metric.Curvature

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Point (RationalMap)

/-- A certified constant Gaussian value for the original selected metric.

The witness covers every admitted point and any retained original
curvature expression bank for the same field. The executable readback
is a single rational value.
-/
abbrev ConstantGaussian (metric : Field) :=
  {value : Rational // ∀ {partials : Field.Expressions metric}
    {connection : Connection.Expressions metric partials} (original : Expressions connection)
    (point : Point Rational), metric.Admitted point → original.gaussian.eval (Point.environment point) = value}

variable {form : Gram Rational} {map : RationalMap} {expressions : RationalMap.Expressions map}
variable {point : Point Rational} {mapAdmitted : expressions.Admitted point}
variable {targetPartials : Field.Expressions (Field.constant form)}
variable {targetExpressions : Connection.Expressions (Field.constant form) targetPartials}

/-- A genuine original rational pullback of a constant metric has zero actual Gaussian curvature.

Both supplied original numeric chains, the admitted map and its retained
third-partial bank are consumed by the genuine curvature transformation.
No vanishing source derivative or curvature identity is an input.
-/
theorem constant_pullback_gaussian (mapData : RationalMap.Differential expressions point mapAdmitted)
    (pullback : Field.Pullback (Field.constant form) expressions)
    (third : RationalMap.ThirdDerivatives expressions) (thirdData : third.Values mapData)
    {targetAdmitted : (Field.constant form).Admitted mapData.image}
    (targetValues : Values targetExpressions mapData.image targetAdmitted)
    {sourcePartials : Field.Expressions pullback.source}
    {sourceExpressions : Connection.Expressions pullback.source sourcePartials}
    {sourceAdmitted : pullback.source.Admitted point}
    (sourceValues : Values sourceExpressions point sourceAdmitted) : sourceValues.curvature.gaussian = 0 :=
  (gaussian_pullback mapData pullback third thirdData targetValues.differential sourceValues.differential
    sourceValues.curvature targetValues.curvature).trans targetValues.constant_gaussian

end Purelib.Geometry.Plane.Metric.Curvature
