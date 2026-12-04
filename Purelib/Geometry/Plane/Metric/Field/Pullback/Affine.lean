module

public import Purelib.Geometry.Plane.Metric.Field.Pullback
public import Purelib.Geometry.Plane.Metric.Field.Constant
public import Purelib.Geometry.Plane.Point.RationalMap.Affine
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Tactic.Ring

/-!
# Actual affine pullbacks of original constant metric fields

The supplied pullback retains its original coefficient product, nominal source
field and map-expression banks. Original affine first/second quotient laws
derive its Gram readback and zero first variation through the genuine metric
product rule; no constant observation is used as a derivative premise.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Field.Pullback.Affine

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {form : Gram Rational} {map : RationalMap} {expressions : RationalMap.Expressions map}

/-- The same retained source form is the original constant Gram pullback by the supplied affine matrix. -/
theorem source_form (pullback : Pullback (Field.constant form) expressions)
    (matrix : Matrix Rational) (offset : Point Rational) (original : map = RationalMap.Affine.ofMatrix matrix offset)
    (point : Point Rational) : pullback.source.formAt point = form.pullback matrix := by
  have mapDefined : map.Defined point := by
    rewrite [original]
    exact RationalMap.Affine.defined _ _ _
  rewrite [pullback.source_form point mapDefined (Field.constant_defined form _), Field.constant_formAt,
    RationalMap.Affine.jacobian matrix offset original expressions point]
  rfl

/-- The same nominal source metric measures actual endpoint displacement in the original physical affine chart. -/
theorem quadrance_displacement (pullback : Pullback (Field.constant form) expressions)
    (matrix : Matrix Rational) (offset : Point Rational) (original : map = RationalMap.Affine.ofMatrix matrix offset)
    (point first second : Point Rational) :
    (pullback.source.formAt point).quadrance (Point.Vector.displacement first second) =
      form.quadrance (Point.Vector.displacement (map.eval first) (map.eval second)) := by
  rewrite [source_form pullback matrix offset original point, Gram.pullback_quadrance]
  exact congrArg form.quadrance (RationalMap.Affine.transform_displacement matrix offset original first second)

/-- Genuine metric product variation gives zero first partials of the same nominal affine source field.

The actual target coefficient derivatives and actual original Jacobian
derivative bank both vanish. The supplied pullback and all expression
caches remain their original owners throughout the product-rule proof. -/
theorem source_derivative (pullback : Pullback (Field.constant form) expressions)
    (matrix : Matrix Rational) (offset : Point Rational) (original : map = RationalMap.Affine.ofMatrix matrix offset)
    (point : Point Rational) (direction : Fin 2) :
    pullback.source.derivative point direction = ⟨0, 0, 0, 0⟩ := by
  have mapDefined : map.Defined point := by
    rewrite [original]
    exact RationalMap.Affine.defined _ _ _
  rewrite [pullback.source_derivative point mapDefined (Field.constant_defined form _) direction,
    RationalMap.Affine.jacobian_derivative matrix offset original expressions point direction,
    pullback.composed_derivative point mapDefined (Field.constant_defined form _) direction,
    Field.constant_derivative, Field.constant_derivative]
  apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.mul, Matrix.scalarScale, Matrix.transpose] <;> ring1

end Purelib.Geometry.Plane.Metric.Field.Pullback.Affine
