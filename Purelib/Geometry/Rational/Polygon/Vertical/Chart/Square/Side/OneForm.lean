module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Incidence
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source.Curve
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Cast
import Purelib.Tactic.Ring

/-! # Actual one-form coefficients on paired directed polygon square sides -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface.SquareSide

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Cast (ofCoordinate_re ofCoordinate_im)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Plane.Point.Vector (displacement opposite)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.Crossing
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}

/-- The original affine Gaussian box-side point is the affine combination in the native coordinate plane. -/
private theorem nativePoint_original (side : SquareSide triangles) (time : Rational) :
    Chain.point (Affine.line (Corners.sideStart Box.unit side.2)
        (Corners.sideFinish Box.unit side.2 - Corners.sideStart Box.unit side.2) time) = side.nativePoint time := by
  unfold Affine.line nativePoint nativeStart nativeFinish affineCombination
  apply Point.ext
  all_goals
    simp only [Chain.point, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im,
      ofCoordinate_re, ofCoordinate_im]
    ring1

/-- The original affine Gaussian side direction is the same native signed displacement. -/
private theorem nativeDirection_original (side : SquareSide triangles) :
    Chain.point (Corners.sideFinish Box.unit side.2 - Corners.sideStart Box.unit side.2) =
      displacement side.nativeStart side.nativeFinish := by
  exact Point.ext (Basic.sub_re _ _) (Basic.sub_im _ _)

/-- The literal pulled box-edge coefficient reads the original physical one-form on the actual Jacobian velocity.

Both forms and original chart partials remain the selected inputs. The
point and displacement come from the same directed native unit side.
-/
theorem pullbackCoefficient_eq (surface : triangles.Surface) (side : SquareSide triangles)
    (expressions : RationalMap.Expressions (surface.squareMap side.1)) (forms : VectorData (RationalFunction 2) 2)
    (time : Rational) (low : 0 ≤ time) (high : time ≤ 1)
    (defined : ∀ component, (forms.get component).Defined (environment (side.point surface time))) :
    (Box.unit.sideCoefficient
      (RationalMap.pullbackForm expressions (RationalMap.composeForm (surface.squareMap side.1) forms))
      side.2 time).re = RationalForm.value forms (side.point surface time) (side.velocity expressions time) := by
  rw [Box.sideCoefficient_value]
  change RationalForm.value _ (Chain.point (Affine.line (Corners.sideStart Box.unit side.2)
    (Corners.sideFinish Box.unit side.2 - Corners.sideStart Box.unit side.2) time))
    (Chain.point (Corners.sideFinish Box.unit side.2 - Corners.sideStart Box.unit side.2)) = _
  rw [nativePoint_original side time, nativeDirection_original side]
  exact RationalMap.pullbackForm_value expressions (RationalMap.composeForm_original _ forms) _ _
    (surface.squareMap_defined side.1 (side.nativePoint time) (side.nativePoint_mem time low high)) defined

/-- The original pulled box-edge coefficients reverse at the same physical point with opposite velocity.

This identity is before any averaging or finite mesh comparison. It
preserves the original chosen quotient one-form and both original chart
coefficient banks.
-/
theorem Reversed.pullbackCoefficient_reverse {surface : triangles.Surface} {first last : SquareSide triangles}
    (reversed : Reversed surface first last)
    (firstExpr : RationalMap.Expressions (surface.squareMap first.1))
    (lastExpr : RationalMap.Expressions (surface.squareMap last.1))
    (forms : VectorData (RationalFunction 2) 2) (time : Rational) (low : 0 ≤ time) (high : time ≤ 1)
    (defined : ∀ component, (forms.get component).Defined (environment (last.point surface time))) :
    (Box.unit.sideCoefficient
      (RationalMap.pullbackForm lastExpr (RationalMap.composeForm (surface.squareMap last.1) forms))
      last.2 time).re =
      -(Box.unit.sideCoefficient
        (RationalMap.pullbackForm firstExpr (RationalMap.composeForm (surface.squareMap first.1) forms))
        first.2 (1 - time)).re := by
  have geometry := reversed.read firstExpr lastExpr time low high
  have firstDefined : ∀ component, (forms.get component).Defined (environment (first.point surface (1 - time))) :=
    geometry.1 ▸ defined
  have nonnegative := Data.Rat.Fraction.Order.Arithmetic.sub_nonneg_direct high
  have bounded : 1 - time ≤ 1 :=
    (Data.Rat.Fraction.Order.Arithmetic.sub_le_sub_left_direct low 1).trans_eq (by ring1)
  rw [pullbackCoefficient_eq surface last lastExpr forms time low high defined,
    pullbackCoefficient_eq surface first firstExpr forms (1 - time) nonnegative bounded firstDefined,
    geometry.1, geometry.2]
  dsimp only [RationalForm.value, opposite]
  ring1

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface.SquareSide

end
