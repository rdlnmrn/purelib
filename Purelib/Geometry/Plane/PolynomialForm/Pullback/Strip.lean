module

public import Purelib.Geometry.Plane.PolynomialForm.Pullback
import Purelib.Geometry.Plane.PolynomialForm.Green
public import Purelib.Integration.Polynomial.Multivariate.HorizontalStrip
import Purelib.Polynomial.Ascending.Rational.Integral.Bounds
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.Polynomial.Multivariate.Sparse.Coefficients
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Vector.Basic
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Tactic.Ring

/-!
# Polynomial pullback moments over horizontal strips

An original polynomial chart that preserves the ordinate compares its
signed Jacobian moment against horizontal sections using the two retained
chart side maps and independent target profiles.
-/

public section

namespace Purelib.Geometry.Plane.PolynomialForm.Pullback

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {map : RationalMap}

/-- An unchanged ordinate gives the two original ordinate partials through the stored first bank. -/
private theorem unchangedOrdinate_partial (unit : map.UnitDenominators)
    (expressions : RationalMap.Expressions map) (ordinateAxis : Fin 2)
    (unchanged : map.y.numerator = Sparse.atom ordinateAxis) (point : Point Rational) (direction : Fin 2) :
    ((expressions.first.get direction).get 1).numerator.eval (Point.environment point) =
      if ordinateAxis = direction then 1 else 0 := by
  have original := (unit.coordinate_partial expressions point direction 1).symm
  change _ = (Sparse.derivative direction map.y.numerator).eval (Point.environment point) at original
  rewrite [unchanged] at original
  exact original.trans ((RationalFunction.derivative_eval_ofPolynomial direction (Point.environment point)
    (Sparse.atom ordinateAxis)).symm.trans
      (RationalFunction.derivative_eval_coordinate (Point.environment point) ordinateAxis direction))

/-- Equal readings of the two original line tables give equal moments on a closed interval.

Restrict both original tables to real-axis inputs and compare the scalar
readings using the finite coefficient interval bound at zero.
-/
private theorem lineMoment_eq (first last : CoefficientPolynomial) (start finish : Rational) (ordered : start ≤ finish)
    (same : ∀ time, start ≤ time → time ≤ finish →
      GaussianEvaluation.eval first ⟨time, 0⟩ = GaussianEvaluation.eval last ⟨time, 0⟩) :
    Integral.definiteIntegral first ⟨start, 0⟩ ⟨finish, 0⟩ =
      Integral.definiteIntegral last ⟨start, 0⟩ ⟨finish, 0⟩ := by
  apply Integral.definiteIntegral_eq_of_scalarEval _ _ _ _ ordered
  intro time lower upper
  have original := same time lower upper
  change GaussianEvaluation.eval first (RationalEmbedding.ComplexLog.scalar time) =
    GaussianEvaluation.eval last (RationalEmbedding.ComplexLog.scalar time) at original
  rewrite [GaussianEvaluation.eval_scalar, GaussianEvaluation.eval_scalar] at original
  exact congrArg Canonical.re original

/-- The actual target primitive form has only a second component. -/
private def primitiveForm (target : Sparse Rational 2) : VectorData (Sparse Rational 2) 2 :=
  vectorOfFn fun direction => if direction.val = 0 then Sparse.zero else target.coordinatePrimitive

/-- The exact exterior of the primitive form is the original target density. -/
private theorem exterior_primitiveForm (target : Sparse Rational 2) : exterior (primitiveForm target) = target := by
  have first : (primitiveForm target) 0 = Sparse.zero := vectorOfFn_apply _ 0
  have last : (primitiveForm target) 1 = target.coordinatePrimitive := vectorOfFn_apply _ 1
  rewrite [exterior, first, last, Sparse.derivative_coordinatePrimitive]
  change Sparse.sub target Sparse.zero = target
  apply Sparse.ext_weightedSum
  intro weight
  rewrite [Sparse.weightedSum_sub]
  change _ - (0 : Rational) = _
  ring1

/-- The actual primitive coefficient follows the preserved coordinate's original first-bank entry. -/
private theorem primitiveForm_reading (unit : map.UnitDenominators) (expressions : RationalMap.Expressions map)
    (target : Sparse Rational 2) (ordinateAxis : Fin 2) (unchanged : map.y.numerator = Sparse.atom ordinateAxis)
    (point : Point Rational) (direction : Fin 2) :
    (coefficients expressions (primitiveForm target) direction).eval (Point.environment point) =
      target.coordinatePrimitive.eval (Point.environment (map.eval point)) *
        (if ordinateAxis = direction then 1 else 0) := by
  have first : (primitiveForm target) 0 = Sparse.zero := vectorOfFn_apply _ 0
  have last : (primitiveForm target) 1 = target.coordinatePrimitive := vectorOfFn_apply _ 1
  rewrite [coefficients_eval unit, first, last, Sparse.eval_zero,
    ← unit.first_eval expressions point direction 1,
    unchangedOrdinate_partial unit expressions ordinateAxis unchanged point direction]
  ring1

/-- The map ordinate reads its original preserved input coordinate. -/
private theorem ordinate_reading (unit : map.UnitDenominators) (ordinateAxis : Fin 2)
    (unchanged : map.y.numerator = Sparse.atom ordinateAxis) (point : Point Rational) :
    (map.eval point).y = Point.environment point ordinateAxis := by
  have reading := unit.coordinate_eval point 1
  change map.y.numerator.eval (Point.environment point) = (map.eval point).y at reading
  rewrite [unchanged, Sparse.eval_atom] at reading
  exact reading.symm

/-- The exact original interval reading along a target profile.

Pointwise agreement on the actual ordinate interval identifies the retained
coefficient integral with the independent target profile integral.
-/
private theorem profileMoment (start finish : Rational) (ordered : start ≤ finish)
    (line : CoefficientPolynomial) (primitive profile : Sparse Rational 2)
    (agrees : ∀ ordinate, start ≤ ordinate → ordinate ≤ finish →
      GaussianEvaluation.eval line ⟨ordinate, 0⟩ =
        ⟨primitive.eval (Point.environment ⟨profile.ordinateProfile ordinate, ordinate⟩), 0⟩) :
    (Integral.definiteIntegral line ⟨start, 0⟩ ⟨finish, 0⟩).re =
      (primitive.alongOrdinate profile).verticalIntegral start finish 0 := by
  have line_eq := lineMoment_eq line ((primitive.alongOrdinate profile).vertical 0) start finish ordered (by
    intro ordinate lower upper
    rewrite [Sparse.vertical_eval, agrees ordinate lower upper]
    change (⟨_, 0⟩ : Canonical) = ⟨Sparse.ordinateProfile (primitive.alongOrdinate profile) ordinate, 0⟩
    rewrite [Sparse.alongOrdinate_eval]
    rfl)
  rewrite [Sparse.vertical_integral] at line_eq
  exact congrArg Canonical.re line_eq

/-- The original signed pullback moment equals the independent horizontal strip moment.

The map keeps the original second coordinate. Its first coordinate can vary
with both original parameters. Only the two supplied profile readbacks enter
the target strip construction; the source moment uses the original derivative
bank. Orientation is determined by the order of the two original sides.
-/
theorem density_horizontalStrip (unit : map.UnitDenominators) (expressions : RationalMap.Expressions map)
    (box : Box) (first last target : Sparse Rational 2) (unchanged : map.y.numerator = Sparse.atom 1)
    (firstSide : ∀ ordinate, box.yLower ≤ ordinate → ordinate ≤ box.yUpper →
      (map.eval ⟨box.xLower, ordinate⟩).x = first.ordinateProfile ordinate)
    (lastSide : ∀ ordinate, box.yLower ≤ ordinate → ordinate ≤ box.yUpper →
      (map.eval ⟨box.xUpper, ordinate⟩).x = last.ordinateProfile ordinate) :
    Sparse.rectangleIntegral box (density expressions target) =
      Sparse.horizontalStripMoment box.yLower box.yUpper first last target := by
  let primitive := target.coordinatePrimitive
  let form := primitiveForm target
  let pulled := coefficients expressions form
  have original := primitiveForm_reading unit expressions target 1 unchanged
  have horizontal (ordinate : Rational) :
      (pulled 0).horizontalIntegral box.xLower box.xUpper ordinate = 0 := by
    have line := lineMoment_eq ((pulled 0).horizontal ordinate) ((Sparse.zero : Sparse Rational 2).horizontal ordinate)
      box.xLower box.xUpper box.x_valid
      (by
        intro abscissa _ _
        rewrite [Sparse.horizontal_eval, Sparse.horizontal_eval, Sparse.eval_zero]
        change (⟨(pulled 0).eval (Point.environment ⟨abscissa, ordinate⟩), 0⟩ : Canonical) = 0
        rewrite [original ⟨abscissa, ordinate⟩ 0]
        apply Data.Gaussian.Basic.ext
        · change primitive.eval (Point.environment (map.eval ⟨abscissa, ordinate⟩)) * 0 = 0
          ring1
        · rfl)
    rewrite [Sparse.horizontal_integral, Sparse.horizontal_integral] at line
    exact congrArg Canonical.re line
  have vertical (abscissa : Rational) (profile : Sparse Rational 2)
      (agrees : ∀ ordinate, box.yLower ≤ ordinate → ordinate ≤ box.yUpper →
        (map.eval ⟨abscissa, ordinate⟩).x = profile.ordinateProfile ordinate) :
      (pulled 1).verticalIntegral box.yLower box.yUpper abscissa =
        (primitive.alongOrdinate profile).verticalIntegral box.yLower box.yUpper 0 := by
    have line := profileMoment box.yLower box.yUpper box.y_valid ((pulled 1).vertical abscissa)
      primitive profile (by
        intro ordinate lower upper
        rewrite [Sparse.vertical_eval]
        let point : Point Rational := ⟨abscissa, ordinate⟩
        change (⟨(pulled 1).eval (Point.environment point), 0⟩ : Canonical) = _
        rewrite [original point 1]
        have position : map.eval point = ⟨profile.ordinateProfile ordinate, ordinate⟩ :=
          Point.ext (agrees ordinate lower upper) (ordinate_reading unit 1 unchanged point)
        rewrite [position]
        apply Data.Gaussian.Basic.ext
        · change primitive.eval (Point.environment ⟨profile.ordinateProfile ordinate, ordinate⟩) * 1 =
            primitive.eval (Point.environment ⟨profile.ordinateProfile ordinate, ordinate⟩)
          ring1
        · rfl)
    rewrite [Sparse.vertical_integral] at line
    exact line
  have source := exterior_moment_eq unit expressions form box
  change Sparse.rectangleIntegral box (exterior pulled) =
    Sparse.rectangleIntegral box (density expressions (exterior (primitiveForm target))) at source
  rewrite [exterior_primitiveForm] at source
  calc
    _ = Sparse.rectangleIntegral box (exterior pulled) := source.symm
    _ = _ := by
      rewrite [exterior, Sparse.rectangle_green, horizontal, horizontal, vertical _ last lastSide,
        vertical _ first firstSide, Sparse.horizontalStripMoment_eq]
      ring1

/-- An axis-swapped chart compares its signed moment with the independent horizontal strip moment.

The map's second physical coordinate is its original first input coordinate.
The negative traversal of the original upper side supplies the first ambient
profile and the positive traversal of the lower side supplies the last.
-/
theorem density_horizontalStrip_swapped (unit : map.UnitDenominators)
    (expressions : RationalMap.Expressions map) (box : Box) (first last target : Sparse Rational 2)
    (unchanged : map.y.numerator = Sparse.atom 0)
    (firstSide : ∀ ordinate, box.xLower ≤ ordinate → ordinate ≤ box.xUpper →
      (map.eval ⟨ordinate, box.yUpper⟩).x = first.ordinateProfile ordinate)
    (lastSide : ∀ ordinate, box.xLower ≤ ordinate → ordinate ≤ box.xUpper →
      (map.eval ⟨ordinate, box.yLower⟩).x = last.ordinateProfile ordinate) :
    Sparse.rectangleIntegral box (density expressions target) =
      Sparse.horizontalStripMoment box.xLower box.xUpper first last target := by
  let primitive := target.coordinatePrimitive
  let form := primitiveForm target
  let pulled := coefficients expressions form
  have original := primitiveForm_reading unit expressions target 0 unchanged
  have vertical (abscissa : Rational) :
      (pulled 1).verticalIntegral box.yLower box.yUpper abscissa = 0 := by
    have line := lineMoment_eq ((pulled 1).vertical abscissa) ((Sparse.zero : Sparse Rational 2).vertical abscissa)
      box.yLower box.yUpper box.y_valid (by
        intro ordinate _ _
        rewrite [Sparse.vertical_eval, Sparse.vertical_eval, Sparse.eval_zero]
        change (⟨(pulled 1).eval (Point.environment ⟨abscissa, ordinate⟩), 0⟩ : Canonical) = 0
        rewrite [original ⟨abscissa, ordinate⟩ 1]
        apply Data.Gaussian.Basic.ext
        · change primitive.eval (Point.environment (map.eval ⟨abscissa, ordinate⟩)) * 0 = 0
          ring1
        · rfl)
    rewrite [Sparse.vertical_integral, Sparse.vertical_integral] at line
    exact congrArg Canonical.re line
  have horizontal (abscissa : Rational) (profile : Sparse Rational 2)
      (agrees : ∀ ordinate, box.xLower ≤ ordinate → ordinate ≤ box.xUpper →
        (map.eval ⟨ordinate, abscissa⟩).x = profile.ordinateProfile ordinate) :
      (pulled 0).horizontalIntegral box.xLower box.xUpper abscissa =
        (primitive.alongOrdinate profile).verticalIntegral box.xLower box.xUpper 0 := by
    have line := profileMoment box.xLower box.xUpper box.x_valid ((pulled 0).horizontal abscissa)
      primitive profile (by
        intro ordinate lower upper
        rewrite [Sparse.horizontal_eval]
        let point : Point Rational := ⟨ordinate, abscissa⟩
        change (⟨(pulled 0).eval (Point.environment point), 0⟩ : Canonical) = _
        rewrite [original point 0]
        have position : map.eval point = ⟨profile.ordinateProfile ordinate, ordinate⟩ :=
          Point.ext (agrees ordinate lower upper) (ordinate_reading unit 0 unchanged point)
        rewrite [position]
        apply Data.Gaussian.Basic.ext
        · change primitive.eval (Point.environment ⟨profile.ordinateProfile ordinate, ordinate⟩) * 1 =
            primitive.eval (Point.environment ⟨profile.ordinateProfile ordinate, ordinate⟩)
          ring1
        · rfl)
    rewrite [Sparse.horizontal_integral] at line
    exact line
  have source := exterior_moment_eq unit expressions form box
  change Sparse.rectangleIntegral box (exterior pulled) =
    Sparse.rectangleIntegral box (density expressions (exterior (primitiveForm target))) at source
  rewrite [exterior_primitiveForm] at source
  calc
    _ = Sparse.rectangleIntegral box (exterior pulled) := source.symm
    _ = _ := by
      rewrite [exterior, Sparse.rectangle_green, horizontal _ last lastSide, horizontal _ first firstSide,
        vertical, vertical, Sparse.horizontalStripMoment_eq]
      ring1

end Purelib.Geometry.Plane.PolynomialForm.Pullback
