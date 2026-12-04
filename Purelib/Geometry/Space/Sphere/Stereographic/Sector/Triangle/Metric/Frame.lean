module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Metric
public import Purelib.Geometry.Plane.Metric.Field.Pullback.ConformalFrame
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Field.Conformal
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Polynomial.Multivariate.Sparse.Ring
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Compact frame action on the original sphere triangles

The original chart expression and composed metric cache construct a compact
frame action. Its domain and pointwise reading use the same triangle, map,
metric differentials and signed density as the original pullback frame.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate (Sparse)

private theorem mul_readback (left right : RationalFunction 2) : left * right = RationalFunction.mul left right := rfl
private theorem add_readback (left right : RationalFunction 2) : left + right = RationalFunction.add left right := rfl
private theorem sub_readback (left right : RationalFunction 2) : left - right = RationalFunction.sub left right := rfl
private theorem neg_readback (value : RationalFunction 2) : -value = RationalFunction.neg value := rfl
private theorem sparse_mul (left right : Sparse Rational 2) : Sparse.mul left right = left * right := rfl
private theorem sparse_add (left right : Sparse Rational 2) : Sparse.add left right = left + right := rfl
private theorem sparse_neg (value : Sparse Rational 2) : Sparse.neg value = -value := rfl

/-- The original zero off-diagonal coefficient retains its zero numerator after chart composition. -/
private theorem composed_xy_zero {map : RationalMap} {expressions : RationalMap.Expressions map}
    (pullback : Field.Pullback Stereographic.metric expressions) : pullback.composed.xy.numerator = 0 := by
  rw [pullback.composed_eq]
  dsimp only [Field.compose, Stereographic.metric, RationalFunction.compose, RationalFunction.constant,
    RationalFunction.ofPolynomial, Sparse.substitute, Purelib.Polynomial.Multivariate.Terms.substitute,
    RationalFunction.div, RationalFunction.mul, RationalFunction.inv]
  simp only [Sparse.constant_zero, sparse_mul]
  change (0 : Sparse Rational 2) * _ = 0
  exact zero_mul _

/-- Both original diagonal coefficients remain the same after the same chart composition. -/
private theorem composed_yy_xx {map : RationalMap} {expressions : RationalMap.Expressions map}
    (pullback : Field.Pullback Stereographic.metric expressions) : pullback.composed.yy = pullback.composed.xx := by
  rw [pullback.composed_eq]
  rfl

/-- The four original conformal pullback products have the compact first-column coefficient identities. -/
private theorem action_identities (a b c d k z : RationalFunction 2) (zeroNumerator : z.numerator = 0) :
    let jacobian : Matrix (RationalFunction 2) := ⟨a, b, c, d⟩
    let target : Matrix (RationalFunction 2) := ⟨k, z, z, k⟩
    let metric := Matrix.mul jacobian.transpose (Matrix.mul target jacobian)
    let determinant := jacobian.determinant
    let frame := (⟨metric.a, metric.b, RationalFunction.constant 0,
      RationalFunction.mul determinant k⟩ : Matrix (RationalFunction 2))
    let inverse := Matrix.scalarScale (RationalFunction.inv determinant) jacobian.adjugate
    let action := Matrix.mul frame inverse
    action.a.Identity (RationalFunction.mul k a) ∧
      action.b.Identity (RationalFunction.mul k c) ∧
      action.c.Identity (RationalFunction.neg (RationalFunction.mul k c)) ∧
      action.d.Identity (RationalFunction.mul k a) := by
  dsimp only [Matrix.mul, Matrix.transpose, Matrix.scalarScale, Matrix.adjugate, Matrix.determinant]
  simp only [mul_readback, add_readback, sub_readback, neg_readback]
  constructor
  · apply congrArg Sparse.terms
    dsimp only [RationalFunction.add, RationalFunction.sub, RationalFunction.mul, RationalFunction.neg,
      RationalFunction.inv, RationalFunction.constant, RationalFunction.ofPolynomial]
    simp only [zeroNumerator, sparse_mul, sparse_add, sparse_neg]
    ring1
  constructor
  · apply congrArg Sparse.terms
    dsimp only [RationalFunction.add, RationalFunction.sub, RationalFunction.mul, RationalFunction.neg,
      RationalFunction.inv, RationalFunction.constant, RationalFunction.ofPolynomial]
    simp only [zeroNumerator, sparse_mul, sparse_add, sparse_neg]
    ring1
  constructor
  · apply congrArg Sparse.terms
    dsimp only [RationalFunction.add, RationalFunction.sub, RationalFunction.mul, RationalFunction.neg,
      RationalFunction.inv, RationalFunction.constant, RationalFunction.ofPolynomial]
    simp only [Sparse.constant_zero, Sparse.constant_one, sparse_mul, sparse_add, sparse_neg]
    ring1
  · apply congrArg Sparse.terms
    dsimp only [RationalFunction.add, RationalFunction.sub, RationalFunction.mul, RationalFunction.neg,
      RationalFunction.inv, RationalFunction.constant, RationalFunction.ofPolynomial]
    simp only [Sparse.constant_zero, Sparse.constant_one, sparse_mul, sparse_add, sparse_neg]
    ring1

/-- The compact action retains the original chart Jacobian and composed sphere coefficient. -/
@[expose] def compactFrameAction {map : RationalMap} {expressions : RationalMap.Expressions map}
    (pullback : Field.Pullback Stereographic.metric expressions) : Matrix (RationalFunction 2) :=
  Field.Pullback.conformalFrameAction expressions pullback.composed.xx

/-- Each original frame/inverse entry has the compact action's exact coefficient identity.

The identities retain the original map, composed coefficient, source metric
and signed determinant product. They compare the actual finite cross-product
tables, so they also support derivative readback on both original domains.
-/
theorem compactFrameAction_identities {map : RationalMap} {expressions : RationalMap.Expressions map}
    (pullback : Field.Pullback Stereographic.metric expressions) :
    let old := Matrix.mul
      (Field.DeterminantFactor.frameExpressions pullback.source
        (RationalFunction.mul expressions.determinant pullback.composed.xx)) expressions.inverse
    let compact := compactFrameAction pullback
    old.a.Identity compact.a ∧ old.b.Identity compact.b ∧ old.c.Identity compact.c ∧ old.d.Identity compact.d := by
  have zero := composed_xy_zero pullback
  have diag := composed_yy_xx pullback
  rw [pullback.source_eq, pullback.product_eq, expressions.inverse_eq, expressions.determinant_eq]
  dsimp only [Field.DeterminantFactor.frameExpressions, compactFrameAction,
    Field.Pullback.conformalFrameAction, Field.matrixExpressions]
  rw [diag]
  cases h : expressions.jacobian with
  | mk a b c d =>
    exact action_identities a b c d pullback.composed.xx pullback.composed.xy zero

/-- The compact action is defined on the original chart and target metric domains. -/
theorem compactFrameAction_defined {map : RationalMap} {expressions : RationalMap.Expressions map}
    (pullback : Field.Pullback Stereographic.metric expressions) (point : Point Rational)
    (mapDefined : map.Defined point)
    (targetDefined : Stereographic.metric.Defined (map.eval point)) :
    Matrix.RationalFunctions.Defined (compactFrameAction pullback) (Point.environment point) :=
  Field.Pullback.conformalFrameAction_defined expressions pullback.composed.xx point mapDefined
    (pullback.composed_defined point mapDefined targetDefined).1

/-- The compact and original frame actions have the same actual first partials on their original domains.

The two complete matrix expressions keep their own denominator witnesses.
The coefficient identities differentiate their finite cross-product tables;
no derivative is inferred from a pointwise equality of frame readings.
-/
theorem compactFrameAction_partial {map : RationalMap} {expressions : RationalMap.Expressions map}
    (pullback : Field.Pullback Stereographic.metric expressions) (point : Point Rational)
    (direction : Fin 2)
    (oldDefined : Matrix.RationalFunctions.Defined
      (Matrix.mul (Field.DeterminantFactor.frameExpressions pullback.source
        (RationalFunction.mul expressions.determinant pullback.composed.xx)) expressions.inverse)
      (Point.environment point))
    (compactDefined : Matrix.RationalFunctions.Defined (compactFrameAction pullback) (Point.environment point)) :
    Matrix.RationalFunctions.eval (Point.environment point)
        (Matrix.map (RationalFunction.derivative direction) (compactFrameAction pullback)) =
      Matrix.RationalFunctions.eval (Point.environment point)
        (Matrix.map (RationalFunction.derivative direction)
          (Matrix.mul (Field.DeterminantFactor.frameExpressions pullback.source
            (RationalFunction.mul expressions.determinant pullback.composed.xx)) expressions.inverse)) := by
  have identities := compactFrameAction_identities pullback
  apply Matrix.ext
  · exact (identities.1.derivative_eval direction _ oldDefined.1 compactDefined.1).symm
  · exact (identities.2.1.derivative_eval direction _ oldDefined.2.1 compactDefined.2.1).symm
  · exact (identities.2.2.1.derivative_eval direction _ oldDefined.2.2.1 compactDefined.2.2.1).symm
  · exact (identities.2.2.2.derivative_eval direction _ oldDefined.2.2.2 compactDefined.2.2.2).symm

/-- The compact action equals the original source frame followed by the original inverse chart.

The source density is the actual signed determinant product. The original
triangle membership, target and source differentials establish its sign
and identify the same retained coefficient; no replacement frame is used.
-/
theorem compactFrameAction_frame {quarter : Quadrant} {expressions : RationalMap.Expressions (toSector quarter)}
    (pullback : Field.Pullback Stereographic.metric expressions) (sourceDensity : RationalFunction 2)
    (densityOriginal : sourceDensity = RationalFunction.mul expressions.determinant pullback.composed.xx)
    {point : Point Rational} (inside : Contains quarter point)
    {mapAdmitted : expressions.Admitted point}
    (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : Stereographic.metric.Admitted mapData.image}
    (targetData : Field.Differential Stereographic.metric mapData.image targetAdmitted)
    {sourceAdmitted : pullback.source.Admitted point}
    (sourceData : Field.Differential pullback.source point sourceAdmitted)
    (frame : Gram.Frame sourceData.form
      ((density_on quarter expressions pullback sourceDensity densityOriginal).parameterMap sourceData inside)
      (⟨1, 0⟩ : Point Rational)) :
    Matrix.RationalFunctions.eval (Point.environment point) (compactFrameAction pullback) =
      Matrix.mul frame.map.matrix mapData.inverse := by
  have coefficient := congrArg (fun form : Gram Rational => form.matrix.a)
    (pullback.composed_cache mapData targetData)
  change pullback.composed.xx.eval (Point.environment point) = targetData.form.matrix.a at coefficient
  have targetScalar : targetData.form.matrix.a = Stereographic.density.eval (Point.environment mapData.image) :=
    (congrArg (fun form : Gram Rational => form.matrix.a) targetData.form_eq).trans
      (show (Stereographic.metric.formAt mapData.image).matrix.a =
        Stereographic.density.eval (Point.environment mapData.image) from rfl)
  have target : targetData.form.matrix = Matrix.scalarScale
      (pullback.composed.xx.eval (Point.environment point)) Matrix.identity := by
    rewrite [coefficient, targetScalar, targetData.form_eq]
    change ((Field.conformal Stereographic.density).formAt mapData.image).matrix = _
    rewrite [Field.Conformal.formAt]
    apply Matrix.ext <;> dsimp only [Gram.ofCoefficients, Gram.ofMatrix, Matrix.scalarScale, Matrix.identity] <;> ring1
  have signed := (density_on quarter expressions pullback sourceDensity densityOriginal).parameterMap_factor
    sourceData inside
  have density := (density_cache pullback sourceDensity densityOriginal inside mapData targetData sourceData).1
  rewrite [density, ← coefficient, Purelib.Data.Rat.Fraction.mul_comm] at signed
  exact Field.Pullback.conformalFrameAction_frame pullback mapData targetData sourceData frame
    pullback.composed.xx target signed

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
