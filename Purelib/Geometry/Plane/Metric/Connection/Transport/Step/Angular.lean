module

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe
public import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.RationalFunctions.Curve.Canonical.Circle.Quadratic
import Purelib.RationalFunctions.Curve.Product
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Tactic.Ring

/-!
# Actual angular readings of retained physical connection steps

The original rotation numerator determines its actual frozen coefficient.
The same physical point and quotient tangent cancel their genuine radial
normalizer in the turning form, leaving the signed original Cayley generator.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Step

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational.Plane

/-- The same retained rotation numerator has its genuine affine imaginary coordinate. -/
theorem rotation_numerator_im (frozen start time : Rational) :
    ((rotation frozen start).numeratorAt time).im = -frozen * (time - start) := by
  rewrite [rotation, RationalFunctions.Curve.RationalCurve.numeratorAt_precompose _ _ _ _
    (parameter_eval frozen start time), Circle.circle_numeratorAt]
  simp only [Gaussian.Basic.mul_im, Gaussian.Basic.one_re, Gaussian.Basic.one_im]
  have half : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = (-frozen * (time - start)) * (2 * (2 : Rational)⁻¹) := by ring1
    _ = _ := by rewrite [half]; ring1

namespace Gram

/-- The same actual quadratic rotation numerator has its parameter-independent affine imaginary reading. -/
theorem rotation_numerator_im (determinant frozen start time : Rational) :
    ((rotation determinant frozen start).numeratorAt time).im = -frozen * (time - start) := by
  rewrite [rotation, RationalFunctions.Curve.RationalCurve.numeratorAt_precompose _ _ _ _
    (parameter_eval frozen start time), Circle.quadratic_numeratorAt]
  change 2 * (-frozen * (time - start) / 2) = -frozen * (time - start)
  have half : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = (-frozen * (time - start)) * (2 * (2 : Rational)⁻¹) := by ring1
    _ = _ := by rewrite [half]; ring1

end Gram

namespace Values

variable {scale : RationalFunction 2} {map : RationalMap} {initial frozen start : Rational}
  {retainedNormalizer : RationalMap}

/-- Recover the original frozen scalar from two finite reads of the same retained rotation numerator.

Its imaginary coordinate is affine. The difference between minus one and
one is twice the original frozen coefficient, independently of translation
or the descending coefficient table's retained normalization convention.
The returned scalar can be cached before constructing angular source cells.
-/
@[expose] def frozenCoefficient
    {rotationFactory : Rational → Rational → RationalFunctions.Curve.RationalCurve}
    (values : Values scale map initial frozen start rotationFactory retainedNormalizer) : Rational :=
  (((values.rotation.numeratorAt (-1)).im - (values.rotation.numeratorAt 1).im) / 2)

/-- The finite original-numerator readback returns the same actual frozen coefficient indexing the retained step. -/
theorem frozenCoefficient_eq (values : Values scale map initial frozen start Step.rotation retainedNormalizer) :
    values.frozenCoefficient = frozen := by
  dsimp only [frozenCoefficient]
  rewrite [values.rotation_eq, rotation_numerator_im, rotation_numerator_im]
  have half : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = frozen * (2 * (2 : Rational)⁻¹) := by ring1
    _ = _ := by rewrite [half]; ring1

/-- The same finite numerator reads recover a supplied original quadratic step's true frozen scalar.

The actual factory equation and original quadratic numerator tables derive
this readback for every parameter. No scalar is assigned merely from a
curve endpoint or from an arbitrary rotation factory.
-/
theorem quadratic_frozenCoefficient_eq {determinant : Rational}
    (values : Values scale map initial frozen start (Gram.rotation determinant) retainedNormalizer) :
    values.frozenCoefficient = frozen := by
  dsimp only [frozenCoefficient]
  rewrite [values.rotation_eq, Gram.rotation_numerator_im, Gram.rotation_numerator_im]
  have half : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = frozen * (2 * (2 : Rational)⁻¹) := by ring1
    _ = _ := by rewrite [half]; ring1

/-- The actual physical step and its same quotient tangent have the negative original Cayley connection generator.

The original metric normalizer contributes only a radial tangent. Its
alternating coordinate contribution cancels algebraically. The actual
physical quadrance law and nonzero initial scale establish the denominator
needed to cancel the same retained physical turning norm.
-/
theorem turning (values : Values scale map initial frozen start)
    (circleDifferential : (Circle.circle 1).Differential)
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (time : Rational)
    (mapDefined : map.Defined ⟨time, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0) (initialNonzero : initial ≠ 0) :
    Turn.Differential.eta (⟨(values.curve.point time).re, (values.curve.point time).im⟩ : Pair Rational 1)
      ⟨(values.differential.tangent time).re, (values.differential.tangent time).im⟩ =
        -frozen / ((-frozen * (time - start) / 2) ^ 2 + 1) := by
  let position := values.curve.point time
  let tangent := values.differential.tangent time
  let coefficient := -frozen / ((-frozen * (time - start) / 2) ^ 2 + 1)
  have physicalNorm : position.normSq ≠ 0 := by
    intro zero
    have original := values.quadrance time mapDefined scaleDefined nonzero
    change _ * position.normSq = initial ^ 2 at original
    rewrite [zero, Fraction.Field.mul_zero_direct] at original
    exact Fraction.Field.mul_ne_zero_direct initialNonzero initialNonzero
      ((show initial * initial = initial ^ 2 by ring1).trans original.symm)
  have determinant : position.re * tangent.im - position.im * tangent.re = coefficient * position.normSq := by
    dsimp only [position, tangent]
    rewrite [values.point time mapDefined scaleDefined nonzero,
      values.tangent circleDifferential path source time mapDefined scaleDefined nonzero]
    generalize factor_eq : initial / scale.eval (Point.environment (map.eval ⟨time, 0⟩)) = factor
    generalize radial_eq : -(initial * Conformal.Square.variation scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩) /
        (scale.eval (Point.environment (map.eval ⟨time, 0⟩)) *
          scale.eval (Point.environment (map.eval ⟨time, 0⟩))) = radial
    generalize direction_eq : (Step.rotation frozen start).point time = direction
    dsimp only [coefficient, Canonical.normSq]
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im]
    ring1
  change (position.re * tangent.im - position.im * tangent.re) /
    (position.re * position.re + (1 : Rational) * position.im * position.im) = coefficient
  have norm : position.re * position.re + (1 : Rational) * position.im * position.im = position.normSq := by
    dsimp only [Canonical.normSq]
    ring1
  rewrite [norm, determinant, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.mul_assoc, Fraction.Field.mul_inv_cancel _ physicalNorm, Fraction.Field.mul_one_direct]
  rfl

end Values

namespace Gram

/-- Both original quotient derivative banks derive the frozen rotation's actual parameter-valued turning form.

The original positive quadratic norm and supplied circle/rotation Differential
caches determine the same signed Cayley generator. The statement does not use
a winding, period, connection balance or Euclidean reading of a Gram vector.
-/
theorem rotation_turning {determinant : Rational} (positive : 0 < determinant)
    (circle : (Circle.quadratic determinant).Differential) (frozen start : Rational)
    (differential : (rotation determinant frozen start).Differential) (time : Rational) :
    Turn.Differential.eta
      (⟨((rotation determinant frozen start).point time).re,
        ((rotation determinant frozen start).point time).im⟩ : Pair Rational determinant)
      ⟨(differential.tangent time).re, (differential.tangent time).im⟩ =
        -frozen / (1 + determinant * (-frozen * (time - start) / 2) ^ 2) := by
  let position := (rotation determinant frozen start).point time
  let coefficient := -frozen / (1 + determinant * (-frozen * (time - start) / 2) ^ 2)
  have generator := rotation_tangent positive circle frozen start differential time
  have norm := rotation_norm positive frozen start time
  rewrite [generator]
  change (position.re * (0 * position.im + coefficient * position.re) -
    position.im * (0 * position.re - determinant * coefficient * position.im)) /
      (position.re * position.re + determinant * position.im * position.im) = coefficient
  have numerator (first last rate parameter : Rational) :
      first * (0 * last + rate * first) - last * (0 * first - parameter * rate * last) =
        rate * (first * first + parameter * last * last) := by ring1
  change position.re * position.re + determinant * position.im * position.im = 1 at norm
  rewrite [numerator, norm, Fraction.Field.mul_one_direct,
    Fraction.Field.div_eq_mul_inv_direct, show (1 : Rational)⁻¹ = 1 from by decide,
    Fraction.Field.mul_one_direct]
  rfl

/-- A retained real scale normalizer preserves the same quadratic frozen-rotation angular coefficient.

The original horizontal path and its actual quotient differential determine
the normalizer derivative. The supplied rotation and product retain their
original curve-factory equations and both Differential banks. Whole-domain
point and formal product rules give the radial cancellation, rather than
differentiating a pointwise equality or assuming the desired angular law.
-/
theorem normalized_turning {determinant : Rational} (positive : 0 < determinant)
    (circle : (Circle.quadratic determinant).Differential)
    {scale : RationalFunction 2} {map : RationalMap}
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential)
    (initial frozen start : Rational)
    (normalizer : RationalMap.Horizontal (Step.normalizerMap scale map initial) 0)
    (normalizerDifferential : normalizer.curve.Differential)
    {rotationCurve : RationalCurve} (rotationOriginal : rotationCurve = rotation determinant frozen start)
    (rotationDifferential : rotationCurve.Differential)
    {target : RationalCurve} (targetOriginal : target = normalizer.curve.mul rotationCurve)
    (differential : target.Differential) (time : Rational)
    (mapDefined : map.Defined ⟨time, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (scaleNonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0)
    (initialNonzero : initial ≠ 0) :
    Turn.Differential.eta
      (⟨(target.point time).re, (target.point time).im⟩ : Pair Rational determinant)
      ⟨(differential.tangent time).re, (differential.tangent time).im⟩ =
        -frozen / (1 + determinant * (-frozen * (time - start) / 2) ^ 2) := by
  let rotationData := rotationDifferential.cast rotationOriginal
  have targetEquation := targetOriginal.trans
    (congrArg (fun retained : RationalCurve => normalizer.curve.mul retained) rotationOriginal)
  let targetData := differential.cast targetEquation
  let factor := initial / scale.eval (Point.environment (map.eval ⟨time, 0⟩))
  let radial := -(initial * Conformal.Square.variation scale (map.eval ⟨time, 0⟩)
    ⟨(source.tangent time).re, (source.tangent time).im⟩) /
      (scale.eval (Point.environment (map.eval ⟨time, 0⟩)) *
        scale.eval (Point.environment (map.eval ⟨time, 0⟩)))
  let position := (rotation determinant frozen start).point time
  let tangent := rotationData.tangent time
  have normalizerDomain := Step.normalizer_defined scale map initial ⟨time, 0⟩
    mapDefined scaleDefined scaleNonzero
  have normalizerDefined := normalizer.defined time normalizerDomain
  have rotationDefined := rotation_defined positive frozen start time
  have point :
      (⟨((normalizer.curve.mul (rotation determinant frozen start)).point time).re,
        ((normalizer.curve.mul (rotation determinant frozen start)).point time).im⟩ : Pair Rational determinant) =
      Pair.scale factor ⟨position.re, position.im⟩ := by
    rewrite [RationalCurve.point_mul _ _ time normalizerDefined rotationDefined,
      normalizer.point time normalizerDomain,
      Step.normalizer_eval scale map initial ⟨time, 0⟩ mapDefined scaleDefined scaleNonzero]
    apply Pair.ext <;> simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Pair.scale] <;> ring1
  have tangentReadback := normalizerDifferential.tangent_mul rotationData targetData time
    normalizerDefined rotationDefined
  have velocity :
      (⟨(targetData.tangent time).re, (targetData.tangent time).im⟩ : Pair Rational determinant) =
        Pair.scale factor ⟨tangent.re, tangent.im⟩ + Pair.scale radial ⟨position.re, position.im⟩ := by
    rewrite [tangentReadback, Step.normalizer_tangent path source initial normalizer normalizerDifferential time
      mapDefined scaleDefined scaleNonzero, normalizer.point time normalizerDomain,
      Step.normalizer_eval scale map initial ⟨time, 0⟩ mapDefined scaleDefined scaleNonzero]
    apply Pair.ext <;>
      simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Pair.scale, Pair.add_re, Pair.add_im] <;> ring1
  have positionNonzero : (⟨position.re, position.im⟩ : Pair Rational determinant) ≠ 0 := by
    dsimp only [position]
    rewrite [rotation_point]
    exact Circle.quadratic_point_nonzero positive _
  have factorNonzero : factor ≠ 0 := by
    intro zero
    have cancel := Fraction.Field.div_mul_cancel_of_ne initial
      (scale.eval (Point.environment (map.eval ⟨time, 0⟩))) scaleNonzero
    have erased := congrArg (fun value : Rational =>
      value * scale.eval (Point.environment (map.eval ⟨time, 0⟩))) zero
    exact initialNonzero (cancel.symm.trans (erased.trans (by ring1)))
  have angular := (Turn.Differential.scale_radial positive ⟨position.re, position.im⟩ ⟨tangent.re, tangent.im⟩
    positionNonzero factor radial factorNonzero).trans
      (rotation_turning positive circle frozen start rotationData time)
  rewrite [← point, ← velocity] at angular
  have pointOriginal := congrArg (fun retained : RationalCurve => retained.point time) targetEquation
  rewrite [← pointOriginal, RationalCurve.Differential.cast_tangent] at angular
  exact angular

end Gram

namespace Coframe

open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

/-- The actual normalized coframe-coordinate field has its retained rotation's turning coefficient.

The supplied quotient Differential and original map first bank give the
full scalar product jet. Its radial part cancels only at the genuine
normalizer domain and nonzero value, with both original nonzero ray factors.
-/
theorem coordinates_turning {parameter : Rational} (positive : 0 < parameter)
    (normalizer : RationalFunction 2) {rotationCurve : RationalCurve} {rotationStart rotationStop : Rational}
    (rotation : Prepared rotationCurve rotationStart rotationStop)
    (rotationMap : RationalMap) (rotationOriginal : rotationMap = rotation.rationalMap 0)
    (initial : Point Rational) (coordinateMap : RationalMap)
    (coordinateOriginal : coordinateMap = coordinates parameter normalizer rotationMap initial)
    (horizontal : RationalMap.Horizontal coordinateMap 0) (differential : horizontal.curve.Differential)
    (first : RationalMap.FirstDerivatives) (equations : RationalMap.FirstDerivatives.Equations coordinateMap first)
    (time : Rational) (rotationDefined : rotationCurve.denominatorAt time ≠ 0)
    (normalizerDefined : normalizer.Defined (Point.environment (⟨time, 0⟩ : Point Rational)))
    (normalizerNonzero : normalizer.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ≠ 0)
    (rotationNonzero : rotation.position parameter time ≠ 0)
    (initialNonzero : (⟨initial.x, initial.y⟩ : Pair Rational parameter) ≠ 0) :
    Turn.Differential.eta
      (⟨(horizontal.curve.point time).re, (horizontal.curve.point time).im⟩ : Pair Rational parameter)
      ⟨(differential.tangent time).re, (differential.tangent time).im⟩ =
      Turn.Differential.eta (rotation.position parameter time) (rotation.tangent parameter time) := by
  cases coordinateOriginal
  cases rotationOriginal
  let input : Point Rational := ⟨time, 0⟩
  have rotationDomain := rotation.rationalMap_defined 0 input rotationDefined
  have coordinateDomain := coordinates_defined parameter normalizer (rotation.rationalMap 0) initial input
    normalizerDefined rotationDomain
  have point := coordinates_point parameter normalizer (rotation.rationalMap 0) initial input
    normalizerDefined rotationDomain
  have coordinatePartial := coordinates_partial parameter normalizer (rotation.rationalMap 0) initial input
    normalizerDefined rotationDomain 0
  have quotientPoint := horizontal.point time coordinateDomain
  have quotientJet := horizontal.tangent_of_partials differential first equations time coordinateDomain
  rewrite [equations 0 0, equations 0 1] at quotientJet
  have rotationPoint := rotation.rationalMap_eval 0 input rotationDefined
  have rotationReal := rotation.rationalMap_partial_x 0 0 input rotationDefined
  have rotationImaginary := rotation.rationalMap_partial_y 0 0 input rotationDefined
  dsimp only at point coordinatePartial
  rewrite [rotationPoint] at point coordinatePartial
  rewrite [rotationReal, rotationImaginary] at coordinatePartial
  let ray := rotation.position parameter time
  let tangent := rotation.tangent parameter time
  let fixed : Pair Rational parameter := ⟨initial.x, initial.y⟩
  let scale := normalizer.eval (Point.environment input)
  let radial := (normalizer.derivative 0).eval (Point.environment input)
  have physicalPoint :
      (⟨(horizontal.curve.point time).re, (horizontal.curve.point time).im⟩ : Pair Rational parameter) =
        Pair.scale scale (ray * fixed) := by
    rewrite [quotientPoint, point]
    rfl
  have physicalJet : (⟨(differential.tangent time).re, (differential.tangent time).im⟩ :
      Pair Rational parameter) =
        Pair.scale scale (tangent * fixed) + Pair.scale radial (ray * fixed) := by
    rewrite [quotientJet]
    have actual := congrArg
      (fun value : Point Rational => (⟨value.x, value.y⟩ : Pair Rational parameter)) coordinatePartial
    apply actual.trans
    change (⟨radial * (ray * fixed).re + scale * (tangent * fixed).re,
      radial * (ray * fixed).im + scale * (tangent * fixed).im⟩ : Pair Rational parameter) = _
    apply Pair.ext <;> dsimp only [Pair.scale, Pair.add_re, Pair.add_im] <;> ring1
  have nonzero := Pair.mul_ne_zero_of_pos_parameter positive ray fixed rotationNonzero initialNonzero
  rewrite [physicalPoint, physicalJet,
    Turn.Differential.scale_radial positive (ray * fixed) (tangent * fixed) nonzero scale radial normalizerNonzero]
  have firstCommute : ray * fixed = fixed * ray := by
    apply Pair.ext <;> dsimp only [Pair.mul_re, Pair.mul_im] <;> ring1
  have lastCommute : tangent * fixed = fixed * tangent := by
    apply Pair.ext <;> dsimp only [Pair.mul_re, Pair.mul_im] <;> ring1
  rewrite [firstCommute, lastCommute]
  exact Turn.Differential.multiply positive fixed ray tangent initialNonzero rotationNonzero


end Coframe

end Purelib.Geometry.Plane.Metric.Connection.Transport.Step
