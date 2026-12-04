module

public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Quadratic
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Quadratic images of the same prepared original curve

The original prepared polynomial edge supplies its actual negative conjugate
square. Its readback retains the original quotient curve, derivative cache
and denominator scale; its independent winding comparison is constructed
from the supplied original whole-path clearance.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

variable {curve : RationalCurve} {start stop : Rational}

/-- The quadratic image of the same original cleared edge reads the actual curve phase with its squared denominator
scale.

Both original quotient coordinates share the retained positive denominator
quadrance. Their actual quadratic image therefore has that same scale squared;
the original prepared edge and curve owners remain unchanged.
-/
theorem negativeConjugateSquare_value (prepared : Prepared curve start stop) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) :
    Turn.Path.value prepared.edge.negativeConjugateSquare 1 time =
      Pair.scale ((curve.denominatorAt time).normSq * (curve.denominatorAt time).normSq)
        (-(Pair.multiply (prepared.position 1 time).conjugate (prepared.position 1 time).conjugate)) := by
  have source := prepared.value_eq 1 time defined
  have real := congrArg Pair.re source
  have imaginary := congrArg Pair.im source
  change prepared.edge.realPart.eval time =
    (curve.denominatorAt time).normSq * (prepared.position 1 time).re at real
  change prepared.edge.imagPart.eval time =
    (curve.denominatorAt time).normSq * (prepared.position 1 time).im at imaginary
  apply Pair.ext
  · change prepared.edge.negativeConjugateSquare.realPart.eval time = _
    rewrite [prepared.edge.negativeConjugateSquare_real, real, imaginary]
    dsimp only [Pair.scale]
    simp only [Pair.neg_re]
    dsimp only [Pair.multiply, Pair.conjugate]
    ring1
  · change prepared.edge.negativeConjugateSquare.imagPart.eval time = _
    rewrite [prepared.edge.negativeConjugateSquare_imaginary, real, imaginary]
    dsimp only [Pair.scale]
    simp only [Pair.neg_im]
    dsimp only [Pair.multiply, Pair.conjugate]
    ring1

/-- The quadratic readback uses the square of the same original strictly positive denominator scale. -/
theorem negativeConjugateSquare_scale_positive (prepared : Prepared curve start stop) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) :
    0 < (curve.denominatorAt time).normSq * (curve.denominatorAt time).normSq :=
  Purelib.Data.Rat.Fraction.Order.Arithmetic.mul_pos_direct
    (prepared.scale_positive time defined) (prepared.scale_positive time defined)

/-- Adopt a supplied cached quadratic image and independently scan it using the original-edge clearance.

The original preparation and supplied target edge remain the two owners.
Their defining equation transports the squared original clearance, while
the scanner consumes the exact supplied target table and endpoints.
No proposed winding or desired raw reading enters this construction.
-/
@[expose] def negativeConjugateSquareComparison (prepared : Prepared curve start stop)
    (image : PolynomialEdge)
    (same : image = prepared.edge.negativeConjugateSquare) (proper : image.start < image.stop)
    (clearance : Certificate prepared.edge.realPart prepared.edge.imagPart
      ⟨image.start, image.stop, proper.le⟩) : Turn.Path.Winding.Comparison image 1 :=
  let target := prepared.edge.negativeConjugateSquare_clearance clearance
  let adopted : Certificate image.realPart image.imagPart ⟨image.start, image.stop, proper.le⟩ :=
    ⟨target.bound, target.positive, by
      intro time inside
      have lower := target.lower time inside
      have coordinates := congrArg (fun value : PolynomialEdge =>
        value.realPart.eval time ^ 2 + value.imagPart.eval time ^ 2) same
      exact lower.trans_eq coordinates.symm⟩
  Turn.Path.Winding.Comparison.scan image (by decide) proper adopted

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
