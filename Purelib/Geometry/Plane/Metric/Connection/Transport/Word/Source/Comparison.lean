module

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Source.Chord
import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Source.Construction
import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Source.Based

import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Bounds

/-!
# Transport angular comparisons

Relate original based directions and angular source observations.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Entry.AngularSource.Traversal.Based

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {scale : RationalFunction 2} {map : RationalMap} {path : RationalMap.Horizontal map 0}
  {differential : path.curve.Differential} {coefficient : Rational → Rational} {determinant : Rational}
  {normalizerFamily : Rational → RationalMap}
  {bank : Bank scale path differential coefficient (Step.Gram.rotation determinant)
    (Word.Quadratic.multiply determinant) normalizerFamily} {factory : Factory}

/-- Independently retained adjacent based scans meet at their SAME original chronological prefix phase.

Both actual source/preparation/scan owners remain supplied. Their genuine
endpoint readbacks identify the common original prefix; the scalar index
succession derives the direction equality without a proposed meeting,
count, closure or replacement normalization sample.
-/
theorem directions_meet (reading : Word.Path bank) (before after : Word.Path.Index bank)
    (beforeSource : AngularSource (reading.entry before) factory)
    (afterSource : AngularSource (reading.entry after) factory)
    (beforeUnit : Traversal.Preparation beforeSource) (afterUnit : Traversal.Preparation afterSource)
    (positive : 0 < determinant)
    (first : Scan (reading := reading) (index := before) (source := beforeSource) (unit := beforeUnit) positive)
    (last : Scan (reading := reading) (index := after) (source := afterSource) (unit := afterUnit) positive)
    (successor : before.val + 1 = after.val) :
    (comparison first).traversal.terminal.direction = (comparison last).traversal.initial.direction := by
  have indexed (left right : Nat) (leftBound : left ≤ bank.entries.length)
      (rightBound : right ≤ bank.entries.length) (same : left = right) :
      reading.rotationPrefix left leftBound = reading.rotationPrefix right rightBound := by
    cases same
    rfl
  have common := indexed (before.val + 1) after.val before.isLt after.isLt.le successor
  apply Direction.ext
  exact (terminal_direction first).trans
    ((congrArg (fun value : Canonical => Direction.normalizedPair
      (⟨value.re, value.im⟩ : Pair Rational determinant)) common).trans (initial_direction last).symm)

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Entry.AngularSource.Traversal.Based

end

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Entry.AngularSource

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.Canonical

/-- Actual retained expression bounds pay the default Cayley source's signed affine coefficient discrepancy.

The original entry, frozen scalar, source tables and complete programme
remain unchanged. A parameter-one view adopts the same saved fields only
inside the proof; its factory equations specialize the existing quadratic
estimate. Both actual quotient domains, their coefficient readings and the
original secant and value certificates remain explicit.
-/
theorem error_le {scale : RationalFunction 2} {map : RationalMap} {path : RationalMap.Horizontal map 0}
    {differential : path.curve.Differential} {coefficient : Rational → Rational}
    {entry : Entry scale path differential coefficient} (angular : AngularSource entry)
    (circle : (Circle.circle 1).Differential) (expression : RationalPolynomial)
    (floor secantBound valueBound : Rational) (secantNonnegative : 0 ≤ secantBound)
    (valueNonnegative : 0 ≤ valueBound) (time parameter : Rational)
    (affineTime : time = entry.interval.start + angular.width * parameter)
    (lower : entry.interval.start ≤ time) (upper : time ≤ entry.interval.finish)
    (widthLe : entry.interval.finish - entry.interval.start ≤ 1)
    (startDefined : expression.Defined (Cast.Path.ofCoordinate entry.interval.start))
    (timeDefined : expression.Defined (Cast.Path.ofCoordinate time))
    (startOriginal : expression.eval (Cast.Path.ofCoordinate entry.interval.start) =
      (⟨coefficient entry.interval.start, 0⟩ : Canonical))
    (timeOriginal : expression.eval (Cast.Path.ofCoordinate time) = (⟨coefficient time, 0⟩ : Canonical))
    (secant : expression.SecantBounds (Cast.Path.ofCoordinate time)
      (Cast.Path.ofCoordinate entry.interval.start) floor secantBound)
    (value : expression.ValueBounds (Cast.Path.ofCoordinate entry.interval.start) floor valueBound) :
    Norm.Basic.normSq ((⟨angular.width * coefficient time, 0⟩ : Canonical) -
      angular.expression.eval ⟨parameter, 0⟩) ≤
        Quadratic.angularScale 1 floor secantBound valueBound * angular.width ^ 4 := by
  let initial := scale.eval (Point.environment (map.eval (⟨entry.interval.start, 0⟩ : Point Rational)))
  let frozen := coefficient entry.interval.start
  let framed : Entry scale path differential coefficient (Step.Gram.rotation 1) :=
    ⟨entry.interval, Step.Values.ofCurves scale map initial frozen entry.interval.start
      entry.values.normalizer entry.values.normalizerDifferential entry.values.rotation
      (entry.values.rotation_eq.trans (Step.Gram.rotation_one frozen entry.interval.start).symm)
      entry.values.rotationDifferential entry.values.curve entry.values.curve_eq entry.values.differential
      entry.values.normalizerMap⟩
  have positive : (0 : Rational) < 1 := by decide
  have expressionOriginal : angular.expression = Step.Angular.Quadratic.expression 1 angular.frozen angular.width :=
    angular.expression_eq.trans (Step.Angular.Quadratic.expression_one angular.frozen angular.width).symm
  have programOriginal : angular.program = Step.Angular.Quadratic.ofExpression 1 positive
      angular.frozen angular.width angular.expression expressionOriginal :=
    angular.program_eq.trans (Step.Angular.Quadratic.ofExpression_one positive angular.frozen angular.width
      angular.expression expressionOriginal).symm
  let paired : AngularSource framed
      ⟨Step.Angular.Quadratic.expression 1, Step.Angular.Quadratic.ofExpression 1 positive⟩ :=
    ofProgram framed _ angular.frozen angular.width
      ((angular.frozen_eq.trans entry.values.frozenCoefficient_eq).trans
        framed.values.quadratic_frozenCoefficient_eq.symm)
      angular.width_eq angular.expression expressionOriginal angular.program programOriginal
  have pairedWidth : paired.width = angular.width := by
    dsimp only [paired]
    rewrite (config := {transparency := .default}) [ofProgram_original]
    rfl
  have pairedExpression : paired.expression = angular.expression := by
    dsimp only [paired]
    rewrite (config := {transparency := .default}) [ofProgram_original]
    rfl
  have pairedAffine : time = framed.interval.start + paired.width * parameter := by
    rewrite [pairedWidth]
    exact affineTime
  have actual := quadratic_error_le positive paired (circle.cast Circle.quadratic_one.symm) expression
    floor secantBound valueBound secantNonnegative valueNonnegative time parameter pairedAffine lower upper widthLe
    startDefined timeDefined startOriginal timeOriginal secant value
  rewrite [pairedWidth, pairedExpression] at actual
  change Norm.Basic.normSq ((⟨angular.width * coefficient time, 0⟩ : Canonical) -
    angular.expression.eval ⟨parameter, 0⟩) ≤
      Quadratic.angularScale 1 floor secantBound valueBound * angular.width ^ 4 / 1 at actual
  have inverseOne : (1 : Rational)⁻¹ = 1 := by decide
  rewrite [Fraction.Field.div_eq_mul_inv_direct, inverseOne, Fraction.Field.mul_one_direct] at actual
  exact actual

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Entry.AngularSource

end
