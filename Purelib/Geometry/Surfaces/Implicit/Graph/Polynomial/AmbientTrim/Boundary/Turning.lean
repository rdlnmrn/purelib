module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial.AmbientTrim.Boundary
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Ports
public import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial.Connection
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.Polynomial.Multivariate.Rational.CoordinateDerivative
import Purelib.Geometry.Plane.Metric.Positive
import Purelib.Tactic.Ring

/-! # Original implicit boundary jets and induced-metric turning at retained ports -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval.Bisection (midpoint)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Field)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The positive tangent field of the original level, oriented with the kept side on its left. -/
@[expose] public def levelVelocity (level : Sparse Rational 2) (point : Point Rational) : Point Rational :=
  let gradient := polynomialSlope level point
  ⟨-gradient.y, gradient.x⟩

/-- The second coordinate jet follows the derivative of the original tangent field along itself. -/
@[expose] public def levelAcceleration (level : Sparse Rational 2) (point : Point Rational) : Point Rational :=
  let velocity := levelVelocity level point
  let hessian := polynomialHessian level point
  ⟨-(hessian.c * velocity.x + hessian.d * velocity.y), hessian.a * velocity.x + hessian.b * velocity.y⟩

/-- The geometric level velocity is the exact tangent already used by the contact orientation test. -/
public theorem levelVelocity_eq_clipTangent (level : Sparse Rational 2) (tag : Canonical) :
    levelVelocity level ⟨tag.re, tag.im⟩ =
      ⟨(clipTangent level tag).re, (clipTangent level tag).im⟩ := by
  apply Point.ext <;> dsimp only [levelVelocity, clipTangent, polynomialSlope, clipDerivative, axisIndex] <;>
    rw [Sparse.coordinateDerivative_plane]

/-- The original implicit jets satisfy both finite differential equations of the same level set.

The second equation differentiates the first along the positive level tangent.
It uses the original ordered polynomial Hessian entries.
-/
public theorem levelJets_equations (level : Sparse Rational 2) (point : Point Rational) :
    let gradient := polynomialSlope level point
    let velocity := levelVelocity level point
    let acceleration := levelAcceleration level point
    let second := polynomialHessian level point
    gradient.x * velocity.x + gradient.y * velocity.y = 0 ∧
      second.a * velocity.x ^ 2 + (second.b + second.c) * velocity.x * velocity.y + second.d * velocity.y ^ 2 +
        (gradient.x * acceleration.x + gradient.y * acceleration.y) = 0 := by
  dsimp only [levelVelocity, levelAcceleration]
  constructor <;> ring1

/-- The positive speed of the original tangent in the selected edge's signed transverse coordinate. -/
@[expose] public def portClockSpeed {level : Sparse Rational 2} {source} {cell : ClipCell level source} {depth : Nat}
    (piece : ContactPiece cell depth) (exit : Bool) (parameter : Rational) : Rational :=
  let side := piece.port exit
  orientedValue side.rising (clipDerivative level side.axis (side.point parameter))

/-- The positive clock speed reads the exact signed transverse component of the original level tangent. -/
public theorem portClockSpeed_eq_tangent {level : Sparse Rational 2} {source}
    {cell : ClipCell level source} {depth : Nat} (piece : ContactPiece cell depth) (exit : Bool)
    (parameter : Rational) :
    let side := piece.port exit
    let tag := side.point parameter
    let increasing := match side.axis with
      | .x => side.rising
      | .y => !side.rising
    portClockSpeed piece exit parameter = orientedValue increasing (side.axis.other.read (clipTangent level tag)) := by
  let side := piece.port exit
  let tag := side.point parameter
  change orientedValue side.rising (clipDerivative level side.axis tag) =
    orientedValue (match side.axis with | .x => side.rising | .y => !side.rising)
      (side.axis.other.read (clipTangent level tag))
  cases axis : side.axis
  · rfl
  · cases direction : side.rising
    · rfl
    · change clipDerivative level .y tag = -(-clipDerivative level .y tag)
      rw [neg_neg]

/-- The original retained derivative floor certifies the signed speed at any point of this enclosure. -/
public theorem portClockSpeed_pos {level : Sparse Rational 2} {source} {cell : ClipCell level source} {depth : Nat}
    (piece : ContactPiece cell depth) (exit : Bool) {parameter : Rational}
    (inside : (piece.port exit).bracket.interval.Contains parameter) :
    0 < portClockSpeed piece exit parameter :=
  (piece.port_regular exit).trans_le (piece.port_derivative_lower exit inside)

/-- The positively oriented original tangent has strictly positive induced metric quadrance. -/
public theorem portQuadrance_pos (height : Sparse Rational 2) {level : Sparse Rational 2} {source}
    {cell : ClipCell level source} {depth : Nat} (piece : ContactPiece cell depth) (exit : Bool)
    {parameter : Rational} (inside : (piece.port exit).bracket.interval.Contains parameter) :
    let tag := (piece.port exit).point parameter
    let point : Point Rational := ⟨tag.re, tag.im⟩
    0 < ((polynomialMetric height).formAt point).quadrance (levelVelocity level point) := by
  dsimp only
  apply ((polynomialMetric height).formAt _).quadrance_pos (polynomialMetric_admitted height _).2
  rw [levelVelocity_eq_clipTangent]
  intro zero
  have first := congrArg Point.x zero
  have second := congrArg Point.y zero
  change -clipDerivative level .y ((piece.port exit).point parameter) = 0 at first
  change clipDerivative level .x ((piece.port exit).point parameter) = 0 at second
  have primary : clipDerivative level (piece.port exit).axis ((piece.port exit).point parameter) = 0 := by
    cases axis : (piece.port exit).axis
    · exact second
    · have negated := congrArg (fun value : Rational => -value) first
      rw [neg_neg, show -(0 : Rational) = 0 by decide +kernel] at negated
      exact negated
  have positive := portClockSpeed_pos piece exit inside
  change 0 < orientedValue (piece.port exit).rising
    (clipDerivative level (piece.port exit).axis ((piece.port exit).point parameter)) at positive
  rw [primary] at positive
  cases sign : (piece.port exit).rising <;> rw [sign] at positive <;>
    exact (by decide +kernel : ¬ (0 : Rational) < 0) positive

/-- Evaluate one normalized original level jet in its positive transverse clock. -/
@[expose] public def levelClockTurning (height level : Sparse Rational 2) (grid : Quadrature)
    {partials : Field.Expressions (polynomialMetric height)}
    (connection : Connection.Expressions (polynomialMetric height) partials) (tag : Canonical)
    (clockSpeed : Rational) : Rational :=
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let velocity := levelVelocity level point
  let acceleration := levelAcceleration level point
  let turning := Connection.Geodesic.covariantTurningExpression connection point velocity velocity acceleration
  (grid.density ((polynomialMetric height).formAt point).determinant * turning / clockSpeed) / grid.fullTurnDenominator

/-- The normalized induced curvature coefficient per directed transverse clock at a retained port.

The first and second jets come from the original clipping polynomial.
The retained metric connection and period grid are evaluated at the same
point. Dividing by the positive clock speed gives a rate in the local
transverse coordinate and uses only exact rational operations.
-/
public def ambientPortTurning {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
    {source} {cell : ClipCell (ambientTrimPolynomial height normal ambient) source} {depth : Nat}
    (piece : ContactPiece cell depth) (exit : Bool) (grid : Quadrature)
    {partials : Field.Expressions (polynomialMetric height)}
    (connection : Connection.Expressions (polynomialMetric height) partials) (parameter : Rational) : Rational :=
  levelClockTurning height (ambientTrimPolynomial height normal ambient) grid connection
    ((piece.port exit).point parameter) (portClockSpeed piece exit parameter)

/-- The sampled coefficient is the same intrinsic turning in the directed transverse parameter.

Rescaling both original tangent arguments multiplies the geodesic rate
by the reciprocal positive clock speed. Any tangential acceleration
from that change of parameter cancels in the alternating product.
-/
public theorem ambientPortTurning_eq_intrinsic {height : Sparse Rational 2} {normal : Fin 3}
    {ambient : Sparse Rational 3} {source} {cell : ClipCell (ambientTrimPolynomial height normal ambient) source}
    {depth : Nat} (piece : ContactPiece cell depth) (exit : Bool) (grid : Quadrature)
    {partials : Field.Expressions (polynomialMetric height)}
    (connection : Connection.Expressions (polynomialMetric height) partials) {parameter : Rational}
    (inside : (piece.port exit).bracket.interval.Contains parameter) (tangential : Rational) :
    let tag := (piece.port exit).point parameter
    let point : Point Rational := ⟨tag.re, tag.im⟩
    let level := ambientTrimPolynomial height normal ambient
    let velocity := levelVelocity level point
    let acceleration := levelAcceleration level point
    let speed := (portClockSpeed piece exit parameter)⁻¹
    let directed : Point Rational := ⟨speed * velocity.x, speed * velocity.y⟩
    ambientPortTurning piece exit grid connection parameter =
      (grid.density ((polynomialMetric height).formAt point).determinant *
        Connection.Geodesic.covariantTurningExpression connection point directed directed
          ⟨speed * speed * acceleration.x + tangential * velocity.x,
            speed * speed * acceleration.y + tangential * velocity.y⟩) / grid.fullTurnDenominator := by
  dsimp only
  have nonzero := Fraction.Field.inv_ne_zero_direct (portClockSpeed_pos piece exit inside).ne'
  rw [Connection.Geodesic.covariantTurningExpression_reparameterization _ _ _ _ _ _ nonzero]
  unfold ambientPortTurning levelClockTurning
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Read the retained midpoint without identifying that rational tag with the true boundary meet. -/
public def ambientPortTagTurning {height : Sparse Rational 2} {normal : Fin 3}
    {ambient : Sparse Rational 3} {source} {cell : ClipCell (ambientTrimPolynomial height normal ambient) source}
    {depth : Nat} (piece : ContactPiece cell depth) (exit : Bool) (grid : Quadrature)
    {partials : Field.Expressions (polynomialMetric height)}
    (connection : Connection.Expressions (polynomialMetric height) partials) : Rational :=
  ambientPortTurning piece exit grid connection (midpoint (piece.port exit).bracket.interval)

/-- An original mixed-contact seam gives identical normalized geodesic coefficients at its two retained tags.

The same exact endpoint key identifies the original pivot, sign and
rational midpoint. Both sides are read with the same graph connection
and the same period cells.
-/
public theorem ambientPortTagTurning_eq_of_key_eq {height : Sparse Rational 2} {normal : Fin 3}
    {ambient : Sparse Rational 3} {source}
    {first last : ClipCell (ambientTrimPolynomial height normal ambient) source} {firstDepth lastDepth : Nat}
    (left : ContactPiece first firstDepth) (right : ContactPiece last lastDepth) (leftExit rightExit : Bool)
    (same : (left.port leftExit).key = (right.port rightExit).key) (grid : Quadrature)
    {partials : Field.Expressions (polynomialMetric height)}
    (connection : Connection.Expressions (polynomialMetric height) partials) :
    ambientPortTagTurning left leftExit grid connection = ambientPortTagTurning right rightExit grid connection := by
  let a := left.port leftExit
  let b := right.port rightExit
  have tag := a.tag_eq_of_key_eq b same
  have direction := a.direction_eq_of_key_eq b same
  let level := ambientTrimPolynomial height normal ambient
  have clock : orientedValue a.rising (clipDerivative level a.axis a.tag) =
      orientedValue b.rising (clipDerivative level b.axis b.tag) := by
    rw [direction.1, direction.2, tag]
  change levelClockTurning height level grid connection a.tag
    (orientedValue a.rising (clipDerivative level a.axis a.tag)) =
    levelClockTurning height level grid connection b.tag (orientedValue b.rising (clipDerivative level b.axis b.tag))
  rw [clock, tag]

/-- Read both directed tags of every original ordered contact arc under one retained connection and period grid. -/
public def ambientContactTurningTags (height : Sparse Rational 2) (normal : Fin 3)
    (ambient : Sparse Rational 3) {source} {depth : Nat}
    (word : ContactWord (ambientTrimPolynomial height normal ambient) source depth) (grid : Quadrature) :
    List (Rational × Rational) :=
  let connection := polynomialConnection height
  word.map fun arc =>
    (ambientPortTagTurning arc.2 false grid connection, ambientPortTagTurning arc.2 true grid connection)

end Purelib.Geometry.Surfaces.Implicit.Graph
