module

public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Jet
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
public import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Tactic.Ring

open Purelib.Data.Gaussian

/-!
# Regular maps of original polynomial power-sheet neighborhoods

The displayed parameter and original inverse-sheet program give the two
actual coordinates of the power equation. Their tangent law uses the same
prepared source derivative. Paired progressive traces retain the original
parameter projection, uniform factors and a nonvanishing derivative bound.
-/

public section

namespace Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Calculus.Jet.Progressive.Quadratic
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {degree : Nat.Positive.RootDegree} {count : Nat} {site : ObservationNeighborhood polynomial count}
  {ambient : Box} {track : Power.Track (polynomial.eval site.center) degree ambient}
  {neighborhood : Neighborhood polynomial degree site track}

/-- Map the original polynomial parameter to its exact base coordinate and retained inverse-sheet coordinate. -/
@[expose] def image (coordinates : Coordinates neighborhood) (point : Basic.Canonical)
    (inside : coordinates.box.Contains point) (coordinate : coordinates.Coordinate point inside) :
    CoherentNamed × CoherentNamed := (CoherentNamed.Coherence.exact point, coordinate.value)

/-- The original parameter is recovered exactly by the first projection of its retained sheet image. -/
theorem image_first (coordinates : Coordinates neighborhood) (point : Basic.Canonical)
    (inside : coordinates.box.Contains point) (coordinate : coordinates.Coordinate point inside) :
    (coordinates.image point inside coordinate).1 = CoherentNamed.Coherence.exact point := rfl

/-- The actual original sheet image satisfies the polynomial-coordinate power equation. -/
@[expose] def image_equation (coordinates : Coordinates neighborhood) (point : Basic.Canonical)
    (inside : coordinates.box.Contains point) (coordinate : coordinates.Coordinate point inside) :
    NamedEquivalent
      (Name.Coherent.Power.positivePower (coordinates.image point inside coordinate).2 (degree.value - 1)).name
      (Horner.polynomialEval polynomial (coordinates.image point inside coordinate).1).name :=
  (coordinates.power_equation point inside coordinate).trans (Horner.polynomialEval_exact polynomial point).symm

/-- The actual inverse-polynomial derivative consumes the original prepared source derivative reciprocal. -/
@[expose] def slope (coordinates : Coordinates neighborhood) (point : Basic.Canonical)
    (inside : coordinates.box.Contains point) (coordinate : coordinates.Coordinate point inside) : CoherentNamed :=
  CoherentNamed.mul (CoherentNamed.Coherence.exact ((Dense.Gaussian.GCD.derivative polynomial).eval point))
    coordinate.inverseDerivative

/-- The original sheet derivative satisfies the denominator-cleared polynomial-coordinate tangent equation.

The derivative of the original source power polynomial is evaluated at the
same retained sheet coordinate. Its prepared reciprocal cancels that actual
evaluation, leaving the original parameter-polynomial derivative.
-/
@[expose] def image_tangent (coordinates : Coordinates neighborhood) (point : Basic.Canonical)
    (inside : coordinates.box.Contains point) (coordinate : coordinates.Coordinate point inside) :
    NamedEquivalent
      (CoherentNamed.mul
        (Horner.polynomialEval (Dense.Gaussian.GCD.derivative
          (Polynomial.Power.Gaussian.rootPolynomial (polynomial.eval site.center) degree)) coordinate.value)
        (coordinates.slope point inside coordinate)).name
      (CoherentNamed.Coherence.exact ((Dense.Gaussian.GCD.derivative polynomial).eval point)).name :=
  let derivative := Horner.polynomialEval (Dense.Gaussian.GCD.derivative
    (Polynomial.Power.Gaussian.rootPolynomial (polynomial.eval site.center) degree)) coordinate.value
  let scalar := CoherentNamed.Coherence.exact ((Dense.Gaussian.GCD.derivative polynomial).eval point)
  (Name.Coherent.Arithmetic.Product.Laws.coherentMul_comm derivative
    (coordinates.slope point inside coordinate)).trans
    ((Name.Coherent.Arithmetic.Product.Laws.coherentMul_assoc scalar coordinate.inverseDerivative derivative).trans
      ((Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects scalar scalar
        (CoherentNamed.mul coordinate.inverseDerivative derivative) (CoherentNamed.Coherence.exact 1)
        (NamedEquivalent.refl _) (Owner.Local.Fibre.Neighborhood.Coordinate.inverseDerivative_mul_source
          (neighborhood := coordinates.inverse.fibre) (inside := coordinates.target_inside inside) coordinate)).trans
        (Arithmetic.Mul.coherentMul_one_right scalar)))

namespace Jet

variable {coordinates : Coordinates neighborhood} {firstPoint secondPoint : Basic.Canonical}
  {firstInside : coordinates.box.Contains firstPoint} {secondInside : coordinates.box.Contains secondPoint}
  {first : coordinates.Coordinate firstPoint firstInside} {second : coordinates.Coordinate secondPoint secondInside}

/-- Construct the exact original parameter-projection trace paired with the retained inverse-polynomial jet. -/
@[expose] def parameterTrace (_jet : Jet coordinates firstPoint secondPoint firstInside secondInside first second) :
    Trace (fun _ => firstPoint - secondPoint) :=
  Trace.exact
    { base := secondPoint
      output := firstPoint
      slope := 1
      remainder := 0
      expansion := by ring1
      factor := 0
      factor_nonneg := Fraction.Order.Basic.le_refl 0
      remainder_le := by
        rewrite [Basic.Canonical.normSq_zero, Fraction.Field.zero_mul_direct]
        exact Fraction.Order.Basic.le_refl 0 }

/-- Every paired original sheet-map derivative has quadrance at least one, including at the observation center. -/
theorem image_regular (jet : Jet coordinates firstPoint secondPoint firstInside secondInside first second)
    (index : Nat) :
    1 ≤ Basic.Canonical.normSq (jet.parameterTrace.certificate index).slope +
      Basic.Canonical.normSq (jet.uniformTrace.certificate index).slope := by
  change 1 ≤ Basic.Canonical.normSq 1 +
    Basic.Canonical.normSq (jet.uniformTrace.certificate index).slope
  rw [Basic.Canonical.normSq_one]
  exact (show (1 : Fraction.Rational) = 1 + 0 by ring1).trans_le
    (Fraction.Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl 1)
      (Basic.Canonical.normSq_nonneg (jet.uniformTrace.certificate index).slope))

/-- The paired original sheet-map displacement satisfies one uniform original parameter-box bound.

The parameter projection retains the exact displayed increment. The inverse
trace consumes its original uniform factor and slope bound, with the same
parameter-box diagonal controlling its quadratic sensitivity.
-/
theorem image_displacement_bound
    (jet : Jet coordinates firstPoint secondPoint firstInside secondInside first second) (index : Nat) :
    Basic.Canonical.normSq
        ((jet.parameterTrace.certificate index).output - (jet.parameterTrace.certificate index).base) +
      Basic.Canonical.normSq
        ((jet.uniformTrace.certificate index).output - (jet.uniformTrace.certificate index).base) ≤
      (1 + 2 * (coordinates.slopeBound + coordinates.quadraticFactor * coordinates.box.diagonalSq)) *
        Basic.Canonical.normSq (firstPoint - secondPoint) := by
  have sensitivity : (jet.uniformTrace.certificate index).sensitivityAt coordinates.box.diagonalSq ≤
      2 * (coordinates.slopeBound + coordinates.quadraticFactor * coordinates.box.diagonalSq) := by
    change 2 * (Basic.Canonical.normSq (jet.uniformTrace.certificate index).slope +
      (jet.uniformTrace.certificate index).factor * coordinates.box.diagonalSq) ≤ _
    rw [jet.uniformTrace_factor index]
    exact Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Fraction.Order.Arithmetic.add_le_add_direct (jet.slope_bound index) (Fraction.Order.Basic.le_refl _)) (by decide)
  have within : Basic.Canonical.normSq (firstPoint - secondPoint) ≤ coordinates.box.diagonalSq := by
    rw [← Gaussian.Norm.Basic.normSq_eq_canonical (firstPoint - secondPoint)]
    exact coordinates.box.normSq_sub_le_diagonalSq firstInside secondInside
  have movement := (jet.uniformTrace.certificate index).movement_le_of_increment_bound within
  have paid := movement.trans (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct sensitivity
    (Basic.Canonical.normSq_nonneg (firstPoint - secondPoint)))
  exact (Fraction.Order.Arithmetic.add_le_add_direct
    (Fraction.Order.Basic.le_refl (Basic.Canonical.normSq (firstPoint - secondPoint))) paid).trans_eq
      (by ring1)

end Jet

end Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates
