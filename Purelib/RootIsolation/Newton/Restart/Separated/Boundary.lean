module

public import Purelib.RootIsolation.Newton.Restart.Separated.State
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Linearization
import Purelib.Polynomial.Dense.Gaussian.Linear.Affine
import Purelib.Geometry.Rational.Box.Square.Centered
-- Reduce the same Newton error and dominance formulas used by the original clearance readback.
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Square.Bounds
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Square.Separated
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # A common positive boundary floor for restarted winding owners

A shared bound on the actual fibre derivative pays the Newton linearization
bound on the exact centered square. Its doubled Taylor payment then gives
a boundary floor that depends only on the common derivative scales and radius.
-/

namespace Purelib.RootIsolation.Newton.Restart.Separated.Basic.SeparatedRestartInput

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Newton.Box
open Dense.Gaussian.Newton.Box.Square

variable {p : CoefficientPolynomial} {ambient : Box}
  {separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate p ambient}

/-- The common linearization bound on a restarted square. -/
private def linearizationBound (derivativeBound radius : Rational) : Rational :=
  2 * derivativeBound * radius ^ 2

/-- Positive radius and derivative bounds give a positive linearization bound. -/
private theorem linearizationBound_pos {derivativeBound radius : Rational}
    (derivativePositive : 0 < derivativeBound) (radiusPositive : 0 < radius) :
    0 < linearizationBound derivativeBound radius :=
  Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) derivativePositive)
    (Arithmetic.pow_pos_direct radiusPositive 2)

/-- The exact Newton linearization on the centered boundary uses the common derivative bound. -/
private theorem linearizationBound_le (input : SeparatedRestartInput separation)
    {derivativeBound : Rational}
    (derivativeUpper : ∀ {z : Canonical}, ambient.Contains z →
      Norm.Basic.normSq ((Dense.Gaussian.GCD.derivative p).eval z) ≤ derivativeBound)
    {point : Canonical} (boundary : Box.Boundary.OnBoxBoundary input.centeredBox point) :
    Norm.Basic.normSq ((Linearization.newtonLinearization p input.source).eval point) ≤
      linearizationBound derivativeBound input.radius := by
  have derivative := derivativeUpper (input.sourceRefines.contains input.source.contains_anchor)
  have radial := Box.Square.Centered.centeredSquare_normSq_sub_center_le
    (Anchor.anchorNewtonCenter p input.source) input.radiusPositive.le boundary.1
  rw [Linearization.newtonLinearization, Dense.Gaussian.Linear.Affine.affineCoordinate_eval, Norm.Basic.normSq_mul]
  exact (Arithmetic.mul_le_mul_direct derivative radial (Norm.Basic.normSq_nonneg _)
    ((Norm.Basic.normSq_nonneg _).trans derivative)).trans_eq (by unfold linearizationBound; ring1)

/-- A positive shared floor for every restart with these derivative and radius budgets. -/
public def boundaryFloor (margin radius derivativeBound : Rational) : Rational :=
  ((margin * radius ^ 2) / 2) ^ 2 / (4 * linearizationBound derivativeBound radius)

/-- The common restart boundary floor is positive. -/
public theorem boundaryFloor_positive {margin radius derivativeBound : Rational}
    (marginPositive : 0 < margin) (radiusPositive : 0 < radius) (derivativePositive : 0 < derivativeBound) :
    0 < boundaryFloor margin radius derivativeBound :=
  Field.div_pos_direct
    (Arithmetic.pow_pos_direct
      (Field.div_pos_direct (Arithmetic.mul_pos_direct marginPositive (Arithmetic.pow_pos_direct radiusPositive 2))
        (by decide +kernel)) 2)
    (Arithmetic.mul_pos_direct (by decide +kernel) (linearizationBound_pos derivativePositive radiusPositive))

/-- Recover the existing centered state using a uniform derivative evaluation bound. -/
public def centeredStateWithDerivativeBound (input : SeparatedRestartInput separation)
    (degreeAtLeastTwo : 2 ≤ p.natDegree) (derivativeBound : Rational) (derivativePositive : 0 < derivativeBound)
    (derivativeUpper : ∀ {z : Canonical}, ambient.Contains z →
      Norm.Basic.normSq ((Dense.Gaussian.GCD.derivative p).eval z) ≤ derivativeBound) :
    State.WindingOne.Basic.WindingOneState p input.centeredBox :=
  input.centeredStateWithMajorant degreeAtLeastTwo (linearizationBound derivativeBound input.radius)
    (linearizationBound_pos derivativePositive input.radiusPositive)
    (fun _ boundary => linearizationBound_le input derivativeUpper boundary)

/-- The retained state occupies the exact Newton-centered replacement box. -/
public theorem centeredStateWithDerivativeBound_box (input : SeparatedRestartInput separation)
    (degreeAtLeastTwo : 2 ≤ p.natDegree) (derivativeBound : Rational) (derivativePositive : 0 < derivativeBound)
    (derivativeUpper : ∀ {z : Canonical}, ambient.Contains z →
      Norm.Basic.normSq ((Dense.Gaussian.GCD.derivative p).eval z) ≤ derivativeBound) :
    (input.centeredStateWithDerivativeBound degreeAtLeastTwo derivativeBound derivativePositive
      derivativeUpper).box = input.centeredBox := by
  unfold centeredStateWithDerivativeBound
  rfl

/-- The shared positive floor holds on the actual restarted owner's boundary. -/
public theorem centeredStateWithDerivativeBound_clearance (input : SeparatedRestartInput separation)
    (degreeAtLeastTwo : 2 ≤ p.natDegree) (derivativeBound : Rational) (derivativePositive : 0 < derivativeBound)
    (derivativeUpper : ∀ {z : Canonical}, ambient.Contains z →
      Norm.Basic.normSq ((Dense.Gaussian.GCD.derivative p).eval z) ≤ derivativeBound) :
    boundaryFloor separation.margin input.radius derivativeBound ≤
      (input.centeredStateWithDerivativeBound degreeAtLeastTwo derivativeBound derivativePositive
        derivativeUpper).clearance.bound := by
  let r := input.radius
  let original := separation.margin * r ^ 2
  let error := Bounds.newtonErrorBudget p ambient r
  have rSquare := Arithmetic.pow_pos_direct input.radiusPositive 2
  have doubled : 2 * error ≤ original := by
    have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct input.taylorSmall rSquare.le
    exact (show 2 * error = (2 * (36 * Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound p ambient *
      r ^ 2)) * r ^ 2 by unfold error Bounds.newtonErrorBudget; ring1).le.trans scaled
  have remaining : original ≤ 2 * (original - error) := by
    have difference := Arithmetic.sub_le_sub_left_direct doubled (2 * original)
    exact (show original = 2 * original - original by ring1).le.trans (difference.trans_eq (by ring1))
  have half : original / 2 ≤ original - error :=
    (Field.div_le_iff_pos (by decide +kernel : (0 : Rational) < 2)).mpr (remaining.trans_eq (by ring1))
  have originalPositive : 0 < original := Arithmetic.mul_pos_direct separation.margin_pos rSquare
  have numerator := Arithmetic.pow_le_pow_direct
    (Field.div_pos_direct originalPositive (by decide +kernel : (0 : Rational) < 2)).le half 2
  have denominatorPositive : 0 < 4 * linearizationBound derivativeBound r :=
    Arithmetic.mul_pos_direct (by decide +kernel) (linearizationBound_pos derivativePositive input.radiusPositive)
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct numerator
    (Field.inv_pos_direct denominatorPositive).le
  unfold centeredStateWithDerivativeBound
  rw [centeredStateWithMajorant_clearance_bound]
  exact scaled

end Purelib.RootIsolation.Newton.Restart.Separated.Basic.SeparatedRestartInput
