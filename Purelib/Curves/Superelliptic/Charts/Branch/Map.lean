module

public import Purelib.Curves.Superelliptic.Charts.Branch.Jet
public import Purelib.Approximation.Gaussian.Name.Coherent.Power.Exact
import Purelib.Tactic.Ring

open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction

/-!
# Regular coordinate maps of the original branch occurrences

The original inverse program gives the x coordinate and the displayed
branch parameter gives the y coordinate. Their actual curve and tangent
equations accompany two synchronized quadratic traces. The y derivative
is exactly one, giving a uniform nonvanishing tangent bound at ramification
points as well as away from them.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Calculus.Jet.Progressive.Quadratic

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {index : Fin curve.polynomial.natDegree}

/-- A point-independent bound on the original branch-map x derivative throughout its coordinate box. -/
@[expose] def slopeBound (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) :
    Fraction.Rational := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
      cases roots with
      | terminal _ _ =>
          exact Dense.Gaussian.Bounds.Box.denseEvalNormMajorant
            (Dense.Gaussian.GCD.derivative (Power.Gaussian.rootPolynomial 0 ⟨sheets, positive⟩)) linearBox *
              Basic.Canonical.normSq realization.down.leading⁻¹
      | higher _ _ => exact (realization.get index).powerSlopeBound ⟨sheets, positive⟩

/-- Two original parameters in one branch coordinate box have increment quadrance at most one. -/
theorem increment_unit (neighborhoods : Neighborhoods curve) {first second : Basic.Canonical}
    (firstInside : (neighborhoods.box index).Contains first)
    (secondInside : (neighborhoods.box index).Contains second) :
    Basic.Canonical.normSq (first - second) ≤ 1 := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal _ _ =>
          have diagonal : linearBox.diagonalSq ≤ 1 := by
            rw [linearBox, Geometry.Rational.Box.Square.Centered.BoxTransport.centeredBox_diagonalSq]
            decide
          rw [← Gaussian.Norm.Basic.normSq_eq_canonical (first - second)]
          exact (Geometry.Rational.Box.normSq_sub_le_diagonalSq firstInside secondInside).trans diagonal
      | higher _ _ => exact (realization.get index).power_increment_unit firstInside secondInside

namespace Coordinate

variable {point : Basic.Canonical} {inside : (neighborhoods.box index).Contains point}

/-- Map the original branch coordinate to its two actual coherent curve coordinates.

The x coordinate is the original retained inverse program; the y coordinate
is the exact displayed parameter. Both remain indexed by the same original
curve, complete branch family, occurrence and containment evidence.
-/
@[expose] def image (coordinate : Coordinate neighborhoods index point inside) : CoherentNamed × CoherentNamed :=
  (coordinate.value, CoherentNamed.Coherence.exact point)

/-- The y projection of the original branch image recovers the exact original parameter. -/
theorem image_second (coordinate : Coordinate neighborhoods index point inside) :
    coordinate.image.2 = CoherentNamed.Coherence.exact point := rfl

/-- The two original image coordinates satisfy the actual retained curve equation. -/
@[expose] def image_equation (coordinate : Coordinate neighborhoods index point inside) :
    NamedEquivalent (Name.Coherent.Power.positivePower coordinate.image.2 (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial coordinate.image.1).name := by
  have power := Name.Coherent.Power.positivePower_exact_equivalent point (sheets - 1)
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt neighborhoods.sheetsPositive)] at power
  exact power.trans coordinate.value_equation.symm

/-- The actual branch-map derivative satisfies the original curve's denominator-cleared tangent equation.

The prepared reciprocal cancels the actual original polynomial derivative.
Its product with the displayed sheet-power derivative therefore gives the
derivative of the same retained x coordinate, with y derivative one.
-/
@[expose] def image_tangent (coordinate : Coordinate neighborhoods index point inside) :
    NamedEquivalent
      (CoherentNamed.mul (Horner.polynomialEval (Dense.Gaussian.GCD.derivative curve.polynomial) coordinate.image.1)
        coordinate.slope).name
      (CoherentNamed.Coherence.exact ((sheets : Basic.Canonical) * point ^ (sheets - 1))).name :=
  let derivative := Horner.polynomialEval (Dense.Gaussian.GCD.derivative curve.polynomial) coordinate.value
  let scalar := CoherentNamed.Coherence.exact ((sheets : Basic.Canonical) * point ^ (sheets - 1))
  (Name.Coherent.Arithmetic.Product.Laws.coherentMul_comm derivative coordinate.slope).trans
    ((Name.Coherent.Arithmetic.Product.Laws.coherentMul_assoc scalar coordinate.inverseDerivative derivative).trans
      ((Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects scalar scalar
        (CoherentNamed.mul coordinate.inverseDerivative derivative) (CoherentNamed.Coherence.exact 1)
        (NamedEquivalent.refl _) coordinate.inverseDerivative_mul_eval).trans
          (Arithmetic.Mul.coherentMul_one_right scalar)))

/-- Operational agreement of the original branch images recovers equality of their exact parameters.

The y projection already retains the parameter. A nonzero difference has
positive quadrance, and requesting that very tolerance contradicts its
constant exact separation; no completed point or chosen limit is used.
-/
theorem image_parameter_eq {firstPoint secondPoint : Basic.Canonical}
    {firstInside : (neighborhoods.box index).Contains firstPoint}
    {secondInside : (neighborhoods.box index).Contains secondPoint}
    (first : Coordinate neighborhoods index firstPoint firstInside)
    (second : Coordinate neighborhoods index secondPoint secondInside)
    (equivalent : NamedEquivalent first.image.2.name second.image.2.name) : firstPoint = secondPoint := by
  if zero : firstPoint - secondPoint = 0 then
    exact Gaussian.Basic.gaussian_eq_of_sub_eq_zero zero
  else
    let difference := Gaussian.Norm.Basic.normSq (firstPoint - secondPoint)
    have positive : 0 < difference := Gaussian.Norm.Basic.normSq_pos zero
    let compared := equivalent.compare 0 0 difference positive
    have close := compared.close (Nat.le_refl compared.leftIndex) (Nat.le_refl compared.rightIndex)
    change difference < difference at close
    exact False.elim (close.2 (Fraction.Order.Basic.le_refl difference))

end Coordinate

namespace Jet

variable {firstPoint secondPoint : Basic.Canonical}
  {firstInside : (neighborhoods.box index).Contains firstPoint}
  {secondInside : (neighborhoods.box index).Contains secondPoint}
  {first : Coordinate neighborhoods index firstPoint firstInside}
  {second : Coordinate neighborhoods index secondPoint secondInside}

/-- Construct the exact y-coordinate trace on the original branch jet's displayed parameter increment.

Its base and output are the original displayed parameters, its slope is
one and its remainder is zero. It shares the exact same increment and
index type as the original retained x-coordinate trace.
-/
@[expose] def sheetTrace (_jet : Jet first second) : Trace (fun _ => firstPoint - secondPoint) :=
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

/-- The original branch map's y derivative is exactly one at every retained index. -/
theorem sheetTrace_slope (jet : Jet first second) (stage : Nat) :
    (jet.sheetTrace.certificate stage).slope = 1 := rfl

/-- The y-coordinate trace output agrees with the same original first branch image. -/
@[expose] def sheetTrace_output_equivalent (jet : Jet first second) :
    NamedEquivalent jet.sheetTrace.outputApproximation.toNamed first.image.2.name :=
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq jet.sheetTrace.outputApproximation
      (Sequence.Constant.constantApproximation firstPoint) (by intro stage; rfl))).trans
        (Sequence.Name.Exact.exact_toConstantNamed firstPoint).symm

/-- The y-coordinate trace base agrees with the same original second branch image. -/
@[expose] def sheetTrace_base_equivalent (jet : Jet first second) :
    NamedEquivalent jet.sheetTrace.baseApproximation.toNamed second.image.2.name :=
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq jet.sheetTrace.baseApproximation
      (Sequence.Constant.constantApproximation secondPoint) (by intro stage; rfl))).trans
        (Sequence.Name.Exact.exact_toConstantNamed secondPoint).symm

/-- Every original branch-map tangent has paired quadrance at least one.

The x derivative is the retained inverse-power jet slope and the y
derivative is exactly one. Their combined quadrance is therefore bounded
away from zero uniformly, including at the original ramification center.
-/
theorem image_regular (jet : Jet first second) (stage : Nat) :
    1 ≤ Basic.Canonical.normSq (jet.trace.certificate stage).slope +
      Basic.Canonical.normSq (jet.sheetTrace.certificate stage).slope := by
  rewrite [jet.sheetTrace_slope stage, Basic.Canonical.normSq_one]
  exact (Fraction.Field.zero_add 1).symm.trans_le
    (Order.Arithmetic.add_le_add_direct
      (Basic.Canonical.normSq_nonneg (jet.trace.certificate stage).slope) (Fraction.Order.Basic.le_refl 1))

/-- The retained branch x derivative satisfies the same original-box bound at every progressive index. -/
theorem slope_bound (jet : Jet first second) (stage : Nat) :
    Basic.Canonical.normSq (jet.trace.certificate stage).slope ≤ neighborhoods.slopeBound index := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
      cases roots with
      | terminal _ _ =>
          let derivative := Dense.Gaussian.GCD.derivative (Power.Gaussian.rootPolynomial 0 ⟨sheets, positive⟩)
          have inner : Basic.Canonical.normSq (derivative.eval secondPoint) ≤
              Dense.Gaussian.Bounds.Box.denseEvalNormMajorant derivative linearBox :=
            (Gaussian.Norm.Basic.normSq_eq_canonical (derivative.eval secondPoint)).symm.trans_le
              (Dense.Gaussian.Bounds.Box.normSq_eval_le_denseEvalNormMajorant derivative secondInside)
          change Basic.Canonical.normSq (derivative.eval secondPoint * realization.down.leading⁻¹) ≤ _
          rw [Basic.Canonical.normSq_mul]
          exact Order.Arithmetic.mul_le_mul_of_nonneg_right_direct inner
            (Basic.Canonical.normSq_nonneg realization.down.leading⁻¹)
      | higher _ _ =>
          let retained : RootIsolation.Track.Inverse.Neighborhood.PowerJet (neighborhood := realization.get index)
              (degree := ⟨sheets, positive⟩) (firstInside := firstInside) (secondInside := secondInside)
              first.original second.original :=
            { coefficient := jet.coefficient
              coefficient_eq := jet.coefficient_eq
              outer := jet.original }
          exact retained.slope_bound stage

/-- The paired original branch-map displacement is bounded by one original-box Lipschitz factor.

The exact y displacement equals the original parameter increment. The x
trace uses its retained uniform slope and quadratic factors, so the same
coefficient bounds the two-coordinate displacement at every finite index.
-/
theorem image_displacement_bound (jet : Jet first second) (stage : Nat) :
    Basic.Canonical.normSq
        ((jet.trace.certificate stage).output - (jet.trace.certificate stage).base) +
      Basic.Canonical.normSq
        ((jet.sheetTrace.certificate stage).output - (jet.sheetTrace.certificate stage).base) ≤
      (2 * (neighborhoods.slopeBound index + neighborhoods.quadraticFactor index) + 1) *
        Basic.Canonical.normSq (firstPoint - secondPoint) := by
  have sensitivity : (jet.trace.certificate stage).sensitivity ≤
      2 * (neighborhoods.slopeBound index + neighborhoods.quadraticFactor index) := by
    change 2 * (Basic.Canonical.normSq (jet.trace.certificate stage).slope +
      (jet.trace.certificate stage).factor) ≤ _
    rw [jet.trace_factor stage, jet.uniformFactor_eq]
    exact Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct (jet.slope_bound stage) (Fraction.Order.Basic.le_refl _)) (by decide)
  have movement := (jet.trace.certificate stage).movement_le
    (neighborhoods.increment_unit firstInside secondInside)
  have first := movement.trans (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct sensitivity
    (Basic.Canonical.normSq_nonneg (firstPoint - secondPoint)))
  exact (Order.Arithmetic.add_le_add_direct first
    (Fraction.Order.Basic.le_refl (Basic.Canonical.normSq (firstPoint - secondPoint)))).trans_eq (by ring1)

end Jet

end Purelib.Curves.Superelliptic.Branches.Neighborhoods
