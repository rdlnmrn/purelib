module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.AffineOffset.Comparison
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Transversal.Calibration.Variation
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Geometry.Surfaces.Implicit.Curvature.Cofactor
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature
import Purelib.Polynomial.Multivariate.Rational.Enclosure

/-! # Ambient normal-quarter variation at two original native crossing samples -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CrossingSample.AffinePair

open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {firstPrepared : Prepared firstInput equation} {lastPrepared : Prepared lastInput equation}
  {firstFace : Fin firstPrepared.flat.faceCount} {lastFace : Fin lastPrepared.flat.faceCount}
  {firstWeights lastWeights : Fin 3 → Rational}
  {first : FaceLift firstPrepared firstFace firstWeights} {last : FaceLift lastPrepared lastFace lastWeights}
  {firstDepth lastDepth : Nat} {left : first.CrossingSample firstDepth} {right : last.CrossingSample lastDepth}
  {firstRanges : DerivativeRanges equation (firstInput.partition.leaves.get (divNat first.cell))}
  {lastRanges : DerivativeRanges equation (lastInput.partition.leaves.get (divNat last.cell))}

/-- The finite polynomial of the original ambient gradient's quadrance. -/
private def quadrancePolynomial (equation : Sparse Rational 3) : Sparse Rational 3 :=
  let derivative := equation.coordinateDerivative
  let square := fun axis => (derivative axis).mul (derivative axis)
  ((square 0).add (square 1)).add (square 2)

/-- The same quadrance polynomial evaluates to each original retained jet's quadrance. -/
private theorem quadrancePolynomial_eval {ambient : Box} (ranges : DerivativeRanges equation ambient)
    (point : Fin 3 → Rational) :
    (quadrancePolynomial equation).eval point = (PolynomialJet.gradient ranges 2 point).quadrance := by
  rw [PolynomialJet.gradient_original]
  simp only [-eq_self, -iff_self, quadrancePolynomial, Sparse.eval_add, Sparse.eval_mul]
  rfl

/-- Bound the change in the exact two native jets' ambient normal quarter.

Positive quadrance follows from regularity of each original sampled
crossing. The two signed gap enclosures use the retained physical
displacement and common ambient enclosure of this same pair. Their
magnitudes and the cofactor enclosure give the error without a supplied
final variation bound.
-/
public def normalQuarterVariation (pair : AffinePair left right) (grid : QuarterPeriod.Quadrature)
    (firstJet : PolynomialJet firstRanges) (lastJet : PolynomialJet lastRanges)
    (leftDepth : first.interiorDepth ≤ firstDepth) (rightDepth : last.interiorDepth ≤ lastDepth) :
    {bound : Rational // Fraction.abs
      (Transversal.normalQuarter grid (PolynomialJet.gradient lastRanges 2 right.point)
          (lastJet.hessian 2 right.point) -
        Transversal.normalQuarter grid (PolynomialJet.gradient firstRanges 2 left.point)
          (firstJet.hessian 2 left.point)) ≤ bound} := by
  let leftGradient := PolynomialJet.gradient firstRanges 2 left.point
  let rightGradient := PolynomialJet.gradient lastRanges 2 right.point
  let firstHessian := firstJet.hessian 2 left.point
  let lastHessian := lastJet.hessian 2 right.point
  let floor := min 1 (min leftGradient.quadrance rightGradient.quadrance)
  let upper := max leftGradient.quadrance rightGradient.quadrance
  let cofactor := PolynomialJet.cofactorPolynomial equation
  let quadrance := quadrancePolynomial equation
  let cofactorRange := cofactor.enclose pair.ambient.axis
  let quadranceChange := pair.polynomialChange quadrance
  let cofactorChange := pair.polynomialChange cofactor
  have leftRegular : 0 < leftGradient.quadrance := Vector3.Rational.quadrance_pos _ (fun zero =>
    (left.gradient_dot_clockDirection_pos firstRanges leftDepth).ne' (by
      change leftGradient.dot first.clockDirection = 0
      rw [zero]
      exact Vector3.dot_zero_left _))
  have rightRegular : 0 < rightGradient.quadrance := Vector3.Rational.quadrance_pos _ (fun zero =>
    (right.gradient_dot_clockDirection_pos lastRanges rightDepth).ne' (by
      change rightGradient.dot last.clockDirection = 0
      rw [zero]
      exact Vector3.dot_zero_left _))
  have positive : 0 < floor := Basic.lt_min (by decide +kernel) (Basic.lt_min leftRegular rightRegular)
  have cofactorBound := cofactorRange.abs_le_magnitude
    (cofactor.eval_mem_enclose pair.ambient.axis left.point pair.left_inside)
  have quadranceGap := quadranceChange.abs_le_magnitude (pair.polynomialChange_contains quadrance)
  have cofactorGap := cofactorChange.abs_le_magnitude (pair.polynomialChange_contains cofactor)
  have leftCofactor := PolynomialJet.cofactorPolynomial_eval firstJet left.point
  have rightCofactor := PolynomialJet.cofactorPolynomial_eval lastJet right.point
  change Fraction.abs (cofactor.eval left.point) ≤ cofactorRange.magnitude at cofactorBound
  change Fraction.abs (cofactor.eval right.point - cofactor.eval left.point) ≤ cofactorChange.magnitude
    at cofactorGap
  change Fraction.abs (quadrance.eval right.point - quadrance.eval left.point) ≤ quadranceChange.magnitude
    at quadranceGap
  rw [leftCofactor] at cofactorBound
  rw [rightCofactor, leftCofactor] at cofactorGap
  unfold quadrance at quadranceGap
  rw [quadrancePolynomial_eval lastRanges, quadrancePolynomial_eval firstRanges] at quadranceGap
  exact ⟨Transversal.normalQuarterVariation floor upper cofactorRange.magnitude quadranceChange.magnitude
      cofactorChange.magnitude,
    Transversal.abs_normalQuarter_sub_le grid leftGradient rightGradient firstHessian lastHessian positive
      (Basic.min_le_left _ _) ((Basic.min_le_right _ _).trans (Basic.min_le_left _ _))
      ((Basic.min_le_right _ _).trans (Basic.min_le_right _ _))
      (Basic.le_max_left _ _) (Basic.le_max_right _ _) cofactorBound quadranceGap cofactorGap⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CrossingSample.AffinePair
