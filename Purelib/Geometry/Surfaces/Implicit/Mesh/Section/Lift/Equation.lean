module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Approximation
import Purelib.Approximation.Gaussian.Geometric.Comparison
import Purelib.Approximation.Rational.Geometric.Scale
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Original polynomial equations at lifted face coordinates -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow quarterRadius_le_scale)
open Purelib.Approximation.Rational.Geometric.Scale (quarterRadius_sum_scale)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.RationalEmbedding (normSq_realPoint realPoint realPoint_re)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}

/-- The original slope magnitude and bracket width determine a uniform squared residual scale. -/
private def residualScale (lifted : FaceLift prepared face weights) : Rational :=
  lifted.attempt.slope.magnitude ^ 2 * lifted.crossing.interval.width ^ 2

/-- The squared residual scale is nonnegative for every checked lifted face. -/
private theorem residualScale_nonneg (lifted : FaceLift prepared face weights) : 0 ≤ lifted.residualScale :=
  mul_nonneg_direct (sq_nonneg_direct _) (sq_nonneg_direct _)

/-- The original bisection sample pays the residual allowance at its own depth. -/
private theorem residualAllowance (lifted : FaceLift prepared face weights) (depth : Nat) :
    (lifted.crossingSample depth).bracket.lowerValue ^ 2 ≤ quarterRadius lifted.residualScale depth := by
  apply (lifted.crossingSample depth).residual_sq.trans_eq
  rw [residualScale, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
  ring1

/-- Read the saved original polynomial residual along the signed fiber bracket.

The samples consume the lower values that were already computed for
bisection. The squared slope magnitude and initial bracket width bound
each residual and the movement between any two later bracket depths.
-/
public def equationApproximation (lifted : FaceLift prepared face weights) : GeometricApproximation where
  sample depth := realPoint (lifted.crossingSample depth).bracket.lowerValue
  errorScale := 2 * (lifted.residualScale + lifted.residualScale)
  errorScale_nonneg := mul_nonneg_direct (by decide +kernel)
    ((zero_add (0 : Rational)).symm.trans_le
      (add_le_add_direct lifted.residualScale_nonneg lifted.residualScale_nonneg))
  later_close := by
    intro earlier later order
    let current := lifted.crossingSample earlier
    let following := lifted.crossingSample later
    apply (Norm.Bounds.normSq_sub_le_two (realPoint following.bracket.lowerValue)
      (realPoint current.bracket.lowerValue)).trans
    rw [normSq_realPoint, normSq_realPoint, quarterRadius_sum_scale]
    exact mul_le_mul_of_nonneg_left_direct
      (add_le_add_direct ((lifted.residualAllowance later).trans
        (quarterRadius_antitone lifted.residualScale_nonneg order)) (lifted.residualAllowance earlier))
      (by decide +kernel)
  centerBound := lifted.residualScale
  centerBound_nonneg := lifted.residualScale_nonneg
  sample_bounded := by
    intro depth
    rw [normSq_realPoint]
    exact (lifted.residualAllowance depth).trans (quarterRadius_le_scale lifted.residualScale_nonneg _)

/-- Each residual is the original polynomial evaluated at the same displayed Cartesian coordinates. -/
public theorem equationApproximation_sample (lifted : FaceLift prepared face weights) (depth : Nat) :
    lifted.equationApproximation.sample depth = realPoint
      (equation.eval (fun axis => ((lifted.coordinateApproximation axis).sample depth).re)) := by
  let current := lifted.crossingSample depth
  apply congrArg realPoint (current.value_eq.trans ?_)
  apply equation.eval_congr
  intro axis
  rw [coordinateApproximation_sample, realPoint_re]

/-- The original residual sample decays at the quarter-radius of its retained center bound. -/
public theorem equationApproximation_sample_bound (lifted : FaceLift prepared face weights) (depth : Nat) :
    Norm.Basic.normSq (lifted.equationApproximation.sample depth) ≤
      quarterRadius lifted.equationApproximation.centerBound depth := by
  change Norm.Basic.normSq (realPoint (lifted.crossingSample depth).bracket.lowerValue) ≤ _
  rw [normSq_realPoint]
  exact lifted.residualAllowance depth

/-- Evaluating the original equation on the lifted coordinates gives a name equivalent to exact zero.

The comparison consumes the already checked signed-bracket residual
bound. Both the coordinates and the equation use those same finite
samples, including when the point has no exact rational coordinates.
-/
public def equationApproximation_zero (lifted : FaceLift prepared face weights) :
    Equivalent lifted.equationApproximation.toApproximation (GeometricApproximation.exact 0).toApproximation :=
  lifted.equationApproximation.equivalentOfSamplesClose (GeometricApproximation.exact 0)
    lifted.residualScale lifted.residualScale_nonneg (fun depth => by
      rw [GeometricApproximation.exact_sample, Basic.sub_zero]
      change Norm.Basic.normSq (realPoint (lifted.crossingSample depth).bracket.lowerValue) ≤ _
      rw [normSq_realPoint]
      exact lifted.residualAllowance depth)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
