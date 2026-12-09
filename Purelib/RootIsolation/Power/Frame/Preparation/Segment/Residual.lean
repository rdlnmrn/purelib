module

public import Purelib.RootIsolation.Power.Frame.Preparation.Segment
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Anchor
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Polynomial.Power.Gaussian
public import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

/-! The actual prepared root centres are retained Newton updates.
Their quadratic residual and the finite Taylor interpolation bound compare
the complete root chord with the affine interpolation of its radicands,
using the original cached budget and actual selected move labels.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Segment.Budget

open Purelib.RootIsolation.Power.Frame
open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Polynomial.Dense.Gaussian.Newton.Box

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {start finish : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
  {segment : Geometry.ClearPath.ClearSegment polynomial baseAmbient start finish}

/-- The cached Taylor coefficient and radius bound every retained Newton centre's squared power residual. -/
@[expose] def residualBound (budget : Budget segment degree) : Fraction.Rational :=
  budget.taylor * (budget.radius ^ 2) ^ 2

/-- The original retained Newton residual budget is positive. -/
theorem residualBound_positive (budget : Budget segment degree) : 0 < budget.residualBound :=
  Order.Arithmetic.mul_pos_direct budget.taylor_positive
    (Order.Arithmetic.pow_pos_direct (Order.Arithmetic.pow_pos_direct budget.radius_positive 2) 2)

/-- Radius ordering controls the residuals of original budgets over the same polynomial ambient. -/
theorem residualBound_le_of_radius_le {otherStart otherFinish : Gaussian.Basic.Canonical}
    {otherSegment : Geometry.ClearPath.ClearSegment polynomial baseAmbient otherStart otherFinish}
    (budget : Budget segment degree) (other : Budget otherSegment degree)
    (radiusLe : other.radius ≤ budget.radius) : other.residualBound ≤ budget.residualBound := by
  have squares := Order.Arithmetic.pow_le_pow_direct other.radius_positive.le radiusLe 2
  have fourth := Order.Arithmetic.pow_le_pow_direct
    (Order.Arithmetic.pow_nonneg_direct other.radius_positive.le 2) squares 2
  exact (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct fourth other.taylor_positive.le).trans_eq
    (congrArg (fun coefficient => coefficient * (budget.radius ^ 2) ^ 2)
      (budget.taylor_eq_of_same_ambient other).symm)

/-- The original radius payment bounds the complete moved-root chord error by one sixty-fourth of its derivative margin.
-/
theorem residualBound_small (budget : Budget segment degree) : 4096 * budget.residualBound ≤ margin segment / 64 := by
  have radiusCap : budget.radius ≤ (1 / 8 : Fraction.Rational) := by
    rewrite [budget.radius_eq]
    exact Newton.Restart.Separated.Radius.le_eighth _ _
  have radiusLinear : budget.radius ≤ (margin segment / (8 * budget.taylor)) / 64 := by
    rewrite [budget.radius_eq_margin]
    exact Fraction.Order.Basic.min_le_right _ _
  have paid := (Fraction.Order.Field.le_div_iff_pos
    (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide))).mp radiusLinear
  have paid := (Fraction.Order.Field.le_div_iff_pos
    (Order.Arithmetic.mul_pos_direct (by decide) budget.taylor_positive)).mp paid
  have linear : 512 * budget.taylor * budget.radius ≤ margin segment :=
    (show 512 * budget.taylor * budget.radius = (budget.radius * 64) * (8 * budget.taylor) by ring1).trans_le paid
  have eighthCancel : (1 / 8 : Fraction.Rational) * 8 = 1 :=
    Fraction.Field.div_mul_cancel_of_ne 1 8 (by decide)
  have cubeCancel : (1 / 8 : Fraction.Rational) ^ 3 * 512 = 1 := by
    calc
      _ = ((1 / 8 : Fraction.Rational) * 8) ^ 3 := by ring1
      _ = 1 := by rewrite [eighthCancel]; rfl
  have cubic : budget.radius ^ 3 * 512 ≤ 1 :=
    (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Order.Arithmetic.pow_le_pow_direct budget.radius_positive.le radiusCap 3)
      (Fraction.Cast.Order.natCast_pos_direct (n := 512) (by decide)).le).trans_eq cubeCancel
  apply (Fraction.Order.Field.le_div_iff_pos
    (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide))).mpr
  calc
    (4096 * budget.residualBound) * 64 =
        (512 * budget.taylor * budget.radius) * (budget.radius ^ 3 * 512) := by unfold residualBound; ring1
    _ ≤ margin segment * (budget.radius ^ 3 * 512) :=
      Order.Arithmetic.mul_le_mul_of_nonneg_right_direct linear
        (Order.Arithmetic.mul_nonneg_direct
          (Order.Arithmetic.pow_nonneg_direct budget.radius_positive.le 3)
          (Fraction.Cast.Order.natCast_pos_direct (n := 512) (by decide)).le)
    _ ≤ margin segment * 1 :=
      Order.Arithmetic.mul_le_mul_of_nonneg_left_direct cubic (margin_positive segment).le
    _ = margin segment := Fraction.Field.mul_one_direct _

/-- The same cached residual and movement budgets pay a quarter-margin error against the actual polynomial image.

The Newton chord comparison consumes the residual budget. Comparing the
radicand chord with the polynomial image consumes four original movement
budgets, and the squared triangle estimate combines those two quantities.
-/
theorem imageResidualBound_small (budget : Budget segment degree) :
    2 * (4096 * budget.residualBound + 4 * budget.bound) ≤ margin segment / 4 := by
  have sixtyFourPositive : (0 : Fraction.Rational) < 64 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)
  have sumBound := Order.Arithmetic.add_le_add_direct budget.residualBound_small
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct budget.bound_small
      (show (0 : Fraction.Rational) ≤ 4 by decide))
  apply (Fraction.Order.Field.le_div_iff_pos (by decide : (0 : Fraction.Rational) < 4)).mpr
  calc
    (2 * (4096 * budget.residualBound + 4 * budget.bound)) * 4 ≤
        (2 * (margin segment / 64 + 4 * (margin segment / 64))) * 4 :=
      Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct sumBound (by decide)) (by decide)
    _ = 40 * (margin segment / 64) := by ring1
    _ ≤ 64 * (margin segment / 64) := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Fraction.Cast.Order.natCast_le_direct (m := 40) (n := 64) (by decide))
      (Fraction.Order.Field.div_pos_direct (margin_positive segment) sixtyFourPositive).le
    _ = margin segment := (Fraction.Field.mul_comm _ _).trans
      (Fraction.Field.div_mul_cancel_of_ne _ _ sixtyFourPositive.ne')

namespace FibreAt

variable {budget : Budget segment degree} {parameter : Gaussian.Basic.Canonical}
  {lower : segment.clearanceBound ≤ Gaussian.Norm.Basic.normSq parameter}

/-- The actual cached root centre satisfies its retained Newton update's quadratic residual bound.

The same original restart supplies the nonzero derivative, exact Newton
centre and displacement payment. Its original support puts both Taylor
arguments in the common padded root ambient; no root is refined again.
-/
theorem center_residual (fibre : Preparation.Budget.FibreAt budget parameter lower) (index : Fin degree.value) :
    Gaussian.Norm.Basic.normSq ((Power.Gaussian.rootPolynomial parameter degree).eval (fibre.center index)) ≤
      budget.residualBound := by
  let p := Power.Gaussian.rootPolynomial parameter degree
  let owner := fibre.prepared.prepared.owner index
  have centerEq := (fibre.center_eq index).trans (fibre.prepared.roots.center_eq_newton index)
  have centerInside : budget.ambient.Contains (fibre.center index) :=
    (fibre.frame_supported index).contains (fibre.frame.owners index).2.initial.box.contains_center
  have updateInside : budget.ambient.Contains (Anchor.anchorNewtonCenter p owner.input.source) :=
    centerEq ▸ centerInside
  have residual := Anchor.normSq_eval_anchorNewtonCenter_le p
    (owner.input.sourceRefines.contains owner.input.source.contains_anchor) updateInside
    owner.input.newton.derivativeNonzero
  have radiusSame : owner.input.radius = budget.radius := owner.radius_eq.trans fibre.prepared.radius_eq
  have distance := owner.input.displacementSmall.trans_eq
    (congrArg (fun radius : Fraction.Rational => radius ^ 2) radiusSame)
  calc
    Gaussian.Norm.Basic.normSq (p.eval (fibre.center index)) =
        Gaussian.Norm.Basic.normSq (p.eval (Anchor.anchorNewtonCenter p owner.input.source)) :=
      congrArg (fun point => Gaussian.Norm.Basic.normSq (p.eval point)) centerEq
    _ ≤ Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound p budget.ambient *
        Gaussian.Norm.Basic.normSq
          (Anchor.anchorNewtonCenter p owner.input.source - owner.input.source.anchor) ^ 2 :=
      residual
    _ ≤ Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound p budget.ambient * (budget.radius ^ 2) ^ 2 :=
      Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.pow_le_pow_direct (Gaussian.Norm.Basic.normSq_nonneg _) distance 2)
        (Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound_pos p budget.ambient).le
    _ = budget.residualBound := by rewrite [← budget.taylorAt parameter]; rfl

/-- Every actual cached root centre's positive power approximates its own original radicand within the shared bound. -/
theorem center_power_residual (fibre : Preparation.Budget.FibreAt budget parameter lower) (index : Fin degree.value) :
    Gaussian.Norm.Basic.normSq ((fibre.center index) ^ degree.value - parameter) ≤ budget.residualBound := by
  have residual := Segment.Budget.FibreAt.center_residual (segment := segment) fibre index
  rewrite [Power.Gaussian.rootPolynomial_eval] at residual
  exact residual

/-- A chord between retained nearby centres approximates the affine interpolation of their original radicands.

Both original budgets belong to the same polynomial and base ambient.
Their cached Taylor coefficients agree, and radius ordering pays the second
Newton residual. The supplied centre containment fixes the actual labels.
-/
theorem power_residual_of_centres {otherStart otherFinish : Gaussian.Basic.Canonical}
    {otherSegment : Geometry.ClearPath.ClearSegment polynomial baseAmbient otherStart otherFinish}
    {other : Budget otherSegment degree} (first : Preparation.Budget.FibreAt budget parameter lower)
    {target : Gaussian.Basic.Canonical} {targetLower : otherSegment.clearanceBound ≤ Gaussian.Norm.Basic.normSq target}
    (last : Preparation.Budget.FibreAt other target targetLower) (radiusLe : other.radius ≤ budget.radius)
    (index lastIndex : Fin degree.value)
    (centres : (Box.Square.Centered.Affine.centeredSquare (first.center index) (3 * budget.radius)
      (Order.Arithmetic.mul_nonneg_direct (by decide) budget.radius_positive.le)).Contains
        (last.center lastIndex))
    {time : Fraction.Rational} (timeInside : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      ((Affine.line (first.center index) (last.center lastIndex - first.center index) time) ^ degree.value -
        Affine.line parameter (target - parameter) time) ≤ 4096 * budget.residualBound := by
  let sourcePoint := first.center index
  let targetPoint := last.center lastIndex
  let powerLine := Affine.line (sourcePoint ^ degree.value)
    (targetPoint ^ degree.value - sourcePoint ^ degree.value) time
  let parameterLine := Affine.line parameter (target - parameter) time
  have sourceInside : budget.ambient.Contains sourcePoint :=
    (first.frame_supported index).contains (first.frame.owners index).2.initial.box.contains_center
  have targetInside : budget.ambient.Contains targetPoint :=
    (congrArg (fun box : Box => box.Contains targetPoint) (budget.ambient_eq_of_same_ambient other)).mpr
      ((last.frame_supported lastIndex).contains (last.frame.owners lastIndex).2.initial.box.contains_center)
  have distance : Gaussian.Norm.Basic.normSq (targetPoint - sourcePoint) ≤ 18 * budget.radius ^ 2 :=
    (Box.Square.Centered.centeredSquare_normSq_sub_center_le sourcePoint
      (Order.Arithmetic.mul_nonneg_direct (by decide) budget.radius_positive.le)
      centres).trans_eq
        (show 2 * (3 * budget.radius) ^ 2 = 18 * budget.radius ^ 2 by ring1)
  have interpolation := Dense.Gaussian.Bounds.Box.Taylor.normSq_segment_interpolation_error_le
    (Power.Gaussian.rootPolynomial 0 degree) sourceInside targetInside timeInside
  simp only [-eq_self, -iff_self, Power.Gaussian.rootPolynomial_eval, Gaussian.Basic.sub_zero] at interpolation
  rewrite [← budget.taylorAt 0] at interpolation
  have interpolationBound : Gaussian.Norm.Basic.normSq
      ((Affine.line sourcePoint (targetPoint - sourcePoint) time) ^ degree.value - powerLine) ≤
        1296 * budget.residualBound :=
    interpolation.trans ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.pow_le_pow_direct (Gaussian.Norm.Basic.normSq_nonneg _) distance 2)
      (Order.Arithmetic.mul_nonneg_direct (by decide) budget.taylor_positive.le)).trans_eq
        (show 4 * budget.taylor * (18 * budget.radius ^ 2) ^ 2 = 1296 * budget.residualBound by
          unfold residualBound
          ring1))
  have endpointBound := Affine.Segment.normSq_line_le_of_endpoint_bounds
    (sourcePoint ^ degree.value - parameter) (targetPoint ^ degree.value - target)
    (Segment.Budget.FibreAt.center_power_residual (segment := segment) first index)
    ((Segment.Budget.FibreAt.center_power_residual (segment := otherSegment) last lastIndex).trans
      (budget.residualBound_le_of_radius_le other radiusLe)) timeInside
  have errorIdentity : powerLine - parameterLine =
      Affine.line (sourcePoint ^ degree.value - parameter)
        ((targetPoint ^ degree.value - target) - (sourcePoint ^ degree.value - parameter)) time := by
    unfold powerLine parameterLine Affine.line
    ring1
  have affineError : Gaussian.Norm.Basic.normSq (powerLine - parameterLine) ≤ 4 * budget.residualBound :=
    (congrArg Gaussian.Norm.Basic.normSq errorIdentity).trans_le
      (endpointBound.trans ((Fraction.Field.one_mul _).symm.trans_le
        (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
          (show (1 : Fraction.Rational) ≤ 4 by decide)
          ((Gaussian.Norm.Basic.normSq_nonneg _).trans
            (Segment.Budget.FibreAt.center_power_residual (segment := segment) first index)))))
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via _ powerLine parameterLine).trans
    (((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct interpolationBound affineError) (by decide)).trans_eq
        (show 2 * (1296 * budget.residualBound + 4 * budget.residualBound) =
          2600 * budget.residualBound by ring1)).trans
          (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
            (Fraction.Cast.Order.natCast_le_direct (m := 2600) (n := 4096) (by decide))
            budget.residualBound_positive.le))

/-- The complete actual moved-root chord approximates the affine interpolation of its original endpoint radicands.

The stored move selects the same target label and pays the centre distance.
Both retained Newton updates supply their own residuals, while polynomial
interpolation uses the original common ambient and cached Taylor bound.
-/
theorem move_power_residual (first : Preparation.Budget.FibreAt budget parameter lower)
    {target : Gaussian.Basic.Canonical} {targetLower : segment.clearanceBound ≤ Gaussian.Norm.Basic.normSq target}
    (last : Preparation.Budget.FibreAt budget target targetLower)
    (move : Move first.frame last.frame) (index : Fin degree.value)
    {time : Fraction.Rational} (timeInside : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      ((Affine.line (first.center index)
        (last.center (move.targetIndex index) - first.center index) time) ^ degree.value -
        Affine.line parameter (target - parameter) time) ≤ 4096 * budget.residualBound :=
  Segment.Budget.FibreAt.power_residual_of_centres (segment := segment) (otherSegment := segment)
    first last (Fraction.Order.Basic.le_refl _) index (move.targetIndex index)
    (first.move_centers_close last move index) timeInside

end FibreAt

end Purelib.RootIsolation.Power.Frame.Preparation.Segment.Budget
