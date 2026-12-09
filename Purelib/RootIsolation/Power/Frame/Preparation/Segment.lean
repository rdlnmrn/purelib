module

public import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Newton.Restart.Separated.Radius
public import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box

open Purelib.Polynomial.Dense.Gaussian

/-!
# Common power-frame preparation budgets over a clear segment

The original segment's polynomial clearance and ambient evaluation ceiling
determine one padded root box. Its slope, Taylor and derivative bounds and
its positive preparation radius are computed once and retained. Every
actual segment radicand uses those same numerical bounds and root ambient.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Segment

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Equivalence

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {start finish : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}

/-- The original clear segment's common positive derivative-quadrance margin. -/
@[expose] def margin (segment : Geometry.ClearPath.ClearSegment polynomial baseAmbient start finish) :
    Fraction.Rational := min (1 / 8) (segment.clearanceBound / 4)

/-- The common derivative-quadrance margin is positive. -/
theorem margin_positive (segment : Geometry.ClearPath.ClearSegment polynomial baseAmbient start finish) :
    0 < margin segment := Fraction.Order.Basic.lt_min (by decide)
  (Fraction.Order.Field.div_pos_direct segment.clearanceBound_positive (by decide))

/-- The original common scalar budget specialized to this clear polynomial segment's actual bounds. -/
abbrev Budget (segment : Geometry.ClearPath.ClearSegment polynomial baseAmbient start finish)
    (degree : Nat.Positive.RootDegree) :=
  Preparation.Budget segment.clearanceBound
    (Bounds.Box.denseEvalNormMajorant polynomial baseAmbient) degree

namespace Budget

open Purelib.RootIsolation.Power.Frame.Preparation.Budget

variable {segment : Geometry.ClearPath.ClearSegment polynomial baseAmbient start finish}

/-- Compute the original clear segment's budget using the same shared scalar-cache construction. -/
def ofSegment (segment : Geometry.ClearPath.ClearSegment polynomial baseAmbient start finish)
    (degree : Nat.Positive.RootDegree) : Budget segment degree :=
  Preparation.Budget.ofBounds segment.clearanceBound segment.clearanceBound_positive
    (Bounds.Box.denseEvalNormMajorant polynomial baseAmbient)
    (Bounds.Box.denseEvalNormMajorant_pos polynomial baseAmbient) degree

/-- The retained common floor has the original clear segment's exact clipped margin. -/
theorem margin_eq (budget : Budget segment degree) :
    Preparation.margin budget.lower = margin segment := congrArg Preparation.margin budget.lower_eq

/-- The retained radius has the original polynomial segment's exact margin formula. -/
theorem radius_eq_margin (budget : Budget segment degree) :
    budget.radius = Newton.Restart.Separated.Radius.ofBounds (margin segment) budget.taylor :=
  budget.radius_eq.trans
    (congrArg (fun bound => Newton.Restart.Separated.Radius.ofBounds bound budget.taylor) budget.margin_eq)

/-- The same retained continuation clearance pays the original segment's derivative margin. -/
theorem bound_small (budget : Budget segment degree) : budget.bound ≤ margin segment / 64 :=
  (Preparation.Budget.bound_small budget).trans_eq
    (congrArg (fun bound => bound / 64) budget.margin_eq)

/-- Every actual ambient-contained segment radicand lies below the same retained evaluation ceiling. -/
theorem parameter_upper (budget : Budget segment degree) (within : segment.WithinAmbient)
    (parameter : Fraction.Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    Gaussian.Norm.Basic.normSq (polynomial.eval (segment.pointAt parameter)) ≤ budget.upper := by
  rewrite [budget.upper_eq]
  exact Bounds.Box.normSq_eval_le_denseEvalNormMajorant polynomial
    (segment.pointAt_contains within parameter inside)

/-- Every actual segment radicand has the same positive derivative separation on the same retained root ambient. -/
@[expose] def separation (budget : Budget segment degree) (parameter : Fraction.Rational)
    (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    Dense.Gaussian.Derivative.Separation.Basic.Certificate
      (Power.Gaussian.rootPolynomial (polynomial.eval (segment.pointAt parameter)) degree) budget.ambient :=
  budget.separationAt (polynomial.eval (segment.pointAt parameter))
    (segment.clearanceBound_le_eval_normSq (segment.pointAt_onCertifiedLine parameter inside))

/-- The retained common slope cache is the actual power polynomial's bound at every segment parameter. -/
theorem lipschitz_at (budget : Budget segment degree) (parameter : Fraction.Rational) :
    budget.lipschitz = Bounds.Box.denseLipschitzBound
      (Power.Gaussian.rootPolynomial (polynomial.eval (segment.pointAt parameter)) degree) budget.ambient :=
  budget.lipschitzAt _

/-- The retained common Taylor cache is the actual power polynomial's bound at every segment parameter. -/
theorem taylor_at (budget : Budget segment degree) (parameter : Fraction.Rational) :
    budget.taylor = Bounds.Box.Taylor.denseTaylorRemainderBound
      (Power.Gaussian.rootPolynomial (polynomial.eval (segment.pointAt parameter)) degree) budget.ambient :=
  budget.taylorAt _

/-- Two original segment budgets over the same polynomial ambient retain equal padded root boxes. -/
theorem ambient_eq_of_same_ambient {otherStart otherFinish : Gaussian.Basic.Canonical}
    {otherSegment : Geometry.ClearPath.ClearSegment polynomial baseAmbient otherStart otherFinish}
    (budget : Budget segment degree) (other : Budget otherSegment degree) : budget.ambient = other.ambient := by
  have sameBox {left right : Fraction.Rational} (leftPositive : 0 < left) (rightPositive : 0 < right)
      (same : left = right) : rootBox degree left leftPositive = rootBox degree right rightPositive := by
    cases same
    rfl
  exact sameBox budget.upper_positive other.upper_positive (budget.upper_eq.trans other.upper_eq.symm)

/-- Two original segment budgets over the same polynomial ambient retain the same Taylor coefficient. -/
theorem taylor_eq_of_same_ambient {otherStart otherFinish : Gaussian.Basic.Canonical}
    {otherSegment : Geometry.ClearPath.ClearSegment polynomial baseAmbient otherStart otherFinish}
    (budget : Budget segment degree) (other : Budget otherSegment degree) : budget.taylor = other.taylor :=
  (budget.taylorAt 0).trans
    ((congrArg (Bounds.Box.Taylor.denseTaylorRemainderBound
      (Power.Gaussian.rootPolynomial 0 degree)) (budget.ambient_eq_of_same_ambient other)).trans
        (other.taylorAt 0).symm)

/-- The common radius pays the Taylor request at every actual segment parameter. -/
theorem taylor_small (budget : Budget segment degree) (parameter : Fraction.Rational)
    (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    2 * (36 * Bounds.Box.Taylor.denseTaylorRemainderBound
      (Power.Gaussian.rootPolynomial (polynomial.eval (segment.pointAt parameter)) degree) budget.ambient *
        budget.radius ^ 2) ≤ (budget.separation parameter inside).margin :=
  budget.taylorSmallAt (polynomial.eval (segment.pointAt parameter))
    (segment.clearanceBound_le_eval_normSq (segment.pointAt_onCertifiedLine parameter inside))

/-- Every doubled common prepared square stays below the segment's common derivative uniqueness threshold. -/
theorem radius_small (budget : Budget segment degree) (parameter : Fraction.Rational)
    (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    32 * budget.radius ^ 2 <
      Dense.Gaussian.Derivative.Separation.Uniqueness.separatedUniquenessDiagonalThreshold budget.ambient
        (budget.separation parameter inside) :=
  budget.radiusSmallAt (polynomial.eval (segment.pointAt parameter))
    (segment.clearanceBound_le_eval_normSq (segment.pointAt_onCertifiedLine parameter inside))

/-- The original global root square at every actual segment parameter refines the same retained inner root box. -/
theorem global_refines (budget : Budget segment degree) (within : segment.WithinAmbient)
    (parameter : Fraction.Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox
      (Power.Gaussian.rootPolynomial (polynomial.eval (segment.pointAt parameter)) degree)).Refines
      (innerBox degree budget.upper budget.upper_positive) := by
  have radii := Power.Bounds.denseLargeSquareRadius_le_of_parameter_bound
    (budget.parameter_upper within parameter inside) degree
  exact ⟨Fraction.Order.Arithmetic.neg_le_neg_direct radii, radii,
    Fraction.Order.Arithmetic.neg_le_neg_direct radii, radii⟩

/-- Prepare the same original frame at an actual segment sample using the stored numerical caches. -/
@[expose] def prepare (budget : Budget segment degree) (within : segment.WithinAmbient)
    (parameter : Fraction.Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1)
    {nonzero : polynomial.eval (segment.pointAt parameter) ≠ 0}
    (frame : Frame nonzero degree) (supported : Frame.Supported frame) :
    Preparation frame (budget.separation parameter inside) :=
  budget.prepareAt (polynomial.eval (segment.pointAt parameter))
    (segment.clearanceBound_le_eval_normSq (segment.pointAt_onCertifiedLine parameter inside))
    (budget.parameter_upper within parameter inside) frame supported

/-- Every actual parameter's owner preparation retains exactly the same stored segment radius. -/
theorem prepare_radius (budget : Budget segment degree) (within : segment.WithinAmbient)
    (parameter : Fraction.Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1)
    {nonzero : polynomial.eval (segment.pointAt parameter) ≠ 0}
    (frame : Frame nonzero degree) (supported : Frame.Supported frame) :
    (budget.prepare within parameter inside frame supported).radius = budget.radius := rfl

/-- The stored derivative cache is the same formal-derivative bound at every original segment sample. -/
theorem derivative_at (budget : Budget segment degree) (parameter : Fraction.Rational) :
    budget.derivative = Bounds.Box.denseEvalNormMajorant
      (Dense.Gaussian.GCD.derivative
        (Power.Gaussian.rootPolynomial (polynomial.eval (segment.pointAt parameter)) degree))
      budget.ambient := budget.derivativeAt _

/-- Original-owner preparations and actual root programs at one parameter with the same retained segment clearance. -/
@[expose] def Realization (budget : Budget segment degree) (parameter : Fraction.Rational)
    (inside : 0 ≤ parameter ∧ parameter ≤ 1) {nonzero : polynomial.eval (segment.pointAt parameter) ≠ 0}
    (frame : Frame nonzero degree) : Type 1 :=
  RealizationAt budget (polynomial.eval (segment.pointAt parameter))
    (segment.clearanceBound_le_eval_normSq (segment.pointAt_onCertifiedLine parameter inside)) frame

namespace Realization

variable {budget : Budget segment degree} {parameter : Fraction.Rational} {inside : 0 ≤ parameter ∧ parameter ≤ 1}
  {nonzero : polynomial.eval (segment.pointAt parameter) ≠ 0} {frame : Frame nonzero degree}

/-- Read the exact original-owner preparation retained at this actual segment parameter. -/
@[expose] def prepared (realized : Realization budget parameter inside frame) :
    Preparation frame (budget.separation parameter inside) := realized.1.val

/-- Read all materialized original-owner root programs retained at this actual segment parameter. -/
@[expose] def roots (realized : Realization budget parameter inside frame) :
    Preparation.Realization realized.prepared :=
  realized.2.val

/-- The actual parameter preparation retains the same original segment radius. -/
theorem radius_eq (realized : Realization budget parameter inside frame) :
    realized.prepared.radius = budget.radius := realized.1.property

/-- All actual parameter root programs retain the same original segment boundary margin. -/
theorem bound_eq (realized : Realization budget parameter inside frame) : realized.roots.bound = budget.bound :=
  realized.2.property

/-- Every actual prepared root keeps exactly the same segment boundary margin at its same original sheet index. -/
theorem root_bound (realized : Realization budget parameter inside frame) (index : Fin degree.value) :
    (realized.roots.toFrame.owners index).2.initial.clearance.bound = budget.bound :=
  (realized.roots.toFrame_bound index).trans realized.bound_eq

end Realization

/-- Construct original segment-sample root programs by reusing the same general bounded-radicand preparation. -/
def realize (budget : Budget segment degree) (within : segment.WithinAmbient)
    (parameter : Fraction.Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1)
    {nonzero : polynomial.eval (segment.pointAt parameter) ≠ 0}
    (frame : Frame nonzero degree) (supported : Frame.Supported frame) (atLeastTwo : 2 ≤ degree.value) :
    Realization budget parameter inside frame :=
  budget.realizeAt (polynomial.eval (segment.pointAt parameter))
    (segment.clearanceBound_le_eval_normSq (segment.pointAt_onCertifiedLine parameter inside))
    (budget.parameter_upper within parameter inside) frame supported atLeastTwo

end Budget

end Purelib.RootIsolation.Power.Frame.Preparation.Segment
