module

import Purelib.Geometry.Plane.Metric.Curvature.Area
public import Purelib.Geometry.Plane.Metric.Curvature.Area.Refinement
public import Purelib.RationalFunctions.Multivariate.SquareRoot
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Geometry.Plane.Metric.Curvature.Pullback
public import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.RationalMap.ThirdDerivatives
import Purelib.Geometry.Plane.Metric.Pullback
import Purelib.Data.Rat.Interval.Bounds
import Purelib.Data.Rat.Bounds.Square
import Purelib.Approximation.Rational.SquareRootBracket.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Differential

/-!
# Finite nonsquare curvature-density readings under original chart pullbacks

The actual original Jacobian and metric/connection/curvature chains derive
the determinant and Gaussian laws. Two independently retained root brackets
then give quantitative density transport with separate finite stage errors.
The positive area magnitude is distinct from an oriented two-form factor.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature.Values.Area

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Data.Rat.Geometric.QuarterRadius

variable {metric : Field} {map : RationalMap} {mapExpressions : RationalMap.Expressions map}
    {point : Point Rational} {mapAdmitted : mapExpressions.Admitted point}
    (mapData : RationalMap.Differential mapExpressions point mapAdmitted)
    (pullback : Field.Pullback metric mapExpressions)
    {targetPartials : Field.Expressions metric} {targetExpressions : Connection.Expressions metric targetPartials}
    {targetAdmitted : metric.Admitted mapData.image}
    (target : Values targetExpressions mapData.image targetAdmitted)
    {sourcePartials : Field.Expressions pullback.source}
    {sourceExpressions : Connection.Expressions pullback.source sourcePartials}
    {sourceAdmitted : pullback.source.Admitted point}
    (source : Values sourceExpressions point sourceAdmitted)

/-- The two original metric determinant caches have the actual retained squared Jacobian factor. -/
theorem determinant_pullback : source.data.form.determinant =
    mapData.factor ^ 2 * target.data.form.determinant := by
  rewrite [pullback.source_cache mapData target.data source.data, target.data.form.pullback_determinant,
    ← mapData.factor_eq]
  ring1

/-- Scale the same retained target bracket into a genuine positive source density with its true squared residual.

The actual metric pullback and signed Jacobian determine the positive
magnitude. This constructs no source bracket or determinant square factor;
the supplied target bracket remains independent of every source stage.
-/
theorem bracket_density_pullback (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (magnitudePositive : 0 < orientation * mapData.factor) {targetScale : Nat}
    (targetBracket : Bracket target targetScale) :
    0 < (orientation * mapData.factor) * targetBracket.upper ∧
      source.data.form.determinant ≤ ((orientation * mapData.factor) * targetBracket.upper) ^ 2 ∧
      ((orientation * mapData.factor) * targetBracket.upper) ^ 2 - source.data.form.determinant ≤
        mapData.factor ^ 2 * ((2 * target.data.form.determinant + 3) /
          ((targetScale + 1 : Nat) : Rational)) := by
  have magnitudeSquare : (orientation * mapData.factor) ^ 2 = mapData.factor ^ 2 := by
    calc
      _ = (orientation * orientation) * mapData.factor ^ 2 := by ring1
      _ = _ := by rewrite [orientationSquare]; ring1
  have determinant := determinant_pullback mapData pullback target source
  have square : ((orientation * mapData.factor) * targetBracket.upper) ^ 2 =
      mapData.factor ^ 2 * targetBracket.upper ^ 2 := by
    calc
      _ = (orientation * mapData.factor) ^ 2 * targetBracket.upper ^ 2 := by ring1
      _ = _ := by rewrite [magnitudeSquare]; rfl
  refine ⟨Arithmetic.mul_pos_direct magnitudePositive targetBracket.upper_positive, ?_, ?_⟩
  · have upper := Arithmetic.mul_le_mul_of_nonneg_left_direct targetBracket.value_lt_upper_square.le
      (Arithmetic.sq_nonneg_direct mapData.factor)
    exact determinant.trans_le (upper.trans_eq square.symm)
  · have actual := Arithmetic.mul_le_mul_of_nonneg_left_direct targetBracket.square_residual.2
      (Arithmetic.sq_nonneg_direct mapData.factor)
    exact (show ((orientation * mapData.factor) * targetBracket.upper) ^ 2 - source.data.form.determinant =
      mapData.factor ^ 2 * (targetBracket.upper ^ 2 - target.data.form.determinant) by
      rewrite [square, determinant]; ring1).trans_le actual

variable (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (magnitudePositive : 0 < orientation * mapData.factor)
    {sourceScale targetScale : Nat}
    (sourceBracket : Bracket source sourceScale) (targetBracket : Bracket target targetScale)

include orientationSquare magnitudePositive

/-- Actual orientation evidence turns the retained Jacobian into its positive metric-area magnitude.

The original independent brackets and both stage residuals remain explicit.
Only the actual target determinant floor is supplied; the genuine source
floor and density scaling follow from the original metric pullback law.
No rational determinant-square factorization or area equality is assumed.
-/
theorem root_pullback_sub_le (floor : Rational) (floorPositive : 0 < floor)
    (targetFloor : floor ^ 2 ≤ target.data.form.determinant) :
    sourceBracket.upper - (orientation * mapData.factor) * targetBracket.upper ≤
        ((2 * source.data.form.determinant + 3) / ((sourceScale + 1 : Nat) : Rational)) /
          ((orientation * mapData.factor) * floor) ∧
      (orientation * mapData.factor) * targetBracket.upper - sourceBracket.upper ≤
        ((orientation * mapData.factor) ^ 2 * ((2 * target.data.form.determinant + 3) /
          ((targetScale + 1 : Nat) : Rational))) / ((orientation * mapData.factor) * floor) := by
  have magnitudeSquare : (orientation * mapData.factor) ^ 2 = mapData.factor ^ 2 := by
    calc
      _ = (orientation * orientation) * mapData.factor ^ 2 := by ring1
      _ = _ := by rewrite [orientationSquare]; ring1
  have targets : source.data.form.determinant =
      (orientation * mapData.factor) ^ 2 * target.data.form.determinant := by
    rewrite [magnitudeSquare]
    exact determinant_pullback mapData pullback target source
  exact sourceBracket.scaled_upper_sub_le targetBracket (orientation * mapData.factor) floor magnitudePositive
    floorPositive targetFloor targets

section

include target source

/-- Compatible original seed and target caches derive exact finite Newton density transport under the actual chart.

The source seed is the retained positive signed Jacobian times the actual
composed target seed. Original metric pullback gives the square-target
identity; every later denominator domain and reading follows from the
finite Newton recurrence. No completed root, later-density equality,
inverse, coverage or integral relation is an input.
-/
theorem newton_density_pullback (count : Nat)
    (estimate composed sourceSeed targetDensity sourceDensity : RationalFunction 2)
    (composedOriginal : composed = estimate.compose (Point.environment map))
    (sourceSeedOriginal : sourceSeed = RationalFunction.mul
      (RationalFunction.mul (RationalFunction.constant orientation) mapExpressions.determinant) composed)
    (targetOriginal : targetDensity = RationalFunction.SquareRoot.refine metric.determinant count estimate)
    (sourceOriginal : sourceDensity = RationalFunction.SquareRoot.refine pullback.source.determinant count sourceSeed)
    (estimateDefined : estimate.Defined (Point.environment mapData.image))
    (estimatePositive : 0 < estimate.eval (Point.environment mapData.image)) :
    sourceDensity.Defined (Point.environment point) ∧ targetDensity.Defined (Point.environment mapData.image) ∧
      0 < sourceDensity.eval (Point.environment point) ∧
      0 < targetDensity.eval (Point.environment mapData.image) ∧
      sourceDensity.eval (Point.environment point) =
        (orientation * mapData.factor) * targetDensity.eval (Point.environment mapData.image) := by
  have composedDomain := RationalFunction.defined_congr estimate _ _ mapData.image_original estimateDefined
  have composedDefined : composed.Defined (Point.environment point) := by
    rewrite [composedOriginal]
    exact RationalFunction.defined_compose _ _ _ (map.coordinate_defined point mapAdmitted.1) composedDomain
  have composedValue : composed.eval (Point.environment point) = estimate.eval (Point.environment mapData.image) := by
    rewrite [composedOriginal]
    exact (RationalFunction.eval_compose _ _ _ (map.coordinate_defined point mapAdmitted.1)
      composedDomain).trans (RationalFunction.eval_congr estimate _ _
        (fun index => (mapData.image_original index).symm))
  have sourceSeedDefined : sourceSeed.Defined (Point.environment point) := by
    rewrite [sourceSeedOriginal]
    exact RationalFunction.defined_mul _ _ _ (RationalFunction.defined_mul _ _ _
      (RationalFunction.defined_constant _ _) (mapExpressions.determinant_defined point mapAdmitted.1))
      composedDefined
  have sourceSeedValue : sourceSeed.eval (Point.environment point) =
      (orientation * mapData.factor) * estimate.eval (Point.environment mapData.image) := by
    rewrite [sourceSeedOriginal, RationalFunction.eval_mul, RationalFunction.eval_mul,
      RationalFunction.eval_constant, ← mapData.factor_original, composedValue]
    rfl
  have targetDefined : metric.determinant.Defined (Point.environment mapData.image) := by
    rewrite [← targetExpressions.determinant_eq]
    exact targetExpressions.determinant_defined mapData.image targetAdmitted.1
  have sourceDefined : pullback.source.determinant.Defined (Point.environment point) := by
    rewrite [← sourceExpressions.determinant_eq]
    exact sourceExpressions.determinant_defined point sourceAdmitted.1
  have targetValue : metric.determinant.eval (Point.environment mapData.image) = target.data.form.determinant := by
    rewrite [← targetExpressions.determinant_eq, targetExpressions.determinant_eval _ targetAdmitted.1,
      ← target.data.form_eq]
    rfl
  have sourceValue : pullback.source.determinant.eval (Point.environment point) =
      source.data.form.determinant := by
    rewrite [← sourceExpressions.determinant_eq, sourceExpressions.determinant_eval _ sourceAdmitted.1,
      ← source.data.form_eq]
    rfl
  have actualTarget : 0 < metric.determinant.eval (Point.environment mapData.image) :=
    target.data.positive.2.trans_eq targetValue.symm
  have actualSeed : 0 < sourceSeed.eval (Point.environment point) := by
    rewrite [sourceSeedValue]
    exact Arithmetic.mul_pos_direct magnitudePositive estimatePositive
  have sourceTarget : 0 < pullback.source.determinant.eval (Point.environment point) :=
    source.data.positive.2.trans_eq sourceValue.symm
  have targetSquare : pullback.source.determinant.eval (Point.environment point) =
      (orientation * mapData.factor) ^ 2 * metric.determinant.eval (Point.environment mapData.image) := by
    rewrite [sourceValue, targetValue, determinant_pullback mapData pullback target source]
    calc
      _ = (orientation * orientation) * mapData.factor ^ 2 * target.data.form.determinant := by
        rewrite [orientationSquare]
        ring1
      _ = _ := by ring1
  have first := RationalFunction.SquareRoot.refine_defined_positive count (Point.environment point)
    pullback.source.determinant sourceSeed sourceDefined sourceSeedDefined sourceTarget actualSeed
  have last := RationalFunction.SquareRoot.refine_defined_positive count (Point.environment mapData.image)
    metric.determinant estimate targetDefined estimateDefined actualTarget estimatePositive
  have transport := RationalFunction.SquareRoot.refine_scaled_eval count
    (Point.environment point) (Point.environment mapData.image) pullback.source.determinant metric.determinant
    sourceSeed estimate (orientation * mapData.factor) sourceDefined targetDefined sourceSeedDefined estimateDefined
    magnitudePositive actualTarget estimatePositive targetSquare sourceSeedValue
  rewrite [← sourceOriginal] at first transport
  rewrite [← targetOriginal] at last transport
  exact ⟨first.1, last.1, first.2, last.2, transport⟩

/-- Compatible finite Newton density derivatives read the same actual Jacobian and coordinate-variation caches.

Original metric pullback first banks derive the square-target jet. The
retained composed/scaled seed derives the initial jet by genuine quotient
composition and product rules. The finite Newton first-jet recurrence then
transports the supplied actual density caches; no later derivative identity,
form equality, integral or chart coverage is assumed.
-/
theorem newton_density_derivative_pullback (count : Nat) (direction : Fin 2)
    (estimate composed sourceSeed targetDensity sourceDensity : RationalFunction 2)
    (composedOriginal : composed = estimate.compose (Point.environment map))
    (sourceSeedOriginal : sourceSeed = RationalFunction.mul
      (RationalFunction.mul (RationalFunction.constant orientation) mapExpressions.determinant) composed)
    (targetOriginal : targetDensity = RationalFunction.SquareRoot.refine metric.determinant count estimate)
    (sourceOriginal : sourceDensity = RationalFunction.SquareRoot.refine pullback.source.determinant count sourceSeed)
    (estimateDefined : estimate.Defined (Point.environment mapData.image))
    (estimatePositive : 0 < estimate.eval (Point.environment mapData.image)) :
    (sourceDensity.derivative direction).eval (Point.environment point) =
      (orientation * (mapExpressions.determinant.derivative direction).eval (Point.environment point)) *
          targetDensity.eval (Point.environment mapData.image) + (orientation * mapData.factor) *
        ((mapData.coordinateDerivative direction).x *
            (targetDensity.derivative 0).eval (Point.environment mapData.image) +
          (mapData.coordinateDerivative direction).y *
            (targetDensity.derivative 1).eval (Point.environment mapData.image)) := by
  have initial := newton_density_pullback mapData pullback target source orientation orientationSquare magnitudePositive
    0 estimate composed sourceSeed estimate sourceSeed composedOriginal sourceSeedOriginal rfl rfl
    estimateDefined estimatePositive
  have targetDefined : metric.determinant.Defined (Point.environment mapData.image) := by
    rewrite [← targetExpressions.determinant_eq]
    exact targetExpressions.determinant_defined mapData.image targetAdmitted.1
  have sourceDefined : pullback.source.determinant.Defined (Point.environment point) := by
    rewrite [← sourceExpressions.determinant_eq]
    exact sourceExpressions.determinant_defined point sourceAdmitted.1
  have targetValue : metric.determinant.eval (Point.environment mapData.image) = target.data.form.determinant := by
    rewrite [← targetExpressions.determinant_eq, targetExpressions.determinant_eval _ targetAdmitted.1,
      ← target.data.form_eq]
    rfl
  have sourceValue : pullback.source.determinant.eval (Point.environment point) =
      source.data.form.determinant := by
    rewrite [← sourceExpressions.determinant_eq, sourceExpressions.determinant_eval _ sourceAdmitted.1,
      ← source.data.form_eq]
    rfl
  have targetPositive : 0 < metric.determinant.eval (Point.environment mapData.image) :=
    target.data.positive.2.trans_eq targetValue.symm
  have targetSquare : pullback.source.determinant.eval (Point.environment point) =
      (orientation * mapData.factor) ^ 2 * metric.determinant.eval (Point.environment mapData.image) := by
    rewrite [sourceValue, targetValue, determinant_pullback mapData pullback target source]
    calc
      _ = (orientation * orientation) * mapData.factor ^ 2 * target.data.form.determinant := by
        rewrite [orientationSquare]
        ring1
      _ = _ := by ring1
  have targetJet := pullback.source_determinant_derivative mapData target.data source.data direction
  have scaledTargetJet : (pullback.source.determinant.derivative direction).eval (Point.environment point) =
      2 * (orientation * mapData.factor) *
          (orientation * (mapExpressions.determinant.derivative direction).eval (Point.environment point)) *
          metric.determinant.eval (Point.environment mapData.image) +
        (orientation * mapData.factor) ^ 2 *
          ((mapData.coordinateDerivative direction).x *
              (metric.determinant.derivative 0).eval (Point.environment mapData.image) +
            (mapData.coordinateDerivative direction).y *
              (metric.determinant.derivative 1).eval (Point.environment mapData.image)) := by
    rewrite [targetJet, ← targetValue, ← target.data.determinant_derivative 0,
      ← target.data.determinant_derivative 1]
    calc
      _ = (orientation * orientation) *
          (2 * mapData.factor * (mapExpressions.determinant.derivative direction).eval (Point.environment point) *
              metric.determinant.eval (Point.environment mapData.image) +
            mapData.factor ^ 2 *
              ((mapData.coordinateDerivative direction).x *
                  (metric.determinant.derivative 0).eval (Point.environment mapData.image) +
                (mapData.coordinateDerivative direction).y *
                  (metric.determinant.derivative 1).eval (Point.environment mapData.image))) := by
        rewrite [orientationSquare]
        ring1
      _ = _ := by ring1
  have composedDomain := RationalFunction.defined_congr estimate _ _ mapData.image_original estimateDefined
  have composedDefined : composed.Defined (Point.environment point) := by
    rewrite [composedOriginal]
    exact RationalFunction.defined_compose _ _ _ (map.coordinate_defined point mapAdmitted.1) composedDomain
  have composedValue : composed.eval (Point.environment point) = estimate.eval (Point.environment mapData.image) := by
    rewrite [composedOriginal]
    exact (RationalFunction.eval_compose _ _ _ (map.coordinate_defined point mapAdmitted.1)
      composedDomain).trans (RationalFunction.eval_congr estimate _ _
        (fun index => (mapData.image_original index).symm))
  have composedJet : (composed.derivative direction).eval (Point.environment point) =
      (mapData.coordinateDerivative direction).x * (estimate.derivative 0).eval (Point.environment mapData.image) +
        (mapData.coordinateDerivative direction).y *
          (estimate.derivative 1).eval (Point.environment mapData.image) := by
    rewrite [composedOriginal]
    have actual := RationalFunction.derivative_eval_compose estimate (Point.environment map) (Point.environment point)
      (map.coordinate_defined point mapAdmitted.1) composedDomain direction
    have first := RationalFunction.eval_congr (estimate.derivative 0) _ _
      (fun index => (mapData.image_original index).symm)
    have last := RationalFunction.eval_congr (estimate.derivative 1) _ _
      (fun index => (mapData.image_original index).symm)
    rewrite [first, last, ← mapExpressions.first_eq direction 0, ← mapExpressions.first_eq direction 1] at actual
    rewrite [mapData.coordinateDerivative_eq]
    exact actual.trans (by ring1)
  have determinantDefined := mapExpressions.determinant_defined point mapAdmitted.1
  have seedJet : (sourceSeed.derivative direction).eval (Point.environment point) =
      (orientation * (mapExpressions.determinant.derivative direction).eval (Point.environment point)) *
          estimate.eval (Point.environment mapData.image) + (orientation * mapData.factor) *
        ((mapData.coordinateDerivative direction).x * (estimate.derivative 0).eval (Point.environment mapData.image) +
          (mapData.coordinateDerivative direction).y *
            (estimate.derivative 1).eval (Point.environment mapData.image)) := by
    rewrite [sourceSeedOriginal, RationalFunction.derivative_eval_mul _ _ _ _
      (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) determinantDefined) composedDefined,
      RationalFunction.derivative_eval_mul _ _ _ _ (RationalFunction.defined_constant _ _) determinantDefined,
      RationalFunction.derivative_eval_constant, RationalFunction.eval_constant, RationalFunction.eval_mul,
      RationalFunction.eval_constant, ← mapData.factor_original, composedValue, composedJet]
    ring1
  have result := RationalFunction.SquareRoot.refine_scaled_derivative_eval count direction
    (Point.environment point) (Point.environment mapData.image) pullback.source.determinant metric.determinant
    sourceSeed estimate (orientation * mapData.factor)
    (orientation * (mapExpressions.determinant.derivative direction).eval (Point.environment point))
    (mapData.coordinateDerivative direction).x (mapData.coordinateDerivative direction).y
    sourceDefined targetDefined initial.1 estimateDefined magnitudePositive targetPositive estimatePositive
    targetSquare initial.2.2.2.2 scaledTargetJet seedJet
  rewrite [← sourceOriginal, ← targetOriginal] at result
  exact result

/-- Independent finite Newton counts retain quantitative density transport through the original chart.

Both actual estimates use the compatible saved seeds but their counts stay
independent. Original metric pullback derives the two square targets; each
finite Newton recurrence pays its own residual. The genuine positive target
floor bounds both actual readings without choosing a square root or adding
a common estimate, source program or completed integral.
-/
theorem newton_independent_density_sub_le (sourceCount targetCount : Nat)
    (estimate composed sourceSeed sourceDensity targetDensity : RationalFunction 2)
    (composedOriginal : composed = estimate.compose (Point.environment map))
    (sourceSeedOriginal : sourceSeed = RationalFunction.mul
      (RationalFunction.mul (RationalFunction.constant orientation) mapExpressions.determinant) composed)
    (sourceOriginal : sourceDensity =
      RationalFunction.SquareRoot.refine pullback.source.determinant sourceCount sourceSeed)
    (targetOriginal : targetDensity = RationalFunction.SquareRoot.refine metric.determinant targetCount estimate)
    (estimateDefined : estimate.Defined (Point.environment mapData.image))
    (estimatePositive : 0 < estimate.eval (Point.environment mapData.image))
    (upper : metric.determinant.eval (Point.environment mapData.image) ≤
      estimate.eval (Point.environment mapData.image) ^ 2)
    (budget floor : Rational) (floorPositive : 0 < floor)
    (targetFloor : floor ^ 2 ≤ target.data.form.determinant)
    (initialPaid : estimate.eval (Point.environment mapData.image) ^ 2 -
      metric.determinant.eval (Point.environment mapData.image) ≤ budget) :
    sourceDensity.eval (Point.environment point) -
        (orientation * mapData.factor) * targetDensity.eval (Point.environment mapData.image) ≤
      quarterRadius
        ((orientation * mapData.factor) ^ 2 * budget) sourceCount / ((orientation * mapData.factor) * floor) ∧
      (orientation * mapData.factor) * targetDensity.eval (Point.environment mapData.image) -
        sourceDensity.eval (Point.environment point) ≤
      ((orientation * mapData.factor) ^ 2 *
        quarterRadius budget targetCount) /
          ((orientation * mapData.factor) * floor) := by
  let magnitude := orientation * mapData.factor
  have initial := newton_density_pullback mapData pullback target source orientation orientationSquare magnitudePositive
    0 estimate composed sourceSeed estimate sourceSeed composedOriginal sourceSeedOriginal rfl rfl
    estimateDefined estimatePositive
  have targetDefined : metric.determinant.Defined (Point.environment mapData.image) := by
    rewrite [← targetExpressions.determinant_eq]
    exact targetExpressions.determinant_defined mapData.image targetAdmitted.1
  have sourceDefined : pullback.source.determinant.Defined (Point.environment point) := by
    rewrite [← sourceExpressions.determinant_eq]
    exact sourceExpressions.determinant_defined point sourceAdmitted.1
  have targetValue : metric.determinant.eval (Point.environment mapData.image) = target.data.form.determinant := by
    rewrite [← targetExpressions.determinant_eq, targetExpressions.determinant_eval _ targetAdmitted.1,
      ← target.data.form_eq]
    rfl
  have sourceValue : pullback.source.determinant.eval (Point.environment point) = source.data.form.determinant := by
    rewrite [← sourceExpressions.determinant_eq, sourceExpressions.determinant_eval _ sourceAdmitted.1,
      ← source.data.form_eq]
    rfl
  have targets : pullback.source.determinant.eval (Point.environment point) =
      magnitude ^ 2 * metric.determinant.eval (Point.environment mapData.image) := by
    rewrite [sourceValue, targetValue, determinant_pullback mapData pullback target source]
    dsimp only [magnitude]
    calc
      mapData.factor ^ 2 * target.data.form.determinant =
          (orientation * orientation) * mapData.factor ^ 2 * target.data.form.determinant := by
        rewrite [orientationSquare]
        ring1
      _ = (orientation * mapData.factor) ^ 2 * target.data.form.determinant := by ring1

  have initialUpper : pullback.source.determinant.eval (Point.environment point) ≤
      sourceSeed.eval (Point.environment point) ^ 2 := by
    rewrite [targets, initial.2.2.2.2]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct upper (Arithmetic.sq_nonneg_direct magnitude)).trans_eq
      (by ring1)
  have initialResidual : sourceSeed.eval (Point.environment point) ^ 2 -
      pullback.source.determinant.eval (Point.environment point) ≤ magnitude ^ 2 * budget := by
    rewrite [targets, initial.2.2.2.2]
    exact (show (magnitude * estimate.eval (Point.environment mapData.image)) ^ 2 -
      magnitude ^ 2 * metric.determinant.eval (Point.environment mapData.image) = magnitude ^ 2 *
        (estimate.eval (Point.environment mapData.image) ^ 2 -
          metric.determinant.eval (Point.environment mapData.image)) by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct initialPaid (Arithmetic.sq_nonneg_direct magnitude))
  have first := RationalFunction.SquareRoot.refine_residual_bounds sourceCount (Point.environment point)
    pullback.source.determinant sourceSeed sourceDefined initial.1
    (sourceValue.symm ▸ source.data.positive.2) initial.2.2.1 initialUpper _ initialResidual
  have last := RationalFunction.SquareRoot.refine_residual_bounds targetCount (Point.environment mapData.image)
    metric.determinant estimate targetDefined estimateDefined (targetValue.symm ▸ target.data.positive.2)
    estimatePositive upper budget initialPaid
  rewrite [← sourceOriginal] at first
  rewrite [← targetOriginal] at last
  have firstUpper := Arithmetic.le_of_sub_nonneg_direct first.2.2.1
  have lastUpper := Arithmetic.le_of_sub_nonneg_direct last.2.2.1
  have lastFloor : floor ≤ targetDensity.eval (Point.environment mapData.image) :=
    Arithmetic.le_of_sq_le_sq_direct last.2.1.le ((targetValue.symm ▸ targetFloor).trans lastUpper)
  have firstFloor : magnitude * floor ≤ sourceDensity.eval (Point.environment point) := by
    have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct (targetValue.symm ▸ targetFloor)
      (Arithmetic.sq_nonneg_direct magnitude)
    rewrite [← targets] at paid
    exact Arithmetic.le_of_sq_le_sq_direct first.2.1.le ((by ring1 :
      (magnitude * floor) ^ 2 = magnitude ^ 2 * floor ^ 2).trans_le (paid.trans firstUpper))
  have scaledUpper : pullback.source.determinant.eval (Point.environment point) ≤
      (magnitude * targetDensity.eval (Point.environment mapData.image)) ^ 2 := by
    rewrite [targets]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct lastUpper (Arithmetic.sq_nonneg_direct magnitude)).trans_eq
      (by ring1)
  have forward := (Arithmetic.sub_le_sub_direct (Fraction.Order.Basic.le_refl _)
    scaledUpper).trans first.2.2.2
  have backward : (magnitude * targetDensity.eval (Point.environment mapData.image)) ^ 2 -
      sourceDensity.eval (Point.environment point) ^ 2 ≤
      magnitude ^ 2 * quarterRadius budget targetCount := by
    have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct last.2.2.2
      (Arithmetic.sq_nonneg_direct magnitude)
    have less := Arithmetic.sub_le_sub_direct (Fraction.Order.Basic.le_refl
      ((magnitude * targetDensity.eval (Point.environment mapData.image)) ^ 2)) firstUpper
    calc
      _ ≤ (magnitude * targetDensity.eval (Point.environment mapData.image)) ^ 2 -
          pullback.source.determinant.eval (Point.environment point) := less
      _ = magnitude ^ 2 * (targetDensity.eval (Point.environment mapData.image) ^ 2 -
          metric.determinant.eval (Point.environment mapData.image)) := by rewrite [targets]; ring1
      _ ≤ _ := paid
  have positive := Arithmetic.mul_pos_direct magnitudePositive floorPositive
  exact ⟨Bounds.Square.difference_le_of_square_error _ _ _ _ first.2.1.le positive
      (Arithmetic.mul_le_mul_of_nonneg_left_direct lastFloor magnitudePositive.le)
      (first.2.2.1.trans first.2.2.2) forward,
    Bounds.Square.difference_le_of_square_error _ _ _ _
      (Arithmetic.mul_nonneg_direct magnitudePositive.le last.2.1.le) positive firstFloor
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct magnitude)
        (last.2.2.1.trans last.2.2.2)) backward⟩

end

variable (third : RationalMap.ThirdDerivatives mapExpressions) (thirdData : third.Values mapData)

include third thirdData

/-- Actual curvature transport gives the signed two-form law for the same compatible finite Newton densities.

Both original Values and map third-derivative chains are retained. The
Gaussian identity follows from the genuine metric pullback and the finite
density scaling is derived from the original seed/recurrence caches.
This is a coefficient identity, not a change-of-variables or Stokes theorem.
-/
theorem newton_curvature_pullback (count : Nat)
    (estimate composed sourceSeed targetDensity sourceDensity : RationalFunction 2)
    (composedOriginal : composed = estimate.compose (Point.environment map))
    (sourceSeedOriginal : sourceSeed = RationalFunction.mul
      (RationalFunction.mul (RationalFunction.constant orientation) mapExpressions.determinant) composed)
    (targetOriginal : targetDensity = RationalFunction.SquareRoot.refine metric.determinant count estimate)
    (sourceOriginal : sourceDensity = RationalFunction.SquareRoot.refine pullback.source.determinant count sourceSeed)
    (estimateDefined : estimate.Defined (Point.environment mapData.image))
    (estimatePositive : 0 < estimate.eval (Point.environment mapData.image)) :
    orientation * (source.curvature.gaussian * sourceDensity.eval (Point.environment point)) =
      mapData.factor * (target.curvature.gaussian * targetDensity.eval (Point.environment mapData.image)) := by
  have density := newton_density_pullback mapData pullback target source orientation orientationSquare magnitudePositive
    count estimate composed sourceSeed targetDensity sourceDensity composedOriginal sourceSeedOriginal
    targetOriginal sourceOriginal estimateDefined estimatePositive
  have gaussian := Curvature.gaussian_pullback mapData pullback third thirdData target.differential
    source.differential source.curvature target.curvature
  rewrite [gaussian, density.2.2.2.2]
  calc
    _ = (orientation * orientation) * mapData.factor *
        (target.curvature.gaussian * targetDensity.eval (Point.environment mapData.image)) := by ring1
    _ = _ := by rewrite [orientationSquare]; ring1

/-- Independently counted compatible densities have a genuinely paid signed curvature coefficient comparison.

Each original Newton count retains its own scalar residual payment. Actual
metric/connection/third-jet pullback derives Gaussian invariance; the signed
Jacobian stays distinct from its positive area magnitude. This is finite
coefficient transport, not a derivative, integral or output equality.
-/
theorem newton_independent_curvature_sq_le (sourceCount targetCount : Nat)
    (estimate composed sourceSeed sourceDensity targetDensity : RationalFunction 2)
    (composedOriginal : composed = estimate.compose (Point.environment map))
    (sourceSeedOriginal : sourceSeed = RationalFunction.mul
      (RationalFunction.mul (RationalFunction.constant orientation) mapExpressions.determinant) composed)
    (sourceOriginal : sourceDensity =
      RationalFunction.SquareRoot.refine pullback.source.determinant sourceCount sourceSeed)
    (targetOriginal : targetDensity = RationalFunction.SquareRoot.refine metric.determinant targetCount estimate)
    (estimateDefined : estimate.Defined (Point.environment mapData.image))
    (estimatePositive : 0 < estimate.eval (Point.environment mapData.image))
    (upper : metric.determinant.eval (Point.environment mapData.image) ≤
      estimate.eval (Point.environment mapData.image) ^ 2)
    (budget floor radius : Rational) (floorPositive : 0 < floor)
    (targetFloor : floor ^ 2 ≤ target.data.form.determinant)
    (initialPaid : estimate.eval (Point.environment mapData.image) ^ 2 -
      metric.determinant.eval (Point.environment mapData.image) ≤ budget)
    (sourcePaid : quarterRadius ((orientation * mapData.factor) ^ 2 * budget) sourceCount /
      ((orientation * mapData.factor) * floor) ≤ radius)
    (targetPaid : ((orientation * mapData.factor) ^ 2 * quarterRadius budget targetCount) /
      ((orientation * mapData.factor) * floor) ≤ radius) :
    (orientation * (source.curvature.gaussian * sourceDensity.eval (Point.environment point)) -
      mapData.factor * (target.curvature.gaussian * targetDensity.eval (Point.environment mapData.image))) ^ 2 ≤
        target.curvature.gaussian ^ 2 * radius ^ 2 := by
  have compared := newton_independent_density_sub_le mapData pullback target source orientation orientationSquare
    magnitudePositive sourceCount targetCount estimate composed sourceSeed sourceDensity targetDensity composedOriginal
    sourceSeedOriginal sourceOriginal targetOriginal estimateDefined estimatePositive upper budget floor floorPositive
    targetFloor initialPaid
  have lower := (Arithmetic.neg_le_neg_direct (compared.2.trans targetPaid)).trans_eq
    (by ring1 : -( (orientation * mapData.factor) * targetDensity.eval (Point.environment mapData.image) -
      sourceDensity.eval (Point.environment point)) = sourceDensity.eval (Point.environment point) -
        (orientation * mapData.factor) * targetDensity.eval (Point.environment mapData.image))
  have roots := Bounds.Square.sq_le_sq_of_bounds lower (compared.1.trans sourcePaid)
  have gaussian := Curvature.gaussian_pullback mapData pullback third thirdData target.differential
    source.differential source.curvature target.curvature
  rewrite [gaussian]
  have identity (first last value factor : Rational) :
      (orientation * (value * first) - factor * (value * last)) ^ 2 =
        value ^ 2 * (first - (orientation * factor) * last) ^ 2 := by
    have linear : orientation * (value * first) - factor * (value * last) =
        orientation * value * (first - (orientation * factor) * last) := by
      calc
        _ = orientation * (value * first) - (orientation * orientation) * factor * (value * last) := by
          rewrite [orientationSquare]
          ring1
        _ = _ := by ring1
    rewrite [linear]
    have square : orientation ^ 2 = 1 := (show orientation ^ 2 = orientation * orientation by ring1).trans
      orientationSquare
    exact (by ring1 : (orientation * value * (first - (orientation * factor) * last)) ^ 2 =
      orientation ^ 2 * (value ^ 2 * (first - (orientation * factor) * last) ^ 2)).trans (by
        rewrite [square]
        ring1)
  rewrite [identity]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct roots (Arithmetic.sq_nonneg_direct _)

/-- Genuine curvature pullback and both actual bracket payments bound signed density transport.

The coefficient comparison uses the same original differentiated connections
and map third banks. Both actual curvature values remain retained; their
Gaussian equality is derived internally from the original pullback theorem.
The result is finite reading accuracy, not an assigned integral identity.
-/
theorem reading_pullback_sq_le (floor radius : Rational) (floorPositive : 0 < floor)
    (targetFloor : floor ^ 2 ≤ target.data.form.determinant)
    (sourcePaid : ((2 * source.data.form.determinant + 3) / ((sourceScale + 1 : Nat) : Rational)) /
      ((orientation * mapData.factor) * floor) ≤ radius)
    (targetPaid : ((orientation * mapData.factor) ^ 2 * ((2 * target.data.form.determinant + 3) /
      ((targetScale + 1 : Nat) : Rational))) / ((orientation * mapData.factor) * floor) ≤ radius) :
    (reading source sourceBracket - (orientation * mapData.factor) * reading target targetBracket) ^ 2 ≤
      target.curvature.gaussian ^ 2 * radius ^ 2 := by
  have bounds := root_pullback_sub_le mapData pullback target source orientation orientationSquare magnitudePositive
    sourceBracket targetBracket floor floorPositive targetFloor
  have forward := bounds.1.trans sourcePaid
  have backward := bounds.2.trans targetPaid
  have lower : -radius ≤ sourceBracket.upper - (orientation * mapData.factor) * targetBracket.upper := by
    exact (Arithmetic.neg_le_neg_direct backward).trans_eq (by ring1)
  have roots := Purelib.Geometry.Rational.Box.sq_le_endpoint_max lower forward
  have negativeSquare : (-radius) ^ 2 = radius ^ 2 := by ring1
  rewrite [negativeSquare, Fraction.Order.Basic.max_self] at roots
  have gaussian := Curvature.gaussian_pullback mapData pullback third thirdData target.differential
    source.differential source.curvature target.curvature
  dsimp only [reading]
  rewrite [gaussian]
  have identity : (target.curvature.gaussian * sourceBracket.upper -
      (orientation * mapData.factor) * (target.curvature.gaussian * targetBracket.upper)) ^ 2 =
      target.curvature.gaussian ^ 2 *
        (sourceBracket.upper - (orientation * mapData.factor) * targetBracket.upper) ^ 2 := by ring1
  rewrite [identity]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct roots (Arithmetic.sq_nonneg_direct target.curvature.gaussian)

/-- The same physical scalar weight preserves the genuine finite density-transport error bound. -/
theorem weighted_reading_pullback_sq_le (weight floor radius : Rational) (floorPositive : 0 < floor)
    (targetFloor : floor ^ 2 ≤ target.data.form.determinant)
    (sourcePaid : ((2 * source.data.form.determinant + 3) / ((sourceScale + 1 : Nat) : Rational)) /
      ((orientation * mapData.factor) * floor) ≤ radius)
    (targetPaid : ((orientation * mapData.factor) ^ 2 * ((2 * target.data.form.determinant + 3) /
      ((targetScale + 1 : Nat) : Rational))) / ((orientation * mapData.factor) * floor) ≤ radius) :
    (weight * reading source sourceBracket -
        weight * (orientation * mapData.factor) * reading target targetBracket) ^ 2 ≤
      weight ^ 2 * (target.curvature.gaussian ^ 2 * radius ^ 2) := by
  have bound := reading_pullback_sq_le mapData pullback target source orientation orientationSquare magnitudePositive
    sourceBracket targetBracket third thirdData floor radius floorPositive targetFloor sourcePaid targetPaid
  have weighted := Arithmetic.mul_le_mul_of_nonneg_left_direct bound (Arithmetic.sq_nonneg_direct weight)
  exact (show (weight * reading source sourceBracket -
      weight * (orientation * mapData.factor) * reading target targetBracket) ^ 2 =
      weight ^ 2 * (reading source sourceBracket -
        (orientation * mapData.factor) * reading target targetBracket) ^ 2 by ring1).trans_le weighted

/-- Actual metric pullback, saved target variation and true cell-weight defects jointly bound weighted readings.

The actual map-image Values and the independently saved target Values may
belong to different points, with separately retained brackets. Genuine
metric variation and both bracket payments derive their reading discrepancy.
The cell secant defect is separate geometric evidence; no reading, source,
output, integral or Stokes comparison is supplied as a premise.
-/
theorem weighted_reading_pullback_variation_sq_le
    {savedPoint : Point Rational} {savedAdmitted : metric.Admitted savedPoint}
    (saved : Values targetExpressions savedPoint savedAdmitted) {savedScale : Nat}
    (savedBracket : Bracket saved savedScale)
    (sourceWeight targetWeight floor radius variationFloor determinantVariation rootRadius curvatureVariation
      rootBound curvatureBound distanceRadius weightRadius : Rational)
    (floorPositive : 0 < floor) (targetFloor : floor ^ 2 ≤ target.data.form.determinant)
    (sourcePaid : ((2 * source.data.form.determinant + 3) / ((sourceScale + 1 : Nat) : Rational)) /
      ((orientation * mapData.factor) * floor) ≤ radius)
    (targetPaid : ((orientation * mapData.factor) ^ 2 * ((2 * target.data.form.determinant + 3) /
      ((targetScale + 1 : Nat) : Rational))) / ((orientation * mapData.factor) * floor) ≤ radius)
    (variation : Variation (parentScale := savedScale) saved target targetBracket variationFloor
      determinantVariation rootRadius curvatureVariation rootBound curvatureBound distanceRadius)
    (weightPaid : (sourceWeight * (orientation * mapData.factor) - targetWeight) ^ 2 ≤ weightRadius ^ 2) :
    (sourceWeight * reading source sourceBracket - targetWeight * reading saved savedBracket) ^ 2 ≤
      3 * (sourceWeight ^ 2 * (target.curvature.gaussian ^ 2 * radius ^ 2) +
        (sourceWeight * (orientation * mapData.factor)) ^ 2 * distanceRadius ^ 2 +
        weightRadius ^ 2 * (reading saved savedBracket) ^ 2) := by
  have pullbackBound := weighted_reading_pullback_sq_le mapData pullback target source orientation orientationSquare
    magnitudePositive sourceBracket targetBracket third thirdData sourceWeight floor radius floorPositive targetFloor
    sourcePaid targetPaid
  obtain ⟨floorPositive, variationNonnegative, targetFloor, savedFloor, forward, backward, targetPaid,
    savedPaid, curvatureNonnegative, curvatureDifference, targetRoot, savedCurvature, paid⟩ := variation
  have roots := root_difference_sq_le target saved targetBracket savedBracket variationFloor determinantVariation
    rootRadius floorPositive variationNonnegative targetFloor savedFloor forward backward targetPaid savedPaid
  have readings := (reading_difference_sq_le target saved targetBracket savedBracket curvatureVariation
    (rootRadius ^ 2) rootBound curvatureBound curvatureNonnegative curvatureDifference roots targetRoot
    savedCurvature).trans paid
  have variationBound : ((sourceWeight * (orientation * mapData.factor)) *
      (reading target targetBracket - reading saved savedBracket)) ^ 2 ≤
        (sourceWeight * (orientation * mapData.factor)) ^ 2 * distanceRadius ^ 2 :=
    (show ((sourceWeight * (orientation * mapData.factor)) *
      (reading target targetBracket - reading saved savedBracket)) ^ 2 =
        (sourceWeight * (orientation * mapData.factor)) ^ 2 *
          (reading target targetBracket - reading saved savedBracket) ^ 2 by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct readings (Arithmetic.sq_nonneg_direct _))
  have weightBound : ((sourceWeight * (orientation * mapData.factor) - targetWeight) *
      reading saved savedBracket) ^ 2 ≤ weightRadius ^ 2 * (reading saved savedBracket) ^ 2 :=
    (show ((sourceWeight * (orientation * mapData.factor) - targetWeight) * reading saved savedBracket) ^ 2 =
      (sourceWeight * (orientation * mapData.factor) - targetWeight) ^ 2 *
        (reading saved savedBracket) ^ 2 by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct weightPaid (Arithmetic.sq_nonneg_direct _))
  have bounds := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct pullbackBound variationBound) weightBound)
    (by decide : (0 : Rational) ≤ 3)
  have scalar (weight magnitude first middle last finalWeight : Rational) :
      weight * first - finalWeight * last = (weight * first - weight * magnitude * middle) +
        (weight * magnitude * (middle - last)) + ((weight * magnitude - finalWeight) * last) := by ring1
  rewrite [scalar sourceWeight (orientation * mapData.factor) (reading source sourceBracket)
    (reading target targetBracket) (reading saved savedBracket) targetWeight]
  exact (Bounds.Square.Boundary.add_sq_le_three _ _ _).trans bounds

include source in
omit third thirdData in
/-- Independent retained Newton seeds and counts give the true signed chart density discrepancy.

Each seed retains its own domain, positive upper-square certificate and
initial residual budget. The original metric pullback derives the common
squared target and positive source floor. Both finite Newton recurrences
pay their own error; no seed compatibility, common count, exact root or
source/output identity is supplied.
-/
theorem newton_density_sub_le (sourceCount targetCount : Nat)
    (sourceSeed targetSeed sourceDensity targetDensity : RationalFunction 2)
    (sourceOriginal : sourceDensity =
      RationalFunction.SquareRoot.refine pullback.source.determinant sourceCount sourceSeed)
    (targetOriginal : targetDensity = RationalFunction.SquareRoot.refine metric.determinant targetCount targetSeed)
    (sourceSeedDefined : sourceSeed.Defined (Point.environment point))
    (targetSeedDefined : targetSeed.Defined (Point.environment mapData.image))
    (sourceSeedPositive : 0 < sourceSeed.eval (Point.environment point))
    (targetSeedPositive : 0 < targetSeed.eval (Point.environment mapData.image))
    (sourceUpper : pullback.source.determinant.eval (Point.environment point) ≤
      sourceSeed.eval (Point.environment point) ^ 2)
    (targetUpper : metric.determinant.eval (Point.environment mapData.image) ≤
      targetSeed.eval (Point.environment mapData.image) ^ 2)
    (sourceBudget targetBudget floor : Rational) (floorPositive : 0 < floor)
    (targetFloor : floor ^ 2 ≤ target.data.form.determinant)
    (sourcePaid : sourceSeed.eval (Point.environment point) ^ 2 -
      pullback.source.determinant.eval (Point.environment point) ≤ sourceBudget)
    (targetPaid : targetSeed.eval (Point.environment mapData.image) ^ 2 -
      metric.determinant.eval (Point.environment mapData.image) ≤ targetBudget) :
    sourceDensity.eval (Point.environment point) -
        (orientation * mapData.factor) * targetDensity.eval (Point.environment mapData.image) ≤
      quarterRadius sourceBudget sourceCount / ((orientation * mapData.factor) * floor) ∧
      (orientation * mapData.factor) * targetDensity.eval (Point.environment mapData.image) -
        sourceDensity.eval (Point.environment point) ≤
      ((orientation * mapData.factor) ^ 2 * quarterRadius targetBudget targetCount) /
        ((orientation * mapData.factor) * floor) := by
  let magnitude := orientation * mapData.factor
  have targetDefined : metric.determinant.Defined (Point.environment mapData.image) := by
    rewrite [← targetExpressions.determinant_eq]
    exact targetExpressions.determinant_defined mapData.image targetAdmitted.1
  have sourceDefined : pullback.source.determinant.Defined (Point.environment point) := by
    rewrite [← sourceExpressions.determinant_eq]
    exact sourceExpressions.determinant_defined point sourceAdmitted.1
  have targetValue : metric.determinant.eval (Point.environment mapData.image) = target.data.form.determinant := by
    rewrite [← targetExpressions.determinant_eq, targetExpressions.determinant_eval _ targetAdmitted.1,
      ← target.data.form_eq]
    rfl
  have sourceValue : pullback.source.determinant.eval (Point.environment point) = source.data.form.determinant := by
    rewrite [← sourceExpressions.determinant_eq, sourceExpressions.determinant_eval _ sourceAdmitted.1,
      ← source.data.form_eq]
    rfl
  have targets : pullback.source.determinant.eval (Point.environment point) =
      magnitude ^ 2 * metric.determinant.eval (Point.environment mapData.image) := by
    rewrite [sourceValue, targetValue, determinant_pullback mapData pullback target source]
    dsimp only [magnitude]
    calc
      _ = (orientation * orientation) * mapData.factor ^ 2 * target.data.form.determinant := by
        rewrite [orientationSquare]
        ring1
      _ = _ := by ring1
  have first := RationalFunction.SquareRoot.refine_residual_bounds sourceCount (Point.environment point)
    pullback.source.determinant sourceSeed sourceDefined sourceSeedDefined
    (sourceValue.symm ▸ source.data.positive.2) sourceSeedPositive sourceUpper sourceBudget sourcePaid
  have last := RationalFunction.SquareRoot.refine_residual_bounds targetCount (Point.environment mapData.image)
    metric.determinant targetSeed targetDefined targetSeedDefined (targetValue.symm ▸ target.data.positive.2)
    targetSeedPositive targetUpper targetBudget targetPaid
  rewrite [← sourceOriginal] at first
  rewrite [← targetOriginal] at last
  have firstUpper := Arithmetic.le_of_sub_nonneg_direct first.2.2.1
  have lastUpper := Arithmetic.le_of_sub_nonneg_direct last.2.2.1
  have lastFloor : floor ≤ targetDensity.eval (Point.environment mapData.image) :=
    Arithmetic.le_of_sq_le_sq_direct last.2.1.le ((targetValue.symm ▸ targetFloor).trans lastUpper)
  have firstFloor : magnitude * floor ≤ sourceDensity.eval (Point.environment point) := by
    have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct (targetValue.symm ▸ targetFloor)
      (Arithmetic.sq_nonneg_direct magnitude)
    rewrite [← targets] at paid
    exact Arithmetic.le_of_sq_le_sq_direct first.2.1.le ((by ring1 :
      (magnitude * floor) ^ 2 = magnitude ^ 2 * floor ^ 2).trans_le (paid.trans firstUpper))
  have scaledUpper : pullback.source.determinant.eval (Point.environment point) ≤
      (magnitude * targetDensity.eval (Point.environment mapData.image)) ^ 2 := by
    rewrite [targets]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct lastUpper (Arithmetic.sq_nonneg_direct magnitude)).trans_eq
      (by ring1)
  have forward := (Arithmetic.sub_le_sub_direct (Basic.le_refl _)
    scaledUpper).trans first.2.2.2
  have backward : (magnitude * targetDensity.eval (Point.environment mapData.image)) ^ 2 -
      sourceDensity.eval (Point.environment point) ^ 2 ≤ magnitude ^ 2 * quarterRadius targetBudget targetCount := by
    have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct last.2.2.2 (Arithmetic.sq_nonneg_direct magnitude)
    have lower := Arithmetic.sub_le_sub_direct (Basic.le_refl
      ((magnitude * targetDensity.eval (Point.environment mapData.image)) ^ 2)) firstUpper
    exact lower.trans ((by rewrite [targets]; ring1 :
      (magnitude * targetDensity.eval (Point.environment mapData.image)) ^ 2 -
        pullback.source.determinant.eval (Point.environment point) = magnitude ^ 2 *
          (targetDensity.eval (Point.environment mapData.image) ^ 2 -
            metric.determinant.eval (Point.environment mapData.image))).trans_le paid)
  have positive := Arithmetic.mul_pos_direct magnitudePositive floorPositive
  exact ⟨Bounds.Square.difference_le_of_square_error _ _ _ _ first.2.1.le positive
      (Arithmetic.mul_le_mul_of_nonneg_left_direct lastFloor magnitudePositive.le)
      (first.2.2.1.trans first.2.2.2) forward,
    Bounds.Square.difference_le_of_square_error _ _ _ _
      (Arithmetic.mul_nonneg_direct magnitudePositive.le last.2.1.le) positive firstFloor
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct magnitude)
        (last.2.2.1.trans last.2.2.2)) backward⟩

end Purelib.Geometry.Plane.Metric.Curvature.Values.Area
