module

public import Purelib.RationalFunctions.Curve.Turning.RationalMapWord
import Purelib.RationalFunctions.Curve.Turning.Scale
public import Purelib.RationalFunctions.Curve.Product
import Purelib.RationalFunctions.Curve.Turning.RationalMapSynchronization
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Clearance.Pair.Product
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Synchronized original rational-curve products

The product position and its independent whole scan use the same physical
parameter and the actual two original quotient domains. The product scan is
retained independently of both factor scans.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Turn.Path.Winding (Comparison)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)

variable {leftCurve rightCurve : RationalCurve} {start stop rightStart rightStop productStart productStop : Rational}

/-- The actual product quotient position is the product of the two original positions at the same time. -/
theorem product_position (left : Prepared leftCurve start stop) (right : Prepared rightCurve rightStart rightStop)
    (product : Prepared (leftCurve.mul rightCurve) productStart productStop) (time : Rational)
    (leftDefined : leftCurve.denominatorAt time ≠ 0) (rightDefined : rightCurve.denominatorAt time ≠ 0) :
    product.position 1 time = left.position 1 time * right.position 1 time := by
  change (⟨((leftCurve.mul rightCurve).point time).re, ((leftCurve.mul rightCurve).point time).im⟩ :
    Pair Rational 1) = _
  rewrite [point_mul leftCurve rightCurve time leftDefined rightDefined]
  apply Pair.ext
  · change (leftCurve.point time).re * (rightCurve.point time).re -
      (leftCurve.point time).im * (rightCurve.point time).im =
      (leftCurve.point time).re * (rightCurve.point time).re -
        1 * (leftCurve.point time).im * (rightCurve.point time).im
    ring1
  · rfl

/-- Three actual oriented cells read the original product at their synchronized sorted times.

The literal selected-map and orientation equalities identify the three physical
readings. Each factor's own admission supplies its denominator guard at that
reading, including when the selected occurrence is backward.
-/
theorem product_position_at_cells
    (left : Prepared leftCurve start stop) (right : Prepared rightCurve rightStart rightStop)
    (product : Prepared (leftCurve.mul rightCurve) productStart productStop)
    {leftSource leftTarget : Logarithm.BranchAt leftCurve}
    {rightSource rightTarget : Logarithm.BranchAt rightCurve}
    {productSource productTarget : Logarithm.BranchAt (leftCurve.mul rightCurve)}
    (leftCell : Logarithm.Cell.Oriented left.differential leftSource leftTarget)
    (rightCell : Logarithm.Cell.Oriented right.differential rightSource rightTarget)
    (productCell : Logarithm.Cell.Oriented product.differential productSource productTarget)
    (rightMap : Logarithm.Cell.Oriented.map rightCell = Logarithm.Cell.Oriented.map leftCell)
    (productMap : Logarithm.Cell.Oriented.map productCell = Logarithm.Cell.Oriented.map leftCell)
    (rightDirection : rightCell.isBackward = leftCell.isBackward)
    (productDirection : productCell.isBackward = leftCell.isBackward)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    product.position 1 (Logarithm.Cell.Oriented.sortedReading productCell time) =
      left.position 1 (Logarithm.Cell.Oriented.sortedReading leftCell time) *
        right.position 1 (Logarithm.Cell.Oriented.sortedReading rightCell time) := by
  let physicalTime := if leftCell.isBackward then 1 - time else time
  have physicalLower : 0 ≤ physicalTime := by
    dsimp only [physicalTime]
    split
    · exact Arithmetic.sub_nonneg_direct upper
    · exact lower
  have physicalUpper : physicalTime ≤ 1 := by
    dsimp only [physicalTime]
    split
    · exact (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
    · exact upper
  have domains := Logarithm.Cell.Oriented.commonMap_product_domains leftCell rightCell productCell
    rightMap productMap physicalTime physicalLower physicalUpper
  have readings := Logarithm.Cell.Oriented.three_readings leftCell rightCell productCell
    rightMap productMap rightDirection productDirection time
  rw [readings.1, readings.2.1]
  exact product_position left right product _ domains.1 domains.2.2.1

/-- The original cleared Gaussian product is the product of its two original cleared values.

The retained numerator product is evaluated on its original quotient domain.
Its denominator quadrance is exactly the product of the two original
denominator quadrances, so the two clearings multiply without any extra scale.
-/
theorem product_value (left : Prepared leftCurve start stop) (right : Prepared rightCurve rightStart rightStop)
    (product : Prepared (leftCurve.mul rightCurve) productStart productStop) (time : Rational)
    (leftDefined : leftCurve.denominatorAt time ≠ 0) (rightDefined : rightCurve.denominatorAt time ≠ 0) :
    Turn.Path.value product.edge 1 time =
      Turn.Path.value left.edge 1 time * Turn.Path.value right.edge 1 time := by
  have productDefined := denominatorAt_mul_ne leftCurve rightCurve time leftDefined rightDefined
  rewrite [product.value_eq 1 time productDefined, product_position left right product time leftDefined rightDefined,
    left.value_eq 1 time leftDefined, right.value_eq 1 time rightDefined, Pair.scale_mul_scale,
    denominatorAt_mul, Canonical.normSq_mul]
  rfl

/-- Construct the retained product edge's clearance from the two original factor clearances.

Both original whole-curve denominator domains identify the displayed
cleared product polynomial values. The new lower bound uses the retained
factor bounds on their common supplied finite interval.
-/
def productClearance (left : Prepared leftCurve start stop) (right : Prepared rightCurve rightStart rightStop)
    (product : Prepared (leftCurve.mul rightCurve) productStart productStop) {interval : Interval.Bounds}
    (leftClearance : Certificate left.edge.realPart left.edge.imagPart interval)
    (rightClearance : Certificate right.edge.realPart right.edge.imagPart interval)
    (leftDefined : ∀ time, leftCurve.denominatorAt time ≠ 0)
    (rightDefined : ∀ time, rightCurve.denominatorAt time ≠ 0) :
    Certificate product.edge.realPart product.edge.imagPart interval := by
  apply Certificate.complexProduct leftClearance rightClearance
  · intro time
    have reading := congrArg Pair.re (product_value left right product time (leftDefined time) (rightDefined time))
    exact reading.trans (by dsimp only [Turn.Path.value, Pair.mul_re]; ring1)
  · intro time
    exact congrArg Pair.im (product_value left right product time (leftDefined time) (rightDefined time))

/-- The independently retained product scan has the actual product directions at both common endpoints.

Each direction comes from its original normalization cache. The three
denominator clearings derive a positive factor at the same physical time;
no product direction is supplied as an assumption.
-/
theorem product_directions (left : Prepared leftCurve start stop) (right : Prepared rightCurve rightStart rightStop)
    (product : Prepared (leftCurve.mul rightCurve) productStart productStop)
    (leftScan : Comparison left.edge 1) (rightScan : Comparison right.edge 1)
    (productScan : Comparison product.edge 1)
    (rightInterval : rightScan.interval = leftScan.interval)
    (productInterval : productScan.interval = leftScan.interval)
    (leftDefined : ∀ time, leftScan.interval.Contains time → leftCurve.denominatorAt time ≠ 0)
    (rightDefined : ∀ time, leftScan.interval.Contains time → rightCurve.denominatorAt time ≠ 0) :
    productScan.traversal.initial.direction = Turn.Direction.multiply leftScan.traversal.positive
      leftScan.traversal.initial.direction rightScan.traversal.initial.direction ∧
    productScan.traversal.terminal.direction = Turn.Direction.multiply leftScan.traversal.positive
      leftScan.traversal.terminal.direction rightScan.traversal.terminal.direction := by
  have rightLower := congrArg Purelib.Data.Rat.Interval.Bounds.lower rightInterval
  have rightUpper := congrArg Purelib.Data.Rat.Interval.Bounds.upper rightInterval
  have productLower := congrArg Purelib.Data.Rat.Interval.Bounds.lower productInterval
  have productUpper := congrArg Purelib.Data.Rat.Interval.Bounds.upper productInterval
  have firstInside : leftScan.interval.Contains leftScan.interval.lower :=
    ⟨Purelib.Data.Rat.Fraction.Order.Basic.le_refl _, leftScan.interval.valid⟩
  have lastInside : leftScan.interval.Contains leftScan.interval.upper :=
    ⟨leftScan.interval.valid, Purelib.Data.Rat.Fraction.Order.Basic.le_refl _⟩
  have first := product_value left right product _ (leftDefined _ firstInside) (rightDefined _ firstInside)
  have last := product_value left right product _ (leftDefined _ lastInside) (rightDefined _ lastInside)
  constructor
  · exact (Comparison.quadratic_product_endpoint leftScan.traversal.positive leftScan.traversal.initial
      rightScan.traversal.initial productScan.traversal.initial 1 (by decide) (by
        rewrite [rightLower, productLower, Pair.scale_one]
        exact first)).1
  · exact (Comparison.quadratic_product_endpoint leftScan.traversal.positive leftScan.traversal.terminal
      rightScan.traversal.terminal productScan.traversal.terminal 1 (by decide) (by
        rewrite [rightUpper, productUpper, Pair.scale_one]
        exact last)).1

/-- Independent whole scans of the actual product and factors retain their product turn and both endpoint carries.

All three comparisons use the same physical interval. The original denominator
witnesses derive the product domain and quotient-position equality; no proposed
product direction or independently chosen position relation is assumed.
-/
theorem product_readings (left : Prepared leftCurve start stop) (right : Prepared rightCurve rightStart rightStop)
    (product : Prepared (leftCurve.mul rightCurve) productStart productStop)
    (leftScan : Comparison left.edge 1) (rightScan : Comparison right.edge 1)
    (productScan : Comparison product.edge 1)
    (rightInterval : rightScan.interval = leftScan.interval)
    (productInterval : productScan.interval = leftScan.interval)
    (proper : leftScan.interval.lower < leftScan.interval.upper)
    (leftDefined : ∀ time, leftScan.interval.Contains time → leftCurve.denominatorAt time ≠ 0)
    (rightDefined : ∀ time, leftScan.interval.Contains time → rightCurve.denominatorAt time ≠ 0) :
    Turn.Lifted.compose leftScan.traversal.turn rightScan.traversal.turn = productScan.traversal.turn ∧
      productScan.traversal.crossings = leftScan.traversal.crossings + rightScan.traversal.crossings +
        Turn.Direction.carry leftScan.traversal.positive leftScan.traversal.terminal.direction
          rightScan.traversal.terminal.direction -
        Turn.Direction.carry leftScan.traversal.positive leftScan.traversal.initial.direction
          rightScan.traversal.initial.direction := by
  apply quadratic_product_readings_of_positions left right product leftScan rightScan productScan
    rightInterval productInterval proper (fun _ => 1) leftDefined rightDefined
    (fun time inside =>
      denominatorAt_mul_ne leftCurve rightCurve time (leftDefined time inside) (rightDefined time inside))
    (fun _ _ => by decide)
  intro time inside
  rewrite [Pair.scale_one]
  exact product_position left right product time (leftDefined time inside) (rightDefined time inside)

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Word.Oriented

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane
open Purelib.Polynomial.Ascending.Rational
open Purelib.Algebra.Quadratic (Pair)
open Turn.Path

section ProductCorrection

variable {leftCurve rightCurve : RationalCurve}
variable {leftStart leftStop rightStart rightStop productStart productStop : Rational}
variable (left : Turning.Prepared leftCurve leftStart leftStop)
variable (right : Turning.Prepared rightCurve rightStart rightStop)
variable (product : Turning.Prepared (leftCurve.mul rightCurve) productStart productStop)
variable (leftScan : Winding.Comparison left.edge 1) (rightScan : Winding.Comparison right.edge 1)
variable (productScan : Winding.Comparison product.edge 1)
variable (rightInterval : rightScan.interval = leftScan.interval)
variable (productInterval : productScan.interval = leftScan.interval)
variable (leftDefined : ∀ time, leftScan.interval.Contains time → leftCurve.denominatorAt time ≠ 0)
variable (rightDefined : ∀ time, leftScan.interval.Contains time → rightCurve.denominatorAt time ≠ 0)
variable (leftTarget rightTarget productTarget baseProduct : Turn.Lifted 1)
variable (leftTargetEq : leftTarget.direction = leftScan.traversal.terminal.direction)
variable (rightTargetEq : rightTarget.direction = rightScan.traversal.terminal.direction)
variable (productTargetEq : productTarget.direction = productScan.traversal.terminal.direction)
variable (baseProductEq : baseProduct = Turn.Lifted.compose leftTarget rightTarget)

/-- Retain a baseline correction at the original product scans' terminal rays.

The product direction follows from the actual rational product and the three
independent scans on their common physical interval. The supplied product is
the retained cache of the two selected factor lifts.
-/
def scanProductBaseline : Turn.Lifted.ProductCorrection leftTarget rightTarget baseProduct productTarget :=
  Turn.Lifted.ProductCorrection.ofProduct leftTarget rightTarget baseProduct productTarget baseProductEq (by
    have directions := Turning.Prepared.product_directions left right product leftScan rightScan productScan
      rightInterval productInterval leftDefined rightDefined
    have productDirection := congrArg Turn.Lifted.direction baseProductEq
    rw [Turn.Lifted.compose_direction, leftTargetEq, rightTargetEq, ← directions.2, ← productTargetEq]
      at productDirection
    exact productDirection)

variable {leftSource : BranchAt leftCurve} {rightSource : BranchAt rightCurve}
variable {productSource : BranchAt (leftCurve.mul rightCurve)}
variable {leftTargets : List (BranchAt leftCurve)} {rightTargets : List (BranchAt rightCurve)}
variable {productTargets : List (BranchAt (leftCurve.mul rightCurve))}
variable {leftWord : Oriented left.differential leftSource leftTargets}
variable {rightWord : Oriented right.differential rightSource rightTargets}
variable {productWord : Oriented product.differential productSource productTargets}
variable {leftStrict : ∀ i, (leftWord.sourceIndex i).time ≠ (leftWord.targetIndex i).time →
  Cell.Oriented.Strict (leftWord.step i)}
variable {rightStrict : ∀ i, (rightWord.sourceIndex i).time ≠ (rightWord.targetIndex i).time →
  Cell.Oriented.Strict (rightWord.step i)}
variable {productStrict : ∀ i, (productWord.sourceIndex i).time ≠ (productWord.targetIndex i).time →
  Cell.Oriented.Strict (productWord.step i)}
variable {leftSourceInside : ∀ i, leftScan.interval.Contains (leftWord.sourceIndex i).time}
variable {leftTargetInside : ∀ i, leftScan.interval.Contains (leftWord.targetIndex i).time}
variable {rightSourceInside : ∀ i, rightScan.interval.Contains (rightWord.sourceIndex i).time}
variable {rightTargetInside : ∀ i, rightScan.interval.Contains (rightWord.targetIndex i).time}
variable {productSourceInside : ∀ i, productScan.interval.Contains (productWord.sourceIndex i).time}
variable {productTargetInside : ∀ i, productScan.interval.Contains (productWord.targetIndex i).time}
variable (leftBank : RestrictionBank left leftScan leftWord leftStrict leftSourceInside leftTargetInside)
variable (rightBank : RestrictionBank right rightScan rightWord rightStrict rightSourceInside rightTargetInside)
variable (productBank : RestrictionBank product productScan productWord productStrict
  productSourceInside productTargetInside)
variable (leftFirst : leftSource.time = left.edge.start) (leftLast : (terminal leftWord).time = left.edge.stop)
variable (rightFirst : rightSource.time = right.edge.start) (rightLast : (terminal rightWord).time = right.edge.stop)
variable (productFirst : productSource.time = product.edge.start)
  (productLast : (terminal productWord).time = product.edge.stop)
variable {leftInitial rightInitial productInitial : Turn.Lifted 1}
variable (leftMeeting : leftInitial.direction = leftScan.traversal.initial.direction)
variable (rightMeeting : rightInitial.direction = rightScan.traversal.initial.direction)
variable (productMeeting : productInitial.direction = productScan.traversal.initial.direction)
variable (leftBranches : Branch.Mixed.Sequential leftBank.entries.get leftWord.positions leftInitial)
variable (rightBranches : Branch.Mixed.Sequential rightBank.entries.get rightWord.positions rightInitial)
variable (productBranches : Branch.Mixed.Sequential productBank.entries.get productWord.positions productInitial)
variable (finalProduct : Turn.Lifted 1)
variable (finalProductEq : finalProduct = Turn.Lifted.compose leftBranches.final rightBranches.final)

/-- Three retained mapped occurrences read their own original paths at one actual physical time.

Literal equality of the selected original maps and of their orientations
supplies the common sorted reading. The product position is derived from
the original curve multiplication and the original cells' domain admissions.
-/
theorem mappedProduct_values {leftIndex : Fin leftTargets.length} {rightIndex : Fin rightTargets.length}
    {productIndex : Fin productTargets.length}
    (leftOccurrence : leftBank.MappedOccurrence leftIndex)
    (rightOccurrence : rightBank.MappedOccurrence rightIndex)
    (productOccurrence : productBank.MappedOccurrence productIndex)
    (rightMap : Cell.Oriented.map (rightWord.step rightIndex) = Cell.Oriented.map (leftWord.step leftIndex))
    (productMap : Cell.Oriented.map (productWord.step productIndex) = Cell.Oriented.map (leftWord.step leftIndex))
    (rightDirection : (rightWord.step rightIndex).isBackward = (leftWord.step leftIndex).isBackward)
    (productDirection : (productWord.step productIndex).isBackward = (leftWord.step leftIndex).isBackward)
    (time : Rational) (inside : Cell.unitBounds.Contains time) :
    let physical := Cell.Oriented.sortedReading (leftWord.step leftIndex) time
    Turn.Path.value leftOccurrence.clearing.val.edge 1 time =
      Pair.scale (Evaluation.scalarEval time leftOccurrence.clearing.val.denominator ^ 2)
        (Turn.Path.value left.edge 1 physical) ∧
    Turn.Path.value rightOccurrence.clearing.val.edge 1 time =
      Pair.scale (Evaluation.scalarEval time rightOccurrence.clearing.val.denominator ^ 2)
        (Turn.Path.value right.edge 1 physical) ∧
    Turn.Path.value productOccurrence.clearing.val.edge 1 time =
      Pair.scale (Evaluation.scalarEval time productOccurrence.clearing.val.denominator ^ 2)
        (Turn.Path.value product.edge 1 physical) ∧
    product.position 1 physical = left.position 1 physical * right.position 1 physical := by
  have first := leftOccurrence.synchronized_value (leftWord.step leftIndex) rfl rfl 1 time inside
  have second := rightOccurrence.synchronized_value (leftWord.step leftIndex) rightMap rightDirection 1 time inside
  have third := productOccurrence.synchronized_value (leftWord.step leftIndex) productMap productDirection 1 time inside
  have positions := Turning.Prepared.product_position_at_cells left right product
    (leftWord.step leftIndex) (rightWord.step rightIndex) (productWord.step productIndex)
    rightMap productMap rightDirection productDirection time inside.1 inside.2
  have readings := Cell.Oriented.three_readings (leftWord.step leftIndex) (rightWord.step rightIndex)
    (productWord.step productIndex) rightMap productMap rightDirection productDirection time
  rw [readings.1, readings.2.1] at positions
  exact ⟨first.2.2, second.2.2, third.2.2, positions⟩

/-- Transport the actual scan baseline to the three original saved word branches.

Each bank computes its own final-to-selected correction; reversing those
three corrections supplies the selected-to-final changes required by the
product transport. The final product is the supplied original cache.
-/
def scanProductCorrection :
    Turn.Lifted.ProductCorrection leftBranches.final rightBranches.final finalProduct productBranches.final :=
  Turn.Lifted.ProductCorrection.ofCorrections
    (scanProductBaseline left right product leftScan rightScan productScan rightInterval productInterval
      leftDefined rightDefined leftTarget rightTarget productTarget baseProduct leftTargetEq rightTargetEq
      productTargetEq baseProductEq)
    (leftBank.correction leftFirst leftLast leftMeeting leftBranches leftTarget leftTargetEq).reverse
    (rightBank.correction rightFirst rightLast rightMeeting rightBranches rightTarget rightTargetEq).reverse
    (productBank.correction productFirst productLast productMeeting productBranches
      productTarget productTargetEq).reverse
    finalProduct finalProductEq

/-- The product correction reads all three original mapped crossing folds with their actual signs.

Each selected-to-final change is the negative of its bank's retained
final-to-selected correction. The product change is added and both factor
changes are subtracted from the original baseline.
-/
theorem scanProductCorrection_value (leftMapped : leftBank.MappedWord)
    (rightMapped : rightBank.MappedWord) (productMapped : productBank.MappedWord) :
    (scanProductCorrection left right product leftScan rightScan productScan rightInterval productInterval
      leftDefined rightDefined leftTarget rightTarget productTarget baseProduct leftTargetEq rightTargetEq
      productTargetEq baseProductEq leftBank rightBank productBank leftFirst leftLast rightFirst rightLast
      productFirst productLast leftMeeting rightMeeting productMeeting leftBranches rightBranches productBranches
      finalProduct finalProductEq).value =
    (scanProductBaseline left right product leftScan rightScan productScan rightInterval productInterval
      leftDefined rightDefined leftTarget rightTarget productTarget baseProduct leftTargetEq rightTargetEq
      productTargetEq baseProductEq).value +
      -(productTarget.winding - (productInitial.winding + productMapped.crossings)) -
      -(leftTarget.winding - (leftInitial.winding + leftMapped.crossings)) -
      -(rightTarget.winding - (rightInitial.winding + rightMapped.crossings)) := by
  have result := Turn.Lifted.ProductCorrection.ofCorrections_value
    (scanProductBaseline left right product leftScan rightScan productScan rightInterval productInterval
      leftDefined rightDefined leftTarget rightTarget productTarget baseProduct leftTargetEq rightTargetEq
      productTargetEq baseProductEq)
    (leftBank.correction leftFirst leftLast leftMeeting leftBranches leftTarget leftTargetEq).reverse
    (rightBank.correction rightFirst rightLast rightMeeting rightBranches rightTarget rightTargetEq).reverse
    (productBank.correction productFirst productLast productMeeting productBranches
      productTarget productTargetEq).reverse finalProduct finalProductEq
  change _ = _ + -(productBank.correction productFirst productLast productMeeting productBranches
    productTarget productTargetEq).value -
    -(leftBank.correction leftFirst leftLast leftMeeting leftBranches leftTarget leftTargetEq).value -
    -(rightBank.correction rightFirst rightLast rightMeeting rightBranches rightTarget rightTargetEq).value at result
  rw [productMapped.correction_value productFirst productLast productMeeting productBranches productTarget
      productTargetEq,
    leftMapped.correction_value leftFirst leftLast leftMeeting leftBranches leftTarget leftTargetEq,
    rightMapped.correction_value rightFirst rightLast rightMeeting rightBranches rightTarget rightTargetEq] at result
  exact result

/-- The actual final product cache has zero correction exactly at the original product branch lift. -/
theorem scanProductCorrection_zero_iff :
    (scanProductCorrection left right product leftScan rightScan productScan rightInterval productInterval
      leftDefined rightDefined leftTarget rightTarget productTarget baseProduct leftTargetEq rightTargetEq
      productTargetEq baseProductEq leftBank rightBank productBank leftFirst leftLast rightFirst rightLast
      productFirst productLast leftMeeting rightMeeting productMeeting leftBranches rightBranches productBranches
      finalProduct finalProductEq).value = 0 ↔ finalProduct = productBranches.final :=
  (scanProductCorrection left right product leftScan rightScan productScan rightInterval productInterval
    leftDefined rightDefined leftTarget rightTarget productTarget baseProduct leftTargetEq rightTargetEq
    productTargetEq baseProductEq leftBank rightBank productBank leftFirst leftLast rightFirst rightLast
    productFirst productLast leftMeeting rightMeeting productMeeting leftBranches rightBranches productBranches
    finalProduct finalProductEq).value_eq_zero_iff

end ProductCorrection

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Word.Oriented

end
