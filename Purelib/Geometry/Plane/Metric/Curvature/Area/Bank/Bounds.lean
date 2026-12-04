module

public import Purelib.Geometry.Plane.Metric.Curvature.Area.Bank.Process
public import Purelib.RationalFunctions.Multivariate.Bounds
import Purelib.RationalFunctions.Multivariate.Reciprocal.Bounds
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Plane.Metric.Curvature.Area.Density
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Coefficient-derived bounds for retained physical area banks

Original rational coefficient tables, their supplied sparse Horner caches and
true whole-box denominator floors bound the same numeric determinant and
Gaussian readings. Actual quarter-cell geometry and separate bracket-stage
payments then derive the original local refinement certificate.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature.Values.Area.Bank.On

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {metric : Field} {partials : Field.Expressions metric}
    {expressions : Connection.Expressions metric partials}

/-- Every actual point of the original box satisfies its finite squared-coordinate ceiling. -/
private theorem coordinate_bounds (root : Box) (point : Point Rational)
    (inside : root.Contains ⟨point.x, point.y⟩) :
    ∀ index, (Point.environment point index) ^ 2 ≤ root.coordinateSqBound := by
  intro index
  have first : point.x ^ 2 ≤ root.coordinateSqBound := by
    rewrite [root.coordinateSqBound_eq_original]
    exact (Box.sq_le_endpoint_max inside.1 inside.2.1).trans (Basic.le_max_left _ _)
  have last : point.y ^ 2 ≤ root.coordinateSqBound := by
    rewrite [root.coordinateSqBound_eq_original]
    exact (Box.sq_le_endpoint_max inside.2.2.1 inside.2.2.2).trans (Basic.le_max_right _ _)
  dsimp only [Point.environment]
  split
  · exact first
  · exact last

/-- Genuine sparse caches and a denominator floor bound the same physical rational reading. -/
private theorem value_bound (root : Box) (input : RationalFunction 2) (numerator : Horner)
    (original : numerator = Sparse.Bounds.bounds input.numerator root.coordinateSqBound)
    (floor : Rational) (positive : 0 < floor) (point : Point Rational)
    (inside : root.Contains ⟨point.x, point.y⟩)
    (denominator : floor ≤ input.denominator.eval (Point.environment point) ^ 2) :
    input.eval (Point.environment point) ^ 2 ≤ numerator.value / floor := by
  have upper := Sparse.Bounds.value_sq_le input.numerator root.coordinateSqBound root.coordinateSqBound_nonneg
    (Point.environment point) (coordinate_bounds root point inside)
  rewrite [← original] at upper
  exact RationalFunction.value_square_le input (Point.environment point) floor numerator.value
    positive denominator upper

/-- Actual points of one retained physical cell pay the common rational secant by its saved span. -/
private theorem difference_bound (root : Box) (input : RationalFunction 2) (numerator denominator : Horner)
    (numeratorOriginal : numerator = Sparse.Bounds.bounds input.numerator root.coordinateSqBound)
    (denominatorOriginal : denominator = Sparse.Bounds.bounds input.denominator root.coordinateSqBound)
    (floor : Rational) (positive : 0 < floor) (sample : Sample expressions) (point : Point Rational)
    (within : sample.box.Refines root) (inside : sample.box.Contains ⟨point.x, point.y⟩)
    (firstFloor : floor ≤ input.denominator.eval (Point.environment point) ^ 2)
    (lastFloor : floor ≤ input.denominator.eval (Point.environment sample.point) ^ 2) :
    (input.eval (Point.environment point) - input.eval (Point.environment sample.point)) ^ 2 ≤
      Quotient.differenceBound numerator denominator floor * sample.span ^ 2 := by
  exact RationalFunction.difference_sq_le input root.coordinateSqBound (sample.span ^ 2)
    root.coordinateSqBound_nonneg (Arithmetic.sq_nonneg_direct _) numerator denominator numeratorOriginal
    denominatorOriginal floor positive (Point.environment point) (Point.environment sample.point) firstFloor lastFloor
    (coordinate_bounds root point (within.contains inside))
    (coordinate_bounds root sample.point (within.contains sample.point_contains)) (by
      intro index
      dsimp only [Point.environment]
      split
      · exact sample.horizontal_displacement_sq_le point inside
      · exact sample.vertical_displacement_sq_le point inside)

/-- Rational jet views and genuine coefficient budgets derive local refinement of the same original physical samples.

The two supplied expressions read the actual determinant and Gaussian of
each original numeric cache. Their four Horner objects retain exact original
coefficient-fold equations. Positive raw denominator floors and a positive
metric determinant floor are genuine whole-box hypotheses; the remaining
scalar inequalities are finite rational budget checks on those same caches.
No metric variation, cell refinement or integral relation is assumed.
-/
theorem localBounds_of_rational (root : Box) (determinant gaussian : RationalFunction 2)
    (detNumerator detDenominator gaussianNumerator gaussianDenominator : Horner)
    (detNumeratorOriginal : detNumerator = Sparse.Bounds.bounds determinant.numerator root.coordinateSqBound)
    (detDenominatorOriginal : detDenominator = Sparse.Bounds.bounds determinant.denominator root.coordinateSqBound)
    (gaussianNumeratorOriginal : gaussianNumerator = Sparse.Bounds.bounds gaussian.numerator root.coordinateSqBound)
    (gaussianDenominatorOriginal :
      gaussianDenominator = Sparse.Bounds.bounds gaussian.denominator root.coordinateSqBound)
    (detLower gaussianLower floor detUpper detSlope gaussianUpper gaussianSlope rootSlope distanceSlope : Rational)
    (detLowerPositive : 0 < detLower) (gaussianLowerPositive : 0 < gaussianLower) (floorPositive : 0 < floor)
    (detUpperNonnegative : 0 ≤ detUpper) (detSlopeNonnegative : 0 ≤ detSlope)
    (gaussianSlopeNonnegative : 0 ≤ gaussianSlope) (distanceSlopeNonnegative : 0 ≤ distanceSlope)
    (readbacks : ∀ (point : Point Rational) (admitted : metric.Admitted point)
      (values : Values expressions point admitted), root.Contains ⟨point.x, point.y⟩ →
      determinant.eval (Point.environment point) = values.data.form.determinant ∧
      gaussian.eval (Point.environment point) = values.curvature.gaussian)
    (denominatorFloors : ∀ point : Point Rational, root.Contains ⟨point.x, point.y⟩ →
      detLower ≤ determinant.denominator.eval (Point.environment point) ^ 2 ∧
      gaussianLower ≤ gaussian.denominator.eval (Point.environment point) ^ 2)
    (metricFloor : ∀ (point : Point Rational) (admitted : metric.Admitted point)
      (values : Values expressions point admitted), root.Contains ⟨point.x, point.y⟩ →
      floor ^ 2 ≤ values.data.form.determinant)
    (detValuePaid : detNumerator.value / detLower ≤ detUpper ^ 2)
    (detSecantPaid : Quotient.differenceBound detNumerator detDenominator detLower ≤ detSlope ^ 2)
    (gaussianValuePaid : gaussianNumerator.value / gaussianLower ≤ gaussianUpper)
    (gaussianSecantPaid : Quotient.differenceBound gaussianNumerator gaussianDenominator gaussianLower ≤ gaussianSlope)
    (rootPaid : (detSlope + 1) / floor ≤ rootSlope)
    (distancePaid : 2 * (gaussianSlope * (detUpper + PreparedBoxPartitions.span root) +
      gaussianUpper * rootSlope ^ 2) ≤ distanceSlope ^ 2) :
    LocalBounds (expressions := expressions) root (2 * detUpper + 3) (2 * distanceSlope) := by
  intro parent child xHigh yHigh within childOriginal parentPaid childPaid
  have childRefines : child.box.Refines parent.box := by
    rewrite [childOriginal]
    exact PreparedBoxPartitions.child_refines parent.box xHigh yHigh
  have childWithin := childRefines.trans within
  have parentInside := within.contains parent.point_contains
  have childInside := childWithin.contains child.point_contains
  have parentReadbacks := readbacks parent.point parent.admitted parent.values parentInside
  have childReadbacks := readbacks child.point child.admitted child.values childInside
  have parentFloors := denominatorFloors parent.point parentInside
  have childFloors := denominatorFloors child.point childInside
  have determinantUpper (sample : Sample expressions) (sampleWithin : sample.box.Refines root) :
      sample.values.data.form.determinant ≤ detUpper := by
    have inside := sampleWithin.contains sample.point_contains
    have bound := (value_bound root determinant detNumerator detNumeratorOriginal detLower detLowerPositive
      sample.point inside (denominatorFloors sample.point inside).1).trans detValuePaid
    rewrite [(readbacks sample.point sample.admitted sample.values inside).1] at bound
    exact Arithmetic.le_of_sq_le_sq_direct detUpperNonnegative bound
  have parentUpper := determinantUpper parent within
  have childUpper := determinantUpper child childWithin
  have parentCurvature : parent.values.curvature.gaussian ^ 2 ≤ gaussianUpper := by
    have bound := (value_bound root gaussian gaussianNumerator gaussianNumeratorOriginal gaussianLower
      gaussianLowerPositive parent.point parentInside parentFloors.2).trans gaussianValuePaid
    rewrite [parentReadbacks.2] at bound
    exact bound
  have childSpan : child.span = parent.span / 2 := by
    rewrite [child.span_original, parent.span_original]
    change PreparedBoxPartitions.span child.box = PreparedBoxPartitions.span parent.box / 2
    rewrite [childOriginal, PreparedBoxPartitions.child_span]
    rfl
  have childSpanUpper := childSpan.trans_le
    (Field.divide_le_self parent.span_nonnegative (show (1 : Rational) ≤ 2 by decide))
  have parentSpanUpper : parent.span ≤ PreparedBoxPartitions.span root := by
    rewrite [parent.span_original]
    exact Arithmetic.add_le_add_direct (Box.widthX_le_of_refines within) (Box.widthY_le_of_refines within)
  have residual (sample : Sample expressions) (upper : sample.values.data.form.determinant ≤ detUpper)
      (paid : (2 * detUpper + 3) / ((sample.stage + 1 : Nat) : Rational) ≤ sample.span) :
      (2 * sample.values.data.form.determinant + 3) / ((sample.stage + 1 : Nat) : Rational) ≤ sample.span := by
    exact (Field.divide_mono (Arithmetic.add_le_add_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct upper (by decide : (0 : Rational) ≤ 2)) 3)
      (Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos sample.stage))).trans paid
  have parentResidual := residual parent parentUpper parentPaid
  have childResidual := (residual child childUpper childPaid).trans childSpanUpper
  have childRoot : child.bracket.upper ^ 2 ≤ detUpper + PreparedBoxPartitions.span root := by
    have bound := Arithmetic.add_le_add_direct
      (child.bracket.square_residual.2.trans (childResidual.trans parentSpanUpper)) childUpper
    exact (show child.bracket.upper ^ 2 = child.bracket.upper ^ 2 - child.values.data.form.determinant +
      child.values.data.form.determinant by ring1).trans_le (bound.trans_eq (by ring1))
  have detSquare := (difference_bound root determinant detNumerator detDenominator detNumeratorOriginal
    detDenominatorOriginal detLower detLowerPositive parent child.point within
    (childRefines.contains child.point_contains) childFloors.1 parentFloors.1).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct detSecantPaid (Arithmetic.sq_nonneg_direct parent.span))
  rewrite [childReadbacks.1, parentReadbacks.1] at detSquare
  have detRadiusNonnegative := Arithmetic.mul_nonneg_direct detSlopeNonnegative parent.span_nonnegative
  have detRadiusSquare : (child.values.data.form.determinant - parent.values.data.form.determinant) ^ 2 ≤
      (detSlope * parent.span) ^ 2 := detSquare.trans_eq (by ring1)
  have forward := Arithmetic.le_of_sq_le_sq_direct detRadiusNonnegative detRadiusSquare
  have backward : parent.values.data.form.determinant - child.values.data.form.determinant ≤
      detSlope * parent.span := by
    have lower := Arithmetic.neg_le_of_sq_le_sq_direct detRadiusNonnegative detRadiusSquare
    exact Arithmetic.le_of_sub_nonneg_direct
      ((Arithmetic.sub_nonneg_direct lower).trans_eq (by ring1))
  have gaussianSquare := (difference_bound root gaussian gaussianNumerator gaussianDenominator
    gaussianNumeratorOriginal gaussianDenominatorOriginal gaussianLower gaussianLowerPositive parent child.point within
    (childRefines.contains child.point_contains) childFloors.2 parentFloors.2).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct gaussianSecantPaid (Arithmetic.sq_nonneg_direct parent.span))
  rewrite [childReadbacks.2, parentReadbacks.2] at gaussianSquare
  have bracketPaid (residual : Rational) (paid : residual ≤ parent.span) :
      (detSlope * parent.span + residual) / floor ≤ rootSlope * parent.span := by
    have sum := Arithmetic.add_le_add_direct (show detSlope * parent.span ≤ detSlope * parent.span from le_rfl) paid
    have quotient := Field.divide_mono sum floorPositive
    have multiplied := Arithmetic.mul_le_mul_of_nonneg_right_direct rootPaid parent.span_nonnegative
    exact quotient.trans ((show (detSlope * parent.span + parent.span) / floor =
      ((detSlope + 1) / floor) * parent.span by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1).trans_le multiplied)
  refine ⟨floor, detSlope * parent.span, rootSlope * parent.span, gaussianSlope * parent.span ^ 2,
    detUpper + PreparedBoxPartitions.span root, gaussianUpper, distanceSlope * parent.span,
    Arithmetic.mul_nonneg_direct distanceSlopeNonnegative parent.span_nonnegative, ?_, ?_⟩
  · refine ⟨floorPositive, detRadiusNonnegative, metricFloor child.point child.admitted child.values childInside,
      metricFloor parent.point parent.admitted parent.values parentInside, forward, backward,
      bracketPaid _ childResidual, bracketPaid _ parentResidual,
      Arithmetic.mul_nonneg_direct gaussianSlopeNonnegative (Arithmetic.sq_nonneg_direct _),
      gaussianSquare, childRoot, parentCurvature, ?_⟩
    have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct distancePaid (Arithmetic.sq_nonneg_direct parent.span)
    exact (show 2 * ((gaussianSlope * parent.span ^ 2) * (detUpper + PreparedBoxPartitions.span root) +
      gaussianUpper * (rootSlope * parent.span) ^ 2) =
      (2 * (gaussianSlope * (detUpper + PreparedBoxPartitions.span root) + gaussianUpper * rootSlope ^ 2)) *
        parent.span ^ 2 by ring1).trans_le (paid.trans_eq (by ring1))
  · rewrite [childSpan]
    have identity : distanceSlope * parent.span + 2 * distanceSlope * (parent.span / 2) =
        2 * distanceSlope * parent.span := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      calc
        _ = (distanceSlope * parent.span) * (2 * (2 : Rational)⁻¹) + distanceSlope * parent.span := by ring1
        _ = _ := by rewrite [show (2 : Rational) * (2 : Rational)⁻¹ = 1 by decide]; ring1
    exact identity.le

/-- The original determinant numerator cache and true denominator floor determine a mesh-relative bracket allowance. -/
def rationalAllowance (detNumerator : Horner) (detLower : Rational) : Rational :=
  2 * (detNumerator.value / detLower + 1) + 3

/-- Genuine nonnegative numerator data and a positive raw denominator floor make the computed allowance nonnegative. -/
theorem rationalAllowance_nonnegative (numerator : Horner) (lower : Rational)
    (numeratorNonnegative : 0 ≤ numerator.value) (positive : 0 < lower) :
    0 ≤ rationalAllowance numerator lower := by
  have quotient := Field.div_nonneg_direct numeratorNonnegative positive.le
  have successor := Arithmetic.add_le_add_direct quotient (by decide : (0 : Rational) ≤ 1)
  exact Arithmetic.add_le_add_direct
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) successor) (by decide : (0 : Rational) ≤ 3)

/-- The original nonnegative numerator cache and positive floor give a strictly positive computed allowance. -/
theorem rationalAllowance_positive (numerator : Horner) (lower : Rational)
    (numeratorNonnegative : 0 ≤ numerator.value) (positive : 0 < lower) :
    0 < rationalAllowance numerator lower := by
  have quotient := Field.div_nonneg_direct numeratorNonnegative positive.le
  have successor := Arithmetic.add_pos_of_nonneg_of_pos_direct quotient (by decide : (0 : Rational) < 1)
  exact Arithmetic.add_pos_of_pos_of_nonneg_direct
    (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) successor) (by decide : (0 : Rational) ≤ 3)

/-- The same four original coefficient caches determine a root-free rational radius factor.

The value and secant ceilings are enlarged by one before squaring, so every
finite nonnegative input budget has a genuine rational payment. All inputs
remain supplied cache objects; no metric or source is evaluated here.
-/
def rationalFactor (root : Box) (detNumerator detDenominator gaussianNumerator gaussianDenominator : Horner)
    (detLower gaussianLower floor : Rational) : Rational :=
  let detUpper := detNumerator.value / detLower + 1
  let detSlope := Quotient.differenceBound detNumerator detDenominator detLower + 1
  let gaussianUpper := gaussianNumerator.value / gaussianLower
  let gaussianSlope := Quotient.differenceBound gaussianNumerator gaussianDenominator gaussianLower
  let rootSlope := (detSlope + 1) / floor
  2 * (2 * (gaussianSlope * (detUpper + PreparedBoxPartitions.span root) + gaussianUpper * rootSlope ^ 2) + 1)

/-- A nonnegative rational budget is bounded by the square of its successor. -/
private theorem successor_square (value : Rational) (nonnegative : 0 ≤ value) : value ≤ (value + 1) ^ 2 := by
  apply Arithmetic.le_of_sub_nonneg_direct
  have bound := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct value) nonnegative) (by decide : (0 : Rational) ≤ 1)
  exact bound.trans_eq (by ring1)

attribute [local irreducible] Sparse.Bounds.bounds Quotient.differenceBound in
/-- Genuine original coefficient and domain certificates compute all local mesh and bracket payments.

Both allowance and radius factor are the actual rational operations above.
The four retained Horner caches derive every scalar ceiling and variation
payment. Positive whole-box denominator and determinant floors remain true
admission hypotheses; no desired variation, refinement or integral relation
enters. The nonnegative factor can index the original bank constructors.
-/
theorem localBounds (root : Box) (determinant gaussian : RationalFunction 2)
    (detNumerator detDenominator gaussianNumerator gaussianDenominator : Horner)
    (detNumeratorOriginal : detNumerator = Sparse.Bounds.bounds determinant.numerator root.coordinateSqBound)
    (detDenominatorOriginal : detDenominator = Sparse.Bounds.bounds determinant.denominator root.coordinateSqBound)
    (gaussianNumeratorOriginal : gaussianNumerator = Sparse.Bounds.bounds gaussian.numerator root.coordinateSqBound)
    (gaussianDenominatorOriginal :
      gaussianDenominator = Sparse.Bounds.bounds gaussian.denominator root.coordinateSqBound)
    (detLower gaussianLower floor : Rational)
    (detLowerPositive : 0 < detLower) (gaussianLowerPositive : 0 < gaussianLower) (floorPositive : 0 < floor)
    (readbacks : ∀ (point : Point Rational) (admitted : metric.Admitted point)
      (values : Values expressions point admitted), root.Contains ⟨point.x, point.y⟩ →
      determinant.eval (Point.environment point) = values.data.form.determinant ∧
      gaussian.eval (Point.environment point) = values.curvature.gaussian)
    (denominatorFloors : ∀ point : Point Rational, root.Contains ⟨point.x, point.y⟩ →
      detLower ≤ determinant.denominator.eval (Point.environment point) ^ 2 ∧
      gaussianLower ≤ gaussian.denominator.eval (Point.environment point) ^ 2)
    (metricFloor : ∀ (point : Point Rational) (admitted : metric.Admitted point)
      (values : Values expressions point admitted), root.Contains ⟨point.x, point.y⟩ →
      floor ^ 2 ≤ values.data.form.determinant) :
    0 ≤ rationalFactor root detNumerator detDenominator gaussianNumerator gaussianDenominator
        detLower gaussianLower floor ∧
      LocalBounds (expressions := expressions) root (rationalAllowance detNumerator detLower)
        (rationalFactor root detNumerator detDenominator gaussianNumerator gaussianDenominator
          detLower gaussianLower floor) := by
  have detN := Sparse.Bounds.nonnegative determinant.numerator root.coordinateSqBound root.coordinateSqBound_nonneg
  have detD := Sparse.Bounds.nonnegative determinant.denominator root.coordinateSqBound root.coordinateSqBound_nonneg
  have gaussianN := Sparse.Bounds.nonnegative gaussian.numerator root.coordinateSqBound root.coordinateSqBound_nonneg
  have gaussianD := Sparse.Bounds.nonnegative gaussian.denominator root.coordinateSqBound root.coordinateSqBound_nonneg
  rewrite [← detNumeratorOriginal] at detN
  rewrite [← detDenominatorOriginal] at detD
  rewrite [← gaussianNumeratorOriginal] at gaussianN
  rewrite [← gaussianDenominatorOriginal] at gaussianD
  let detValue := detNumerator.value / detLower
  let detSecant := Quotient.differenceBound detNumerator detDenominator detLower
  let gaussianValue := gaussianNumerator.value / gaussianLower
  let gaussianSecant := Quotient.differenceBound gaussianNumerator gaussianDenominator gaussianLower
  let rootSlope := (detSecant + 1 + 1) / floor
  let total := 2 * (gaussianSecant * (detValue + 1 + PreparedBoxPartitions.span root) +
    gaussianValue * rootSlope ^ 2)
  have detValueNonnegative : 0 ≤ detValue := Field.div_nonneg_direct detN.1 detLowerPositive.le
  have detSecantNonnegative : 0 ≤ detSecant := Quotient.differenceBound_nonnegative _ _ _
    detLowerPositive detN.1 detN.2 detD.1 detD.2
  have gaussianValueNonnegative : 0 ≤ gaussianValue := Field.div_nonneg_direct gaussianN.1 gaussianLowerPositive.le
  have gaussianSecantNonnegative : 0 ≤ gaussianSecant := Quotient.differenceBound_nonnegative _ _ _
    gaussianLowerPositive gaussianN.1 gaussianN.2 gaussianD.1 gaussianD.2
  have detUpperNonnegative : 0 ≤ detValue + 1 :=
    Arithmetic.add_le_add_direct detValueNonnegative (by decide : (0 : Rational) ≤ 1)
  have detSlopeNonnegative : 0 ≤ detSecant + 1 :=
    Arithmetic.add_le_add_direct detSecantNonnegative (by decide : (0 : Rational) ≤ 1)
  have spanNonnegative : 0 ≤ PreparedBoxPartitions.span root :=
    Arithmetic.add_le_add_direct root.widthX_nonneg root.widthY_nonneg
  have totalNonnegative : 0 ≤ total := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct gaussianSecantNonnegative
        (Arithmetic.add_le_add_direct detUpperNonnegative spanNonnegative))
      (Arithmetic.mul_nonneg_direct gaussianValueNonnegative (Arithmetic.sq_nonneg_direct rootSlope)))
  have distanceNonnegative : 0 ≤ total + 1 :=
    Arithmetic.add_le_add_direct totalNonnegative (by decide : (0 : Rational) ≤ 1)
  change 0 ≤ 2 * (total + 1) ∧ LocalBounds root (2 * (detValue + 1) + 3) (2 * (total + 1))
  refine ⟨Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) distanceNonnegative, ?_⟩
  exact localBounds_of_rational root determinant gaussian detNumerator detDenominator
    gaussianNumerator gaussianDenominator detNumeratorOriginal detDenominatorOriginal gaussianNumeratorOriginal
    gaussianDenominatorOriginal detLower gaussianLower floor (detValue + 1) (detSecant + 1)
    gaussianValue gaussianSecant rootSlope (total + 1) detLowerPositive gaussianLowerPositive floorPositive
    detUpperNonnegative detSlopeNonnegative gaussianSecantNonnegative distanceNonnegative
    readbacks denominatorFloors metricFloor (successor_square detValue detValueNonnegative)
    (successor_square detSecant detSecantNonnegative) (Basic.le_refl _) (Basic.le_refl _)
    (Basic.le_refl _) (successor_square total totalNonnegative)

/-- Genuine original Horner caches make the automatic physical radius factor at least two.

The actual squared value and secant budgets are nonnegative on their
original coordinate box, with genuine positive rational denominator floors.
The positive successor in the retained factor formula supplies this lower
bound independently of any requested accuracy or refinement conclusion.
-/
theorem rationalFactor_lower (root : Box) (determinant gaussian : RationalFunction 2)
    (detNumerator detDenominator gaussianNumerator gaussianDenominator : Horner)
    (detNumeratorOriginal : detNumerator = Sparse.Bounds.bounds determinant.numerator root.coordinateSqBound)
    (gaussianNumeratorOriginal : gaussianNumerator = Sparse.Bounds.bounds gaussian.numerator root.coordinateSqBound)
    (gaussianDenominatorOriginal :
      gaussianDenominator = Sparse.Bounds.bounds gaussian.denominator root.coordinateSqBound)
    (detLower gaussianLower floor : Rational) (detPositive : 0 < detLower) (gaussianPositive : 0 < gaussianLower) :
    2 ≤ rationalFactor root detNumerator detDenominator gaussianNumerator gaussianDenominator
      detLower gaussianLower floor := by
  have detN := Sparse.Bounds.nonnegative determinant.numerator root.coordinateSqBound root.coordinateSqBound_nonneg
  have gaussianN := Sparse.Bounds.nonnegative gaussian.numerator root.coordinateSqBound root.coordinateSqBound_nonneg
  have gaussianD := Sparse.Bounds.nonnegative gaussian.denominator root.coordinateSqBound root.coordinateSqBound_nonneg
  rewrite [← detNumeratorOriginal] at detN
  rewrite [← gaussianNumeratorOriginal] at gaussianN
  rewrite [← gaussianDenominatorOriginal] at gaussianD
  have detValue := Field.div_nonneg_direct detN.1 detPositive.le
  have gaussianValue := Field.div_nonneg_direct gaussianN.1 gaussianPositive.le
  have gaussianSecant := Quotient.differenceBound_nonnegative gaussianNumerator gaussianDenominator gaussianLower
    gaussianPositive gaussianN.1 gaussianN.2 gaussianD.1 gaussianD.2
  have span := Arithmetic.add_le_add_direct root.widthX_nonneg root.widthY_nonneg
  have positivePart := Arithmetic.add_le_add_direct
    (Arithmetic.mul_nonneg_direct gaussianSecant
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct detValue (by decide : (0 : Rational) ≤ 1)) span))
    (Arithmetic.mul_nonneg_direct gaussianValue (Arithmetic.sq_nonneg_direct
      ((Quotient.differenceBound detNumerator detDenominator detLower + 1 + 1) / floor)))
  have total := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) positivePart
  have successor := Arithmetic.add_le_add_right_direct total 1
  exact (show (2 : Rational) = 2 * (0 + 1) by decide).trans_le
    (Arithmetic.mul_le_mul_of_nonneg_left_direct successor (by decide : (0 : Rational) ≤ 2))

/-- Original rational determinant tables derive both signed variations against the same retained physical sample.

The two supplied Horner objects keep their actual sparse coefficient-fold
readbacks. Genuine denominator floors and physical point membership derive
the secant bound; its rational successor pays a linear mesh allowance.
The two determinant readbacks refer to the actual numeric Values owners,
not an assumed variation or refinement conclusion.
-/
theorem determinant_variation_of_rational (root : Box) (determinant : RationalFunction 2)
    (numerator denominator : Horner)
    (numeratorOriginal : numerator = Sparse.Bounds.bounds determinant.numerator root.coordinateSqBound)
    (denominatorOriginal : denominator = Sparse.Bounds.bounds determinant.denominator root.coordinateSqBound)
    (lower : Rational) (positive : 0 < lower) (sample : Sample expressions) (point : Point Rational)
    (admitted : metric.Admitted point) (values : Values expressions point admitted)
    (within : sample.box.Refines root) (inside : sample.box.Contains ⟨point.x, point.y⟩)
    (firstFloor : lower ≤ determinant.denominator.eval (Point.environment point) ^ 2)
    (lastFloor : lower ≤ determinant.denominator.eval (Point.environment sample.point) ^ 2)
    (firstReading : determinant.eval (Point.environment point) = values.data.form.determinant)
    (lastReading : determinant.eval (Point.environment sample.point) = sample.values.data.form.determinant) :
    let variation := (Quotient.differenceBound numerator denominator lower + 1) * sample.span
    0 ≤ variation ∧ values.data.form.determinant - sample.values.data.form.determinant ≤ variation ∧
      sample.values.data.form.determinant - values.data.form.determinant ≤ variation := by
  have numeratorNonnegative := Sparse.Bounds.nonnegative determinant.numerator
    root.coordinateSqBound root.coordinateSqBound_nonneg
  have denominatorNonnegative := Sparse.Bounds.nonnegative determinant.denominator
    root.coordinateSqBound root.coordinateSqBound_nonneg
  rewrite [← numeratorOriginal] at numeratorNonnegative
  rewrite [← denominatorOriginal] at denominatorNonnegative
  let slope := Quotient.differenceBound numerator denominator lower
  have nonnegative : 0 ≤ slope := Quotient.differenceBound_nonnegative numerator denominator lower positive
    numeratorNonnegative.1 numeratorNonnegative.2 denominatorNonnegative.1 denominatorNonnegative.2
  have radiusNonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.add_le_add_direct nonnegative (by decide : (0 : Rational) ≤ 1)) sample.span_nonnegative
  have squared := (difference_bound root determinant numerator denominator numeratorOriginal denominatorOriginal
    lower positive sample point within inside firstFloor lastFloor).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (successor_square slope nonnegative)
        (Arithmetic.sq_nonneg_direct sample.span))
  rewrite [firstReading, lastReading] at squared
  have radiusSquare : (values.data.form.determinant - sample.values.data.form.determinant) ^ 2 ≤
      ((slope + 1) * sample.span) ^ 2 := squared.trans_eq (by ring1)
  refine ⟨radiusNonnegative, Arithmetic.le_of_sq_le_sq_direct radiusNonnegative radiusSquare, ?_⟩
  have reverse := Arithmetic.neg_le_of_sq_le_sq_direct radiusNonnegative radiusSquare
  exact Arithmetic.le_of_sub_nonneg_direct ((Arithmetic.sub_nonneg_direct reverse).trans_eq (by ring1))

/-- The same automatically budgeted bank pays the stored stage at every genuine point of its actual cell.

The original determinant numerator Horner table gives a whole-box ceiling.
The retained sample conditions pay that same allowance, so the actual tag
Values can use its original stage or any later stage without a supplied
bracket-error payment.
No numeric chain, bracket, cell or request is identified with another owner.
-/
theorem point_bracket_paid_of_rational (root : Box) (determinant : RationalFunction 2) (numerator : Horner)
    (numeratorOriginal : numerator = Sparse.Bounds.bounds determinant.numerator root.coordinateSqBound)
    (lower : Rational) (positive : 0 < lower) {factor : Rational} {nonnegative : 0 ≤ factor}
    (saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative)
      root (rationalAllowance numerator lower))
    (sample : Sample expressions) (member : sample ∈ saved.bank.samples)
    (point : Point Rational) (admitted : metric.Admitted point) (values : Values expressions point admitted)
    (inside : sample.box.Contains ⟨point.x, point.y⟩) (stage : Nat) (later : sample.stage ≤ stage)
    (rawFloor : lower ≤ determinant.denominator.eval (Point.environment point) ^ 2)
    (reading : determinant.eval (Point.environment point) = values.data.form.determinant) :
    (2 * values.data.form.determinant + 3) / ((stage + 1 : Nat) : Rational) ≤ sample.span := by
  have originalNumerator := Sparse.Bounds.nonnegative determinant.numerator
    root.coordinateSqBound root.coordinateSqBound_nonneg
  rewrite [← numeratorOriginal] at originalNumerator
  let upper := numerator.value / lower
  have upperNonnegative : 0 ≤ upper := Field.div_nonneg_direct originalNumerator.1 positive.le
  have upperSuccessor := (show (0 : Rational) = 0 + 0 by decide).trans_le
    (Arithmetic.add_le_add_direct upperNonnegative (by decide : (0 : Rational) ≤ 1))
  have square := (value_bound root determinant numerator numeratorOriginal lower positive point
    ((saved.conditions sample member).1.contains inside) rawFloor).trans
      (successor_square upper upperNonnegative)
  rewrite [reading] at square
  have determinantUpper := Arithmetic.le_of_sq_le_sq_direct upperSuccessor square
  have numeratorUpper : 2 * values.data.form.determinant + 3 ≤ rationalAllowance numerator lower := by
    change 2 * values.data.form.determinant + 3 ≤ 2 * (upper + 1) + 3
    exact Arithmetic.add_le_add_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct determinantUpper (by decide : (0 : Rational) ≤ 2)) 3
  have stored := (Field.divide_mono numeratorUpper
    (Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos sample.stage))).trans
      (saved.conditions sample member).2.2
  have numeratorNonnegative := Arithmetic.add_le_add_direct
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) values.data.positive.2.le)
    (by decide : (0 : Rational) ≤ 3)
  exact (Field.div_le_div_of_nonneg_left_direct numeratorNonnegative
    (Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos sample.stage))
    (Fraction.Cast.Order.natCast_le_direct (Nat.add_le_add_right later 1))).trans stored

/-- The same automatically budgeted bank pays each retained sample's genuine numerical bracket residual.

The original numerator Horner object and actual raw denominator floor bound
the stored numeric determinant. Its rational successor is exactly the
allowance used by the retained On conditions; no bracket-error or request
accuracy conclusion is supplied separately.
-/
theorem sample_bracket_paid_of_rational (root : Box) (determinant : RationalFunction 2) (numerator : Horner)
    (numeratorOriginal : numerator = Sparse.Bounds.bounds determinant.numerator root.coordinateSqBound)
    (lower : Rational) (positive : 0 < lower) {factor : Rational} {nonnegative : 0 ≤ factor}
    (saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative)
      root (rationalAllowance numerator lower))
    (sample : Sample expressions) (member : sample ∈ saved.bank.samples)
    (rawFloor : lower ≤ determinant.denominator.eval (Point.environment sample.point) ^ 2)
    (reading : determinant.eval (Point.environment sample.point) = sample.values.data.form.determinant) :
    (2 * sample.values.data.form.determinant + 3) / ((sample.stage + 1 : Nat) : Rational) ≤ sample.span := by
  exact point_bracket_paid_of_rational root determinant numerator numeratorOriginal lower positive saved sample member
    sample.point sample.admitted sample.values sample.point_contains sample.stage (Nat.le_refl _) rawFloor reading

/-- Original rational jet caches derive the signed density discrepancy throughout each actual retained physical cell.

The supplied positive density has a genuine upper-square residual paid by
the cell span. Original determinant and Gaussian Horner tables derive their
whole-cell variation and value bounds. The same bank conditions derive the
actual sample bracket payment; no uniform reading or integral discrepancy
is supplied. The result uses the original automatically computed radius
factor, retaining the actual sample, point, Values and bracket owners.
-/
theorem density_reading_sq_le_of_rational (root : Box) (determinant gaussian : RationalFunction 2)
    (detNumerator detDenominator gaussianNumerator gaussianDenominator : Horner)
    (detNumeratorOriginal : detNumerator = Sparse.Bounds.bounds determinant.numerator root.coordinateSqBound)
    (detDenominatorOriginal : detDenominator = Sparse.Bounds.bounds determinant.denominator root.coordinateSqBound)
    (gaussianNumeratorOriginal : gaussianNumerator = Sparse.Bounds.bounds gaussian.numerator root.coordinateSqBound)
    (gaussianDenominatorOriginal :
      gaussianDenominator = Sparse.Bounds.bounds gaussian.denominator root.coordinateSqBound)
    (detLower gaussianLower floor : Rational)
    (detPositive : 0 < detLower) (gaussianPositive : 0 < gaussianLower) (floorPositive : 0 < floor)
    (readbacks : ∀ (point : Point Rational) (admitted : metric.Admitted point)
      (values : Values expressions point admitted), root.Contains ⟨point.x, point.y⟩ →
      determinant.eval (Point.environment point) = values.data.form.determinant ∧
      gaussian.eval (Point.environment point) = values.curvature.gaussian)
    (denominatorFloors : ∀ point : Point Rational, root.Contains ⟨point.x, point.y⟩ →
      detLower ≤ determinant.denominator.eval (Point.environment point) ^ 2 ∧
      gaussianLower ≤ gaussian.denominator.eval (Point.environment point) ^ 2)
    (metricFloor : ∀ (point : Point Rational) (admitted : metric.Admitted point)
      (values : Values expressions point admitted), root.Contains ⟨point.x, point.y⟩ →
      floor ^ 2 ≤ values.data.form.determinant)
    {factor : Rational} {nonnegative : 0 ≤ factor}
    (saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative)
      root (rationalAllowance detNumerator detLower))
    (sample : Sample expressions) (member : sample ∈ saved.bank.samples)
    (point : Point Rational) (admitted : metric.Admitted point) (values : Values expressions point admitted)
    (inside : sample.box.Contains ⟨point.x, point.y⟩)
    (density : Rational) (densityPositive : 0 < density)
    (upper : values.data.form.determinant ≤ density ^ 2)
    (residualPaid : density ^ 2 - values.data.form.determinant ≤ sample.span) :
    (values.curvature.gaussian * density - sample.signed) ^ 2 ≤
      (rationalFactor root detNumerator detDenominator gaussianNumerator gaussianDenominator
        detLower gaussianLower floor / 2 - 1) * sample.span ^ 2 := by
  have within := (saved.conditions sample member).1
  have pointInside := within.contains inside
  have sampleInside := within.contains sample.point_contains
  have pointRead := readbacks point admitted values pointInside
  have sampleRead := readbacks sample.point sample.admitted sample.values sampleInside
  have pointFloors := denominatorFloors point pointInside
  have sampleFloors := denominatorFloors sample.point sampleInside
  let detValue := detNumerator.value / detLower
  let detSecant := Quotient.differenceBound detNumerator detDenominator detLower
  let gaussianValue := gaussianNumerator.value / gaussianLower
  let gaussianSecant := Quotient.differenceBound gaussianNumerator gaussianDenominator gaussianLower
  let rootSlope := (detSecant + 2) / floor
  have detN := Sparse.Bounds.nonnegative determinant.numerator root.coordinateSqBound root.coordinateSqBound_nonneg
  rewrite [← detNumeratorOriginal] at detN
  have detValueNonnegative : 0 ≤ detValue := Field.div_nonneg_direct detN.1 detPositive.le
  have detUpperNonnegative : 0 ≤ detValue + 1 :=
    Arithmetic.add_le_add_direct detValueNonnegative (by decide : (0 : Rational) ≤ 1)
  have detUpper : values.data.form.determinant ≤ detValue + 1 := by
    have square := (value_bound root determinant detNumerator detNumeratorOriginal detLower detPositive
      point pointInside pointFloors.1).trans (successor_square detValue detValueNonnegative)
    rewrite [pointRead.1] at square
    exact Arithmetic.le_of_sq_le_sq_direct detUpperNonnegative square
  have spanUpper : sample.span ≤ PreparedBoxPartitions.span root := by
    rewrite [sample.span_original]
    exact Arithmetic.add_le_add_direct (Box.widthX_le_of_refines within) (Box.widthY_le_of_refines within)
  have densityBound : density ^ 2 ≤ detValue + 1 + PreparedBoxPartitions.span root :=
    (show density ^ 2 = (density ^ 2 - values.data.form.determinant) + values.data.form.determinant by ring1).trans_le
      ((Arithmetic.add_le_add_direct (residualPaid.trans spanUpper) detUpper).trans_eq (by ring1))
  have variation := determinant_variation_of_rational root determinant detNumerator detDenominator
    detNumeratorOriginal detDenominatorOriginal detLower detPositive sample point admitted values within inside
    pointFloors.1 sampleFloors.1 pointRead.1 sampleRead.1
  have bracketPaid := sample_bracket_paid_of_rational root determinant detNumerator detNumeratorOriginal
    detLower detPositive saved sample member sampleFloors.1 sampleRead.1
  have radiusPaid (residual : Rational) (paid : residual ≤ sample.span) :
      (residual + (detSecant + 1) * sample.span) / floor ≤ rootSlope * sample.span := by
    exact (Field.divide_mono (Arithmetic.add_le_add_direct paid
      (Basic.le_refl ((detSecant + 1) * sample.span))) floorPositive).trans_eq (by
        dsimp only [rootSlope]
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1)
  have roots := Area.density_root_difference_sq_le sample values density floor
    ((detSecant + 1) * sample.span) (density ^ 2 - values.data.form.determinant) (rootSlope * sample.span)
    densityPositive floorPositive variation.1 (metricFloor point admitted values pointInside)
    (metricFloor sample.point sample.admitted sample.values sampleInside) upper (Basic.le_refl _)
    variation.2.1 variation.2.2 (radiusPaid _ residualPaid) (radiusPaid _ bracketPaid)
  have gaussianSquare := difference_bound root gaussian gaussianNumerator gaussianDenominator
    gaussianNumeratorOriginal gaussianDenominatorOriginal gaussianLower gaussianPositive sample point
    within inside pointFloors.2 sampleFloors.2
  rewrite [pointRead.2, sampleRead.2] at gaussianSquare
  have gaussianBound := value_bound root gaussian gaussianNumerator gaussianNumeratorOriginal
    gaussianLower gaussianPositive sample.point sampleInside sampleFloors.2
  rewrite [sampleRead.2] at gaussianBound
  have gaussianN := Sparse.Bounds.nonnegative gaussian.numerator root.coordinateSqBound root.coordinateSqBound_nonneg
  have gaussianD := Sparse.Bounds.nonnegative gaussian.denominator root.coordinateSqBound root.coordinateSqBound_nonneg
  rewrite [← gaussianNumeratorOriginal] at gaussianN
  rewrite [← gaussianDenominatorOriginal] at gaussianD
  have secantNonnegative : 0 ≤ gaussianSecant := Quotient.differenceBound_nonnegative _ _ _ gaussianPositive
    gaussianN.1 gaussianN.2 gaussianD.1 gaussianD.2
  have reading := Area.density_reading_difference_sq_le sample values density
    (gaussianSecant * sample.span ^ 2) ((rootSlope * sample.span) ^ 2)
    (detValue + 1 + PreparedBoxPartitions.span root) gaussianValue
    (Arithmetic.mul_nonneg_direct secantNonnegative (Arithmetic.sq_nonneg_direct _))
    gaussianSquare roots densityBound gaussianBound
  apply reading.trans_eq
  dsimp only [rationalFactor, detValue, detSecant, gaussianSecant, gaussianValue, rootSlope]
  have divideTwo (value : Rational) : (2 * value) / 2 = value := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = value * (2 * (2 : Rational)⁻¹) := by ring1
      _ = value := by
        rewrite [Fraction.Field.mul_inv_cancel _ (by decide : (2 : Rational) ≠ 0)]
        ring1
  have addTwo (value : Rational) : value + 1 + 1 = value + 2 := by ring1
  rewrite [divideTwo, addTwo]
  ring1

/-- Genuine coefficient bounds and the actual bracket payment bound the same retained signed sample square.

The supplied original numerator Horner tables and denominator floors bound
the actual determinant and Gaussian readings at the saved sample point.
Its original bank conditions pay its own bracket residual; true box
containment bounds the span. No signed-reading bound or integral relation is
assumed, and no point, Values chain, bracket or observation is reconstructed.
-/
theorem signed_sq_le_of_rational (root : Box) (determinant gaussian : RationalFunction 2)
    (detNumerator gaussianNumerator : Horner)
    (detNumeratorOriginal : detNumerator = Sparse.Bounds.bounds determinant.numerator root.coordinateSqBound)
    (gaussianNumeratorOriginal : gaussianNumerator = Sparse.Bounds.bounds gaussian.numerator root.coordinateSqBound)
    (detLower gaussianLower : Rational) (detPositive : 0 < detLower) (gaussianPositive : 0 < gaussianLower)
    {factor : Rational} {nonnegative : 0 ≤ factor}
    (saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative)
      root (rationalAllowance detNumerator detLower))
    (sample : Sample expressions) (member : sample ∈ saved.bank.samples)
    (detFloor : detLower ≤ determinant.denominator.eval (Point.environment sample.point) ^ 2)
    (gaussianFloor : gaussianLower ≤ gaussian.denominator.eval (Point.environment sample.point) ^ 2)
    (detReading : determinant.eval (Point.environment sample.point) = sample.values.data.form.determinant)
    (gaussianReading : gaussian.eval (Point.environment sample.point) = sample.values.curvature.gaussian) :
    sample.signed ^ 2 ≤ (gaussianNumerator.value / gaussianLower) *
      (detNumerator.value / detLower + 1 + PreparedBoxPartitions.span root) := by
  have within := (saved.conditions sample member).1
  have inside := within.contains sample.point_contains
  have detN := Sparse.Bounds.nonnegative determinant.numerator root.coordinateSqBound root.coordinateSqBound_nonneg
  have gaussianN := Sparse.Bounds.nonnegative gaussian.numerator root.coordinateSqBound root.coordinateSqBound_nonneg
  rewrite [← detNumeratorOriginal] at detN
  rewrite [← gaussianNumeratorOriginal] at gaussianN
  have detNonnegative := Field.div_nonneg_direct detN.1 detPositive.le
  have gaussianNonnegative := Field.div_nonneg_direct gaussianN.1 gaussianPositive.le
  have determinantSquare := (value_bound root determinant detNumerator detNumeratorOriginal detLower detPositive
    sample.point inside detFloor).trans (successor_square (detNumerator.value / detLower) detNonnegative)
  rewrite [detReading] at determinantSquare
  have detUpper := Arithmetic.le_of_sq_le_sq_direct
    (Arithmetic.add_le_add_direct detNonnegative (by decide : (0 : Rational) ≤ 1)) determinantSquare
  have spanUpper : sample.span ≤ PreparedBoxPartitions.span root := by
    rewrite [sample.span_original]
    exact Arithmetic.add_le_add_direct (Box.widthX_le_of_refines within) (Box.widthY_le_of_refines within)
  have bracketPaid := sample_bracket_paid_of_rational root determinant detNumerator detNumeratorOriginal
    detLower detPositive saved sample member detFloor detReading
  have residual := sample.bracket.square_residual.2.trans bracketPaid
  have rootUpper : sample.bracket.upper ^ 2 ≤ detNumerator.value / detLower + 1 +
      PreparedBoxPartitions.span root :=
    (show sample.bracket.upper ^ 2 =
      (sample.bracket.upper ^ 2 - sample.values.data.form.determinant) + sample.values.data.form.determinant
      by ring1).trans_le ((Arithmetic.add_le_add_direct (residual.trans spanUpper) detUpper).trans_eq (by ring1))
  have gaussianSquare := value_bound root gaussian gaussianNumerator gaussianNumeratorOriginal
    gaussianLower gaussianPositive sample.point inside gaussianFloor
  rewrite [gaussianReading] at gaussianSquare
  have product := (Arithmetic.mul_le_mul_of_nonneg_right_direct gaussianSquare
    (Arithmetic.sq_nonneg_direct sample.bracket.upper)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct rootUpper gaussianNonnegative)
  exact (show sample.signed ^ 2 = sample.values.curvature.gaussian ^ 2 * sample.bracket.upper ^ 2 by
    rewrite [sample.signed_original]
    dsimp only [Area.reading]
    ring1).trans_le product

end Purelib.Geometry.Plane.Metric.Curvature.Values.Area.Bank.On
