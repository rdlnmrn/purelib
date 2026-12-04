module

public import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.RationalFunctions.Ascending.Rational.Bounds.Secant
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring
import Purelib.Data.List.Membership
import Purelib.Data.List.Map
import Purelib.Data.List.Fold
public import Purelib.Data.Rat.Geometric.Depth
public import Purelib.Geometry.Rational.Box.Content
public import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Data.Rat.Interval.Bounds
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Ascending.Rational.Dense
import Purelib.Polynomial.Multivariate.Rational.Integral
public import Purelib.Data.Rat.Interval.Bisection

/-!
# Original mapped-side coordinate attempts

Each image composition retains its original coordinate restrictions and image
curve. Finite secant preparation uses those same restrictions and preserves
both successful certificates and unresolved endpoint margins.
-/

public section

namespace Purelib.Geometry.Rational.Box.Boundary.Curve

open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Geometry.Rational.Box.Square.Centered
open Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic (Certificate)
open Purelib.Polynomial.Dense.Rational.Sign.Interval
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

variable {curve : RationalCurve} {start stop : Rational}
  {prepared : Prepared curve start stop} {outer : RationalMap}

/-- The two finite secant attempts on the original image coordinate restrictions.

Both attempts retain their original quotient tables and classifier outcomes.
An unresolved classification is a finite failed margin, not a pole claim.
-/
@[expose] def Attempts (image : prepared.Composition outer) (interval : Bounds) : Type :=
  RationalPolynomial.SecantAttempt image.target.first interval ×
    RationalPolynomial.SecantAttempt image.target.second interval

/-- Prepare the original image's two coordinate secants on the supplied interval. -/
@[expose] def prepare (image : prepared.Composition outer) (interval : Bounds) : Attempts image interval :=
  (RationalPolynomial.prepareSecant image.target.first interval,
    RationalPolynomial.prepareSecant image.target.second interval)

/-- Attempt both original coordinate secants on every ordered dyadic part.

Each entry retains its exact interval and both original classifier outcomes;
no global success is inferred from this bounded list.
-/
@[expose] def prepareParts (image : prepared.Composition outer) (interval : Bounds) (depth : Nat) :
    List ((part : Bounds) × Attempts image part) :=
  (parts depth interval).map fun part => ⟨part, prepare image part⟩

/-- Every point of the original interval lies in one of its ordered dyadic parts. -/
theorem parts_cover (depth : Nat) (interval : Bounds) {time : Rational} (inside : interval.Contains time) :
    ∃ part ∈ parts depth interval, part.Contains time := by
  induction depth generalizing interval with
  | zero => exact ⟨interval, List.Mem.head [], inside⟩
  | succ depth inductionHypothesis =>
      rcases inside_half inside with left | right
      · obtain ⟨part, member, contains⟩ := inductionHypothesis (leftHalf interval) left
        exact ⟨part, by rw [parts_split]; exact Membership.mem_append.mpr (Or.inl member), contains⟩
      · obtain ⟨part, member, contains⟩ := inductionHypothesis (rightHalf interval) right
        exact ⟨part, by rw [parts_split]; exact Membership.mem_append.mpr (Or.inr member), contains⟩

/-- A positive original denominator floor bounds the same quotient's coordinate displacement.

The bound consumes the attempt's original coefficient and quotient caches.
Both points remain in the original interval and the floor and domain are
proved for the same retained expression.
-/
private theorem displacement (expression : RationalPolynomial) (interval : Bounds)
    (attempt : RationalPolynomial.SecantAttempt expression interval)
    (floor : Rational) (positive : 0 < floor)
    (lower : ∀ time, interval.Contains time → floor ≤ attempt.denominator.val.eval time ^ 2)
    (defined : ∀ point, interval.Contains point →
      attempt.original.val.Defined (Cast.Path.ofCoordinate point))
    {x y : Rational} (xInside : interval.Contains x) (yInside : interval.Contains y) :
    ((attempt.original.val.eval (Cast.Path.ofCoordinate x)).re -
      (attempt.original.val.eval (Cast.Path.ofCoordinate y)).re) ^ 2 ≤
      Quotient.differenceBound
        attempt.values.numeratorBounds attempt.values.denominatorBounds floor * (x - y) ^ 2 := by
  exact RationalPolynomial.dense_displacement_sq_le attempt.original.val attempt.numerator.val
    attempt.denominator.val attempt.numerator.property attempt.denominator.property
    attempt.numeratorDerivative.val attempt.denominatorDerivative.val interval attempt.values
    floor positive lower defined xInside yInside

/-- The scalar attempts read the actual retained image curve at the same parameter. -/
private theorem coordinate_readback (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval) (time : Rational)
    (defined : image.target.curve.denominatorAt time ≠ 0) :
    (image.target.curve.point time).re =
        (attempts.1.original.val.eval (Cast.Path.ofCoordinate time)).re ∧
      (image.target.curve.point time).im =
        (attempts.2.original.val.eval (Cast.Path.ofCoordinate time)).re := by
  have mapDefined := (image.target.defined_iff time).mp defined
  have domains := image.target.restrictions_defined time mapDefined
  have firstDefined : attempts.1.original.val.Defined (Cast.Path.ofCoordinate time) := by
    rewrite [attempts.1.original.property]
    exact domains.1
  have secondDefined : attempts.2.original.val.Defined (Cast.Path.ofCoordinate time) := by
    rewrite [attempts.2.original.property]
    exact domains.2
  have first := RationalPolynomial.dense_eval attempts.1.original.val attempts.1.numerator.val
    attempts.1.denominator.val attempts.1.numerator.property attempts.1.denominator.property time firstDefined
  have second := RationalPolynomial.dense_eval attempts.2.original.val attempts.2.numerator.val
    attempts.2.denominator.val attempts.2.numerator.property attempts.2.denominator.property time secondDefined
  have position := image.target.point_restrictions time mapDefined
  have firstValue := (congrArg (fun expression : RationalPolynomial =>
    expression.eval (Cast.Path.ofCoordinate time)) attempts.1.original.property).symm
  have secondValue := (congrArg (fun expression : RationalPolynomial =>
    expression.eval (Cast.Path.ofCoordinate time)) attempts.2.original.property).symm
  rewrite [firstValue, secondValue] at position
  constructor <;> rewrite [position, first, second] <;>
    simp only [Purelib.Data.Gaussian.Basic.add_re, Purelib.Data.Gaussian.Basic.add_im,
      Purelib.Data.Gaussian.Basic.mul_re, Purelib.Data.Gaussian.Basic.mul_im] <;> ring1

/-- A dense restriction reads its original bivariate denominator at the same line point. -/
private theorem horizontal_denominator_readback
    (expression : Purelib.RationalFunctions.Multivariate.RationalFunction 2) (time : Rational) :
    (Purelib.Polynomial.Ascending.Rational.Dense.toDense (expression.horizontal 0).denominator).eval time =
      expression.denominator.eval (Point.environment (⟨time, 0⟩ :
        Point Rational)) := by
  rewrite [Purelib.Polynomial.Ascending.Rational.Dense.eval]
  have reading := Purelib.Polynomial.Multivariate.Sparse.horizontal_eval 0 time expression.denominator
  have scalar := Purelib.Polynomial.Ascending.Rational.GaussianEvaluation.eval_scalar time
    (Purelib.Polynomial.Multivariate.Sparse.horizontal 0 expression.denominator)
  change Purelib.Polynomial.Ascending.Rational.GaussianEvaluation.eval _ ⟨time, 0⟩ = ⟨_, 0⟩ at scalar
  exact congrArg (fun value : Basic.Canonical => value.re) (scalar.symm.trans reading)

/-- Both original attempts read the actual retained composition's coordinate denominators.

The equalities use the same horizontal restrictions and dense conversions
stored in the attempts; no replacement polynomial or quotient is introduced.
-/
theorem attempt_denominators_readback (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval) (time : Rational) :
    attempts.1.denominator.val.eval time =
        image.actual.1.x.denominator.eval (Point.environment
          (⟨time, 0⟩ : Point Rational)) ∧
      attempts.2.denominator.val.eval time =
        image.actual.1.y.denominator.eval (Point.environment
          (⟨time, 0⟩ : Point Rational)) := by
  constructor
  · rewrite [attempts.1.denominator.property, attempts.1.original.property, image.target.first_eq]
    exact horizontal_denominator_readback image.actual.1.x time
  · rewrite [attempts.2.denominator.property, attempts.2.original.property, image.target.second_eq]
    exact horizontal_denominator_readback image.actual.1.y time

/-- Original source and chart unit floors give unit floors for both actual dense attempt denominators.

The source floor concerns the original curve denominator quadrance. The chart
floors concern its actual prepared point. The retained composition and dense
restriction identities transport these bounds without replacing either table.
-/
theorem attempt_denominators_unit (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval)
    (sourceDefined : ∀ time, interval.Contains time → curve.denominatorAt time ≠ 0)
    (sourceFloor : ∀ time, interval.Contains time → 1 ≤ (curve.denominatorAt time).normSq)
    (outerFloor : ∀ time, interval.Contains time → ∀ axis : Fin 2,
      1 ≤ (Point.environment outer axis).denominator.eval
        (Point.environment (prepared.chartPoint time)))
    (time : Rational) (inside : interval.Contains time) :
    1 ≤ attempts.1.denominator.val.eval time ^ 2 ∧ 1 ≤ attempts.2.denominator.val.eval time ^ 2 := by
  let point : Point Rational := ⟨time, 0⟩
  let coordinates := image.coordinates.val
  have sourceLower (axis : Fin 2) :
      1 ≤ (Point.environment coordinates axis).denominator.eval
        (Point.environment point) := by
    dsimp only [coordinates]
    rewrite [image.coordinates.property, prepared.rationalMap_denominator]
    exact sourceFloor time inside
  have originalPoint := image.source_position time (sourceDefined time inside)
  have outerLower (axis : Fin 2) :
      1 ≤ (Point.environment outer axis).denominator.eval
        (fun index => (Point.environment coordinates index).eval
          (Point.environment point)) := by
    have same := (Point.environment outer axis).denominator.eval_congr
      (Point.environment (prepared.chartPoint time))
      (fun index => (Point.environment coordinates index).eval
        (Point.environment point)) (fun index => by
          rewrite [← coordinates.coordinate_eval point index, originalPoint]
          rfl)
    exact (outerFloor time inside axis).trans_eq same
  have first := (outerLower 0).trans (image.actual.2.first.denominator_lower
    (Point.environment point) sourceLower
    ((by decide : (0 : Rational) ≤ 1).trans (outerLower 0)))
  have second := (outerLower 1).trans (image.actual.2.second.denominator_lower
    (Point.environment point) sourceLower
    ((by decide : (0 : Rational) ≤ 1).trans (outerLower 1)))
  have reading := attempt_denominators_readback image interval attempts time
  constructor
  · rewrite [reading.1]
    exact (by decide : (1 : Rational) = 1 ^ 2).trans_le
      (Arithmetic.pow_le_pow_direct (by decide) first 2)
  · rewrite [reading.2]
    exact (by decide : (1 : Rational) = 1 ^ 2).trans_le
      (Arithmetic.pow_le_pow_direct (by decide) second 2)

/-- Genuine denominator floors bound both coordinates of the same retained image curve.

The floors concern the actual dense denominator tables of the supplied
attempts. Their original quotient banks and image curve remain unchanged;
no endpoint classifier success is inferred from these independent bounds.
-/
theorem image_displacement_ofFloor (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval)
    (firstFloor secondFloor : Rational) (firstPositive : 0 < firstFloor) (secondPositive : 0 < secondFloor)
    (firstLower : ∀ time, interval.Contains time → firstFloor ≤ attempts.1.denominator.val.eval time ^ 2)
    (secondLower : ∀ time, interval.Contains time → secondFloor ≤ attempts.2.denominator.val.eval time ^ 2)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    {x y : Rational} (xInside : interval.Contains x) (yInside : interval.Contains y) :
    ((image.target.curve.point x).re - (image.target.curve.point y).re) ^ 2 ≤
        Quotient.differenceBound
          attempts.1.values.numeratorBounds attempts.1.values.denominatorBounds firstFloor * (x - y) ^ 2 ∧
      ((image.target.curve.point x).im - (image.target.curve.point y).im) ^ 2 ≤
        Quotient.differenceBound
          attempts.2.values.numeratorBounds attempts.2.values.denominatorBounds secondFloor * (x - y) ^ 2 := by
  have domains (time : Rational) (inside : interval.Contains time) :=
    image.target.restrictions_defined time ((image.target.defined_iff time).mp (defined time inside))
  have firstDefined : ∀ time, interval.Contains time →
      attempts.1.original.val.Defined (Cast.Path.ofCoordinate time) := by
    intro time inside
    rewrite [attempts.1.original.property]
    exact (domains time inside).1
  have secondDefined : ∀ time, interval.Contains time →
      attempts.2.original.val.Defined (Cast.Path.ofCoordinate time) := by
    intro time inside
    rewrite [attempts.2.original.property]
    exact (domains time inside).2
  have firstBound := displacement image.target.first interval attempts.1 firstFloor firstPositive firstLower
    firstDefined xInside yInside
  have secondBound := displacement image.target.second interval attempts.2 secondFloor secondPositive secondLower
    secondDefined xInside yInside
  have xReading := coordinate_readback image interval attempts x (defined x xInside)
  have yReading := coordinate_readback image interval attempts y (defined y yInside)
  have firstSquare := congrArg₂ (fun a b : Rational => (a - b) ^ 2) xReading.1 yReading.1
  have secondSquare := congrArg₂ (fun a b : Rational => (a - b) ^ 2) xReading.2 yReading.2
  constructor
  · exact Eq.mpr (congrArg (fun value => value ≤ _) firstSquare) firstBound
  · exact Eq.mpr (congrArg (fun value => value ≤ _) secondSquare) secondBound

/-- Successful original coordinate classifiers bound both coordinates of the same retained image curve. -/
theorem image_displacement (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval)
    (first : Certificate attempts.1.denominator.val interval)
    (second : Certificate attempts.2.denominator.val interval)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    {x y : Rational} (xInside : interval.Contains x) (yInside : interval.Contains y) :
    ((image.target.curve.point x).re - (image.target.curve.point y).re) ^ 2 ≤
        Quotient.differenceBound
          attempts.1.values.numeratorBounds attempts.1.values.denominatorBounds first.squaredFloor * (x - y) ^ 2 ∧
      ((image.target.curve.point x).im - (image.target.curve.point y).im) ^ 2 ≤
        Quotient.differenceBound
          attempts.2.values.numeratorBounds attempts.2.values.denominatorBounds second.squaredFloor * (x - y) ^ 2 :=
  image_displacement_ofFloor image interval attempts first.squaredFloor second.squaredFloor
    first.squaredFloor_pos second.squaredFloor_pos (fun _ inside => first.squaredFloor_le_eval_sq inside)
    (fun _ inside => second.squaredFloor_le_eval_sq inside) defined xInside yInside

/-- The squared coordinate-displacement coefficient paid by one retained certificate. -/
def coefficient {expression : RationalPolynomial} {interval : Bounds}
    (attempt : RationalPolynomial.SecantAttempt expression interval)
    (certificate : Certificate attempt.denominator.val interval) : Rational :=
  Quotient.differenceBound attempt.values.numeratorBounds attempt.values.denominatorBounds certificate.squaredFloor

/-- A positive denominator floor gives a nonnegative original quotient displacement coefficient. -/
private theorem differenceBound_nonneg {expression : RationalPolynomial} {interval : Bounds}
    (attempt : RationalPolynomial.SecantAttempt expression interval) (floor : Rational) (positive : 0 < floor) :
    0 ≤ Quotient.differenceBound attempt.values.numeratorBounds attempt.values.denominatorBounds floor := by
  apply Quotient.differenceBound_nonnegative _ _ _ positive
  · rewrite [attempt.values.numeratorBounds_original]
    exact (Lipschitz.denseHornerSqBounds_nonneg attempt.numerator.val interval).1
  · rewrite [attempt.values.numeratorBounds_original]
    exact (Lipschitz.denseHornerSqBounds_nonneg attempt.numerator.val interval).2
  · rewrite [attempt.values.denominatorBounds_original]
    exact (Lipschitz.denseHornerSqBounds_nonneg attempt.denominator.val interval).1
  · rewrite [attempt.values.denominatorBounds_original]
    exact (Lipschitz.denseHornerSqBounds_nonneg attempt.denominator.val interval).2

/-- An original certified quotient has a nonnegative squared-displacement coefficient. -/
theorem coefficient_nonneg {expression : RationalPolynomial} {interval : Bounds}
    (attempt : RationalPolynomial.SecantAttempt expression interval)
    (certificate : Certificate attempt.denominator.val interval) : 0 ≤ coefficient attempt certificate :=
  differenceBound_nonneg attempt certificate.squaredFloor certificate.squaredFloor_pos

/-- The nonnegative radius factor computed from two nonnegative coordinate bounds. -/
private theorem radius_nonneg (first second : Rational) (firstNonnegative : 0 ≤ first)
    (secondNonnegative : 0 ≤ second) : 0 ≤ 1 + (first + second) :=
  Arithmetic.add_le_add_direct (by decide : (0 : Rational) ≤ 1)
    (Arithmetic.add_le_add_direct firstNonnegative secondNonnegative)

/-- Two coordinate displacement bounds cover the actual curve by its centered box. -/
private theorem centered_of_displacement (point : Rational → Basic.Canonical) (interval part : Bounds)
    (refines : part.Refines interval) (first second : Rational) (firstNonnegative : 0 ≤ first)
    (secondNonnegative : 0 ≤ second)
    (bound : ∀ {x y}, interval.Contains x → interval.Contains y →
      ((point x).re - (point y).re) ^ 2 ≤ first * (x - y) ^ 2 ∧
        ((point x).im - (point y).im) ^ 2 ≤ second * (x - y) ^ 2)
    {time : Rational} (inside : part.Contains time) :
    (BoxTransport.centeredBox (point part.lower) ((1 + (first + second)) * part.width)
      (Arithmetic.mul_nonneg_direct (radius_nonneg first second firstNonnegative secondNonnegative)
        part.width_nonneg)).Contains (point time) := by
  let total := first + second
  have totalNonnegative : 0 ≤ total := Arithmetic.add_le_add_direct firstNonnegative secondNonnegative
  have factorSquare : total ≤ (1 + (first + second)) ^ 2 := by
    have extra : 0 ≤ total ^ 2 + total + 1 := by
      have pair := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct total) totalNonnegative
      exact Arithmetic.add_le_add_direct pair (by decide : (0 : Rational) ≤ 1)
    apply Arithmetic.le_of_sub_nonneg_direct
    have identity : (1 + (first + second)) ^ 2 - total = total ^ 2 + total + 1 := by
      dsimp only [total]
      ring1
    exact identity.symm ▸ extra
  have rootInside : interval.Contains time := ⟨refines.1.trans inside.1, inside.2.trans refines.2⟩
  have rootAnchor : interval.Contains part.lower := ⟨refines.1, part.valid.trans refines.2⟩
  have coordinate := bound rootInside rootAnchor
  have widthBound := Purelib.Data.Rat.Interval.parameter_sub_sq_le_width_sq part inside
    (show part.Contains part.lower from ⟨le_rfl, part.valid⟩)
  have estimate : Purelib.Data.Gaussian.Norm.Basic.normSq (point time - point part.lower) ≤
      ((1 + (first + second)) * part.width) ^ 2 := by
    calc
      _ = ((point time).re - (point part.lower).re) ^ 2 +
          ((point time).im - (point part.lower).im) ^ 2 := by
        dsimp only [Purelib.Data.Gaussian.Norm.Basic.normSq, Basic.sub_re, Basic.sub_im]
      _ ≤ total * (time - part.lower) ^ 2 := by
        have sum := Arithmetic.add_le_add_direct coordinate.1 coordinate.2
        exact sum.trans_eq (by dsimp only [total]; ring1)
      _ ≤ total * part.width ^ 2 := Arithmetic.mul_le_mul_of_nonneg_left_direct widthBound totalNonnegative
      _ ≤ (1 + (first + second)) ^ 2 * part.width ^ 2 :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct factorSquare (Arithmetic.sq_nonneg_direct part.width)
      _ = _ := by ring1
  exact centeredBox_contains_of_normSq_sub_le
    (Arithmetic.mul_nonneg_direct (radius_nonneg first second firstNonnegative secondNonnegative)
      part.width_nonneg) estimate

/-- The rational box radius factor derived from the two retained original coordinate bounds. -/
def radiusFactor (image : prepared.Composition outer) (interval : Bounds) (attempts : Attempts image interval)
    (first : Certificate attempts.1.denominator.val interval)
    (second : Certificate attempts.2.denominator.val interval) : Rational :=
  1 + (coefficient attempts.1 first + coefficient attempts.2 second)

/-- The two certified coordinate factors make the constructed radius factor nonnegative. -/
theorem radiusFactor_nonneg (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval) (first : Certificate attempts.1.denominator.val interval)
    (second : Certificate attempts.2.denominator.val interval) :
    0 ≤ radiusFactor image interval attempts first second :=
  Arithmetic.add_le_add_direct (by decide : (0 : Rational) ≤ 1)
    (show 0 ≤ coefficient attempts.1 first + coefficient attempts.2 second from by
      have total := Arithmetic.add_le_add_direct (coefficient_nonneg attempts.1 first)
        (coefficient_nonneg attempts.2 second)
      exact total)

/-- The actual side point at a part's lower endpoint centers a finite rational image box.

Its half-width is the part width times the factor computed from both retained
original quotient certificates. The same coarse certificates may be reused
for every refining part.
-/
@[expose] def imageBox (image : prepared.Composition outer) (interval : Bounds) (attempts : Attempts image interval)
    (first : Certificate attempts.1.denominator.val interval)
    (second : Certificate attempts.2.denominator.val interval) (part : Bounds) : Box :=
  BoxTransport.centeredBox (image.target.curve.point part.lower) (radiusFactor image interval attempts first second *
    part.width) (Arithmetic.mul_nonneg_direct (radiusFactor_nonneg image interval attempts first second)
      part.width_nonneg)

/-- The image box covers every original image point over the refining part.

The same coarse certificates pay both coordinate secants. The part's
endpoints and all its points remain in the original certified interval;
the box is centered at its actual lower-endpoint image.
-/
theorem imageBox_contains (image : prepared.Composition outer) (interval : Bounds) (attempts : Attempts image interval)
    (first : Certificate attempts.1.denominator.val interval)
    (second : Certificate attempts.2.denominator.val interval) (part : Bounds) (refines : part.Refines interval)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    {time : Rational} (inside : part.Contains time) :
    (imageBox image interval attempts first second part).Contains (image.target.curve.point time) := by
  exact centered_of_displacement image.target.curve.point interval part refines
    (coefficient attempts.1 first) (coefficient attempts.2 second)
    (coefficient_nonneg attempts.1 first) (coefficient_nonneg attempts.2 second)
    (fun xInside yInside => image_displacement image interval attempts first second defined xInside yInside) inside

/-- The exact content of one image box uses the retained radius factor and part width. -/
theorem imageBox_content (image : prepared.Composition outer) (interval : Bounds) (attempts : Attempts image interval)
    (first : Certificate attempts.1.denominator.val interval)
    (second : Certificate attempts.2.denominator.val interval) (part : Bounds) :
    Content.boxContent (imageBox image interval attempts first second part) =
      4 * (radiusFactor image interval attempts first second) ^ 2 * part.width ^ 2 := by
  dsimp only [Content.boxContent, Box.widthX, Box.widthY, imageBox, BoxTransport.centeredBox]
  ring1

/-- Construct the ordered image boxes around the same dyadic parts and original image points. -/
@[expose] def imageBoxes (image : prepared.Composition outer) (interval : Bounds) (attempts : Attempts image interval)
    (first : Certificate attempts.1.denominator.val interval)
    (second : Certificate attempts.2.denominator.val interval) (depth : Nat) : List Box :=
  (parts depth interval).map (imageBox image interval attempts first second)

/-- The constructed ordered boxes cover the original image throughout the certified interval.

The dyadic parts cover the same parameter interval. Each selected part
refines that interval, and its box uses the same two retained certificates.
-/
theorem imageBoxes_cover (image : prepared.Composition outer) (interval : Bounds) (attempts : Attempts image interval)
    (first : Certificate attempts.1.denominator.val interval)
    (second : Certificate attempts.2.denominator.val interval) (depth : Nat)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    {time : Rational} (inside : interval.Contains time) :
    ∃ box ∈ imageBoxes image interval attempts first second depth, box.Contains (image.target.curve.point time) := by
  obtain ⟨part, member, partInside⟩ := parts_cover depth interval inside
  have low := parts_subset depth interval member (show part.Contains part.lower from ⟨le_rfl, part.valid⟩)
  have high := parts_subset depth interval member (show part.Contains part.upper from ⟨part.valid, le_rfl⟩)
  have refines : part.Refines interval := ⟨low.1, high.2⟩
  exact ⟨imageBox image interval attempts first second part,
    Purelib.Data.List.Map.mem_map_of_mem member,
    imageBox_contains image interval attempts first second part refines defined partInside⟩

/-- The ordered finite sum of dyadic squared-width weights has the exact half-power factor. -/
private theorem partWeightSum (weight : Bounds → Rational) (factor : Rational)
    (weightEq : ∀ part, weight part = factor * part.width ^ 2) :
    ∀ (depth : Nat) (interval : Bounds), ((parts depth interval).map weight).sum =
      (1 / 2 : Rational) ^ depth * (factor * interval.width ^ 2)
  | 0, interval => by
      change weight interval + 0 = (1 / 2 : Rational) ^ 0 * (factor * interval.width ^ 2)
      rewrite [weightEq, pow_zero]
      ring1
  | depth + 1, interval => by
      rewrite [parts_split, Purelib.Data.List.Map.map_append,
        Purelib.Data.List.Fold.sum_append Fraction.zero_add Fraction.add_assoc,
        partWeightSum weight factor weightEq depth (leftHalf interval),
        partWeightSum weight factor weightEq depth (rightHalf interval), leftHalf_width, rightHalf_width, pow_succ]
      have halfSquare : (1 / 2 : Rational) ^ 2 + (1 / 2 : Rational) ^ 2 = 1 / 2 := by decide +kernel
      have half : ∀ value : Rational, value / 2 = value * (1 / 2) := by
        intro value
        rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.one_mul]
        rfl
      rewrite [half interval.width]
      calc
        _ = (1 / 2 : Rational) ^ depth *
            ((factor * interval.width ^ 2) * ((1 / 2 : Rational) ^ 2 + (1 / 2 : Rational) ^ 2)) := by ring1
        _ = _ := by rewrite [halfSquare]; ring1

/-- The radius factor paid by the original quotient banks and two positive denominator floors. -/
def floorRadiusFactor (image : prepared.Composition outer) (interval : Bounds) (attempts : Attempts image interval)
    (firstFloor secondFloor : Rational) : Rational :=
  1 + (Quotient.differenceBound attempts.1.values.numeratorBounds attempts.1.values.denominatorBounds firstFloor +
    Quotient.differenceBound attempts.2.values.numeratorBounds attempts.2.values.denominatorBounds secondFloor)

/-- Both original quotient coefficients make the floor-based radius nonnegative. -/
theorem floorRadiusFactor_nonneg (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval) (firstFloor secondFloor : Rational)
    (firstPositive : 0 < firstFloor) (secondPositive : 0 < secondFloor) :
    0 ≤ floorRadiusFactor image interval attempts firstFloor secondFloor :=
  radius_nonneg _ _ (differenceBound_nonneg attempts.1 firstFloor firstPositive)
    (differenceBound_nonneg attempts.2 secondFloor secondPositive)

/-- Center a floor-paid box at the actual image of the part's original lower endpoint. -/
@[expose] def floorImageBox (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval)
    (firstFloor secondFloor : Rational) (firstPositive : 0 < firstFloor) (secondPositive : 0 < secondFloor)
    (part : Bounds) : Box :=
  BoxTransport.centeredBox (image.target.curve.point part.lower)
    (floorRadiusFactor image interval attempts firstFloor secondFloor * part.width)
    (Arithmetic.mul_nonneg_direct
      (floorRadiusFactor_nonneg image interval attempts firstFloor secondFloor firstPositive secondPositive)
      part.width_nonneg)

/-- Genuine floors for both original denominators cover every image point over the refining part. -/
theorem floorImageBox_contains (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval) (firstFloor secondFloor : Rational)
    (firstPositive : 0 < firstFloor) (secondPositive : 0 < secondFloor)
    (firstLower : ∀ time, interval.Contains time → firstFloor ≤ attempts.1.denominator.val.eval time ^ 2)
    (secondLower : ∀ time, interval.Contains time → secondFloor ≤ attempts.2.denominator.val.eval time ^ 2)
    (part : Bounds) (refines : part.Refines interval)
    (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    {time : Rational} (inside : part.Contains time) :
    (floorImageBox image interval attempts firstFloor secondFloor firstPositive secondPositive part).Contains
      (image.target.curve.point time) := by
  exact centered_of_displacement image.target.curve.point interval part refines
    (Quotient.differenceBound attempts.1.values.numeratorBounds attempts.1.values.denominatorBounds firstFloor)
    (Quotient.differenceBound attempts.2.values.numeratorBounds attempts.2.values.denominatorBounds secondFloor)
    (differenceBound_nonneg attempts.1 firstFloor firstPositive)
    (differenceBound_nonneg attempts.2 secondFloor secondPositive)
    (fun xInside yInside => image_displacement_ofFloor image interval attempts firstFloor secondFloor
      firstPositive secondPositive firstLower secondLower defined xInside yInside) inside

/-- The ordered dyadic image boxes use the same original attempts and proved floors throughout. -/
@[expose] def floorImageBoxes (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval) (firstFloor secondFloor : Rational)
    (firstPositive : 0 < firstFloor) (secondPositive : 0 < secondFloor) (depth : Nat) : List Box :=
  (parts depth interval).map (floorImageBox image interval attempts firstFloor secondFloor firstPositive secondPositive)

/-- The floor-paid boxes cover the original image over the complete original interval. -/
theorem floorImageBoxes_cover (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval) (firstFloor secondFloor : Rational)
    (firstPositive : 0 < firstFloor) (secondPositive : 0 < secondFloor)
    (firstLower : ∀ time, interval.Contains time → firstFloor ≤ attempts.1.denominator.val.eval time ^ 2)
    (secondLower : ∀ time, interval.Contains time → secondFloor ≤ attempts.2.denominator.val.eval time ^ 2)
    (depth : Nat) (defined : ∀ time, interval.Contains time → image.target.curve.denominatorAt time ≠ 0)
    {time : Rational} (inside : interval.Contains time) :
    ∃ box ∈ floorImageBoxes image interval attempts firstFloor secondFloor firstPositive secondPositive depth,
      box.Contains (image.target.curve.point time) := by
  obtain ⟨part, member, partInside⟩ := parts_cover depth interval inside
  have low := parts_subset depth interval member (show part.Contains part.lower from ⟨le_rfl, part.valid⟩)
  have high := parts_subset depth interval member (show part.Contains part.upper from ⟨part.valid, le_rfl⟩)
  have refines : part.Refines interval := ⟨low.1, high.2⟩
  exact ⟨floorImageBox image interval attempts firstFloor secondFloor firstPositive secondPositive part,
    Purelib.Data.List.Map.mem_map_of_mem member,
    floorImageBox_contains image interval attempts firstFloor secondFloor firstPositive secondPositive
      firstLower secondLower part refines defined partInside⟩

/-- The exact total content of the floor-paid dyadic boxes halves at every depth. -/
theorem floorImageBoxes_content (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval) (firstFloor secondFloor : Rational)
    (firstPositive : 0 < firstFloor) (secondPositive : 0 < secondFloor) (depth : Nat) :
    ((floorImageBoxes image interval attempts firstFloor secondFloor firstPositive secondPositive depth).map
      Content.boxContent).sum = (1 / 2 : Rational) ^ depth *
        (4 * (floorRadiusFactor image interval attempts firstFloor secondFloor) ^ 2 * interval.width ^ 2) := by
  let box := floorImageBox image interval attempts firstFloor secondFloor firstPositive secondPositive
  let factor := 4 * (floorRadiusFactor image interval attempts firstFloor secondFloor) ^ 2
  have equation (part : Bounds) : Content.boxContent (box part) = factor * part.width ^ 2 := by
    dsimp only [Content.boxContent, Box.widthX, Box.widthY, box, floorImageBox, BoxTransport.centeredBox, factor]
    ring1
  change (((parts depth interval).map box).map Content.boxContent).sum = _
  rewrite [Purelib.Data.List.Map.map_map]
  exact partWeightSum (Content.boxContent ∘ box) factor equation depth interval

/-- Compute a depth paying the requested scale from the original banks and proved denominator floors. -/
@[expose] def floorDepth (image : prepared.Composition outer) (interval : Bounds) (attempts : Attempts image interval)
    (firstFloor secondFloor scale : Rational) : Nat :=
  Purelib.Data.Rat.Geometric.Depth.rateDepth (1 / 2)
    (4 * (floorRadiusFactor image interval attempts firstFloor secondFloor) ^ 2 * interval.width ^ 2) scale

/-- The computed floor-based refinement pays the requested positive box content. -/
theorem floorImageBoxes_requested (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval) (firstFloor secondFloor : Rational)
    (firstPositive : 0 < firstFloor) (secondPositive : 0 < secondFloor) (scale : Rational) (positive : 0 < scale) :
    ((floorImageBoxes image interval attempts firstFloor secondFloor firstPositive secondPositive
      (floorDepth image interval attempts firstFloor secondFloor scale)).map Content.boxContent).sum ≤ scale := by
  rewrite [floorImageBoxes_content]
  exact Purelib.Data.Rat.Geometric.Depth.rateDepth_sufficient (by decide) (by decide)
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _)) (Arithmetic.sq_nonneg_direct _))
    positive

/-- The total content of the exact ordered image boxes decreases by one half at each dyadic depth. -/
theorem imageBoxes_content (image : prepared.Composition outer) (interval : Bounds) (attempts : Attempts image interval)
    (first : Certificate attempts.1.denominator.val interval)
    (second : Certificate attempts.2.denominator.val interval) (depth : Nat) :
    ((imageBoxes image interval attempts first second depth).map Content.boxContent).sum =
      (1 / 2 : Rational) ^ depth *
        (4 * (radiusFactor image interval attempts first second) ^ 2 * interval.width ^ 2) := by
  let box := imageBox image interval attempts first second
  let factor := 4 * (radiusFactor image interval attempts first second) ^ 2
  have equation (part : Bounds) : Content.boxContent (box part) = factor * part.width ^ 2 :=
    imageBox_content image interval attempts first second part
  change (((parts depth interval).map box).map Content.boxContent).sum = _
  rewrite [Purelib.Data.List.Map.map_map]
  exact partWeightSum (Content.boxContent ∘ box) factor equation depth interval

/-- The original certified interval's initial total image-box content. -/
def initialContent (image : prepared.Composition outer) (interval : Bounds) (attempts : Attempts image interval)
    (first : Certificate attempts.1.denominator.val interval)
    (second : Certificate attempts.2.denominator.val interval) : Rational :=
  4 * (radiusFactor image interval attempts first second) ^ 2 * interval.width ^ 2

/-- The original certified image-box content scale is nonnegative. -/
theorem initialContent_nonneg (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval)
    (first : Certificate attempts.1.denominator.val interval)
    (second : Certificate attempts.2.denominator.val interval) :
    0 ≤ initialContent image interval attempts first second :=
  Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _)) (Arithmetic.sq_nonneg_direct _)

/-- Compute a finite dyadic refinement depth from the original image-box content and requested positive scale. -/
@[expose] def requestedDepth (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval)
    (first : Certificate attempts.1.denominator.val interval)
    (second : Certificate attempts.2.denominator.val interval) (scale : Rational) : Nat :=
  Purelib.Data.Rat.Geometric.Depth.rateDepth (1 / 2)
    (initialContent image interval attempts first second) scale

/-- The computed depth pays the requested positive scale using the same original boxes and certificates. -/
theorem imageBoxes_requested (image : prepared.Composition outer) (interval : Bounds)
    (attempts : Attempts image interval)
    (first : Certificate attempts.1.denominator.val interval)
    (second : Certificate attempts.2.denominator.val interval) (scale : Rational) (positive : 0 < scale) :
    ((imageBoxes image interval attempts first second (requestedDepth image interval attempts first second scale)).map
      Content.boxContent).sum ≤ scale := by
  rewrite [imageBoxes_content]
  exact Purelib.Data.Rat.Geometric.Depth.rateDepth_sufficient (by decide) (by decide)
    (initialContent_nonneg image interval attempts first second) positive

end Purelib.Geometry.Rational.Box.Boundary.Curve
