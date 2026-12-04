module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Integration.Partition.Interval.Chain
public import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Sector
import Purelib.Data.Fin.Bijection.Enumeration
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Data.Rat.Sign.Products
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Whole-edge half-plane cancellation

Each supplied comparison retains its original scan and endpoint caches.
A separate genuine strict certificate on the same complete interval
identifies that scan's endpoint crossing rule. Closed triangle rules then
telescope geometrically, including crossings at the positive-real cut.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic renaming Certificate → StrictSign
open Purelib.Data (Sign)
open Purelib.Data.List
open Purelib.Data.Fin (Bijection)
open Purelib.Geometry.Plane (Quadrant Point)
open Purelib.Geometry.Rational.Plane
open Purelib.Integration.Partition renaming Interval → EndpointInterval
open Purelib.Data.Sign.Pair
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Sign.Typed.Compatibility.Turn (ofCoordinate_eq_of_mul_pos)

variable {firstEdge secondEdge thirdEdge : PolynomialEdge} {parameter : Rational}

/-- An original whole-edge imaginary certificate makes its retained independent scan crossing-free. -/
theorem crossings_eq_zero_of_imaginary (comparison : Comparison firstEdge parameter)
    (certificate : StrictSign firstEdge.imagPart comparison.interval) : comparison.traversal.crossings = 0 := by
  have geometric := Cover.crossings_eq_of_signs comparison.traversal.cover
    (.cell (.imaginary certificate)) rfl (fun _ _ => ⟨rfl, rfl⟩)
  exact comparison.traversal.crossings_eq.trans geometric

/-- An original whole-edge real certificate reads its independent scan by the actual cut endpoints. -/
theorem crossings_eq_of_real (comparison : Comparison firstEdge parameter)
    (certificate : StrictSign firstEdge.realPart comparison.interval) :
    comparison.traversal.crossings = Cut.crossing (Sign.ofCoordinate (firstEdge.realPart.eval firstEdge.start)) .zero
      (Sign.ofCoordinate (firstEdge.imagPart.eval firstEdge.start))
      (Sign.ofCoordinate (firstEdge.imagPart.eval firstEdge.stop)) := by
  have geometric := Cover.crossings_eq_of_signs comparison.traversal.cover
    (.cell (.real certificate)) rfl (fun _ _ => ⟨rfl, rfl⟩)
  have reading := comparison.traversal.crossings_eq.trans geometric
  change comparison.traversal.crossings = Cut.crossing _ .zero _ _ at reading
  rewrite [comparison.start_eq, comparison.stop_eq] at reading
  exact reading

/-- The actual endpoint real signs agree under the supplied original whole-edge real certificate. -/
theorem real_sign_endpoints (comparison : Comparison firstEdge parameter)
    (certificate : StrictSign firstEdge.realPart comparison.interval) :
    Sign.ofCoordinate (firstEdge.realPart.eval firstEdge.start) =
      Sign.ofCoordinate (firstEdge.realPart.eval firstEdge.stop) := by
  have signs := ofCoordinate_eq_of_mul_pos (certificate.eval_mul_pos
    ⟨Basic.le_refl _, comparison.interval.valid⟩ ⟨comparison.interval.valid, Basic.le_refl _⟩)
  rewrite [comparison.start_eq, comparison.stop_eq] at signs
  exact signs

/-- Three actual retained triangle paths in one strict real-coordinate half-plane have zero total crossings.

The supplied endpoint meetings concern the original polynomial values.
The whole-edge certificates force their strict real signs to agree around
the triangle; its included-cut endpoint rules then telescope to zero.
-/
theorem triangle_crossings_eq_zero_of_real (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (third : Comparison thirdEdge parameter)
    (firstCertificate : StrictSign firstEdge.realPart first.interval)
    (secondCertificate : StrictSign secondEdge.realPart second.interval)
    (thirdCertificate : StrictSign thirdEdge.realPart third.interval)
    (firstMeeting : value firstEdge parameter firstEdge.stop = value secondEdge parameter secondEdge.start)
    (secondMeeting : value secondEdge parameter secondEdge.stop = value thirdEdge parameter thirdEdge.start)
    (closed : value thirdEdge parameter thirdEdge.stop = value firstEdge parameter firstEdge.start) :
    first.traversal.crossings + second.traversal.crossings + third.traversal.crossings = 0 := by
  have realMeeting := congrArg (fun point : Pair Rational parameter => Sign.ofCoordinate point.re) firstMeeting
  have nextRealMeeting := congrArg (fun point : Pair Rational parameter => Sign.ofCoordinate point.re) secondMeeting
  dsimp only [value] at realMeeting nextRealMeeting
  have sameSecond := (first.real_sign_endpoints firstCertificate).trans realMeeting
  have sameThird := sameSecond.trans ((second.real_sign_endpoints secondCertificate).trans nextRealMeeting)
  have imaginaryMeeting := congrArg (fun point : Pair Rational parameter => Sign.ofCoordinate point.im) firstMeeting
  have nextImaginaryMeeting :=
    congrArg (fun point : Pair Rational parameter => Sign.ofCoordinate point.im) secondMeeting
  have closedImaginary := congrArg (fun point : Pair Rational parameter => Sign.ofCoordinate point.im) closed
  dsimp only [value] at imaginaryMeeting nextImaginaryMeeting closedImaginary
  rewrite [first.crossings_eq_of_real firstCertificate, second.crossings_eq_of_real secondCertificate,
    third.crossings_eq_of_real thirdCertificate, ← sameSecond, ← sameThird,
    ← imaginaryMeeting, ← nextImaginaryMeeting, closedImaginary]
  have firstSum := Cut.crossing_add (Sign.ofCoordinate (firstEdge.realPart.eval firstEdge.start)) .zero
    (Sign.ofCoordinate (firstEdge.imagPart.eval firstEdge.start))
    (Sign.ofCoordinate (firstEdge.imagPart.eval firstEdge.stop))
    (Sign.ofCoordinate (secondEdge.imagPart.eval secondEdge.stop))
  rewrite [firstSum, Cut.crossing_add, Cut.crossing_self]
  rfl

/-- Three original whole-edge imaginary certificates make their actual retained triangle sum zero. -/
theorem triangle_crossings_eq_zero_of_imaginary (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (third : Comparison thirdEdge parameter)
    (firstCertificate : StrictSign firstEdge.imagPart first.interval)
    (secondCertificate : StrictSign secondEdge.imagPart second.interval)
    (thirdCertificate : StrictSign thirdEdge.imagPart third.interval) :
    first.traversal.crossings + second.traversal.crossings + third.traversal.crossings = 0 := by
  rewrite [first.crossings_eq_zero_of_imaginary firstCertificate,
    second.crossings_eq_zero_of_imaginary secondCertificate, third.crossings_eq_zero_of_imaginary thirdCertificate]
  rfl

/-- A selected original coordinate keeps a true positive product with its actual initial value over the whole interval.

This exact proposition retains the supplied comparison, its original
coordinate tables and parameter bounds. It is semantic whole-interval
evidence, not a second strict-sign certificate or checker outcome.
-/
abbrev CoordinateProducts {edge : PolynomialEdge} (comparison : Comparison edge parameter)
    (imaginary : Bool) : Prop :=
  ∀ time, comparison.interval.Contains time →
    0 < (if imaginary then edge.imagPart else edge.realPart).eval comparison.interval.lower *
      (if imaginary then edge.imagPart else edge.realPart).eval time

/-- Two original scans of the same polynomial edge share its actual coordinate products in their retained parameters.

The coefficient tables and their oriented endpoints remain the original
path. Both independent comparisons keep their covers, samples and bounds.
Only the exact common source interval transports the pointwise coordinate
inequality; no multiplication or parameter-unit identification is asserted.
-/
theorem coordinateProducts_of_comparison {firstParameter secondParameter : Rational} {edge : PolynomialEdge}
    (first : Comparison edge firstParameter) (second : Comparison edge secondParameter) (imaginary : Bool)
    (products : CoordinateProducts first imaginary) : CoordinateProducts second imaginary := by
  intro time inside
  have lower : second.interval.lower = first.interval.lower := second.start_eq.trans first.start_eq.symm
  have upper : second.interval.upper = first.interval.upper := second.stop_eq.trans first.stop_eq.symm
  have originalInside : first.interval.Contains time :=
    ⟨Eq.mp (congrArg (fun bound : Rational => bound ≤ time) lower) inside.1,
      Eq.mp (congrArg (fun bound : Rational => time ≤ bound) upper) inside.2⟩
  let coordinate := if imaginary then edge.imagPart else edge.realPart
  exact Eq.mpr (congrArg (fun bound : Rational => 0 < coordinate.eval bound * coordinate.eval time) lower)
    (products time originalInside)

/-- A retained scan inside a genuine coordinate half-plane has zero crossings when its endpoint rays agree.

Whole-interval coordinate products determine the existing cover's actual cut
rule. The original endpoint normalizations then identify its two cut phases,
including an axis endpoint, without replacing the scan.
-/
theorem crossings_eq_zero_of_coordinate_products (comparison : Comparison firstEdge parameter)
    (imaginary : Bool) (products : CoordinateProducts comparison imaginary)
    (closed : comparison.traversal.terminal.direction = comparison.traversal.initial.direction) :
    comparison.traversal.crossings = 0 := by
  cases imaginary with
  | false =>
      have rule := comparison.traversal.cover.crossings_eq_of_real_sign
        (Sign.ofCoordinate (firstEdge.realPart.eval comparison.interval.lower))
        (fun time inside => (ofCoordinate_eq_of_mul_pos (products time inside)).symm)
      have ends := comparison.traversal.terminal.imaginary_sign.trans
        ((congrArg (fun direction : Direction parameter => Sign.ofCoordinate direction.value.im) closed).trans
          comparison.traversal.initial.imaginary_sign.symm)
      rewrite [ends, Cut.crossing_self] at rule
      exact comparison.traversal.crossings_eq.trans rule
  | true =>
      exact comparison.traversal.crossings_eq.trans
        (comparison.traversal.cover.crossings_eq_zero_of_imaginary_sign
          (Sign.ofCoordinate (firstEdge.imagPart.eval comparison.interval.lower))
          (fun time inside => (ofCoordinate_eq_of_mul_pos (products time inside)).symm))

/-- A whole coordinate half-plane and coincident original endpoint rays give zero full lifted turn. -/
theorem turn_eq_zero_of_coordinate_products (comparison : Comparison firstEdge parameter)
    (imaginary : Bool) (products : CoordinateProducts comparison imaginary)
    (closed : comparison.traversal.terminal.direction = comparison.traversal.initial.direction) :
    comparison.traversal.turn = Lifted.zero comparison.traversal.positive :=
  (comparison.traversal.turn_of_closed closed).trans
    (congrArg (Lifted.integerTurns comparison.traversal.positive)
      (comparison.crossings_eq_zero_of_coordinate_products imaginary products closed))

/-- Two independently retained original scans agree inside the same genuine strict coordinate half-plane.

Both paths retain their own parameter intervals, covers, endpoint samples
and zero exclusions. True coordinate products determine each cover's
geometric rule; equal original endpoint rays identify those rules even
when the actual paths and cut partitions differ.
-/
theorem crossings_eq_of_coordinate_products (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (imaginary : Bool)
    (firstProducts : CoordinateProducts first imaginary) (secondProducts : CoordinateProducts second imaginary)
    (initial : second.traversal.initial.direction = first.traversal.initial.direction)
    (terminal : second.traversal.terminal.direction = first.traversal.terminal.direction) :
    second.traversal.crossings = first.traversal.crossings := by
  cases imaginary with
  | false =>
      have firstReading := first.traversal.cover.crossings_eq_of_real_sign
        (Sign.ofCoordinate (firstEdge.realPart.eval first.interval.lower))
        (fun time inside => (ofCoordinate_eq_of_mul_pos (firstProducts time inside)).symm)
      have secondReading := second.traversal.cover.crossings_eq_of_real_sign
        (Sign.ofCoordinate (secondEdge.realPart.eval second.interval.lower))
        (fun time inside => (ofCoordinate_eq_of_mul_pos (secondProducts time inside)).symm)
      have initialReal := second.traversal.initial.real_sign.trans
        ((congrArg (fun direction : Direction parameter => Sign.ofCoordinate direction.value.re) initial).trans
          first.traversal.initial.real_sign.symm)
      have initialImaginary := second.traversal.initial.imaginary_sign.trans
        ((congrArg (fun direction : Direction parameter => Sign.ofCoordinate direction.value.im) initial).trans
          first.traversal.initial.imaginary_sign.symm)
      have terminalImaginary := second.traversal.terminal.imaginary_sign.trans
        ((congrArg (fun direction : Direction parameter => Sign.ofCoordinate direction.value.im) terminal).trans
          first.traversal.terminal.imaginary_sign.symm)
      rewrite [initialReal, initialImaginary, terminalImaginary] at secondReading
      exact second.traversal.crossings_eq.trans
        (secondReading.trans (firstReading.symm.trans first.traversal.crossings_eq.symm))
  | true =>
      have firstReading := first.traversal.cover.crossings_eq_zero_of_imaginary_sign
        (Sign.ofCoordinate (firstEdge.imagPart.eval first.interval.lower))
        (fun time inside => (ofCoordinate_eq_of_mul_pos (firstProducts time inside)).symm)
      have secondReading := second.traversal.cover.crossings_eq_zero_of_imaginary_sign
        (Sign.ofCoordinate (secondEdge.imagPart.eval second.interval.lower))
        (fun time inside => (ofCoordinate_eq_of_mul_pos (secondProducts time inside)).symm)
      exact second.traversal.crossings_eq.trans
        (secondReading.trans (firstReading.symm.trans first.traversal.crossings_eq.symm))

/-- The two original complete lifted traversals agree under genuine coordinate products and retained endpoint rays. -/
theorem turn_eq_of_coordinate_products (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (imaginary : Bool)
    (firstProducts : CoordinateProducts first imaginary) (secondProducts : CoordinateProducts second imaginary)
    (initial : second.traversal.initial.direction = first.traversal.initial.direction)
    (terminal : second.traversal.terminal.direction = first.traversal.terminal.direction) :
    second.traversal.turn = first.traversal.turn := by
  have counts := first.crossings_eq_of_coordinate_products second imaginary
    firstProducts secondProducts initial terminal
  dsimp only [Traversal.turn]
  rewrite [initial, terminal, counts]
  rfl

/-- Both actual open raw programs agree with their original endpoint cut phases and factor-four normalization. -/
theorem raw_eq_of_coordinate_products (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (imaginary : Bool)
    (firstProducts : CoordinateProducts first imaginary) (secondProducts : CoordinateProducts second imaginary)
    (initial : second.traversal.initial.direction = first.traversal.initial.direction)
    (terminal : second.traversal.terminal.direction = first.traversal.terminal.direction) :
    secondEdge.doubledWinding = firstEdge.doubledWinding := by
  have counts := first.crossings_eq_of_coordinate_products second imaginary
    firstProducts secondProducts initial terminal
  have firstRaw := first.raw_eq
  have secondRaw := second.raw_eq
  have lower := second.traversal.initial.quarterPhase_eq_of_direction_eq first.traversal.initial initial
  have upper := second.traversal.terminal.quarterPhase_eq_of_direction_eq first.traversal.terminal terminal
  rewrite [first.start_eq, second.start_eq] at lower
  rewrite [first.stop_eq, second.stop_eq] at upper
  omega0

/-- True whole-interval real products determine the same retained scan's cut rule and endpoint sign. -/
private theorem real_products_readback (comparison : Comparison firstEdge parameter)
    (products : CoordinateProducts comparison false) :
    comparison.traversal.crossings = Cut.crossing (Sign.ofCoordinate (firstEdge.realPart.eval firstEdge.start)) .zero
      (Sign.ofCoordinate (firstEdge.imagPart.eval firstEdge.start))
      (Sign.ofCoordinate (firstEdge.imagPart.eval firstEdge.stop)) ∧
      Sign.ofCoordinate (firstEdge.realPart.eval firstEdge.start) =
        Sign.ofCoordinate (firstEdge.realPart.eval firstEdge.stop) := by
  have actual := comparison.traversal.crossings_eq.trans
    (comparison.traversal.cover.crossings_eq_of_real_sign
      (Sign.ofCoordinate (firstEdge.realPart.eval comparison.interval.lower))
      (fun time inside => (ofCoordinate_eq_of_mul_pos (products time inside)).symm))
  have ends := ofCoordinate_eq_of_mul_pos
    (products comparison.interval.upper ⟨comparison.interval.valid, Basic.le_refl _⟩)
  rewrite [comparison.start_eq, comparison.stop_eq] at actual ends
  exact ⟨actual, ends⟩

/-- Three genuine coordinate-half-plane paths close with zero actual scan sum.

Each original comparison retains its own interval, cover and endpoint
samples. Positive coordinate products and the original physical endpoint
meetings derive the common half-plane sign; no checker success or proposed
crossing sum is supplied.
-/
theorem triangle_crossings_eq_zero_of_coordinate_products (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (third : Comparison thirdEdge parameter) (imaginary : Bool)
    (firstProducts : CoordinateProducts first imaginary) (secondProducts : CoordinateProducts second imaginary)
    (thirdProducts : CoordinateProducts third imaginary)
    (firstMeeting : value firstEdge parameter firstEdge.stop = value secondEdge parameter secondEdge.start)
    (secondMeeting : value secondEdge parameter secondEdge.stop = value thirdEdge parameter thirdEdge.start)
    (closed : value thirdEdge parameter thirdEdge.stop = value firstEdge parameter firstEdge.start) :
    first.traversal.crossings + second.traversal.crossings + third.traversal.crossings = 0 := by
  cases imaginary with
  | false =>
      have a := first.real_products_readback firstProducts
      have b := second.real_products_readback secondProducts
      have c := third.real_products_readback thirdProducts
      have realMeeting := congrArg (fun point : Pair Rational parameter => Sign.ofCoordinate point.re) firstMeeting
      have nextRealMeeting :=
        congrArg (fun point : Pair Rational parameter => Sign.ofCoordinate point.re) secondMeeting
      dsimp only [value] at realMeeting nextRealMeeting
      have sameSecond := a.2.trans realMeeting
      have sameThird := sameSecond.trans (b.2.trans nextRealMeeting)
      have imaginaryMeeting := congrArg (fun point : Pair Rational parameter => Sign.ofCoordinate point.im) firstMeeting
      have nextImaginaryMeeting :=
        congrArg (fun point : Pair Rational parameter => Sign.ofCoordinate point.im) secondMeeting
      have closedImaginary := congrArg (fun point : Pair Rational parameter => Sign.ofCoordinate point.im) closed
      dsimp only [value] at imaginaryMeeting nextImaginaryMeeting closedImaginary
      rewrite [a.1, b.1, c.1, ← sameSecond, ← sameThird,
        ← imaginaryMeeting, ← nextImaginaryMeeting, closedImaginary]
      rewrite [Cut.crossing_add, Cut.crossing_add, Cut.crossing_self]
      rfl
  | true =>
      have a := first.traversal.crossings_eq.trans
        (first.traversal.cover.crossings_eq_zero_of_imaginary_sign
          (Sign.ofCoordinate (firstEdge.imagPart.eval first.interval.lower))
          (fun time inside => (ofCoordinate_eq_of_mul_pos (firstProducts time inside)).symm))
      have b := second.traversal.crossings_eq.trans
        (second.traversal.cover.crossings_eq_zero_of_imaginary_sign
          (Sign.ofCoordinate (secondEdge.imagPart.eval second.interval.lower))
          (fun time inside => (ofCoordinate_eq_of_mul_pos (secondProducts time inside)).symm))
      have c := third.traversal.crossings_eq.trans
        (third.traversal.cover.crossings_eq_zero_of_imaginary_sign
          (Sign.ofCoordinate (thirdEdge.imagPart.eval third.interval.lower))
          (fun time inside => (ofCoordinate_eq_of_mul_pos (thirdProducts time inside)).symm))
      rewrite [a, b, c]
      rfl

/-- A genuine physical parameter reading transports the same original coordinate half-plane products.

The two paths keep their independently supplied scans and intervals.
Every mapped parameter lies inside the first interval; products against
its original initial coordinate derive products between the two actual
mapped values, with no inverse parameter or checker success required.
-/
theorem coordinateProducts_of_value_map (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (imaginary : Bool)
    (products : CoordinateProducts first imaginary) (map : Rational → Rational)
    (inside : ∀ time, second.interval.Contains time → first.interval.Contains (map time))
    (reading : ∀ time, second.interval.Contains time →
      value secondEdge parameter time = value firstEdge parameter (map time)) :
    CoordinateProducts second imaginary := by
  intro time timeInside
  have lowerInside : second.interval.Contains second.interval.lower :=
    ⟨Basic.le_refl _, second.interval.valid⟩
  have firstProduct := products (map second.interval.lower) (inside _ lowerInside)
  have lastProduct := products (map time) (inside _ timeInside)
  have firstReading := reading second.interval.lower lowerInside
  have lastReading := reading time timeInside
  have same := Purelib.Data.Rat.Sign.Products.product_pos_of_two_same
    (firstProduct.trans_eq (Purelib.Data.Rat.Fraction.Field.mul_comm _ _))
    (lastProduct.trans_eq (Purelib.Data.Rat.Fraction.Field.mul_comm _ _))
  cases imaginary with
  | false =>
      have lower := congrArg (fun point : Pair Rational parameter => point.re) firstReading
      have actual := congrArg (fun point : Pair Rational parameter => point.re) lastReading
      change secondEdge.realPart.eval second.interval.lower = _ at lower
      change secondEdge.realPart.eval time = _ at actual
      change 0 < secondEdge.realPart.eval second.interval.lower * secondEdge.realPart.eval time
      rewrite [lower, actual]
      exact same
  | true =>
      have lower := congrArg (fun point : Pair Rational parameter => point.im) firstReading
      have actual := congrArg (fun point : Pair Rational parameter => point.im) lastReading
      change secondEdge.imagPart.eval second.interval.lower = _ at lower
      change secondEdge.imagPart.eval time = _ at actual
      change 0 < secondEdge.imagPart.eval second.interval.lower * secondEdge.imagPart.eval time
      rewrite [lower, actual]
      exact same

/-- Two actual opposite endpoint words in one genuine coordinate half-plane have cancelling retained cut counts.

Both independent covers and normalized endpoint caches remain the supplied
ones. Whole-coordinate products supply the common sign, and the actual
physical endpoint meetings telescope the included positive-real cut.
-/
theorem crossings_add_eq_zero_of_coordinate_products (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (imaginary : Bool)
    (firstProducts : CoordinateProducts first imaginary) (secondProducts : CoordinateProducts second imaginary)
    (meeting : value firstEdge parameter firstEdge.stop = value secondEdge parameter secondEdge.start)
    (closing : value secondEdge parameter secondEdge.stop = value firstEdge parameter firstEdge.start) :
    first.traversal.crossings + second.traversal.crossings = 0 := by
  cases imaginary with
  | false =>
      have a := first.real_products_readback firstProducts
      have b := second.real_products_readback secondProducts
      have realMeeting := congrArg (fun point : Pair Rational parameter => Sign.ofCoordinate point.re) meeting
      have imaginaryMeeting := congrArg (fun point : Pair Rational parameter => Sign.ofCoordinate point.im) meeting
      have closedImaginary := congrArg (fun point : Pair Rational parameter => Sign.ofCoordinate point.im) closing
      dsimp only [value] at realMeeting imaginaryMeeting closedImaginary
      have same := a.2.trans realMeeting
      rewrite [a.1, b.1, ← same, ← imaginaryMeeting, closedImaginary,
        Cut.crossing_add, Cut.crossing_self]
      rfl
  | true =>
      have a := first.traversal.crossings_eq.trans
        (first.traversal.cover.crossings_eq_zero_of_imaginary_sign
          (Sign.ofCoordinate (firstEdge.imagPart.eval first.interval.lower))
          (fun time inside => (ofCoordinate_eq_of_mul_pos (firstProducts time inside)).symm))
      have b := second.traversal.crossings_eq.trans
        (second.traversal.cover.crossings_eq_zero_of_imaginary_sign
          (Sign.ofCoordinate (secondEdge.imagPart.eval second.interval.lower))
          (fun time inside => (ofCoordinate_eq_of_mul_pos (secondProducts time inside)).symm))
      rewrite [a, b]
      rfl

/-- Actual opposite physical endpoints and genuine coordinate products derive inverse complete retained turns.

No equality of dense polynomial tables is required. The original two
independent scans contribute their actual signed cut counts; their
endpoint displacements cancel through the original lifted group laws.
-/
theorem turn_eq_inverse_of_coordinate_products (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (imaginary : Bool)
    (firstProducts : CoordinateProducts first imaginary) (secondProducts : CoordinateProducts second imaginary)
    (meeting : value firstEdge parameter firstEdge.stop = value secondEdge parameter secondEdge.start)
    (closing : value secondEdge parameter secondEdge.stop = value firstEdge parameter firstEdge.start) :
    second.traversal.turn = first.traversal.turn.inverse := by
  have counts := first.crossings_add_eq_zero_of_coordinate_products second imaginary
    firstProducts secondProducts meeting closing
  have firstMeeting := meeting
  have lastMeeting := closing
  rewrite [← first.stop_eq, ← second.start_eq] at firstMeeting
  rewrite [← second.stop_eq, ← first.start_eq] at lastMeeting
  have initial := Sample.direction_eq_of_source_eq first.traversal.terminal second.traversal.initial firstMeeting
  have terminal := Sample.direction_eq_of_source_eq second.traversal.terminal first.traversal.initial lastMeeting
  have cancelled : Lifted.compose first.traversal.turn second.traversal.turn =
      Lifted.zero first.traversal.positive := by
    dsimp only [Traversal.turn]
    rewrite [← initial, terminal, Lifted.compose_interchange, Lifted.displacement_compose,
      Lifted.integerTurns_compose, Lifted.inverse_compose, counts, Lifted.zero_compose]
    rfl
  apply Lifted.compose_left_cancel first.traversal.turn
  exact cancelled.trans (Lifted.compose_inverse first.traversal.turn).symm

/-- The same actual paired original raw indices cancel with both endpoint phases and factor-four terms retained. -/
theorem raw_add_eq_zero_of_coordinate_products (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (imaginary : Bool)
    (firstProducts : CoordinateProducts first imaginary) (secondProducts : CoordinateProducts second imaginary)
    (meeting : value firstEdge parameter firstEdge.stop = value secondEdge parameter secondEdge.start)
    (closing : value secondEdge parameter secondEdge.stop = value firstEdge parameter firstEdge.start) :
    firstEdge.doubledWinding + secondEdge.doubledWinding = 0 := by
  have counts := first.crossings_add_eq_zero_of_coordinate_products second imaginary
    firstProducts secondProducts meeting closing
  have firstMeeting := meeting
  have lastMeeting := closing
  rewrite [← first.stop_eq, ← second.start_eq] at firstMeeting
  rewrite [← second.stop_eq, ← first.start_eq] at lastMeeting
  have initial := Sample.direction_eq_of_source_eq first.traversal.terminal second.traversal.initial firstMeeting
  have terminal := Sample.direction_eq_of_source_eq second.traversal.terminal first.traversal.initial lastMeeting
  have firstPhase := first.traversal.terminal.quarterPhase_eq_of_direction_eq second.traversal.initial initial
  have lastPhase := second.traversal.terminal.quarterPhase_eq_of_direction_eq first.traversal.initial terminal
  rewrite [first.stop_eq, second.start_eq] at firstPhase
  rewrite [second.stop_eq, first.start_eq] at lastPhase
  have firstRaw := first.raw_eq
  have secondRaw := second.raw_eq
  omega0

/-- Genuine whole-edge reversal transports a single coordinate half-plane and cancels both retained scans.

The same two original unit-interval polynomial paths keep their independent
covers and endpoint samples. Actual physical reversal derives the second
path's products and endpoint meetings before cut, lifted-turn and raw
factor-four cancellation; no table identity or scan equality is supplied.
-/
theorem reversal_readbacks_of_coordinate_products (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (imaginary : Bool)
    (products : CoordinateProducts first imaginary)
    (firstUnit : firstEdge.start = 0 ∧ firstEdge.stop = 1)
    (secondUnit : secondEdge.start = 0 ∧ secondEdge.stop = 1)
    (reversed : ∀ time, value secondEdge parameter time = value firstEdge parameter (1 - time)) :
    first.traversal.crossings + second.traversal.crossings = 0 ∧
      second.traversal.turn = first.traversal.turn.inverse ∧
      firstEdge.doubledWinding + secondEdge.doubledWinding = 0 := by
  have firstLower := first.start_eq.trans firstUnit.1
  have firstUpper := first.stop_eq.trans firstUnit.2
  have secondLower := second.start_eq.trans secondUnit.1
  have secondUpper := second.stop_eq.trans secondUnit.2
  have mappedInside (time : Rational) (inside : second.interval.Contains time) :
      first.interval.Contains (1 - time) := by
    have lower := inside.1
    have upper := inside.2
    rewrite [secondLower] at lower
    rewrite [secondUpper] at upper
    constructor
    · rewrite [firstLower]
      exact Arithmetic.sub_nonneg_direct upper
    · rewrite [firstUpper]
      exact (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  have secondProducts := first.coordinateProducts_of_value_map second imaginary products (fun time => 1 - time)
    mappedInside (fun time _ => reversed time)
  have meeting : value firstEdge parameter firstEdge.stop = value secondEdge parameter secondEdge.start := by
    rewrite [firstUnit.2, secondUnit.1, reversed 0, show (1 : Rational) - 0 = 1 by decide]
    rfl
  have closing : value secondEdge parameter secondEdge.stop = value firstEdge parameter firstEdge.start := by
    rewrite [secondUnit.2, firstUnit.1, reversed 1, show (1 : Rational) - 1 = 0 by decide]
    rfl
  exact ⟨first.crossings_add_eq_zero_of_coordinate_products second imaginary products secondProducts meeting closing,
    first.turn_eq_inverse_of_coordinate_products second imaginary products secondProducts meeting closing,
    first.raw_add_eq_zero_of_coordinate_products second imaginary products secondProducts meeting closing⟩

/-- A retained signed word in one genuine coordinate half-plane has zero complete turn when its actual endpoints pair.

The supplied bounded bijection matches original polynomial endpoint
values, including repetitions and descending occurrences. Every independent
comparison retains its cover and endpoint normalizations. Semantic sign
folds derive the cut corrections before the lifted displacements cancel.
-/
theorem sum_signed_turns_eq_zero_of_coordinate_products {count : Nat} (positive : 0 < parameter)
    (edges : Fin count → PolynomialEdge) (comparisons : ∀ index, Comparison (edges index) parameter)
    (reversed : Fin count → Bool) (imaginary : Bool) (pivot : Rational)
    (products : ∀ index time, (comparisons index).interval.Contains time →
      0 < pivot * (if imaginary then (edges index).imagPart else (edges index).realPart).eval time)
    (pairing : Bijection count count)
    (endpoints : ∀ index,
      (if reversed index then value (edges index) parameter (comparisons index).interval.upper
        else value (edges index) parameter (comparisons index).interval.lower) =
      (if reversed (pairing.forward index) then
          value (edges (pairing.forward index)) parameter (comparisons (pairing.forward index)).interval.lower
        else value (edges (pairing.forward index)) parameter (comparisons (pairing.forward index)).interval.upper)) :
    Lifted.sum positive (fun index =>
      if reversed index then (comparisons index).traversal.turn.inverse else (comparisons index).traversal.turn)
      (List.ofFn (fun index : Fin count => index)) = Lifted.zero positive := by
  let indices := List.ofFn (fun index : Fin count => index)
  let initialDirection := fun index => if reversed index then (comparisons index).traversal.terminal.direction
    else (comparisons index).traversal.initial.direction
  let terminalDirection := fun index => if reversed index then (comparisons index).traversal.initial.direction
    else (comparisons index).traversal.terminal.direction
  let turns := fun index => if reversed index then (comparisons index).traversal.turn.inverse
    else (comparisons index).traversal.turn
  have directions (index : Fin count) : initialDirection index = terminalDirection (pairing.forward index) := by
    dsimp only [initialDirection, terminalDirection]
    have actual := endpoints index
    cases first : reversed index with
    | false =>
        cases last : reversed (pairing.forward index) with
        | false =>
            rewrite [first, last] at actual
            exact Sample.direction_eq_of_source_eq (comparisons index).traversal.initial
              (comparisons (pairing.forward index)).traversal.terminal actual
        | true =>
            rewrite [first, last] at actual
            exact Sample.direction_eq_of_source_eq (comparisons index).traversal.initial
              (comparisons (pairing.forward index)).traversal.initial actual
    | true =>
        cases last : reversed (pairing.forward index) with
        | false =>
            rewrite [first, last] at actual
            exact Sample.direction_eq_of_source_eq (comparisons index).traversal.terminal
              (comparisons (pairing.forward index)).traversal.terminal actual
        | true =>
            rewrite [first, last] at actual
            exact Sample.direction_eq_of_source_eq (comparisons index).traversal.terminal
              (comparisons (pairing.forward index)).traversal.initial actual
  have telescope (selected : Direction parameter → Lifted parameter)
      (reading : ∀ index, (comparisons index).traversal.turn =
        Lifted.compose (selected (comparisons index).traversal.initial.direction).inverse
          (selected (comparisons index).traversal.terminal.direction)) :
      Lifted.sum positive turns indices = Lifted.zero positive := by
    have signedReading (index : Fin count) : turns index =
        Lifted.compose (selected (initialDirection index)).inverse (selected (terminalDirection index)) := by
      dsimp only [turns, initialDirection, terminalDirection]
      cases original : reversed index with
      | false => exact reading index
      | true =>
          exact (congrArg Lifted.inverse (reading index)).trans (by
            rewrite [Lifted.inverse_compose_eq, Lifted.inverse_inverse]
            exact Lifted.compose_comm _ _)
    have observe (values : Fin count → Lifted parameter) :
        Lifted.sum positive id (List.ofFn values) = Lifted.sum positive values indices := by
      have word := OfFn.Basic.map_ofFn (function := fun index : Fin count => index) (transform := values)
      exact (congrArg (Lifted.sum positive id) word.symm).trans (Lifted.sum_map positive id values indices)
    let terminal := fun index => selected (terminalDirection index)
    have ordered := Lifted.sum_permutation positive id (Bijection.ofFn_perm pairing terminal)
    have permuted := (observe (fun index => terminal (pairing.forward index))).symm.trans
      (ordered.trans (observe terminal))
    have initialReading := Lifted.sum_congr positive indices (fun index => selected (initialDirection index))
      (fun index => terminal (pairing.forward index)) (fun index _ => congrArg selected (directions index))
    have same := initialReading.trans permuted
    have all := (Lifted.sum_congr positive indices turns
      (fun index => Lifted.compose (selected (initialDirection index)).inverse (selected (terminalDirection index)))
      (fun index _ => signedReading index)).trans
      (Lifted.sum_compose positive (fun index => (selected (initialDirection index)).inverse) terminal indices)
    have inverse := Lifted.inverse_sum positive (fun index => selected (initialDirection index)) indices
    rewrite [← inverse, same] at all
    exact all.trans (Lifted.inverse_compose _)
  cases imaginary with
  | true =>
      apply telescope (Lifted.positiveTurn positive)
      intro index
      have count := (comparisons index).traversal.crossings_eq.trans
        ((comparisons index).traversal.cover.crossings_eq_zero_of_imaginary_sign (Sign.ofCoordinate pivot)
          (fun time inside => (ofCoordinate_eq_of_mul_pos (products index time inside)).symm))
      dsimp only [Traversal.turn]
      rewrite [count]
      exact Lifted.compose_zero positive _
  | false =>
      let phase := fun direction : Direction parameter =>
        Cut.crossing (Sign.ofCoordinate pivot) .zero (Sign.ofCoordinate direction.value.im) .zero
      let selected := fun direction => Lifted.compose (Lifted.positiveTurn positive direction)
        (Lifted.integerTurns positive (-phase direction))
      apply telescope selected
      intro index
      have count := (comparisons index).traversal.crossings_eq.trans
        ((comparisons index).traversal.cover.crossings_eq_of_real_sign (Sign.ofCoordinate pivot)
          (fun time inside => (ofCoordinate_eq_of_mul_pos (products index time inside)).symm))
      rewrite [(comparisons index).traversal.initial.imaginary_sign,
        (comparisons index).traversal.terminal.imaginary_sign] at count
      have addition := Cut.crossing_add (Sign.ofCoordinate pivot) .zero
        (Sign.ofCoordinate (comparisons index).traversal.initial.direction.value.im)
        (Sign.ofCoordinate (comparisons index).traversal.terminal.direction.value.im) .zero
      have countReading : -(-phase (comparisons index).traversal.initial.direction) +
          -phase (comparisons index).traversal.terminal.direction = (comparisons index).traversal.crossings := by
        dsimp only [phase]
        omega0
      symm
      change Lifted.compose
        (Lifted.compose (Lifted.positiveTurn positive (comparisons index).traversal.initial.direction)
          (Lifted.integerTurns positive (-phase (comparisons index).traversal.initial.direction))).inverse
        (Lifted.compose (Lifted.positiveTurn positive (comparisons index).traversal.terminal.direction)
          (Lifted.integerTurns positive (-phase (comparisons index).traversal.terminal.direction))) = _
      rewrite [Lifted.inverse_compose_eq, Lifted.inverse_integerTurns, Lifted.compose_interchange,
        Lifted.integerTurns_compose, countReading]
      rfl

/-- A genuine retained half-plane word agrees with an independent whole-path scan through its actual endpoint chain.

The original interval chain supplies its ordered endpoint occurrences.
Each piece and the whole path keep their own polynomial, cover and sample
caches. True whole-interval products and actual endpoint images derive
complete lifted agreement, including the cut and axis endpoint cases.
-/
theorem sum_turns_eq_of_chain {count : Nat} {wholeEdge : PolynomialEdge} (positive : 0 < parameter)
    (whole : Comparison wholeEdge parameter) (edges : Fin count → PolynomialEdge)
    (comparisons : ∀ index, Comparison (edges index) parameter)
    (intervals : Fin count → EndpointInterval) (start finish : Rational)
    (chain : EndpointInterval.Chain start finish (List.ofFn intervals))
    (position : Rational → Pair Rational parameter)
    (wholeInitial : value wholeEdge parameter whole.interval.lower = position start)
    (wholeTerminal : value wholeEdge parameter whole.interval.upper = position finish)
    (pieceInitial : ∀ index, value (edges index) parameter (comparisons index).interval.lower =
      position (intervals index).start)
    (pieceTerminal : ∀ index, value (edges index) parameter (comparisons index).interval.upper =
      position (intervals index).finish)
    (imaginary : Bool) (pivot : Rational)
    (wholeProducts : ∀ time, whole.interval.Contains time →
      0 < pivot * (if imaginary then wholeEdge.imagPart else wholeEdge.realPart).eval time)
    (pieceProducts : ∀ index time, (comparisons index).interval.Contains time →
      0 < pivot * (if imaginary then (edges index).imagPart else (edges index).realPart).eval time) :
    Lifted.sum positive (fun index => (comparisons index).traversal.turn)
      (List.ofFn (fun index : Fin count => index)) = whole.traversal.turn := by
  let firstValue : Fin (count + 1) → Pair Rational parameter :=
    Fin.cases (value wholeEdge parameter whole.interval.upper)
      (fun index => value (edges index) parameter (comparisons index).interval.lower)
  let lastValue : Fin (count + 1) → Pair Rational parameter :=
    Fin.cases (value wholeEdge parameter whole.interval.lower)
      (fun index => value (edges index) parameter (comparisons index).interval.upper)
  have firstList : List.ofFn firstValue = position finish ::
      (List.ofFn intervals).map (fun interval => position interval.start) := by
    rewrite [OfFn.Basic.ofFn_succ]
    apply congrArg₂ List.cons wholeTerminal
    exact (OfFn.Basic.ofFn_congr pieceInitial).trans
      (OfFn.Basic.map_ofFn (function := intervals) (transform := fun interval => position interval.start)).symm
  have lastList : List.ofFn lastValue = position start ::
      (List.ofFn intervals).map (fun interval => position interval.finish) := by
    rewrite [OfFn.Basic.ofFn_succ]
    apply congrArg₂ List.cons wholeInitial
    exact (OfFn.Basic.ofFn_congr pieceTerminal).trans
      (OfFn.Basic.map_ofFn (function := intervals) (transform := fun interval => position interval.finish)).symm
  have ordering : List.Perm (List.ofFn firstValue) (List.ofFn lastValue) := by
    rewrite [firstList, lastList]
    exact Permutation.symm (chain.endpoint_permutation position)
  let original := Permutation.bijection (List.ofFn firstValue) (List.ofFn lastValue) ordering
  have firstLength : (List.ofFn firstValue).length = count + 1 := OfFn.Basic.length_ofFn
  have lastLength : (List.ofFn lastValue).length = count + 1 := OfFn.Basic.length_ofFn
  let pairing : Bijection (count + 1) (count + 1) :=
    Bijection.comp (Bijection.cast lastLength) (Bijection.comp original (Bijection.cast firstLength.symm))
  have forward (index : Fin (count + 1)) : pairing.forward index =
      Fin.cast lastLength (original.forward (Fin.cast firstLength.symm index)) := by
    dsimp only [pairing, Bijection.comp]
    rewrite [Bijection.cast_forward, Bijection.cast_forward]
    rfl
  have matching (index : Fin (count + 1)) : firstValue index = lastValue (pairing.forward index) := by
    let source := Fin.cast firstLength.symm index
    let target := original.forward source
    have actual := Permutation.bijection_value (List.ofFn firstValue) (List.ofFn lastValue) ordering source
    have first := OfFn.Basic.getElem_ofFn firstValue index source.isLt
    have last := OfFn.Basic.getElem_ofFn lastValue (Fin.cast lastLength target) target.isLt
    exact first.symm.trans (actual.symm.trans (last.trans (congrArg lastValue (forward index).symm)))
  let allEdges : Fin (count + 1) → PolynomialEdge := Fin.cases wholeEdge edges
  let allComparisons : ∀ index, Comparison (allEdges index) parameter :=
    fun index => Fin.cases (motive := fun index => Comparison (allEdges index) parameter) whole comparisons index
  let reversed : Fin (count + 1) → Bool := Fin.cases true (fun _ => false)
  have starts (index : Fin (count + 1)) :
      (if reversed index then value (allEdges index) parameter (allComparisons index).interval.upper
        else value (allEdges index) parameter (allComparisons index).interval.lower) = firstValue index := by
    refine Fin.cases rfl (fun _ => rfl) index
  have stops (index : Fin (count + 1)) :
      (if reversed index then value (allEdges index) parameter (allComparisons index).interval.lower
        else value (allEdges index) parameter (allComparisons index).interval.upper) = lastValue index := by
    refine Fin.cases rfl (fun _ => rfl) index
  have products : ∀ index time, (allComparisons index).interval.Contains time →
      0 < pivot * (if imaginary then (allEdges index).imagPart else (allEdges index).realPart).eval time := by
    intro index
    exact Fin.cases wholeProducts pieceProducts index
  have entire := sum_signed_turns_eq_zero_of_coordinate_products positive allEdges allComparisons reversed
    imaginary pivot products pairing
    (fun index => (starts index).trans ((matching index).trans (stops (pairing.forward index)).symm))
  let signedTurn := fun index =>
    if reversed index then (allComparisons index).traversal.turn.inverse else (allComparisons index).traversal.turn
  have shape : Lifted.sum positive signedTurn (List.ofFn (fun index : Fin (count + 1) => index)) =
      Lifted.compose whole.traversal.turn.inverse
        (Lifted.sum positive (fun index => (comparisons index).traversal.turn)
          (List.ofFn (fun index : Fin count => index))) := by
    rewrite [OfFn.Basic.ofFn_succ]
    change Lifted.compose whole.traversal.turn.inverse
      (Lifted.sum positive signedTurn (List.ofFn (fun index : Fin count => index.succ))) = _
    apply congrArg (Lifted.compose whole.traversal.turn.inverse)
    have word := OfFn.Basic.map_ofFn (function := fun index : Fin count => index) (transform := Fin.succ)
    exact (congrArg (Lifted.sum positive signedTurn) word.symm).trans
      (Lifted.sum_map positive signedTurn Fin.succ (List.ofFn (fun index : Fin count => index)))
  apply Lifted.compose_left_cancel whole.traversal.turn.inverse
  exact (shape.symm.trans entire).trans (Lifted.inverse_compose whole.traversal.turn).symm

/-- Nonnegativity of the negated original rational coordinate gives its original nonpositive bound. -/
private theorem nonpositive {value : Rational} (negative : 0 ≤ -value) : value ≤ 0 := by
  have reversed := Arithmetic.neg_le_neg_direct negative
  have twice : -(-value) = value := by ring1
  have zero : -(0 : Rational) = 0 := by ring1
  rewrite [twice, zero] at reversed
  exact reversed

/-- Every original bounded quadrant is one of its four actual coordinate positions. -/
private theorem indices : ∀ entry : Quadrant, entry = 0 ∨ entry = 1 ∨ entry = 2 ∨ entry = 3 := by decide

/-- A same original covered polynomial subinterval in one closed quadrant has its actual endpoint cut increment.

The retained independent cover and its strict-sign children determine the
prefix counts. Closed quadrant containment concerns the actual complete
polynomial values, including both axes and either endpoint equality; no
replacement cover, scanner or candidate integer is supplied.
-/
theorem quadrant_prefix_difference {edge : PolynomialEdge} (comparison : Comparison edge parameter)
    (entry : Quadrant) (first last : Rational)
    (firstInside : comparison.interval.Contains first) (lastInside : comparison.interval.Contains last)
    (ordered : first ≤ last)
    (contains : ∀ time, first ≤ time → time ≤ last →
      Quadrant.Contains entry (⟨edge.realPart.eval time, edge.imagPart.eval time⟩ :
        Point Rational)) :
    comparison.traversal.cover.prefixCount last - comparison.traversal.cover.prefixCount first =
      if entry.val = 3 then
        Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval first)) -
          Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval last)) else 0 := by
  have real (time : Rational) : edge.realPart.eval time =
      (⟨edge.realPart.eval time, edge.imagPart.eval time⟩ : Point Rational).x := rfl
  have imaginary (time : Rational) : edge.imagPart.eval time =
      (⟨edge.realPart.eval time, edge.imagPart.eval time⟩ : Point Rational).y := rfl
  rcases indices entry with rfl | rfl | rfl | rfl
  · have bound (time : Rational) (lower : first ≤ time) (upper : time ≤ last) :
        0 ≤ edge.realPart.eval time := by
      rewrite [real]
      exact (contains time lower upper).1
    have reading := comparison.traversal.cover.prefix_difference_of_real_nonnegative first last
      firstInside lastInside ordered bound
    have firstImaginary : 0 ≤ edge.imagPart.eval first := by
      rewrite [imaginary]
      exact (contains first (Basic.le_refl _) ordered).2
    have lastImaginary : 0 ≤ edge.imagPart.eval last := by
      rewrite [imaginary]
      exact (contains last ordered (Basic.le_refl _)).2
    rewrite [Turn.Path.indicator_of_nonnegative firstImaginary,
      Turn.Path.indicator_of_nonnegative lastImaginary] at reading
    exact reading
  · apply comparison.traversal.cover.prefix_difference_of_real_nonpositive first last firstInside lastInside ordered
    intro time lower upper
    rewrite [real]
    exact nonpositive (contains time lower upper).2
  · apply comparison.traversal.cover.prefix_difference_of_real_nonpositive first last firstInside lastInside ordered
    intro time lower upper
    rewrite [real]
    exact nonpositive (contains time lower upper).1
  · apply comparison.traversal.cover.prefix_difference_of_real_nonnegative first last firstInside lastInside ordered
    intro time lower upper
    rewrite [real]
    exact (contains time lower upper).2

/-- The same whole original quadrant path reads its independent scanner count from the actual cut endpoints.

Both the positive quadratic parameter and zero exclusion remain in the
original comparison. The complete cover-prefix readback determines its
signed integer, with unchanged raw normalization and endpoint samples.
-/
theorem quadrant_crossings {edge : PolynomialEdge} (comparison : Comparison edge parameter) (entry : Quadrant)
    (contains : ∀ time, comparison.interval.Contains time →
      Quadrant.Contains entry (⟨edge.realPart.eval time, edge.imagPart.eval time⟩ :
        Point Rational)) :
    comparison.traversal.crossings = if entry.val = 3 then
      Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval edge.start)) -
        Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval edge.stop)) else 0 := by
  have actual := comparison.quadrant_prefix_difference entry comparison.interval.lower comparison.interval.upper
    ⟨Basic.le_refl _, comparison.interval.valid⟩ ⟨comparison.interval.valid, Basic.le_refl _⟩ comparison.interval.valid
    (fun time lower upper => contains time ⟨lower, upper⟩)
  rewrite [comparison.traversal.cover.prefix_lower, comparison.traversal.cover.prefix_upper] at actual
  have subtract (value : Int) : value - 0 = value := by cases value <;> rfl
  rewrite [subtract, comparison.start_eq, comparison.stop_eq] at actual
  exact comparison.traversal.crossings_eq.trans actual

/-- A genuine positive whole-path ray equation reads the same retained scan, endpoint phases and open raw index.

The supplied coordinate products concern that original whole cover. They
force its actual crossing rule, while the positive scalar equation identifies
both cached normalized endpoints. The full raw law retains its two original
cut phases before their equality and the resulting zero reading are derived.
-/
theorem positive_ray_readings {edge : PolynomialEdge} (comparison : Comparison edge parameter)
    (direction : Direction parameter) (factor : Rational → Rational)
    (positive : ∀ time, comparison.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, comparison.interval.Contains time →
      value edge parameter time = Pair.scale (factor time) direction.value)
    (imaginary : Bool) (products : CoordinateProducts comparison imaginary) :
    comparison.traversal.initial.direction = direction ∧
      comparison.traversal.terminal.direction = direction ∧
      comparison.traversal.crossings = 0 ∧
      comparison.traversal.turn = Lifted.zero comparison.traversal.positive ∧
      edge.doubledWinding = quarterPhase edge edge.stop - quarterPhase edge edge.start +
        4 * comparison.traversal.crossings ∧
      quarterPhase edge edge.stop = quarterPhase edge edge.start ∧ edge.doubledWinding = 0 := by
  have lower : comparison.interval.Contains comparison.interval.lower := ⟨Basic.le_refl _, comparison.interval.valid⟩
  have upper : comparison.interval.Contains comparison.interval.upper := ⟨comparison.interval.valid, Basic.le_refl _⟩
  have first := comparison.traversal.initial.direction_eq_of_scale _ (positive _ lower) direction (scaled _ lower)
  have last := comparison.traversal.terminal.direction_eq_of_scale _ (positive _ upper) direction (scaled _ upper)
  have closed := last.trans first.symm
  have crossings := comparison.crossings_eq_zero_of_coordinate_products imaginary products closed
  have turn := comparison.turn_eq_zero_of_coordinate_products imaginary products closed
  have raw := comparison.raw_eq
  have phases := comparison.traversal.terminal.quarterPhase_eq_of_direction_eq comparison.traversal.initial closed
  rewrite [comparison.start_eq, comparison.stop_eq] at phases
  have normalized : edge.doubledWinding = 0 := by
    rewrite [phases, crossings] at raw
    exact raw.trans (by ring1)
  exact ⟨first, last, crossings, turn, raw, phases, normalized⟩

end Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
