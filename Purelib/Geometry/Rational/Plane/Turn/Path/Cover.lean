module

import Purelib.Geometry.Rational.Plane.Turn.Path
public import Purelib.Geometry.Rational.Plane.Turn.Path.HalfPlane
public import Purelib.Data.Rat.List.Minimum
public import Purelib.Integration.Partition.Interval
import Purelib.Integration.Partition.Interval.Chain
import Purelib.Data.List.Membership
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Fold
import Purelib.Data.Int.Arithmetic
public import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Data.Sign.Pair.Cut
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Grid.CentralThird
import Purelib.Data.Rat.Bounds.Scale
import Purelib.Data.Rat.Interval.Radius
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic
import Purelib.Polynomial.Dense.Rational.Sign.Interval.Prepare
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Agreement of original geometric covers

Two independently retained whole-path covers may use different original
polynomial owners and different cut partitions. Pointwise coordinate-sign
agreement identifies their geometric crossing sums. Proof-only prefixes
restrict each original cell's endpoint reading without constructing another
strict-sign certificate or replacing either cover.
-/

namespace Purelib.Geometry.Rational.Plane.Turn.Path

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data (Sign)
open Purelib.Geometry.Projective
open Purelib.Algebra.Quadratic (Pair)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data.Sign.Pair
open Purelib.Data.Rat.Sign.Typed.Compatibility.Turn (ofCoordinate_eq_of_mul_pos)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

namespace HalfPlane

/-- Select the target coordinate corresponding to this original half-plane. -/
@[expose] public def reflectedPivot {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (target : PolynomialEdge) :=
  match cell with
  | .imaginary _ | .imaginaryBound _ => target.imagPart
  | .real _ | .realBound _ => target.realPart

/-- A positive reflected scaling preserves the strict whole-cell pivot sign.

The target is evaluated at the original cell's parameters. The original
certificate supplies sign stability, and both target coordinates remain
those of the supplied target edge.
-/
public theorem reflectedPivot_stable {edge target : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (factor : Rational → Rational)
    (positive : ∀ time, interval.Contains time → 0 < factor time)
    (real : ∀ time, interval.Contains time → target.realPart.eval time =
      -(factor time * edge.realPart.eval time))
    (imaginary : ∀ time, interval.Contains time → target.imagPart.eval time =
      factor time * edge.imagPart.eval time)
    {first last : Rational} (firstInside : interval.Contains first) (lastInside : interval.Contains last) :
    0 < (cell.reflectedPivot target).eval first * (cell.reflectedPivot target).eval last := by
  cases cell with
  | imaginary certificate | imaginaryBound certificate =>
      change 0 < target.imagPart.eval first * target.imagPart.eval last
      rewrite [imaginary first firstInside, imaginary last lastInside]
      have stable : 0 < edge.imagPart.eval first * edge.imagPart.eval last :=
        certificate.eval_mul_pos firstInside lastInside
      exact (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (positive first firstInside)
        (positive last lastInside)) stable).trans_eq (by ring1)
  | real certificate | realBound certificate =>
      change 0 < target.realPart.eval first * target.realPart.eval last
      rewrite [real first firstInside, real last lastInside]
      have stable : 0 < edge.realPart.eval first * edge.realPart.eval last :=
        certificate.eval_mul_pos firstInside lastInside
      exact (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (positive first firstInside)
        (positive last lastInside)) stable).trans_eq (by ring1)

/-- Read a supplied original cell's coordinate-axis crossing rule at two parameters.

This endpoint expression does not assert that either parameter lies in the
cell. The proofs below retain those membership conditions separately, and
never promote this reading to a new strict-sign certificate.
-/
private def between {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (first last : Rational) : Int :=
  match cell with
  | .imaginary _ | .imaginaryBound _ => 0
  | .real _ | .realBound _ => Cut.crossing (Sign.ofCoordinate (edge.realPart.eval first)) .zero
      (Sign.ofCoordinate (edge.imagPart.eval first)) (Sign.ofCoordinate (edge.imagPart.eval last))

/-- Equal endpoint parameters give the same cell zero geometric increment. -/
private theorem between_self {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (time : Rational) : cell.between time time = 0 := by
  cases cell with
  | imaginary | imaginaryBound => rfl
  | real | realBound => exact Cut.crossing_self _ _ _

/-- The original full-cell reading is its same endpoint crossing expression. -/
private theorem between_endpoints {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) : cell.between interval.lower interval.upper = cell.crossings := by
  cases cell <;> rfl

/-- The same original strict cell telescopes through any third parameter in its retained interval. -/
private theorem between_add {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) {first middle last : Rational}
    (firstInside : interval.Contains first) (middleInside : interval.Contains middle)
    (_lastInside : interval.Contains last) :
    cell.between first middle + cell.between middle last = cell.between first last := by
  cases cell with
  | imaginary | imaginaryBound => rfl
  | real certificate | realBound certificate =>
      have same : Sign.ofCoordinate (edge.realPart.eval first) = Sign.ofCoordinate (edge.realPart.eval middle) :=
        ofCoordinate_eq_of_mul_pos (certificate.eval_mul_pos firstInside middleInside)
      change Cut.crossing (Sign.ofCoordinate (edge.realPart.eval first)) .zero
          (Sign.ofCoordinate (edge.imagPart.eval first)) (Sign.ofCoordinate (edge.imagPart.eval middle)) +
        Cut.crossing (Sign.ofCoordinate (edge.realPart.eval middle)) .zero
          (Sign.ofCoordinate (edge.imagPart.eval middle)) (Sign.ofCoordinate (edge.imagPart.eval last)) = _
      rewrite [← same]
      exact Cut.crossing_add _ _ _ _ _

/-- Two actual strict cells give the same increment at corresponding endpoints with equal coordinate signs.

The cells can select different strict coordinates. In that case the actual
imaginary strict-sign certificate makes the other cell's endpoint lower
indicators agree. No new certificate is inferred from pointwise nonvanishing.
-/
private theorem between_eq {firstEdge secondEdge : PolynomialEdge} {firstInterval secondInterval : Interval.Bounds}
    (firstCell : HalfPlane firstEdge firstInterval) (secondCell : HalfPlane secondEdge secondInterval)
    {sourceFirst sourceLast targetFirst targetLast : Rational}
    (firstInside : firstInterval.Contains sourceFirst) (lastInside : firstInterval.Contains sourceLast)
    (otherFirst : secondInterval.Contains targetFirst) (otherLast : secondInterval.Contains targetLast)
    (firstSigns : Sign.ofCoordinate (firstEdge.realPart.eval sourceFirst) =
        Sign.ofCoordinate (secondEdge.realPart.eval targetFirst) ∧
      Sign.ofCoordinate (firstEdge.imagPart.eval sourceFirst) =
        Sign.ofCoordinate (secondEdge.imagPart.eval targetFirst))
    (lastSigns : Sign.ofCoordinate (firstEdge.realPart.eval sourceLast) =
        Sign.ofCoordinate (secondEdge.realPart.eval targetLast) ∧
      Sign.ofCoordinate (firstEdge.imagPart.eval sourceLast) =
        Sign.ofCoordinate (secondEdge.imagPart.eval targetLast)) :
    firstCell.between sourceFirst sourceLast = secondCell.between targetFirst targetLast := by
  cases firstCell with
  | imaginary certificate | imaginaryBound certificate =>
      cases secondCell with
      | imaginary | imaginaryBound => rfl
      | real | realBound =>
          have same := ofCoordinate_eq_of_mul_pos (certificate.eval_mul_pos firstInside lastInside)
          have other : Sign.ofCoordinate (secondEdge.imagPart.eval targetFirst) =
              Sign.ofCoordinate (secondEdge.imagPart.eval targetLast) :=
            firstSigns.2.symm.trans (same.trans lastSigns.2)
          change 0 = Cut.crossing _ .zero _ _
          rewrite [other]
          exact (Cut.crossing_self _ _ _).symm
  | real | realBound =>
      cases secondCell with
      | imaginary certificate | imaginaryBound certificate =>
          have same := ofCoordinate_eq_of_mul_pos (certificate.eval_mul_pos otherFirst otherLast)
          have original : Sign.ofCoordinate (firstEdge.imagPart.eval sourceFirst) =
              Sign.ofCoordinate (firstEdge.imagPart.eval sourceLast) :=
            firstSigns.2.trans (same.trans lastSigns.2.symm)
          change Cut.crossing _ .zero _ _ = 0
          rewrite [original]
          exact Cut.crossing_self _ _ _
      | real | realBound =>
          change Cut.crossing _ .zero _ _ = Cut.crossing _ .zero _ _
          rewrite [firstSigns.1, firstSigns.2, lastSigns.2]
          rfl

/-- The same strict cell reads the endpoint lower-indicator difference on the closed right and zero on the left. -/
private theorem between_of_real_sign {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (right : Bool) (first last : Rational)
    (firstInside : interval.Contains first) (lastInside : interval.Contains last)
    (realSign : if right then 0 ≤ edge.realPart.eval first else edge.realPart.eval first ≤ 0) :
    cell.between first last = if right then
      Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval first)) -
        Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval last)) else 0 := by
  cases cell with
  | imaginary certificate | imaginaryBound certificate =>
      have same : Sign.ofCoordinate (edge.imagPart.eval first) = Sign.ofCoordinate (edge.imagPart.eval last) :=
        ofCoordinate_eq_of_mul_pos (certificate.eval_mul_pos firstInside lastInside)
      cases right
      · rfl
      · change 0 = Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval first)) -
          Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval last))
        rewrite [same]
        omega0
  | real certificate | realBound certificate =>
      cases right
      · rcases lt_trichotomy (edge.realPart.eval first) 0 with negative | zero | positive
        · dsimp only [between, Cut.crossing]
          rewrite [Sign.ofCoordinate_of_neg negative]
          rfl
        · exact False.elim (certificate.eval_ne_zero firstInside zero)
        · exact False.elim (positive.not_ge realSign)
      · rcases lt_trichotomy (edge.realPart.eval first) 0 with negative | zero | positive
        · exact False.elim (negative.not_ge realSign)
        · exact False.elim (certificate.eval_ne_zero firstInside zero)
        · dsimp only [between, Cut.crossing]
          rewrite [Sign.ofCoordinate_of_pos positive]
          rfl

end HalfPlane

namespace Cover

/-- Read target-edge crossings on the ordered cells of an original cover.

Each pivot choice and split comes from the supplied source cover, while all
crossing signs are computed from the actual target edge at those endpoints.
-/
@[expose] public def reflectedCrossings {edge : PolynomialEdge} (target : PolynomialEdge)
    {interval : Interval.Bounds} (cover : Cover edge interval) : Int :=
  match cover with
  | .cell (.imaginary _) | .cell (.imaginaryBound _) => 0
  | .cell (.real _) | .cell (.realBound _) =>
      Cut.crossing (Sign.ofCoordinate (target.realPart.eval interval.lower)) .zero
      (Sign.ofCoordinate (target.imagPart.eval interval.lower))
      (Sign.ofCoordinate (target.imagPart.eval interval.upper))
  | .split _ _ _ left right => reflectedCrossings target left + reflectedCrossings target right

/-- Reflecting a nonzero real pivot partitions the two cut contributions. -/
private theorem reflected_crossing_table (real first last : Sign) (nonzero : real ≠ .zero) :
    Cut.crossing (Sign.neg real) .zero first last + Cut.crossing real .zero first last =
      Cut.lowerIndicator first - Cut.lowerIndicator last := by
  cases real with
  | zero => exact (nonzero rfl).elim
  | negative => cases first <;> cases last <;> decide
  | positive => cases first <;> cases last <;> decide

/-- Reflected target crossings and original crossings retain their endpoint correction.

The two pointwise sign relations concern the actual original and target
polynomials on the whole interval. The proof uses the original strict-cell
certificates and telescopes their ordered shared endpoints.
-/
public theorem reflectedCrossings_add {edge target : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval)
    (real : ∀ time, interval.Contains time → Sign.ofCoordinate (target.realPart.eval time) =
      Sign.neg (Sign.ofCoordinate (edge.realPart.eval time)))
    (imaginary : ∀ time, interval.Contains time → Sign.ofCoordinate (target.imagPart.eval time) =
      Sign.ofCoordinate (edge.imagPart.eval time)) :
    cover.reflectedCrossings target + cover.crossings =
      Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval interval.lower)) -
        Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval interval.upper)) := by
  induction cover with
  | @cell interval cell =>
      cases cell with
      | imaginary certificate | imaginaryBound certificate =>
          have same : Sign.ofCoordinate (edge.imagPart.eval interval.lower) =
              Sign.ofCoordinate (edge.imagPart.eval interval.upper) :=
            ofCoordinate_eq_of_mul_pos (certificate.eval_mul_pos
              ⟨Basic.le_refl _, interval.valid⟩ ⟨interval.valid, Basic.le_refl _⟩)
          change 0 + 0 = _
          rewrite [same]
          omega0
      | real certificate | realBound certificate =>
          have nonzero : Sign.ofCoordinate (edge.realPart.eval interval.lower) ≠ .zero :=
            Sign.ofCoordinate_ne_zero_iff.mpr
              (certificate.eval_ne_zero ⟨Basic.le_refl _, interval.valid⟩)
          change Cut.crossing (Sign.ofCoordinate (target.realPart.eval interval.lower)) .zero
            (Sign.ofCoordinate (target.imagPart.eval interval.lower))
            (Sign.ofCoordinate (target.imagPart.eval interval.upper)) +
            Cut.crossing (Sign.ofCoordinate (edge.realPart.eval interval.lower)) .zero
              (Sign.ofCoordinate (edge.imagPart.eval interval.lower))
              (Sign.ofCoordinate (edge.imagPart.eval interval.upper)) = _
          rewrite [real interval.lower ⟨Basic.le_refl _, interval.valid⟩,
            imaginary interval.lower ⟨Basic.le_refl _, interval.valid⟩,
            imaginary interval.upper ⟨interval.valid, Basic.le_refl _⟩]
          exact reflected_crossing_table _ _ _ nonzero
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      have first := leftIH
        (fun time inside => real time ⟨inside.1, inside.2.trans beforeStop.le⟩)
        (fun time inside => imaginary time ⟨inside.1, inside.2.trans beforeStop.le⟩)
      have last := rightIH
        (fun time inside => real time ⟨afterStart.le.trans inside.1, inside.2⟩)
        (fun time inside => imaginary time ⟨afterStart.le.trans inside.1, inside.2⟩)
      change left.reflectedCrossings target + left.crossings =
        Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval interval.lower)) -
          Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval cut)) at first
      change right.reflectedCrossings target + right.crossings =
        Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval cut)) -
          Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval interval.upper)) at last
      change (left.reflectedCrossings target + right.reflectedCrossings target) +
        (left.crossings + right.crossings) = _
      omega0

/-- A retained cover of a genuinely constant original polynomial path has zero actual cut crossings.

The same original cover and every original strict cell remain supplied.
Whole-interval equality of the actual coordinate pairs restricts to both
original children. Equal cell endpoint signs then make each original
cut-crossing rule zero, including the included positive-real axis.
-/
public theorem crossings_constant {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (parameter : Rational)
    (constant : ∀ first last, interval.Contains first → interval.Contains last →
      value edge parameter first = value edge parameter last) : cover.crossings = 0 := by
  revert constant
  induction cover with
  | @cell interval halfPlane =>
      intro constant
      cases halfPlane with
      | imaginary | imaginaryBound => rfl
      | real | realBound =>
          have same := congrArg (fun point : Pair Rational parameter => point.im)
            (constant interval.lower interval.upper ⟨Basic.le_refl _, interval.valid⟩
              ⟨interval.valid, Basic.le_refl _⟩)
          change edge.imagPart.eval interval.lower = edge.imagPart.eval interval.upper at same
          change Cut.crossing _ .zero _ _ = 0
          rewrite [same]
          exact Cut.crossing_self _ _ _
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      intro constant
      have first := leftIH (fun first last firstInside lastInside =>
        constant first last ⟨firstInside.1, firstInside.2.trans beforeStop.le⟩
          ⟨lastInside.1, lastInside.2.trans beforeStop.le⟩)
      have second := rightIH (fun first last firstInside lastInside =>
        constant first last ⟨afterStart.le.trans firstInside.1, firstInside.2⟩
          ⟨afterStart.le.trans lastInside.1, lastInside.2⟩)
      change left.crossings + right.crossings = 0
      rewrite [first, second]
      rfl

/-- Every actual source-cover cut has a retained rational preimage in the corresponding target subinterval.

Only the finite cuts of this same original cover need preimages. Leaves
require none, and the relation asserts no rational inverse or coverage of
other source parameters. Its witnesses are consumed only by proofs; it
does not construct or replace either executable scan or cover.
-/
@[expose] public def CutLift {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (map : Rational → Rational) (lower upper : Rational) : Prop :=
  match cover with
  | .cell _ => True
  | .split cut _ _ left right => ∃ middle,
      lower < middle ∧ middle < upper ∧ map middle = cut ∧
        CutLift left map lower middle ∧ CutLift right map middle upper

/-- Global target preimages for the actual cuts of an original cover.

Each split retains a witness in the same supplied target interval and its
exact image. Leaves require no witnesses; no inverse for other values is
asserted.
-/
@[expose] public def CutPreimages {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (map : Rational → Rational) (target : Interval.Bounds) : Prop :=
  match cover with
  | .cell _ => True
  | .split cut _ _ left right => ∃ middle, target.Contains middle ∧ map middle = cut ∧
      CutPreimages left map target ∧ CutPreimages right map target

/-- Restrict whole-interval exact coverage to the original cover's finite cuts.

Each witness comes from the supplied coverage of the same source interval;
the original split and both original children are retained.
-/
public theorem CutPreimages.ofCoverage {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (map : Rational → Rational) (target : Interval.Bounds)
    (coverage : ∀ time, interval.Contains time → ∃ parameter,
      target.Contains parameter ∧ map parameter = time) : CutPreimages cover map target := by
  have restrict : ∀ {source : Interval.Bounds} (part : Cover edge source),
      (∀ time, source.Contains time → interval.Contains time) → CutPreimages part map target := by
    intro source part
    induction part with
    | cell =>
        intro inside
        exact True.intro
    | @split source cut afterStart beforeStop left right leftIH rightIH =>
        intro inside
        rcases coverage cut (inside cut ⟨afterStart.le, beforeStop.le⟩) with ⟨middle, contained, image⟩
        exact ⟨middle, contained, image,
          leftIH (fun time member => inside time ⟨member.1, member.2.trans beforeStop.le⟩),
          rightIH (fun time member => inside time ⟨afterStart.le.trans member.1, member.2⟩)⟩
  exact restrict cover (fun _ member => member)

/-- Place global exact cut preimages in the recursive intervals of the same cover.

The map is nondecreasing on the original target interval and maps its
endpoints to the original source endpoints. Strict source cuts force their
supplied preimages strictly between the corresponding recursive endpoints.
-/
public theorem CutLift.ofCutPreimages {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (map : Rational → Rational) (target : Interval.Bounds)
    (initial : map target.lower = interval.lower) (terminal : map target.upper = interval.upper)
    (monotone : ∀ first last, target.Contains first → target.Contains last →
      first ≤ last → map first ≤ map last)
    (preimages : CutPreimages cover map target) : CutLift cover map target.lower target.upper := by
  have place : ∀ {source : Interval.Bounds} (part : Cover edge source) (lower upper : Rational),
      target.Contains lower → target.Contains upper → map lower = source.lower →
      map upper = source.upper → CutPreimages part map target → CutLift part map lower upper := by
    intro source part
    induction part with
    | cell =>
        intro lower upper lowerInside upperInside initial terminal preimages
        exact True.intro
    | @split source cut afterStart beforeStop left right leftIH rightIH =>
        intro lower upper lowerInside upperInside initial terminal preimages
        rcases preimages with ⟨middle, middleInside, image, leftPreimages, rightPreimages⟩
        have after : lower < middle := Arithmetic.lt_of_not_ge_direct (by
          intro reversed
          have mapped := monotone middle lower middleInside lowerInside reversed
          rewrite [image, initial] at mapped
          exact afterStart.not_ge mapped)
        have before : middle < upper := Arithmetic.lt_of_not_ge_direct (by
          intro reversed
          have mapped := monotone upper middle upperInside middleInside reversed
          rewrite [terminal, image] at mapped
          exact beforeStop.not_ge mapped)
        exact ⟨middle, after, before, image,
          leftIH lower middle lowerInside middleInside initial image leftPreimages,
          rightIH middle upper middleInside upperInside image terminal rightPreimages⟩
  exact place cover target.lower target.upper ⟨Basic.le_refl _, target.valid⟩
    ⟨target.valid, Basic.le_refl _⟩ initial terminal preimages

/-- The actual rational adjugate lifts every original source-cover cut into its same target interval.

The original matrix has positive determinant and a genuine whole-target
positive denominator. Its actual endpoint images are the original cover
endpoints. Every recursive split uses the matrix's actual rational inverse,
with derived strict brackets and map-back; both original child covers are
retained unchanged. No scan, winding or crossing equality is a premise.
-/
public theorem CutLift.ofParameter {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (matrix : Matrix2 Rational) (positive : 0 < matrix.determinant)
    (target : Interval.Bounds)
    (initial : Homography.Parameter.value matrix target.lower = interval.lower)
    (terminal : Homography.Parameter.value matrix target.upper = interval.upper)
    (domain : ∀ time, target.Contains time → 0 < Homography.Parameter.denominator matrix time) :
    CutLift cover (Homography.Parameter.value matrix) target.lower target.upper := by
  induction cover generalizing target with
  | cell => exact True.intro
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      have lowerDomain := domain target.lower ⟨Basic.le_refl _, target.valid⟩
      have upperDomain := domain target.upper ⟨target.valid, Basic.le_refl _⟩
      have inside : Homography.Parameter.value matrix target.lower < cut ∧
          cut < Homography.Parameter.value matrix target.upper :=
        ⟨initial.trans_lt afterStart, beforeStop.trans_eq terminal.symm⟩
      let middle := Homography.Parameter.value matrix.adjugate cut
      have brackets := Homography.Parameter.inverse_inside matrix target.lower target.upper cut
        positive lowerDomain upperDomain inside
      have inverseDomain := Homography.Parameter.inverse_denominator_positive matrix target.lower target.upper cut
        positive lowerDomain upperDomain ⟨inside.1.le, inside.2.le⟩
      have mapped : Homography.Parameter.value matrix middle = cut :=
        Homography.Parameter.value_adjugate matrix cut positive.ne' inverseDomain.ne'
      have firstDomain (time : Rational) (contained :
          (⟨target.lower, middle, brackets.1.le⟩ : Interval.Bounds).Contains time) :
          0 < Homography.Parameter.denominator matrix time :=
        domain time ⟨contained.1, contained.2.trans brackets.2.le⟩
      have lastDomain (time : Rational) (contained :
          (⟨middle, target.upper, brackets.2.le⟩ : Interval.Bounds).Contains time) :
          0 < Homography.Parameter.denominator matrix time :=
        domain time ⟨brackets.1.le.trans contained.1, contained.2⟩
      exact ⟨middle, brackets.1, brackets.2, mapped,
        leftIH (⟨target.lower, middle, brackets.1.le⟩ : Interval.Bounds) initial mapped firstDomain,
        rightIH (⟨middle, target.upper, brackets.2.le⟩ : Interval.Bounds) mapped terminal lastDomain⟩

/-- Actual source cuts admit finite exact lifts or certified half-plane bridges between rational target parameters.

An interval mapped entirely to one side follows that original child. A
straddling interval either supplies an exact cut preimage or two ordered
rational parameters and a genuine whole-bracket half-plane certificate
for the same original source polynomial. The latter requires no rational
preimage of the cut. All witnesses are proof-only and neither original
cover nor any scanner outcome is replaced.
-/
@[expose] public def CutBridge {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (map : Rational → Rational) (lower upper : Rational) : Prop :=
  match cover with
  | .cell _ => True
  | .split cut _ _ left right =>
      (map upper ≤ cut ∧ CutBridge left map lower upper) ∨
      (cut ≤ map lower ∧ CutBridge right map lower upper) ∨
      (∃ middle, lower ≤ middle ∧ middle ≤ upper ∧ map middle = cut ∧
        CutBridge left map lower middle ∧ CutBridge right map middle upper) ∨
      (∃ (first last : Rational) (valid : map first ≤ map last),
        lower ≤ first ∧ first ≤ last ∧ last ≤ upper ∧ map first ≤ cut ∧ cut ≤ map last ∧
        Nonempty (HalfPlane edge ⟨map first, map last, valid⟩) ∧
        CutBridge left map lower first ∧ CutBridge right map last upper)

/-- Retained exact preimages already provide bridges without any additional half-plane certificate. -/
public theorem CutLift.cutBridge {edge : PolynomialEdge} {interval : Interval.Bounds}
    {cover : Cover edge interval} {map : Rational → Rational} {lower upper : Rational}
    (cuts : CutLift cover map lower upper) : CutBridge cover map lower upper := by
  induction cover generalizing lower upper with
  | cell => exact True.intro
  | split cut afterStart beforeStop left right leftIH rightIH =>
      rcases cuts with ⟨middle, afterLower, beforeUpper, image, leftCuts, rightCuts⟩
      exact .inr (.inr (.inl ⟨middle, afterLower.le, beforeUpper.le, image,
        leftIH leftCuts, rightIH rightCuts⟩))

/-- Adopt a supplied genuine source half-plane on one rational inverse bracket and the two original outer relations. -/
public theorem CutBridge.ofBracket {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cut : Rational) (afterStart : interval.lower < cut) (beforeStop : cut < interval.upper)
    (left : Cover edge ⟨interval.lower, cut, afterStart.le⟩)
    (right : Cover edge ⟨cut, interval.upper, beforeStop.le⟩)
    (map : Rational → Rational) (lower upper first last : Rational)
    (valid : map first ≤ map last)
    (afterLower : lower ≤ first) (ordered : first ≤ last) (beforeUpper : last ≤ upper)
    (firstBefore : map first ≤ cut) (lastAfter : cut ≤ map last)
    (bridge : HalfPlane edge ⟨map first, map last, valid⟩)
    (leftCuts : CutBridge left map lower first) (rightCuts : CutBridge right map last upper) :
    CutBridge (Cover.split cut afterStart beforeStop left right) map lower upper :=
  .inr (.inr (.inr ⟨first, last, valid, afterLower, ordered, beforeUpper,
    firstBefore, lastAfter, ⟨bridge⟩, leftCuts, rightCuts⟩))

/-- Interpret a prefix of the same original cover by its retained cuts and cell endpoint rules.

This mathematical reading consumes the supplied cover unchanged.
A query inside a child follows that original child; it does not scan,
normalize samples, or construct a certificate on a restricted interval.
-/
public def prefixCount {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (time : Rational) : Int :=
  match cover with
  | .cell halfPlane => halfPlane.between interval.lower time
  | .split cut _ _ left right =>
      if time ≤ cut then left.prefixCount time else left.crossings + right.prefixCount time

/-- The actual original lower endpoint has zero prefix increment. -/
public theorem prefix_lower {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) : cover.prefixCount interval.lower = 0 := by
  induction cover with
  | cell halfPlane => exact halfPlane.between_self _
  | split cut afterStart beforeStop left right leftIH rightIH =>
      dsimp only [prefixCount]
      rewrite [ite_eq_left afterStart.le]
      exact leftIH

/-- The actual original upper endpoint reads the complete original cover crossing sum. -/
public theorem prefix_upper {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) : cover.prefixCount interval.upper = cover.crossings := by
  induction cover with
  | cell halfPlane => exact halfPlane.between_endpoints
  | split cut afterStart beforeStop left right leftIH rightIH =>
      dsimp only [prefixCount]
      rewrite [ite_eq_right beforeStop.not_ge, rightIH]
      rfl

/-- A query on the left of an original cut reads the same original left child. -/
private theorem prefix_split_left {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cut : Rational) (afterStart : interval.lower < cut) (beforeStop : cut < interval.upper)
    (left : Cover edge ⟨interval.lower, cut, afterStart.le⟩)
    (right : Cover edge ⟨cut, interval.upper, beforeStop.le⟩)
    (time : Rational) (before : time ≤ cut) :
    (Cover.split cut afterStart beforeStop left right).prefixCount time = left.prefixCount time := by
  dsimp only [prefixCount]
  rewrite [ite_eq_left before]
  rfl

/-- A query on or after an original cut reads the complete left child and the original right prefix.

At the cut itself the executable prefix follows the left child. Its full
endpoint reading and the right child's zero initial reading prove the
same inclusive right formula without changing that executable choice.
-/
private theorem prefix_split_right {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cut : Rational) (afterStart : interval.lower < cut) (beforeStop : cut < interval.upper)
    (left : Cover edge ⟨interval.lower, cut, afterStart.le⟩)
    (right : Cover edge ⟨cut, interval.upper, beforeStop.le⟩)
    (time : Rational) (after : cut ≤ time) :
    (Cover.split cut afterStart beforeStop left right).prefixCount time =
      left.crossings + right.prefixCount time := by
  dsimp only [prefixCount]
  by_cases before : time ≤ cut
  · rewrite [ite_eq_left before]
    have same := Basic.le_antisymm _ _ before after
    subst time
    rewrite [left.prefix_upper, right.prefix_lower]
    omega0
  · rewrite [ite_eq_right before]
    rfl

/-- Closed real-half-plane signs determine the same original cover's restricted prefix difference. -/
private theorem prefix_difference_of_real_sign {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (right : Bool) (first last : Rational)
    (firstInside : interval.Contains first) (lastInside : interval.Contains last) (ordered : first ≤ last)
    (realSign : ∀ time, first ≤ time → time ≤ last →
      if right then 0 ≤ edge.realPart.eval time else edge.realPart.eval time ≤ 0) :
    cover.prefixCount last - cover.prefixCount first = if right then
      Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval first)) -
        Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval last)) else 0 := by
  induction cover generalizing first last with
  | @cell interval cell =>
      have additive := cell.between_add ⟨Basic.le_refl _, interval.valid⟩ firstInside lastInside
      have reading := cell.between_of_real_sign right first last firstInside lastInside
        (realSign first (Basic.le_refl _) ordered)
      change cell.between interval.lower last - cell.between interval.lower first = _
      cases right <;> omega0
  | @split interval cut afterStart beforeStop left rightCover leftIH rightIH =>
      by_cases firstBefore : first ≤ cut
      · by_cases lastBefore : last ≤ cut
        · have reading := leftIH first last ⟨firstInside.1, firstBefore⟩ ⟨lastInside.1, lastBefore⟩
            ordered realSign
          rewrite [prefix_split_left cut afterStart beforeStop left rightCover last lastBefore,
            prefix_split_left cut afterStart beforeStop left rightCover first firstBefore]
          exact reading
        · have cutBeforeLast := Arithmetic.lt_of_not_ge_direct lastBefore
          have firstReading := leftIH first cut ⟨firstInside.1, firstBefore⟩
            ⟨afterStart.le, Basic.le_refl _⟩ firstBefore
            (fun time lower upper => realSign time lower (upper.trans cutBeforeLast.le))
          have lastReading := rightIH cut last ⟨Basic.le_refl _, beforeStop.le⟩
            ⟨cutBeforeLast.le, lastInside.2⟩ cutBeforeLast.le
            (fun time lower upper => realSign time (firstBefore.trans lower) upper)
          rewrite [left.prefix_upper] at firstReading
          rewrite [rightCover.prefix_lower] at lastReading
          change left.crossings - left.prefixCount first = if right then
            Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval first)) -
              Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval cut)) else 0 at firstReading
          change rightCover.prefixCount last - 0 = if right then
            Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval cut)) -
              Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval last)) else 0 at lastReading
          rewrite [prefix_split_right cut afterStart beforeStop left rightCover last cutBeforeLast.le,
            prefix_split_left cut afterStart beforeStop left rightCover first firstBefore]
          cases right
          · change left.crossings - left.prefixCount first = 0 at firstReading
            change rightCover.prefixCount last - 0 = 0 at lastReading
            change left.crossings + rightCover.prefixCount last - left.prefixCount first = 0
            omega0
          · change left.crossings - left.prefixCount first =
              Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval first)) -
                Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval cut)) at firstReading
            change rightCover.prefixCount last - 0 =
              Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval cut)) -
                Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval last)) at lastReading
            change left.crossings + rightCover.prefixCount last - left.prefixCount first =
              Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval first)) -
                Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval last))
            omega0
      · have cutBeforeFirst := Arithmetic.lt_of_not_ge_direct firstBefore
        have cutBeforeLast := cutBeforeFirst.trans_le ordered
        have reading := rightIH first last ⟨cutBeforeFirst.le, firstInside.2⟩
          ⟨cutBeforeLast.le, lastInside.2⟩ ordered realSign
        rewrite [prefix_split_right cut afterStart beforeStop left rightCover last cutBeforeLast.le,
          prefix_split_right cut afterStart beforeStop left rightCover first cutBeforeFirst.le]
        cases right <;> omega0

/-- An original covered subinterval in the closed right half-plane reads its actual endpoint lower-indicator change.

The proof follows the same retained scanner children and their strict
coordinate certificates. No restricted cover, scan, normalization sample
or proposed crossing count is constructed or assumed.
-/
public theorem prefix_difference_of_real_nonnegative {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (first last : Rational)
    (firstInside : interval.Contains first) (lastInside : interval.Contains last) (ordered : first ≤ last)
    (nonnegative : ∀ time, first ≤ time → time ≤ last → 0 ≤ edge.realPart.eval time) :
    cover.prefixCount last - cover.prefixCount first =
      Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval first)) -
        Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval last)) :=
  prefix_difference_of_real_sign cover true first last firstInside lastInside ordered nonnegative

/-- An original covered subinterval in the closed left half-plane has zero positive-real-cut prefix increment.

The actual strict-sign scanner certificates exclude real-coordinate zeros
where needed. The closed sign bound is only a whole-subinterval coordinate
condition, with no candidate winding or new path owner.
-/
public theorem prefix_difference_of_real_nonpositive {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (first last : Rational)
    (firstInside : interval.Contains first) (lastInside : interval.Contains last) (ordered : first ≤ last)
    (nonpositive : ∀ time, first ≤ time → time ≤ last → edge.realPart.eval time ≤ 0) :
    cover.prefixCount last - cover.prefixCount first = 0 :=
  prefix_difference_of_real_sign cover false first last firstInside lastInside ordered nonpositive

/-- Mapped prefix differences inside a supplied original strict cell equal its actual mapped endpoint rule.

The other original cover may introduce cuts anywhere. Induction follows
its actual retained children; a cut inside the two queried parameters is
also inside the supplied reference cell, so its endpoint rules telescope.
-/
private theorem prefix_difference {firstEdge secondEdge : PolynomialEdge}
    {firstInterval secondInterval : Interval.Bounds} (cover : Cover secondEdge secondInterval)
    (cell : HalfPlane firstEdge firstInterval)
    (map : Rational → Rational)
    (first last : Rational) (firstInside : secondInterval.Contains first) (lastInside : secondInterval.Contains last)
    (ordered : first ≤ last)
    (mappedInside : ∀ time, first ≤ time → time ≤ last → firstInterval.Contains (map time))
    (signs : ∀ time, first ≤ time → time ≤ last →
      Sign.ofCoordinate (firstEdge.realPart.eval (map time)) = Sign.ofCoordinate (secondEdge.realPart.eval time) ∧
      Sign.ofCoordinate (firstEdge.imagPart.eval (map time)) = Sign.ofCoordinate (secondEdge.imagPart.eval time)) :
    cover.prefixCount last - cover.prefixCount first = cell.between (map first) (map last) := by
  induction cover generalizing first last with
  | @cell interval other =>
      have additive := other.between_add ⟨Basic.le_refl _, interval.valid⟩ firstInside lastInside
      have same := cell.between_eq other (mappedInside first (Basic.le_refl _) ordered)
        (mappedInside last ordered (Basic.le_refl _)) firstInside lastInside
        (signs first (Basic.le_refl _) ordered) (signs last ordered (Basic.le_refl _))
      change other.between interval.lower last - other.between interval.lower first = _
      omega0
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      by_cases firstBefore : first ≤ cut
      · by_cases lastBefore : last ≤ cut
        · have reading := leftIH first last ⟨firstInside.1, firstBefore⟩ ⟨lastInside.1, lastBefore⟩
            ordered mappedInside signs
          dsimp only [prefixCount]
          rewrite [ite_eq_left lastBefore, ite_eq_left firstBefore]
          exact reading
        · have cutBeforeLast := Arithmetic.lt_of_not_ge_direct lastBefore
          have cutReference := mappedInside cut firstBefore cutBeforeLast.le
          have firstReading := leftIH first cut ⟨firstInside.1, firstBefore⟩
            ⟨afterStart.le, Basic.le_refl _⟩ firstBefore
            (fun time lower upper => mappedInside time lower (upper.trans cutBeforeLast.le))
            (fun time lower upper => signs time lower (upper.trans cutBeforeLast.le))
          have lastReading := rightIH cut last ⟨Basic.le_refl _, beforeStop.le⟩
            ⟨cutBeforeLast.le, lastInside.2⟩ cutBeforeLast.le
            (fun time lower upper => mappedInside time (firstBefore.trans lower) upper)
            (fun time lower upper => signs time (firstBefore.trans lower) upper)
          rewrite [left.prefix_upper] at firstReading
          rewrite [right.prefix_lower] at lastReading
          have additive := cell.between_add (mappedInside first (Basic.le_refl _) ordered)
            cutReference (mappedInside last ordered (Basic.le_refl _))
          dsimp only [prefixCount]
          rewrite [ite_eq_right lastBefore, ite_eq_left firstBefore]
          omega0
      · have cutBeforeFirst := Arithmetic.lt_of_not_ge_direct firstBefore
        have lastBefore : ¬last ≤ cut := fun before => firstBefore (ordered.trans before)
        have reading := rightIH first last ⟨cutBeforeFirst.le, firstInside.2⟩
          ⟨cutBeforeFirst.le.trans ordered, lastInside.2⟩ ordered mappedInside signs
        dsimp only [prefixCount]
        rewrite [ite_eq_right lastBefore, ite_eq_right firstBefore]
        omega0

/-- One original cover's endpoint prefix difference follows any other original subinterval cover. -/
private theorem prefix_difference_cover {firstEdge secondEdge : PolynomialEdge}
    {firstInterval secondInterval : Interval.Bounds} (first : Cover firstEdge firstInterval)
    (second : Cover secondEdge secondInterval)
    (within : ∀ time, firstInterval.Contains time → secondInterval.Contains time)
    (signs : ∀ time, firstInterval.Contains time →
      Sign.ofCoordinate (firstEdge.realPart.eval time) = Sign.ofCoordinate (secondEdge.realPart.eval time) ∧
      Sign.ofCoordinate (firstEdge.imagPart.eval time) = Sign.ofCoordinate (secondEdge.imagPart.eval time)) :
    second.prefixCount firstInterval.upper - second.prefixCount firstInterval.lower = first.crossings := by
  revert within signs
  induction first with
  | @cell interval cell =>
      intro within signs
      exact (second.prefix_difference cell (fun time => time) interval.lower interval.upper
        (within _ ⟨Basic.le_refl _, interval.valid⟩) (within _ ⟨interval.valid, Basic.le_refl _⟩)
        interval.valid (fun _ lower upper => ⟨lower, upper⟩)
        (fun time lower upper => signs time ⟨lower, upper⟩)).trans
        cell.between_endpoints
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      intro within signs
      have firstReading := leftIH
        (fun time inside => within time ⟨inside.1, inside.2.trans beforeStop.le⟩)
        (fun time inside => signs time ⟨inside.1, inside.2.trans beforeStop.le⟩)
      have lastReading := rightIH
        (fun time inside => within time ⟨afterStart.le.trans inside.1, inside.2⟩)
        (fun time inside => signs time ⟨afterStart.le.trans inside.1, inside.2⟩)
      change second.prefixCount cut - second.prefixCount interval.lower = left.crossings at firstReading
      change second.prefixCount interval.upper - second.prefixCount cut = right.crossings at lastReading
      change second.prefixCount interval.upper - second.prefixCount interval.lower = left.crossings + right.crossings
      omega0

/-- The original target prefix follows a source cover whose finite cuts have actual mapped preimages. -/
private theorem prefix_difference_cutLift {firstEdge secondEdge : PolynomialEdge}
    {firstInterval secondInterval : Interval.Bounds} (first : Cover firstEdge firstInterval)
    (second : Cover secondEdge secondInterval) (map : Rational → Rational)
    (lower upper : Rational) (lowerInside : secondInterval.Contains lower)
    (upperInside : secondInterval.Contains upper) (ordered : lower ≤ upper)
    (initial : map lower = firstInterval.lower) (terminal : map upper = firstInterval.upper)
    (monotone : ∀ first last, secondInterval.Contains first → secondInterval.Contains last →
      first ≤ last → map first ≤ map last)
    (signs : ∀ time, secondInterval.Contains time →
      Sign.ofCoordinate (firstEdge.realPart.eval (map time)) = Sign.ofCoordinate (secondEdge.realPart.eval time) ∧
      Sign.ofCoordinate (firstEdge.imagPart.eval (map time)) = Sign.ofCoordinate (secondEdge.imagPart.eval time))
    (cuts : CutLift first map lower upper) :
    second.prefixCount upper - second.prefixCount lower = first.crossings := by
  induction first generalizing lower upper with
  | @cell interval cell =>
      have mappedInside (time : Rational) (after : lower ≤ time) (before : time ≤ upper) :
          interval.Contains (map time) := by
        have timeInside : secondInterval.Contains time :=
          ⟨lowerInside.1.trans after, before.trans upperInside.2⟩
        have lowerBound := monotone lower time lowerInside timeInside after
        have upperBound := monotone time upper timeInside upperInside before
        rewrite [initial] at lowerBound
        rewrite [terminal] at upperBound
        exact ⟨lowerBound, upperBound⟩
      have reading := second.prefix_difference cell map lower upper lowerInside upperInside ordered mappedInside
        (fun time after before => signs time ⟨lowerInside.1.trans after, before.trans upperInside.2⟩)
      rewrite [initial, terminal] at reading
      exact reading.trans cell.between_endpoints
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      rcases cuts with ⟨middle, afterLower, beforeUpper, image, leftCuts, rightCuts⟩
      have middleInside : secondInterval.Contains middle :=
        ⟨lowerInside.1.trans afterLower.le, beforeUpper.le.trans upperInside.2⟩
      have firstReading := leftIH lower middle lowerInside middleInside afterLower.le initial image leftCuts
      have lastReading := rightIH middle upper middleInside upperInside beforeUpper.le image terminal rightCuts
      change second.prefixCount upper - second.prefixCount lower = left.crossings + right.crossings
      omega0

/-- Original prefix differences agree through finite exact cuts and genuinely certified inverse brackets.

Both queried mapped endpoints stay in the same original source-cover
interval. At a bracket, the two independent covers are compared against
the same supplied original half-plane certificate, then their outer
prefix differences telescope. No inverse at the enclosed source cut is
required and no restricted certificate is constructed.
-/
private theorem prefix_difference_cutBridge {firstEdge secondEdge : PolynomialEdge}
    {firstInterval secondInterval : Interval.Bounds} (first : Cover firstEdge firstInterval)
    (second : Cover secondEdge secondInterval) (map : Rational → Rational)
    (lower upper : Rational) (lowerInside : secondInterval.Contains lower)
    (upperInside : secondInterval.Contains upper) (ordered : lower ≤ upper)
    (initial : firstInterval.Contains (map lower)) (terminal : firstInterval.Contains (map upper))
    (monotone : ∀ first last, secondInterval.Contains first → secondInterval.Contains last →
      first ≤ last → map first ≤ map last)
    (signs : ∀ time, secondInterval.Contains time →
      Sign.ofCoordinate (firstEdge.realPart.eval (map time)) = Sign.ofCoordinate (secondEdge.realPart.eval time) ∧
      Sign.ofCoordinate (firstEdge.imagPart.eval (map time)) = Sign.ofCoordinate (secondEdge.imagPart.eval time))
    (cuts : CutBridge first map lower upper) :
    second.prefixCount upper - second.prefixCount lower =
      first.prefixCount (map upper) - first.prefixCount (map lower) := by
  induction first generalizing lower upper with
  | @cell interval cell =>
      have mappedInside (time : Rational) (after : lower ≤ time) (before : time ≤ upper) :
          interval.Contains (map time) := by
        have inside : secondInterval.Contains time :=
          ⟨lowerInside.1.trans after, before.trans upperInside.2⟩
        exact ⟨initial.1.trans (monotone lower time lowerInside inside after),
          (monotone time upper inside upperInside before).trans terminal.2⟩
      have reading := second.prefix_difference cell map lower upper lowerInside upperInside ordered mappedInside
        (fun time after before => signs time ⟨lowerInside.1.trans after, before.trans upperInside.2⟩)
      have additive := cell.between_add ⟨Basic.le_refl _, interval.valid⟩ initial terminal
      change _ = cell.between interval.lower (map upper) - cell.between interval.lower (map lower)
      omega0
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      have imagesOrdered := monotone lower upper lowerInside upperInside ordered
      rcases cuts with ⟨upperBefore, leftCuts⟩ | ⟨lowerAfter, rightCuts⟩ | exactCut | bracket
      · have lowerBefore := imagesOrdered.trans upperBefore
        have reading := leftIH lower upper lowerInside upperInside ordered
          ⟨initial.1, lowerBefore⟩ ⟨terminal.1, upperBefore⟩ leftCuts
        rewrite [prefix_split_left _ _ _ _ _ _ upperBefore, prefix_split_left _ _ _ _ _ _ lowerBefore]
        exact reading
      · have upperAfter := lowerAfter.trans imagesOrdered
        have reading := rightIH lower upper lowerInside upperInside ordered
          ⟨lowerAfter, initial.2⟩ ⟨upperAfter, terminal.2⟩ rightCuts
        rewrite [prefix_split_right _ _ _ _ _ _ upperAfter, prefix_split_right _ _ _ _ _ _ lowerAfter]
        omega0
      · rcases exactCut with ⟨middle, afterLower, beforeUpper, image, leftCuts, rightCuts⟩
        have middleInside : secondInterval.Contains middle :=
          ⟨lowerInside.1.trans afterLower, beforeUpper.trans upperInside.2⟩
        have lowerBefore := monotone lower middle lowerInside middleInside afterLower
        have upperAfter := monotone middle upper middleInside upperInside beforeUpper
        rewrite [image] at lowerBefore upperAfter
        have leftReading := leftIH lower middle lowerInside middleInside afterLower
          ⟨initial.1, lowerBefore⟩ (by rewrite [image]; exact ⟨afterStart.le, Basic.le_refl _⟩) leftCuts
        have rightReading := rightIH middle upper middleInside upperInside beforeUpper
          (by rewrite [image]; exact ⟨Basic.le_refl _, beforeStop.le⟩) ⟨upperAfter, terminal.2⟩ rightCuts
        rewrite [image, left.prefix_upper] at leftReading
        rewrite [image, right.prefix_lower] at rightReading
        rewrite [prefix_split_left _ _ _ _ _ _ lowerBefore, prefix_split_right _ _ _ _ _ _ upperAfter]
        omega0
      · rcases bracket with ⟨a, b, valid, afterLower, orderedBracket, beforeUpper,
          aBefore, bAfter, ⟨bridge⟩, leftCuts, rightCuts⟩
        have aInside : secondInterval.Contains a :=
          ⟨lowerInside.1.trans afterLower, (orderedBracket.trans beforeUpper).trans upperInside.2⟩
        have bInside : secondInterval.Contains b :=
          ⟨(lowerInside.1.trans afterLower).trans orderedBracket, beforeUpper.trans upperInside.2⟩
        have lowerA := monotone lower a lowerInside aInside afterLower
        have bUpper := monotone b upper bInside upperInside beforeUpper
        have lowerBefore := lowerA.trans aBefore
        have upperAfter := bAfter.trans bUpper
        have aSource : interval.Contains (map a) :=
          ⟨initial.1.trans lowerA, aBefore.trans beforeStop.le⟩
        have bSource : interval.Contains (map b) :=
          ⟨afterStart.le.trans bAfter, bUpper.trans terminal.2⟩
        have leftReading := leftIH lower a lowerInside aInside afterLower
          ⟨initial.1, lowerBefore⟩ ⟨aSource.1, aBefore⟩ leftCuts
        have rightReading := rightIH b upper bInside upperInside beforeUpper
          ⟨bAfter, bSource.2⟩ ⟨upperAfter, terminal.2⟩ rightCuts
        have targetMiddle := second.prefix_difference bridge map a b aInside bInside orderedBracket
          (fun time after before => by
            have inside : secondInterval.Contains time :=
              ⟨aInside.1.trans after, before.trans bInside.2⟩
            exact ⟨monotone a time aInside inside after, monotone time b inside bInside before⟩)
          (fun time after before => signs time ⟨aInside.1.trans after, before.trans bInside.2⟩)
        have sourceMiddle := (Cover.split cut afterStart beforeStop left right).prefix_difference
          bridge (fun time => time) (map a) (map b) aSource bSource valid
          (fun _ after before => ⟨after, before⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
        rewrite [prefix_split_left _ _ _ _ _ _ aBefore, prefix_split_right _ _ _ _ _ _ bAfter] at sourceMiddle
        rewrite [prefix_split_left _ _ _ _ _ _ lowerBefore, prefix_split_right _ _ _ _ _ _ upperAfter]
        omega0

/-- Independent original crossing sums agree under a nondecreasing map with finite certified inverse brackets.

The additional geometric obligation is the supplied original half-plane
certificate on every actual mapped bracket. This finite relation neither
asserts that arbitrary brackets can be found nor extracts a rational
inverse of a source cut. Original endpoint and internal-cut readings
telescope before any Cauchy-index normalization is used.
-/
public theorem crossings_eq_of_cutBridge {firstEdge secondEdge : PolynomialEdge}
    {firstInterval secondInterval : Interval.Bounds} (first : Cover firstEdge firstInterval)
    (second : Cover secondEdge secondInterval) (map : Rational → Rational)
    (initial : map secondInterval.lower = firstInterval.lower)
    (terminal : map secondInterval.upper = firstInterval.upper)
    (monotone : ∀ first last, secondInterval.Contains first → secondInterval.Contains last →
      first ≤ last → map first ≤ map last)
    (signs : ∀ time, secondInterval.Contains time →
      Sign.ofCoordinate (firstEdge.realPart.eval (map time)) = Sign.ofCoordinate (secondEdge.realPart.eval time) ∧
      Sign.ofCoordinate (firstEdge.imagPart.eval (map time)) = Sign.ofCoordinate (secondEdge.imagPart.eval time))
    (cuts : CutBridge first map secondInterval.lower secondInterval.upper) : second.crossings = first.crossings := by
  have reading := first.prefix_difference_cutBridge second map secondInterval.lower secondInterval.upper
    ⟨Basic.le_refl _, secondInterval.valid⟩ ⟨secondInterval.valid, Basic.le_refl _⟩ secondInterval.valid
    (by rewrite [initial]; exact ⟨Basic.le_refl _, firstInterval.valid⟩)
    (by rewrite [terminal]; exact ⟨firstInterval.valid, Basic.le_refl _⟩) monotone signs cuts
  rewrite [terminal, initial, second.prefix_upper, second.prefix_lower,
    first.prefix_upper, first.prefix_lower] at reading
  omega0

/-- Original independent covers agree under a nondecreasing map with actual finite preimages of the source cuts.

Monotonicity and actual endpoint images derive containment in every source
leaf. The target keeps its unrelated original cut tree. Its prefix rules
telescope through the supplied finite cut witnesses; no rational inverse
at other parameters, reconstructed certificate, scan or raw-index equality
is used.
-/
public theorem crossings_eq_of_cutLift {firstEdge secondEdge : PolynomialEdge}
    {firstInterval secondInterval : Interval.Bounds} (first : Cover firstEdge firstInterval)
    (second : Cover secondEdge secondInterval) (map : Rational → Rational)
    (initial : map secondInterval.lower = firstInterval.lower)
    (terminal : map secondInterval.upper = firstInterval.upper)
    (monotone : ∀ first last, secondInterval.Contains first → secondInterval.Contains last →
      first ≤ last → map first ≤ map last)
    (signs : ∀ time, secondInterval.Contains time →
      Sign.ofCoordinate (firstEdge.realPart.eval (map time)) = Sign.ofCoordinate (secondEdge.realPart.eval time) ∧
      Sign.ofCoordinate (firstEdge.imagPart.eval (map time)) = Sign.ofCoordinate (secondEdge.imagPart.eval time))
    (cuts : CutLift first map secondInterval.lower secondInterval.upper) : second.crossings = first.crossings := by
  have reading := first.prefix_difference_cutLift second map secondInterval.lower secondInterval.upper
    ⟨Basic.le_refl _, secondInterval.valid⟩ ⟨secondInterval.valid, Basic.le_refl _⟩ secondInterval.valid
    initial terminal monotone signs cuts
  rewrite [second.prefix_upper, second.prefix_lower] at reading
  omega0

/-- The same retained target prefix reads a reflected original source cover in the opposite signed order. -/
private theorem prefix_difference_reflected {firstEdge secondEdge : PolynomialEdge}
    {firstInterval secondInterval : Interval.Bounds} (first : Cover firstEdge firstInterval)
    (second : Cover secondEdge secondInterval) (origin lower upper : Rational)
    (lowerInside : secondInterval.Contains lower) (upperInside : secondInterval.Contains upper)
    (ordered : lower ≤ upper) (initial : origin - upper = firstInterval.lower)
    (terminal : origin - lower = firstInterval.upper)
    (signs : ∀ time, secondInterval.Contains time →
      Sign.ofCoordinate (firstEdge.realPart.eval (origin - time)) =
        Sign.ofCoordinate (secondEdge.realPart.eval time) ∧
      Sign.ofCoordinate (firstEdge.imagPart.eval (origin - time)) =
        Sign.ofCoordinate (secondEdge.imagPart.eval time)) :
    second.prefixCount upper - second.prefixCount lower = -first.crossings := by
  induction first generalizing lower upper with
  | @cell interval cell =>
      have mappedInside (time : Rational) (after : lower ≤ time) (before : time ≤ upper) :
          interval.Contains (origin - time) :=
        ⟨initial ▸ Arithmetic.sub_le_sub_left_direct before origin,
          terminal ▸ Arithmetic.sub_le_sub_left_direct after origin⟩
      have reading := second.prefix_difference cell (fun time => origin - time) lower upper
        lowerInside upperInside ordered mappedInside
        (fun time after before => signs time ⟨lowerInside.1.trans after, before.trans upperInside.2⟩)
      have reversed := cell.between_add ⟨Basic.le_refl _, interval.valid⟩
        ⟨interval.valid, Basic.le_refl _⟩ ⟨Basic.le_refl _, interval.valid⟩
      rewrite [terminal, initial] at reading
      rewrite [cell.between_endpoints, cell.between_self] at reversed
      change second.prefixCount upper - second.prefixCount lower = -cell.crossings
      omega0
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      let middle := origin - cut
      have reflectedLower : origin - interval.upper = lower := by rewrite [← terminal]; ring1
      have reflectedUpper : origin - interval.lower = upper := by rewrite [← initial]; ring1
      have afterLower : lower < middle :=
        reflectedLower.symm.trans_lt (Arithmetic.sub_lt_sub_left_direct beforeStop origin)
      have beforeUpper : middle < upper :=
        (Arithmetic.sub_lt_sub_left_direct afterStart origin).trans_eq reflectedUpper
      have middleInside : secondInterval.Contains middle :=
        ⟨lowerInside.1.trans afterLower.le, beforeUpper.le.trans upperInside.2⟩
      have image : origin - middle = cut := by dsimp only [middle]; ring1
      have originalLeft := leftIH middle upper middleInside upperInside beforeUpper.le initial image
      have originalRight := rightIH lower middle lowerInside middleInside afterLower.le image terminal
      change second.prefixCount upper - second.prefixCount lower = -(left.crossings + right.crossings)
      omega0

/-- Two actual covers have opposite geometric crossings under genuine reflected coordinate signs.

Both polynomial owners, strict cell payloads and independent cut trees
remain supplied. Each original source cut has its exact reflected
preimage; structural prefix telescoping reverses the child order without
constructing another cover or scan. Axis endpoints retain their original
half-open cut convention.
-/
public theorem crossings_eq_neg_of_reflected_signs {firstEdge secondEdge : PolynomialEdge}
    {firstInterval secondInterval : Interval.Bounds} (first : Cover firstEdge firstInterval)
    (second : Cover secondEdge secondInterval) (origin : Rational)
    (initial : origin - secondInterval.lower = firstInterval.upper)
    (terminal : origin - secondInterval.upper = firstInterval.lower)
    (signs : ∀ time, secondInterval.Contains time →
      Sign.ofCoordinate (firstEdge.realPart.eval (origin - time)) =
        Sign.ofCoordinate (secondEdge.realPart.eval time) ∧
      Sign.ofCoordinate (firstEdge.imagPart.eval (origin - time)) =
        Sign.ofCoordinate (secondEdge.imagPart.eval time)) : second.crossings = -first.crossings := by
  have reading := first.prefix_difference_reflected second origin secondInterval.lower secondInterval.upper
    ⟨Basic.le_refl _, secondInterval.valid⟩ ⟨secondInterval.valid, Basic.le_refl _⟩ secondInterval.valid
    terminal initial signs
  rewrite [second.prefix_upper, second.prefix_lower] at reading
  omega0

/-- Independently retained covers with equal pointwise coordinate signs have equal actual geometric crossings.

Both original polynomial owners, all strict whole-cell witnesses and both
cut trees remain unchanged. Prefix differences on a common original cell
telescope through every actual split, including axes and cut endpoints.
This geometric agreement uses no raw Cauchy-index or proposed winding.
-/
public theorem crossings_eq_of_signs {firstEdge secondEdge : PolynomialEdge}
    {firstInterval secondInterval : Interval.Bounds}
    (first : Cover firstEdge firstInterval) (second : Cover secondEdge secondInterval)
    (interval_eq : firstInterval = secondInterval)
    (signs : ∀ time, firstInterval.Contains time →
      Sign.ofCoordinate (firstEdge.realPart.eval time) = Sign.ofCoordinate (secondEdge.realPart.eval time) ∧
      Sign.ofCoordinate (firstEdge.imagPart.eval time) = Sign.ofCoordinate (secondEdge.imagPart.eval time)) :
    first.crossings = second.crossings := by
  cases interval_eq
  have reading := first.prefix_difference_cover second (fun _ inside => inside) signs
  rewrite [second.prefix_upper, second.prefix_lower] at reading
  omega0

/-- A constant original real-coordinate sign reads this retained cover through its original semantic prefix laws.

The existing closed-half-plane prefix theorem supplies the actual crossing
rule. Uniform sign agreement derives its coordinate bound without a new
strict certificate, cover, scanner or endpoint normalization.
-/
public theorem crossings_eq_of_real_sign {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (real : Sign)
    (signs : ∀ time, interval.Contains time → Sign.ofCoordinate (edge.realPart.eval time) = real) :
    cover.crossings = Cut.crossing real .zero (Sign.ofCoordinate (edge.imagPart.eval interval.lower))
      (Sign.ofCoordinate (edge.imagPart.eval interval.upper)) := by
  cases real with
  | negative =>
      have reading := cover.prefix_difference_of_real_nonpositive interval.lower interval.upper
        ⟨Basic.le_refl _, interval.valid⟩ ⟨interval.valid, Basic.le_refl _⟩ interval.valid
        (fun time lower upper => by
          apply Arithmetic.le_of_not_gt_direct
          intro positive
          have same := signs time ⟨lower, upper⟩
          rewrite [Sign.ofCoordinate_of_pos positive] at same
          cases same)
      rewrite [cover.prefix_upper, cover.prefix_lower] at reading
      change cover.crossings = 0
      omega0
  | zero =>
      have reading := cover.prefix_difference_of_real_nonpositive interval.lower interval.upper
        ⟨Basic.le_refl _, interval.valid⟩ ⟨interval.valid, Basic.le_refl _⟩ interval.valid
        (fun time lower upper => by
          apply Arithmetic.le_of_not_gt_direct
          intro positive
          have same := signs time ⟨lower, upper⟩
          rewrite [Sign.ofCoordinate_of_pos positive] at same
          cases same)
      rewrite [cover.prefix_upper, cover.prefix_lower] at reading
      change cover.crossings = 0
      omega0
  | positive =>
      have reading := cover.prefix_difference_of_real_nonnegative interval.lower interval.upper
        ⟨Basic.le_refl _, interval.valid⟩ ⟨interval.valid, Basic.le_refl _⟩ interval.valid
        (fun time lower upper => by
          apply Arithmetic.le_of_not_gt_direct
          intro negative
          have same := signs time ⟨lower, upper⟩
          rewrite [Sign.ofCoordinate_of_neg negative] at same
          cases same)
      rewrite [cover.prefix_upper, cover.prefix_lower] at reading
      change cover.crossings = Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval interval.lower)) -
        Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval interval.upper))
      omega0

/-- A constant original imaginary-coordinate sign makes this same retained cover crossing-free.

The original strict cells remain the nonzero certificates. Uniform sign
agreement supplies only their endpoint reading; it is never promoted to a
successful conservative whole-interval strict-sign check.
-/
public theorem crossings_eq_zero_of_imaginary_sign {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (imaginary : Sign)
    (signs : ∀ time, interval.Contains time → Sign.ofCoordinate (edge.imagPart.eval time) = imaginary) :
    cover.crossings = 0 := by
  revert signs
  induction cover with
  | @cell interval cell =>
      intro signs
      cases cell with
      | imaginary certificate | imaginaryBound certificate => rfl
      | real certificate | realBound certificate =>
          change Cut.crossing _ .zero _ _ = 0
          rewrite [signs _ ⟨Basic.le_refl _, interval.valid⟩, signs _ ⟨interval.valid, Basic.le_refl _⟩]
          exact Cut.crossing_self _ _ _
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      intro signs
      have first := leftIH (fun time inside => signs time ⟨inside.1, inside.2.trans beforeStop.le⟩)
      have last := rightIH (fun time inside => signs time ⟨afterStart.le.trans inside.1, inside.2⟩)
      change left.crossings + right.crossings = 0
      exact (congrArg₂ Int.add first last).trans (by decide)

section Leaves

open Purelib.Integration
open Purelib.Data.List
open Purelib.Data.Rat.List

/-- One original covered leaf retains its actual endpoint bounds and the same whole-cell half-plane payload. -/
public abbrev Leaf (edge : PolynomialEdge) :=
  (interval : Interval.Bounds) × HalfPlane edge interval

namespace Leaf

/-- Read a retained leaf's same two rational endpoints as an original oriented integration interval. -/
@[expose] public def interval {edge : PolynomialEdge} (leaf : Leaf edge) :
    Partition.Interval := ⟨leaf.1.lower, leaf.1.upper⟩

end Leaf

/-- Materialize ordered leaf bounds while retaining every original half-plane success payload.

The original typed match reads the root bounds and retained split cuts to
materialize each interval index. No original interval-pointer reuse is
asserted. Every half-plane payload and child cover remains original; no
scanner or half-plane checker is rerun.
-/
public def leaves {edge : PolynomialEdge} {interval : Interval.Bounds} (cover : Cover edge interval) :
    List (Leaf edge) :=
  match cover with
  | .cell halfPlane => [⟨interval, halfPlane⟩]
  | .split _ _ _ left right => leaves left ++ leaves right

/-- A retained original cover leaf adopts the same supplied half-plane payload and displayed endpoint bounds. -/
public theorem leaves_cell {edge : PolynomialEdge} {interval : Interval.Bounds}
    (halfPlane : HalfPlane edge interval) : leaves (.cell halfPlane) = [⟨interval, halfPlane⟩] :=
  Eq.trans rfl rfl

/-- An actual original split materializes its same left leaf occurrences before its retained right occurrences. -/
public theorem leaves_split {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cut : Rational) (afterStart : interval.lower < cut) (beforeStop : cut < interval.upper)
    (left : Cover edge ⟨interval.lower, cut, afterStart.le⟩)
    (right : Cover edge ⟨cut, interval.upper, beforeStop.le⟩) :
    leaves (.split cut afterStart beforeStop left right) = left.leaves ++ right.leaves :=
  Eq.trans rfl rfl

/-- Every original finite cover retains at least one actual half-plane leaf.

Structural recursion follows the original nonempty cell or both actual
children of a split. This counts the retained occurrences without a second
scan or an enumeration of polynomial signs.
-/
public theorem leaves_length_pos {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) : 0 < cover.leaves.length := by
  induction cover with
  | cell =>
      rewrite [leaves_cell]
      change 0 < (1 : Nat)
      decide
  | split cut afterStart beforeStop left right leftIH rightIH =>
      rewrite [leaves_split, Append.length_append]
      omega0

/-- Every actual leaf's endpoints lie inside the original retained whole-cover bounds. -/
public theorem leaves_bounds {edge : PolynomialEdge} {interval : Interval.Bounds} (cover : Cover edge interval) :
    ∀ leaf ∈ cover.leaves, interval.lower ≤ leaf.1.lower ∧ leaf.1.upper ≤ interval.upper := by
  induction cover with
  | @cell interval halfPlane =>
      intro leaf member
      rewrite [leaves_cell] at member
      have same : leaf = ⟨interval, halfPlane⟩ :=
        (Membership.mem_cons.mp member).resolve_right (fun impossible => by nomatch impossible)
      cases same
      exact ⟨Basic.le_refl _, Basic.le_refl _⟩
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      intro leaf member
      rewrite [leaves_split] at member
      rcases Membership.mem_append.mp member with first | last
      · have actual := leftIH leaf first
        exact ⟨actual.1, actual.2.trans beforeStop.le⟩
      · have actual := rightIH leaf last
        exact ⟨afterStart.le.trans actual.1, actual.2⟩

/-- Every parameter in the original whole cover belongs to one of its actual retained closed leaves.

The original split decides which displayed child contains the parameter.
The witness belongs to the same ordered leaf list; no new certificate,
subdivision or scanner is constructed, including at a shared split cut.
-/
public theorem leaves_contains {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) {time : Rational} (inside : interval.Contains time) :
    ∃ leaf ∈ cover.leaves, leaf.1.Contains time := by
  induction cover with
  | @cell interval halfPlane =>
      exact ⟨⟨interval, halfPlane⟩, List.Mem.head [], inside⟩
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      cases Basic.le_total time cut with
      | inl beforeCut =>
          obtain ⟨leaf, member, contained⟩ := leftIH ⟨inside.1, beforeCut⟩
          refine ⟨leaf, ?_, contained⟩
          rewrite [leaves_split]
          exact Membership.mem_append.mpr (Or.inl member)
      | inr afterCut =>
          obtain ⟨leaf, member, contained⟩ := rightIH ⟨afterCut, inside.2⟩
          refine ⟨leaf, ?_, contained⟩
          rewrite [leaves_split]
          exact Membership.mem_append.mpr (Or.inr member)

/-- The minimum of the same displayed original leaf-floor readings is genuinely positive.

The supplied list retains its exact equation to the original strict
certificates. Only proof transport reads that equation; the minimum is
computed by the existing finite rational-list operation.
-/
public theorem leaves_floor_positive {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (floors : List Rational)
    (floorsOriginal : floors = cover.leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor)) :
    0 < Minimum.positiveMinimum floors := by
  apply Minimum.positiveMinimum_pos
  intro floor member
  rewrite [floorsOriginal] at member
  obtain ⟨leaf, _, original⟩ := Map.mem_map.mp member
  exact original ▸ leaf.2.pivotCertificate.squaredFloor_pos

/-- The same cached leaf-floor minimum bounds the original cleared norm throughout the entire retained cover.

A parameter uses an actual containing leaf of the same cover. The retained
minimum is below that leaf's original strict floor, which bounds the full
parameter-one norm. No floor, cover, path or scanner is recomputed.
-/
public theorem norm_one_lower {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (floors : List Rational)
    (floorsOriginal : floors = cover.leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor))
    {time : Rational} (inside : interval.Contains time) :
    Minimum.positiveMinimum floors ≤ (value edge 1 time).norm := by
  obtain ⟨leaf, member, contained⟩ := cover.leaves_contains inside
  have retained : leaf.2.pivotCertificate.squaredFloor ∈ floors := by
    rewrite [floorsOriginal]
    exact Map.mem_map_of_mem member
  exact (Minimum.positiveMinimum_le_of_mem retained).trans (leaf.2.norm_one_lower contained)

/-- The same original ordered leaves form their genuine endpoint chain from the retained root start to its finish. -/
public theorem leaves_chain {edge : PolynomialEdge} {interval : Interval.Bounds} (cover : Cover edge interval) :
    Partition.Interval.Chain interval.lower interval.upper
      (cover.leaves.map Leaf.interval) := by
  induction cover with
  | @cell interval halfPlane =>
      change Partition.Interval.Chain interval.lower interval.upper [⟨_, _⟩]
      exact .cons (.nil _)
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      rewrite [leaves_split, Map.map_append]
      exact leftIH.append rightIH

/-- The original leaf payloads' signed crossing readings sum to the same retained whole-cover crossing count. -/
public theorem leaves_crossings {edge : PolynomialEdge} {interval : Interval.Bounds} (cover : Cover edge interval) :
    (cover.leaves.map (fun leaf => leaf.2.crossings)).foldr Int.add 0 = cover.crossings := by
  induction cover with
  | @cell interval halfPlane =>
      change halfPlane.crossings + 0 = halfPlane.crossings
      exact _root_.Int.add_zero _
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      rewrite [leaves_split, Map.map_append]
      exact (@Fold.sum_append Int Int.instAdd ⟨0⟩
        Purelib.Data.Int.Arithmetic.zero_add Purelib.Data.Int.Arithmetic.add_assoc _ _).trans
        (congrArg₂ Int.add leftIH rightIH)

end Leaves

section CoordinateFloor

open Purelib
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational
open Purelib.Data.Rat.Grid

/-- A refined original interval has a strict selected-coordinate certificate below its floor budget. -/
private def coordinateCell {edge : PolynomialEdge} {root interval : Interval.Bounds}
    (imaginary : Bool) (floor : Rational)
    (squared : ∀ time, root.Contains time → floor ≤
      (if imaginary then edge.imagPart else edge.realPart).eval time ^ 2)
    (refines : interval.Refines root) (proper : interval.lower < interval.upper)
    (widthSmall : interval.upper - interval.lower < min 1
      (floor / (Bounds.Lipschitz.denseEvalSqLipschitzBound
        (if imaginary then edge.imagPart else edge.realPart) root + 1))) :
    Cover edge interval := by
  let p := if imaginary then edge.imagPart else edge.realPart
  let slope := Bounds.Lipschitz.denseEvalSqLipschitzBound p root
  have radius : Interval.Radius.sampleRadiusSq interval interval.lower < floor / (slope + 1) :=
    Interval.Radius.Partition.radius_lt_of_width_lt proper widthSmall
  have slopeNonnegative : 0 ≤ slope := (Bounds.Lipschitz.denseHornerSqBounds_nonneg p root).2
  have rootMargin : slope * Interval.Radius.sampleRadiusSq interval interval.lower < floor :=
    Data.Rat.Bounds.Scale.coefficient_mul_lt_of_radius_lt_div_add_one slopeNonnegative
      (Interval.Radius.sampleRadiusSq_nonneg interval) radius
  have localLe := Bounds.Lipschitz.denseEvalSqLipschitzBound_le_of_refines p refines
  have lowerInside : root.Contains interval.lower := ⟨refines.1, interval.valid.trans refines.2⟩
  have margin : Bounds.Lipschitz.denseEvalSqLipschitzBound p interval *
      Interval.Radius.sampleRadiusSq interval interval.lower < p.eval interval.lower ^ 2 :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct localLe
      (Interval.Radius.sampleRadiusSq_nonneg interval)).trans_lt
        (rootMargin.trans_le (squared interval.lower lowerInside))
  have certificate : Dense.Rational.Sign.Interval.Basic.Certificate p interval :=
    ⟨interval.lower, ⟨le_rfl, interval.valid⟩, margin⟩
  cases imaginary with
  | false => exact .cell (.real certificate)
  | true => exact .cell (.imaginary certificate)

/-- Central-third refinement tests each selected-coordinate margin before splitting.

A successful test retains its actual certificate. The supplied depth still
ensures that every remaining branch terminates in a certified leaf. A retained
Horner fold is reused when the interval square bound is unchanged, and a
retained lower-endpoint evaluation is passed to the left child. That actual
value can pay a leaf using the retained whole-interval slope.
-/
private def coordinateAtDepth {edge : PolynomialEdge} {root : Interval.Bounds}
    (imaginary : Bool) (floor : Rational)
    (squared : ∀ time, root.Contains time → floor ≤
      (if imaginary then edge.imagPart else edge.realPart).eval time ^ 2)
    (fuel : Nat) (interval : Interval.Bounds)
    (refines : interval.Refines root) (proper : interval.lower < interval.upper)
    (sufficient : (2 / 3 : Rational) ^ fuel * (interval.upper - interval.lower) < min 1
      (floor / (Bounds.Lipschitz.denseEvalSqLipschitzBound
        (if imaginary then edge.imagPart else edge.realPart) root + 1)))
    (rootSlope : Rational)
    (rootSlopeOriginal : rootSlope = Bounds.Lipschitz.denseEvalSqLipschitzBound
      (if imaginary then edge.imagPart else edge.realPart) root)
    (value : Rational)
    (valueOriginal : value = (if imaginary then edge.imagPart else edge.realPart).eval interval.lower)
    (cacheInterval : Interval.Bounds) (cache : Polynomial.Bounds.Horner)
    (cacheOriginal : cache = Bounds.Lipschitz.denseHornerSqBounds
      (if imaginary then edge.imagPart else edge.realPart) cacheInterval) :
    Cover edge interval := open Purelib.Algebra.Field in by
  let radius := floor / (Bounds.Lipschitz.denseEvalSqLipschitzBound
    (if imaginary then edge.imagPart else edge.realPart) root + 1)
  induction fuel generalizing interval value cacheInterval cache with
  | zero =>
      exact coordinateCell imaginary floor squared refines proper
        (by
            simpa only [pow_zero, Fraction.Field.one_mul]
              using sufficient)
  | succ fuel inductionHypothesis =>
      let p := if imaginary then edge.imagPart else edge.realPart
      let sampleRadius := Interval.Radius.sampleRadiusSq interval interval.lower
      if paid : rootSlope * sampleRadius < value ^ 2 then
        have localLe := Bounds.Lipschitz.denseEvalSqLipschitzBound_le_of_refines p refines
        have margin : Bounds.Lipschitz.denseEvalSqLipschitzBound p interval * sampleRadius <
            p.eval interval.lower ^ 2 := by
          apply (Arithmetic.mul_le_mul_of_nonneg_right_direct localLe
            (Interval.Radius.sampleRadiusSq_nonneg interval)).trans_lt
          simpa only [rootSlopeOriginal, valueOriginal] using paid
        have certificate : Dense.Rational.Sign.Interval.Basic.Certificate p interval :=
          ⟨interval.lower, ⟨le_rfl, interval.valid⟩, margin⟩
        cases imaginary with
        | false => exact .cell (.real certificate)
        | true => exact .cell (.imaginary certificate)
      else
        let p := if imaginary then edge.imagPart else edge.realPart
        let bounds := if interval.squareBound = cacheInterval.squareBound then cache
          else Bounds.Lipschitz.denseHornerSqBounds p interval
        have boundsOriginal : bounds = Bounds.Lipschitz.denseHornerSqBounds p interval := by
          dsimp only [bounds]
          split
          next equal =>
            rw [cacheOriginal]
            unfold Bounds.Lipschitz.denseHornerSqBounds
            rw [equal]
          next => rfl
        let allowance := bounds.slope * Interval.Radius.sampleRadiusSq interval interval.lower
        match Dense.Rational.Sign.Interval.Prepare.certificateFromCaches?
            p interval bounds boundsOriginal value valueOriginal allowance rfl with
        | some certificate =>
            cases imaginary with
            | false => exact .cell (.real certificate)
            | true => exact .cell (.imaginary certificate)
        | none =>
            let cut := CentralThird.centralLower
              interval.lower interval.upper
            have cutBounds := CentralThird.centralBounds proper
            have cutLower : interval.lower < cut := by
              simpa only [cut] using cutBounds.1
            have cutUpper : cut < interval.upper := by
              exact (by simpa only [cut] using cutBounds.2.1.trans cutBounds.2.2)
            let leftInterval : Interval.Bounds :=
              { lower := interval.lower
                upper := cut
                valid := cutLower.le }
            let rightInterval : Interval.Bounds :=
              { lower := cut
                upper := interval.upper
                valid := cutUpper.le }
            have leftRefines : leftInterval.Refines root :=
              ⟨refines.1, cutUpper.le.trans refines.2⟩
            have rightRefines : rightInterval.Refines root :=
              ⟨refines.1.trans cutLower.le, refines.2⟩
            have widthPositive : 0 < interval.upper - interval.lower :=
              Arithmetic.sub_pos_direct proper
            have leftContraction :
                leftInterval.upper - leftInterval.lower ≤
                  (2 / 3 : Rational) *
                    (interval.upper - interval.lower) := by
              dsimp only [leftInterval, cut]
              simp only [CentralThird.centralLower,
                Fraction.Arithmetic.normalizedAdd_eq,
                Fraction.Arithmetic.normalizedDiv_eq,
                Fraction.Arithmetic.normalizedSub_eq]
              have scaled :=
                Arithmetic.mul_le_mul_of_nonneg_right_direct
                  (show (1 / 3 : Rational) ≤ 2 / 3 by decide)
                  widthPositive.le
              calc
                interval.lower + (interval.upper - interval.lower) / 3 -
                      interval.lower =
                    (1 / 3 : Rational) *
                      (interval.upper - interval.lower) := by
                  rw [ExplicitField.div_eq_mul_inv,
                    ExplicitField.div_eq_mul_inv]
                  ring1
                _ ≤ (2 / 3 : Rational) *
                      (interval.upper - interval.lower) := scaled
            have rightContraction :
                rightInterval.upper - rightInterval.lower =
                  (2 / 3 : Rational) *
                    (interval.upper - interval.lower) := by
              dsimp only [rightInterval, cut]
              simp only [CentralThird.centralLower,
                Fraction.Arithmetic.normalizedAdd_eq,
                Fraction.Arithmetic.normalizedDiv_eq,
                Fraction.Arithmetic.normalizedSub_eq]
              have scaled : (3 : Rational) *
                  ((interval.upper - interval.lower) / 3) =
                    interval.upper - interval.lower := by
                rw [Fraction.Field.mul_comm]
                exact Fraction.Field.div_mul_cancel_of_ne
                  (interval.upper - interval.lower) 3 (by decide)
              rw [CentralThird.sub_add_eq_twice_of_three_mul
                interval.lower interval.upper
                ((interval.upper - interval.lower) / 3) scaled]
              rw [ExplicitField.div_eq_mul_inv,
                ExplicitField.div_eq_mul_inv]
              ring1
            have powerNonnegative : 0 ≤ (2 / 3 : Rational) ^ fuel :=
              Arithmetic.pow_nonneg_direct (by decide) fuel
            have leftSufficient : (2 / 3 : Rational) ^ fuel *
                (leftInterval.upper - leftInterval.lower) <
                  min 1 radius := by
              calc
                (2 / 3 : Rational) ^ fuel *
                    (leftInterval.upper - leftInterval.lower) ≤
                    (2 / 3 : Rational) ^ fuel *
                      ((2 / 3 : Rational) *
                        (interval.upper - interval.lower)) :=
                  Arithmetic.mul_le_mul_of_nonneg_left_direct
                    leftContraction powerNonnegative
                _ = (2 / 3 : Rational) ^ Nat.succ fuel *
                    (interval.upper - interval.lower) := by
                  rw [pow_succ]
                  ring1
                _ < min 1 radius :=
                  sufficient
            have rightSufficient : (2 / 3 : Rational) ^ fuel *
                (rightInterval.upper - rightInterval.lower) <
                  min 1 radius := by
              rw [rightContraction]
              calc
                (2 / 3 : Rational) ^ fuel *
                    ((2 / 3 : Rational) *
                      (interval.upper - interval.lower)) =
                    (2 / 3 : Rational) ^ Nat.succ fuel *
                      (interval.upper - interval.lower) := by
                  rw [pow_succ]
                  ring1
                _ < min 1 radius :=
                  sufficient
            exact .split cut cutLower cutUpper
              (inductionHypothesis leftInterval leftRefines cutLower leftSufficient value valueOriginal
                interval bounds boundsOriginal)
              (inductionHypothesis rightInterval rightRefines cutUpper rightSufficient (p.eval cut) rfl
                interval bounds boundsOriginal)

/-- Cover an original polynomial edge using a positive square floor for one selected coordinate.

The original edge and interval are retained at every cell. The supplied
floor pays a finite central-third depth using only the selected coordinate's
Lipschitz bound. Successful endpoint margin tests stop subdivision early,
and each leaf stores its actual endpoint sign certificate.
-/
public def ofCoordinateFloor {edge : PolynomialEdge} {root : Interval.Bounds}
    (imaginary : Bool) (floor : Rational) (positive : 0 < floor)
    (squared : ∀ time, root.Contains time → floor ≤
      (if imaginary then edge.imagPart else edge.realPart).eval time ^ 2)
    (proper : root.lower < root.upper) : Cover edge root := open Purelib.Algebra.Field in by
  let p := if imaginary then edge.imagPart else edge.realPart
  let slope := Bounds.Lipschitz.denseEvalSqLipschitzBound p root
  let radius := floor / (slope + 1)
  have slopeNonnegative : 0 ≤ slope := (Bounds.Lipschitz.denseHornerSqBounds_nonneg p root).2
  have denominatorPositive : 0 < slope + 1 := by
    have shifted := Arithmetic.add_lt_add_left_direct (show (0 : Rational) < 1 by decide) slope
    rewrite [add_zero] at shifted
    exact slopeNonnegative.trans_lt shifted
  have radiusPositive : 0 < radius := Fraction.Order.Field.div_pos_direct positive denominatorPositive
  let leafWidth := min 1 radius
  have leafWidthPositive : 0 < leafWidth := Fraction.Order.Basic.lt_min (by decide) radiusPositive
  let depth := Data.Rat.Geometric.Depth.geometricDepth (root.upper - root.lower) (leafWidth / 2)
  have geometric : (2 / 3 : Rational) ^ depth * (root.upper - root.lower) ≤ leafWidth / 2 := by
    simpa only [depth] using Data.Rat.Geometric.Depth.geometricDepth_sufficient
      (width := root.upper - root.lower) (epsilon := leafWidth / 2)
      (Arithmetic.sub_pos_direct proper).le
      (Fraction.Order.Field.div_pos_direct leafWidthPositive (by decide))
  have halfBelow : leafWidth / 2 < leafWidth := by
    have scaled := Arithmetic.mul_lt_mul_of_pos_right_direct
      (show (1 / 2 : Rational) < 1 by decide) leafWidthPositive
    rw [ExplicitField.div_eq_mul_inv]
    have halfInverse : (2 : Rational)⁻¹ = 1 / 2 := by
      rw [ExplicitField.div_eq_mul_inv]
      exact (Fraction.Field.one_mul _).symm
    rw [halfInverse]
    simpa only [Fraction.Field.mul_comm, Fraction.Field.one_mul] using scaled
  exact coordinateAtDepth imaginary floor squared depth root ⟨le_rfl, le_rfl⟩ proper
    (by simpa only [leafWidth, radius, slope, p] using geometric.trans_lt halfBelow)
    slope rfl (p.eval root.lower) rfl root (Bounds.Lipschitz.denseHornerSqBounds p root) rfl

end CoordinateFloor

end Cover

namespace Traversal

/-- The actual retained scanner count vanishes on a genuinely constant whole original path.

The actual cached cover and its original crossing readback are consumed
without another scan or normalization. The premise asserts original
coordinate constancy, rather than a desired count or lifted displacement.
-/
public theorem crossings_of_constant {edge : PolynomialEdge} {interval : Interval.Bounds}
    (path : Traversal edge parameter interval)
    (constant : ∀ first last, interval.Contains first → interval.Contains last →
      value edge parameter first = value edge parameter last) : path.crossings = 0 :=
  path.crossings_eq.trans (path.cover.crossings_constant parameter constant)

/-- The same genuine constant original traversal has zero signed lifted displacement.

Original endpoint samples identify their actual common direction, and the
same cover independently gives crossing zero. Neither endpoint agreement
alone nor a proposed winding value supplies this displacement.
-/
public theorem turn_of_constant {edge : PolynomialEdge} {interval : Interval.Bounds}
    (path : Traversal edge parameter interval)
    (constant : ∀ first last, interval.Contains first → interval.Contains last →
      value edge parameter first = value edge parameter last) : path.turn = Lifted.zero path.positive := by
  have closed := path.turn_of_closed_values
    (constant interval.upper interval.lower ⟨interval.valid, Basic.le_refl _⟩
      ⟨Basic.le_refl _, interval.valid⟩)
  exact closed.trans (congrArg (Lifted.integerTurns path.positive) (path.crossings_of_constant constant))

end Traversal

end Purelib.Geometry.Rational.Plane.Turn.Path
