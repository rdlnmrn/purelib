module

public import Purelib.Geometry.Rational.Plane.Turn.Path
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Sector
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Original geometric covers with one actual imaginary cut

An actual coordinate sign relation identifies a retained rational parameter
at which the imaginary coordinate vanishes. Strict whole-cell witnesses
exclude cells crossing that parameter on the wrong real half-axis. The
original cached geometric crossing sum therefore telescopes, or is zero
when the actual cut lies on the negative real axis. No raw index or proposed
integer is an input, and the original cover and samples are retained.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data.Rat.Sign.Typed.Compatibility
open Purelib.Data.Rat.Sign.Typed.Compatibility.Turn (ofCoordinate_eq_of_mul_pos)
open Purelib.Data.Rat.Fraction.Order

/-- Read the imaginary sign of one actual rational cut with the supplied increasing or decreasing orientation. -/
@[expose] def cutSign (reverseImaginary : Bool) (cut time : Rational) : Sign :=
  Sign.ofCoordinate (if reverseImaginary then -(time - cut) else time - cut)

/-- Either original imaginary orientation has zero sign at its actual retained cut parameter. -/
theorem cutSign_at_cut (reverseImaginary : Bool) (cut : Rational) : cutSign reverseImaginary cut cut = .zero := by
  have zero : cut - cut = 0 := by ring1
  cases reverseImaginary <;> dsimp only [cutSign] <;> rewrite [zero] <;> rfl

/-- Endpoint imaginary signs agree when the actual retained interval excludes the sole rational cut. -/
private theorem cutSign_eq_of_outside (reverseImaginary : Bool) (cut : Rational) (interval : Interval.Bounds)
    (outside : ¬interval.Contains cut) :
    cutSign reverseImaginary cut interval.lower = cutSign reverseImaginary cut interval.upper := by
  have same : Sign.ofCoordinate (interval.lower - cut) = Sign.ofCoordinate (interval.upper - cut) := by
    by_cases afterLower : interval.lower ≤ cut
    · have beforeUpper : ¬cut ≤ interval.upper := fun beforeUpper => outside ⟨afterLower, beforeUpper⟩
      have upperBefore := Arithmetic.lt_of_not_ge_direct beforeUpper
      have lowerBefore := interval.valid.trans_lt upperBefore
      exact (Sign.ofCoordinate_of_neg (Arithmetic.sub_neg_direct lowerBefore)).trans
        (Sign.ofCoordinate_of_neg (Arithmetic.sub_neg_direct upperBefore)).symm
    · have lowerAfter := Arithmetic.lt_of_not_ge_direct afterLower
      have upperAfter := lowerAfter.trans_le interval.valid
      exact (Sign.ofCoordinate_of_pos (Arithmetic.sub_pos_direct lowerAfter)).trans
        (Sign.ofCoordinate_of_pos (Arithmetic.sub_pos_direct upperAfter)).symm
  cases reverseImaginary with
  | false => exact same
  | true =>
      change Sign.ofCoordinate (-(interval.lower - cut)) = Sign.ofCoordinate (-(interval.upper - cut))
      rewrite [Sign.ofCoordinate_neg, Sign.ofCoordinate_neg]
      exact congrArg Sign.neg same

/-- The actual original endpoint signs agree through their same sole-cut relation when that cut is outside the cell. -/
private theorem imaginary_signs_of_outside {edge : PolynomialEdge} {interval : Interval.Bounds}
    (reverseImaginary : Bool) (cut : Rational)
    (signs : ∀ time, interval.Contains time →
      Sign.ofCoordinate (edge.imagPart.eval time) = cutSign reverseImaginary cut time)
    (outside : ¬interval.Contains cut) :
    Sign.ofCoordinate (edge.imagPart.eval interval.lower) = Sign.ofCoordinate (edge.imagPart.eval interval.upper) :=
  (signs interval.lower ⟨Basic.le_refl _, interval.valid⟩).trans
    ((cutSign_eq_of_outside reverseImaginary cut interval outside).trans
      (signs interval.upper ⟨interval.valid, Basic.le_refl _⟩).symm)

namespace HalfPlane

/-- The original strict cell counts its actual positive-real cut by the change of original endpoint lower indicators.

The whole-cell certificate is consumed unchanged. The actual imaginary sign
relation supplies the sole cut, and the positive original real value there
excludes a straddling cell in the negative real half-plane.
-/
theorem crossings_of_positiveCut {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (reverseImaginary : Bool) (cut : Rational)
    (signs : ∀ time, interval.Contains time →
      Sign.ofCoordinate (edge.imagPart.eval time) = cutSign reverseImaginary cut time)
    (realPositive : 0 < edge.realPart.eval cut) :
    cell.crossings = Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval interval.lower)) -
      Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval interval.upper)) := by
  cases cell with
  | imaginary certificate | imaginaryBound certificate =>
      have same := ofCoordinate_eq_of_mul_pos (certificate.eval_mul_pos
        ⟨Basic.le_refl _, interval.valid⟩ ⟨interval.valid, Basic.le_refl _⟩)
      change Sign.ofCoordinate (edge.imagPart.eval interval.lower) =
        Sign.ofCoordinate (edge.imagPart.eval interval.upper) at same
      rewrite [same]
      change 0 = _ - _
      omega0
  | real certificate | realBound certificate =>
      rcases lt_trichotomy (edge.realPart.eval interval.lower) 0 with negative | zero | positive
      · have outside : ¬interval.Contains cut := by
          intro inside
          have same := certificate.eval_mul_pos ⟨Basic.le_refl _, interval.valid⟩ inside
          have opposite := Arithmetic.mul_neg_of_neg_of_pos_direct negative realPositive
          exact lt_asymm same opposite
        have same := imaginary_signs_of_outside reverseImaginary cut signs outside
        dsimp only [crossings]
        rewrite [Sign.ofCoordinate_of_neg negative]
        change 0 = _ - _
        rewrite [same]
        omega0
      · exact (certificate.eval_ne_zero ⟨Basic.le_refl _, interval.valid⟩ zero).elim
      · dsimp only [crossings, Cut.crossing]
        rewrite [Sign.ofCoordinate_of_pos positive]
        rfl

/-- An original strict cell has no positive-real-cut crossings when its actual sole imaginary cut is on the negative
axis. -/
theorem crossings_of_negativeCut {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (reverseImaginary : Bool) (cut : Rational)
    (signs : ∀ time, interval.Contains time →
      Sign.ofCoordinate (edge.imagPart.eval time) = cutSign reverseImaginary cut time)
    (realNegative : edge.realPart.eval cut < 0) : cell.crossings = 0 := by
  cases cell with
  | imaginary _ | imaginaryBound _ => rfl
  | real certificate | realBound certificate =>
      rcases lt_trichotomy (edge.realPart.eval interval.lower) 0 with negative | zero | positive
      · dsimp only [crossings]
        rewrite [Sign.ofCoordinate_of_neg negative]
        rfl
      · exact (certificate.eval_ne_zero ⟨Basic.le_refl _, interval.valid⟩ zero).elim
      · have outside : ¬interval.Contains cut := by
          intro inside
          have same := certificate.eval_mul_pos ⟨Basic.le_refl _, interval.valid⟩ inside
          have opposite := Arithmetic.mul_neg_of_pos_of_neg_direct positive realNegative
          exact lt_asymm same opposite
        have same := imaginary_signs_of_outside reverseImaginary cut signs outside
        dsimp only [crossings, Cut.crossing]
        rewrite [Sign.ofCoordinate_of_pos positive]
        change _ - _ = 0
        rewrite [same]
        omega0

end HalfPlane

namespace Cover

/-- A retained cover in the closed upper imaginary half-plane has no positive-real-cut crossings. -/
theorem crossings_of_imaginary_nonnegative {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval)
    (nonnegative : ∀ time, interval.Contains time → 0 ≤ edge.imagPart.eval time) : cover.crossings = 0 := by
  revert nonnegative
  induction cover with
  | @cell interval halfPlane =>
      intro nonnegative
      cases halfPlane with
      | imaginary _ | imaginaryBound _ => rfl
      | real _ | realBound _ =>
          dsimp only [crossings, HalfPlane.crossings, Cut.crossing]
          rewrite [indicator_of_nonnegative (nonnegative interval.lower ⟨Basic.le_refl _, interval.valid⟩),
            indicator_of_nonnegative (nonnegative interval.upper ⟨interval.valid, Basic.le_refl _⟩)]
          cases Sign.ofCoordinate (edge.realPart.eval interval.lower) <;> rfl
  | @split interval middle afterStart beforeStop left right leftIH rightIH =>
      intro nonnegative
      have first := leftIH (fun time inside => nonnegative time ⟨inside.1, inside.2.trans beforeStop.le⟩)
      have second := rightIH (fun time inside => nonnegative time ⟨afterStart.le.trans inside.1, inside.2⟩)
      dsimp only [crossings]
      rewrite [first, second]
      rfl

/-- The lower arc's included initial axis has indicator zero, followed by indicator one. -/
private def lowerArcIndicator (start time : Rational) : Int := if time = start then 0 else 1

/-- Away from the terminal axis, the actual lower-arc imaginary sign reads that same endpoint indicator.

The original initial imaginary value is zero and each strict interior value
is negative. The retained parameter bounds exclude the terminal value.
-/
private theorem lowerArc_indicator {edge : PolynomialEdge} {root : Interval.Bounds}
    (startZero : edge.imagPart.eval root.lower = 0)
    (negative : ∀ time, root.lower < time → time < root.upper → edge.imagPart.eval time < 0)
    {time : Rational} (inside : root.Contains time) (notStop : time ≠ root.upper) :
    Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval time)) = lowerArcIndicator root.lower time := by
  by_cases start : time = root.lower
  · rewrite [start, startZero]
    dsimp only [lowerArcIndicator]
    rewrite [ite_eq_left (Eq.refl root.lower)]
    rfl
  · have afterStart := lt_of_le_of_ne inside.1 (Ne.symm start)
    have beforeStop := lt_of_le_of_ne inside.2 notStop
    rewrite [indicator_of_negative (negative time afterStart beforeStop)]
    dsimp only [lowerArcIndicator]
    rewrite [ite_eq_right start]
    rfl

/-- Each original strict lower-arc cell reads the difference of the same actual endpoint indicators.

The cell retains its original strict-sign certificate and refines the same
root interval. Actual positive initial and negative terminal real readings
exclude the wrong axis from each strict cell.
-/
private theorem lowerArc_cell {edge : PolynomialEdge} {root interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (refines : interval.Refines root)
    (startZero : edge.imagPart.eval root.lower = 0) (startPositive : 0 < edge.realPart.eval root.lower)
    (stopNegative : edge.realPart.eval root.upper < 0)
    (negative : ∀ time, root.lower < time → time < root.upper → edge.imagPart.eval time < 0) :
    cell.crossings = lowerArcIndicator root.lower interval.lower - lowerArcIndicator root.lower interval.upper := by
  have lowerInside : interval.Contains interval.lower := ⟨Basic.le_refl _, interval.valid⟩
  have upperInside : interval.Contains interval.upper := ⟨interval.valid, Basic.le_refl _⟩
  cases cell with
  | imaginary certificate | imaginaryBound certificate =>
      have lowerNotStart : interval.lower ≠ root.lower := by
        intro same
        exact certificate.eval_ne_zero lowerInside (same.symm ▸ startZero)
      have upperNotStart : interval.upper ≠ root.lower := by
        intro same
        exact certificate.eval_ne_zero upperInside (same.symm ▸ startZero)
      dsimp only [HalfPlane.crossings, lowerArcIndicator]
      rewrite [ite_eq_right lowerNotStart, ite_eq_right upperNotStart]
      rfl
  | real certificate | realBound certificate =>
      rcases lt_trichotomy (edge.realPart.eval interval.lower) 0 with lowerNegative | lowerZero | lowerPositive
      · have notStart (time : Rational) (inside : interval.Contains time) : time ≠ root.lower := by
          intro same
          have stable := certificate.eval_mul_pos lowerInside inside
          rewrite [same] at stable
          exact lt_asymm stable (Arithmetic.mul_neg_of_neg_of_pos_direct lowerNegative startPositive)
        dsimp only [HalfPlane.crossings, Cut.crossing, lowerArcIndicator]
        rewrite [Sign.ofCoordinate_of_neg lowerNegative, ite_eq_right (notStart _ lowerInside),
          ite_eq_right (notStart _ upperInside)]
        rfl
      · exact (certificate.eval_ne_zero lowerInside lowerZero).elim
      · have notStop (time : Rational) (inside : interval.Contains time) : time ≠ root.upper := by
          intro same
          have stable := certificate.eval_mul_pos lowerInside inside
          rewrite [same] at stable
          exact lt_asymm stable (Arithmetic.mul_neg_of_pos_of_neg_direct lowerPositive stopNegative)
        dsimp only [HalfPlane.crossings, Cut.crossing]
        rewrite [Sign.ofCoordinate_of_pos lowerPositive]
        change Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval interval.lower)) -
          Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval interval.upper)) = _
        rewrite [lowerArc_indicator startZero negative ⟨refines.1, interval.valid.trans refines.2⟩
            (notStop _ lowerInside),
          lowerArc_indicator startZero negative ⟨refines.1.trans interval.valid, refines.2⟩ (notStop _ upperInside)]
        rfl

/-- Every retained original lower-arc cover telescopes through the same endpoint indicators.

The root coordinate laws remain fixed while each actual child keeps its
original endpoints, strict cell witnesses and refinement bounds.
-/
private theorem lowerArc_crossings {edge : PolynomialEdge} (root : Interval.Bounds)
    {interval : Interval.Bounds} (cover : Cover edge interval) (refines : interval.Refines root)
    (startZero : edge.imagPart.eval root.lower = 0) (startPositive : 0 < edge.realPart.eval root.lower)
    (stopNegative : edge.realPart.eval root.upper < 0)
    (negative : ∀ time, root.lower < time → time < root.upper → edge.imagPart.eval time < 0) :
    cover.crossings = lowerArcIndicator root.lower interval.lower - lowerArcIndicator root.lower interval.upper := by
  induction cover with
  | cell halfPlane => exact lowerArc_cell halfPlane refines startZero startPositive stopNegative negative
  | @split interval middle afterStart beforeStop left right leftIH rightIH =>
      have first := leftIH ⟨refines.1, beforeStop.le.trans refines.2⟩
      have second := rightIH ⟨refines.1.trans afterStart.le, refines.2⟩
      change left.crossings = lowerArcIndicator root.lower interval.lower - lowerArcIndicator root.lower middle at first
      change right.crossings =
        lowerArcIndicator root.lower middle - lowerArcIndicator root.lower interval.upper at second
      dsimp only [crossings]
      rewrite [first, second]
      omega0

/-- An actual clockwise lower arc from the positive axis to the negative real half-plane counts minus one cut.

The original finite cover and all its strict whole-cell witnesses remain
inputs. Actual coordinate signs determine its integer independently of the
raw index or a supplied winding. The initial positive axis uses the original
included-cut convention.
-/
theorem crossings_of_lowerArc {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (startZero : edge.imagPart.eval interval.lower = 0)
    (startPositive : 0 < edge.realPart.eval interval.lower) (stopNegative : edge.realPart.eval interval.upper < 0)
    (negative : ∀ time, interval.lower < time → time < interval.upper → edge.imagPart.eval time < 0) :
    cover.crossings = -1 := by
  have different : interval.upper ≠ interval.lower := by
    intro same
    rewrite [same] at stopNegative
    exact lt_asymm startPositive stopNegative
  have actual := lowerArc_crossings interval cover ⟨Basic.le_refl _, Basic.le_refl _⟩
    startZero startPositive stopNegative negative
  dsimp only [lowerArcIndicator] at actual
  rewrite [ite_eq_left (Eq.refl interval.lower), ite_eq_right different] at actual
  exact actual

/-- Every retained original cell and interior parameter telescope to the original positive-cut endpoint indicators.

The actual imaginary sign relation and positive original real value at the
sole cut determine the count. The proof reads the original geometric cover,
preserving all cells and cuts independently of the raw Cauchy reading.
-/
theorem crossings_of_positiveCut {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (reverseImaginary : Bool) (cut : Rational)
    (signs : ∀ time, interval.Contains time →
      Sign.ofCoordinate (edge.imagPart.eval time) = cutSign reverseImaginary cut time)
    (realPositive : 0 < edge.realPart.eval cut) :
    cover.crossings = Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval interval.lower)) -
      Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval interval.upper)) := by
  revert signs
  induction cover with
  | cell halfPlane =>
      intro signs
      exact halfPlane.crossings_of_positiveCut reverseImaginary cut signs realPositive
  | @split interval middle afterStart beforeStop left right leftIH rightIH =>
      intro signs
      have first := leftIH (fun time inside => signs time ⟨inside.1, inside.2.trans beforeStop.le⟩)
      have second := rightIH (fun time inside => signs time ⟨afterStart.le.trans inside.1, inside.2⟩)
      change left.crossings = Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval interval.lower)) -
        Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval middle)) at first
      change right.crossings = Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval middle)) -
        Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval interval.upper)) at second
      dsimp only [crossings]
      rewrite [first, second]
      omega0

/-- Every actual cell of the retained cover has zero crossings when its sole imaginary cut lies on the negative axis. -/
theorem crossings_of_negativeCut {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (reverseImaginary : Bool) (cut : Rational)
    (signs : ∀ time, interval.Contains time →
      Sign.ofCoordinate (edge.imagPart.eval time) = cutSign reverseImaginary cut time)
    (realNegative : edge.realPart.eval cut < 0) : cover.crossings = 0 := by
  revert signs
  induction cover with
  | cell halfPlane =>
      intro signs
      exact halfPlane.crossings_of_negativeCut reverseImaginary cut signs realNegative
  | @split interval middle afterStart beforeStop left right leftIH rightIH =>
      intro signs
      have first := leftIH (fun time inside => signs time ⟨inside.1, inside.2.trans beforeStop.le⟩)
      have second := rightIH (fun time inside => signs time ⟨afterStart.le.trans inside.1, inside.2⟩)
      dsimp only [crossings]
      rewrite [first, second]
      rfl

end Cover

end Purelib.Geometry.Rational.Plane.Turn.Path
