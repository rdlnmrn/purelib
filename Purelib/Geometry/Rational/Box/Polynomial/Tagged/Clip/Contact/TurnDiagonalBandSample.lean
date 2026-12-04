module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.TurnDiagonalBand
import Purelib.Data.Rat.Interval.Harmonic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The original sampled contour and true nonlinear roots in the same shrinking sector band -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactTurn.SectorBand

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket lower_le_midpoint midpoint_le_upper lower_lt_midpoint)
open Interval.Bisection renaming midpoint → rootMidpoint
open Interval.ConvexCombination (segmentParameter segmentParameter_bounds segmentParameter_interpolates)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source}
variable {turn : ContactTurn cell} {full : Axis} {angular : Bounds} (band : SectorBand turn full angular)

/-- The exact piecewise-linear sampled chord uses both original endpoint root representatives. -/
public def chordRadius (angle : Rational) : Rational :=
  let fraction := segmentParameter angular.lower angular.upper angle
  Interval.Harmonic.between (rootMidpoint band.first.interval) (rootMidpoint band.last.interval) fraction

/-- The exact root bracket's midpoint is strictly beyond the selected original corner. -/
private theorem positive_midpoint {evaluate : Rational → Rational} (zero : evaluate 0 < 0)
    (root : Bracket evaluate 0) (contained : 0 ≤ root.interval.lower) :
    0 < rootMidpoint root.interval := by
  by_cases strict : 0 < root.interval.lower
  · exact strict.trans_le (lower_le_midpoint _)
  · have stationary := Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct strict) contained
    have endpoint : root.interval.lower < root.interval.upper := by
      refine ⟨root.interval.valid, ?_⟩
      intro reverse
      have fixed : root.interval.upper = 0 :=
        (Basic.le_antisymm _ _ reverse root.interval.valid).trans stationary
      have above := root.upper_eq ▸ root.above
      rw [fixed] at above
      exact zero.2 above
    exact (stationary.symm.trans_lt (lower_lt_midpoint _ endpoint))

/-- The two actual bracket midpoint tags are positive radial anchors on their original rays. -/
private theorem positive_anchors :
    0 < rootMidpoint band.first.interval ∧ 0 < rootMidpoint band.last.interval := by
  have first : 0 ≤ angular.lower ∧ angular.lower ≤ 1 := ⟨band.firstAngle, angular.valid.trans band.lastAngle⟩
  have last : 0 ≤ angular.upper ∧ angular.upper ≤ 1 := ⟨band.firstAngle.trans angular.valid, band.lastAngle⟩
  exact ⟨positive_midpoint (turn.sector_signs full first).1 band.first band.firstInside.1,
    positive_midpoint (turn.sector_signs full last).1 band.last band.lastInside.1⟩

/-- The original normalized angular parameter is contained between both displayed endpoint fractions. -/
private theorem angular_between {angle : Rational} (inside : angular.Contains angle) :
    min angular.lower angular.upper ≤ angle ∧ angle ≤ max angular.lower angular.upper :=
  ⟨(Basic.min_le_left _ _).trans inside.1, inside.2.trans (Basic.le_max_right _ _)⟩

/-- Every sampled angular query is a convex combination of the same two actual retained endpoint rays.

The two scalar identities are for the full and transverse normalized
coordinates. Applying their original affine physical scales therefore
reads the literal chord segment through the two original root samples.
-/
public theorem chord_weights {angle : Rational} (inside : angular.Contains angle) :
    let first := rootMidpoint band.first.interval
    let last := rootMidpoint band.last.interval
    let radius := band.chordRadius angle
    ∃ a b : Rational, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      a * first + b * last = radius ∧
      a * (angular.lower * first) + b * (angular.upper * last) = angle * radius := by
  let first := rootMidpoint band.first.interval
  let last := rootMidpoint band.last.interval
  let fraction := segmentParameter angular.lower angular.upper angle
  let radius := band.chordRadius angle
  have between := angular_between inside
  have unit := segmentParameter_bounds angular.lower angular.upper angle between
  have interpolation := segmentParameter_interpolates angular.lower angular.upper angle between
  have weights := Interval.Harmonic.affine_weights band.positive_anchors.1 band.positive_anchors.2 unit
  dsimp only at weights
  let a := (1 - fraction) * radius * first⁻¹
  let b := fraction * radius * last⁻¹
  have firstReading : a * first + b * last = radius := weights.2.1
  have lastReading : b * last = fraction * radius := weights.2.2
  refine ⟨a, b, weights.1.1, weights.1.2.1, weights.1.2.2, firstReading, ?_⟩
  calc
    _ = angular.lower * (a * first + b * last) + (angular.upper - angular.lower) * (b * last) := by ring1
    _ = (angular.lower + fraction * (angular.upper - angular.lower)) * radius := by
      rw [firstReading, lastReading]
      ring1
    _ = _ := congrArg (· * radius) interpolation

/-- The sampled chord lies in the same retained hull that brackets every original ray. -/
public theorem chordRadius_inside {angle : Rational} (inside : angular.Contains angle) :
    band.radial.Contains (band.chordRadius angle) := by
  let first := rootMidpoint band.first.interval
  let last := rootMidpoint band.last.interval
  have lo : band.radial.Contains first := ⟨(Basic.min_le_left _ _).trans (lower_le_midpoint _),
    (midpoint_le_upper _).trans (Basic.le_max_left _ _)⟩
  have hi : band.radial.Contains last := ⟨(Basic.min_le_right _ _).trans (lower_le_midpoint _),
    (midpoint_le_upper _).trans (Basic.le_max_right _ _)⟩
  obtain ⟨a, b, nonnegativeA, nonnegativeB, whole, readings, _⟩ := band.chord_weights inside
  change a * first + b * last = band.chordRadius angle at readings
  constructor
  · calc
      _ = (a + b) * band.radial.lower := by rw [whole, Fraction.Field.one_mul]
      _ = a * band.radial.lower + b * band.radial.lower := by ring1
      _ ≤ a * first + b * last := Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct lo.1 nonnegativeA)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hi.1 nonnegativeB)
      _ = _ := readings
  · calc
      _ = a * first + b * last := readings.symm
      _ ≤ a * band.radial.upper + b * band.radial.upper := Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct lo.2 nonnegativeA)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hi.2 nonnegativeB)
      _ = (a + b) * band.radial.upper := by ring1
      _ = _ := by rw [whole, Fraction.Field.one_mul]

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactTurn.SectorBand
