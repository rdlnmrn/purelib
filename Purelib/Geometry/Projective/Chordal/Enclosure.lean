module

public import Purelib.Geometry.Space.Sphere.Stereographic.Projective
public import Purelib.Data.Rat.Interval.Basic
import Purelib.LinearAlgebra.Coordinates3.Vector.Rational
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Geometry.Projective.Chordal.Enclosure.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Strict affine observations of projective points enclosed in a rational chordal ball. -/

public section

namespace Purelib.Geometry.Projective.Chordal

open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Line (GaussianLine)
open Line.Gaussian.Proj (affineReading HasNonzeroCoordinate)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

namespace Enclosure

variable {Candidate : GaussianLine → Sort u}

/-- A strict affine half-plane classification of every candidate in a chordal enclosure.

The undecided case retains the signed witness gap, the squared budget, and the failed strict
comparison. The classified cases exclude the projective pole for every candidate. -/
inductive HalfPlaneResult (Candidate : GaussianLine → Sort u) (axis : Vector3 Rational)
    (center : GaussianLine) (radiusSq : Rational) where
  /-- Every realization is finite and strictly above the threshold. -/
  | above (certified : ∀ {point}, Candidate point →
      point.q ≠ 0 ∧ axis.s < axis.t * (affineReading point).re + axis.r * (affineReading point).im)
  /-- Every realization is finite and strictly below the threshold. -/
  | below (certified : ∀ {point}, Candidate point →
      point.q ≠ 0 ∧ axis.t * (affineReading point).re + axis.r * (affineReading point).im < axis.s)
  /-- The chordal budget reaches or exceeds the squared gap at its witness. -/
  | unresolved (gap budget : Rational)
      (gap_eq : gap = axis.dot (projectivePosition center) - axis.s)
      (budget_eq : budget = 4 * axis.quadrance * radiusSq)
      (unpaid : gap ^ 2 ≤ budget)

constructive_injectivity HalfPlaneResult

/-- Classify a half-plane using a previously computed sphere position of the same centre. -/
@[expose] def readHalfPlaneAt (enclosure : Enclosure Candidate) (position : Vector3 Rational)
    (positionEq : position = projectivePosition enclosure.center) (axis : Vector3 Rational) :
    HalfPlaneResult Candidate axis enclosure.center enclosure.radiusSq := by
  let score := axis.dot position
  let gap := score - axis.s
  let budget := 4 * axis.quadrance * enclosure.radiusSq
  if paid : budget < gap ^ 2 then
    if above : axis.s < score then
      exact .above fun other =>
        affineReading_halfPlane_of_chordalSq_le axis enclosure.centerValid (enclosure.valid other)
          (enclosure.near other) (positionEq ▸ above) (positionEq ▸ paid)
    else
      have distinct : score ≠ axis.s := by
        intro same
        have zeroGap : gap = 0 := by dsimp only [gap]; rw [same]; ring1
        have negative : budget < 0 := paid.trans_eq (by rw [zeroGap]; decide)
        exact negative.not_ge (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide)
          (Vector3.Rational.quadrance_nonneg axis)) enclosure.nonnegative)
      have below : score < axis.s := lt_of_le_of_ne (le_of_not_gt above) distinct
      have opposite : axis.neg.s < axis.neg.dot position := by
        rw [Vector3.neg_s, Vector3.dot_neg_left]
        exact Arithmetic.neg_lt_neg_direct below
      have oppositePaid : 4 * axis.neg.quadrance * enclosure.radiusSq <
          (axis.neg.dot position - axis.neg.s) ^ 2 := by
        rw [Vector3.quadrance_neg, Vector3.dot_neg_left, Vector3.neg_s]
        exact paid.trans_eq (by dsimp only [gap, score]; ring1)
      apply HalfPlaneResult.below
      intro point other
      have certified := affineReading_halfPlane_of_chordalSq_le axis.neg enclosure.centerValid (enclosure.valid other)
        (enclosure.near other) (positionEq ▸ opposite) (positionEq ▸ oppositePaid)
      refine ⟨certified.1, ?_⟩
      have signs := Arithmetic.neg_lt_neg_direct certified.2
      exact (show axis.t * (affineReading point).re + axis.r * (affineReading point).im =
        -(axis.neg.t * (affineReading point).re + axis.neg.r * (affineReading point).im) by
          rw [Vector3.neg_t, Vector3.neg_r]; ring1).trans_lt
        (signs.trans_eq (by rw [Vector3.neg_s]; ring1))
  else
    exact .unresolved gap budget (positionEq ▸ rfl) rfl (le_of_not_gt paid)

/-- Certify a strict affine half-plane for all candidates or retain the exact unpaid margin. -/
@[expose] def readHalfPlane (enclosure : Enclosure Candidate) (axis : Vector3 Rational) :
    HalfPlaneResult Candidate axis enclosure.center enclosure.radiusSq :=
  readHalfPlaneAt enclosure (projectivePosition enclosure.center) rfl axis

/-- Certify the position of every affine reading relative to one rational interval.

A strict decision excludes the projective pole. An unresolved endpoint retains its exact signed gap
and squared budget, identifying which comparison still needs a smaller chordal enclosure. -/
inductive IntervalResult (enclosure : Enclosure Candidate) (a b : Rational) (range : Interval) where
  /-- All readings belong to the open interior of the supplied interval. -/
  | inside (certified : ∀ {p}, Candidate p → p.q ≠ 0 ∧
      range.lower < a * (affineReading p).re + b * (affineReading p).im ∧
      a * (affineReading p).re + b * (affineReading p).im < range.upper)
  /-- All readings lie below the lower endpoint. -/
  | below (certified : ∀ {p}, Candidate p → p.q ≠ 0 ∧
      a * (affineReading p).re + b * (affineReading p).im < range.lower)
  /-- All readings lie above the upper endpoint. -/
  | above (certified : ∀ {p}, Candidate p → p.q ≠ 0 ∧
      range.upper < a * (affineReading p).re + b * (affineReading p).im)
  /-- At least one endpoint lacks a strict squared margin. -/
  | unresolved (endpoint gap budget : Rational) (side : endpoint = range.lower ∨ endpoint = range.upper)
      (gap_eq : gap = (Vector3.mk a b endpoint).dot (projectivePosition enclosure.center) - endpoint)
      (budget_eq : budget = 4 * (Vector3.mk a b endpoint).quadrance * enclosure.radiusSq)
      (unpaid : gap ^ 2 ≤ budget)

constructive_injectivity IntervalResult

/-- Test both interval endpoints at a previously computed sphere position of the enclosure centre. -/
@[expose] def readIntervalAt (enclosure : Enclosure Candidate) (position : Vector3 Rational)
    (positionEq : position = projectivePosition enclosure.center) (a b : Rational) (range : Interval) :
    IntervalResult enclosure a b range := by
  let test := fun t => enclosure.readHalfPlaneAt position positionEq ⟨a, b, t⟩
  match test range.lower with
  | .below low => exact .below low
  | .above low =>
    match test range.upper with
    | .above high => exact .above high
    | .below high => exact .inside fun p => ⟨(low p).1, (low p).2, (high p).2⟩
    | .unresolved gap budget hg hb unpaid =>
      exact .unresolved range.upper gap budget (.inr rfl) hg hb unpaid
  | .unresolved gap budget hg hb unpaid =>
    match test range.upper with
    | .above high => exact .above high
    | _ => exact .unresolved range.lower gap budget (.inl rfl) hg hb unpaid

/-- Locate a linear affine coordinate relative to a rational interval using the original squared radius. -/
@[expose] def readInterval (enclosure : Enclosure Candidate) (a b : Rational) (range : Interval) :
    IntervalResult enclosure a b range :=
  enclosure.readIntervalAt (projectivePosition enclosure.center) rfl a b range

end Enclosure

end Purelib.Geometry.Projective.Chordal
