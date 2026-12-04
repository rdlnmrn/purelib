module

public import Purelib.Geometry.Rational.Box.Bounds
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Polynomial.Multivariate.Rational.Bounds
import Purelib.Geometry.Plane.Point.Vector.Pivot
import Purelib.Geometry.Plane.Point.BoxBounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# One-sample clearance for sparse polynomials on a closed rational box

The retained coefficient slope and the actual box span pay the original
polynomial variation from its fixed anchor. A finite unresolved margin
keeps the original attempted sample and its computed allowance.
-/

public section

namespace Purelib.Geometry.Rational.Box.Polynomial.Clearance

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Norm
open Purelib.Geometry.Plane (Point)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)

set_option genInjectivity false in
/-- Cache the original anchor reading, Horner fold and allowance for a single closed-box check. -/
structure Sample (polynomial : Sparse Rational 2) (box : Box) where
  /-- The retained sparse Horner value and slope. -/
  horner : Horner
  /-- The cache belongs to this original polynomial and box. -/
  horner_eq : horner = Sparse.Bounds.bounds polynomial box.coordinateSqBound
  /-- The original polynomial's cached anchor reading. -/
  value : Rational
  /-- The sample reads the same original sparse table. -/
  value_eq : value = polynomial.eval (Point.environment ⟨box.anchor.re, box.anchor.im⟩)
  /-- The original allowance for squared variation away from that anchor. -/
  variation : Rational
  /-- The allowance uses the same cached slope and unchanged box span. -/
  variation_eq : variation = horner.slope * box.diagonalSq

variable {polynomial : Sparse Rational 2} {box : Box}

/-- A strict nonzero anchor and its paid quarter-square margin certify the original closed box. -/
structure Certified (sample : Sample polynomial box) : Prop where
  /-- The retained anchor value is nonzero. -/
  nonzero : sample.value ≠ 0
  /-- The retained whole-box variation fits one quarter of the actual anchor square. -/
  margin : sample.variation ≤ sample.value ^ 2 / 4

/-- The finite check reports a full certificate, an actual zero at the anchor, or an unresolved margin. -/
inductive Outcome (sample : Sample polynomial box) where
  /-- The original sample pays a genuine uniform nonzero floor. -/
  | certified (valid : Certified sample)
  /-- The original anchor is a genuine point of zero value. -/
  | zero (vanishes : sample.value = 0)
  /-- The original local Horner allowance exceeds the margin for this check. -/
  | inconclusive (nonzero : sample.value ≠ 0) (unpaid : sample.value ^ 2 / 4 < sample.variation)

/-- Adopt one supplied original coefficient fold and classify its exact anchor margin once. -/
def prepareOfHorner (polynomial : Sparse Rational 2) (box : Box) (horner : Horner)
    (original : horner = Sparse.Bounds.bounds polynomial box.coordinateSqBound) :
    (sample : Sample polynomial box) × Outcome sample := by
  let value := polynomial.eval (Point.environment ⟨box.anchor.re, box.anchor.im⟩)
  let variation := horner.slope * box.diagonalSq
  let sample : Sample polynomial box := ⟨horner, original, value, rfl, variation, rfl⟩
  if zero : value = 0 then
    exact ⟨sample, .zero zero⟩
  else if paid : variation ≤ value ^ 2 / 4 then
    exact ⟨sample, .certified ⟨zero, paid⟩⟩
  else
    exact ⟨sample, .inconclusive zero (Arithmetic.lt_of_not_ge_direct paid)⟩

/-- Prepare the original sparse fold and run its fixed one-sample clearance check. -/
def prepare (polynomial : Sparse Rational 2) (box : Box) :
    (sample : Sample polynomial box) × Outcome sample :=
  prepareOfHorner polynomial box (Sparse.Bounds.bounds polynomial box.coordinateSqBound) rfl

/-- The original zero outcome supplies an explicit zero of the same polynomial in its box. -/
theorem Sample.zero_at_anchor (sample : Sample polynomial box) (zero : sample.value = 0) :
    polynomial.eval (Point.environment ⟨box.anchor.re, box.anchor.im⟩) = 0 :=
  sample.value_eq.symm.trans zero

/-- Use one quarter of the actual retained squared anchor value as the certified floor. -/
@[expose] def Sample.squaredFloor (sample : Sample polynomial box) : Rational := sample.value ^ 2 / 4

/-- A successful check gives a strictly positive numerical floor. -/
theorem Certified.squaredFloor_pos {sample : Sample polynomial box} (certificate : Certified sample) :
    0 < sample.squaredFloor :=
  Field.div_pos_direct (Arithmetic.exact_rational_sq_pos certificate.nonzero) (by decide)

/-- The retained certified anchor pays the original polynomial's squared value throughout its box. -/
theorem Certified.squaredFloor_le {sample : Sample polynomial box} (certificate : Certified sample)
    (point : Point Rational) (inside : box.Contains ⟨point.x, point.y⟩) :
    sample.squaredFloor ≤ polynomial.eval (Point.environment point) ^ 2 := by
  let anchor : Point Rational := ⟨box.anchor.re, box.anchor.im⟩
  have displacement := box.normSq_sub_anchor_le inside
  have raw := Sparse.Bounds.difference_sq_le polynomial box.coordinateSqBound box.diagonalSq
    box.coordinateSqBound_nonneg box.diagonalSq_nonneg (Point.environment point) (Point.environment anchor)
    (point.environment_sq_le_coordinateSqBound box inside)
    (anchor.environment_sq_le_coordinateSqBound box box.contains_anchor)
    (fun axis => (point.environment_sub_sq_le_normSq anchor axis).trans displacement)
  change (polynomial.eval (Point.environment point) -
    polynomial.eval (Point.environment ⟨box.anchor.re, box.anchor.im⟩)) ^ 2 ≤ _ at raw
  rw [← sample.horner_eq, ← sample.value_eq, ← sample.variation_eq] at raw
  have nearby : (polynomial.eval (Point.environment point) - sample.value) ^ 2 ≤ sample.value ^ 2 / 4 :=
    raw.trans certificate.margin
  have paid := Point.Vector.Pivot.normSq_lower_of_displacement
    ⟨sample.value, 0⟩ ⟨polynomial.eval (Point.environment point), 0⟩ (sample.value ^ 2)
    ((show sample.value ^ 2 = sample.value ^ 2 + (0 : Rational) ^ 2 by ring1).le)
    (by change _ + ((0 : Rational) - 0) ^ 2 ≤ _; exact (by ring1 : _ = _).trans_le nearby)
  change sample.squaredFloor ≤ polynomial.eval (Point.environment point) ^ 2 + (0 : Rational) ^ 2 at paid
  exact paid.trans_eq (by ring1)

end Purelib.Geometry.Rational.Box.Polynomial.Clearance
