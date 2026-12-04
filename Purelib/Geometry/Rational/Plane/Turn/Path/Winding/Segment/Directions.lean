module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.Fan
import Purelib.Geometry.Rational.Plane.Turn.Direction.Order
import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-! # Affine scans selected from the original non-antipodal endpoint rays -/

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Dense
open Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Gaussian.Path.Segment
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

variable {parameter : Rational}

/-- The original tangent connector across two actual coordinate pairs retains both raw endpoint lengths. -/
@[expose] public def raySegment (incoming outgoing : Pair Rational parameter) : PolynomialEdge :=
  segment coordinatePolynomial ⟨incoming.re, incoming.im⟩ ⟨outgoing.re, outgoing.im⟩

/-- The original affine coordinate readback fixes both normalized endpoint directions. -/
public theorem directions_of_affine {edge : PolynomialEdge} (first last : Pair Rational parameter)
    (firstNonzero : first ≠ 0) (lastNonzero : last ≠ 0)
    (real : ∀ time, edge.realPart.eval time = first.re + time * (last.re - first.re))
    (imaginary : ∀ time, edge.imagPart.eval time = first.im + time * (last.im - first.im))
    (start : edge.start = 0) (finish : edge.stop = 1) (saved : Comparison edge parameter) :
    saved.traversal.initial.direction = Direction.ofPair first firstNonzero ∧
      saved.traversal.terminal.direction = Direction.ofPair last lastNonzero := by
  have atStart := saved.start_eq.trans start
  have atStop := saved.stop_eq.trans finish
  have firstRead : Path.value edge parameter saved.interval.lower = first := by
    apply Pair.ext
    · change edge.realPart.eval saved.interval.lower = first.re
      rw [atStart, real 0, zero_mul, add_zero]
    · change edge.imagPart.eval saved.interval.lower = first.im
      rw [atStart, imaginary 0, zero_mul, add_zero]
  have lastRead : Path.value edge parameter saved.interval.upper = last := by
    apply Pair.ext
    · change edge.realPart.eval saved.interval.upper = last.re
      rw [atStop, real 1, one_mul]
      ring1
    · change edge.imagPart.eval saved.interval.upper = last.im
      rw [atStop, imaginary 1, one_mul]
      ring1
  refine ⟨?_, ?_⟩
  · apply Direction.ext
    exact (congrArg Direction.value saved.traversal.initial.direction_eq).symm.trans
      (congrArg Direction.normalizedPair firstRead)
  · apply Direction.ext
    exact (congrArg Direction.value saved.traversal.terminal.direction_eq).symm.trans
      (congrArg Direction.normalizedPair lastRead)

/-- A genuine scan of the original unit connector reads the same two actual endpoint rays. -/
public theorem raySegment_directions (first last : Pair Rational parameter) (firstNonzero : first ≠ 0)
    (lastNonzero : last ≠ 0) (saved : Comparison (raySegment first last) parameter) :
    saved.traversal.initial.direction = Direction.ofPair first firstNonzero ∧
      saved.traversal.terminal.direction = Direction.ofPair last lastNonzero :=
  let start : Canonical := ⟨first.re, first.im⟩
  let finish : Canonical := ⟨last.re, last.im⟩
  directions_of_affine first last firstNonzero lastNonzero (coordinate_real start finish)
    (coordinate_imaginary start finish) (coordinate_parameters start finish).1
    (coordinate_parameters start finish).2 saved

/-- A common nonzero coordinate of one genuine ray makes its two raw endpoint values have positive product. -/
private theorem pivot_product {first last : Pair Rational parameter}
    (firstNonzero : first ≠ 0) (lastNonzero : last ≠ 0)
    (same : Direction.ofPair first firstNonzero = Direction.ofPair last lastNonzero)
    (imaginary : Bool)
    (nonzero : (if imaginary then (Direction.ofPair first firstNonzero).value.im
      else (Direction.ofPair first firstNonzero).value.re) ≠ 0) :
    0 < (if imaginary then first.im else first.re) * (if imaginary then last.im else last.re) := by
  let read := fun pair : Pair Rational parameter => if imaginary then pair.im else pair.re
  let direction := (Direction.ofPair first firstNonzero).value
  have firstRead : read first = first.l1Norm * read direction := by
    have actual := congrArg read (Direction.ofPair_rescale first firstNonzero)
    cases imaginary <;> exact actual
  have lastRead : read last = last.l1Norm * read direction := by
    have actual := congrArg read (Direction.ofPair_rescale last lastNonzero)
    rw [← same] at actual
    cases imaginary <;> exact actual
  change 0 < read first * read last
  rw [firstRead, lastRead,
    show (first.l1Norm * read direction) * (last.l1Norm * read direction) =
      (first.l1Norm * last.l1Norm) * (read direction) ^ 2 by ring1]
  exact Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (Pair.l1Norm_pos _ firstNonzero) (Pair.l1Norm_pos _ lastNonzero))
    (Arithmetic.exact_rational_sq_pos nonzero)

/-- A collinear non-antipodal pair of original nonzero directions agrees exactly. -/
private theorem same_of_collinear (first last : Pair Rational parameter)
    (firstNonzero : first ≠ 0) (lastNonzero : last ≠ 0)
    (noReversal : (Direction.ofPair first firstNonzero).opposite ≠ Direction.ofPair last lastNonzero)
    (collinear : first.re * last.im - last.re * first.im = 0) :
    Direction.ofPair first firstNonzero = Direction.ofPair last lastNonzero := by
  have cross := Direction.cross_ofPair first last firstNonzero lastNonzero
  rw [collinear, mul_zero] at cross
  rcases (Direction.cross_zero_iff _ _).mp cross with same | opposite
  · exact same
  · exact False.elim (noReversal ((congrArg Direction.opposite opposite).trans
      (Direction.opposite_opposite _)))

/-- Scan the whole actual affine connector whenever its original rays are nonzero and non-antipodal.

The noncollinear case uses its actual endpoint determinant. A straight
corner uses a common nonzero coordinate and its attained endpoint-square
floor. Both branches retain the first successful finite scan of the
original two-coordinate path.
-/
public def ofNonoppositeRays (positive : 0 < parameter)
    (first last : Pair Rational parameter) (firstNonzero : first ≠ 0) (lastNonzero : last ≠ 0)
    (noReversal : (Direction.ofPair first firstNonzero).opposite ≠ Direction.ofPair last lastNonzero) :
    Comparison (raySegment first last) parameter :=
  let start : Canonical := ⟨first.re, first.im⟩
  let finish : Canonical := ⟨last.re, last.im⟩
  if exact : first.re * last.im - last.re * first.im = 0 then
    let direction := Direction.ofPair first firstNonzero
    let imaginary : Bool := decide (direction.value.re = 0)
    have coordinate : (if imaginary then direction.value.im else direction.value.re) ≠ 0 := by
      by_cases real : direction.value.re = 0
      · have axis : imaginary = true := decide_eq_true real
        rw [axis]
        change direction.value.im ≠ 0
        exact fun zero => direction.nonzero (Pair.ext real zero)
      · have axis : imaginary = false := decide_eq_false real
        rw [axis]
        exact real
    let initial := if imaginary then start.im else start.re
    let terminal := if imaginary then finish.im else finish.re
    have both : 0 < initial * terminal :=
      pivot_product firstNonzero lastNonzero (same_of_collinear first last firstNonzero lastNonzero noReversal exact)
        imaginary coordinate
    have initialNonzero : initial ≠ 0 := by
      intro zero
      rw [zero, zero_mul] at both
      exact (lt_irrefl _ both)
    have terminalNonzero : terminal ≠ 0 := by
      intro zero
      rw [zero, mul_zero] at both
      exact (lt_irrefl _ both)
    ofSegmentPivot positive (raySegment first last) start finish rfl imaginary
      (min (initial ^ 2) (terminal ^ 2))
      (Basic.lt_min (Arithmetic.exact_rational_sq_pos initialNonzero)
        (Arithmetic.exact_rational_sq_pos terminalNonzero))
      (Basic.min_le_left _ _) (Basic.min_le_right _ _) both.le
  else
    have noncollinear : start.re * finish.im - start.im * finish.re ≠ 0 := by
      change first.re * last.im - first.im * last.re ≠ 0
      rw [mul_comm first.im last.re]
      exact exact
    let clearance := coordinate_clearance start finish noncollinear ⟨0, 1, by decide +kernel⟩
    scan (raySegment first last) positive (by change (0 : Rational) < 1; decide +kernel) clearance

/-- Independent positive endpoint factors preserve the lifted turn of the original nonreversing ray connector.

The two scans use their own exact affine clocks. Collinear directions
have zero turn, and either strict determinant sign uses the original
signed noncollinear scan comparison.
-/
public theorem raySegment_turn_scale (before after : Pair Rational parameter)
    (firstNonzero : before ≠ 0) (lastNonzero : after ≠ 0)
    (noReversal : (Direction.ofPair before firstNonzero).opposite ≠ Direction.ofPair after lastNonzero)
    (firstScale lastScale : Rational) (firstPositive : 0 < firstScale) (lastPositive : 0 < lastScale)
    (original : Comparison (raySegment before after) parameter)
    (scaled : Comparison (raySegment (Pair.scale firstScale before) (Pair.scale lastScale after)) parameter) :
    scaled.traversal.turn = original.traversal.turn := by
  let first := Pair.scale firstScale before
  let last := Pair.scale lastScale after
  by_cases straight : before.re * after.im - after.re * before.im = 0
  · have aligned := same_of_collinear before after firstNonzero lastNonzero noReversal straight
    have vanish (a b : Pair Rational parameter) (aNonzero : a ≠ 0) (bNonzero : b ≠ 0)
        (scan : Comparison (raySegment a b) parameter)
        (same : Direction.ofPair a aNonzero = Direction.ofPair b bNonzero) :
        scan.traversal.turn = Lifted.zero scan.traversal.positive := by
      let start : Canonical := ⟨a.re, a.im⟩
      let finish : Canonical := ⟨b.re, b.im⟩
      have endpoints := raySegment_directions a b aNonzero bNonzero scan
      exact turn_of_affine_straight start finish (coordinate_real start finish) (coordinate_imaginary start finish)
        (coordinate_parameters start finish).1 (coordinate_parameters start finish).2 scan
        (endpoints.2.trans (same.symm.trans endpoints.1.symm))
    have firstRead := Direction.ofPair_scale firstScale firstPositive before firstNonzero
    have lastRead := Direction.ofPair_scale lastScale lastPositive after lastNonzero
    have firstScaled := Direction.scale_nonzero firstScale firstPositive before firstNonzero
    have lastScaled := Direction.scale_nonzero lastScale lastPositive after lastNonzero
    have scaledZero := vanish first last firstScaled lastScaled scaled (firstRead.trans (aligned.trans lastRead.symm))
    exact scaledZero.trans (vanish before after firstNonzero lastNonzero original aligned).symm
  · let start : Canonical := ⟨before.re, before.im⟩
    let finish : Canonical := ⟨after.re, after.im⟩
    let targetStart : Canonical := ⟨first.re, first.im⟩
    let targetFinish : Canonical := ⟨last.re, last.im⟩
    have transverse : start.re * finish.im - start.im * finish.re ≠ 0 := by
      change before.re * after.im - before.im * after.re ≠ 0
      rw [mul_comm before.im after.re]
      exact straight
    exact (readings_eq_of_affine_endpoint_scale original scaled start finish targetStart targetFinish
      (coordinate_real start finish) (coordinate_imaginary start finish)
      (coordinate_real targetStart targetFinish) (coordinate_imaginary targetStart targetFinish)
      (coordinate_parameters start finish).1 (coordinate_parameters start finish).2
      (coordinate_parameters targetStart targetFinish).1 (coordinate_parameters targetStart targetFinish).2
      firstScale lastScale firstPositive lastPositive rfl rfl transverse).1

end Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
