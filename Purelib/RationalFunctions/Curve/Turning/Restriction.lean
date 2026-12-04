module

public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Integration.Partition.Affine.Normalization
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-!
# Turning coefficients on original affine subintervals

Endpoint restriction keeps the same original curve, derivative bank and
point/tangent readings. Its normalized coefficient obeys the true affine
chain rule, including degenerate and reversed original intervals.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Integration.Partition

/-- Restriction to opposite endpoints retains the same original reversed polynomial edge.

The original curve, differential and coordinate polynomials are unchanged.
The preparation's actual endpoint readbacks identify both swapped fields;
coincident endpoints require no inverse, domain or winding premise.
-/
theorem restrict_reverse_edge {curve : RationalCurve} {first last : Rational}
    (prepared : Prepared curve first last) :
    (prepared.restrict last first).edge = prepared.edge.reverse := by
  change prepared.edge.restrict last first = prepared.edge.reverse
  exact (congrArg₂ prepared.edge.restrict prepared.edge_stop prepared.edge_start).symm

/-- The original restricted preparation's normalized coefficient has the actual affine parameter tangent factor. -/
theorem turningCoefficient_restrict {curve : RationalCurve} {first last : Rational}
    (prepared : Prepared curve first last) (initial terminal parameter time : Rational) :
    (prepared.restrict (first + (last - first) * initial) (first + (last - first) * terminal)).turningCoefficient
      parameter time =
    prepared.turningCoefficient parameter (initial + (terminal - initial) * time) *
      (⟨terminal - initial, 0⟩ : Canonical) := by
  have coordinate :
      first + (last - first) * initial +
        (first + (last - first) * terminal - (first + (last - first) * initial)) * time =
      first + (last - first) * (initial + (terminal - initial) * time) := by ring1
  dsimp only [turningCoefficient]
  rewrite [coordinate, restrict_position, restrict_tangent]
  apply Gaussian.Basic.ext
  · change _ * _ = _ * (terminal - initial) - 0 * 0
    ring1
  · change 0 = _ * 0 + 0 * (terminal - initial)
    ring1

/-- The original formal derivative equations identify coefficients of two retained preparations on the same curve.

Both actual derivative banks and cleared paths remain supplied inputs.
Equality follows from their original numerator/denominator derivative laws,
without constructing a replacement differential or assuming a turn equality.
-/
theorem turningCoefficient_congr {curve target : RationalCurve} {first last initial terminal : Rational}
    (left : Prepared curve first last) (right : Prepared target initial terminal)
    (same : curve = target) (initial_eq : first = initial) (terminal_eq : last = terminal)
    (parameter time : Rational) : left.turningCoefficient parameter time = right.turningCoefficient parameter time := by
  cases same
  cases initial_eq
  cases terminal_eq
  dsimp only [turningCoefficient, tangent]
  rewrite [left.differential.tangent_readback, right.differential.tangent_readback]
  rfl

/-- Two original preparations on opposite physical endpoints have complementary negative angular coefficients.

Both retained derivative banks belong to the same original curve. Its
actual restriction chain law gives the negative unit Jacobian; only the
physical endpoint order changes. The equality includes coincident endpoints
and requires no curve inverse, scanner count or source-program relation.
-/
theorem turningCoefficient_reverse {curve : RationalCurve} {first last : Rational}
    (forward : Prepared curve first last) (backward : Prepared curve last first)
    (parameter time : Rational) :
    backward.turningCoefficient parameter time = -forward.turningCoefficient parameter (1 - time) := by
  have initial : first + (last - first) * 1 = last := by ring1
  have terminal : first + (last - first) * 0 = first := by ring1
  have original := turningCoefficient_congr
    (forward.restrict (first + (last - first) * 1) (first + (last - first) * 0))
    backward rfl initial terminal parameter time
  have actual := original.symm.trans (forward.turningCoefficient_restrict 1 0 parameter time)
  have coordinate : (1 : Rational) + (0 - 1) * time = 1 - time := by ring1
  rewrite [coordinate] at actual
  apply actual.trans
  apply Basic.ext
  · change _ * (0 - 1) - 0 * 0 = -_
    ring1
  · change _ * 0 + 0 * (0 - 1) = -0
    ring1

/-- The same actual physical piece has its genuine affine coefficient on the retained normalized endpoint interval.

The normalized interval is the supplied original cache with its literal
constructor equation. The original parent reciprocal and nonzero signed
span derive its physical endpoints. Both actual preparations keep their
formal differentials; the original restriction law derives the Jacobian
factor without a source, turn or output equality premise.
-/
theorem turningCoefficient_normalized {curve : RationalCurve} {first last : Rational}
    (prepared : Prepared curve first last) (reciprocal : Rational)
    (reciprocalOriginal : reciprocal = (last - first)⁻¹) (spanNonzero : last - first ≠ 0)
    (physical normalized : Interval)
    (normalizedOriginal : normalized = Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal physical)
    (piece : Prepared curve physical.start physical.finish) (parameter time : Rational) :
    piece.turningCoefficient parameter time =
      prepared.turningCoefficient parameter (Affine.sourceParameter normalized time) *
        (⟨normalized.finish - normalized.start, 0⟩ : Canonical) := by
  have firstCoordinate := (congrArg Interval.start normalizedOriginal).trans
    (Affine.normalize_start ⟨first, last⟩ reciprocal reciprocalOriginal physical)
  have lastCoordinate := (congrArg Interval.finish normalizedOriginal).trans
    (Affine.normalize_finish ⟨first, last⟩ reciprocal reciprocalOriginal physical)
  have firstEndpoint := (congrArg (Affine.sourceParameter ⟨first, last⟩) firstCoordinate).trans
    (Affine.source_coordinate ⟨first, last⟩ reciprocal reciprocalOriginal spanNonzero physical.start)
  have lastEndpoint := (congrArg (Affine.sourceParameter ⟨first, last⟩) lastCoordinate).trans
    (Affine.source_coordinate ⟨first, last⟩ reciprocal reciprocalOriginal spanNonzero physical.finish)
  change first + (last - first) * normalized.start = physical.start at firstEndpoint
  change first + (last - first) * normalized.finish = physical.finish at lastEndpoint
  have original := piece.turningCoefficient_congr
    (prepared.restrict (first + (last - first) * normalized.start)
      (first + (last - first) * normalized.finish)) rfl firstEndpoint.symm lastEndpoint.symm parameter time
  exact original.trans (prepared.turningCoefficient_restrict normalized.start normalized.finish parameter time)

/-- The original preparation on an actual zero-span physical interval has identically zero affine coefficient.

Only the original interval width vanishes. The same point and derivative
parents remain retained, and no source program, scan, primitive or output
is replaced by this coefficient readback.
-/
theorem turningCoefficient_zero_span {curve : RationalCurve} {endpoint : Rational}
    (prepared : Prepared curve endpoint endpoint) (parameter time : Rational) :
    prepared.turningCoefficient parameter time = 0 := by
  dsimp only [turningCoefficient]
  apply Basic.ext
  · change (endpoint - endpoint) * _ = 0
    ring1
  · rfl

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
