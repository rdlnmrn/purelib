module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Original affine segments under positive endpoint weighting

The two supplied original preparations retain both segment and derivative
owners. Their actual endpoint-weight matrix gives position and true tangent
readbacks through the same rational parameter. A positive denominator
separately gives the same ray; the turning coefficient follows from the
actual radial chain rule rather than differentiating a pointwise equality.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Projective.Homography
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- Two genuine cleared affine coordinates identify their original endpoint-weighted interpolation. -/
private theorem weighted_coordinate (first last initial terminal time image scale : Rational)
    (before : (1 - image) * scale = initial * (1 - time))
    (after : image * scale = terminal * time) :
    initial * first + time * (terminal * last - initial * first) =
      scale * (first + image * (last - first)) := by
  calc
    _ = first * (initial * (1 - time)) + last * (terminal * time) := by ring1
    _ = first * ((1 - image) * scale) + last * (image * scale) :=
      congrArg₂ (fun a b : Rational => first * a + last * b) before.symm after.symm
    _ = _ := by ring1

/-- The genuine weighted-parameter derivative identifies the actual constant endpoint displacement. -/
private theorem weighted_coordinate_tangent (first last initial terminal image scale tangent : Rational)
    (actual : (terminal - initial) * image + scale * tangent = terminal) :
    (terminal - initial) * (first + image * (last - first)) +
      (scale * tangent) * (last - first) = terminal * last - initial * first := by
  calc
    _ = (terminal - initial) * first +
        ((terminal - initial) * image + scale * tangent) * (last - first) := by ring1
    _ = (terminal - initial) * first + terminal * (last - first) :=
      congrArg (fun factor : Rational => (terminal - initial) * first + factor * (last - first)) actual
    _ = _ := by ring1

variable {parameter : Rational} (start finish : Canonical) (initial terminal : Rational)
  (original : Prepared (segment start finish) 0 1)
  (weighted : Prepared (segment ⟨initial * start.re, initial * start.im⟩
    ⟨terminal * finish.re, terminal * finish.im⟩) 0 1)
  (matrix : Matrix2 Rational) (matrix_eq : matrix = Parameter.endpointWeights initial terminal)

include matrix_eq

/-- Both original prepared segments read the actual denominator-scaled rational parameter image.

The supplied matrix retains its literal endpoint-weight provenance.
Original segment point readbacks and the same denominator-clearing laws
prove the relation on every actual denominator domain, without replacing
either preparation or assuming an angle or source comparison.
-/
theorem weighted_position (time : Rational) (defined : Parameter.denominator matrix time ≠ 0) :
    weighted.position parameter time = Pair.scale (Parameter.denominator matrix time)
      (original.position parameter (Parameter.value matrix time)) := by
  cases matrix_eq
  have before := Parameter.endpointWeights_scaled_complement initial terminal time defined
  have after := Parameter.endpointWeights_scaled_value initial terminal time defined
  dsimp only [Prepared.position]
  rewrite [segment_point, segment_point]
  apply Pair.ext
  · exact weighted_coordinate start.re finish.re initial terminal time _ _ before after
  · exact weighted_coordinate start.im finish.im initial terminal time _ _ before after

/-- The same actual weighted segment differential reads the true retained quotient-parameter chain rule.

Both actual tangent banks are the supplied original segment differentials.
Their genuine constant derivative readbacks, rather than differentiation
of a point equality, derive the radial and parameter-tangent summands.
-/
theorem weighted_tangent (time : Rational) (defined : Parameter.denominator matrix time ≠ 0) :
    weighted.tangent parameter time =
      Pair.scale matrix.c (original.position parameter (Parameter.value matrix time)) +
        Pair.scale (Parameter.denominator matrix time * Parameter.derivative matrix time)
          (original.tangent parameter (Parameter.value matrix time)) := by
  cases matrix_eq
  have actual := Parameter.endpointWeights_scaled_derivative initial terminal time defined
  dsimp only [Prepared.tangent, Prepared.position]
  rewrite [segment_tangent, segment_tangent, segment_point]
  apply Pair.ext
  · exact (weighted_coordinate_tangent start.re finish.re initial terminal _ _ _ actual).symm
  · exact (weighted_coordinate_tangent start.im finish.im initial terminal _ _ _ actual).symm

/-- The actual original segment differential has the true weighted-parameter angular pullback.

The supplied original position is nonzero in its positive parameter. The
retained denominator domain and actual quotient tangent justify radial
cancellation; no integral, winding or desired turn equation is a premise.
-/
private theorem weighted_eta (positive : 0 < parameter) (time : Rational)
    (defined : Parameter.denominator matrix time ≠ 0)
    (nonzero : original.position parameter (Parameter.value matrix time) ≠ 0) :
    Differential.eta (weighted.position parameter time) (weighted.tangent parameter time) =
      Parameter.derivative matrix time * Differential.eta
        (original.position parameter (Parameter.value matrix time))
        (original.tangent parameter (Parameter.value matrix time)) := by
  have position := weighted_position (parameter := parameter) start finish initial terminal
    original weighted matrix matrix_eq time defined
  have tangent := weighted_tangent (parameter := parameter) start finish initial terminal
    original weighted matrix matrix_eq time defined
  have actual : weighted.tangent parameter time =
      Pair.scale (Parameter.denominator matrix time)
          (Pair.scale (Parameter.derivative matrix time)
            (original.tangent parameter (Parameter.value matrix time))) +
        Pair.scale matrix.c (original.position parameter (Parameter.value matrix time)) := by
    refine tangent.trans ?_
    apply Pair.ext <;> dsimp only [Pair.scale, Pair.add_re, Pair.add_im] <;> ring1
  rewrite [position, actual]
  exact (Differential.scale_radial positive (original.position parameter (Parameter.value matrix time))
    (Pair.scale (Parameter.derivative matrix time) (original.tangent parameter (Parameter.value matrix time)))
    nonzero (Parameter.denominator matrix time) matrix.c defined).trans
      (Differential.tangent_scale (Parameter.derivative matrix time)
        (original.position parameter (Parameter.value matrix time))
        (original.tangent parameter (Parameter.value matrix time)))

/-- Genuine original preparations identify the weighted angular source with its actual rational parameter pullback.

Both original derivatives, endpoint coordinates and the retained matrix are
operands. The actual positive-parameter nonzero position and denominator
domain justify the angular chain rule. This coefficient equality does not
assume or assert an integral, program-output or scanner comparison.
-/
theorem weighted_coefficient (positive : 0 < parameter) (time : Rational)
    (defined : Parameter.denominator matrix time ≠ 0)
    (nonzero : original.position parameter (Parameter.value matrix time) ≠ 0) :
    weighted.turningCoefficient parameter time =
      original.turningCoefficient parameter (Parameter.value matrix time) *
        (⟨Parameter.derivative matrix time, 0⟩ : Canonical) := by
  have actual := weighted_eta start finish initial terminal original weighted matrix matrix_eq
    positive time defined nonzero
  have affine (value : Rational) : (0 : Rational) + (1 - 0) * value = value := by ring1
  have width : (1 : Rational) - 0 = 1 := by decide
  dsimp only [Prepared.turningCoefficient]
  rewrite [affine time, affine (Parameter.value matrix time), width]
  apply Basic.ext
  · change 1 * Differential.eta (weighted.position parameter time) (weighted.tangent parameter time) =
      (1 * Differential.eta (original.position parameter (Parameter.value matrix time))
        (original.tangent parameter (Parameter.value matrix time))) * Parameter.derivative matrix time - 0 * 0
    rewrite [actual]
    ring1
  · change (0 : Rational) = (1 * Differential.eta (original.position parameter (Parameter.value matrix time))
        (original.tangent parameter (Parameter.value matrix time))) * 0 + 0 * Parameter.derivative matrix time
    ring1

include weighted

/-- A supplied original weighted interval has the genuine signed rational-parameter coefficient pullback.

The actual affine restriction matrix, both whole preparations and the
independent interval preparation remain retained. Original formal tangent
congruence and affine restriction laws derive the chain, including zero
and descending source widths. Only the actual denominator and original
mapped position domains are required; no source or turn comparison is a
premise and no division by interval width is used.
-/
theorem weighted_interval_coefficient (positive : 0 < parameter) (first last : Rational)
    (interval : Prepared (segment ⟨initial * start.re, initial * start.im⟩
      ⟨terminal * finish.re, terminal * finish.im⟩) first last)
    (restricted : Matrix2 Rational) (restricted_eq : restricted = Parameter.restrict matrix first last)
    (time : Rational) (defined : Parameter.denominator restricted time ≠ 0)
    (nonzero : original.position parameter (Parameter.value restricted time) ≠ 0) :
    interval.turningCoefficient parameter time =
      original.turningCoefficient parameter (Parameter.value restricted time) *
        (⟨Parameter.derivative restricted time, 0⟩ : Canonical) := by
  have value := (congrArg (fun actual : Matrix2 Rational => Parameter.value actual time) restricted_eq).trans
    (Parameter.restrict_value matrix first last time)
  have derivative :=
    (congrArg (fun actual : Matrix2 Rational => Parameter.derivative actual time) restricted_eq).trans
      (Parameter.restrict_derivative matrix first last time)
  have denominator :=
    (congrArg (fun actual : Matrix2 Rational => Parameter.denominator actual time) restricted_eq).trans
      (Parameter.restrict_denominator matrix first last time)
  have originalDefined : Parameter.denominator matrix (first + (last - first) * time) ≠ 0 :=
    fun zero => defined (denominator.trans zero)
  have originalNonzero : original.position parameter
      (Parameter.value matrix (first + (last - first) * time)) ≠ 0 :=
    fun zero => nonzero ((congrArg (original.position parameter) value).trans zero)
  have chain := weighted_coefficient start finish initial terminal original weighted matrix matrix_eq positive
    (first + (last - first) * time) originalDefined originalNonzero
  rewrite [← value] at chain
  have unit (point : Rational) : (0 : Rational) + (1 - 0) * point = point := by ring1
  have actual := weighted.turningCoefficient_restrict first last parameter time
  rewrite [unit first, unit last] at actual
  have adopted := interval.turningCoefficient_congr (weighted.restrict first last) rfl rfl rfl parameter time
  have factors :
      (⟨Parameter.derivative matrix (first + (last - first) * time), 0⟩ : Canonical) * ⟨last - first, 0⟩ =
        (⟨Parameter.derivative restricted time, 0⟩ : Canonical) := by
    apply Basic.ext
    · change Parameter.derivative matrix (first + (last - first) * time) * (last - first) - 0 * 0 = _
      rewrite [derivative]
      ring1
    · change Parameter.derivative matrix (first + (last - first) * time) * 0 + 0 * (last - first) = 0
      ring1
  exact (adopted.trans actual).trans
    ((congrArg (fun coefficient : Canonical => coefficient * (⟨last - first, 0⟩ : Canonical)) chain).trans
      ((Canonical.mul_assoc _ _ _).trans
        (congrArg (fun factor : Canonical =>
          original.turningCoefficient parameter (Parameter.value restricted time) * factor) factors)))

end Purelib.RationalFunctions.Curve.Canonical.Line
