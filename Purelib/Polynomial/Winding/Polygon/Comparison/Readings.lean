module

public import Purelib.Polynomial.Winding.Polygon.Comparison
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Comparison.Reparameterization
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Rat.Fraction.Field

/-!
# Equal polynomial-image readings on synchronized chains

Pointwise affine-edge readbacks transport the original two Rouché formulas.
The ordered source and target words remain synchronized, including stationary
and repeated occurrences.
-/

public section

namespace Purelib.Polynomial.Winding.Polygon.Comparison

open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

namespace SegmentHomotopyFormula

/-- Equal polynomial-image readings transport one original segment homotopy.

Both readbacks hold at every rational parameter of the same oriented unit
interval. The original endpoint nonzero witnesses and both finite Rouché
formulas are transported through those exact scalar readings.
-/
theorem of_readings
    {p q transformedP transformedQ : CoefficientPolynomial}
    {sourceStart sourceFinish targetStart targetFinish : Gaussian.Basic.Canonical}
    {transformedSourceStart transformedSourceFinish transformedTargetStart transformedTargetFinish :
      Gaussian.Basic.Canonical}
    (formula : SegmentHomotopyFormula p q sourceStart sourceFinish targetStart targetFinish)
    (source : ∀ time, transformedP.eval
      (Affine.line transformedSourceStart (transformedSourceFinish - transformedSourceStart) time) =
        p.eval (Affine.line sourceStart (sourceFinish - sourceStart) time))
    (target : ∀ time, transformedQ.eval
      (Affine.line transformedTargetStart (transformedTargetFinish - transformedTargetStart) time) =
        q.eval (Affine.line targetStart (targetFinish - targetStart) time)) :
    SegmentHomotopyFormula transformedP transformedQ transformedSourceStart transformedSourceFinish
      transformedTargetStart transformedTargetFinish := by
  have initial : transformedP.eval transformedSourceStart = p.eval sourceStart := by
    have reading := source 0
    rewrite [Affine.Segment.line_segment_zero, Affine.Segment.line_segment_zero] at reading
    exact reading
  have final : transformedP.eval transformedSourceFinish = p.eval sourceFinish := by
    have reading := source 1
    rewrite [Affine.Segment.line_segment_one, Affine.Segment.line_segment_one] at reading
    exact reading
  refine ⟨fun zero => formula.sourceStartNonzero (initial.symm.trans zero),
    fun zero => formula.sourceFinishNonzero (final.symm.trans zero), ?_⟩
  have original : Dense.Rational.CauchyIndex.Comparison.Basic.LineData
      (Path.Components.pathReal p sourceStart (sourceFinish - sourceStart))
      (Path.Components.pathImag p sourceStart (sourceFinish - sourceStart))
      (Path.Components.pathReal q targetStart (targetFinish - targetStart))
      (Path.Components.pathImag q targetStart (targetFinish - targetStart))
      (0 + 1 * 0) (0 + 1 * 1) := formula.data
  apply original.affine (by decide : (1 : Rat.Fraction.Rational) ≠ 0)
  · intro time
    rewrite [Path.Components.eval_pathReal, Path.Components.eval_pathReal,
      Rat.Fraction.Field.one_mul, Rat.Fraction.Field.zero_add]
    exact congrArg (fun point : Gaussian.Basic.Canonical => point.re) (source time)
  · intro time
    rewrite [Path.Components.eval_pathImag, Path.Components.eval_pathImag,
      Rat.Fraction.Field.one_mul, Rat.Fraction.Field.zero_add]
    exact congrArg (fun point : Gaussian.Basic.Canonical => point.im) (source time)
  · intro time
    rewrite [Path.Components.eval_pathReal, Path.Components.eval_pathReal,
      Rat.Fraction.Field.one_mul, Rat.Fraction.Field.zero_add]
    exact congrArg (fun point : Gaussian.Basic.Canonical => point.re) (target time)
  · intro time
    rewrite [Path.Components.eval_pathImag, Path.Components.eval_pathImag,
      Rat.Fraction.Field.one_mul, Rat.Fraction.Field.zero_add]
    exact congrArg (fun point : Gaussian.Basic.Canonical => point.im) (target time)

end SegmentHomotopyFormula

namespace ChainHomotopyFormula

/-- Fixed source readings transport every occurrence of an original synchronized chain homotopy.

The image identity concerns the actual affine segments between read
source vertices. Structural recursion retains the original target word,
all stationary edges and both endpoint comparisons.
-/
theorem map_source_readings
    {p q transformedP : CoefficientPolynomial}
    {sourceStart targetStart : Gaussian.Basic.Canonical}
    {sourceVertices targetVertices : List Gaussian.Basic.Canonical}
    (formula : ChainHomotopyFormula p q sourceStart sourceVertices targetStart targetVertices)
    (read : Gaussian.Basic.Canonical → Gaussian.Basic.Canonical)
    (source : ∀ first last time, transformedP.eval
      (Affine.line (read first) (read last - read first) time) =
        p.eval (Affine.line first (last - first) time)) :
    ChainHomotopyFormula transformedP q (read sourceStart) (sourceVertices.map read)
      targetStart targetVertices := by
  induction formula with
  | nil => exact .nil _ _
  | cons edge _tail previous =>
      exact .cons (edge.of_readings (source _ _) (fun _ => rfl)) previous

end ChainHomotopyFormula

end Purelib.Polynomial.Winding.Polygon.Comparison
