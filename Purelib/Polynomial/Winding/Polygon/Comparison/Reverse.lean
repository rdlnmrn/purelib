module

public import Purelib.Polynomial.Winding.Polygon.Comparison
public import Purelib.Geometry.Rational.Polygon.Chain.Reverse
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Comparison.Reparameterization
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Polygon.Chain
import Purelib.Data.Gaussian.Basic

/-! Synchronized finite homotopies reverse their actual source and target
polygonal words together. Both original finite Rouché formulas and every
edge occurrence are retained under the reversed affine parameter.
-/

public section

namespace Purelib.Polynomial.Winding.Polygon.Comparison

open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- Reverse both original geometric segments and their complete retained finite Rouché formulas.

Evaluating the reversed segment at a parameter gives the original segment
at one minus that parameter. The same coordinate readbacks transport the
two stored formulas, and the original endpoint nonvanishing facts swap.
-/
theorem SegmentHomotopyFormula.reverse {p q : CoefficientPolynomial}
    {sourceStart sourceFinish targetStart targetFinish : Gaussian.Basic.Canonical}
    (formula : SegmentHomotopyFormula p q sourceStart sourceFinish targetStart targetFinish) :
    SegmentHomotopyFormula p q sourceFinish sourceStart targetFinish targetStart := by
  refine ⟨formula.sourceFinishNonzero, formula.sourceStartNonzero, ?_⟩
  apply formula.data.reverseParameter
  · intro time
    rewrite [Path.Components.eval_pathReal, Path.Components.eval_pathReal]
    exact congrArg (fun point => (p.eval point).re) (Affine.Segment.line_reverse _ _ _).symm
  · intro time
    rewrite [Path.Components.eval_pathImag, Path.Components.eval_pathImag]
    exact congrArg (fun point => (p.eval point).im) (Affine.Segment.line_reverse _ _ _).symm
  · intro time
    rewrite [Path.Components.eval_pathReal, Path.Components.eval_pathReal]
    exact congrArg (fun point => (q.eval point).re) (Affine.Segment.line_reverse _ _ _).symm
  · intro time
    rewrite [Path.Components.eval_pathImag, Path.Components.eval_pathImag]
    exact congrArg (fun point => (q.eval point).im) (Affine.Segment.line_reverse _ _ _).symm

/-- Reverse the same synchronized polygonal homotopy with every retained edge occurrence in opposite order.

Both words start at their original terminals. Reversing the retained tail
and appending the original first edge with opposite direction preserves
the synchronized positions and original shared vertices.
-/
theorem ChainHomotopyFormula.reverse {p q : CoefficientPolynomial}
    {sourceStart targetStart : Gaussian.Basic.Canonical}
    {sourceVertices targetVertices : List Gaussian.Basic.Canonical}
    (formula : ChainHomotopyFormula p q sourceStart sourceVertices targetStart targetVertices) :
    ChainHomotopyFormula p q (Polygon.Chain.terminal sourceStart sourceVertices)
      (Polygon.Chain.reverseVertices sourceStart sourceVertices)
      (Polygon.Chain.terminal targetStart targetVertices)
      (Polygon.Chain.reverseVertices targetStart targetVertices) := by
  induction formula with
  | nil source target => exact .nil _ _
  | @cons sourceStart sourceFinish targetStart targetFinish sourceRemaining targetRemaining edge tail ih =>
      rewrite [Polygon.Chain.reverseVertices_cons, Polygon.Chain.reverseVertices_cons]
      apply ih.append
      rewrite [Polygon.Chain.terminal_reverseVertices, Polygon.Chain.terminal_reverseVertices]
      exact .cons edge.reverse (.nil _ _)

end Purelib.Polynomial.Winding.Polygon.Comparison
