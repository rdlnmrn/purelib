module

public import Purelib.Polynomial.Winding.Polygon.Basic
public import Purelib.Data.Fin.Cyclic.Reversal
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Sum
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.OfFn.Basic
public import Purelib.Geometry.Rational.Polygon.Chain.Reverse
import Purelib.Polynomial.Winding.Edge.Reparameterization
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Data.List.Fold
import Purelib.Tactic.Ring

/-! Reversal negates the raw winding of the same finite polynomial
polygonal chain, retaining every ordered edge occurrence.
-/

public section

namespace Purelib.Polynomial.Winding.Polygon.Basic

open Purelib.Data
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Cyclic
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_eq_list_sum sumFin_neg)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian

/-- Reversing the actual affine segment negates its original polynomial Cauchy index.

The invertible affine parameter change reverses the original interval.
It also covers stationary segments and zero endpoint polynomial values.
-/
theorem segmentRaw_reverse (polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (start finish : Gaussian.Basic.Canonical) :
    (Path.Segment.segment polynomial finish start).doubledWinding =
      -(Path.Segment.segment polynomial start finish).doubledWinding := by
  have direction : Gaussian.Cast.Path.ofCoordinate (-1) * (finish - start) = start - finish := by
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im,
        Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] <;> ring1
  have formula := Edge.Reparameterization.ofLine_doubledWinding_affine polynomial start (finish - start)
    1 (-1) 0 1 (by decide)
  rewrite [Affine.Segment.line_segment_one, direction,
    (show (1 : Rat.Fraction.Rational) + -1 * 0 = 1 by decide),
    (show (1 : Rat.Fraction.Rational) + -1 * 1 = 0 by decide)] at formula
  exact formula.trans
    (Dense.Rational.Pair.Path.Basic.PolynomialEdge.doubledWinding_reverse
      (Path.Segment.segment polynomial start finish))

/-- Reversing a finite chain negates its exact raw polynomial winding.

The reversed word starts at the original terminal and retains all repeated
vertices and stationary edges. No nonvanishing or simplicity assumption
is needed for this identity of finite Cauchy-index computations.
-/
theorem chainRaw_reverse (polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (start : Gaussian.Basic.Canonical) (vertices : List Gaussian.Basic.Canonical) :
    chainRaw polynomial (Polygon.Chain.terminal start vertices) (Polygon.Chain.reverseVertices start vertices) =
      -chainRaw polynomial start vertices := by
  induction vertices generalizing start with
  | nil => rfl
  | cons next remaining ih =>
      rewrite [Polygon.Chain.reverseVertices_cons, Polygon.Chain.terminal, chainRaw_append,
        Polygon.Chain.terminal_reverseVertices, ih next]
      change -chainRaw polynomial next remaining +
        ((Path.Segment.segment polynomial next start).doubledWinding + 0) =
          -((Path.Segment.segment polynomial start next).doubledWinding +
            chainRaw polynomial next remaining)
      rewrite [segmentRaw_reverse]
      ring1

/-- Reversing the order and orientation of a finite directed edge word negates its original winding sum.

Every displayed edge retains its own polynomial segment index. The same
reversed tail and swapped head preserve all occurrences, independently
of path closure, nonvanishing or simplicity.
-/
theorem pathSum_reverse (polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (edges : List (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)) :
    ((edges.reverse.map Prod.swap).map fun edge =>
      (Path.Segment.segment polynomial edge.1 edge.2).doubledWinding).sum =
        -(edges.map fun edge =>
          (Path.Segment.segment polynomial edge.1 edge.2).doubledWinding).sum := by
  induction edges with
  | nil => rfl
  | cons edge remaining previous =>
      rewrite [List.Reverse.reverse_cons, List.Map.map_append, List.Map.map_append,
        List.Fold.sum_append Int.Arithmetic.zero_add Int.Arithmetic.add_assoc, previous]
      change -_ + ((Path.Segment.segment polynomial edge.2 edge.1).doubledWinding + 0) =
        -((Path.Segment.segment polynomial edge.1 edge.2).doubledWinding + _)
      rewrite [segmentRaw_reverse, Int.add_zero, Int.Arithmetic.neg_add]
      exact Int.Arithmetic.add_comm _ _

/-- Anchored reversal negates the exact polynomial winding of the same finite cyclic coordinate family.

Every original edge occurs once with exchanged endpoints. The explicit
finite bijection preserves the scalar sum without identifying functions.
-/
theorem cyclicSum_reverse
    (polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    {count : Nat} (positive : 0 < count) (coordinates : Fin count → Gaussian.Basic.Canonical) :
    (List.ofFn fun index : Fin count =>
      (Path.Segment.segment polynomial
        (coordinates (Reversal.index positive index))
        (coordinates (Reversal.index positive
          (Successor.cyclicSuccessor positive index)))).doubledWinding).sum =
      -(List.ofFn fun index : Fin count =>
        (Path.Segment.segment polynomial (coordinates index)
          (coordinates (Successor.cyclicSuccessor positive index))).doubledWinding).sum := by
  let indices : Bijection count count :=
    { forward := fun index => Reversal.index positive (Successor.cyclicSuccessor positive index)
      backward := fun index => Predecessor.cyclicPredecessor positive (Reversal.index positive index)
      backward_forward := by
        intro index
        rewrite [Reversal.index_involutive]
        exact Successor.predecessor_successor positive index
      forward_backward := by
        intro index
        rewrite [Successor.successor_predecessor]
        exact Reversal.index_involutive positive index }
  let value := fun index : Fin count =>
    (Path.Segment.segment polynomial (coordinates index)
      (coordinates (Successor.cyclicSuccessor positive index))).doubledWinding
  have pointwise : ∀ index : Fin count,
      (Path.Segment.segment polynomial
        (coordinates (Reversal.index positive index))
        (coordinates (Reversal.index positive
          (Successor.cyclicSuccessor positive index)))).doubledWinding =
        -value (indices.forward index) := by
    intro index
    change _ = -(Path.Segment.segment polynomial
      (coordinates (Reversal.index positive (Successor.cyclicSuccessor positive index)))
      (coordinates (Successor.cyclicSuccessor positive
        (Reversal.index positive (Successor.cyclicSuccessor positive index))))).doubledWinding
    rewrite [Reversal.successor_index_successor]
    exact segmentRaw_reverse polynomial _ _
  calc
    _ = (List.ofFn fun index => -value (indices.forward index)).sum :=
      congrArg List.sum (List.OfFn.Basic.ofFn_congr pointwise)
    _ = sumFin (fun index => -value (indices.forward index)) :=
      (sumFin_eq_list_sum _).symm
    _ = -sumFin (fun index => value (indices.forward index)) :=
      sumFin_neg _
    _ = -sumFin value :=
      congrArg (fun reading : Int => -reading) (Bijection.sum_forward indices value)
    _ = -(List.ofFn value).sum :=
      congrArg (fun reading : Int => -reading) (sumFin_eq_list_sum value)

end Purelib.Polynomial.Winding.Polygon.Basic
