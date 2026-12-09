module

public import Purelib.Polynomial.Winding.Polygon.Basic
public import Purelib.Topology.Polygon.Stokes.VertexWord.Arc
import Purelib.Polynomial.Winding.Polygon.Erase
import Purelib.Polynomial.Winding.Polygon.Reverse
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin.Bijection.Sum
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Fold
import Purelib.Data.Int.Arithmetic
import Purelib.Tactic.Ring

/-! # Exact winding decomposition along complementary retained arcs -/

public section

namespace Purelib.Polynomial.Winding.Polygon.Basic

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Int
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes
open Purelib.Algebra.FiniteSum.Fin

variable {vertexCount count : Nat} {base : Fin count}

/-- The first retained arc sums its original directed edges and the exact cut-to-base closing chord.

The original cyclic successor supplies each ordinary target. The final
bounded occurrence is the same retained cut, independently of polynomial
zeros, repeated labels, stationary segments or geometric simplicity.
-/
private theorem arcTo_sum (polynomial : CoefficientPolynomial) (positive : 0 < count)
    (coordinates : Fin vertexCount → Canonical) (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length) :
    sumFin (fun index : Fin (cut.val + 1) =>
      (Path.Segment.segment polynomial
        (coordinates (VertexWord.arcTo positive values orbit cut index))
        (coordinates (VertexWord.arcTo positive values orbit cut
          (Successor.cyclicSuccessor (Nat.zero_lt_succ cut.val) index)))).doubledWinding) =
      sumFin (fun index : Fin cut.val =>
        (Path.Segment.segment polynomial
          (coordinates (values (orbit.get ⟨index.val, Nat.lt_trans index.isLt cut.isLt⟩)))
          (coordinates (values (Successor.cyclicSuccessor positive
            (orbit.get ⟨index.val, Nat.lt_trans index.isLt cut.isLt⟩))))).doubledWinding) +
        (Path.Segment.segment polynomial (coordinates (values (orbit.get cut)))
          (coordinates (values base))).doubledWinding := by
  rewrite [sumFin_eq_list_sum, OfFn.Basic.ofFn_succ_last,
    Fold.sum_append Arithmetic.zero_add Arithmetic.add_assoc]
  change (List.ofFn _).sum + (_ + 0) = _
  rewrite [Int.add_zero, ← sumFin_eq_list_sum]
  apply congrArg₂ (fun first last : Int => first + last)
  · apply sumFin_congr
    intro index
    rewrite [Successor.cyclicSuccessor_castSucc, VertexWord.arcTo_apply, VertexWord.arcTo_succ]
    rfl
  · rewrite [Successor.cyclicSuccessor_last, VertexWord.arcTo_last]
    exact congrArg (fun label =>
      (Path.Segment.segment polynomial (coordinates (values (orbit.get cut)))
        (coordinates label)).doubledWinding) (VertexWord.arcTo_first positive values orbit cut)

/-- The complementary arc sums its original remaining edges and the opposite base-to-cut chord.

Its ordinary edges include the original return to the retained base. The
same stored orbit and scalar cut supply all source occurrences, without
constructing another enumeration of the original polygon.
-/
private theorem arcFrom_sum (polynomial : CoefficientPolynomial) (positive : 0 < count)
    (coordinates : Fin vertexCount → Canonical) (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length) :
    sumFin (fun index : Fin (orbit.labels.length - cut.val + 1) =>
      (Path.Segment.segment polynomial
        (coordinates (VertexWord.arcFrom positive values orbit cut index))
        (coordinates (VertexWord.arcFrom positive values orbit cut
          (Successor.cyclicSuccessor (Nat.zero_lt_succ (orbit.labels.length - cut.val)) index)))).doubledWinding) =
      sumFin (fun index : Fin (orbit.labels.length - cut.val) =>
        (Path.Segment.segment polynomial
          (coordinates (values (orbit.get ⟨cut.val + index.val,
            (Nat.add_lt_add_left index.isLt cut.val).trans_eq
              (Nat.add_sub_of_le (Nat.le_of_lt cut.isLt))⟩)))
          (coordinates (values (Successor.cyclicSuccessor positive
            (orbit.get ⟨cut.val + index.val,
              (Nat.add_lt_add_left index.isLt cut.val).trans_eq
                (Nat.add_sub_of_le (Nat.le_of_lt cut.isLt))⟩))))).doubledWinding) +
        (Path.Segment.segment polynomial (coordinates (values base))
          (coordinates (values (orbit.get cut)))).doubledWinding := by
  rewrite [sumFin_eq_list_sum, OfFn.Basic.ofFn_succ_last,
    Fold.sum_append Arithmetic.zero_add Arithmetic.add_assoc]
  change (List.ofFn _).sum + (_ + 0) = _
  rewrite [Int.add_zero, ← sumFin_eq_list_sum]
  apply congrArg₂ (fun first last : Int => first + last)
  · apply sumFin_congr
    intro index
    rewrite [Successor.cyclicSuccessor_castSucc, VertexWord.arcFrom_apply, VertexWord.arcFrom_succ,
      VertexWord.arcPosition_before]
    rfl
  · rewrite [Successor.cyclicSuccessor_last, VertexWord.arcFrom_last]
    exact congrArg (fun label =>
      (Path.Segment.segment polynomial (coordinates (values base))
        (coordinates label)).doubledWinding) (VertexWord.arcFrom_first positive values orbit cut)

/-- The two retained cyclic arc tables add to the original polygon's complete winding table.

The original orbit contains every parent edge once. Splitting that same
ordered table at the retained cut accounts for both ordinary arc parts;
the two added chord readings cancel by exact segment reversal.
-/
private theorem cyclicSum_arcs (polynomial : CoefficientPolynomial) (positive : 0 < count)
    (coordinates : Fin vertexCount → Canonical) (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length) :
    (List.ofFn fun index : Fin count =>
      (Path.Segment.segment polynomial (coordinates (values index))
        (coordinates (values (Successor.cyclicSuccessor positive index)))).doubledWinding).sum =
      (List.ofFn fun index : Fin (cut.val + 1) =>
        (Path.Segment.segment polynomial
          (coordinates (VertexWord.arcTo positive values orbit cut index))
          (coordinates (VertexWord.arcTo positive values orbit cut
            (Successor.cyclicSuccessor (Nat.zero_lt_succ cut.val) index)))).doubledWinding).sum +
        (List.ofFn fun index : Fin (orbit.labels.length - cut.val + 1) =>
          (Path.Segment.segment polynomial
            (coordinates (VertexWord.arcFrom positive values orbit cut index))
            (coordinates (VertexWord.arcFrom positive values orbit cut
              (Successor.cyclicSuccessor (Nat.zero_lt_succ (orbit.labels.length - cut.val))
                index)))).doubledWinding).sum := by
  let weight := fun index : Fin count =>
    (Path.Segment.segment polynomial (coordinates (values index))
      (coordinates (values (Successor.cyclicSuccessor positive index)))).doubledWinding
  let prefixValues := fun index : Fin cut.val => weight (orbit.get ⟨index.val, Nat.lt_trans index.isLt cut.isLt⟩)
  let suffixValues := fun index : Fin (orbit.labels.length - cut.val) =>
    weight (orbit.get ⟨cut.val + index.val,
      (Nat.add_lt_add_left index.isLt cut.val).trans_eq (Nat.add_sub_of_le (Nat.le_of_lt cut.isLt))⟩)
  have length : cut.val + (orbit.labels.length - cut.val) = orbit.labels.length :=
    Nat.add_sub_of_le (Nat.le_of_lt cut.isLt)
  have split : sumFin (fun index : Fin orbit.labels.length => weight (orbit.get index)) =
      sumFin prefixValues + sumFin suffixValues := by
    calc
      _ = sumFin (fun index : Fin (cut.val + (orbit.labels.length - cut.val)) =>
          weight (orbit.get (Fin.cast length index))) :=
        sumFin_congr_size length.symm _ _ (fun first last same =>
          congrArg (fun index => weight (orbit.get index)) (Fin.ext same))
      _ = _ := by
        rewrite [sumFin_split]
        rfl
  have original := orbit.sum_get_of_singleCycle (Successor.bijection_isSingleCycle positive) weight
  have first := arcTo_sum polynomial positive coordinates values orbit cut
  have last := arcFrom_sum polynomial positive coordinates values orbit cut
  rewrite [← sumFin_eq_list_sum, ← sumFin_eq_list_sum, ← sumFin_eq_list_sum, first, last]
  change sumFin weight = (sumFin prefixValues + _) + (sumFin suffixValues + _)
  have reverse := segmentRaw_reverse polynomial (coordinates (values base)) (coordinates (values (orbit.get cut)))
  rewrite [reverse]
  exact original.symm.trans (split.trans (by ring1))

/-- Complementary retained arcs decompose the same original anchored polynomial winding sum.

Both arcs consume one original successor orbit and its original cut.
Their added closing chords cancel exactly, including polynomial zeros,
repeated labels and degenerate cuts. No embedding, orientation, filling or
nonvanishing certificate is needed for this finite accounting identity.
-/
theorem edgeSum_arcs (polynomial : CoefficientPolynomial) (coordinates : Fin vertexCount → Canonical)
    {size : Nat} (positive : 0 < size + 1) (values : Vec (Fin vertexCount) (size + 1))
    {base : Fin (size + 1)} (orbit : (Successor.bijection positive).Orbit base)
    (cut : Fin orbit.labels.length) :
    ((VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment polynomial (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
      ((VertexWord.boundary (VertexWord.arcTo positive values orbit cut)).map fun edge =>
        (Path.Segment.segment polynomial (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum +
        ((VertexWord.boundary (VertexWord.arcFrom positive values orbit cut)).map fun edge =>
          (Path.Segment.segment polynomial (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum := by
  rewrite [edgeSum_eq_cyclicSum polynomial coordinates positive values,
    edgeSum_eq_cyclicSum polynomial coordinates (Nat.zero_lt_succ cut.val),
    edgeSum_eq_cyclicSum polynomial coordinates (Nat.zero_lt_succ (orbit.labels.length - cut.val))]
  exact cyclicSum_arcs polynomial positive coordinates values orbit cut

end Purelib.Polynomial.Winding.Polygon.Basic
