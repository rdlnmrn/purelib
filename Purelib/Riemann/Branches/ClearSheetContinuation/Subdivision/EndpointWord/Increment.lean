module

public import Purelib.Data.Rat.Geometric.QuarterRadius
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
import Purelib.Approximation.Gaussian.Segment.Increment.Dyadic
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Bounds

/-! # Increment bounds on the original dyadic clock occurrences -/

namespace Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)

set_option cleanup.letToHave false in
/-- Bound the original endpoint increment from estimates on its actual retained edges.

The original word indexes both readings of each adjacent edge, and the
quadrance of that same edge supplies its local bound. The total retains the
original width, the reduced fourth-order allowance, and the accumulated
absolute reading residual.
-/
public theorem increment_le_of_edges {depth : Nat} {left right : Endpoint}
    (word : EndpointWord depth left right) (value : Fin word.val.length → Canonical)
    (quadratic quartic residual : Rational)
    (localBound : ∀ index : Fin (dyadicEdges depth left right).length,
      let edge := (dyadicEdges depth left right).get index
      let square := (edge.right.parameter - edge.left.parameter) ^ 2
      normSq (value (word.rightIndex index) - value (word.leftIndex index)) ≤
        quadratic * square + quartic * square ^ 2 + residual) :
    let widthSquare := (right.parameter - left.parameter) ^ 2
    normSq (value word.last - value word.first) ≤
      quadratic * widthSquare + quartic * (widthSquare * quarterRadius widthSquare depth) +
        ((2 ^ depth : Nat) : Rational) ^ 2 * residual := by
  intro widthSquare
  have edges := dyadicEdges_length depth left right
  have points := word.length_eq.trans (congrArg (· + 1) edges)
  let read (index : Fin (2 ^ depth + 1)) := value (Fin.cast points.symm index)
  have readFirst : read 0 = value word.first :=
    congrArg value (Fin.ext rfl)
  have lastIndex : 2 ^ depth = word.val.length - 1 :=
    (congrArg (fun length : Nat => length - 1) points).symm
  have readLast : read (Fin.last (2 ^ depth)) = value word.last :=
    congrArg value (Fin.ext lastIndex)
  have bound (index : Fin (2 ^ depth)) :
      normSq (read index.succ - read index.castSucc) ≤
        quadratic * quarterRadius widthSquare depth + quartic * (quarterRadius widthSquare depth) ^ 2 +
          residual := by
    let edgeIndex := Fin.cast edges.symm index
    let edge := (dyadicEdges depth left right).get edgeIndex
    have leftIndex : Fin.cast points.symm index.castSucc = word.leftIndex edgeIndex := Fin.ext rfl
    have rightIndex : Fin.cast points.symm index.succ = word.rightIndex edgeIndex := Fin.ext rfl
    have side := dyadicEdges_parameterSquare depth left right edge (List.getElem_mem edgeIndex.isLt)
    have paid := localBound edgeIndex
    change normSq (value (word.rightIndex edgeIndex) - value (word.leftIndex edgeIndex)) ≤
      quadratic * (edge.right.parameter - edge.left.parameter) ^ 2 +
        quartic * ((edge.right.parameter - edge.left.parameter) ^ 2) ^ 2 + residual at paid
    unfold read
    rw [leftIndex, rightIndex]
    exact paid.trans_eq (congrArg (fun square => quadratic * square + quartic * square ^ 2 + residual) side)
  have result := Purelib.Approximation.Gaussian.Segment.Increment.bound_of_dyadic_steps depth read widthSquare
    quadratic quartic residual bound
  exact ((congrArg normSq (congrArg₂ (· - ·) readLast readFirst)).symm).trans_le result

end Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
