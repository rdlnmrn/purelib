module

public import Purelib.Geometry.Rational.Affine
public import Purelib.Geometry.Rational.Affine.ParameterSubdivision
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Subdivision
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.Map
import Purelib.Tactic.Ring

/-! An original finite parameter subdivision maps to the same directed
axis word under its retained affine segment. The input parameter endpoints
and their interval records remain the original subdivision owners. -/

public section

namespace Purelib.Geometry.Rational.Affine

open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Cast
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.ClearSheetContinuation

/-- The real coordinate of the retained affine segment is its scalar interpolation. -/
private theorem segment_re (first last : Gaussian.Basic.Canonical) (time : Fraction.Rational) :
    (line first (last - first) time).re = first.re + time * (last.re - first.re) := by
  simp only [line, Gaussian.Basic.add_re, Gaussian.Basic.mul_re, Gaussian.Basic.sub_re,
    Gaussian.Basic.sub_im, ofCoordinate_re, ofCoordinate_im]
  ring1

/-- The imaginary coordinate of the retained affine segment is its scalar interpolation. -/
private theorem segment_im (first last : Gaussian.Basic.Canonical) (time : Fraction.Rational) :
    (line first (last - first) time).im = first.im + time * (last.im - first.im) := by
  simp only [line, Gaussian.Basic.add_im, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re,
    Gaussian.Basic.sub_im, ofCoordinate_re, ofCoordinate_im]
  ring1

/-- An affine scalar reading preserves the two original midpoint formulas. -/
private theorem scalar_midpoint (origin direction left right : Fraction.Rational) :
    origin + midpoint left right * direction =
      PreparedBoxPartitions.midpoint (origin + left * direction) (origin + right * direction) := by
  apply Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Fraction.Rational) ≠ 0)
  calc
    _ = origin * 2 + ((left + right) / 2 * 2) * direction := by unfold midpoint; ring1
    _ = origin * 2 + (left + right) * direction :=
      congrArg (fun value => origin * 2 + value * direction)
        (Fraction.Field.div_mul_cancel_of_ne (left + right) 2 (by decide))
    _ = (origin + left * direction) * 2 +
        ((origin + right * direction) - (origin + left * direction)) := by ring1
    _ = (origin + left * direction) * 2 +
        (((origin + right * direction) - (origin + left * direction)) / 2 * 2) :=
      congrArg (fun value => (origin + left * direction) * 2 + value)
        (Fraction.Field.div_mul_cancel_of_ne
          ((origin + right * direction) - (origin + left * direction)) 2 (by decide)).symm
    _ = _ := by unfold PreparedBoxPartitions.midpoint; ring1

/-- Affine interpolation preserves the scalar midpoint of its two real coordinate readings. -/
private theorem segment_midpoint_re (first last : Gaussian.Basic.Canonical) (left right : Fraction.Rational) :
    (line first (last - first) (midpoint left right)).re =
      PreparedBoxPartitions.midpoint (line first (last - first) left).re (line first (last - first) right).re := by
  rewrite [segment_re, segment_re, segment_re]
  exact scalar_midpoint first.re (last.re - first.re) left right

/-- Affine interpolation preserves the scalar midpoint of its two imaginary coordinate readings. -/
private theorem segment_midpoint_im (first last : Gaussian.Basic.Canonical) (left right : Fraction.Rational) :
    (line first (last - first) (midpoint left right)).im =
      PreparedBoxPartitions.midpoint (line first (last - first) left).im (line first (last - first) right).im := by
  rewrite [segment_im, segment_im, segment_im]
  exact scalar_midpoint first.im (last.im - first.im) left right

/-- The actual parameter intervals of a horizontal segment read its same ordered coordinate subdivision. -/
theorem dyadicEdges_horizontal (first last : Gaussian.Basic.Canonical) (horizontal : first.im = last.im)
    (depth : Nat) (left right : Subdivision.Endpoint) :
    (Subdivision.dyadicEdges depth left right).map (fun edge =>
      (line first (last - first) edge.left.parameter, line first (last - first) edge.right.parameter)) =
      PreparedBoxBoundary.horizontalEdges depth (line first (last - first) left.parameter).re
        (line first (last - first) right.parameter).re first.im := by
  have asPoint (time : Fraction.Rational) : line first (last - first) time =
      (⟨(line first (last - first) time).re, first.im⟩ : Gaussian.Basic.Canonical) := by
    apply Gaussian.Basic.ext
    · rfl
    · rewrite [segment_im, ← horizontal]
      ring1
  induction depth generalizing left right with
  | zero => exact congrArg (fun edge => [edge]) (congrArg₂ Prod.mk (asPoint _) (asPoint _))
  | succ depth previous =>
      let middle : Subdivision.Endpoint := ⟨midpoint left.parameter right.parameter,
        midpoint_inside left.inside right.inside⟩
      change ((Subdivision.dyadicEdges depth left middle ++ Subdivision.dyadicEdges depth middle right).map _) = _
      rewrite [Map.map_append, previous left middle, previous middle right]
      have split := segment_midpoint_re first last left.parameter right.parameter
      change (line first (last - first) middle.parameter).re = _ at split
      rewrite [split]
      rfl

/-- The actual parameter intervals of a vertical segment read its same ordered coordinate subdivision. -/
theorem dyadicEdges_vertical (first last : Gaussian.Basic.Canonical) (vertical : first.re = last.re)
    (depth : Nat) (left right : Subdivision.Endpoint) :
    (Subdivision.dyadicEdges depth left right).map (fun edge =>
      (line first (last - first) edge.left.parameter, line first (last - first) edge.right.parameter)) =
      PreparedBoxBoundary.verticalEdges depth first.re (line first (last - first) left.parameter).im
        (line first (last - first) right.parameter).im := by
  have asPoint (time : Fraction.Rational) : line first (last - first) time =
      (⟨first.re, (line first (last - first) time).im⟩ : Gaussian.Basic.Canonical) := by
    apply Gaussian.Basic.ext
    · rewrite [segment_re, ← vertical]
      ring1
    · rfl
  induction depth generalizing left right with
  | zero => exact congrArg (fun edge => [edge]) (congrArg₂ Prod.mk (asPoint _) (asPoint _))
  | succ depth previous =>
      let middle : Subdivision.Endpoint := ⟨midpoint left.parameter right.parameter,
        midpoint_inside left.inside right.inside⟩
      change ((Subdivision.dyadicEdges depth left middle ++ Subdivision.dyadicEdges depth middle right).map _) = _
      rewrite [Map.map_append, previous left middle, previous middle right]
      have split := segment_midpoint_im first last left.parameter right.parameter
      change (line first (last - first) middle.parameter).im = _ at split
      rewrite [split]
      rfl

/-- A complete unit parameter subdivision reads exactly the original directed axis edge's descendants.

The two endpoint records and every intervening ParameterEdge are the actual
original subdivision inputs. Horizontal and vertical signs are determined
by the original ordered endpoint coordinates, including descending sides.
-/
theorem dyadicEdges_axis (first last : Gaussian.Basic.Canonical)
    (axis : first.im = last.im ∨ first.re = last.re) (depth : Nat)
    (left right : Subdivision.Endpoint) (left_eq : left.parameter = 0) (right_eq : right.parameter = 1) :
    (Subdivision.dyadicEdges depth left right).map (fun edge =>
      (line first (last - first) edge.left.parameter, line first (last - first) edge.right.parameter)) =
      PreparedBoxBoundary.descendants depth (first, last) := by
  have initial : line first (last - first) left.parameter = first :=
    (congrArg (line first (last - first)) left_eq).trans (line_zero first (last - first))
  have terminal : line first (last - first) right.parameter = last :=
    (congrArg (line first (last - first)) right_eq).trans (line_one first last)
  by_cases horizontal : first.im = last.im
  · exact (dyadicEdges_horizontal first last horizontal depth left right).trans
      ((congrArg₂ (fun lower upper => PreparedBoxBoundary.horizontalEdges depth lower upper first.im)
        (congrArg Gaussian.Basic.Canonical.re initial) (congrArg Gaussian.Basic.Canonical.re terminal)).trans
        (PreparedBoxBoundary.descendants_of_horizontal depth (first, last) horizontal).symm)
  · exact (dyadicEdges_vertical first last (axis.resolve_left horizontal) depth left right).trans
      ((congrArg₂ (fun lower upper => PreparedBoxBoundary.verticalEdges depth first.re lower upper)
        (congrArg Gaussian.Basic.Canonical.im initial) (congrArg Gaussian.Basic.Canonical.im terminal)).trans
        (PreparedBoxBoundary.descendants_of_not_horizontal depth (first, last) horizontal).symm)

end Purelib.Geometry.Rational.Affine
