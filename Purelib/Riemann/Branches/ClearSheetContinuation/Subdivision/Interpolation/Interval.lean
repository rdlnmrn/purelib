module

public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Affine.Triangle.Right
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Inverse clocks of positive parameter edges

An actual point of a strictly ordered edge has an original unit Endpoint
as its normalized clock. Its exact inverse and subinterval laws transport
whole-interval bounds without replacing the original affine parameter.
-/

public section

namespace Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision

open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- Every point of the original interval belongs to one actual retained dyadic edge.

The finite midpoint recursion selects its left or right child using the
same rational point. Its witness remains a member of the original edge
list at the requested depth, including interval endpoints.
-/
theorem dyadicEdges_cover (depth : Nat) (left right : Endpoint) (point : Coordinate)
    (inside : left.parameter ≤ point ∧ point ≤ right.parameter) :
    ∃ edge : ParameterEdge, edge ∈ dyadicEdges depth left right ∧
      edge.left.parameter ≤ point ∧ point ≤ edge.right.parameter := by
  induction depth generalizing left right with
  | zero =>
    exact ⟨⟨left, right⟩, List.Mem.head _, inside⟩
  | succ depth inductionHypothesis =>
    let middle : Endpoint :=
      ⟨midpoint left.parameter right.parameter, midpoint_inside left.inside right.inside⟩
    rcases Basic.le_total point middle.parameter with earlier | later
    · obtain ⟨edge, member, bounded⟩ := inductionHypothesis left middle ⟨inside.1, earlier⟩
      exact ⟨edge, Membership.mem_append.mpr (Or.inl member), bounded⟩
    · obtain ⟨edge, member, bounded⟩ := inductionHypothesis middle right ⟨later, inside.2⟩
      exact ⟨edge, Membership.mem_append.mpr (Or.inr member), bounded⟩

namespace EndpointWord

/-- An original interval point has an adjacent-edge witness in this same retained endpoint word.

The bounded edge index reads the original dyadic list, and both endpoint
bounds use its consecutive positions in the supplied word. No endpoint
word or query bank is reconstructed.
-/
theorem cover {depth : Nat} {left right : Endpoint} (word : EndpointWord depth left right)
    (point : Coordinate) (inside : left.parameter ≤ point ∧ point ≤ right.parameter) :
    ∃ edge : Fin (dyadicEdges depth left right).length,
      (word.get (word.leftIndex edge)).parameter ≤ point ∧
        point ≤ (word.get (word.rightIndex edge)).parameter := by
  obtain ⟨selected, member, bounded⟩ := dyadicEdges_cover depth left right point inside
  obtain ⟨index, indexBound, selectedRead⟩ := List.getElem_of_mem member
  let edge : Fin (dyadicEdges depth left right).length := ⟨index, indexBound⟩
  have firstRead := (congrArg Endpoint.parameter (word.get_leftIndex edge)).trans
    (congrArg (fun value : ParameterEdge => value.left.parameter) selectedRead)
  have lastRead := (congrArg Endpoint.parameter (word.get_rightIndex edge)).trans
    (congrArg (fun value : ParameterEdge => value.right.parameter) selectedRead)
  exact ⟨edge, firstRead.trans_le bounded.1, bounded.2.trans_eq lastRead.symm⟩

end EndpointWord

namespace ParameterEdge

/-- Normalize an actual point between the same strictly ordered endpoints to its original unit clock. -/
def inverseClock (edge : ParameterEdge) (ordered : edge.left.parameter < edge.right.parameter)
    (point : Coordinate) (inside : edge.left.parameter ≤ point ∧ point ≤ edge.right.parameter) : Endpoint :=
  ⟨(point - edge.left.parameter) / (edge.right.parameter - edge.left.parameter),
    Field.fraction_inside ordered inside⟩

/-- The retained inverse clock reads the same exact normalized rational displacement. -/
theorem inverseClock_parameter (edge : ParameterEdge) (ordered : edge.left.parameter < edge.right.parameter)
    (point : Coordinate) (inside : edge.left.parameter ≤ point ∧ point ≤ edge.right.parameter) :
    (edge.inverseClock ordered point inside).parameter =
      (point - edge.left.parameter) / (edge.right.parameter - edge.left.parameter) := by rfl

/-- Interpolating the retained inverse clock returns its same original point exactly. -/
theorem interpolate_inverseClock (edge : ParameterEdge) (ordered : edge.left.parameter < edge.right.parameter)
    (point : Coordinate) (inside : edge.left.parameter ≤ point ∧ point ≤ edge.right.parameter) :
    (edge.interpolate (edge.inverseClock ordered point inside).parameter
      (edge.inverseClock ordered point inside).inside).parameter = point := by
  have positive := Arithmetic.sub_pos_direct ordered
  rewrite [edge.interpolate_parameter, edge.inverseClock_parameter]
  calc
    (1 - (point - edge.left.parameter) / (edge.right.parameter - edge.left.parameter)) * edge.left.parameter +
        ((point - edge.left.parameter) / (edge.right.parameter - edge.left.parameter)) * edge.right.parameter =
      edge.left.parameter + ((point - edge.left.parameter) /
        (edge.right.parameter - edge.left.parameter)) * (edge.right.parameter - edge.left.parameter) := by
          ring1
    _ = edge.left.parameter + (point - edge.left.parameter) :=
      congrArg (fun value : Coordinate => edge.left.parameter + value)
        (Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne')
    _ = point := by ring1

/-- Interpolation along ordered endpoints preserves the order of the original unit clocks. -/
theorem interpolate_ordered (edge : ParameterEdge) (ordered : edge.left.parameter ≤ edge.right.parameter)
    (first last : Endpoint) (clocks : first.parameter ≤ last.parameter) :
    (edge.interpolate first.parameter first.inside).parameter ≤
      (edge.interpolate last.parameter last.inside).parameter := by
  have difference := Arithmetic.sub_nonneg_direct ordered
  have moved := Arithmetic.mul_le_mul_of_nonneg_left_direct clocks difference
  have translated := Arithmetic.add_le_add_direct (Basic.le_refl edge.left.parameter) moved
  have firstRead : (edge.interpolate first.parameter first.inside).parameter =
      edge.left.parameter + (edge.right.parameter - edge.left.parameter) * first.parameter :=
    (edge.interpolate_parameter first.parameter first.inside).trans (by ring1)
  have lastRead : (edge.interpolate last.parameter last.inside).parameter =
      edge.left.parameter + (edge.right.parameter - edge.left.parameter) * last.parameter :=
    (edge.interpolate_parameter last.parameter last.inside).trans (by ring1)
  exact firstRead.trans_le (translated.trans_eq lastRead.symm)

/-- An actual point between two interpolated clocks has its inverse clock between those same original clocks.

Both global edge membership and the local clock inequalities are retained.
Positive-denominator order laws use the same original endpoint difference;
no interval retraction or outside-edge value is introduced.
-/
theorem inverseClock_between (edge : ParameterEdge) (ordered : edge.left.parameter < edge.right.parameter)
    (first last : Endpoint) (point : Coordinate)
    (inside : edge.left.parameter ≤ point ∧ point ≤ edge.right.parameter)
    (between : (edge.interpolate first.parameter first.inside).parameter ≤ point ∧
      point ≤ (edge.interpolate last.parameter last.inside).parameter) :
    first.parameter ≤ (edge.inverseClock ordered point inside).parameter ∧
      (edge.inverseClock ordered point inside).parameter ≤ last.parameter := by
  have positive := Arithmetic.sub_pos_direct ordered
  have firstRead : (edge.interpolate first.parameter first.inside).parameter - edge.left.parameter =
      first.parameter * (edge.right.parameter - edge.left.parameter) :=
    (congrArg (fun value : Coordinate => value - edge.left.parameter)
      (edge.interpolate_parameter first.parameter first.inside)).trans (by ring1)
  have lastRead : (edge.interpolate last.parameter last.inside).parameter - edge.left.parameter =
      last.parameter * (edge.right.parameter - edge.left.parameter) :=
    (congrArg (fun value : Coordinate => value - edge.left.parameter)
      (edge.interpolate_parameter last.parameter last.inside)).trans (by ring1)
  rewrite [edge.inverseClock_parameter]
  exact ⟨(Field.le_div_iff_pos positive).mpr
      (firstRead.symm.trans_le (Arithmetic.sub_le_sub_right_direct between.1 edge.left.parameter)),
    (Field.div_le_iff_pos positive).mpr
      ((Arithmetic.sub_le_sub_right_direct between.2 edge.left.parameter).trans_eq lastRead)⟩

end ParameterEdge

namespace EndpointWord

open Purelib.Data
open Purelib.Geometry.Rational.Affine

/-- A bounded edge of the retained word has the strict order of its original dyadic occurrence. -/
private theorem edge_strict {depth : Nat} {left right : Endpoint}
    (word : EndpointWord depth left right) (ordered : left.parameter < right.parameter)
    (edge : Fin (dyadicEdges depth left right).length) :
    (word.get (word.leftIndex edge)).parameter < (word.get (word.rightIndex edge)).parameter := by
  have strict := dyadicEdges_strict depth left right ordered _ (List.getElem_mem edge.isLt)
  exact Eq.mpr (congrArg₂ (fun first last : Endpoint => first.parameter < last.parameter)
    (word.get_leftIndex edge) (word.get_rightIndex edge)) strict

/-- Interpolating an original parameter edge reads the same vertical affine side. -/
private theorem interpolate_vertical (horizontal : Coordinate) (edge : ParameterEdge) (clock : Endpoint) :
    line (⟨horizontal, edge.left.parameter⟩ : Gaussian.Basic.Canonical)
        (⟨horizontal, edge.right.parameter⟩ - ⟨horizontal, edge.left.parameter⟩) clock.parameter =
      ⟨horizontal, (edge.interpolate clock.parameter clock.inside).parameter⟩ := by
  rewrite [edge.interpolate_parameter]
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1

/-- Two independently subdivided vertical sides cover the rectangle by their original oriented fans.

Each alternative retains an actual edge index of the supplied endpoint
word. The right fan follows its original upward edge; the left fan reads
that same indexed edge downward with its reflected local clock. The two
words may have different depths, and neither is refined or rebuilt.
-/
theorem rectangle_fans {leftDepth rightDepth : Nat}
    (leftWord : EndpointWord leftDepth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (rightWord : EndpointWord rightDepth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    {x0 x1 : Coordinate} (ordered : x0 < x1) (point : Gaussian.Basic.Canonical)
    (horizontal : x0 ≤ point.re ∧ point.re ≤ x1) (vertical : 0 ≤ point.im ∧ point.im ≤ 1) :
    (∃ edge : Fin (dyadicEdges rightDepth
        ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩).length,
      Triangle.Contains
        ⟨x1, (rightWord.get (rightWord.leftIndex edge)).parameter⟩
        ⟨x1, (rightWord.get (rightWord.rightIndex edge)).parameter⟩ ⟨x0, 1⟩ point) ∨
    (∃ edge : Fin (dyadicEdges leftDepth
        ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩).length,
      Triangle.Contains
        ⟨x0, (leftWord.get (leftWord.rightIndex edge)).parameter⟩
        ⟨x0, (leftWord.get (leftWord.leftIndex edge)).parameter⟩ ⟨x1, 0⟩ point) := by
  rcases Triangle.Right.rectangle_fans ordered point horizontal vertical with upper | lower
  · obtain ⟨outer, inner, outerUnit, innerUnit, pointRead⟩ := upper
    obtain ⟨edge, bounded⟩ := rightWord.cover inner innerUnit
    let selected : ParameterEdge :=
      ⟨rightWord.get (rightWord.leftIndex edge), rightWord.get (rightWord.rightIndex edge)⟩
    have strict : selected.left.parameter < selected.right.parameter :=
      edge_strict rightWord (by decide) edge
    let clock := selected.inverseClock strict inner bounded
    have sideRead :
        line (⟨x1, selected.left.parameter⟩ : Gaussian.Basic.Canonical)
            (⟨x1, selected.right.parameter⟩ - ⟨x1, selected.left.parameter⟩) clock.parameter =
          ⟨x1, inner⟩ :=
      (interpolate_vertical x1 selected clock).trans
        (congrArg (fun value : Coordinate => (⟨x1, value⟩ : Gaussian.Basic.Canonical))
          (selected.interpolate_inverseClock strict inner bounded))
    have determinantRead :
        Triangle.determinant ⟨x1, selected.left.parameter⟩ ⟨x1, selected.right.parameter⟩ ⟨x0, 1⟩ =
          (x1 - x0) * (selected.right.parameter - selected.left.parameter) := by
      unfold Triangle.determinant
      ring1
    have positive :
        0 < Triangle.determinant ⟨x1, selected.left.parameter⟩ ⟨x1, selected.right.parameter⟩ ⟨x0, 1⟩ :=
      Eq.mpr (congrArg (fun value : Coordinate => 0 < value) determinantRead)
        (Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered) (Arithmetic.sub_pos_direct strict))
    have sideInside :
        Triangle.Contains ⟨x1, selected.left.parameter⟩ ⟨x1, selected.right.parameter⟩ ⟨x0, 1⟩
          (⟨x1, inner⟩ : Gaussian.Basic.Canonical) :=
      Eq.mp (congrArg
        (Triangle.Contains ⟨x1, selected.left.parameter⟩ ⟨x1, selected.right.parameter⟩ ⟨x0, 1⟩)
        sideRead) (Triangle.contains_firstSide _ _ _ clock.inside)
    have inside := Triangle.contains_line
      (⟨x1, selected.left.parameter⟩ : Gaussian.Basic.Canonical) ⟨x1, selected.right.parameter⟩
      ⟨x0, 1⟩ ⟨x0, 1⟩ ⟨x1, inner⟩ positive (Triangle.contains_third _ _ _) sideInside outerUnit
    exact Or.inl ⟨edge, Eq.mp (congrArg
      (Triangle.Contains ⟨x1, selected.left.parameter⟩ ⟨x1, selected.right.parameter⟩ ⟨x0, 1⟩)
      pointRead) inside⟩
  · obtain ⟨outer, inner, outerUnit, innerUnit, pointRead⟩ := lower
    obtain ⟨edge, bounded⟩ := leftWord.cover inner innerUnit
    let selected : ParameterEdge :=
      ⟨leftWord.get (leftWord.leftIndex edge), leftWord.get (leftWord.rightIndex edge)⟩
    have strict : selected.left.parameter < selected.right.parameter :=
      edge_strict leftWord (by decide) edge
    let clock := selected.inverseClock strict inner bounded
    have reflectedUnit : 0 ≤ 1 - clock.parameter ∧ 1 - clock.parameter ≤ 1 :=
      ⟨Arithmetic.sub_nonneg_direct clock.inside.2,
        (Arithmetic.sub_le_sub_left_direct clock.inside.1 1).trans_eq (by ring1)⟩
    have sideRead :
        line (⟨x0, selected.right.parameter⟩ : Gaussian.Basic.Canonical)
            (⟨x0, selected.left.parameter⟩ - ⟨x0, selected.right.parameter⟩) (1 - clock.parameter) =
          ⟨x0, inner⟩ :=
      (Segment.line_reverse ⟨x0, selected.left.parameter⟩ ⟨x0, selected.right.parameter⟩ clock.parameter).trans
        ((interpolate_vertical x0 selected clock).trans
          (congrArg (fun value : Coordinate => (⟨x0, value⟩ : Gaussian.Basic.Canonical))
            (selected.interpolate_inverseClock strict inner bounded)))
    have determinantRead :
        Triangle.determinant ⟨x0, selected.right.parameter⟩ ⟨x0, selected.left.parameter⟩ ⟨x1, 0⟩ =
          (x1 - x0) * (selected.right.parameter - selected.left.parameter) := by
      unfold Triangle.determinant
      ring1
    have positive :
        0 < Triangle.determinant ⟨x0, selected.right.parameter⟩ ⟨x0, selected.left.parameter⟩ ⟨x1, 0⟩ :=
      Eq.mpr (congrArg (fun value : Coordinate => 0 < value) determinantRead)
        (Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered) (Arithmetic.sub_pos_direct strict))
    have sideInside :
        Triangle.Contains ⟨x0, selected.right.parameter⟩ ⟨x0, selected.left.parameter⟩ ⟨x1, 0⟩
          (⟨x0, inner⟩ : Gaussian.Basic.Canonical) :=
      Eq.mp (congrArg
        (Triangle.Contains ⟨x0, selected.right.parameter⟩ ⟨x0, selected.left.parameter⟩ ⟨x1, 0⟩)
        sideRead) (Triangle.contains_firstSide _ _ _ reflectedUnit)
    have inside := Triangle.contains_line
      (⟨x0, selected.right.parameter⟩ : Gaussian.Basic.Canonical) ⟨x0, selected.left.parameter⟩
      ⟨x1, 0⟩ ⟨x1, 0⟩ ⟨x0, inner⟩ positive (Triangle.contains_third _ _ _) sideInside outerUnit
    exact Or.inr ⟨edge, Eq.mp (congrArg
      (Triangle.Contains ⟨x0, selected.right.parameter⟩ ⟨x0, selected.left.parameter⟩ ⟨x1, 0⟩)
      pointRead) inside⟩

end EndpointWord

end Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision

end
