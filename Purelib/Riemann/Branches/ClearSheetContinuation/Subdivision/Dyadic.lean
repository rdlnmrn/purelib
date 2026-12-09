module

public import Purelib.Riemann.Branches.ClearSheetContinuation
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Riemann.Meshes.UniformPrimitiveMesh
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation
import Purelib.Geometry.Rational.Affine
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Original dyadic endpoint containment and paid finite widths

Every actual edge of the original dyadic list retains its original order
inside its original interval. The finite mesh width law then supplies exact
squared-width payments at every chosen minimum, without changing that list.
-/

public section

namespace Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision

open Purelib
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Riemann.Meshes

/-- Every original dyadic edge lies in its original ordered interval with the SAME left-to-right orientation. -/
theorem dyadicEdges_bounds (depth : Nat) (left right : Endpoint) (ordered : left.parameter ≤ right.parameter)
    (edge : ParameterEdge) (member : edge ∈ dyadicEdges depth left right) :
    left.parameter ≤ edge.left.parameter ∧ edge.left.parameter ≤ edge.right.parameter ∧
      edge.right.parameter ≤ right.parameter := by
  induction depth generalizing left right with
  | zero =>
      have same := Membership.mem_singleton.mp member
      cases same
      exact ⟨Fraction.Order.Basic.le_refl _, ordered, Fraction.Order.Basic.le_refl _⟩
  | succ depth retained =>
      let middle : Endpoint :=
        ⟨midpoint left.parameter right.parameter, midpoint_inside left.inside right.inside⟩
      change edge ∈ dyadicEdges depth left middle ++ dyadicEdges depth middle right at member
      cases Membership.mem_append.mp member with
      | inl first =>
          have bounds := retained left middle (left_le_midpoint ordered) first
          exact ⟨bounds.1, bounds.2.1, bounds.2.2.trans (midpoint_le_right ordered)⟩
      | inr last =>
          have bounds := retained middle right (midpoint_le_right ordered) last
          exact ⟨(left_le_midpoint ordered).trans bounds.1, bounds.2.1, bounds.2.2⟩

/-- A point of an original ordered dyadic edge remains within one full original interval width of its left source. -/
theorem dyadicEdges_source_distance_le (depth : Nat) (left right : Endpoint)
    (ordered : left.parameter ≤ right.parameter) (edge : ParameterEdge)
    (member : edge ∈ dyadicEdges depth left right) (time : Fraction.Rational)
    (inside : edge.left.parameter ≤ time ∧ time ≤ edge.right.parameter) :
    (time - left.parameter) ^ 2 ≤ (right.parameter - left.parameter) ^ 2 := by
  have bounds := dyadicEdges_bounds depth left right ordered edge member
  have lower := Arithmetic.sub_nonneg_direct (bounds.1.trans inside.1)
  have upper := Arithmetic.sub_le_sub_right_direct
    (inside.2.trans bounds.2.2) left.parameter
  exact Arithmetic.pow_le_pow_direct lower upper 2

/-- The squared width of an original ordered unit-interval edge is at most one. -/
theorem endpoint_width_le_one (left right : Endpoint) (ordered : left.parameter ≤ right.parameter) :
    (right.parameter - left.parameter) ^ 2 ≤ (1 : Fraction.Rational) := by
  have upper := Arithmetic.sub_le_sub_direct right.inside.2 left.inside.1
  have unit : (1 : Fraction.Rational) - 0 = 1 := by ring1
  rewrite [unit] at upper
  have squared := Arithmetic.pow_le_pow_direct
    (Arithmetic.sub_nonneg_direct ordered) upper 2
  exact squared.trans_eq (of_decide_eq_true rfl : (1 : Fraction.Rational) ^ 2 = 1)

/-- Every original dyadic edge at a sufficient finite depth pays the retained unit quarter-radius minimum. -/
theorem dyadicEdges_width_le (depth minimum : Nat) (enough : minimum ≤ depth) (left right : Endpoint)
    (ordered : left.parameter ≤ right.parameter) (edge : ParameterEdge)
    (member : edge ∈ dyadicEdges depth left right) :
    (edge.right.parameter - edge.left.parameter) ^ 2 ≤ quarterRadius 1 minimum := by
  rewrite [UniformPrimitiveMesh.dyadicEdges_width depth left right edge member]
  exact (quarterRadius_scale_mono (endpoint_width_le_one left right ordered) depth).trans
    (quarterRadius_antitone (of_decide_eq_true rfl : (0 : Fraction.Rational) ≤ 1) enough)

/-- Points in the same original unit dyadic edge obey its affine quadrance bound.

The two clocks may be selected independently inside the retained edge. The
bound uses the original direction's quadrance and the same dyadic depth.
-/
theorem dyadicEdges_affine_distance_le (depth : Nat) (origin direction : Canonical)
    (edge : ParameterEdge) (member : edge ∈ dyadicEdges depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (first last : Endpoint)
    (firstInside : edge.left.parameter ≤ first.parameter ∧ first.parameter ≤ edge.right.parameter)
    (lastInside : edge.left.parameter ≤ last.parameter ∧ last.parameter ≤ edge.right.parameter) :
    normSq (Affine.line origin direction first.parameter -
      Affine.line origin direction last.parameter) ≤
        quarterRadius (normSq direction) depth := by
  have gap := (edge.squared_between_le first.parameter last.parameter firstInside lastInside).trans_eq
    ((dyadicEdges_displacement depth
      (⟨0, by constructor <;> decide⟩ : Endpoint) ⟨1, by constructor <;> decide⟩ member).trans
        (congrArg (fun value : Fraction.Rational => quarterRadius value depth)
          (show ((0 : Fraction.Rational) - 1) ^ 2 = 1 by decide)))
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct gap
    (Data.Gaussian.Norm.Basic.normSq_nonneg direction)
  have scalar : normSq direction * quarterRadius 1 depth =
      quarterRadius (normSq direction) depth := by
    simp only [-eq_self, -iff_self, quarterRadius_eq_mul_pow]
    ring1
  exact (Affine.normSq_line_sub origin direction first.parameter last.parameter).trans_le
    (scaled.trans_eq scalar)

/-- A retained finite depth payment bounds every pair of readings in the same original dyadic edge.

The affine map and the original edge occurrence are unchanged. Both
readings may be selected independently inside that edge; every depth
beyond the saved search stage pays the same retained positive request.
-/
theorem dyadicEdges_affine_distance_lt {initial depth : Nat} (origin direction : Canonical)
    {target : Fraction.Rational}
    (selection : Approximation.Rational.Geometric.Search.Selection (normSq direction) initial target)
    (later : selection.stage ≤ depth) (edge : ParameterEdge)
    (member : edge ∈ dyadicEdges depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (first last : Endpoint)
    (firstInside : edge.left.parameter ≤ first.parameter ∧ first.parameter ≤ edge.right.parameter)
    (lastInside : edge.left.parameter ≤ last.parameter ∧ last.parameter ≤ edge.right.parameter) :
    normSq (Affine.line origin direction first.parameter - Affine.line origin direction last.parameter) < target :=
  (dyadicEdges_affine_distance_le depth origin direction edge member first last firstInside lastInside).trans_lt
    (selection.later_accurate later)

/-- The original constant parameter edge occurs at every dyadic depth of that same constant interval.

Only its original endpoint records and midpoint recursion are used.
Repeated edge occurrences are not removed or identified with a different
subdivision; this membership certificate chooses no root or Owner.
-/
theorem dyadicEdges_constant_member (depth : Nat) (point : Endpoint) :
    (⟨point, point⟩ : ParameterEdge) ∈ dyadicEdges depth point point := by
  induction depth with
  | zero => exact Data.List.Membership.mem_singleton.mpr rfl
  | succ depth ih =>
    let middle : Endpoint :=
      ⟨midpoint point.parameter point.parameter, midpoint_inside point.inside point.inside⟩
    have same : middle = point := congrArg ParameterEdge.right
      (ParameterEdge.eq_of_parameters (⟨point, middle⟩ : ParameterEdge) ⟨point, point⟩
        ⟨rfl, Fraction.Order.Basic.le_antisymm _ _
          (midpoint_le_right (Fraction.Order.Basic.le_refl _))
          (left_le_midpoint (Fraction.Order.Basic.le_refl _))⟩)
    change (⟨point, point⟩ : ParameterEdge) ∈
      dyadicEdges depth point middle ++ dyadicEdges depth middle point
    apply Data.List.Membership.mem_append.mpr
    exact Or.inl (Eq.mpr (congrArg (fun finish : Endpoint =>
      (⟨point, point⟩ : ParameterEdge) ∈ dyadicEdges depth point finish) same) ih)

end Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision

end
