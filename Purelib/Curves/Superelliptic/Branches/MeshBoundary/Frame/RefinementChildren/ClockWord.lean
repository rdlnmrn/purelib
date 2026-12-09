module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Subdivision
public import Purelib.Riemann.Branches.ClearSheetContinuation
public import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Cast
import Purelib.Data.List.Map
import Purelib.Tactic.Ring

/-! # Affine clocks of the original ordered axis descendants -/

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open List.Map (map_append map_congr_left)
open Purelib.Riemann.Branches.ClearSheetContinuation (midpoint midpoint_inside)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (Endpoint ParameterEdge dyadicEdges)
open Purelib.Geometry.Rational.Affine (line)

/-- The affine scalar reading at a parameter of the original edge. -/
private def parameter (first last clock : Rational) : Rational :=
  first + clock * (last - first)

/-- The two midpoint conventions read the same exact affine point. -/
private theorem parameter_midpoint (first last left right : Rational) :
    parameter first last (midpoint left right) =
      PreparedBoxPartitions.midpoint (parameter first last left) (parameter first last right) := by
  rw [PreparedBoxPartitions.midpoint_eq_average]
  apply Rat.Fraction.Field.mul_right_cancel_of_ne (c := 2) (by decide)
  unfold parameter midpoint
  calc
    _ = first * 2 + ((left + right) / 2 * 2) * (last - first) := by ring1
    _ = first * 2 + (left + right) * (last - first) :=
      congrArg (fun clocks : Rational => first * 2 + clocks * (last - first))
        (Rat.Fraction.Field.div_mul_cancel_of_ne (left + right) 2 (by decide))
    _ = (first + left * (last - first)) + (first + right * (last - first)) := by ring1
    _ = _ := (Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)).symm

/-- Every horizontal descendant reads its original pair of affine parameters. -/
private theorem horizontal_clockWord (depth : Nat) (first last height : Rational) (left right : Endpoint) :
    horizontalEdges depth (parameter first last left.parameter) (parameter first last right.parameter) height =
      (dyadicEdges depth left right).map fun (edge : ParameterEdge) =>
        (⟨parameter first last edge.left.parameter, height⟩, ⟨parameter first last edge.right.parameter, height⟩) := by
  let read (edge : ParameterEdge) : Edge :=
    (⟨parameter first last edge.left.parameter, height⟩, ⟨parameter first last edge.right.parameter, height⟩)
  induction depth generalizing left right with
  | zero => rfl
  | succ depth previous =>
    let mid : Endpoint := ⟨midpoint left.parameter right.parameter, midpoint_inside left.inside right.inside⟩
    let p := parameter first last
    let m := PreparedBoxPartitions.midpoint (p left.parameter) (p right.parameter)
    change horizontalEdges depth (p left.parameter) m height ++ horizontalEdges depth m (p right.parameter) height =
      ((dyadicEdges depth left mid ++ dyadicEdges depth mid right).map read)
    have readMid : m = p mid.parameter := (parameter_midpoint first last left.parameter right.parameter).symm
    rw [map_append, readMid]
    exact congrArg₂ List.append (previous left mid) (previous mid right)

/-- Every vertical descendant reads its original pair of affine parameters. -/
private theorem vertical_clockWord (depth : Nat) (first last width : Rational) (left right : Endpoint) :
    verticalEdges depth width (parameter first last left.parameter) (parameter first last right.parameter) =
      (dyadicEdges depth left right).map fun (edge : ParameterEdge) =>
        (⟨width, parameter first last edge.left.parameter⟩, ⟨width, parameter first last edge.right.parameter⟩) := by
  let read (edge : ParameterEdge) : Edge :=
    (⟨width, parameter first last edge.left.parameter⟩, ⟨width, parameter first last edge.right.parameter⟩)
  induction depth generalizing left right with
  | zero => rfl
  | succ depth previous =>
    let mid : Endpoint := ⟨midpoint left.parameter right.parameter, midpoint_inside left.inside right.inside⟩
    let p := parameter first last
    let m := PreparedBoxPartitions.midpoint (p left.parameter) (p right.parameter)
    change verticalEdges depth width (p left.parameter) m ++ verticalEdges depth width m (p right.parameter) =
      ((dyadicEdges depth left mid ++ dyadicEdges depth mid right).map read)
    have readMid : m = p mid.parameter := (parameter_midpoint first last left.parameter right.parameter).symm
    rw [map_append, readMid]
    exact congrArg₂ List.append (previous left mid) (previous mid right)

/-- An affine line on the original horizontal direction keeps its imaginary coordinate. -/
private theorem horizontal_line (first last : Canonical) (same : first.im = last.im) (clock : Rational) :
    line first (last - first) clock = ⟨parameter first.re last.re clock, first.im⟩ := by
  unfold parameter
  apply Gaussian.Basic.ext
  all_goals
    simp only [line, Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im,
      ← same]
    ring1

/-- An affine line on the original vertical direction keeps its real coordinate. -/
private theorem vertical_line (first last : Canonical) (same : first.re = last.re) (clock : Rational) :
    line first (last - first) clock = ⟨first.re, parameter first.im last.im clock⟩ := by
  unfold parameter
  apply Gaussian.Basic.ext
  all_goals
    simp only [line, Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im,
      ← same]
    ring1

/-- The original axis descendants are the original dyadic parameter edges in affine coordinates.

The equality retains the signed traversal by using both original
endpoints in order, including when the chosen axis decreases.
-/
public theorem descendants_clockWord (depth : Nat) (edge : Edge)
    (axis : edge.1.im = edge.2.im ∨ edge.1.re = edge.2.re) :
    descendants depth edge = (dyadicEdges depth .first .last).map fun (child : ParameterEdge) =>
      (line edge.1 (edge.2 - edge.1) child.left.parameter, line edge.1 (edge.2 - edge.1) child.right.parameter) := by
  have first (a b : Rational) : parameter a b 0 = a := by unfold parameter; ring1
  have last (a b : Rational) : parameter a b 1 = b := by unfold parameter; ring1
  by_cases horizontal : edge.1.im = edge.2.im
  · rw [descendants_of_horizontal depth edge horizontal]
    have native := horizontal_clockWord depth edge.1.re edge.2.re edge.1.im .first .last
    change horizontalEdges depth (parameter edge.1.re edge.2.re 0) (parameter edge.1.re edge.2.re 1)
      edge.1.im = _ at native
    rw [first, last] at native
    exact native.trans (map_congr_left (fun child _ => congrArg₂ Prod.mk
        (horizontal_line edge.1 edge.2 horizontal child.left.parameter).symm
        (horizontal_line edge.1 edge.2 horizontal child.right.parameter).symm))
  · rw [descendants_of_not_horizontal depth edge horizontal]
    have vertical := axis.elim (fun same => (horizontal same).elim) id
    have native := vertical_clockWord depth edge.1.im edge.2.im edge.1.re .first .last
    change verticalEdges depth edge.1.re (parameter edge.1.im edge.2.im 0)
      (parameter edge.1.im edge.2.im 1) = _ at native
    rw [first, last] at native
    exact native.trans (map_congr_left (fun child _ => congrArg₂ Prod.mk
        (vertical_line edge.1 edge.2 vertical child.left.parameter).symm
        (vertical_line edge.1 edge.2 vertical child.right.parameter).symm))

end Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary
