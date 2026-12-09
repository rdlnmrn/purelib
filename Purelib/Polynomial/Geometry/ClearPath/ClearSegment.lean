module

public import Purelib.Riemann.Branches.ClearSheetContinuation
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
public import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.List.Map
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! Dyadic parameter edges map to the same ordered coordinate subdivision
of an original affine clear segment. Exact midpoint interpolation identifies
horizontal and vertical words with the retained rectangle subdivision. -/

public section

namespace Purelib.Polynomial.Geometry.ClearPath.ClearSegment

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Geometry
open Purelib.Geometry.Rectangle.Partition
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Data.Gaussian.Cast

variable {polynomial : GaussianPolynomial} {ambient : Rational.Box} {start finish : Gaussian.Basic.Canonical}

/-- Affine interpolation of two parameters follows the same original segment between their retained samples.

The identity holds for every rational parameter and interpolation time.
It retains the original parameterization and both exact sample points.
-/
theorem pointAt_line (segment : ClearSegment polynomial ambient start finish)
    (left right time : Fraction.Rational) :
    segment.pointAt (left + time * (right - left)) =
      Rational.Affine.line (segment.pointAt left) (segment.pointAt right - segment.pointAt left) time := by
  apply Gaussian.Basic.ext <;>
    simp only [segment.pointAt_re, segment.pointAt_im, Rational.Affine.line, Gaussian.Basic.add_re,
      Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re,
      Gaussian.Basic.sub_im, ofCoordinate_re, ofCoordinate_im] <;> ring1

/-- The actual ordered coordinate word of a dyadic subdivision of the same original segment. -/
@[expose] def dyadicEdges (segment : ClearSegment polynomial ambient start finish) (depth : Nat)
    (left right : Subdivision.Endpoint) : List PreparedBoxBoundary.Edge :=
  (Subdivision.dyadicEdges depth left right).map fun edge =>
    (segment.pointAt edge.left.parameter, segment.pointAt edge.right.parameter)

/-- The same mapped dyadic word contains exactly two to its displayed depth coordinate edges. -/
theorem dyadicEdges_length (segment : ClearSegment polynomial ambient start finish) (depth : Nat)
    (left right : Subdivision.Endpoint) : (segment.dyadicEdges depth left right).length = 2 ^ depth :=
  (Map.length_map _ _).trans (Subdivision.dyadicEdges_length depth left right)

/-- Every finite dyadic word retains an actual edge, including stationary endpoint intervals. -/
theorem dyadicEdges_ne_nil (segment : ClearSegment polynomial ambient start finish) (depth : Nat)
    (left right : Subdivision.Endpoint) : segment.dyadicEdges depth left right ≠ [] := by
  intro empty
  have count := segment.dyadicEdges_length depth left right
  rewrite [empty] at count
  exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))).symm count

/-- The mapped dyadic word retains its exact original endpoint samples. -/
theorem dyadicEdges_endpoints (segment : ClearSegment polynomial ambient start finish) (depth : Nat)
    (left right : Subdivision.Endpoint) :
    PathEndpoints Prod.fst Prod.snd (segment.dyadicEdges depth left right)
      (segment.pointAt left.parameter) (segment.pointAt right.parameter) := by
  induction depth generalizing left right with
  | zero => exact .cons (.nil _)
  | succ depth ih =>
      let middle : Subdivision.Endpoint :=
        ⟨midpoint left.parameter right.parameter, midpoint_inside left.inside right.inside⟩
      change PathEndpoints Prod.fst Prod.snd
        ((Subdivision.dyadicEdges depth left middle ++ Subdivision.dyadicEdges depth middle right).map _)
        (segment.pointAt left.parameter) (segment.pointAt right.parameter)
      rewrite [Map.map_append]
      exact PathEndpoints.append (ih left middle) (ih middle right)

/-- Every mapped dyadic edge retains both original parameters inside the requested interval. -/
theorem dyadicEdges_between (segment : ClearSegment polynomial ambient start finish) (depth : Nat)
    (left right : Subdivision.Endpoint) (ordered : left.parameter ≤ right.parameter)
    {edge : PreparedBoxBoundary.Edge} (member : edge ∈ segment.dyadicEdges depth left right) :
    (∃ parameter, left.parameter ≤ parameter ∧ parameter ≤ right.parameter ∧ edge.1 = segment.pointAt parameter) ∧
    (∃ parameter, left.parameter ≤ parameter ∧ parameter ≤ right.parameter ∧ edge.2 = segment.pointAt parameter) := by
  rcases Map.mem_map.mp member with ⟨original, included, same⟩
  have between := Subdivision.dyadicEdges_between depth left right ordered included
  cases same
  exact ⟨⟨original.left.parameter, between.1, between.2.1.trans between.2.2, rfl⟩,
    ⟨original.right.parameter, between.1.trans between.2.1, between.2.2, rfl⟩⟩

/-- Refinement retains every original parameter edge and concatenates its same coordinate descendants in order. -/
theorem dyadicEdges_add (segment : ClearSegment polynomial ambient start finish) (depth extra : Nat)
    (left right : Subdivision.Endpoint) :
    segment.dyadicEdges (depth + extra) left right =
      (Subdivision.dyadicEdges depth left right).flatMap fun edge =>
        segment.dyadicEdges extra edge.left edge.right := by
  rewrite [dyadicEdges, Subdivision.dyadicEdges_add]
  unfold Subdivision.refineDyadicEdges
  have readback : ∀ edges : List Subdivision.ParameterEdge,
      (edges.flatMap fun edge => Subdivision.dyadicEdges extra edge.left edge.right).map
        (fun edge => (segment.pointAt edge.left.parameter, segment.pointAt edge.right.parameter)) =
      edges.flatMap (fun edge => segment.dyadicEdges extra edge.left edge.right) := by
    intro edges
    induction edges with
    | nil => rfl
    | cons edge remaining ih =>
        change ((Subdivision.dyadicEdges extra edge.left edge.right ++
          remaining.flatMap (fun edge => Subdivision.dyadicEdges extra edge.left edge.right)).map _) = _
        rewrite [Map.map_append]
        exact congrArg (List.append (segment.dyadicEdges extra edge.left edge.right)) ih
  exact readback _

/-- The real coordinate of the midpoint sample is the midpoint of the actual endpoint coordinates. -/
private theorem pointAt_midpoint_re (segment : ClearSegment polynomial ambient start finish)
    (left right : Subdivision.Endpoint) :
    (segment.pointAt (midpoint left.parameter right.parameter)).re =
      PreparedBoxPartitions.midpoint (segment.pointAt left.parameter).re (segment.pointAt right.parameter).re := by
  rewrite [segment.pointAt_re, segment.pointAt_re, segment.pointAt_re]
  unfold midpoint PreparedBoxPartitions.midpoint
  apply Fraction.mul_left_cancel_of_nonzero (factor := 2) (by decide)
  calc
    2 * (start.re + (left.parameter + right.parameter) / 2 * (finish.re - start.re)) =
        2 * start.re + ((left.parameter + right.parameter) / 2 * 2) * (finish.re - start.re) := by ring1
    _ = 2 * start.re + (left.parameter + right.parameter) * (finish.re - start.re) := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (2 : Fraction.Rational) ≠ 0)]
      rfl
    _ = 2 * (start.re + left.parameter * (finish.re - start.re)) +
        (start.re + right.parameter * (finish.re - start.re) -
          (start.re + left.parameter * (finish.re - start.re))) := by ring1
    _ = 2 * (start.re + left.parameter * (finish.re - start.re)) +
        ((start.re + right.parameter * (finish.re - start.re) -
          (start.re + left.parameter * (finish.re - start.re))) / 2) * 2 := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (2 : Fraction.Rational) ≠ 0)]
      rfl
    _ = _ := by ring1

/-- The imaginary coordinate of the midpoint sample is the midpoint of the actual endpoint coordinates. -/
private theorem pointAt_midpoint_im (segment : ClearSegment polynomial ambient start finish)
    (left right : Subdivision.Endpoint) :
    (segment.pointAt (midpoint left.parameter right.parameter)).im =
      PreparedBoxPartitions.midpoint (segment.pointAt left.parameter).im (segment.pointAt right.parameter).im := by
  rewrite [segment.pointAt_im, segment.pointAt_im, segment.pointAt_im]
  unfold midpoint PreparedBoxPartitions.midpoint
  apply Fraction.mul_left_cancel_of_nonzero (factor := 2) (by decide)
  calc
    2 * (start.im + (left.parameter + right.parameter) / 2 * (finish.im - start.im)) =
        2 * start.im + ((left.parameter + right.parameter) / 2 * 2) * (finish.im - start.im) := by ring1
    _ = 2 * start.im + (left.parameter + right.parameter) * (finish.im - start.im) := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (2 : Fraction.Rational) ≠ 0)]
      rfl
    _ = 2 * (start.im + left.parameter * (finish.im - start.im)) +
        (start.im + right.parameter * (finish.im - start.im) -
          (start.im + left.parameter * (finish.im - start.im))) := by ring1
    _ = 2 * (start.im + left.parameter * (finish.im - start.im)) +
        ((start.im + right.parameter * (finish.im - start.im) -
          (start.im + left.parameter * (finish.im - start.im))) / 2) * 2 := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (2 : Fraction.Rational) ≠ 0)]
      rfl
    _ = _ := by ring1

/-- A horizontal segment's actual dyadic coordinate word is the same retained rectangle-side subdivision. -/
theorem dyadicEdges_horizontal (segment : ClearSegment polynomial ambient start finish)
    (horizontal : start.im = finish.im) (depth : Nat) (left right : Subdivision.Endpoint) :
    segment.dyadicEdges depth left right = PreparedBoxBoundary.horizontalEdges depth
      (segment.pointAt left.parameter).re (segment.pointAt right.parameter).re start.im := by
  have asPoint (parameter : Fraction.Rational) :
      segment.pointAt parameter = (⟨(segment.pointAt parameter).re, start.im⟩ : Gaussian.Basic.Canonical) := by
    apply Gaussian.Basic.ext
    · rfl
    · rewrite [segment.pointAt_im, ← horizontal]
      ring1
  induction depth generalizing left right with
  | zero => exact congrArg (fun edge => [edge]) (congrArg₂ Prod.mk (asPoint _) (asPoint _))
  | succ depth ih =>
      let middle : Subdivision.Endpoint :=
        ⟨midpoint left.parameter right.parameter, midpoint_inside left.inside right.inside⟩
      change ((Subdivision.dyadicEdges depth left middle ++ Subdivision.dyadicEdges depth middle right).map _) = _
      rewrite [Map.map_append]
      change segment.dyadicEdges depth left middle ++ segment.dyadicEdges depth middle right = _
      rewrite [ih left middle, ih middle right]
      have split := segment.pointAt_midpoint_re left right
      change (segment.pointAt middle.parameter).re = _ at split
      rewrite [split]
      rfl

/-- A vertical segment's actual dyadic coordinate word is the same retained rectangle-side subdivision. -/
theorem dyadicEdges_vertical (segment : ClearSegment polynomial ambient start finish)
    (vertical : start.re = finish.re) (depth : Nat) (left right : Subdivision.Endpoint) :
    segment.dyadicEdges depth left right = PreparedBoxBoundary.verticalEdges depth start.re
      (segment.pointAt left.parameter).im (segment.pointAt right.parameter).im := by
  have asPoint (parameter : Fraction.Rational) :
      segment.pointAt parameter = (⟨start.re, (segment.pointAt parameter).im⟩ : Gaussian.Basic.Canonical) := by
    apply Gaussian.Basic.ext
    · rewrite [segment.pointAt_re, ← vertical]
      ring1
    · rfl
  induction depth generalizing left right with
  | zero => exact congrArg (fun edge => [edge]) (congrArg₂ Prod.mk (asPoint _) (asPoint _))
  | succ depth ih =>
      let middle : Subdivision.Endpoint :=
        ⟨midpoint left.parameter right.parameter, midpoint_inside left.inside right.inside⟩
      change ((Subdivision.dyadicEdges depth left middle ++ Subdivision.dyadicEdges depth middle right).map _) = _
      rewrite [Map.map_append]
      change segment.dyadicEdges depth left middle ++ segment.dyadicEdges depth middle right = _
      rewrite [ih left middle, ih middle right]
      have split := segment.pointAt_midpoint_im left right
      change (segment.pointAt middle.parameter).im = _ at split
      rewrite [split]
      rfl

end Purelib.Polynomial.Geometry.ClearPath.ClearSegment
