module

public import Purelib.Geometry.Rational.Polygon.Ear.Winding
import Purelib.Geometry.Rational.Polygon.Ear
import Purelib.Geometry.Rational.Polygon.Ear.Filling
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Polygon.Boundary.Separation
import Purelib.Geometry.Rational.Polygon.Boundary.Offsets
import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Geometry.Rational.Polygon.Collar.Interpolation
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Polynomial.Winding.Polygon.Coordinate.Offsets
import Purelib.Polynomial.Winding.Polygon.Coordinate.Ray.Word
import Purelib.Polynomial.Winding.Polygon.Triangle
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Data.Fin.Bijection.Cycle
import Purelib.Data.Vector.Dependent
import Purelib.Tactic.QuotientFreeOmega

/-! # Positive winding survives deletion of an original accepted ear -/

public section

namespace Purelib.Geometry.Rational.Polygon.Ear.Filling.Clip

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Polygon.Stokes
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Winding.Polygon

variable {vertexCount remaining : Nat}

/-- An accepted ear of a positively oriented embedded parent leaves a positive child query.

An original occurrence outside the three protected corners supplies a
retained negative ear-side reading. A sufficiently small paid left offset
of that same occurrence stays outside the ear and retains parent winding
four. Its original parent-boundary exclusion transports to the child;
exact clipping accounting then gives child winding four at that query.
-/
theorem reduced_positive {coordinates : Fin vertexCount → Canonical}
    (step : Filling.Clip coordinates remaining)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 3))
      (fun index => coordinates (step.vertices index)))
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (remaining + 4)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (remaining + 3))
        (fun index => coordinates (step.vertices index)) edge time ≠ reference)
    (known : ((VertexWord.boundary step.vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4) :
    ∃ query : Canonical,
      (∀ (edge : Fin (remaining + 3)) (time : Fraction.Rational),
        (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (remaining + 2))
          (fun index => coordinates (step.reduced index)) edge time ≠ query) ∧
      ((VertexWord.boundary step.reduced).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate query)
          (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4 := by
  let positive := Nat.zero_lt_succ (remaining + 3)
  let position := step.selected.1
  let index := Successor.cyclicSuccessor positive
    (Successor.cyclicSuccessor positive position)
  have long : 3 < remaining + 4 := by omega0
  have twoSmall : 2 < remaining + 4 := by omega0
  have oneSmall : 1 < remaining + 4 := by omega0
  have notCorner : ¬IsCorner position index := by
    intro atCorner
    rcases atCorner with previous | same | following
    · exact Successor.successor_successor_ne_predecessor positive long position previous
    · apply (Successor.bijection_isSingleCycle positive).no_early_return position 2
        (by decide) twoSmall
      change Successor.cyclicSuccessor positive
        (Successor.cyclicSuccessor positive position) = position
      exact same
    · have original := congrArg (Predecessor.cyclicPredecessor positive) following
      change Predecessor.cyclicPredecessor positive
        (Successor.cyclicSuccessor positive (Successor.cyclicSuccessor positive position)) =
          Predecessor.cyclicPredecessor positive
            (Successor.cyclicSuccessor positive position) at original
      rewrite [Successor.predecessor_successor, Successor.predecessor_successor] at original
      apply (Successor.bijection_isSingleCycle positive).no_early_return position 1
        (by decide) oneSmall
      change Successor.cyclicSuccessor positive position = position
      exact original
  let triangle := step.selected.2.val.corner.triangle
  let source := coordinates (step.vertices index)
  have gap : Gap triangle source := by
    rcases step.selected.2.val.outside.get index with atCorner | separated
    · exact (notCorner atCorner).elim
    · exact separated
  have orientation : 0 < Triangle.determinant triangle.first triangle.second triangle.third :=
    step.selected.2.val.positive.trans_eq step.selected.2.val.corner.area_eq
  obtain ⟨allowance, allowancePositive, separated⟩ := embedded.exists_nonneighbor_bound
  let bank := embedded.cornerDirections
  let direction := -(bank.get index).val
  have outsideFloor : ∃ bound : Fraction.Rational, 0 < bound ∧
      ∀ width : Fraction.Rational, 0 ≤ width → width ≤ bound →
        ¬Triangle.Contains triangle.first triangle.second triangle.third
          (Collar.point source direction width) := by
    have negative := gap.negative
    have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
    rcases cases gap.val.1 with first | middle | last
    · rewrite [first] at negative
      change Triangle.determinant triangle.first triangle.second source < 0 at negative
      obtain ⟨bound, boundPositive, preserves⟩ := Collar.exists_width_negative_side
        triangle.first triangle.second source direction negative
      refine ⟨bound, boundPositive, ?_⟩
      intro width nonnegative paid
      exact Triangle.not_contains_of_negative_side triangle.first triangle.second triangle.third
        (Collar.point source direction width) orientation.1 0 (preserves width nonnegative paid)
    · rewrite [middle] at negative
      change Triangle.determinant triangle.second triangle.third source < 0 at negative
      obtain ⟨bound, boundPositive, preserves⟩ := Collar.exists_width_negative_side
        triangle.second triangle.third source direction negative
      refine ⟨bound, boundPositive, ?_⟩
      intro width nonnegative paid
      exact Triangle.not_contains_of_negative_side triangle.first triangle.second triangle.third
        (Collar.point source direction width) orientation.1 1 (preserves width nonnegative paid)
    · rewrite [last] at negative
      change Triangle.determinant triangle.third triangle.first source < 0 at negative
      obtain ⟨bound, boundPositive, preserves⟩ := Collar.exists_width_negative_side
        triangle.third triangle.first source direction negative
      refine ⟨bound, boundPositive, ?_⟩
      intro width nonnegative paid
      exact Triangle.not_contains_of_negative_side triangle.first triangle.second triangle.third
        (Collar.point source direction width) orientation.1 2 (preserves width nonnegative paid)
  obtain ⟨bound, boundPositive, preservesOutside⟩ := outsideFloor
  let width := Collar.widthRequest positive (fun vertex => coordinates (step.vertices vertex))
    (fun vertex => (bank.get vertex).val) allowance
  let localWidth := min width bound
  let query := Collar.point source direction localWidth
  let parentTotal (point : Canonical) : Int := ((VertexWord.boundary step.vertices).map
    fun edge => (Path.Segment.segment (Translated.translatedCoordinate point)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum
  have widthPositive : 0 < width := Collar.widthRequest_positive positive
    (fun vertex => coordinates (step.vertices vertex)) (fun vertex => (bank.get vertex).val)
    allowancePositive (Boundary.directions_forward (fun vertex => bank.get vertex))
  have localPositive : 0 < localWidth := Basic.lt_min widthPositive boundPositive
  have localPaid : localWidth ≤ Collar.widthRequest positive
      (fun vertex => coordinates (step.vertices vertex))
      (fun vertex => (bank.get vertex).val) allowance := Basic.min_le_left _ _
  have outside : ¬Triangle.Contains triangle.first triangle.second triangle.third query :=
    preservesOutside localWidth localPositive.1 (Basic.min_le_right _ _)
  have paired := Coordinate.vertexWordSum_positive_side_pair step.vertices coordinates embedded
    (fun vertex => bank.get vertex) allowance allowancePositive separated
    reference referenceOff known index
  have radial := Coordinate.vertexWordSum_offset_widths_eq step.vertices coordinates
    (fun vertex => bank.get vertex) allowance allowancePositive separated
    localPositive widthPositive localPaid (Basic.le_refl _) index
  have parentFour : parentTotal query = 4 := radial.2.symm.trans paired.2
  have parentOff (edge : Fin (remaining + 4)) (time : Fraction.Rational)
      (unit : 0 ≤ time ∧ time ≤ 1) :
      Boundary.point positive (fun vertex => coordinates (step.vertices vertex)) edge time ≠
        query := by
    have clear := Boundary.offset_width_chord_disjoint (fun vertex => bank.get vertex)
      allowance allowancePositive separated localPositive localPositive localPaid localPaid
      index edge time 0 unit ⟨Basic.le_refl _, by decide⟩
    simpa only [line_zero] using clear.2
  have childOff := step.reduced_off_of_parent_off_of_outside query parentOff outside
  refine ⟨query, childOff, ?_⟩
  have shiftedOutside : ¬Triangle.Contains (triangle.first - query) (triangle.second - query)
      (triangle.third - query) 0 := by
    intro member
    have membership := Triangle.contains_sub_right_iff triangle.first triangle.second
      triangle.third query query
    rewrite [sub_self] at membership
    exact outside (membership.mp member)
  have triangleZero := (Coordinate.triangle_winding_translated query
      triangle.first triangle.second triangle.third).trans
      (Coordinate.triangle_winding_zero_of_outside _ _ _ shiftedOutside)
  have accounting := step.reduced_winding (Translated.translatedCoordinate query)
  rewrite [triangleZero, Int.add_zero] at accounting
  exact accounting.symm.trans parentFour

end Purelib.Geometry.Rational.Polygon.Ear.Filling.Clip
