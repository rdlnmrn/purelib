module

public import Purelib.Geometry.Rational.Polygon.Ear.Winding
import Purelib.Geometry.Rational.Polygon.Ear
import Purelib.Geometry.Rational.Polygon.Ear.Filling
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Polygon.Boundary.Separation
import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Geometry.Rational.Polygon.Collar.Interpolation
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Polynomial.Winding.Polygon.Coordinate.Offsets
import Purelib.Polynomial.Winding.Polygon.Coordinate.Ray.Word
import Purelib.Polynomial.Winding.Polygon.Triangle
import Purelib.Polynomial.Winding.Polygon.Triangulation
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Int.Order
import Purelib.Data.Vector.Dependent
import Purelib.Tactic.Ring

/-! # Zero child winding in a removed positive ear -/

public section

namespace Purelib.Geometry.Rational.Polygon.Ear.Filling.Clip

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Polygon.Stokes
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Winding.Polygon

variable {vertexCount remaining : Nat}

/-- The retained reduced boundary has winding zero at its original removed positive corner.

The parent right-side zero reading persists at a smaller paid width inside
the child's computed corner clearance. The same query is strictly outside
the removed triangle. Exact clipping accounting gives child winding zero
there, and the retained clearance transports zero to the original corner.
-/
private theorem reduced_winding_at_corner_eq_zero_of_right
    {coordinates : Fin vertexCount → Canonical}
    (step : Filling.Clip coordinates remaining)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 3))
      (fun index => coordinates (step.vertices index)))
    (directions : (vertex : Fin (remaining + 4)) → Segment.ForwardDirection
      (coordinates (step.vertices
        (Predecessor.cyclicPredecessor (Nat.zero_lt_succ (remaining + 3)) vertex)))
      (coordinates (step.vertices vertex))
      (coordinates (step.vertices
        (Successor.cyclicSuccessor (Nat.zero_lt_succ (remaining + 3)) vertex))))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : Boundary.NonneighborBound (Nat.zero_lt_succ (remaining + 3))
      (fun index => coordinates (step.vertices index)) allowance)
    (rightZero :
      let width := Collar.widthRequest (Nat.zero_lt_succ (remaining + 3))
        (fun index => coordinates (step.vertices index))
        (fun index => (directions index).val) allowance
      ((VertexWord.boundary step.vertices).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate
          (Collar.point (coordinates (step.vertices step.selected.1))
            (directions step.selected.1).val width))
          (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 0) :
    ((VertexWord.boundary step.reduced).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate
        step.selected.2.val.corner.triangle.second)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 0 := by
  let triangle := step.selected.2.val.corner.triangle
  let direction := (directions step.selected.1).val
  let prepared := step.cornerClearance embedded
  let width := Collar.widthRequest (Nat.zero_lt_succ (remaining + 3))
    (fun index => coordinates (step.vertices index)) (fun index => (directions index).val)
    allowance
  let localWidth := min width (Collar.displacementRequest direction prepared.val)
  let query := Collar.point triangle.second direction localWidth
  let parentTotal (point : Canonical) : Int := ((VertexWord.boundary step.vertices).map
    fun edge => (Path.Segment.segment (Translated.translatedCoordinate point)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum
  let childTotal (point : Canonical) : Int := ((VertexWord.boundary step.reduced).map
    fun edge => (Path.Segment.segment (Translated.translatedCoordinate point)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum
  have widthPositive : 0 < width := Collar.widthRequest_positive
    (Nat.zero_lt_succ (remaining + 3)) (fun index => coordinates (step.vertices index))
    (fun index => (directions index).val) allowancePositive
    (Boundary.directions_forward directions)
  have localPositive : 0 < localWidth := Basic.lt_min widthPositive
    (Collar.displacementRequest_positive direction prepared.property.1)
  have localPaid : localWidth ≤ Collar.widthRequest (Nat.zero_lt_succ (remaining + 3))
      (fun index => coordinates (step.vertices index))
      (fun index => (directions index).val) allowance := Basic.min_le_left _ _
  have close : Norm.Basic.normSq (query - triangle.second) < prepared.val :=
    Collar.point_close triangle.second direction localPositive (Basic.min_le_right _ _)
  have radial := Coordinate.vertexWordSum_offset_widths_eq step.vertices coordinates directions
    allowance allowancePositive separated localPositive widthPositive localPaid (Basic.le_refl _)
    step.selected.1
  have sourceZero : parentTotal
      (Collar.point (coordinates (step.vertices step.selected.1)) direction localWidth) = 0 :=
    radial.1.symm.trans rightZero
  have queryRead : query =
      Collar.point (coordinates (step.vertices step.selected.1)) direction localWidth :=
    congrArg (fun point : Canonical => Collar.point point direction localWidth)
      step.selected.2.val.corner.second_eq
  have parentZero : parentTotal query = 0 :=
    (congrArg parentTotal queryRead).trans sourceZero
  have positive : 0 < Triangle.determinant triangle.first triangle.second triangle.third :=
    step.selected.2.val.positive.trans_eq step.selected.2.val.corner.area_eq
  have incomingPositive : 0 < Collar.projection triangle.first triangle.second direction := by
    change 0 < Collar.projection step.selected.2.val.corner.triangle.first
      step.selected.2.val.corner.triangle.second direction
    rewrite [step.selected.2.val.corner.first_eq, step.selected.2.val.corner.second_eq]
    simpa only [Collar.projection, Basic.sub_re, Basic.sub_im] using
      (directions step.selected.1).property.1
  have weightedPositive := Arithmetic.mul_pos_direct localPositive incomingPositive
  have negativeProduct :
      -(localWidth * Collar.projection triangle.first triangle.second direction) < 0 := by
    simpa only [neg_zero] using Arithmetic.neg_lt_neg_direct weightedPositive
  have incomingRead : Triangle.determinant triangle.first triangle.second query =
      -(localWidth * Collar.projection triangle.first triangle.second direction) := by
    simpa only [line_one] using
      (Collar.point_line_determinants triangle.first triangle.second direction localWidth 1).1
  have outside : ¬Triangle.Contains triangle.first triangle.second triangle.third query :=
    Triangle.not_contains_of_negative_side triangle.first triangle.second triangle.third query
      positive.1 0 (incomingRead.trans_lt negativeProduct)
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
  have childZero : childTotal query = 0 := accounting.symm.trans parentZero
  have nearby := step.reduced_winding_near_corner prepared query close
  exact nearby.symm.trans childZero

/-- An embedded parent with winding four leaves zero child winding at its removed corner.

The original embedding supplies its common finite edge separation and one
retained direction bank. The reference query fixes the right-side reading
to zero on that same parent boundary. Its exact clipping cache then proves
the removed corner lies in the child's zero-winding region, without an
additional direction, numerical allowance or orientation certificate.
-/
theorem reduced_winding_at_corner_eq_zero {coordinates : Fin vertexCount → Canonical}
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
    ((VertexWord.boundary step.reduced).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate
        step.selected.2.val.corner.triangle.second)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 0 := by
  obtain ⟨allowance, allowancePositive, separated⟩ := embedded.exists_nonneighbor_bound
  let bank := embedded.cornerDirections
  have paired := Coordinate.vertexWordSum_positive_side_pair step.vertices coordinates
    embedded (fun vertex => bank.get vertex) allowance allowancePositive separated
    reference referenceOff known step.selected.1
  exact step.reduced_winding_at_corner_eq_zero_of_right embedded (fun vertex => bank.get vertex)
    allowance allowancePositive separated paired.1

/-- The retained reduced boundary has winding zero throughout its removed ear above
the closing chord.

Both incident side readings may vanish, while the closing reading is
strictly positive. The original candidate and embedding compare every
such query with the removed corner. The parent's winding-four reference
constructs that corner's zero reading on the same retained child boundary.
-/
theorem reduced_winding_eq_zero_in_ear {coordinates : Fin vertexCount → Canonical}
    (step : Filling.Clip coordinates remaining)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 3))
      (fun index => coordinates (step.vertices index)))
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (remaining + 4)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (remaining + 3))
        (fun index => coordinates (step.vertices index)) edge time ≠ reference)
    (known : ((VertexWord.boundary step.vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (query : Canonical)
    (sides : let triangle := step.selected.2.val.corner.triangle
      0 ≤ Triangle.determinant triangle.first triangle.second query ∧
        0 ≤ Triangle.determinant triangle.second triangle.third query ∧
          0 < Triangle.determinant triangle.third triangle.first query) :
    ((VertexWord.boundary step.reduced).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 0 := by
  exact (step.reduced_winding_at_corner embedded query sides).trans
    (step.reduced_winding_at_corner_eq_zero embedded reference referenceOff known)

/-- Every original positive child face contributes zero winding at an admissible removed-ear query.

The selected face contributes a nonnegative integer bounded by its same
child mesh's boundary winding. Exact boundary readback and the removed-ear
zero law force this original contribution to vanish. Boundary and vertex
contacts are allowed; no query apartness or geometric filling is assumed.
-/
theorem reduced_face_winding_eq_zero_in_ear {coordinates : Fin vertexCount → Canonical}
    (step : Filling.Clip coordinates remaining)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 3))
      (fun index => coordinates (step.vertices index)))
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (remaining + 4)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (remaining + 3))
        (fun index => coordinates (step.vertices index)) edge time ≠ reference)
    (known : ((VertexWord.boundary step.vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (child : Filling.Certificate coordinates step.reduced) (query : Canonical)
    (sides : let triangle := step.selected.2.val.corner.triangle
      0 ≤ Triangle.determinant triangle.first triangle.second query ∧
        0 ≤ Triangle.determinant triangle.second triangle.third query ∧
          0 < Triangle.determinant triangle.third triangle.first query)
    (face : Fin (remaining + 1)) :
    (Path.Segment.segment (Translated.translatedCoordinate query)
      (coordinates (child.val.faces face).first) (coordinates (child.val.faces face).second)).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates (child.val.faces face).second) (coordinates (child.val.faces face).third)).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates (child.val.faces face).third) (coordinates (child.val.faces face).first)).doubledWinding = 0 := by
  let contribution : Int := (Path.Segment.segment (Translated.translatedCoordinate query)
    (coordinates (child.val.faces face).first) (coordinates (child.val.faces face).second)).doubledWinding +
    (Path.Segment.segment (Translated.translatedCoordinate query)
      (coordinates (child.val.faces face).second) (coordinates (child.val.faces face).third)).doubledWinding +
    (Path.Segment.segment (Translated.translatedCoordinate query)
      (coordinates (child.val.faces face).third) (coordinates (child.val.faces face).first)).doubledWinding
  have lower := (Coordinate.triangle_winding_bounds query (coordinates (child.val.faces face).first)
    (coordinates (child.val.faces face).second) (coordinates (child.val.faces face).third)
    (child.property.2 face)).1
  have upper := Basic.triangleWinding_le_boundarySum query coordinates child.val child.property.2 face
  have boundaryRead := congrArg (fun boundary : List (OrientedEdge vertexCount) =>
    (boundary.map fun edge => (Path.Segment.segment (Translated.translatedCoordinate query)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum) child.property.1
  have zero := step.reduced_winding_eq_zero_in_ear embedded reference referenceOff known query sides
  have upperZero : contribution ≤ 0 :=
    Eq.mp (congrArg (fun value : Int => contribution ≤ value) (boundaryRead.trans zero)) upper
  exact Purelib.Data.Int.Order.le_antisymm upperZero lower

/-- A strict child-face interior cannot meet the removed ear above its closing chord.

The removed ear allows its two original incident sides, while its closing
side is strict. Every original child face has zero winding there; three
strict child-side readings would instead give winding four on that same
face. This excludes interior overlap without asserting closed-face incidence.
-/
theorem reduced_face_interior_excludes_ear {coordinates : Fin vertexCount → Canonical}
    (step : Filling.Clip coordinates remaining)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 3))
      (fun index => coordinates (step.vertices index)))
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (remaining + 4)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (remaining + 3))
        (fun index => coordinates (step.vertices index)) edge time ≠ reference)
    (known : ((VertexWord.boundary step.vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (child : Filling.Certificate coordinates step.reduced) (query : Canonical)
    (sides : let triangle := step.selected.2.val.corner.triangle
      0 ≤ Triangle.determinant triangle.first triangle.second query ∧
        0 ≤ Triangle.determinant triangle.second triangle.third query ∧
          0 < Triangle.determinant triangle.third triangle.first query)
    (face : Fin (remaining + 1)) :
    ¬(0 < Triangle.determinant (coordinates (child.val.faces face).first)
        (coordinates (child.val.faces face).second) query ∧
      0 < Triangle.determinant (coordinates (child.val.faces face).second)
        (coordinates (child.val.faces face).third) query ∧
      0 < Triangle.determinant (coordinates (child.val.faces face).third)
        (coordinates (child.val.faces face).first) query) := by
  intro interior
  have zero := step.reduced_face_winding_eq_zero_in_ear embedded reference referenceOff known child query sides face
  have classified := Coordinate.triangle_winding_classification query (coordinates (child.val.faces face).first)
    (coordinates (child.val.faces face).second) (coordinates (child.val.faces face).third)
    (child.property.2 face) interior.1.ne' interior.2.1.ne' interior.2.2.ne'
  rcases classified with inside | outside
  · exact (by decide : (4 : Int) ≠ 0) (inside.2.symm.trans zero)
  · exact outside.1 (Triangle.contains_of_determinants_nonnegative _ _ _ _ (child.property.2 face)
      interior.1.1 interior.2.1.1 interior.2.2.1)

/-- Every closed child face excludes the removed ear strictly above its closing chord.

The original selected corner and parent embedding exclude the retained
child boundary there. Zero child winding then excludes membership in every
closed positive child face, including its edges and vertices. Both original
incident ear sides are allowed; contacts on its closing chord remain separate.
-/
theorem reduced_face_excludes_ear {coordinates : Fin vertexCount → Canonical}
    (step : Filling.Clip coordinates remaining)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 3))
      (fun index => coordinates (step.vertices index)))
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (remaining + 4)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (remaining + 3))
        (fun index => coordinates (step.vertices index)) edge time ≠ reference)
    (known : ((VertexWord.boundary step.vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (child : Filling.Certificate coordinates step.reduced) (query : Canonical)
    (sides : let triangle := step.selected.2.val.corner.triangle
      0 ≤ Triangle.determinant triangle.first triangle.second query ∧
        0 ≤ Triangle.determinant triangle.second triangle.third query ∧
          0 < Triangle.determinant triangle.third triangle.first query)
    (face : Fin (remaining + 1)) :
    ¬Triangle.Contains (coordinates (child.val.faces face).first)
      (coordinates (child.val.faces face).second) (coordinates (child.val.faces face).third) query :=
  child.face_not_contains_of_winding_zero query
    (step.reduced_off_in_ear embedded query sides)
    (step.reduced_winding_eq_zero_in_ear embedded reference referenceOff known query sides) face

/-- Any point shared by the removed ear and an original closed child face lies on the original closing chord.

Closed ear containment makes all three directed readings nonnegative.
The strict closing case is excluded by zero child winding, so the remaining
zero reading recovers an explicit unit parameter on that same retained
first-to-third chord, including either endpoint.
-/
theorem reduced_face_ear_meeting {coordinates : Fin vertexCount → Canonical}
    (step : Filling.Clip coordinates remaining)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 3))
      (fun index => coordinates (step.vertices index)))
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (remaining + 4)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (remaining + 3))
        (fun index => coordinates (step.vertices index)) edge time ≠ reference)
    (known : ((VertexWord.boundary step.vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (child : Filling.Certificate coordinates step.reduced) (face : Fin (remaining + 1))
    (query : Canonical)
    (earMember : let triangle := step.selected.2.val.corner.triangle
      Triangle.Contains triangle.first triangle.second triangle.third query)
    (childMember : Triangle.Contains (coordinates (child.val.faces face).first)
      (coordinates (child.val.faces face).second) (coordinates (child.val.faces face).third) query) :
    ∃ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) ∧
      line step.selected.2.val.corner.triangle.first
        (step.selected.2.val.corner.triangle.third - step.selected.2.val.corner.triangle.first) time = query := by
  let triangle := step.selected.2.val.corner.triangle
  have positive : 0 < Triangle.determinant triangle.first triangle.second triangle.third :=
    step.selected.2.val.positive.trans_eq step.selected.2.val.corner.area_eq
  have readings := Triangle.determinants_nonnegative triangle.first triangle.second triangle.third query
    positive.1 earMember
  have closingNonpositive : Triangle.determinant triangle.third triangle.first query ≤ 0 := by
    by_cases nonpositive : Triangle.determinant triangle.third triangle.first query ≤ 0
    · exact nonpositive
    · exact (step.reduced_face_excludes_ear embedded reference referenceOff known child query
        ⟨readings.1, readings.2.1, ⟨readings.2.2, nonpositive⟩⟩ face childMember).elim
  have closingZero := Fraction.Order.Basic.le_antisymm _ _ closingNonpositive readings.2.2
  have rotatedPositive : 0 < Triangle.determinant triangle.third triangle.first triangle.second :=
    positive.trans_eq (Triangle.determinant_rotate _ _ _).symm
  have rotatedMember := Triangle.contains_of_determinants_nonnegative triangle.third triangle.first
    triangle.second query rotatedPositive readings.2.2 readings.1 readings.2.1
  obtain ⟨time, unit, same⟩ := Triangle.firstSide_of_determinant_zero triangle.third triangle.first
    triangle.second query rotatedPositive rotatedMember closingZero
  have complementUnit : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct unit.2,
      (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
  exact ⟨1 - time, complementUnit, (Segment.line_reverse triangle.third triangle.first time).trans same⟩

end Purelib.Geometry.Rational.Polygon.Ear.Filling.Clip
