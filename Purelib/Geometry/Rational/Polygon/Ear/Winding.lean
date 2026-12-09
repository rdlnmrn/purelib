module
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Winding.Polygon.Coordinate.Homotopy
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Polygon.Boundary.Separation
import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Geometry.Rational.Polygon.Collar.Interpolation
import Purelib.Polynomial.Winding.Polygon.Coordinate.Ray.Word
import Purelib.Polynomial.Winding.Polygon.Coordinate.Offsets
import Purelib.Topology.Polygon.Stokes.VertexWord.Cyclic
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
public import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
public import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate

public import Purelib.Geometry.Rational.Polygon.Ear.Filling
public import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Winding.Polygon.Erase
import Purelib.Polynomial.Winding.Polygon.Reverse
import Purelib.Polynomial.Winding.Polygon.Triangle
import Purelib.Polynomial.Winding.Polygon.Triangulation
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Data.Vector.Remove
import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Geometry.Rational.Polygon.Ear
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Interval.ConvexCombination

/-!
# Winding readbacks of original clipping caches

The deleted corner uses its retained three coordinate readings. A checked
clipping step transports the clipped boundary sum to its same stored
reduced word. These exact accounting laws do not assert that winding about
a fixed point survives deletion unchanged.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Ear

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Winding.Polygon.Basic
  (edgeSum_erase triangleSum_eq_boundarySum boundarySum_nonnegative triangleWinding_le_boundarySum
    segmentRaw_reverse)
open Purelib.Topology.Polygon.Stokes
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Data.Gaussian
open Purelib.Data.Fin.Cyclic
open Purelib.Polynomial.Winding.Polygon.Coordinate
  (vertexWordSum_eq_of_nearby triangle_winding_classification pathSum_eq_of_query_segment
    vertexWordSum_positive_side_pair vertexWordSum_offset_widths_eq)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat.Fraction.Order

variable {vertexCount size remaining : Nat}

namespace Corner

/-- The original cached corner accounts exactly for the winding removed with its active occurrence.

Its three retained readbacks identify the computed clipping chord and the
two original incident sides. No coordinate triangle or winding certificate
is rebuilt or supplied by the caller.
-/
theorem winding_erase (polynomial : CoefficientPolynomial) {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) (size + 2)} {position : Fin (size + 2)}
    (corner : Corner coordinates vertices position) :
    ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment polynomial (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
        ((VertexWord.boundary (Remove.erase vertices position)).map fun edge =>
          (Path.Segment.segment polynomial (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum +
          ((Path.Segment.segment polynomial corner.triangle.first corner.triangle.second).doubledWinding +
            (Path.Segment.segment polynomial corner.triangle.second corner.triangle.third).doubledWinding +
            (Path.Segment.segment polynomial corner.triangle.third corner.triangle.first).doubledWinding) := by
  have accounting := edgeSum_erase polynomial coordinates vertices position
  dsimp only at accounting
  have endpoints := VertexWord.eraseSplit_edge vertices position
    (Nat.lt_of_le_of_lt (Nat.zero_le position.val) position.isLt)
  rewrite [endpoints] at accounting
  rewrite [← corner.first_eq, ← corner.second_eq, ← corner.third_eq] at accounting
  exact accounting

/-- The original three-vertex word reads exactly its retained corner's rotated triangle winding.

Deleting the same bounded occurrence leaves two original vertices. Their
oppositely directed edges cancel, so the original corner accounting law
retains precisely the same three cached triangle sides in cyclic order.
-/
private theorem winding_triangle (polynomial : CoefficientPolynomial)
    {coordinates : Fin vertexCount → Canonical} {vertices : Vec (Fin vertexCount) 3}
    {position : Fin 3} (corner : Corner coordinates vertices position) :
    ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment polynomial
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
      (Path.Segment.segment polynomial
        corner.triangle.first corner.triangle.second).doubledWinding +
        (Path.Segment.segment polynomial
          corner.triangle.second corner.triangle.third).doubledWinding +
        (Path.Segment.segment polynomial
          corner.triangle.third corner.triangle.first).doubledWinding := by
  have pairZero (values : Vec (Fin vertexCount) 2) :
      ((VertexWord.boundary values).map fun edge =>
        (Path.Segment.segment polynomial
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
          0 := by
    cases values with
    | cons first tail =>
      cases tail with
      | cons last tail =>
        cases tail
        change (Path.Segment.segment polynomial
            (coordinates first) (coordinates last)).doubledWinding +
          ((Path.Segment.segment polynomial
            (coordinates last) (coordinates first)).doubledWinding + 0) = 0
        rewrite [segmentRaw_reverse]
        ring1
  have accounting := corner.winding_erase polynomial
  rewrite [pairZero] at accounting
  exact accounting.trans (by ring1)

end Corner

namespace Candidate

/-- Strict queries of a positive empty corner in a longer positive embedded word have winding four.

A paid left tip offset stays strictly above the original closing chord.
The same three strict side readings persist along the query segment.
Original incident sides and the retained triangle-boundary contact law
therefore exclude every edge from that segment without deleting a vertex.
-/
private theorem winding_eq_four_of_strict_sides_long {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) (size + 1)} {position : Fin (size + 1)}
    (candidate : Candidate coordinates vertices position) (long : 3 < size + 1)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ size)
      (fun index => coordinates (vertices index)))
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (size + 1)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ size)
        (fun index => coordinates (vertices index)) edge time ≠ reference)
    (known : ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (query : Canonical)
    (sides : let triangle := candidate.corner.triangle
      0 < Triangle.determinant triangle.first triangle.second query ∧
        0 < Triangle.determinant triangle.second triangle.third query ∧
          0 < Triangle.determinant triangle.third triangle.first query) :
    ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4 := by
  let cyclePositive := Nat.zero_lt_succ size
  let readings := fun index => coordinates (vertices index)
  let triangle := candidate.corner.triangle
  let bank := embedded.cornerDirections
  let direction := -(bank.get position).val
  have orientation : 0 < Triangle.determinant triangle.first triangle.second triangle.third :=
    candidate.positive.trans_eq candidate.corner.area_eq
  have closingReverse (point : Canonical) :
      Triangle.determinant triangle.third triangle.first point =
        -Triangle.determinant triangle.first triangle.third point := by
    unfold Triangle.determinant
    ring1
  have reversedNegative :
      Triangle.determinant triangle.first triangle.third triangle.second < 0 := by
    have reversed : Triangle.determinant triangle.first triangle.third triangle.second =
        -Triangle.determinant triangle.first triangle.second triangle.third := by
      unfold Triangle.determinant
      ring1
    rewrite [reversed]
    simpa only [neg_zero] using Arithmetic.neg_lt_neg_direct orientation
  obtain ⟨sideBound, sideBoundPositive, staysBelow⟩ := Collar.exists_width_negative_side
    triangle.first triangle.third triangle.second direction reversedNegative
  obtain ⟨allowance, allowancePositive, separated⟩ := embedded.exists_nonneighbor_bound
  let width := Collar.widthRequest cyclePositive readings
    (fun index => (bank.get index).val) allowance
  let localWidth := min width sideBound
  let start := Collar.point triangle.second direction localWidth
  have widthPositive : 0 < width := Collar.widthRequest_positive cyclePositive readings
    (fun index => (bank.get index).val) allowancePositive
    (Boundary.directions_forward (fun index => bank.get index))
  have localPositive : 0 < localWidth := Basic.lt_min widthPositive sideBoundPositive
  have incomingProjection :
      0 < Collar.projection triangle.first triangle.second (bank.get position).val := by
    change 0 < Collar.projection candidate.corner.triangle.first candidate.corner.triangle.second _
    rewrite [candidate.corner.first_eq, candidate.corner.second_eq]
    simpa only [Collar.projection, Basic.sub_re, Basic.sub_im] using (bank.get position).property.1
  have outgoingProjection :
      0 < Collar.projection triangle.second triangle.third (bank.get position).val := by
    change 0 < Collar.projection candidate.corner.triangle.second candidate.corner.triangle.third _
    rewrite [candidate.corner.second_eq, candidate.corner.third_eq]
    simpa only [Collar.projection, Basic.sub_re, Basic.sub_im] using (bank.get position).property.2
  have incomingRead :=
    (Collar.point_line_determinants triangle.first triangle.second
      (bank.get position).val localWidth 1).2
  rewrite [line_one] at incomingRead
  have outgoingRead :=
    (Collar.point_line_determinants triangle.second triangle.third
      (bank.get position).val localWidth 0).2
  rewrite [line_zero] at outgoingRead
  have firstPositive : 0 < Triangle.determinant triangle.first triangle.second start :=
    (Arithmetic.mul_pos_direct localPositive incomingProjection).trans_eq incomingRead.symm
  have middlePositive : 0 < Triangle.determinant triangle.second triangle.third start :=
    (Arithmetic.mul_pos_direct localPositive outgoingProjection).trans_eq outgoingRead.symm
  have closingPositive : 0 < Triangle.determinant triangle.third triangle.first start := by
    rewrite [closingReverse]
    simpa only [neg_zero] using Arithmetic.neg_lt_neg_direct
      (staysBelow localWidth localPositive.1 (Basic.min_le_right _ _))
  have paired := vertexWordSum_positive_side_pair vertices coordinates embedded
    (fun index => bank.get index) allowance allowancePositive separated reference referenceOff
    known position
  have widths := vertexWordSum_offset_widths_eq vertices coordinates
    (fun index => bank.get index) allowance allowancePositive separated widthPositive localPositive
    (Basic.le_refl _) (Basic.min_le_left _ _) position
  let total (point : Canonical) : Int := ((VertexWord.boundary vertices).map fun edge =>
    (Path.Segment.segment (Translated.translatedCoordinate point)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum
  have startRead : start = Collar.point (readings position) direction localWidth :=
    congrArg (fun point => Collar.point point direction localWidth) candidate.corner.second_eq
  have startFour : total start = 4 :=
    (congrArg total startRead).trans (widths.2.trans paired.2)
  have compared := pathSum_eq_of_query_segment (VertexWord.boundary_path vertices)
      coordinates start query (by
    intro edge member sourceTime queryTime sourceUnit queryUnit
    rewrite [VertexWord.boundary_eq_ofFn cyclePositive vertices] at member
    obtain ⟨index, actual⟩ := mem_ofFn.mp member
    rewrite [← actual]
    change Boundary.point cyclePositive readings index sourceTime ≠
      line start (query - start) queryTime
    by_cases atSelected : index = position
    · subst index
      unfold Boundary.point
      dsimp only [readings]
      rewrite [← candidate.corner.second_eq, ← candidate.corner.third_eq]
      exact (show Triangle.SameSide triangle.second triangle.third start query from
        .inl ⟨middlePositive, sides.2.1⟩).disjoint sourceTime queryTime queryUnit
    by_cases atPrevious : index = Predecessor.cyclicPredecessor cyclePositive position
    · subst index
      unfold Boundary.point
      rewrite [Successor.successor_predecessor]
      dsimp only [readings]
      rewrite [← candidate.corner.first_eq, ← candidate.corner.second_eq]
      exact (show Triangle.SameSide triangle.first triangle.second start query from
        .inl ⟨firstPositive, sides.1⟩).disjoint sourceTime queryTime queryUnit
    let queryPoint := line start (query - start) queryTime
    have readingPositive (first last : Canonical)
        (atStart : 0 < Triangle.determinant first last start)
        (atQuery : 0 < Triangle.determinant first last query) :
        0 < Triangle.determinant first last queryPoint := by
      have lowerPositive := Basic.lt_min atStart atQuery
      have bounds := Box.coordinate_between
        ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩
        ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩ queryUnit
          (first := Triangle.determinant first last start)
          (last := Triangle.determinant first last query)
      have positive : 0 < Triangle.determinant first last start +
          queryTime * (Triangle.determinant first last query -
            Triangle.determinant first last start) :=
        ⟨Basic.le_trans _ _ _ lowerPositive.1 bounds.1,
          fun reverse => lowerPositive.2 (Basic.le_trans _ _ _ bounds.1 reverse)⟩
      exact positive.trans_eq (Triangle.determinant_line first last start query queryTime).symm
    have firstInside := readingPositive triangle.first triangle.second firstPositive sides.1
    have middleInside := readingPositive triangle.second triangle.third middlePositive sides.2.1
    have closingInside := readingPositive triangle.third triangle.first closingPositive sides.2.2
    have inside := Triangle.contains_of_determinants_nonnegative
      triangle.first triangle.second triangle.third
      queryPoint orientation firstInside.1 middleInside.1 closingInside.1
    intro meeting
    have originalInside := Eq.mp (congrArg
      (Triangle.Contains triangle.first triangle.second triangle.third) meeting.symm) inside
    rcases (candidate.triangle_boundary_meeting long embedded index
      atPrevious atSelected sourceUnit).mp originalInside with ⟨next, timeOne⟩ | ⟨same, timeZero⟩
    · have endpoint : Boundary.point cyclePositive readings index sourceTime = triangle.first := by
        rewrite [timeOne, Boundary.point_one, next]
        exact candidate.corner.first_eq.symm
      have vanished : Triangle.determinant triangle.first triangle.second queryPoint = 0 := by
        change Triangle.determinant triangle.first triangle.second
          (line start (query - start) queryTime) = 0
        rewrite [← meeting, endpoint]
        unfold Triangle.determinant
        ring1
      exact firstInside.ne' vanished
    · have endpoint : Boundary.point cyclePositive readings index sourceTime = triangle.third := by
        rewrite [timeZero, Boundary.point_zero, same]
        exact candidate.corner.third_eq.symm
      have vanished : Triangle.determinant triangle.second triangle.third queryPoint = 0 := by
        change Triangle.determinant triangle.second triangle.third
          (line start (query - start) queryTime) = 0
        rewrite [← meeting, endpoint]
        unfold Triangle.determinant
        ring1
      exact middleInside.ne' vanished)
  exact compared.trans startFour

/-- Every strict interior query of any retained positive ear has the original word's winding four.

The original length lower bound, embedding and winding-four reference fix
the word's positive side. A triangle word is its actual rotated three-edge
triangle. Longer words connect the query to a small paid left tip offset
through the same strict ear interior. The candidate need not be the first
selected ear.
-/
theorem winding_eq_four_of_strict_sides {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) (size + 1)} {position : Fin (size + 1)}
    (candidate : Candidate coordinates vertices position) (atLeastThree : 3 ≤ size + 1)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ size)
      (fun index => coordinates (vertices index)))
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (size + 1)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ size)
        (fun index => coordinates (vertices index)) edge time ≠ reference)
    (known : ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (query : Canonical)
    (sides : let triangle := candidate.corner.triangle
      0 < Triangle.determinant triangle.first triangle.second query ∧
        0 < Triangle.determinant triangle.second triangle.third query ∧
          0 < Triangle.determinant triangle.third triangle.first query) :
    ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4 := by
  cases size with
  | zero => exact ((by decide : ¬ (3 : Nat) ≤ 1) atLeastThree).elim
  | succ size =>
    cases size with
    | zero => exact ((by decide : ¬ (3 : Nat) ≤ 2) atLeastThree).elim
    | succ size =>
      cases size with
      | zero =>
        let triangle := candidate.corner.triangle
        have positive : 0 < Triangle.determinant triangle.first triangle.second triangle.third :=
          candidate.positive.trans_eq candidate.corner.area_eq
        have classified := triangle_winding_classification query
          triangle.first triangle.second triangle.third
          positive sides.1.ne' sides.2.1.ne' sides.2.2.ne'
        have four : (Path.Segment.segment (Translated.translatedCoordinate query)
            triangle.first triangle.second).doubledWinding +
            (Path.Segment.segment (Translated.translatedCoordinate query)
              triangle.second triangle.third).doubledWinding +
            (Path.Segment.segment (Translated.translatedCoordinate query)
              triangle.third triangle.first).doubledWinding = 4 := by
          rcases classified with inside | outside
          · exact inside.2
          · exact (outside.1 (Triangle.contains_of_determinants_nonnegative _ _ _ _ positive
              sides.1.1 sides.2.1.1 sides.2.2.1)).elim
        exact (candidate.corner.winding_triangle (Translated.translatedCoordinate query)).trans four
      | succ size =>
        have long : 3 < size + 1 + 1 + 1 + 1 :=
          Nat.succ_lt_succ (Nat.succ_lt_succ
            (Nat.succ_lt_succ (Nat.zero_lt_succ size)))
        exact candidate.winding_eq_four_of_strict_sides_long long embedded reference referenceOff
          known query sides

/-- A zero-winding query off the original boundary belongs to no closed triangle of a retained ear.

One retained original boundary clearance preserves winding zero nearby.
Closed triangle membership supplies a strict triangle point within that
same floor, where the candidate's original word instead has winding four.
The argument applies to any accepted original candidate cache whose
original word has at least three occurrences.
-/
theorem not_contains_of_winding_zero {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) (size + 1)} {position : Fin (size + 1)}
    (candidate : Candidate coordinates vertices position) (atLeastThree : 3 ≤ size + 1)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ size)
      (fun index => coordinates (vertices index)))
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (size + 1)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ size)
        (fun index => coordinates (vertices index)) edge time ≠ reference)
    (known : ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (query : Canonical)
    (off : ∀ (edge : Fin (size + 1)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ size)
        (fun index => coordinates (vertices index)) edge time ≠ query)
    (zero : ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 0) :
    ¬Triangle.Contains candidate.corner.triangle.first candidate.corner.triangle.second
      candidate.corner.triangle.third query := by
  intro member
  let prepared := Boundary.clearance (Nat.zero_lt_succ size)
    (fun index => coordinates (vertices index)) query off
  have positive := candidate.positive.trans_eq candidate.corner.area_eq
  obtain ⟨nearby, close, firstPositive, middlePositive, lastPositive⟩ :=
    Triangle.exists_strict_point_near candidate.corner.triangle.first
      candidate.corner.triangle.second
      candidate.corner.triangle.third query positive member prepared.property.1
  have nearbyZero :=
    (vertexWordSum_eq_of_nearby vertices coordinates query nearby prepared close).trans zero
  have nearbyFour := candidate.winding_eq_four_of_strict_sides atLeastThree embedded reference
    referenceOff known nearby ⟨firstPositive, middlePositive, lastPositive⟩
  exact (by decide : (4 : Int) ≠ 0) (nearbyFour.symm.trans nearbyZero)

end Candidate

namespace Filling.Clip

/-- A checked clipping step retains the exact winding difference on its original stored reduced word.

The selected payload supplies the same cached corner. The reduced-word
identity transports only the scalar boundary reading, preserving the
actual original search, selected occurrence and deletion cache.
-/
theorem reduced_winding (polynomial : CoefficientPolynomial) {coordinates : Fin vertexCount → Canonical}
    (step : Filling.Clip coordinates remaining) :
    ((VertexWord.boundary step.vertices).map fun edge =>
      (Path.Segment.segment polynomial (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
        ((VertexWord.boundary step.reduced).map fun edge =>
          (Path.Segment.segment polynomial (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum +
          ((Path.Segment.segment polynomial step.selected.2.val.corner.triangle.first
              step.selected.2.val.corner.triangle.second).doubledWinding +
            (Path.Segment.segment polynomial step.selected.2.val.corner.triangle.second
              step.selected.2.val.corner.triangle.third).doubledWinding +
            (Path.Segment.segment polynomial step.selected.2.val.corner.triangle.third
              step.selected.2.val.corner.triangle.first).doubledWinding) := by
  have accounting := step.selected.2.val.corner.winding_erase polynomial
  have reduced := congrArg (fun vertices : Vec (Fin vertexCount) (remaining + 3) =>
    ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment polynomial (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum)
    step.reduced_eq
  exact accounting.trans (congrArg (fun reading : Int => reading + _) reduced.symm)

/-- The same retained child word has constant winding for filled-ear queries strictly above its closing chord.

The original selected candidate and embedding exclude every child
boundary edge from the filled ear except the closing chord. A segment
between the two filled-ear queries stays inside and strictly away from
that chord. The incident sides and original selected vertex are allowed.
Exact disjoint-query comparison therefore preserves winding on
the actual stored child word without replaying a search or filling.
-/
theorem reduced_winding_queries {coordinates : Fin vertexCount → Canonical}
    (step : Filling.Clip coordinates remaining)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 3))
      (fun index => coordinates (step.vertices index))) (first last : Canonical)
    (firstSides : let triangle := step.selected.2.val.corner.triangle
      0 ≤ Triangle.determinant triangle.first triangle.second first ∧
        0 ≤ Triangle.determinant triangle.second triangle.third first ∧
          0 < Triangle.determinant triangle.third triangle.first first)
    (lastSides : let triangle := step.selected.2.val.corner.triangle
      0 ≤ Triangle.determinant triangle.first triangle.second last ∧
        0 ≤ Triangle.determinant triangle.second triangle.third last ∧
          0 < Triangle.determinant triangle.third triangle.first last) :
    ((VertexWord.boundary step.reduced).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate last)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
      ((VertexWord.boundary step.reduced).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate first)
          (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum := by
  let triangle := step.selected.2.val.corner.triangle
  have positive : 0 < Triangle.determinant triangle.first triangle.second triangle.third :=
    step.selected.2.val.positive.trans_eq step.selected.2.val.corner.area_eq
  have strict_affine {a b parameter : Fraction.Rational} (aPositive : 0 < a) (bPositive : 0 < b)
      (unit : 0 ≤ parameter ∧ parameter ≤ 1) : 0 < a + parameter * (b - a) := by
    by_cases terminal : parameter = 1
    · exact bPositive.trans_eq (by rewrite [terminal]; ring1)
    · have below : parameter < 1 :=
        ⟨unit.2, fun reverse => terminal (Fraction.Order.Basic.le_antisymm _ _ unit.2 reverse)⟩
      have complement := Arithmetic.sub_pos_direct below
      have positiveTerm := Arithmetic.mul_pos_direct complement aPositive
      have nonnegativeTerm := Arithmetic.mul_nonneg_direct unit.1 bPositive.1
      exact (Arithmetic.add_pos_of_pos_of_nonneg_direct positiveTerm nonnegativeTerm).trans_eq (by ring1)
  have weak_affine {a b parameter : Fraction.Rational} (aNonnegative : 0 ≤ a) (bNonnegative : 0 ≤ b)
      (unit : 0 ≤ parameter ∧ parameter ≤ 1) : 0 ≤ a + parameter * (b - a) := by
    calc
      0 = 0 + 0 := by decide
      _ ≤ (1 - parameter) * a + parameter * b := Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct unit.2) aNonnegative)
        (Arithmetic.mul_nonneg_direct unit.1 bNonnegative)
      _ = _ := by ring1
  apply pathSum_eq_of_query_segment (VertexWord.boundary_path step.reduced) coordinates first last
  intro edge member sourceTime queryTime sourceUnit queryUnit
  rewrite [VertexWord.boundary_eq_ofFn (Nat.zero_lt_succ (remaining + 2)) step.reduced] at member
  obtain ⟨index, actual⟩ := mem_ofFn.mp member
  rewrite [←actual]
  change Boundary.point (Nat.zero_lt_succ (remaining + 2)) (fun index => coordinates (step.reduced index))
    index sourceTime ≠ line first (last - first) queryTime
  let queryPoint := line first (last - first) queryTime
  have reading_positive (start finish : Canonical)
      (atFirst : 0 < Triangle.determinant start finish first)
      (atLast : 0 < Triangle.determinant start finish last) :
      0 < Triangle.determinant start finish queryPoint :=
    (strict_affine atFirst atLast queryUnit).trans_eq
      (Triangle.determinant_line start finish first last queryTime).symm
  have reading_nonnegative (start finish : Canonical)
      (atFirst : 0 ≤ Triangle.determinant start finish first)
      (atLast : 0 ≤ Triangle.determinant start finish last) :
      0 ≤ Triangle.determinant start finish queryPoint :=
    (weak_affine atFirst atLast queryUnit).trans_eq
      (Triangle.determinant_line start finish first last queryTime).symm
  have firstNonnegative := reading_nonnegative triangle.first triangle.second firstSides.1 lastSides.1
  have middleNonnegative := reading_nonnegative triangle.second triangle.third firstSides.2.1 lastSides.2.1
  have closingPositive := reading_positive triangle.third triangle.first firstSides.2.2 lastSides.2.2
  have inside := Triangle.contains_of_determinants_nonnegative triangle.first triangle.second triangle.third
    queryPoint positive firstNonnegative middleNonnegative closingPositive.1
  intro same
  have boundaryInside : Triangle.Contains triangle.first triangle.second triangle.third
      (Boundary.point (Nat.zero_lt_succ (remaining + 2)) (fun index => coordinates (step.reduced index))
        index sourceTime) := by
    rewrite [same]
    exact inside
  obtain ⟨sideTime, _, closing⟩ := (step.reduced_triangle_meeting embedded index sourceUnit).mp boundaryInside
  have vanished : Triangle.determinant triangle.third triangle.first queryPoint = 0 := by
    dsimp only [queryPoint, triangle]
    rewrite [←same, closing, Triangle.determinant_line]
    simp only [-eq_self, -iff_self, Triangle.determinant]
    ring1
  exact closingPositive.ne' vanished

/-- Every admissible query of the same removed ear reads the child winding at its original selected vertex.

The selected vertex has zero incident-side readings and strictly positive
closing-side reading. The original cached orientation supplies those
facts, so comparison with that exact vertex requires no extra query or
caller certificate for the reference point.
-/
theorem reduced_winding_at_corner {coordinates : Fin vertexCount → Canonical}
    (step : Filling.Clip coordinates remaining)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 3))
      (fun index => coordinates (step.vertices index))) (query : Canonical)
    (sides : let triangle := step.selected.2.val.corner.triangle
      0 ≤ Triangle.determinant triangle.first triangle.second query ∧
        0 ≤ Triangle.determinant triangle.second triangle.third query ∧
          0 < Triangle.determinant triangle.third triangle.first query) :
    ((VertexWord.boundary step.reduced).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
      ((VertexWord.boundary step.reduced).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate step.selected.2.val.corner.triangle.second)
          (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum := by
  apply step.reduced_winding_queries embedded step.selected.2.val.corner.triangle.second query ?_ sides
  let triangle := step.selected.2.val.corner.triangle
  have positive : 0 < Triangle.determinant triangle.first triangle.second triangle.third :=
    step.selected.2.val.positive.trans_eq step.selected.2.val.corner.area_eq
  refine ⟨?_, ?_, positive.trans_eq (Triangle.determinant_rotate _ _ _).symm⟩
  · have zero : Triangle.determinant triangle.first triangle.second triangle.second = 0 := by
      unfold Triangle.determinant
      ring1
    exact (Fraction.Order.Basic.le_refl 0).trans_eq zero.symm
  · have zero : Triangle.determinant triangle.second triangle.third triangle.second = 0 := by
      unfold Triangle.determinant
      ring1
    exact (Fraction.Order.Basic.le_refl 0).trans_eq zero.symm

/-- Compute a positive query clearance around the original selected vertex for the same retained child boundary.

The original triangle-meeting law confines every child-boundary point in
the removed ear to its closing chord. Positive orientation excludes the
selected vertex from that chord, supplying actual apartness internally.
The finite boundary constructor then computes its numerical floor once.
-/
def cornerClearance {coordinates : Fin vertexCount → Canonical}
    (step : Filling.Clip coordinates remaining)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 3))
      (fun index => coordinates (step.vertices index))) :
    Boundary.Clearance (Nat.zero_lt_succ (remaining + 2)) (fun index => coordinates (step.reduced index))
      step.selected.2.val.corner.triangle.second := by
  apply Boundary.clearance
  intro edge time unit same
  let triangle := step.selected.2.val.corner.triangle
  have positive : 0 < Triangle.determinant triangle.first triangle.second triangle.third :=
    step.selected.2.val.positive.trans_eq step.selected.2.val.corner.area_eq
  have member : Triangle.Contains triangle.first triangle.second triangle.third
      (Boundary.point (Nat.zero_lt_succ (remaining + 2))
        (fun index => coordinates (step.reduced index)) edge time) := by
    rewrite [same]
    exact Triangle.contains_second _ _ _
  obtain ⟨sideTime, _, closing⟩ := (step.reduced_triangle_meeting embedded edge unit).mp member
  have vanished : Triangle.determinant triangle.third triangle.first triangle.second = 0 := by
    dsimp only [triangle]
    rewrite [←same, closing, Triangle.determinant_line]
    simp only [-eq_self, -iff_self, Triangle.determinant]
    ring1
  exact positive.ne' ((Triangle.determinant_rotate _ _ _).symm.trans vanished)

/-- Every query paid by the retained corner clearance has the same original child winding as the selected vertex.

The caller consumes the already computed numerical floor as a value.
The original child word and coordinate bank feed exact local constancy;
no clipping search, boundary clearance or filling is reconstructed.
-/
theorem reduced_winding_near_corner {coordinates : Fin vertexCount → Canonical}
    (step : Filling.Clip coordinates remaining)
    (prepared : Boundary.Clearance (Nat.zero_lt_succ (remaining + 2))
      (fun index => coordinates (step.reduced index)) step.selected.2.val.corner.triangle.second)
    (query : Canonical)
    (close : Norm.Basic.normSq (query - step.selected.2.val.corner.triangle.second) < prepared.val) :
    ((VertexWord.boundary step.reduced).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
      ((VertexWord.boundary step.reduced).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate step.selected.2.val.corner.triangle.second)
          (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum := by
  exact vertexWordSum_eq_of_nearby step.reduced coordinates
    step.selected.2.val.corner.triangle.second query prepared close

end Filling.Clip

namespace Filling.Certificate

/-- The exact cached successful mesh has the same total face winding as its original anchored word.

Finite incidence cancels the retained internal pairs. The certificate's
original boundary identity then reads the same coordinate owner and
active word, without replaying the filling trace or rebuilding its faces.
-/
theorem winding_sum (polynomial : CoefficientPolynomial) {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) (remaining + 3)} (filled : Filling.Certificate coordinates vertices) :
    (List.ofFn fun index : Fin (remaining + 1) =>
      (Path.Segment.segment polynomial (coordinates (filled.val.faces index).first)
        (coordinates (filled.val.faces index).second)).doubledWinding +
      (Path.Segment.segment polynomial (coordinates (filled.val.faces index).second)
        (coordinates (filled.val.faces index).third)).doubledWinding +
      (Path.Segment.segment polynomial (coordinates (filled.val.faces index).third)
        (coordinates (filled.val.faces index).first)).doubledWinding).sum =
      ((VertexWord.boundary vertices).map fun edge =>
        (Path.Segment.segment polynomial (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum := by
  have accounting := triangleSum_eq_boundarySum polynomial coordinates filled.val
  rewrite [filled.property.1] at accounting
  exact accounting

/-- The original successful filling has nonnegative winding about every queried point on its same anchored word.

Its retained positive face proofs supply every required orientation.
Finite incidence transports the nonnegative face sum to the certificate's
exact original boundary. No extra orientation, nonvanishing, membership
or winding certificate is supplied and no filling work is replayed.
-/
theorem winding_nonnegative {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) (remaining + 3)} (filled : Filling.Certificate coordinates vertices)
    (center : Canonical) :
    0 ≤ ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate center) (coordinates edge.start)
        (coordinates edge.finish)).doubledWinding).sum := by
  have nonnegative := boundarySum_nonnegative center coordinates filled.val filled.property.2
  rewrite [filled.property.1] at nonnegative
  exact nonnegative

/-- Zero winding at an off-boundary query excludes that query from every original closed positive face.

One retained boundary clearance preserves the zero reading nearby. Any
point of a positive face has a strictly interior point within that same
clearance, whose fourfold face winding exceeds the zero boundary sum.
Every face retains its original coordinates and indexed positivity proof.
-/
theorem face_not_contains_of_winding_zero {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) (remaining + 3)} (filled : Filling.Certificate coordinates vertices)
    (query : Canonical)
    (off : ∀ (edge : Fin (remaining + 3)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (remaining + 2))
        (fun index => coordinates (vertices index)) edge time ≠ query)
    (zero : ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 0)
    (face : Fin (remaining + 1)) :
    ¬Triangle.Contains (coordinates (filled.val.faces face).first)
      (coordinates (filled.val.faces face).second) (coordinates (filled.val.faces face).third) query := by
  intro member
  let prepared := Boundary.clearance (Nat.zero_lt_succ (remaining + 2))
    (fun index => coordinates (vertices index)) query off
  obtain ⟨nearby, close, firstPositive, secondPositive, thirdPositive⟩ :=
    Triangle.exists_strict_point_near (coordinates (filled.val.faces face).first)
      (coordinates (filled.val.faces face).second) (coordinates (filled.val.faces face).third)
      query (filled.property.2 face) member prepared.property.1
  have nearbyZero := (vertexWordSum_eq_of_nearby vertices coordinates query nearby prepared close).trans zero
  let contribution : Int := (Path.Segment.segment (Translated.translatedCoordinate nearby)
    (coordinates (filled.val.faces face).first) (coordinates (filled.val.faces face).second)).doubledWinding +
    (Path.Segment.segment (Translated.translatedCoordinate nearby)
      (coordinates (filled.val.faces face).second) (coordinates (filled.val.faces face).third)).doubledWinding +
    (Path.Segment.segment (Translated.translatedCoordinate nearby)
      (coordinates (filled.val.faces face).third) (coordinates (filled.val.faces face).first)).doubledWinding
  have upper := triangleWinding_le_boundarySum nearby coordinates filled.val filled.property.2 face
  have boundaryRead := congrArg (fun boundary : List (OrientedEdge vertexCount) =>
    (boundary.map fun edge => (Path.Segment.segment (Translated.translatedCoordinate nearby)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum) filled.property.1
  have upperZero : contribution ≤ 0 :=
    Eq.mp (congrArg (fun value : Int => contribution ≤ value) (boundaryRead.trans nearbyZero)) upper
  have classified := triangle_winding_classification nearby (coordinates (filled.val.faces face).first)
    (coordinates (filled.val.faces face).second) (coordinates (filled.val.faces face).third)
    (filled.property.2 face) firstPositive.ne' secondPositive.ne' thirdPositive.ne'
  rcases classified with inside | outside
  · have four : contribution = 4 := inside.2
    have impossible : (4 : Int) ≤ 0 := Eq.mp (congrArg (fun value : Int => value ≤ 0) four) upperZero
    exact (by decide : ¬(4 : Int) ≤ 0) impossible
  · exact outside.1 (Triangle.contains_of_determinants_nonnegative _ _ _ _ (filled.property.2 face)
      firstPositive.1 secondPositive.1 thirdPositive.1)

end Filling.Certificate

end Purelib.Geometry.Rational.Polygon.Ear
