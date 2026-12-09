module

public import Purelib.Geometry.Rational.Polygon.Ear
public import Purelib.Topology.Polygon.Stokes.VertexWord.Arc
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Polygon.Boundary.Arc
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Vector.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Rat.List.Maximum.Attainment
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.List.Filter
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.Ring

/-!
# Maximal original blockers and their visible corner segments

The closing-side reading attains its maximum on the original unprotected
blocked occurrences. Embeddedness makes their incident readings strict.
The segment from the corner vertex toward a maximal blocker lies strictly
above every other blocker until its original endpoint.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Ear.Corner

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.List
open Purelib.Data.Fin.Cyclic
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Polygon.Stokes

variable {vertexCount size : Nat}

/-- The original unprotected blockers have an attained greatest closing-side reading.

The supplied blocker makes the displayed finite list nonempty. Its
maximum retains an original bounded occurrence and the same three-reading
obstruction family, including tied or zero closing-side readings.
-/
theorem exists_maximal_blocker {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) size} {position : Fin size}
    (corner : Corner coordinates vertices position) (source : Fin size)
    (failure : VertexFailure corner source) :
    ∃ selected, ∃ _ : VertexFailure corner selected,
      ∀ index, VertexFailure corner index →
        Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices index)) ≤
          Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices selected)) := by
  let first := fun index =>
    Triangle.determinant corner.triangle.first corner.triangle.second (coordinates (vertices index))
  let middle := fun index =>
    Triangle.determinant corner.triangle.second corner.triangle.third (coordinates (vertices index))
  let height := fun index =>
    Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices index))
  let admissible := fun index =>
    ¬IsCorner position index ∧ 0 ≤ first index ∧ 0 ≤ middle index ∧ 0 ≤ height index
  let candidates := (List.ofFn fun index : Fin size => index).filter fun index => decide (admissible index)
  have retained (index : Fin size) : index ∈ candidates ↔ admissible index := by
    constructor
    · intro member
      exact of_decide_eq_true (Filter.mem_filter.mp member).2
    · intro accepted
      exact Filter.mem_filter.mpr ⟨mem_ofFn.mpr ⟨index, rfl⟩, decide_eq_true accepted⟩
  have admissible_of_failure (index : Fin size) (blocked : VertexFailure corner index) : admissible index :=
    ⟨blocked.property, blocked.val.side_nonnegative 0,
      blocked.val.side_nonnegative 1, blocked.val.side_nonnegative 2⟩
  have nonempty : candidates ≠ [] := by
    intro empty
    have member := (retained source).mpr (admissible_of_failure source failure)
    rewrite [empty] at member
    cases member
  obtain ⟨selected, member, maximal⟩ := Maximum.exists_maximizer height candidates nonempty
  have accepted := (retained selected).mp member
  refine ⟨selected, ⟨⟨(first selected, middle selected, height selected),
    rfl, rfl, rfl, accepted.2.1, accepted.2.2.1, accepted.2.2.2⟩, accepted.1⟩, ?_⟩
  intro index blocked
  exact maximal index ((retained index).mpr (admissible_of_failure index blocked))

/-- An unprotected blocker of a positive embedded corner has strict incident-side readings.

A zero reading would place the original blocker on one of the two
original closed incident edges. The retained embedding identifies only
their protected endpoints. The determinant balance then puts its closing
reading strictly below the selected corner vertex's reading.
-/
theorem blocker_strict_sides {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) size} {position : Fin size} {countPositive : 0 < size}
    (corner : Corner coordinates vertices position) (positive : 0 < corner.area)
    (embedded : Boundary.Embedded countPositive (fun index => coordinates (vertices index)))
    (index : Fin size) (blocked : VertexFailure corner index) :
    0 < Triangle.determinant corner.triangle.first corner.triangle.second (coordinates (vertices index)) ∧
      0 < Triangle.determinant corner.triangle.second corner.triangle.third (coordinates (vertices index)) ∧
        Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices index)) <
          Triangle.determinant corner.triangle.third corner.triangle.first corner.triangle.second := by
  have orientation := Eq.mp (congrArg (fun value => (0 : Fraction.Rational) < value) corner.area_eq) positive
  have member := blocked.val.contains orientation
  have firstNonnegative := blocked.val.side_nonnegative 0
  have middleNonnegative := blocked.val.side_nonnegative 1
  have firstNonzero :
      Triangle.determinant corner.triangle.first corner.triangle.second (coordinates (vertices index)) ≠ 0 := by
    intro zero
    obtain ⟨time, unit, same⟩ := Triangle.firstSide_of_determinant_zero
      corner.triangle.first corner.triangle.second corner.triangle.third (coordinates (vertices index))
      orientation member zero
    have original : Boundary.point countPositive (fun vertex => coordinates (vertices vertex))
        (Predecessor.cyclicPredecessor countPositive position) time = coordinates (vertices index) := by
      unfold Boundary.point
      dsimp only
      rewrite [Successor.successor_predecessor, ← corner.first_eq, ← corner.second_eq]
      exact same
    rcases (embedded.vertex_meeting _ index unit).mp original with atFirst | atSecond
    · exact blocked.property (.inl atFirst.1.symm)
    · have selected := (Successor.successor_predecessor countPositive position).symm.trans atSecond.1
      exact blocked.property (.inr (.inl selected.symm))
  have middleNonzero :
      Triangle.determinant corner.triangle.second corner.triangle.third (coordinates (vertices index)) ≠ 0 := by
    intro zero
    obtain ⟨time, unit, same⟩ := Triangle.middleSide_of_determinant_zero
      corner.triangle.first corner.triangle.second corner.triangle.third (coordinates (vertices index))
      orientation member zero
    have original : Boundary.point countPositive (fun vertex => coordinates (vertices vertex)) position time =
        coordinates (vertices index) := by
      unfold Boundary.point
      dsimp only
      rewrite [← corner.second_eq, ← corner.third_eq]
      exact same
    rcases (embedded.vertex_meeting position index unit).mp original with atSecond | atThird
    · exact blocked.property (.inr (.inl atSecond.1.symm))
    · exact blocked.property (.inr (.inr atThird.1.symm))
  have firstPositive :
      0 < Triangle.determinant corner.triangle.first corner.triangle.second (coordinates (vertices index)) :=
    ⟨firstNonnegative, fun reverse => firstNonzero (Basic.le_antisymm _ _ reverse firstNonnegative)⟩
  have middlePositive :
      0 < Triangle.determinant corner.triangle.second corner.triangle.third (coordinates (vertices index)) :=
    ⟨middleNonnegative, fun reverse => middleNonzero (Basic.le_antisymm _ _ reverse middleNonnegative)⟩
  have sumPositive := Arithmetic.add_pos_of_pos_of_nonneg_direct firstPositive middlePositive.1
  have shifted := Arithmetic.add_lt_add_right_direct sumPositive
    (Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices index)))
  have heightBelow :
      Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices index)) <
        Triangle.determinant corner.triangle.first corner.triangle.second corner.triangle.third :=
    ((show Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices index)) =
      0 + Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices index))
      by ring1).trans_lt shifted).trans_eq
      (Triangle.determinant_balance corner.triangle.first corner.triangle.second corner.triangle.third
        (coordinates (vertices index)))
  exact ⟨firstPositive, middlePositive,
    heightBelow.trans_eq (Triangle.determinant_rotate
      corner.triangle.first corner.triangle.second corner.triangle.third).symm⟩

/-- Every interior point toward an original blocker has strict incident readings and greater closing height.

The positive incident readings at the blocker are multiplied by the same
strictly positive segment parameter. The remaining positive fraction of
the corner vertex's height keeps the interior reading above the blocker's
closing-side reading.
-/
theorem blocker_segment_readings {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) size} {position : Fin size} {countPositive : 0 < size}
    (corner : Corner coordinates vertices position) (positive : 0 < corner.area)
    (embedded : Boundary.Embedded countPositive (fun index => coordinates (vertices index)))
    (index : Fin size) (blocked : VertexFailure corner index) {time : Fraction.Rational}
    (interior : 0 < time ∧ time < 1) :
    let query := line corner.triangle.second (coordinates (vertices index) - corner.triangle.second) time
    0 < Triangle.determinant corner.triangle.first corner.triangle.second query ∧
      0 < Triangle.determinant corner.triangle.second corner.triangle.third query ∧
        Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices index)) <
          Triangle.determinant corner.triangle.third corner.triangle.first query := by
  have strict := corner.blocker_strict_sides positive embedded index blocked
  have firstZero : Triangle.determinant corner.triangle.first corner.triangle.second corner.triangle.second = 0 := by
    unfold Triangle.determinant
    ring1
  have middleZero : Triangle.determinant corner.triangle.second corner.triangle.third corner.triangle.second = 0 := by
    unfold Triangle.determinant
    ring1
  have firstRead := Triangle.determinant_line corner.triangle.first corner.triangle.second
    corner.triangle.second (coordinates (vertices index)) time
  have middleRead := Triangle.determinant_line corner.triangle.second corner.triangle.third
    corner.triangle.second (coordinates (vertices index)) time
  rewrite [firstZero] at firstRead
  rewrite [middleZero] at middleRead
  have firstPositive := Arithmetic.mul_pos_direct interior.1 strict.1
  have middlePositive := Arithmetic.mul_pos_direct interior.1 strict.2.1
  have heightDifference := Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct interior.2)
    (Arithmetic.sub_pos_direct strict.2.2)
  have heightIdentity :
      Triangle.determinant corner.triangle.third corner.triangle.first
          (line corner.triangle.second (coordinates (vertices index) - corner.triangle.second) time) -
        Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices index)) =
          (1 - time) *
            (Triangle.determinant corner.triangle.third corner.triangle.first corner.triangle.second -
              Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices index))) := by
    rewrite [Triangle.determinant_line]
    ring1
  exact ⟨firstPositive.trans_eq (firstRead.trans (by ring1)).symm,
    middlePositive.trans_eq (middleRead.trans (by ring1)).symm,
    Arithmetic.lt_of_sub_pos_direct (heightDifference.trans_eq heightIdentity.symm)⟩

/-- An original nonincident boundary edge cannot enter the corner above every original blocker.

An endpoint above the retained maximum cannot belong to the triangle.
Its nonnegative closing reading then forces any contained edge point to
exit across an original incident side, contradicting embeddedness.
-/
private theorem maximal_blocker_excludes_high_boundary {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) size} {position : Fin size} {countPositive : 0 < size}
    (corner : Corner coordinates vertices position) (positive : 0 < corner.area)
    (embedded : Boundary.Embedded countPositive (fun index => coordinates (vertices index)))
    (selected : Fin size) (blocked : VertexFailure corner selected)
    (maximal : ∀ index, VertexFailure corner index →
      Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices index)) ≤
        Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices selected)))
    (edge : Fin size)
    (notPrevious : edge ≠ Predecessor.cyclicPredecessor countPositive position) (notSelected : edge ≠ position)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1)
    (member : Triangle.Contains corner.triangle.first corner.triangle.second corner.triangle.third
      (Boundary.point countPositive (fun index => coordinates (vertices index)) edge time))
    (above : Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices selected)) <
      Triangle.determinant corner.triangle.third corner.triangle.first
        (Boundary.point countPositive (fun index => coordinates (vertices index)) edge time)) : False := by
  let height := Triangle.determinant corner.triangle.third corner.triangle.first
  have orientation := Eq.mp (congrArg (fun value => (0 : Fraction.Rational) < value) corner.area_eq) positive
  have nonnegative : 0 ≤ height (coordinates (vertices selected)) := blocked.val.side_nonnegative 2
  have firstZero : height corner.triangle.first = 0 := by
    dsimp only [height]
    unfold Triangle.determinant
    ring1
  have thirdZero : height corner.triangle.third = 0 := by
    dsimp only [height]
    unfold Triangle.determinant
    ring1
  have endpointOutside (vertex : Fin size) (notCorner : vertex ≠ position)
      (high : height (coordinates (vertices selected)) < height (coordinates (vertices vertex))) :
      ¬Triangle.Contains corner.triangle.first corner.triangle.second corner.triangle.third
        (coordinates (vertices vertex)) := by
    intro inside
    have heightPositive := nonnegative.trans_lt high
    have unprotected : ¬IsCorner position vertex := by
      intro atCorner
      rcases atCorner with first | second | third
      · rewrite [first, ← corner.first_eq] at heightPositive
        exact heightPositive.ne' firstZero
      · exact notCorner second
      · rewrite [third, ← corner.third_eq] at heightPositive
        exact heightPositive.ne' thirdZero
    have readings := Triangle.determinants_nonnegative corner.triangle.first corner.triangle.second
      corner.triangle.third (coordinates (vertices vertex)) orientation.1 inside
    have failure : VertexFailure corner vertex :=
      ⟨⟨(Triangle.determinant corner.triangle.first corner.triangle.second (coordinates (vertices vertex)),
          Triangle.determinant corner.triangle.second corner.triangle.third (coordinates (vertices vertex)),
          height (coordinates (vertices vertex))),
        rfl, rfl, rfl, readings.1, readings.2.1, readings.2.2⟩, unprotected⟩
    exact high.2 (maximal vertex failure)
  have targetNotSelected : Successor.cyclicSuccessor countPositive edge ≠ position := by
    intro same
    have back := congrArg (Predecessor.cyclicPredecessor countPositive) same
    rewrite [Successor.predecessor_successor] at back
    exact notPrevious back
  by_cases zero : time = 0
  · rewrite [zero, Boundary.point_zero] at member above
    exact endpointOutside edge notSelected above member
  by_cases one : time = 1
  · rewrite [one, Boundary.point_one] at member above
    exact endpointOutside _ targetNotSelected above member
  have interior : 0 < time ∧ time < 1 :=
    ⟨⟨unit.1, fun reverse => zero (Basic.le_antisymm _ _ reverse unit.1)⟩,
      ⟨unit.2, fun reverse => one (Basic.le_antisymm _ _ unit.2 reverse)⟩⟩
  have endpoint : ∃ endpointTime : Fraction.Rational,
      (0 ≤ endpointTime ∧ endpointTime ≤ 1) ∧
        (¬Triangle.Contains corner.triangle.first corner.triangle.second corner.triangle.third
          (line (coordinates (vertices edge))
            (coordinates (vertices (Successor.cyclicSuccessor countPositive edge)) -
              coordinates (vertices edge)) endpointTime)) ∧
          0 ≤ height (line (coordinates (vertices edge))
            (coordinates (vertices (Successor.cyclicSuccessor countPositive edge)) -
              coordinates (vertices edge)) endpointTime) := by
    by_cases sourceHigh : height (coordinates (vertices selected)) < height (coordinates (vertices edge))
    · refine ⟨0, by decide, ?_, ?_⟩
      · rewrite [line_zero]
        exact endpointOutside edge notSelected sourceHigh
      · rewrite [line_zero]
        exact nonnegative.trans sourceHigh.1
    · have sourceBelow := Arithmetic.le_of_not_gt_direct sourceHigh
      have targetHigh : height (coordinates (vertices selected)) <
          height (coordinates (vertices (Successor.cyclicSuccessor countPositive edge))) := by
        apply Arithmetic.lt_of_not_ge_direct
        intro targetBelow
        have bounded := (Box.coordinate_between
          ⟨Basic.min_le_left _ _, sourceBelow⟩ ⟨Basic.min_le_right _ _, targetBelow⟩ unit).2
        have reading := Triangle.determinant_line corner.triangle.third corner.triangle.first
          (coordinates (vertices edge)) (coordinates (vertices (Successor.cyclicSuccessor countPositive edge))) time
        exact above.2 (reading.trans_le bounded)
      refine ⟨1, by decide, ?_, ?_⟩
      · rewrite [line_one]
        exact endpointOutside _ targetNotSelected targetHigh
      · rewrite [line_one]
        exact nonnegative.trans targetHigh.1
  obtain ⟨endpointTime, endpointUnit, outside, endpointNonnegative⟩ := endpoint
  obtain ⟨crossingTime, crossingInterior, crossings⟩ :=
    Triangle.segment_exit corner.triangle.first corner.triangle.second corner.triangle.third
      (coordinates (vertices edge)) (coordinates (vertices (Successor.cyclicSuccessor countPositive edge)))
      orientation member interior endpointTime endpointUnit outside endpointNonnegative
  rcases crossings with ⟨edgeTime, edgeUnit, same⟩ | ⟨edgeTime, edgeUnit, same⟩
  · have firstReading : Boundary.point countPositive (fun index => coordinates (vertices index))
        (Predecessor.cyclicPredecessor countPositive position) edgeTime =
          line corner.triangle.first (corner.triangle.second - corner.triangle.first) edgeTime := by
      unfold Boundary.point
      rewrite [Successor.successor_predecessor, corner.first_eq, corner.second_eq]
      rfl
    exact embedded.no_interior_meeting edge _ notPrevious crossingInterior edgeUnit
      (same.symm.trans firstReading.symm)
  · have middleReading : Boundary.point countPositive (fun index => coordinates (vertices index)) position edgeTime =
        line corner.triangle.second (corner.triangle.third - corner.triangle.second) edgeTime := by
      unfold Boundary.point
      rewrite [corner.second_eq, corner.third_eq]
      rfl
    exact embedded.no_interior_meeting edge position notSelected crossingInterior edgeUnit
      (same.symm.trans middleReading.symm)

/-- The open segment from a positive embedded corner to a maximal blocker misses every original closed edge.

Every interior segment point has strict incident readings and closing
height above the retained maximum. A meeting on a nonincident original
edge would have a still higher endpoint. Such an endpoint either is an
original higher blocker or forces an interior crossing of an original
incident edge, contradicting the same retained boundary embedding.
-/
theorem maximal_blocker_diagonal_no_interior_meeting {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) size} {position : Fin size} {countPositive : 0 < size}
    (corner : Corner coordinates vertices position) (positive : 0 < corner.area)
    (embedded : Boundary.Embedded countPositive (fun index => coordinates (vertices index)))
    (selected : Fin size) (blocked : VertexFailure corner selected)
    (maximal : ∀ index, VertexFailure corner index →
      Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices index)) ≤
        Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices selected)))
    (edge : Fin size) {edgeTime diagonalTime : Fraction.Rational}
    (edgeUnit : 0 ≤ edgeTime ∧ edgeTime ≤ 1) (diagonalInterior : 0 < diagonalTime ∧ diagonalTime < 1) :
    Boundary.point countPositive (fun index => coordinates (vertices index)) edge edgeTime ≠
      line corner.triangle.second (coordinates (vertices selected) - corner.triangle.second) diagonalTime := by
  intro meeting
  have strict := corner.blocker_segment_readings positive embedded selected blocked diagonalInterior
  have notPrevious : edge ≠ Predecessor.cyclicPredecessor countPositive position := by
    intro same
    have zero : Triangle.determinant corner.triangle.first corner.triangle.second
        (Boundary.point countPositive (fun index => coordinates (vertices index)) edge edgeTime) = 0 := by
      rewrite [same]
      unfold Boundary.point
      dsimp only
      rewrite [Successor.successor_predecessor, ← corner.first_eq, ← corner.second_eq,
        Triangle.determinant_line]
      unfold Triangle.determinant
      ring1
    exact strict.1.ne'
      ((congrArg (Triangle.determinant corner.triangle.first corner.triangle.second) meeting).symm.trans zero)
  have notSelected : edge ≠ position := by
    intro same
    have zero : Triangle.determinant corner.triangle.second corner.triangle.third
        (Boundary.point countPositive (fun index => coordinates (vertices index)) edge edgeTime) = 0 := by
      rewrite [same]
      unfold Boundary.point
      dsimp only
      rewrite [← corner.second_eq, ← corner.third_eq, Triangle.determinant_line]
      unfold Triangle.determinant
      ring1
    exact strict.2.1.ne'
      ((congrArg (Triangle.determinant corner.triangle.second corner.triangle.third) meeting).symm.trans zero)
  have orientation := Eq.mp (congrArg (fun value => (0 : Fraction.Rational) < value) corner.area_eq) positive
  have closingPositive := (blocked.val.side_nonnegative 2).trans_lt strict.2.2
  have member := Triangle.contains_of_determinants_nonnegative corner.triangle.first corner.triangle.second
    corner.triangle.third _ orientation strict.1.1 strict.2.1.1 closingPositive.1
  have originalMember := Eq.mp (congrArg (fun point =>
    Triangle.Contains corner.triangle.first corner.triangle.second corner.triangle.third point) meeting.symm) member
  have originalAbove := Eq.mp (congrArg (fun point =>
    Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices selected)) <
      Triangle.determinant corner.triangle.third corner.triangle.first point) meeting.symm) strict.2.2
  exact corner.maximal_blocker_excludes_high_boundary positive embedded selected blocked maximal edge
    notPrevious notSelected edgeUnit originalMember originalAbove

/-- A positive embedded corner with an original blocker has two smaller embedded arcs through a maximal blocker.

The attained original blocker is located in the supplied retained successor
orbit based at the corner position. Its unprotected occurrence gives both
strict count decreases, and the original boundary-disjoint diagonal gives
embeddedness of the same two complementary arc words.
-/
theorem exists_maximal_blocker_arcs {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) size} {position : Fin size} {countPositive : 0 < size}
    (corner : Corner coordinates vertices position) (positive : 0 < corner.area)
    (embedded : Boundary.Embedded countPositive (fun index => coordinates (vertices index)))
    (source : Fin size) (failure : VertexFailure corner source)
    (orbit : (Successor.bijection countPositive).Orbit position) :
    ∃ cut : Fin orbit.labels.length,
      ∃ _ : VertexFailure corner (orbit.get cut),
        (∀ index, VertexFailure corner index →
          Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices index)) ≤
            Triangle.determinant corner.triangle.third corner.triangle.first
              (coordinates (vertices (orbit.get cut)))) ∧
        (3 ≤ cut.val + 1 ∧ 3 ≤ orbit.labels.length - cut.val + 1 ∧
          cut.val + 1 < size ∧ orbit.labels.length - cut.val + 1 < size) ∧
        Boundary.Embedded (Nat.zero_lt_succ cut.val)
          (fun index => coordinates (VertexWord.arcTo countPositive vertices orbit cut index)) ∧
        Boundary.Embedded (Nat.zero_lt_succ (orbit.labels.length - cut.val))
          (fun index => coordinates (VertexWord.arcFrom countPositive vertices orbit cut index)) := by
  obtain ⟨selected, blocked, maximal⟩ := corner.exists_maximal_blocker source failure
  have member := orbit.contains_of_singleCycle (Successor.bijection_isSingleCycle countPositive) selected
  have tableMember : selected ∈ List.ofFn (fun index : Fin orbit.labels.length => orbit.get index) :=
    Eq.mpr (congrArg (fun labels : List (Fin size) => selected ∈ labels)
      (OfFn.Basic.ofFn_getElem orbit.labels)) member
  obtain ⟨cut, cutEq⟩ := mem_ofFn.mp tableMember
  have cutBlocked : VertexFailure corner (orbit.get cut) :=
    Eq.mpr (congrArg (VertexFailure corner) cutEq) blocked
  have cutMaximal (index : Fin size) (other : VertexFailure corner index) :
      Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices index)) ≤
        Triangle.determinant corner.triangle.third corner.triangle.first
          (coordinates (vertices (orbit.get cut))) :=
    (maximal index other).trans_eq (congrArg (fun vertex =>
      Triangle.determinant corner.triangle.third corner.triangle.first (coordinates (vertices vertex))) cutEq.symm)
  have counts := VertexWord.arc_counts countPositive orbit cut
    (fun same => cutBlocked.property (.inr (.inl same)))
    (fun same => cutBlocked.property (.inr (.inr same)))
    (fun same => cutBlocked.property (.inl same))
  have apart : ∀ (edge : Fin size) (edgeTime chordTime : Fraction.Rational),
      (0 ≤ edgeTime ∧ edgeTime ≤ 1) → (0 < chordTime ∧ chordTime < 1) →
        Boundary.point countPositive (fun index => coordinates (vertices index)) edge edgeTime ≠
          line (coordinates (vertices position))
            (coordinates (vertices (orbit.get cut)) - coordinates (vertices position)) chordTime := by
    intro edge edgeTime chordTime edgeUnit chordInterior
    have direct := corner.maximal_blocker_diagonal_no_interior_meeting positive embedded
      (orbit.get cut) cutBlocked cutMaximal edge edgeUnit chordInterior
    rewrite [corner.second_eq] at direct
    exact direct
  have children := Boundary.Embedded.arcs countPositive coordinates vertices embedded orbit cut apart
  exact ⟨cut, cutBlocked, cutMaximal, counts, children.1, children.2⟩

end Purelib.Geometry.Rational.Polygon.Ear.Corner
