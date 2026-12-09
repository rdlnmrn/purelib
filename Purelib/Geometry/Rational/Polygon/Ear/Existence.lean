module

public import Purelib.Geometry.Rational.Polygon.Ear.Filling
public import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
public import Purelib.Polynomial.Dense.Gaussian.Path.Segment
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Geometry.Rational.Polygon.Ear.Arc
import Purelib.Geometry.Rational.Polygon.Ear.Corner.Exposed
import Purelib.Geometry.Rational.Polygon.Ear.Diagonal
import Purelib.Geometry.Rational.Polygon.Ear.Diagonal.Winding
import Purelib.Geometry.Rational.Polygon.Ear.Filling.Geometry
import Purelib.Geometry.Rational.Polygon.Ear.Winding.Orientation
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Winding.Polygon.Coordinate.Arcs
import Purelib.Topology.Polygon.Stokes.VertexWord.Arc
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Remove
import Purelib.Data.Fin.Remove.Cyclic
import Purelib.Data.Vector.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Subtraction

/-! # Accepted original ears away from a protected boundary edge -/

namespace Purelib.Geometry.Rational.Polygon.Ear.Filling.Prepared

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Fin
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Polygon
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Winding.Polygon

variable {vertexCount : Nat}

/-- The complete original-word selection claim at one retained successor length.

The prepared search remains a value argument. Both endpoint exclusions
refer to the displayed original protected edge, and the returned payload
belongs to that same preparation's actual accepted row.
-/
private def SelectionAway (coordinates : Fin vertexCount → Canonical) (size : Nat) : Prop :=
  (vertices : Vec (Fin vertexCount) (size + 1)) →
  (prepared : Prepared coordinates vertices) →
  (atLeastThree : 3 ≤ size + 1) →
  (embedded : Boundary.Embedded (Nat.zero_lt_succ size)
    (fun index => coordinates (vertices index))) →
  (reference : Canonical) →
  (referenceOff : ∀ (edge : Fin (size + 1)) (time : Fraction.Rational),
    (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ size)
      (fun index => coordinates (vertices index)) edge time ≠ reference) →
  (known : ((Stokes.VertexWord.boundary vertices).map fun edge =>
    (Path.Segment.segment (Translated.translatedCoordinate reference)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4) →
  (edge : Fin (size + 1)) →
  ∃ selected : Selected prepared,
    selected.1 ≠ edge ∧ selected.1 ≠ Successor.cyclicSuccessor (Nat.zero_lt_succ size) edge

/-- Avoiding both endpoints of the final edge places a bounded occurrence strictly inside its word.
-/
private theorem interior_of_away_last {size : Nat} (tip : Fin (size + 1))
    (away : tip ≠ Fin.last size ∧
      tip ≠ Successor.cyclicSuccessor (Nat.zero_lt_succ size) (Fin.last size)) :
    0 < tip.val ∧ tip.val < size := by
  have notLast : tip.val ≠ size := fun same => away.1 (Fin.ext same)
  have notZero : tip.val ≠ 0 := by
    intro same
    apply away.2
    rewrite [Successor.cyclicSuccessor_last]
    exact Fin.ext same
  exact ⟨Nat.pos_of_ne_zero notZero, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ tip.isLt) notLast⟩

/-- Two smaller positive complementary arcs supply an original accepted ear away from any parent edge.

The protected edge's original source occurs in the same retained orbit.
The complementary child omits that edge from its ordinary chain. An ear
away from its closing edge is therefore strictly interior to that child,
and its original orbit position avoids both protected parent endpoints.
-/
private theorem selected_away_of_split {size : Nat}
    {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) (size + 1)}
    (prepared : Prepared coordinates vertices)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ size)
      (fun index => coordinates (vertices index)))
    (inductionHypothesis : ∀ smaller, smaller < size → SelectionAway coordinates smaller)
    {base : Fin (size + 1)}
    (orbit : (Successor.bijection (Nat.zero_lt_succ size)).Orbit base)
    (cut : Fin orbit.labels.length)
    (apart : ∀ (edge : Fin (size + 1)) (edgeTime chordTime : Fraction.Rational),
      (0 ≤ edgeTime ∧ edgeTime ≤ 1) → (0 < chordTime ∧ chordTime < 1) →
        Boundary.point (Nat.zero_lt_succ size) (fun index => coordinates (vertices index))
            edge edgeTime ≠
          line (coordinates (vertices base))
            (coordinates (vertices (orbit.get cut)) - coordinates (vertices base)) chordTime)
    (time : Fraction.Rational) (interior : 0 < time ∧ time < 1)
    (known : ((Stokes.VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate
        (line (coordinates (vertices base))
          (coordinates (vertices (orbit.get cut)) - coordinates (vertices base)) time))
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (counts : 3 ≤ cut.val + 1 ∧ 3 ≤ orbit.labels.length - cut.val + 1 ∧
      cut.val + 1 < size + 1 ∧ orbit.labels.length - cut.val + 1 < size + 1)
    (toEmbedded : Boundary.Embedded (Nat.zero_lt_succ cut.val)
      (fun index => coordinates (Stokes.VertexWord.arcTo (Nat.zero_lt_succ size)
        vertices orbit cut index)))
    (fromEmbedded : Boundary.Embedded (Nat.zero_lt_succ (orbit.labels.length - cut.val))
      (fun index => coordinates (Stokes.VertexWord.arcFrom (Nat.zero_lt_succ size)
        vertices orbit cut index)))
    (edge : Fin (size + 1)) :
    ∃ selected : Selected prepared,
      selected.1 ≠ edge ∧ selected.1 ≠ Successor.cyclicSuccessor (Nat.zero_lt_succ size) edge := by
  let positive := Nat.zero_lt_succ size
  have member := orbit.contains_of_singleCycle (Successor.bijection_isSingleCycle positive) edge
  have tableMember : edge ∈ List.ofFn (fun index : Fin orbit.labels.length => orbit.get index) :=
    Eq.mpr (congrArg (fun labels : List (Fin (size + 1)) => edge ∈ labels)
      (OfFn.Basic.ofFn_getElem orbit.labels)) member
  obtain ⟨source, sourceRead⟩ := mem_ofFn.mp tableMember
  have references := Coordinate.vertexWordSum_arcs_positive vertices coordinates embedded
    orbit cut apart time interior known
  by_cases sourceBefore : source.val < cut.val
  · let child := Stokes.VertexWord.arcFrom positive vertices orbit cut
    let childPrepared := checkedSearch (orbit.labels.length - cut.val + 1) coordinates child
    obtain ⟨reference, referenceOff, four⟩ := references.2
    obtain ⟨childSelected, childAway⟩ := inductionHypothesis (orbit.labels.length - cut.val)
      (Nat.lt_of_succ_lt_succ counts.2.2.2) child childPrepared counts.2.1 fromEmbedded
      reference referenceOff four (Fin.last (orbit.labels.length - cut.val))
    have childInterior := interior_of_away_last childSelected.1 childAway
    have before : cut.val + childSelected.1.val < orbit.labels.length :=
      (Nat.add_lt_add_left childInterior.2 cut.val).trans_eq
        (Subtraction.add_sub_of_le (Nat.le_of_lt cut.isLt))
    let tip : Fin orbit.labels.length := ⟨cut.val + childSelected.1.val, before⟩
    have tipPositive : 0 < tip.val :=
      Nat.lt_of_lt_of_le childInterior.1 (Nat.le_add_left childSelected.1.val cut.val)
    have notSource : tip.val ≠ source.val :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le sourceBefore (Nat.le_add_right cut.val childSelected.1.val))
    have notNext : tip.val ≠ source.val + 1 := Nat.ne_of_gt
      (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt sourceBefore) (Nat.add_lt_add_left childInterior.1 cut.val))
    have away := Stokes.VertexWord.position_away_from_edge positive orbit source tip
      tipPositive notSource notNext
    obtain ⟨selected, selectedRead⟩ := Candidate.selected_of_arcFrom vertices coordinates embedded
      prepared orbit cut apart time interior known childSelected.1 childInterior.1 childInterior.2
      childSelected.2.val
    have reading : selected.1 = orbit.get tip := selectedRead.trans
      (Stokes.VertexWord.arcPosition_before positive orbit _ before)
    exact ⟨selected,
      fun same => away.1 (reading.symm.trans (same.trans sourceRead.symm)),
      fun same => away.2 (reading.symm.trans (same.trans
        (congrArg (Successor.cyclicSuccessor positive) sourceRead).symm))⟩
  · let child := Stokes.VertexWord.arcTo positive vertices orbit cut
    let childPrepared := checkedSearch (cut.val + 1) coordinates child
    obtain ⟨reference, referenceOff, four⟩ := references.1
    obtain ⟨childSelected, childAway⟩ := inductionHypothesis cut.val
      (Nat.lt_of_succ_lt_succ counts.2.2.1) child childPrepared counts.1 toEmbedded
      reference referenceOff four (Fin.last cut.val)
    have childInterior := interior_of_away_last childSelected.1 childAway
    let tip : Fin orbit.labels.length :=
      ⟨childSelected.1.val, Nat.lt_trans childInterior.2 cut.isLt⟩
    have beforeSource : tip.val < source.val := Nat.lt_of_lt_of_le childInterior.2
      (Nat.le_of_not_lt sourceBefore)
    have notSource : tip.val ≠ source.val := Nat.ne_of_lt beforeSource
    have notNext : tip.val ≠ source.val + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt beforeSource)
    have away := Stokes.VertexWord.position_away_from_edge positive orbit source tip
      childInterior.1 notSource notNext
    obtain ⟨selected, selectedRead⟩ := Candidate.selected_of_arcTo vertices coordinates embedded
      prepared orbit cut apart time interior known childSelected.1 childInterior.1 childInterior.2
      childSelected.2.val
    have reading : selected.1 = orbit.get tip := selectedRead
    exact ⟨selected,
      fun same => away.1 (reading.symm.trans (same.trans sourceRead.symm)),
      fun same => away.2 (reading.symm.trans (same.trans
        (congrArg (Successor.cyclicSuccessor positive) sourceRead).symm))⟩

/-- A checked clipping step on the protected edge lifts a child ear away from its new closing edge.

Restoration identifies that closing edge's two endpoints with the original
tip's predecessor and successor. The child selection avoids both, and its
restored occurrence also differs from the deleted tip. These three exact
original exclusions protect either original incident edge.
-/
private theorem selected_away_after_clip {remaining : Nat}
    {coordinates : Fin vertexCount → Canonical} (step : Clip coordinates remaining)
    (inductionHypothesis : SelectionAway coordinates (remaining + 2))
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 3))
      (fun index => coordinates (step.vertices index)))
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (remaining + 4)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (remaining + 3))
        (fun index => coordinates (step.vertices index)) edge time ≠ reference)
    (known : ((Stokes.VertexWord.boundary step.vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (edge : Fin (remaining + 4))
    (onEdge : step.selected.1 = edge ∨ step.selected.1 =
      Successor.cyclicSuccessor (Nat.zero_lt_succ (remaining + 3)) edge) :
    ∃ selected : Selected step.prepared,
      selected.1 ≠ edge ∧ selected.1 ≠
        Successor.cyclicSuccessor (Nat.zero_lt_succ (remaining + 3)) edge := by
  let parentPositive := Nat.zero_lt_succ (remaining + 3)
  let childPositive := Nat.zero_lt_succ (remaining + 2)
  let previous := Predecessor.cyclicPredecessor parentPositive step.selected.1
  let restore := Remove.restoreFinIndex step.selected.1
  have previousDifferent : previous ≠ step.selected.1 := by
    intro same
    have fixed : Successor.cyclicSuccessor parentPositive step.selected.1 = step.selected.1 :=
      (congrArg (Successor.cyclicSuccessor parentPositive) same).symm.trans
        (Successor.successor_predecessor parentPositive step.selected.1)
    exact (Successor.bijection_isSingleCycle parentPositive).no_early_return
      step.selected.1 1 (by decide) (Nat.lt_of_lt_of_le (by decide : 1 < 4) (Nat.le_add_left 4 remaining)) fixed
  let closing := Remove.removeFinIndex step.selected.1 previous previousDifferent
  have closingSource : restore closing = previous :=
    Remove.restoreFinIndex_removeFinIndex step.selected.1 previous previousDifferent
  have skipped : Successor.cyclicSuccessor parentPositive (restore closing) = step.selected.1 :=
    (congrArg (Successor.cyclicSuccessor parentPositive) closingSource).trans
      (Successor.successor_predecessor parentPositive step.selected.1)
  have closingTarget : restore (Successor.cyclicSuccessor childPositive closing) =
      Successor.cyclicSuccessor parentPositive step.selected.1 :=
    (Remove.restoreFinIndex_cyclicSuccessor childPositive step.selected.1 closing).trans
      (ite_eq_left skipped)
  obtain ⟨childReference, childOff, childKnown⟩ :=
    step.reduced_positive embedded reference referenceOff known
  let childPrepared := checkedSearch (remaining + 3) coordinates step.reduced
  have childCount : 3 ≤ remaining + 3 := Nat.add_le_add_right (Nat.zero_le remaining) 3
  obtain ⟨childSelected, childAway⟩ := inductionHypothesis step.reduced childPrepared childCount
    (step.reduced_embedded embedded) childReference childOff childKnown closing
  have notPrevious : restore childSelected.1 ≠ previous := by
    intro same
    exact childAway.1 (Remove.restoreFinIndex_injective step.selected.1
      (same.trans closingSource.symm))
  have notNext : restore childSelected.1 ≠
      Successor.cyclicSuccessor parentPositive step.selected.1 := by
    intro same
    exact childAway.2 (Remove.restoreFinIndex_injective step.selected.1
      (same.trans closingTarget.symm))
  obtain ⟨selected, reading⟩ := step.selected_of_reduced embedded reference referenceOff known
    childSelected.2.val notPrevious notNext
  have notRemoved := Remove.restoreFinIndex_ne step.selected.1 childSelected.1
  rcases onEdge with atSource | atTarget
  · refine ⟨selected, ?_, ?_⟩
    · intro same
      exact notRemoved (reading.symm.trans (same.trans atSource.symm))
    · intro same
      exact notNext (reading.symm.trans (same.trans
        (congrArg (Successor.cyclicSuccessor parentPositive) atSource).symm))
  · refine ⟨selected, ?_, ?_⟩
    · intro same
      have previousRead : previous = edge :=
        (congrArg (Predecessor.cyclicPredecessor parentPositive) atTarget).trans
          (Successor.predecessor_successor parentPositive edge)
      exact notPrevious (reading.symm.trans (same.trans previousRead.symm))
    · intro same
      exact notRemoved (reading.symm.trans (same.trans atTarget.symm))

/-- The original search decision reduces a longer protected-edge claim to smaller retained words.

An existing selected tip either already avoids the protected edge or is
clipped once. An exhausted decision retains a blocker at an exposed
positive corner; its maximal blocker supplies two smaller embedded
positive arcs, one of which omits the protected edge.
-/
private theorem selected_away_long (coordinates : Fin vertexCount → Canonical) (remaining : Nat)
    (inductionHypothesis : ∀ smaller, smaller < remaining + 3 →
      SelectionAway coordinates smaller) : SelectionAway coordinates (remaining + 3) := by
  intro vertices prepared _atLeastThree embedded reference referenceOff known edge
  cases decision : prepared.val.2 with
  | inl selected =>
    by_cases atSource : selected.1 = edge
    · let step := Clip.ofPrepared remaining coordinates vertices prepared selected decision
      exact selected_away_after_clip step
        (inductionHypothesis (remaining + 2) (Nat.lt_succ_self _))
        embedded reference referenceOff known edge (.inl atSource)
    · by_cases atTarget : selected.1 =
        Successor.cyclicSuccessor (Nat.zero_lt_succ (remaining + 3)) edge
      · let step := Clip.ofPrepared remaining coordinates vertices prepared selected decision
        exact selected_away_after_clip step
          (inductionHypothesis (remaining + 2) (Nat.lt_succ_self _))
          embedded reference referenceOff known edge (.inr atTarget)
      · exact ⟨selected, atSource, atTarget⟩
  | inr rejected =>
    obtain ⟨position, exposedPositive⟩ := Corner.exists_positive
      (remaining := remaining + 1) coordinates vertices embedded reference referenceOff known
    cases rejected.val.get position with
    | orientation corner nonpositive =>
      have nonpositiveAt := Eq.mp (congrArg (fun value => value ≤ (0 : Fraction.Rational))
        (corner.area_eq_of_same (Corner.ofVertices (remaining + 4) coordinates vertices position)))
          nonpositive
      exact (exposedPositive.2 nonpositiveAt).elim
    | vertex corner positive blocked =>
      let cyclePositive := Nat.zero_lt_succ (remaining + 3)
      let orbit := Bijection.Orbit.ofPermutation (Successor.bijection cyclePositive) position
      obtain ⟨cut, failure, maximal, counts, toEmbedded, fromEmbedded⟩ :=
        corner.exists_maximal_blocker_arcs positive embedded blocked.1 blocked.2 orbit
      obtain ⟨time, interior, _off, four⟩ := corner.maximal_blocker_positive_point positive
        embedded reference referenceOff known (orbit.get cut) failure maximal
      have apart : ∀ (original : Fin (remaining + 4)) (edgeTime chordTime : Fraction.Rational),
          (0 ≤ edgeTime ∧ edgeTime ≤ 1) → (0 < chordTime ∧ chordTime < 1) →
            Boundary.point cyclePositive (fun index => coordinates (vertices index))
                original edgeTime ≠
              line (coordinates (vertices position))
                (coordinates (vertices (orbit.get cut)) - coordinates (vertices position))
                  chordTime := by
        intro original edgeTime chordTime edgeUnit chordInterior
        have direct := corner.maximal_blocker_diagonal_no_interior_meeting positive embedded
          (orbit.get cut) failure maximal original edgeUnit chordInterior
        rewrite [corner.second_eq] at direct
        exact direct
      let total (query : Canonical) : Int := ((Stokes.VertexWord.boundary vertices).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate query)
          (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum
      have pointRead : line corner.triangle.second
            (coordinates (vertices (orbit.get cut)) - corner.triangle.second) time =
          line (coordinates (vertices position))
            (coordinates (vertices (orbit.get cut)) - coordinates (vertices position)) time := by
        rewrite [corner.second_eq]
        rfl
      have originalFour : total (line (coordinates (vertices position))
          (coordinates (vertices (orbit.get cut)) - coordinates (vertices position)) time) = 4 :=
        (congrArg total pointRead).symm.trans four
      exact selected_away_of_split prepared embedded inductionHypothesis orbit cut apart time
        interior originalFour counts toEmbedded fromEmbedded edge

/-- Strong induction preserves the original search ownership at every smaller successor length. -/
private theorem selectionAway (coordinates : Fin vertexCount → Canonical) (size : Nat) :
    SelectionAway coordinates size := by
  have atSize (size : Nat)
      (inductionHypothesis : ∀ smaller, smaller < size → SelectionAway coordinates smaller) :
      SelectionAway coordinates size := by
    cases size with
    | zero =>
      intro _vertices _prepared atLeastThree
      exact ((by decide : ¬ (3 : Nat) ≤ 1) atLeastThree).elim
    | succ size =>
      cases size with
      | zero =>
        intro _vertices _prepared atLeastThree
        exact ((by decide : ¬ (3 : Nat) ≤ 2) atLeastThree).elim
      | succ size =>
        cases size with
        | zero =>
          intro vertices prepared _atLeastThree embedded reference referenceOff known edge
          obtain ⟨position, positive⟩ := Corner.exists_positive (remaining := 0)
            coordinates vertices embedded reference referenceOff known
          exact prepared.selected_away_from_edge_of_triangle
            (Corner.ofVertices 3 coordinates vertices position) positive edge
        | succ remaining =>
          exact selected_away_long coordinates remaining inductionHypothesis

  have through (bound : Nat) : ∀ size, size ≤ bound → SelectionAway coordinates size := by
    induction bound with
    | zero =>
        intro size order
        have same : size = 0 := Nat.eq_zero_of_le_zero order
        subst size
        exact atSize 0 (fun smaller earlier => (Nat.not_lt_zero smaller earlier).elim)
    | succ bound previous =>
        intro size order
        rcases Nat.eq_or_lt_of_le order with same | earlier
        · subst size
          exact atSize (bound + 1) (fun smaller earlier => previous smaller (Nat.le_of_lt_succ earlier))
        · exact previous size (Nat.le_of_lt_succ earlier)
  exact through size size (Nat.le_refl size)

/-- Every positive embedded original word has an actual accepted ear away from both endpoints of any edge.

The original winding-four reference fixes the orientation. Strong
induction uses retained clipping words or two smaller original orbit arcs,
protecting each child's new closing edge. Every lifted candidate returns
the actual accepted payload from the same original preparation; neither a
fresh ear certificate nor a replacement search is supplied by the caller.
-/
public theorem exists_selected_away_from_edge {size : Nat}
    {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) (size + 1)} (prepared : Prepared coordinates vertices)
    (atLeastThree : 3 ≤ size + 1)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ size)
      (fun index => coordinates (vertices index)))
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (size + 1)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ size)
        (fun index => coordinates (vertices index)) edge time ≠ reference)
    (known : ((Stokes.VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (edge : Fin (size + 1)) :
    ∃ selected : Selected prepared,
      selected.1 ≠ edge ∧ selected.1 ≠ Successor.cyclicSuccessor (Nat.zero_lt_succ size) edge :=
  selectionAway coordinates size vertices prepared atLeastThree embedded reference referenceOff known edge

end Purelib.Geometry.Rational.Polygon.Ear.Filling.Prepared
