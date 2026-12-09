module

public import Purelib.Geometry.Rational.Polygon.Ear.Filling
public import Purelib.Topology.Mesh.CornerWalks
import Purelib.Geometry.Rational.Polygon.Ear.Winding.Exterior
import Purelib.Geometry.Rational.Polygon.Ear.Winding.Orientation
import Purelib.Geometry.Rational.Polygon.Ear.Winding
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Fin.Remove
import Purelib.Data.Fin.Remove.Cyclic
import Purelib.Data.Vector.Remove
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Topology.Polygon.Stokes.VertexWord
public import Purelib.Polynomial.Dense.Gaussian.Path.Segment
public import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Tactic.Ring

/-! # Original vertex contacts in retained positive filling traces -/

public section

namespace Purelib.Geometry.Rational.Polygon.Ear.Filling.Trace

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon.Stokes
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear

variable {vertexCount : Nat}

/-- An indexed corner belongs to the same closed coordinate triangle. -/
private theorem contains_of_vertex (coordinates : Fin vertexCount → Canonical)
    (face : OrientedTriangle vertexCount) (vertex : Fin vertexCount)
    (member : CornerWalks.OrientedTriangle.ContainsVertex face vertex) :
    Triangle.Contains (coordinates face.first) (coordinates face.second) (coordinates face.third)
      (coordinates vertex) := by
  rcases member with first | second | third
  · exact Eq.mp (congrArg (fun value => Triangle.Contains (coordinates face.first)
      (coordinates face.second) (coordinates face.third) (coordinates value)) first.symm)
      (Triangle.contains_first _ _ _)
  · exact Eq.mp (congrArg (fun value => Triangle.Contains (coordinates face.first)
      (coordinates face.second) (coordinates face.third) (coordinates value)) second.symm)
      (Triangle.contains_second _ _ _)
  · exact Eq.mp (congrArg (fun value => Triangle.Contains (coordinates face.first)
      (coordinates face.second) (coordinates face.third) (coordinates value)) third.symm)
      (Triangle.contains_third _ _ _)

/-- Exact original-vertex contact statement for one retained successful mesh.

The embedded active word and its positive reference remain parameters of
this proposition. Naming the complete statement keeps dependent trace
elaboration from expanding the winding and face signatures repeatedly.
-/
private def VertexContact {budget : Nat} (coordinates : Fin vertexCount → Canonical)
    (vertices : Vec (Fin vertexCount) (budget + 3)) (filled : Certificate coordinates vertices) : Prop :=
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (budget + 2))
      (fun index => coordinates (vertices index))) →
    (reference : Canonical) →
    (referenceOff : ∀ (edge : Fin (budget + 3)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (budget + 2))
        (fun index => coordinates (vertices index)) edge time ≠ reference) →
    (known : ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4) →
    (face : Fin (budget + 1)) → (position : Fin (budget + 3)) →
    Triangle.Contains (coordinates (filled.val.faces face).first)
      (coordinates (filled.val.faces face).second) (coordinates (filled.val.faces face).third)
      (coordinates (vertices position)) →
    CornerWalks.OrientedTriangle.ContainsVertex (filled.val.faces face) (vertices position)

/-- A successful original trace permits active vertices only at actual indexed face corners.

The new face excludes every unprotected occurrence by its retained ear
certificate. Surviving faces use their original child trace and compressed
positions; the deleted occurrence is excluded from every closed child face.
-/
private theorem vertex_of_face_contains {coordinates : Fin vertexCount → Canonical} :
    {budget : Nat} → {vertices : Vec (Fin vertexCount) (budget + 3)} →
    {filled : Certificate coordinates vertices} →
    (trace : Trace coordinates vertices (some filled)) →
    VertexContact coordinates vertices filled
  | _, vertices, _, .terminal _ _ _ _ _ readback => by
      intro _embedded _reference _referenceOff _known face position _member
      have positions : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide
      have corner : CornerWalks.OrientedTriangle.ContainsVertex
          (⟨vertices 0, vertices 1, vertices 2⟩ : OrientedTriangle vertexCount) (vertices position) := by
        rcases positions position with first | second | third
        · exact .inl (congrArg (fun index => vertices index) first)
        · exact .inr (.inl (congrArg (fun index => vertices index) second))
        · exact .inr (.inr (congrArg (fun index => vertices index) third))
      exact Eq.mpr (congrArg (fun triangle =>
        CornerWalks.OrientedTriangle.ContainsVertex triangle (vertices position)) (readback.1 face)) corner
  | budget + 1, _, _, .reinsert _ step childFilled child _ readback => by
      intro embedded reference referenceOff known face position member
      revert member
      refine Fin.cases ?_ (fun index => ?_) face
      · intro member
        let positive := Nat.zero_lt_succ (budget + 3)
        let previous := Predecessor.cyclicPredecessor positive step.selected.1
        let next := Successor.cyclicSuccessor positive step.selected.1
        let triangle := step.selected.2.val.corner.triangle
        have faceRead := readback.1.trans (congrArg
          (fun edge : OrientedEdge vertexCount =>
            (⟨edge.finish, edge.start, step.vertices step.selected.1⟩ : OrientedTriangle vertexCount))
          (VertexWord.eraseSplit_edge step.vertices step.selected.1 positive))
        by_cases atCorner : IsCorner step.selected.1 position
        · have corner : CornerWalks.OrientedTriangle.ContainsVertex
              (⟨step.vertices next, step.vertices previous, step.vertices step.selected.1⟩ :
                OrientedTriangle vertexCount) (step.vertices position) := by
            rcases atCorner with first | second | third
            · exact .inr (.inl (congrArg (fun index => step.vertices index) first))
            · exact .inr (.inr (congrArg (fun index => step.vertices index) second))
            · exact .inl (congrArg (fun index => step.vertices index) third)
          exact Eq.mpr (congrArg (fun triangle => CornerWalks.OrientedTriangle.ContainsVertex
            triangle (step.vertices position)) faceRead) corner
        · have rotatedMember := Eq.mp (congrArg (fun triangle : OrientedTriangle vertexCount =>
            Triangle.Contains (coordinates triangle.first) (coordinates triangle.second)
              (coordinates triangle.third) (coordinates (step.vertices position))) faceRead) member
          change Triangle.Contains (coordinates (step.vertices next)) (coordinates (step.vertices previous))
            (coordinates (step.vertices step.selected.1)) (coordinates (step.vertices position)) at rotatedMember
          rewrite [←step.selected.2.val.corner.third_eq, ←step.selected.2.val.corner.first_eq,
            ←step.selected.2.val.corner.second_eq] at rotatedMember
          have orientation : 0 < Triangle.determinant triangle.first triangle.second triangle.third :=
            step.selected.2.val.positive.trans_eq step.selected.2.val.corner.area_eq
          have rotatedPositive := orientation.trans_eq (Triangle.determinant_rotate _ _ _).symm
          have readings := Triangle.determinants_nonnegative triangle.third triangle.first triangle.second
            (coordinates (step.vertices position)) rotatedPositive.1 rotatedMember
          have earMember := Triangle.contains_of_determinants_nonnegative triangle.first triangle.second
            triangle.third (coordinates (step.vertices position)) orientation
            readings.2.1 readings.2.2 readings.1
          exact (step.selected.2.val.excludes position atCorner earMember).elim
      · intro member
        have childMember := Eq.mp (congrArg (fun triangle : OrientedTriangle vertexCount =>
          Triangle.Contains (coordinates triangle.first) (coordinates triangle.second)
            (coordinates triangle.third) (coordinates (step.vertices position))) (readback.2.1 index)) member
        by_cases removed : position = step.selected.1
        · let triangle := step.selected.2.val.corner.triangle
          have orientation : 0 < Triangle.determinant triangle.first triangle.second triangle.third :=
            step.selected.2.val.positive.trans_eq step.selected.2.val.corner.area_eq
          have sides : 0 ≤ Triangle.determinant triangle.first triangle.second triangle.second ∧
              0 ≤ Triangle.determinant triangle.second triangle.third triangle.second ∧
                0 < Triangle.determinant triangle.third triangle.first triangle.second := by
            refine ⟨?_, ?_, orientation.trans_eq (Triangle.determinant_rotate _ _ _).symm⟩
            · have zero : Triangle.determinant triangle.first triangle.second triangle.second = 0 := by
                unfold Triangle.determinant
                ring1
              exact (Fraction.Order.Basic.le_refl 0).trans_eq zero.symm
            · have zero : Triangle.determinant triangle.second triangle.third triangle.second = 0 := by
                unfold Triangle.determinant
                ring1
              exact (Fraction.Order.Basic.le_refl 0).trans_eq zero.symm
          have pointRead : coordinates (step.vertices position) = triangle.second :=
            (congrArg (fun index => coordinates (step.vertices index)) removed).trans
              step.selected.2.val.corner.second_eq.symm
          have memberAtCorner := Eq.mp (congrArg (fun point =>
            Triangle.Contains (coordinates (childFilled.val.faces index).first)
              (coordinates (childFilled.val.faces index).second)
              (coordinates (childFilled.val.faces index).third) point) pointRead) childMember
          exact (step.reduced_face_excludes_ear embedded reference referenceOff known childFilled
            triangle.second sides index memberAtCorner).elim
        · let childPosition := Data.Fin.Remove.removeFinIndex step.selected.1 position removed
          have childRead : step.reduced childPosition = step.vertices position :=
            (congrArg (fun word : Vec (Fin vertexCount) (budget + 3) => word childPosition)
              step.reduced_eq).trans (Data.Vector.Remove.erase_original step.vertices step.selected.1 position removed)
          have memberAtChild := Eq.mpr (congrArg (fun label =>
            Triangle.Contains (coordinates (childFilled.val.faces index).first)
              (coordinates (childFilled.val.faces index).second)
              (coordinates (childFilled.val.faces index).third) (coordinates label)) childRead) childMember
          obtain ⟨childReference, childOff, childKnown⟩ :=
            step.reduced_positive embedded reference referenceOff known
          have childCorner := vertex_of_face_contains child (step.reduced_embedded embedded)
            childReference childOff childKnown index childPosition memberAtChild
          have originalCorner := Eq.mp (congrArg (fun label =>
            CornerWalks.OrientedTriangle.ContainsVertex (childFilled.val.faces index) label) childRead) childCorner
          exact Eq.mpr (congrArg (fun triangle => CornerWalks.OrientedTriangle.ContainsVertex
            triangle (step.vertices position)) (readback.2.1 index)) originalCorner
termination_by structural budget _ _ _ => budget

/-- An original active vertex belongs to a retained filled face exactly when it is an indexed corner of that face.

The same successful trace supplies the original face readbacks throughout
clipping. Embeddedness and a positive winding reference exclude the removed
vertex from every child face, while all surviving vertex positions retain
their original labels. No additional face-support certificate is supplied.
-/
theorem vertex_in_face_iff {coordinates : Fin vertexCount → Canonical} {budget : Nat}
    {vertices : Vec (Fin vertexCount) (budget + 3)} {filled : Certificate coordinates vertices}
    (trace : Trace coordinates vertices (some filled))
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (budget + 2))
      (fun index => coordinates (vertices index)))
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (budget + 3)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (budget + 2))
        (fun index => coordinates (vertices index)) edge time ≠ reference)
    (known : ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (face : Fin (budget + 1)) (position : Fin (budget + 3)) :
    Triangle.Contains (coordinates (filled.val.faces face).first)
      (coordinates (filled.val.faces face).second) (coordinates (filled.val.faces face).third)
      (coordinates (vertices position)) ↔
    CornerWalks.OrientedTriangle.ContainsVertex (filled.val.faces face) (vertices position) :=
  ⟨vertex_of_face_contains trace embedded reference referenceOff known face position,
    contains_of_vertex coordinates (filled.val.faces face) (vertices position)⟩

end Purelib.Geometry.Rational.Polygon.Ear.Filling.Trace

namespace Purelib.Geometry.Rational.Polygon.Ear.Filling.Clip

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Fin
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Polygon.Stokes
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear

variable {vertexCount remaining : Nat}

/-- A reduced-word ear away from both replacement-chord endpoints gives an actual accepted parent row.

The original deletion cache restores the child tip and its unchanged
neighbors. The same retained corner triangle and area exclude every
surviving original occurrence. Child winding zero at the removed original
tip excludes that last occurrence, and the original parent preparation
then supplies its own accepted payload without another search.
-/
theorem selected_of_reduced {coordinates : Fin vertexCount → Canonical}
    (step : Clip coordinates remaining)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 3))
      (fun index => coordinates (step.vertices index)))
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (remaining + 4)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (remaining + 3))
        (fun index => coordinates (step.vertices index)) edge time ≠ reference)
    (known : ((VertexWord.boundary step.vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    {position : Fin (remaining + 3)} (candidate : Candidate coordinates step.reduced position)
    (notPrevious : Remove.restoreFinIndex step.selected.1 position ≠
      Predecessor.cyclicPredecessor (Nat.zero_lt_succ (remaining + 3)) step.selected.1)
    (notNext : Remove.restoreFinIndex step.selected.1 position ≠
      Successor.cyclicSuccessor (Nat.zero_lt_succ (remaining + 3)) step.selected.1) :
    ∃ selected : Selected step.prepared,
      selected.1 = Remove.restoreFinIndex step.selected.1 position := by
  let parentPositive := Nat.zero_lt_succ (remaining + 3)
  let childPositive := Nat.zero_lt_succ (remaining + 2)
  let restore := Remove.restoreFinIndex step.selected.1
  have childRead (index : Fin (remaining + 3)) :
      coordinates (step.reduced index) = coordinates (step.vertices (restore index)) :=
    congrArg coordinates ((congrArg (fun word : Vec (Fin vertexCount) (remaining + 3) =>
      word index) step.reduced_eq).trans
        (Data.Vector.Remove.erase_apply step.vertices step.selected.1 index))
  have nextSurvives :
      Successor.cyclicSuccessor parentPositive (restore position) ≠ step.selected.1 := by
    intro same
    have back := congrArg (Predecessor.cyclicPredecessor parentPositive) same
    rewrite [Successor.predecessor_successor] at back
    exact notPrevious back
  have nextRestore : restore (Successor.cyclicSuccessor childPositive position) =
      Successor.cyclicSuccessor parentPositive (restore position) :=
    (Remove.restoreFinIndex_cyclicSuccessor childPositive step.selected.1 position).trans
      (ite_eq_right nextSurvives)
  have previousRestore : restore (Predecessor.cyclicPredecessor childPositive position) =
      Predecessor.cyclicPredecessor parentPositive (restore position) := by
    have next := Remove.restoreFinIndex_cyclicSuccessor childPositive step.selected.1
      (Predecessor.cyclicPredecessor childPositive position)
    rewrite [Successor.successor_predecessor] at next
    by_cases skipped : Successor.cyclicSuccessor parentPositive
        (restore (Predecessor.cyclicPredecessor childPositive position)) = step.selected.1
    · exact (notNext (next.trans (ite_eq_left skipped))).elim
    · have back := congrArg (Predecessor.cyclicPredecessor parentPositive)
        (next.trans (ite_eq_right skipped))
      rewrite [Successor.predecessor_successor] at back
      exact back.symm
  have firstRead : candidate.corner.triangle.first = coordinates (step.vertices
      (Predecessor.cyclicPredecessor parentPositive (restore position))) :=
    candidate.corner.first_eq.trans ((childRead _).trans
      (congrArg (fun index => coordinates (step.vertices index)) previousRestore))
  have secondRead : candidate.corner.triangle.second =
      coordinates (step.vertices (restore position)) :=
    candidate.corner.second_eq.trans (childRead position)
  have thirdRead : candidate.corner.triangle.third = coordinates (step.vertices
      (Successor.cyclicSuccessor parentPositive (restore position))) :=
    candidate.corner.third_eq.trans ((childRead _).trans
      (congrArg (fun index => coordinates (step.vertices index)) nextRestore))
  let corner := candidate.corner.reindex step.vertices (restore position)
    firstRead secondRead thirdRead
  have triangleRead : corner.triangle = candidate.corner.triangle :=
    candidate.corner.reindex_triangle step.vertices (restore position) firstRead secondRead thirdRead
  have positive : 0 < corner.area := candidate.positive.trans_eq
    (candidate.corner.reindex_area step.vertices (restore position)
      firstRead secondRead thirdRead).symm
  obtain ⟨childReference, childOff, childKnown⟩ :=
    step.reduced_positive embedded reference referenceOff known
  let prepared := step.cornerClearance embedded
  have removedOff (edge : Fin (remaining + 3)) (time : Fraction.Rational)
      (unit : 0 ≤ time ∧ time ≤ 1) :
      Boundary.point childPositive (fun index => coordinates (step.reduced index)) edge time ≠
        step.selected.2.val.corner.triangle.second := by
    intro same
    have lower := prepared.property.2 edge time unit rfl
    rewrite [same, Basic.sub_self, Norm.Basic.normSq_zero] at lower
    exact prepared.property.1.2 lower
  have removedZero := step.reduced_winding_at_corner_eq_zero embedded reference referenceOff known
  have atLeastThree : 3 ≤ remaining + 3 := Nat.add_le_add_right (Nat.zero_le remaining) 3
  have removedOutside := candidate.not_contains_of_winding_zero atLeastThree
    (step.reduced_embedded embedded) childReference childOff childKnown
    step.selected.2.val.corner.triangle.second removedOff removedZero
  apply step.prepared.selected_of_empty_corner (restore position) corner positive
  intro index notCorner member
  rewrite [triangleRead] at member
  by_cases removed : index = step.selected.1
  · have pointRead : coordinates (step.vertices index) =
        step.selected.2.val.corner.triangle.second :=
      (congrArg (fun index => coordinates (step.vertices index)) removed).trans
        step.selected.2.val.corner.second_eq.symm
    exact removedOutside (Eq.mp (congrArg (fun point =>
      Triangle.Contains candidate.corner.triangle.first candidate.corner.triangle.second
        candidate.corner.triangle.third point) pointRead) member)
  · let childIndex := Remove.removeFinIndex step.selected.1 index removed
    have restored : restore childIndex = index :=
      Remove.restoreFinIndex_removeFinIndex step.selected.1 index removed
    have childDifferent : ¬IsCorner position childIndex := by
      intro atCorner
      apply notCorner
      rcases atCorner with previous | same | next
      · exact .inl (restored.symm.trans ((congrArg restore previous).trans previousRestore))
      · exact .inr (.inl (restored.symm.trans (congrArg restore same)))
      · exact .inr (.inr (restored.symm.trans ((congrArg restore next).trans nextRestore)))
    have coordinateRead : coordinates (step.reduced childIndex) =
        coordinates (step.vertices index) :=
      (childRead childIndex).trans (congrArg (fun index => coordinates (step.vertices index)) restored)
    exact candidate.excludes childIndex childDifferent (Eq.mpr (congrArg (fun point =>
      Triangle.Contains candidate.corner.triangle.first candidate.corner.triangle.second
        candidate.corner.triangle.third point) coordinateRead) member)

end Purelib.Geometry.Rational.Polygon.Ear.Filling.Clip
