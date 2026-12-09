module

public import Purelib.Geometry.Rational.Polygon.Ear.Diagonal
import Purelib.Topology.Polygon.Stokes.VertexWord
public import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
public import Purelib.Polynomial.Dense.Gaussian.Path.Segment
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Polygon.Boundary.Separation
import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Polynomial.Winding.Polygon.Coordinate.Ray.Word
import Purelib.Polynomial.Winding.Polygon.Coordinate.Offsets
import Purelib.Polynomial.Winding.Polygon.Coordinate.Arcs
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Tactic.Ring

/-! # Positive winding on an original maximal-blocker diagonal -/

public section

namespace Purelib.Geometry.Rational.Polygon.Ear.Corner

open Purelib.Data renaming Vector → Vec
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

variable {vertexCount size : Nat}

/-- A maximal original blocker has an open diagonal point with the parent's positive winding.

The blocker's strict incident readings supply a common forward direction
at the same original corner. One retained parent bank changes only that
entry, so a paid left offset lies on the original corner-to-blocker
segment. Parent side and width laws give winding four, while the maximal
blocker law excludes every original closed edge at that same point.
-/
theorem maximal_blocker_positive_point {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) (size + 1)} {position : Fin (size + 1)}
    (corner : Corner coordinates vertices position) (positive : 0 < corner.area)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ size)
      (fun index => coordinates (vertices index)))
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (size + 1)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ size)
        (fun index => coordinates (vertices index)) edge time ≠ reference)
    (known : ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (selected : Fin (size + 1)) (blocked : VertexFailure corner selected)
    (maximal : ∀ index, VertexFailure corner index →
      Triangle.determinant corner.triangle.third corner.triangle.first
          (coordinates (vertices index)) ≤
        Triangle.determinant corner.triangle.third corner.triangle.first
          (coordinates (vertices selected))) :
    ∃ time : Fraction.Rational, (0 < time ∧ time < 1) ∧
      (∀ (edge : Fin (size + 1)) (edgeTime : Fraction.Rational),
        (0 ≤ edgeTime ∧ edgeTime ≤ 1) →
          Boundary.point (Nat.zero_lt_succ size)
              (fun index => coordinates (vertices index)) edge edgeTime ≠
            line corner.triangle.second
              (coordinates (vertices selected) - corner.triangle.second) time) ∧
      ((VertexWord.boundary vertices).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate
          (line corner.triangle.second
            (coordinates (vertices selected) - corner.triangle.second) time))
          (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4 := by
  let cyclePositive := Nat.zero_lt_succ size
  let readings := fun index : Fin (size + 1) => coordinates (vertices index)
  let target := coordinates (vertices selected)
  let displacement := target - corner.triangle.second
  let direction : Canonical := ⟨displacement.im, -displacement.re⟩
  have strict := corner.blocker_strict_sides positive embedded selected blocked
  let chosen : Segment.ForwardDirection
      (readings (Predecessor.cyclicPredecessor cyclePositive position)) (readings position)
      (readings (Successor.cyclicSuccessor cyclePositive position)) :=
    ⟨direction, by
      constructor
      · have reading :
            (readings position -
                readings (Predecessor.cyclicPredecessor cyclePositive position)).re * direction.re +
              (readings position -
                readings (Predecessor.cyclicPredecessor cyclePositive position)).im * direction.im =
            Triangle.determinant corner.triangle.first corner.triangle.second target := by
          change (coordinates (vertices position) -
              coordinates (vertices (Predecessor.cyclicPredecessor cyclePositive position))).re *
                direction.re +
            (coordinates (vertices position) -
              coordinates (vertices (Predecessor.cyclicPredecessor cyclePositive position))).im *
                direction.im = _
          rewrite [← corner.first_eq, ← corner.second_eq]
          simp only [direction, displacement, Basic.sub_re, Basic.sub_im, Triangle.determinant]
          ring1
        exact strict.1.trans_eq reading.symm
      · have reading :
            (readings (Successor.cyclicSuccessor cyclePositive position) - readings position).re *
                direction.re +
              (readings (Successor.cyclicSuccessor cyclePositive position) - readings position).im *
                direction.im =
            Triangle.determinant corner.triangle.second corner.triangle.third target := by
          change (coordinates (vertices (Successor.cyclicSuccessor cyclePositive position)) -
              coordinates (vertices position)).re * direction.re +
            (coordinates (vertices (Successor.cyclicSuccessor cyclePositive position)) -
              coordinates (vertices position)).im * direction.im = _
          rewrite [← corner.second_eq, ← corner.third_eq]
          simp only [direction, displacement, Basic.sub_re, Basic.sub_im, Triangle.determinant]
          ring1
        exact strict.2.1.trans_eq reading.symm⟩
  let bank := embedded.cornerDirections
  let directions : (vertex : Fin (size + 1)) → Segment.ForwardDirection
      (readings (Predecessor.cyclicPredecessor cyclePositive vertex)) (readings vertex)
      (readings (Successor.cyclicSuccessor cyclePositive vertex)) := fun vertex =>
    if same : vertex = position then same.symm ▸ chosen else bank.get vertex
  have selectedDirection : (directions position).val = direction := by
    unfold directions
    rewrite [dite_eq_left rfl]
    rfl
  obtain ⟨allowance, allowancePositive, separated⟩ := embedded.exists_nonneighbor_bound
  let width := Collar.widthRequest cyclePositive readings
    (fun index => (directions index).val) allowance
  let time := min width (1 / 2)
  have widthPositive : 0 < width := Collar.widthRequest_positive cyclePositive readings
    (fun index => (directions index).val) allowancePositive (Boundary.directions_forward directions)
  have timePositive : 0 < time := Basic.lt_min widthPositive (by decide)
  have interior : 0 < time ∧ time < 1 :=
    ⟨timePositive, (Basic.min_le_right width (1 / 2)).trans_lt (by decide)⟩
  have paired := Coordinate.vertexWordSum_positive_side_pair vertices coordinates embedded
    directions
    allowance allowancePositive separated reference referenceOff known position
  have compared := Coordinate.vertexWordSum_offset_widths_eq vertices coordinates directions
    allowance allowancePositive separated widthPositive timePositive (Basic.le_refl _)
    (Basic.min_le_left _ _) position
  let total (query : Canonical) : Int := ((VertexWord.boundary vertices).map fun edge =>
    (Path.Segment.segment (Translated.translatedCoordinate query)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum
  have four : total (Collar.point (readings position) (-(directions position).val) time) = 4 :=
    compared.2.trans paired.2
  have pointRead : Collar.point (readings position) (-(directions position).val) time =
      line corner.triangle.second (target - corner.triangle.second) time := by
    rewrite [selectedDirection]
    change Collar.point (coordinates (vertices position)) (-direction) time = _
    rewrite [← corner.second_eq, Collar.point_read]
    apply Basic.ext <;>
      simp only [direction, displacement, line, Basic.add_re, Basic.add_im,
        Basic.sub_re, Basic.sub_im,
        Basic.mul_re, Basic.mul_im, Basic.neg_re, Basic.neg_im,
        Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1
  refine ⟨time, interior, ?_, (congrArg total pointRead).symm.trans four⟩
  intro edge edgeTime unit
  exact corner.maximal_blocker_diagonal_no_interior_meeting positive embedded selected blocked
    maximal edge unit interior

/-- An actual original corner obstruction supplies two smaller positive embedded boundary arcs.

The supplied original orbit is retained while an attained maximal blocker
selects its cut. Both arcs keep their original labels, strict count bounds
and embeddings. One positive parent diagonal point then fixes both child
orientations and supplies their own off-boundary winding-four references;
no child query, direction bank or separation floor is supplied.
-/
theorem exists_positive_arcs {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) (size + 1)} {position : Fin (size + 1)}
    (corner : Corner coordinates vertices position) (positive : 0 < corner.area)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ size)
      (fun index => coordinates (vertices index)))
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (size + 1)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ size)
        (fun index => coordinates (vertices index)) edge time ≠ reference)
    (known : ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (source : Fin (size + 1)) (failure : VertexFailure corner source)
    (orbit : (Successor.bijection (Nat.zero_lt_succ size)).Orbit position) :
    ∃ cut : Fin orbit.labels.length, ∃ _ : VertexFailure corner (orbit.get cut),
      let toWord := VertexWord.arcTo (Nat.zero_lt_succ size) vertices orbit cut
      let fromWord := VertexWord.arcFrom (Nat.zero_lt_succ size) vertices orbit cut
      (∀ index, VertexFailure corner index →
        Triangle.determinant corner.triangle.third corner.triangle.first
            (coordinates (vertices index)) ≤
          Triangle.determinant corner.triangle.third corner.triangle.first
            (coordinates (vertices (orbit.get cut)))) ∧
        (3 ≤ cut.val + 1 ∧ 3 ≤ orbit.labels.length - cut.val + 1 ∧
          cut.val + 1 < size + 1 ∧ orbit.labels.length - cut.val + 1 < size + 1) ∧
        Boundary.Embedded (Nat.zero_lt_succ cut.val)
          (fun index => coordinates (toWord index)) ∧
        Boundary.Embedded (Nat.zero_lt_succ (orbit.labels.length - cut.val))
          (fun index => coordinates (fromWord index)) ∧
        (∃ query : Canonical,
          (∀ (edge : Fin (cut.val + 1)) (time : Fraction.Rational),
            (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ cut.val)
              (fun index => coordinates (toWord index)) edge time ≠ query) ∧
          ((VertexWord.boundary toWord).map fun edge =>
            (Path.Segment.segment (Translated.translatedCoordinate query)
              (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4) ∧
        (∃ query : Canonical,
          (∀ (edge : Fin (orbit.labels.length - cut.val + 1)) (time : Fraction.Rational),
            (0 ≤ time ∧ time ≤ 1) →
              Boundary.point (Nat.zero_lt_succ (orbit.labels.length - cut.val))
                (fun index => coordinates (fromWord index)) edge time ≠ query) ∧
          ((VertexWord.boundary fromWord).map fun edge =>
            (Path.Segment.segment (Translated.translatedCoordinate query)
              (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4) := by
  obtain ⟨cut, blocked, maximal, counts, toEmbedded, fromEmbedded⟩ :=
    corner.exists_maximal_blocker_arcs positive embedded source failure orbit
  obtain ⟨time, interior, _off, four⟩ := corner.maximal_blocker_positive_point positive
    embedded reference referenceOff known (orbit.get cut) blocked maximal
  have apart : ∀ (edge : Fin (size + 1)) (edgeTime chordTime : Fraction.Rational),
      (0 ≤ edgeTime ∧ edgeTime ≤ 1) → (0 < chordTime ∧ chordTime < 1) →
        Boundary.point (Nat.zero_lt_succ size) (fun index => coordinates (vertices index))
            edge edgeTime ≠
          line (coordinates (vertices position))
            (coordinates (vertices (orbit.get cut)) -
              coordinates (vertices position)) chordTime := by
    intro edge edgeTime chordTime edgeUnit chordInterior
    have direct := corner.maximal_blocker_diagonal_no_interior_meeting positive embedded
      (orbit.get cut) blocked maximal edge edgeUnit chordInterior
    rewrite [corner.second_eq] at direct
    exact direct
  let total (query : Canonical) : Int := ((VertexWord.boundary vertices).map fun edge =>
    (Path.Segment.segment (Translated.translatedCoordinate query)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum
  have pointRead :
      line corner.triangle.second
          (coordinates (vertices (orbit.get cut)) - corner.triangle.second) time =
        line (coordinates (vertices position))
          (coordinates (vertices (orbit.get cut)) - coordinates (vertices position)) time := by
    rewrite [corner.second_eq]
    rfl
  have originalFour : total (line (coordinates (vertices position))
      (coordinates (vertices (orbit.get cut)) - coordinates (vertices position)) time) = 4 :=
    (congrArg total pointRead).symm.trans four
  have childReferences := Coordinate.vertexWordSum_arcs_positive vertices coordinates embedded
    orbit cut apart time interior originalFour
  exact ⟨cut, blocked, maximal, counts, toEmbedded, fromEmbedded,
    childReferences.1, childReferences.2⟩

end Purelib.Geometry.Rational.Polygon.Ear.Corner
