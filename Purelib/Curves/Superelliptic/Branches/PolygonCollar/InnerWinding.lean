module

import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Queries.BoundaryWord
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Queries
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Basic
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerContact
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.Polygon
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Polynomial.Winding.Polygon.Coordinate.Offsets.Local
import Purelib.Polynomial.Winding.Polygon.Coordinate.Triangle
import Purelib.Polynomial.Winding.Polygon.Erase
import Purelib.Topology.Mesh.IndexedQuadrilaterals
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Topology.Polygon.Stokes.VertexWord.Cyclic
import Purelib.Tactic.Ring

/-!
# Original inner-word winding throughout retained collar faces

Each original second collar face has its retained forward inner side.
The same inner word reads its reverse. A strict face point near that
side's midpoint therefore has the original right-side winding zero,
using its retained embedded-word clearance and common query preparation.
Triangle transport and the paired diagonal then give winding zero at
every original collar-face point off that same retained inner word.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Fin.Product
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.InnerQueries

open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Rational.Polygon
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Winding.Polygon

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start} {path : ParameterPath overlaps requested}

/-- Every original second collar face has a strict point where its same retained inner word has winding zero.

The original reversed word occurrence supplies one midpoint clearance.
A strict nearby point stays inside that same second face and lies on the
right of the reversed inner edge. The common-width local comparison and
the prepared original right-side value identify its winding without
another word, direction bank or geometric certificate.
-/
theorem exists_second_face_zero (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (inner : InnerCap overlaps)
    (outside : OutsideInnerCap polygon collar inner) (winding : InnerWordWinding polygon collar)
    (index : Fin polygon.joinedReadings.length) :
    ∃ query : Canonical,
      (let triangle := collar.mesh.faces (Code.encode index (1 : Fin 2));
        0 < Triangle.determinant (vertex polygon collar triangle.first)
          (vertex polygon collar triangle.second) query ∧
          0 < Triangle.determinant (vertex polygon collar triangle.second)
            (vertex polygon collar triangle.third) query ∧
            0 < Triangle.determinant (vertex polygon collar triangle.third)
              (vertex polygon collar triangle.first) query) ∧
      ((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate query)
          (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum = 0 := by
  let values := prepared.word polygon collar clearance
  let bank := prepared.directions polygon collar clearance
  let positive := Nat.zero_lt_succ (collar.count - 3 + 2)
  let coordinates := fun position : Fin (collar.count - 3 + 3) => collar.inner (values position)
  let triangle := collar.mesh.faces (Code.encode index (1 : Fin 2))
  obtain ⟨selected, selectedSource, selectedTarget⟩ := reversed_edge_occurs polygon collar clearance prepared index
  have faceRead : triangle =
      ⟨IndexedQuadrilaterals.outerIndex (Successor.cyclicSuccessor polygon.joinedReadings_pos index),
        IndexedQuadrilaterals.innerIndex index,
        IndexedQuadrilaterals.innerIndex (Successor.cyclicSuccessor polygon.joinedReadings_pos index)⟩ :=
    (collar.faces_eq _).trans (IndexedQuadrilaterals.cyclicFace_encode polygon.joinedReadings_pos index 1)
  have secondRead : vertex polygon collar triangle.second = collar.inner index :=
    (congrArg (fun face => vertex polygon collar face.second) faceRead).trans (vertex_inner polygon collar index)
  have thirdRead : vertex polygon collar triangle.third =
      collar.inner (Successor.cyclicSuccessor polygon.joinedReadings_pos index) :=
    (congrArg (fun face => vertex polygon collar face.third) faceRead).trans (vertex_inner polygon collar _)
  have sourceRead : coordinates selected = vertex polygon collar triangle.third :=
    (congrArg (fun label => collar.inner label) selectedSource).trans thirdRead.symm
  have targetRead : coordinates (Successor.cyclicSuccessor positive selected) =
      vertex polygon collar triangle.second :=
    (congrArg (fun label => collar.inner label) selectedTarget).trans secondRead.symm
  have halfInterior : (0 : Fraction.Rational) < 1 / 2 ∧ (1 / 2 : Fraction.Rational) < 1 := by
    constructor <;> decide
  have halfUnit : (0 : Fraction.Rational) ≤ 1 / 2 ∧ (1 / 2 : Fraction.Rational) ≤ 1 :=
    ⟨halfInterior.1.1, halfInterior.2.1⟩
  let edgePrepared := (prepared.embedded polygon collar clearance).edgeClearance selected (1 / 2) halfInterior
  let center := Boundary.point positive coordinates selected (1 / 2)
  have centerRead : center = line (vertex polygon collar triangle.second)
      (vertex polygon collar triangle.third - vertex polygon collar triangle.second) (1 / 2) := by
    change line (coordinates selected)
      (coordinates (Successor.cyclicSuccessor positive selected) - coordinates selected) (1 / 2) = _
    rewrite [sourceRead, targetRead]
    have reverse := Segment.line_reverse (vertex polygon collar triangle.second)
      (vertex polygon collar triangle.third) (1 / 2)
    have complement : (1 : Fraction.Rational) - 1 / 2 = 1 / 2 := by decide
    rewrite [complement] at reverse
    exact reverse
  have centerMember : Triangle.Contains (vertex polygon collar triangle.first)
      (vertex polygon collar triangle.second) (vertex polygon collar triangle.third) center :=
    Eq.mpr (congrArg (Triangle.Contains (vertex polygon collar triangle.first)
      (vertex polygon collar triangle.second) (vertex polygon collar triangle.third)) centerRead)
      (Triangle.contains_middleSide _ _ _ halfUnit)
  have orientation : 0 < Triangle.determinant (vertex polygon collar triangle.first)
      (vertex polygon collar triangle.second) (vertex polygon collar triangle.third) :=
    collar.faceArea_positive polygon _
  obtain ⟨query, close, firstPositive, middlePositive, lastPositive⟩ := Triangle.exists_strict_point_near
    (vertex polygon collar triangle.first) (vertex polygon collar triangle.second)
    (vertex polygon collar triangle.third) center orientation centerMember edgePrepared.property.1
  have selectedNegative : Triangle.determinant (coordinates selected)
      (coordinates (Successor.cyclicSuccessor positive selected)) query < 0 := by
    have reading : Triangle.determinant (coordinates selected)
        (coordinates (Successor.cyclicSuccessor positive selected)) query =
        -Triangle.determinant (vertex polygon collar triangle.second)
          (vertex polygon collar triangle.third) query := by
      rewrite [sourceRead, targetRead]
      unfold Triangle.determinant
      ring1
    apply reading.trans_lt
    simpa only [neg_zero] using Arithmetic.neg_lt_neg_direct middlePositive
  let total (point : Canonical) : Int :=
    ((Stokes.VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate point)
        (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum
  let cyclicTotal (point : Canonical) : Int :=
    (List.ofFn fun edge : Fin (collar.count - 3 + 3) =>
      (Path.Segment.segment (Translated.translatedCoordinate point) (coordinates edge)
        (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum
  have sumRead (point : Canonical) : total point = cyclicTotal point :=
    Basic.edgeSum_eq_cyclicSum (Translated.translatedCoordinate point) (fun label => collar.inner label)
      positive values
  let request := Rational.Polygon.Collar.widthRequest positive coordinates
    (fun position => (bank.get position).val) clearance.val
  let rightQuery := Rational.Polygon.Collar.point (coordinates selected) (bank.get selected).val request
  have localComparison := Coordinate.cyclicSum_eq_offset_sides_of_nearby positive coordinates
    (fun position => bank.get position) clearance.val clearance.property.1
    (prepared.nonneighbor_bound polygon collar clearance) selected (1 / 2) halfUnit edgePrepared query close
  have queryRead : cyclicTotal query = cyclicTotal rightQuery := localComparison.1 selectedNegative
  have rightRead : prepared.right polygon collar clearance selected = rightQuery :=
    (prepared.right_read polygon collar clearance selected).trans
      (congrArg (fun width => Rational.Polygon.Collar.point (coordinates selected) (bank.get selected).val width)
        (prepared.width_eq polygon collar clearance))
  have rightZero : total rightQuery = 0 :=
    (congrArg total rightRead).symm.trans
      (prepared.positive_side_pair polygon collar clearance inner outside winding selected).1
  exact ⟨query, ⟨firstPositive, middlePositive, lastPositive⟩,
    (sumRead query).trans (queryRead.trans ((sumRead rightQuery).symm.trans rightZero))⟩

/-- Two off-inner-word points of one original collar face have the same retained winding.

The original closed word supplies its own path. Strict interior exclusion
and the two endpoint exclusions give triangle transport on that same
edge list, without materializing another boundary or coordinate bank.
-/
private theorem winding_eq_of_face (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (separated : NonneighborDisjoint polygon collar)
    (face : Fin (2 * polygon.joinedReadings.length)) (queryFirst queryLast : Canonical)
    (firstMember : FaceContains polygon collar face queryFirst)
    (lastMember : FaceContains polygon collar face queryLast)
    (firstOff : ∀ (edge : Fin (collar.count - 3 + 3)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (collar.count - 3 + 2))
        (fun index => collar.inner (prepared.word polygon collar clearance index)) edge time ≠ queryFirst)
    (lastOff : ∀ (edge : Fin (collar.count - 3 + 3)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (collar.count - 3 + 2))
        (fun index => collar.inner (prepared.word polygon collar clearance index)) edge time ≠ queryLast) :
    ((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate queryLast)
        (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum =
    ((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate queryFirst)
        (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum := by
  let values := prepared.word polygon collar clearance
  let positive := Nat.zero_lt_succ (collar.count - 3 + 2)
  let triangle := collar.mesh.faces face
  have wordOff (point : Canonical)
      (away : ∀ (edge : Fin (collar.count - 3 + 3)) (time : Fraction.Rational),
        (0 ≤ time ∧ time ≤ 1) → Boundary.point positive
          (fun index => collar.inner (values index)) edge time ≠ point) :
      ∀ edge ∈ Stokes.VertexWord.boundary values, ∀ time : Fraction.Rational,
        (0 ≤ time ∧ time ≤ 1) →
          line (collar.inner edge.start) (collar.inner edge.finish - collar.inner edge.start) time ≠ point := by
    intro edge member time unit
    have originalMember := Eq.mp (congrArg (fun edges => edge ∈ edges)
      (Stokes.VertexWord.boundary_eq_ofFn positive values)) member
    obtain ⟨position, reading⟩ := OfFn.Basic.mem_ofFn.mp originalMember
    apply Eq.mp (congrArg (fun original : Stokes.OrientedEdge polygon.joinedReadings.length =>
      line (collar.inner original.start) (collar.inner original.finish - collar.inner original.start) time ≠ point)
      reading)
    exact away position time unit
  exact Coordinate.pathSum_eq_of_triangle (Stokes.VertexWord.boundary_path values)
    (fun index => collar.inner index)
    (vertex polygon collar triangle.first) (vertex polygon collar triangle.second)
    (vertex polygon collar triangle.third) (collar.faceArea_positive polygon face)
    (fun point firstPositive middlePositive lastPositive => wordOff point
      (inner_word_point_avoids_strict polygon collar separated values (prepared.word_eq polygon collar clearance)
        face point ⟨firstPositive, middlePositive, lastPositive⟩))
    queryFirst queryLast firstMember lastMember (wordOff queryFirst firstOff) (wordOff queryLast lastOff)

/-- Every off-inner-word point in an original second collar face has retained winding zero.

The strict local witness belongs to the same positive triangle and avoids
the original word. Triangle transport carries its zero reading to any
other retained face point satisfying the supplied boundary exclusion.
-/
private theorem winding_zero_of_second_face (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (inner : InnerCap overlaps)
    (outside : OutsideInnerCap polygon collar inner) (winding : InnerWordWinding polygon collar)
    (separated : NonneighborDisjoint polygon collar) (index : Fin polygon.joinedReadings.length)
    (query : Canonical) (member : FaceContains polygon collar (Code.encode index (1 : Fin 2)) query)
    (off : ∀ (edge : Fin (collar.count - 3 + 3)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (collar.count - 3 + 2))
        (fun index => collar.inner (prepared.word polygon collar clearance index)) edge time ≠ query) :
    ((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum = 0 := by
  obtain ⟨reference, strict, zero⟩ := exists_second_face_zero
    polygon collar clearance prepared inner outside winding index
  let triangle := collar.mesh.faces (Code.encode index (1 : Fin 2))
  have referenceMember : FaceContains polygon collar (Code.encode index (1 : Fin 2)) reference :=
    Triangle.contains_of_determinants_nonnegative (vertex polygon collar triangle.first)
      (vertex polygon collar triangle.second) (vertex polygon collar triangle.third) reference
      (collar.faceArea_positive polygon _) strict.1.1 strict.2.1.1 strict.2.2.1
  have referenceOff := inner_word_point_avoids_strict polygon collar separated
    (prepared.word polygon collar clearance) (prepared.word_eq polygon collar clearance)
    (Code.encode index (1 : Fin 2)) reference strict
  exact (winding_eq_of_face polygon collar clearance prepared separated (Code.encode index (1 : Fin 2))
    reference query referenceMember member referenceOff off).trans zero

/-- Every off-inner-word point in an original first collar face has retained winding zero.

The original diagonal midpoint lies in both paired faces. Its strictly
positive middle-side reading excludes the first face's sole inner corner,
so the original inner-contact law proves that midpoint is off the word.
-/
private theorem winding_zero_of_first_face (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (inner : InnerCap overlaps)
    (outside : OutsideInnerCap polygon collar inner) (winding : InnerWordWinding polygon collar)
    (separated : NonneighborDisjoint polygon collar) (index : Fin polygon.joinedReadings.length)
    (query : Canonical) (member : FaceContains polygon collar (Code.encode index (0 : Fin 2)) query)
    (off : ∀ (edge : Fin (collar.count - 3 + 3)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (collar.count - 3 + 2))
        (fun index => collar.inner (prepared.word polygon collar clearance index)) edge time ≠ query) :
    ((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum = 0 := by
  let first := collar.mesh.faces (Code.encode index (0 : Fin 2))
  let second := collar.mesh.faces (Code.encode index (1 : Fin 2))
  let midpoint := line (vertex polygon collar first.first)
    (vertex polygon collar first.third - vertex polygon collar first.first) (1 / 2)
  have halfUnit : (0 : Fraction.Rational) ≤ 1 / 2 ∧ (1 / 2 : Fraction.Rational) ≤ 1 := by
    constructor <;> decide
  have firstRead : first =
      ⟨IndexedQuadrilaterals.outerIndex (Successor.cyclicSuccessor polygon.joinedReadings_pos index),
        IndexedQuadrilaterals.outerIndex index, IndexedQuadrilaterals.innerIndex index⟩ :=
    (collar.faces_eq _).trans (IndexedQuadrilaterals.cyclicFace_encode polygon.joinedReadings_pos index 0)
  have secondRead : second =
      ⟨IndexedQuadrilaterals.outerIndex (Successor.cyclicSuccessor polygon.joinedReadings_pos index),
        IndexedQuadrilaterals.innerIndex index,
        IndexedQuadrilaterals.innerIndex (Successor.cyclicSuccessor polygon.joinedReadings_pos index)⟩ :=
    (collar.faces_eq _).trans (IndexedQuadrilaterals.cyclicFace_encode polygon.joinedReadings_pos index 1)
  have commonStart : vertex polygon collar first.first = vertex polygon collar second.first := by
    rewrite [firstRead, secondRead]
    rfl
  have commonFinish : vertex polygon collar first.third = vertex polygon collar second.second := by
    rewrite [firstRead, secondRead]
    rfl
  have midpointRead : midpoint = line (vertex polygon collar second.first)
      (vertex polygon collar second.second - vertex polygon collar second.first) (1 / 2) := by
    change line (vertex polygon collar first.first)
      (vertex polygon collar first.third - vertex polygon collar first.first) (1 / 2) = _
    rewrite [commonStart, commonFinish]
    rfl
  have firstMember : FaceContains polygon collar (Code.encode index (0 : Fin 2)) midpoint :=
    Triangle.contains_lastSide _ _ _ halfUnit
  have secondMember : FaceContains polygon collar (Code.encode index (1 : Fin 2)) midpoint :=
    Eq.mpr (congrArg (Triangle.Contains (vertex polygon collar second.first)
      (vertex polygon collar second.second) (vertex polygon collar second.third)) midpointRead)
      (Triangle.contains_firstSide _ _ _ halfUnit)
  have middleReading : Triangle.determinant (vertex polygon collar first.second)
      (vertex polygon collar first.third) midpoint =
        (1 - (1 / 2 : Fraction.Rational)) * Triangle.determinant (vertex polygon collar first.first)
          (vertex polygon collar first.second) (vertex polygon collar first.third) := by
    change Triangle.determinant _ _ (line _ (_ - _) (1 / 2)) = _
    rewrite [Triangle.determinant_line]
    unfold Triangle.determinant
    ring1
  have middlePositive : 0 < Triangle.determinant (vertex polygon collar first.second)
      (vertex polygon collar first.third) midpoint :=
    (Arithmetic.mul_pos_direct (by decide : (0 : Fraction.Rational) < 1 - 1 / 2)
      (collar.faceArea_positive polygon (Code.encode index (0 : Fin 2)))).trans_eq middleReading.symm
  have thirdRead : vertex polygon collar first.third = collar.inner index :=
    (congrArg (fun triangle => vertex polygon collar triangle.third) firstRead).trans
      (vertex_inner polygon collar index)
  have midpointNe : midpoint ≠ collar.inner index := by
    intro same
    have zero : Triangle.determinant (vertex polygon collar first.second)
        (vertex polygon collar first.third) midpoint = 0 := by
      rewrite [same, ← thirdRead]
      unfold Triangle.determinant
      ring1
    exact middlePositive.ne' zero
  have midpointOff (edge : Fin (collar.count - 3 + 3)) (time : Fraction.Rational)
      (unit : 0 ≤ time ∧ time ≤ 1) :
      Boundary.point (Nat.zero_lt_succ (collar.count - 3 + 2))
        (fun index => collar.inner (prepared.word polygon collar clearance index)) edge time ≠ midpoint := by
    intro same
    have complement : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
      ⟨Arithmetic.sub_nonneg_direct unit.2,
        (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
    have forwardPoint := (inner_word_point_eq polygon collar (prepared.word polygon collar clearance)
      (prepared.word_eq polygon collar clearance) edge time).symm.trans same
    have atFirst := Eq.mpr (congrArg
      (FaceContains polygon collar (Code.encode index (0 : Fin 2))) forwardPoint) firstMember
    have atCorner := inner_point_first_face polygon collar separated index _ (1 - time) complement atFirst
    exact midpointNe (forwardPoint.symm.trans atCorner)
  have midpointZero := winding_zero_of_second_face polygon collar clearance prepared inner outside winding
    separated index midpoint secondMember midpointOff
  exact (winding_eq_of_face polygon collar clearance prepared separated (Code.encode index (0 : Fin 2))
    midpoint query firstMember member midpointOff off).trans midpointZero

/-- Every off-inner-word point of an original retained collar face has winding zero on that same inner word.

Each second face has a strict local zero witness. Transport through the
original positive face preserves its winding, and its shared diagonal
midpoint passes that value to the paired first face. Original bounded
face decoding covers the retained mesh without changing its face table.
-/
theorem winding_zero_of_face (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (inner : InnerCap overlaps)
    (outside : OutsideInnerCap polygon collar inner) (winding : InnerWordWinding polygon collar)
    (separated : NonneighborDisjoint polygon collar)
    (face : Fin (2 * polygon.joinedReadings.length)) (query : Canonical)
    (member : FaceContains polygon collar face query)
    (off : ∀ (edge : Fin (collar.count - 3 + 3)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (collar.count - 3 + 2))
        (fun index => collar.inner (prepared.word polygon collar clearance index)) edge time ≠ query) :
    ((Stokes.VertexWord.boundary (prepared.word polygon collar clearance)).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum = 0 := by
  have sideCases : ∀ side : Fin 2, side = 0 ∨ side = 1 := by
    rintro ⟨side, bound⟩
    cases side with
    | zero => exact .inl rfl
    | succ side =>
      cases side with
      | zero => exact .inr rfl
      | succ side => exact (Nat.not_lt_zero side
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound))).elim
  have code : Code.encode (IndexedQuadrilaterals.edgeIndex face) (IndexedQuadrilaterals.sideIndex face) = face :=
    Code.encode_decode (by decide) face
  rcases sideCases (IndexedQuadrilaterals.sideIndex face) with kind | kind
  · have faceRead : Code.encode (IndexedQuadrilaterals.edgeIndex face) (0 : Fin 2) = face :=
      (congrArg (Code.encode (IndexedQuadrilaterals.edgeIndex face)) kind).symm.trans code
    have atFirst := Eq.mpr (congrArg (fun original => FaceContains polygon collar original query) faceRead) member
    exact winding_zero_of_first_face polygon collar clearance prepared inner outside winding separated
      (IndexedQuadrilaterals.edgeIndex face) query atFirst off
  · have faceRead : Code.encode (IndexedQuadrilaterals.edgeIndex face) (1 : Fin 2) = face :=
      (congrArg (Code.encode (IndexedQuadrilaterals.edgeIndex face)) kind).symm.trans code
    have atSecond := Eq.mpr (congrArg (fun original => FaceContains polygon collar original query) faceRead) member
    exact winding_zero_of_second_face polygon collar clearance prepared inner outside winding separated
      (IndexedQuadrilaterals.edgeIndex face) query atSecond off

end ParameterPath.Polygon.Collar.InnerQueries

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
