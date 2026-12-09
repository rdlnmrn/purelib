module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Queries
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Queries.BoundaryWord
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerContact
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerWinding
import Purelib.Geometry.Rational.Polygon.Ear.Winding
import Purelib.Geometry.Rational.Triangulation.Boundary
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Topology.Mesh.CornerWalks
import Purelib.Topology.Mesh.IndexedQuadrilaterals
import Purelib.Topology.Polygon.Stokes.VertexWord.Cyclic
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Tactic.Ring

/-!
# Contacts between the original collar and its retained inner filling

The same original inner word has winding zero in every collar face away
from its shared inner boundary. Closed positive filling faces therefore
meet the original collar only along the retained indexed inner simplex.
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

namespace ParameterPath.Polygon.Collar.InnerFilling

open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Rational.Polygon
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start} {path : ParameterPath overlaps requested}

/-- An original collar face and original filling face meet through the same indexed inner corner or opposite edge.

Winding zero excludes every off-inner-boundary common point. The first
collar triangle retains only its original inner corner; the second retains
its complete original inner side. Original filling boundary contacts then
identify the same indexed simplex in the unchanged closed face blocks.
-/
theorem closeBoundary_mixed_contact (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (inner : InnerCap overlaps)
    (outside : OutsideInnerCap polygon collar inner) (winding : InnerWordWinding polygon collar)
    (separated : NonneighborDisjoint polygon collar)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values)
    (collarIndex : Fin (2 * collar.count)) (fillingIndex : Fin (collar.count - 3 + 1)) (query : Canonical)
    (members :
      Triangulation.FaceContains (vertex polygon collar) (closeBoundary polygon collar values word_eq filled)
        (Fin.castAdd (collar.count - 3 + 1) collarIndex) query ∧
      Triangulation.FaceContains (vertex polygon collar) (closeBoundary polygon collar values word_eq filled)
        (Fin.natAdd (2 * collar.count) fillingIndex) query) :
    Triangulation.FaceContact (vertex polygon collar) (closeBoundary polygon collar values word_eq filled)
      (Fin.castAdd (collar.count - 3 + 1) collarIndex) (Fin.natAdd (2 * collar.count) fillingIndex) query := by
  let original := filled.val.1.val
  let coordinates : Fin polygon.joinedReadings.length → Canonical := fun index => collar.inner index
  let originalIndex := Fin.cast (congrArg (fun count => 2 * count) collar.count_eq) collarIndex
  let rootPositive := Nat.zero_lt_succ (collar.count - 3 + 2)
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos
  have leftRead := closeBoundary_left polygon collar values word_eq filled collarIndex
  have rightRead := closeBoundary_right polygon collar values word_eq filled fillingIndex
  have oldLeft : FaceContains polygon collar originalIndex query := by
    have member := members.1
    change Triangle.Contains (vertex polygon collar
        ((closeBoundary polygon collar values word_eq filled).faces
          (Fin.castAdd (collar.count - 3 + 1) collarIndex)).first)
      (vertex polygon collar ((closeBoundary polygon collar values word_eq filled).faces
        (Fin.castAdd (collar.count - 3 + 1) collarIndex)).second)
      (vertex polygon collar ((closeBoundary polygon collar values word_eq filled).faces
        (Fin.castAdd (collar.count - 3 + 1) collarIndex)).third) query at member
    rewrite [leftRead] at member
    exact member
  have oldRight : Triangulation.FaceContains coordinates original fillingIndex query := by
    have member := members.2
    change Triangle.Contains (vertex polygon collar
        ((closeBoundary polygon collar values word_eq filled).faces
          (Fin.natAdd (2 * collar.count) fillingIndex)).first)
      (vertex polygon collar ((closeBoundary polygon collar values word_eq filled).faces
        (Fin.natAdd (2 * collar.count) fillingIndex)).second)
      (vertex polygon collar ((closeBoundary polygon collar values word_eq filled).faces
        (Fin.natAdd (2 * collar.count) fillingIndex)).third) query at member
    rewrite [rightRead] at member
    change Triangle.Contains
      (vertex polygon collar (IndexedQuadrilaterals.innerIndex (original.faces fillingIndex).first))
      (vertex polygon collar (IndexedQuadrilaterals.innerIndex (original.faces fillingIndex).second))
      (vertex polygon collar (IndexedQuadrilaterals.innerIndex (original.faces fillingIndex).third)) query at member
    rewrite [vertex_inner, vertex_inner, vertex_inner] at member
    exact member
  have wordSame : values = prepared.word polygon collar clearance :=
    word_eq.trans (prepared.word_eq polygon collar clearance).symm
  have wordInjective : Function.Injective (fun index => values index) := by
    intro first last same
    have labels := (congrArg
      (fun word : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) => word first)
      wordSame).symm.trans (same.trans (congrArg
        (fun word : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) => word last) wordSame))
    exact (prepared.embedded polygon collar clearance).vertex_injective
      (congrArg (fun index => collar.inner index) labels)
  have enough : 3 ≤ collar.count - 3 + 3 :=
    (Nat.le_add_right 3 (collar.count - 3)).trans_eq (Nat.add_comm 3 (collar.count - 3))
  have reduced : original.boundary.Pairwise (fun first last => first ≠ last.reverse) :=
    Eq.mpr (congrArg (fun edges : List (Stokes.OrientedEdge polygon.joinedReadings.length) =>
      edges.Pairwise (fun first last => first ≠ last.reverse)) filled.val.1.property.1)
        (Stokes.VertexWord.boundary_reduced values enough wordInjective)
  have innerEdgeBoundary (index : Fin polygon.joinedReadings.length) :
      (⟨next index, index⟩ : Stokes.OrientedEdge polygon.joinedReadings.length) ∈ original.boundary := by
    obtain ⟨selected, selectedSource, selectedTarget⟩ :=
      InnerQueries.reversed_edge_occurs polygon collar clearance prepared index
    have source := (congrArg
      (fun word : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) => word selected)
      wordSame).trans selectedSource
    have target := (congrArg
      (fun word : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) =>
        word (Successor.cyclicSuccessor rootPositive selected)) wordSame).trans selectedTarget
    have table : (⟨next index, index⟩ : Stokes.OrientedEdge polygon.joinedReadings.length) ∈
        List.ofFn (fun position : Fin (collar.count - 3 + 3) =>
          (⟨values position, values (Successor.cyclicSuccessor rootPositive position)⟩ :
            Stokes.OrientedEdge polygon.joinedReadings.length)) :=
      OfFn.Basic.mem_ofFn.mpr ⟨selected, by
        rewrite [source, target]
        rfl⟩
    have boundary := Eq.mpr (congrArg
      (fun edges : List (Stokes.OrientedEdge polygon.joinedReadings.length) => ⟨next index, index⟩ ∈ edges)
      (Stokes.VertexWord.boundary_eq_ofFn rootPositive values)) table
    exact Eq.mpr (congrArg
      (fun edges : List (Stokes.OrientedEdge polygon.joinedReadings.length) => ⟨next index, index⟩ ∈ edges)
      filled.val.1.property.1) boundary
  have reverseAbsent (index : Fin polygon.joinedReadings.length) :
      (⟨next index, index⟩ : Stokes.OrientedEdge polygon.joinedReadings.length).reverse ∉
        Stokes.triangleEdgeOccurrences original.faces :=
    Triangulation.FaceIntersections.boundary_reverse_absent coordinates original filled.val.1.property.2
      filled.property reduced _ (innerEdgeBoundary index)
  have complement (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct unit.2,
      (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
  have exclude
      (off : ∀ (edge : Fin (collar.count - 3 + 3)) (time : Fraction.Rational),
        (0 ≤ time ∧ time ≤ 1) → Boundary.point rootPositive
          (fun index => collar.inner (values index)) edge time ≠ query) : False := by
    have preparedOff (edge : Fin (collar.count - 3 + 3)) (time : Fraction.Rational)
        (unit : 0 ≤ time ∧ time ≤ 1) : Boundary.point rootPositive
          (fun index => collar.inner (prepared.word polygon collar clearance index)) edge time ≠ query := by
      intro same
      have reading := congrArg
        (fun word : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) =>
          Boundary.point rootPositive (fun index => collar.inner (word index)) edge time) wordSame
      exact off edge time unit (reading.trans same)
    let total (word : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)) : Int :=
      ((Stokes.VertexWord.boundary word).map fun edge : Stokes.OrientedEdge polygon.joinedReadings.length =>
        (Path.Segment.segment (Translated.translatedCoordinate query)
          (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum
    have zeroPrepared : total (prepared.word polygon collar clearance) = 0 :=
      InnerQueries.winding_zero_of_face polygon collar clearance prepared inner outside winding separated
        originalIndex query oldLeft preparedOff
    have reading : total values = total (prepared.word polygon collar clearance) := congrArg total wordSame
    have zero : total values = 0 := reading.trans zeroPrepared
    exact filled.val.1.face_not_contains_of_winding_zero query off zero fillingIndex oldRight
  have cornerContact (corner : Fin polygon.joinedReadings.length)
      (atCollar : CornerWalks.OrientedTriangle.ContainsVertex (collar.mesh.faces originalIndex)
        (IndexedQuadrilaterals.innerIndex corner))
      (atFilling : CornerWalks.OrientedTriangle.ContainsVertex (original.faces fillingIndex) corner)
      (same : coordinates corner = query) :
      Triangulation.FaceContact (vertex polygon collar) (closeBoundary polygon collar values word_eq filled)
        (Fin.castAdd (collar.count - 3 + 1) collarIndex) (Fin.natAdd (2 * collar.count) fillingIndex) query := by
    refine .inr (.inl ⟨IndexedQuadrilaterals.innerIndex corner, ?_, ?_, ?_⟩)
    · exact Eq.mpr (congrArg
        (fun triangle : Stokes.OrientedTriangle (2 * polygon.joinedReadings.length) =>
          CornerWalks.OrientedTriangle.ContainsVertex triangle (IndexedQuadrilaterals.innerIndex corner))
        leftRead) atCollar
    · exact Eq.mpr (congrArg
        (fun triangle : Stokes.OrientedTriangle (2 * polygon.joinedReadings.length) =>
          CornerWalks.OrientedTriangle.ContainsVertex triangle (IndexedQuadrilaterals.innerIndex corner))
        rightRead) (atFilling.map IndexedQuadrilaterals.innerIndex)
    · exact (vertex_inner polygon collar corner).trans same
  let source := IndexedQuadrilaterals.edgeIndex originalIndex
  let side := IndexedQuadrilaterals.sideIndex originalIndex
  have encoded : Code.encode source side = originalIndex := Code.encode_decode (by decide) originalIndex
  have sideCases : ∀ side : Fin 2, side = 0 ∨ side = 1 := by decide
  rcases sideCases side with firstSide | secondSide
  · have firstIndex : Code.encode source (0 : Fin 2) = originalIndex :=
      (congrArg (Code.encode source) firstSide.symm).trans encoded
    have sourceMember : FaceContains polygon collar (Code.encode source (0 : Fin 2)) query :=
      Eq.mpr (congrArg (fun index => FaceContains polygon collar index query) firstIndex) oldLeft
    have faceRead : collar.mesh.faces originalIndex =
        ⟨IndexedQuadrilaterals.outerIndex (next source), IndexedQuadrilaterals.outerIndex source,
          IndexedQuadrilaterals.innerIndex source⟩ :=
      (congrArg collar.mesh.faces firstIndex.symm).trans
        ((collar.faces_eq _).trans (IndexedQuadrilaterals.cyclicFace_encode polygon.joinedReadings_pos source 0))
    by_cases atInner : query = collar.inner source
    · let previous := Predecessor.cyclicPredecessor polygon.joinedReadings_pos source
      let edge : Stokes.OrientedEdge polygon.joinedReadings.length := ⟨next previous, previous⟩
      have sourceEq : next previous = source := Successor.successor_predecessor polygon.joinedReadings_pos source
      have sourcePoint : coordinates edge.start = query := (congrArg coordinates sourceEq).trans atInner.symm
      have atStart : Triangulation.FaceContains coordinates original fillingIndex (coordinates edge.start) :=
        Eq.mpr (congrArg (Triangulation.FaceContains coordinates original fillingIndex) sourcePoint) oldRight
      have atFace := Triangulation.FaceIntersections.boundary_start_in_face coordinates original
        filled.val.1.property.2 filled.property edge (innerEdgeBoundary previous) (reverseAbsent previous)
        fillingIndex atStart
      have atSource : CornerWalks.OrientedTriangle.ContainsVertex (original.faces fillingIndex) source :=
        Eq.mp (congrArg (CornerWalks.OrientedTriangle.ContainsVertex (original.faces fillingIndex)) sourceEq) atFace
      apply cornerContact source ?_ atSource atInner.symm
      exact Eq.mpr (congrArg
        (fun triangle : Stokes.OrientedTriangle (2 * polygon.joinedReadings.length) =>
          CornerWalks.OrientedTriangle.ContainsVertex triangle (IndexedQuadrilaterals.innerIndex source))
        faceRead) (.inr (.inr rfl))
    · apply False.elim
      apply exclude
      intro edge time unit same
      have pointEq := (inner_word_point_eq polygon collar values word_eq edge time).symm.trans same
      have pointMember := Eq.mpr
        (congrArg (FaceContains polygon collar (Code.encode source (0 : Fin 2))) pointEq) sourceMember
      have corner := inner_point_first_face polygon collar separated source _ (1 - time)
        (complement time unit) pointMember
      exact atInner (pointEq.symm.trans corner)
  · have secondIndex : Code.encode source (1 : Fin 2) = originalIndex :=
      (congrArg (Code.encode source) secondSide.symm).trans encoded
    have sourceMember : FaceContains polygon collar (Code.encode source (1 : Fin 2)) query :=
      Eq.mpr (congrArg (fun index => FaceContains polygon collar index query) secondIndex) oldLeft
    have faceRead : collar.mesh.faces originalIndex =
        ⟨IndexedQuadrilaterals.outerIndex (next source), IndexedQuadrilaterals.innerIndex source,
          IndexedQuadrilaterals.innerIndex (next source)⟩ :=
      (congrArg collar.mesh.faces secondIndex.symm).trans
        ((collar.faces_eq _).trans (IndexedQuadrilaterals.cyclicFace_encode polygon.joinedReadings_pos source 1))
    let a := vertex polygon collar (IndexedQuadrilaterals.outerIndex (next source))
    let b := collar.inner source
    let c := collar.inner (next source)
    have positive : 0 < Triangle.determinant a b c := by
      have originalPositive := faceArea_positive polygon collar originalIndex
      change 0 < Triangle.determinant (vertex polygon collar (collar.mesh.faces originalIndex).first)
        (vertex polygon collar (collar.mesh.faces originalIndex).second)
        (vertex polygon collar (collar.mesh.faces originalIndex).third) at originalPositive
      rewrite [faceRead, vertex_inner, vertex_inner] at originalPositive
      exact originalPositive
    have triangleMember : Triangle.Contains a b c query := by
      have member := oldLeft
      change Triangle.Contains (vertex polygon collar (collar.mesh.faces originalIndex).first)
        (vertex polygon collar (collar.mesh.faces originalIndex).second)
        (vertex polygon collar (collar.mesh.faces originalIndex).third) query at member
      rewrite [faceRead, vertex_inner, vertex_inner] at member
      exact member
    by_cases onInner : Triangle.determinant b c query = 0
    · obtain ⟨time, unit, meeting⟩ := Triangle.middleSide_of_determinant_zero a b c query
        positive triangleMember onInner
      have pointEq : innerPoint polygon collar source time = query :=
        (inner_point_eq polygon collar source time).trans meeting
      let edge : Stokes.OrientedEdge polygon.joinedReadings.length := ⟨next source, source⟩
      have reversedMeeting : line (coordinates edge.start) (coordinates edge.finish - coordinates edge.start)
          (1 - time) = query :=
        (Segment.line_reverse b c time).trans meeting
      have contact := Triangulation.FaceIntersections.boundary_contact coordinates original filled.val.1.property.2
        filled.property edge (innerEdgeBoundary source) (reverseAbsent source) fillingIndex query (1 - time)
        (complement time unit) reversedMeeting oldRight
      rcases contact with ⟨corner, endpoint, atFace, same⟩ | atFace
      · rcases endpoint with atStart | atFinish
        · have atCollar : CornerWalks.OrientedTriangle.ContainsVertex (collar.mesh.faces originalIndex)
              (IndexedQuadrilaterals.innerIndex (next source)) :=
            Eq.mpr (congrArg
              (fun triangle : Stokes.OrientedTriangle (2 * polygon.joinedReadings.length) =>
                CornerWalks.OrientedTriangle.ContainsVertex triangle
                (IndexedQuadrilaterals.innerIndex (next source))) faceRead) (.inr (.inr rfl))
          apply cornerContact (next source) atCollar
          · exact Eq.mp (congrArg (CornerWalks.OrientedTriangle.ContainsVertex (original.faces fillingIndex))
              atStart) atFace
          · exact (congrArg coordinates atStart).symm.trans same
        · have atCollar : CornerWalks.OrientedTriangle.ContainsVertex (collar.mesh.faces originalIndex)
              (IndexedQuadrilaterals.innerIndex source) :=
            Eq.mpr (congrArg
              (fun triangle : Stokes.OrientedTriangle (2 * polygon.joinedReadings.length) =>
                CornerWalks.OrientedTriangle.ContainsVertex triangle
                (IndexedQuadrilaterals.innerIndex source)) faceRead) (.inr (.inl rfl))
          apply cornerContact source atCollar
          · exact Eq.mp (congrArg (CornerWalks.OrientedTriangle.ContainsVertex (original.faces fillingIndex))
              atFinish) atFace
          · exact (congrArg coordinates atFinish).symm.trans same
      · let shared : Stokes.OrientedEdge (2 * polygon.joinedReadings.length) :=
          ⟨IndexedQuadrilaterals.innerIndex source, IndexedQuadrilaterals.innerIndex (next source)⟩
        refine .inr (.inr ⟨shared, ?_, ?_, time, unit, ?_⟩)
        · rewrite [leftRead, faceRead]
          exact List.mem_cons_of_mem _ List.mem_cons_self
        · rewrite [rightRead, VertexSewing.OrientedTriangle.boundary_map]
          exact Map.mem_map.mpr ⟨edge, atFace, rfl⟩
        · change line (vertex polygon collar (IndexedQuadrilaterals.innerIndex source))
            (vertex polygon collar (IndexedQuadrilaterals.innerIndex (next source)) -
              vertex polygon collar (IndexedQuadrilaterals.innerIndex source)) time = query
          rewrite [vertex_inner, vertex_inner]
          exact (inner_point_eq polygon collar source time).symm.trans pointEq
    · apply False.elim
      apply exclude
      intro edge time unit same
      have pointEq := (inner_word_point_eq polygon collar values word_eq edge time).symm.trans same
      have pointMember := Eq.mpr
        (congrArg (FaceContains polygon collar (Code.encode source (1 : Fin 2))) pointEq) sourceMember
      obtain ⟨parameter, _parameterUnit, onSide⟩ := inner_point_second_face polygon collar separated source _
        (1 - time) (complement time unit) pointMember
      have meeting : line b (c - b) parameter = query :=
        (inner_point_eq polygon collar source parameter).symm.trans (onSide.trans pointEq)
      apply onInner
      rewrite [← meeting, Triangle.determinant_line]
      unfold Triangle.determinant
      ring1

end ParameterPath.Polygon.Collar.InnerFilling

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
