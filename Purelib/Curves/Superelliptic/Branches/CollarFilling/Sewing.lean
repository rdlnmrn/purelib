module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Geometry
public import Purelib.Curves.Superelliptic.Branches.CollarFilling
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Queries
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Connectivity
import Purelib.Data.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Triangulation.Edges
import Purelib.Topology.Surface.Sewing.Reindex
import Purelib.Topology.Surface.Sewing.SewingForest.Extend

/-!
# Sewing the same retained collar and inner filling

The original already-sewn collar enters the complete face bank as one
retained patch. Only the inner-filling triangles are appended before the
existing normalization joins the remaining exposed seams.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin (addCases_split)
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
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

open Purelib.Geometry.Rational.Affine

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start} {path : ParameterPath overlaps requested}

/-- Every original face of the retained closed collar filling has positive coordinate area.

The two original face-block readings identify each bounded face with its
unchanged positive collar triangle or unchanged positive filling triangle.
The equality concerns the supplied closed mesh value throughout.
-/
theorem closeBoundary_positive (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values)
    (closed : Stokes.Triangulation (2 * polygon.joinedReadings.length)
      (2 * collar.count + (collar.count - 3 + 1)))
    (closed_eq : closed = closeBoundary polygon collar values word_eq filled)
    (index : Fin (2 * collar.count + (collar.count - 3 + 1))) :
    0 < Triangle.determinant (vertex polygon collar (closed.faces index).first)
      (vertex polygon collar (closed.faces index).second) (vertex polygon collar (closed.faces index).third) := by
  have reading (face : Fin (2 * collar.count + (collar.count - 3 + 1))) :
      closed.faces face = (closeBoundary polygon collar values word_eq filled).faces face :=
    congrArg (fun mesh => mesh.faces face) closed_eq
  rcases addCases_split index with ⟨index, rfl⟩ | ⟨index, rfl⟩
  · rewrite [reading, closeBoundary_left]
    exact faceArea_positive polygon collar (Fin.cast (congrArg (fun count => 2 * count) collar.count_eq) index)
  · rewrite [reading, closeBoundary_right]
    have positive := inCollar_positive polygon collar filled index
    rewrite [inCollar_faces] at positive
    exact positive

/-- Extend the original sewn collar through its same retained inner filling to one cut polygon.

The original collar patch is reindexed into the supplied closed mesh and
passed directly to normalization. The remaining original filling faces
start as triangle patches. Exact geometric contacts and the original dual
connection certify that the resulting retained forest has one polygon.
-/
def sew (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (inner : InnerCap overlaps)
    (outside : OutsideInnerCap polygon collar inner) (winding : InnerWordWinding polygon collar)
    (separated : NonneighborDisjoint polygon collar)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values)
    (closed : Stokes.Triangulation (2 * polygon.joinedReadings.length)
      (2 * collar.count + (collar.count - 3 + 1)))
    (closed_eq : closed = closeBoundary polygon collar values word_eq filled)
    (sewn : (forest : SewingForest collar.mesh.faces) × SinglePolygon forest) :
    (forest : SewingForest closed.faces) × SinglePolygon forest := by
  let firstCount := 2 * collar.count
  let lastCount := collar.count - 3 + 1
  let count_eq := congrArg (fun count => 2 * count) collar.count_eq.symm
  let indexMap : Fin (2 * polygon.joinedReadings.length) → Fin (firstCount + lastCount) :=
    fun index => Fin.castAdd lastCount (Fin.cast count_eq index)
  have reading (index : Fin (2 * polygon.joinedReadings.length)) :
      closed.faces (indexMap index) = collar.mesh.faces index := by
    have closedRead : closed.faces (indexMap index) =
        (closeBoundary polygon collar values word_eq filled).faces (indexMap index) :=
      congrArg (fun mesh => mesh.faces (indexMap index)) closed_eq
    have originalRead := closeBoundary_left polygon collar values word_eq filled (Fin.cast count_eq index)
    have restored : Fin.cast (congrArg (fun count => 2 * count) collar.count_eq)
        (Fin.cast count_eq index) = index := Fin.ext rfl
    exact closedRead.trans (originalRead.trans (congrArg collar.mesh.faces restored))
  let patch := sewn.2.patch.reindex closed.faces indexMap reading
  have coverage : List.Perm patch.faceIndices (List.ofFn (Fin.castAdd lastCount)) := by
    rewrite [SewingTree.SewnPatch.reindex_faceIndices]
    have mapCoverage {first last : List (Fin (2 * polygon.joinedReadings.length))}
        (originalCoverage : List.Perm first last) : List.Perm (first.map indexMap) (last.map indexMap) := by
      induction originalCoverage with
      | nil => exact .nil
      | cons index remaining retained => exact .cons (indexMap index) retained
      | swap first last remaining => exact .swap (indexMap first) (indexMap last) (remaining.map indexMap)
      | trans first last firstRetained lastRetained => exact firstRetained.trans lastRetained
    have mapped := mapCoverage sewn.2.coverage
    have table :
        ((List.ofFn fun index : Fin (2 * polygon.joinedReadings.length) => index).map indexMap) =
          List.ofFn indexMap := OfFn.Basic.map_ofFn
    have castTable : List.ofFn indexMap = List.ofFn (Fin.castAdd lastCount) :=
      OfFn.Basic.ofFn_cast count_eq (Fin.castAdd lastCount)
    exact mapped.trans (List.Perm.of_eq (table.trans castTable))
  let construct := @SewingForest.extendBlocks (2 * collar.count) firstCount lastCount
  let extend := Eq.ndrec (motive := fun vertexCount =>
    (faces : Fin (firstCount + lastCount) → Stokes.OrientedTriangle vertexCount) →
    (patch : SewingTree.SewnPatch faces) →
    List.Perm patch.faceIndices (List.ofFn (Fin.castAdd lastCount)) → SewingForest faces)
      construct (congrArg (fun count => 2 * count) collar.count_eq)
  let forest := extend closed.faces patch coverage
  have originalContacts := closeBoundary_intersections polygon collar clearance prepared inner outside winding
    separated values word_eq filled
  have contacts : Rational.Triangulation.FaceIntersections (vertex polygon collar) closed :=
    Eq.mpr (congrArg (fun mesh : Stokes.Triangulation (2 * polygon.joinedReadings.length)
      (firstCount + lastCount) => Rational.Triangulation.FaceIntersections (vertex polygon collar) mesh)
        closed_eq) originalContacts
  have unique := Rational.Triangulation.edgeOccurrences_nodup (vertex polygon collar) closed
    (closeBoundary_positive polygon collar values word_eq filled closed closed_eq) contacts
  exact ⟨forest, SewingConnected.SewingForest.singlePolygon forest unique
    (dualConnection polygon collar values word_eq filled closed closed_eq)⟩

end ParameterPath.Polygon.Collar.InnerFilling

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
