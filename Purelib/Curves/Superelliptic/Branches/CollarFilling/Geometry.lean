module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Intersections
public import Purelib.Curves.Superelliptic.Branches.CollarFilling
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Queries
import Purelib.Geometry.Rational.Triangulation.Append
import Purelib.Geometry.Rational.Triangulation.Map
import Purelib.Topology.Polygon.Stokes.Append

/-!
# The same retained collar and inner filling as one geometric mesh

The original two face banks retain their own contact certificates. Winding
exclusion and the original shared inner boundary supply every cross-bank
contact, so the same incidence attachment has exact geometric intersections.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Cyclic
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

namespace ParameterPath.Polygon

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start} {path : ParameterPath overlaps requested}

namespace Collar

open Purelib.Data.List
open Purelib.Geometry.Rational.Affine

namespace InnerFilling

/-- Closing the original inner seam gives the same retained mesh an exact all-face intersection certificate.

Both original face blocks retain their existing geometric contacts. The
original inner-word winding excludes every off-boundary cross contact;
on the shared boundary, the original indexed corners and opposite edges
provide the exact contact. No face, coordinate, word or filling is rebuilt.
-/
theorem closeBoundary_intersections (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (inner : InnerCap overlaps)
    (outside : OutsideInnerCap polygon collar inner) (winding : InnerWordWinding polygon collar)
    (separated : NonneighborDisjoint polygon collar)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) :
    Rational.Triangulation.FaceIntersections (vertex polygon collar)
      (closeBoundary polygon collar values word_eq filled) := by
  let coordinates := vertex polygon collar
  let retained := Eq.ndrec (motive := fun count =>
    Stokes.Triangulation (2 * polygon.joinedReadings.length) count) collar.mesh
      (congrArg (fun count => 2 * count) collar.count_eq.symm)
  let inward := inCollar polygon collar filled
  let appended := Stokes.Triangulation.append (2 * collar.count) (collar.count - 3 + 1) retained inward
  let closed := closeBoundary polygon collar values word_eq filled
  have reading (face : Fin (2 * collar.count + (collar.count - 3 + 1))) :
      closed.faces face = appended.faces face := closeBoundary_faces polygon collar values word_eq filled face
  have firstContacts : Rational.Triangulation.FaceIntersections coordinates retained :=
    Rational.Triangulation.FaceIntersections.cast_faces coordinates
      (congrArg (fun count => 2 * count) collar.count_eq.symm) collar.mesh
        (face_intersections polygon collar separated)
  have lastContacts : Rational.Triangulation.FaceIntersections coordinates inward :=
    inCollar_intersections polygon collar filled
  have intoClosed {face : Fin (2 * collar.count + (collar.count - 3 + 1))} {query : Canonical}
      (member : Rational.Triangulation.FaceContains coordinates appended face query) :
      Rational.Triangulation.FaceContains coordinates closed face query := by
    change Rational.Affine.Triangle.Contains _ _ _ _
    rewrite [reading face]
    exact member
  have cross (first : Fin (2 * collar.count)) (last : Fin (collar.count - 3 + 1)) (query : Canonical)
      (firstMember : Rational.Triangulation.FaceContains coordinates retained first query)
      (lastMember : Rational.Triangulation.FaceContains coordinates inward last query) :
      Rational.Triangulation.FaceContact coordinates appended
        (Fin.castAdd (collar.count - 3 + 1) first) (Fin.natAdd (2 * collar.count) last) query := by
    have firstAt := (Rational.Triangulation.faceContains_append_left_iff coordinates retained inward first query).mpr
      firstMember
    have lastAt := (Rational.Triangulation.faceContains_append_right_iff coordinates retained inward last query).mpr
      lastMember
    have original := closeBoundary_mixed_contact polygon collar clearance prepared inner outside winding separated
      values word_eq filled first last query ⟨intoClosed firstAt, intoClosed lastAt⟩
    exact original.map_faces (fun face => face) (fun face => (reading face).symm)
  have contacts := Rational.Triangulation.FaceIntersections.append coordinates retained inward
    firstContacts lastContacts cross
  exact Rational.Triangulation.FaceIntersections.of_faces_eq coordinates appended closed reading contacts

end InnerFilling

end Collar

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
