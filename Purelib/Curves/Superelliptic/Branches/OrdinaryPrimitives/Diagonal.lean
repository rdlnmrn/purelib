module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
import Purelib.Data.Fin.Family
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Topology.Mesh.IndexedQuadrilaterals.Basic
import Purelib.Topology.Polygon.Stokes.Map
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Surface.Sewing.VertexSewing

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Exact primitive cancellation at an ordinary leaf's original diagonal -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge SourceContact)
open SewnPrimitiveFaces (corner)

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

open Exteriors.Sewing.Vertices.Meshes (Incidence sizeAt)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}

/-- Reading an encoded ordinary face gives the original quadrilateral half under the saved cell map. -/
private theorem encodedTriangle_eq (coordinates : Coordinates refined) (assembly : Incidence meshes)
    (cell : Fin faces.regulars.length)
    (position : Mesh.Coordinates.FaceIndex (coordinates.get cell)) :
    let mesh := refined.mesh cell
    let saved := coordinates.get cell
    let faceIndex := assembly.encode cell (Mesh.Coordinates.encode mesh saved position)
    assembly.triangulation.faces faceIndex = VertexSewing.OrientedTriangle.map (identified.cellMap cell)
      (((saved.leaf mesh position.1).2.quadrilateralAt position.2.1).face position.2.2) := by
  let mesh := refined.mesh cell
  let saved := coordinates.get cell
  let nativeFace := Mesh.Coordinates.encode mesh saved position
  let faceIndex := assembly.encode cell nativeFace
  let Owner := Fin.Family.Coordinate faces.regulars.length (sizeAt assembly.sizes)
  let read (owner : Owner) :=
    (meshes.get owner.1).faces (Fin.cast (assembly.sizes_eq owner.1) owner.2)
  let restored := Fin.cast (assembly.sizes_eq cell) (Fin.cast (assembly.sizes_eq cell).symm nativeFace)
  have nativeRead : restored = nativeFace := Fin.ext rfl
  have fromAssembly : assembly.triangulation.faces faceIndex = (meshes.get cell).faces nativeFace :=
    (assembly.faces_eq faceIndex).trans
      ((congrArg read (assembly.decode_encode cell nativeFace)).trans
        (congrArg (meshes.get cell).faces nativeRead))
  have stored := congrArg (fun triangles : Stokes.Triangulation vertices.count mesh.triangles.length =>
    triangles.faces nativeFace) (meshes.get_eq cell)
  exact fromAssembly.trans (stored.trans
    ((mesh.triangulation.map_faces (identified.cellMap cell) nativeFace).trans
      (congrArg (VertexSewing.OrientedTriangle.map (identified.cellMap cell))
        (Mesh.Coordinates.face_encode mesh saved position))))

/-- Read the ordered edge between two corners of one already supplied triangle. -/
private def edgeAt {count : Nat} (first last : Fin 3) (triangle : Stokes.OrientedTriangle count) :
    Stokes.OrientedEdge count :=
  ⟨corner triangle first, corner triangle last⟩

/-- The two source corners of the retained diagonal are opposite under the same vertex map. -/
private theorem mappedDiagonal_opposite {native count : Nat} (quad : IndexedQuadrilateral native)
    (vertex : Fin native → Fin count) :
    edgeAt 0 1 (VertexSewing.OrientedTriangle.map vertex (quad.face 1)) =
      (edgeAt 2 0 (VertexSewing.OrientedTriangle.map vertex (quad.face 0))).reverse := by
  let map := VertexSewing.OrientedTriangle.map vertex
  have upper := congrArg (fun triangle => edgeAt 0 1 (map triangle)) quad.face_one
  have lower := congrArg (fun triangle => (edgeAt 2 0 (map triangle)).reverse) quad.face_zero
  have same : edgeAt 0 1 (map quad.secondTriangle) = (edgeAt 2 0 (map quad.firstTriangle)).reverse := rfl
  exact upper.trans (same.trans lower.symm)

/-- The actual diagonal contact of the two assembled halves of one retained ordinary leaf and sheet.

Its source indices are the original encoded triangles, and their ordered
corners follow the two native directions of the same diagonal.
-/
public def diagonalContact (coordinates : Coordinates refined) (assembly : Incidence meshes)
    (cell : Fin faces.regulars.length) (leaf : Fin (coordinates.get cell).count) (sheet : Fin degree.value) :
    SourceContact assembly.triangulation.faces := by
  let mesh := refined.mesh cell
  let saved := coordinates.get cell
  let left : SourceEdge assembly.count :=
    ⟨assembly.encode cell (Mesh.Coordinates.encode mesh saved (leaf, sheet, 0)), 2, 0⟩
  let right : SourceEdge assembly.count :=
    ⟨assembly.encode cell (Mesh.Coordinates.encode mesh saved (leaf, sheet, 1)), 0, 1⟩
  let quad := (saved.leaf mesh leaf).2.quadrilateralAt sheet
  have leftRead := congrArg (fun triangle => (edgeAt 2 0 triangle).reverse)
    (encodedTriangle_eq coordinates assembly cell (leaf, sheet, 0))
  have rightRead := congrArg (edgeAt 0 1) (encodedTriangle_eq coordinates assembly cell (leaf, sheet, 1))
  exact ⟨left, right, rightRead.trans
    ((mappedDiagonal_opposite quad (identified.cellMap cell)).trans leftRead.symm)⟩

/-- The diagonal contact retains the two original source indices and ordered corners. -/
public theorem diagonalContact_sources (coordinates : Coordinates refined) (assembly : Incidence meshes)
    (cell : Fin faces.regulars.length) (leaf : Fin (coordinates.get cell).count) (sheet : Fin degree.value) :
    let contact := diagonalContact coordinates assembly cell leaf sheet
    let mesh := refined.mesh cell
    let saved := coordinates.get cell
    (contact.left, contact.right) =
      (⟨assembly.encode cell (Mesh.Coordinates.encode mesh saved (leaf, sheet, 0)), 2, 0⟩,
        ⟨assembly.encode cell (Mesh.Coordinates.encode mesh saved (leaf, sheet, 1)), 0, 1⟩) := (rfl)

variable {coordinates : Coordinates refined} {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start stage : Nat} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}

namespace LeafPrimitives

/-- The actual ordinary leaf diagonal has exactly zero primitive mismatch.

Both bounded face occurrences read the same existing full mixed
primitive at its original cell, leaf, sheet and common stage. Their
signed increments cancel before any sewing error budget is used.
-/
public theorem diagonal_mismatch (primitives : LeafPrimitives rows models stage) (assembly : Incidence meshes)
    (cell : Fin faces.regulars.length) (leaf : Fin (coordinates.get cell).count) (sheet : Fin degree.value) :
    (diagonalContact coordinates assembly cell leaf sheet).mismatch (primitives.cornerValues assembly) = 0 := by
  let contact := diagonalContact coordinates assembly cell leaf sheet
  let span := contact.left.project assembly.triangulation.faces
  let beginning := vertices.coordinate span.start
  let finish := vertices.coordinate span.finish
  let first := primitives.facePolynomial assembly contact.left.source
  let last := primitives.facePolynomial assembly contact.right.source
  let shared := primitives.polynomialAt cell leaf sheet
  have edgeRead := diagonalContact_sources coordinates assembly cell leaf sheet
  have leftRead := congrArg (fun pair : SourceEdge assembly.count × SourceEdge assembly.count => pair.1.source)
    edgeRead
  have rightRead := congrArg (fun pair : SourceEdge assembly.count × SourceEdge assembly.count => pair.2.source)
    edgeRead
  have firstRead : first = shared :=
    (congrArg (primitives.facePolynomial assembly) leftRead).trans
      (primitives.facePolynomial_encode assembly cell (leaf, sheet, 0))
  have lastRead : last = shared :=
    (congrArg (primitives.facePolynomial assembly) rightRead).trans
      (primitives.facePolynomial_encode assembly cell (leaf, sheet, 1))
  let increment (value : CoefficientPolynomial) := value.eval finish - value.eval beginning
  have sharedRead := congrArg (fun value => normSq (increment first - increment value))
    (lastRead.trans firstRead.symm)
  exact (primitives.contact_mismatch assembly contact).trans
    (sharedRead.trans ((congrArg normSq (Gaussian.Basic.sub_self (increment first))).trans normSq_zero))

end LeafPrimitives

end PuncturedFaces.CellMeshes.Refinement.Coordinates

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
