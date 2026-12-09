module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence
public import Purelib.RootIsolation.Power.MeshCoords
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Topology.Polygon.Stokes.Map
import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin.Family

/-! One original leaf-inverse bank per retained ordinary cell supports
queries of the same assembled source faces. No mesh or move is rebuilt. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.RootIsolation.Power.Frame.Preparation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

variable {chosenDepth sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

namespace PuncturedFaces.CellMeshes.Refinement

/-- One actual retained per-leaf inverse bank for every original bounded ordinary cell. -/
@[expose] public def Coordinates (refined : Refinement cells chosenDepth) : Type 3 :=
  DependentVector fun cell : Fin faces.regulars.length =>
    Mesh.Coordinates (refined.mesh cell)

/-- Materialize the original per-leaf banks once on the supplied retained fine cell meshes. -/
public def prepareCoordinates (refined : Refinement cells chosenDepth) : Coordinates refined :=
  DependentVector.ofFn fun cell : Fin faces.regulars.length =>
    let mesh := refined.mesh cell
    Region.Budget.Mesh.prepareCoordinates _ mesh

namespace Coordinates

/-- Read the same original bank at a bounded ordinary cell without preparing any inverse. -/
@[expose] public def get {refined : Refinement cells chosenDepth} (retained : Coordinates refined)
    (cell : Fin faces.regulars.length) :
    Mesh.Coordinates (refined.mesh cell) := DependentVector.get retained cell

variable (refined : Refinement cells chosenDepth) {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

/-- A query of the original assembled source face retains its decoded cell's actual point tuple. -/
@[expose] public def FaceQuery (retained : Coordinates refined)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence meshes)
    (index : Fin assembly.count) (outer inner : Fraction.Rational)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) : Type 1 :=
  let cell := (assembly.decode index).1
  Mesh.Coordinates.FaceQuery _ (refined.mesh cell) (retained.get cell)
    (assembly.localIndex index) outer inner outerUnit innerUnit

/-- Prepare one assembled source-face point from its same retained cell and leaf-inverse bank. -/
public def prepareFace (retained : Coordinates refined)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence meshes)
    (index : Fin assembly.count) (outer inner : Fraction.Rational)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    FaceQuery refined retained assembly index outer inner outerUnit innerUnit :=
  let position := assembly.decode index
  let cell := position.1
  let localIndex := Fin.cast (assembly.sizes_eq cell) position.2
  let mesh := refined.mesh cell
  let coordinates := DependentVector.get retained cell
  Mesh.Coordinates.prepareFace _ mesh coordinates localIndex outer inner outerUnit innerUnit

/-- The actual source face is the same original leaf, sheet and triangle-half face mapped to common vertices. -/
public theorem triangle_eq (retained : Coordinates refined)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence meshes)
    (index : Fin assembly.count) (outer inner : Fraction.Rational)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1)
    (query : FaceQuery refined retained assembly index outer inner outerUnit innerUnit) :
    assembly.triangulation.faces index = VertexSewing.OrientedTriangle.map
      (identified.cellMap (assembly.decode index).1)
      ((((retained.get (assembly.decode index).1).leaf (refined.mesh (assembly.decode index).1)
        query.position.1).2.quadrilateralAt query.position.2.1).face query.position.2.2) := by
  let cell := (assembly.decode index).1
  have mapped := congrArg
    (fun mesh : Stokes.Triangulation vertices.count (refined.mesh cell).triangles.length =>
      mesh.faces (assembly.localIndex index)) (meshes.get_eq cell)
  have original := (refined.mesh cell).triangulation.map_faces
    (identified.cellMap cell) (assembly.localIndex index)
  have leaf := Mesh.Coordinates.FaceQuery.triangle_eq query
  exact (assembly.faces_eq index).trans
    (mapped.trans (original.trans (congrArg
      (VertexSewing.OrientedTriangle.map (identified.cellMap cell)) leaf)))

end Coordinates

end PuncturedFaces.CellMeshes.Refinement

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
