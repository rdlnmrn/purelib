module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives
public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence
public import Purelib.Roots.Power.Mesh.Exterior.Hosts
import Purelib.Roots.Power.Frame.Preparation.Region.Faces.Coordinates
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Polygon.Stokes.Map

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! The paid ordinary primitive on a retained signed host and containment of its original edge. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open PuncturedFaces
open Power.Frame.Preparation.Region.Budget
open Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells chosenDepth}
  {coordinates : CellMeshes.Refinement.Coordinates refined}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients}
  {models : CellMeshes.Refinement.Coordinates.LeafModels coordinates sources current start}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

/-- The retained host's exact original leaf, sheet and triangle half in its saved coordinate bank. -/
@[expose] public def hostPosition (coordinates : Coordinates refined) (cell : Fin faces.regulars.length)
    {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge) : Mesh.Coordinates.FaceIndex (coordinates.get cell) :=
  Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell) host.owner.position

namespace LeafPrimitives

/-- Read the original mixed primitive from the leaf and sheet of the retained host.

The bounded original triangle is decoded once. Both halves of a leaf
and sheet use the same Model and the same primitive at the paid stage.
-/
@[expose] public def atHost {stage : Nat} (primitives : LeafPrimitives rows models stage)
    (cell : Fin faces.regulars.length) {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge) :
    let position := coordinates.hostPosition cell host
    rows.BoundaryPrimitive (((models.get cell).get position.1).get position.2.1).2.val stage :=
  let position := coordinates.hostPosition cell host
  ((primitives.get cell).get position.1).get position.2.1

end LeafPrimitives

namespace LeafModels

/-- The three readbacks of either saved leaf half lie in the original closed leaf. -/
private theorem corner_inside (cell : Fin faces.regulars.length)
    (position : Mesh.Coordinates.FaceIndex (coordinates.get cell)) (slot : Fin 3) :
    let mesh := refined.mesh cell
    let leaf := (coordinates.get cell).leaf mesh position.1
    leaf.1.val.Contains (mesh.vertices.coordinate
      (corner ((leaf.2.quadrilateralAt position.2.1).face position.2.2) slot)) := by
  let mesh := refined.mesh cell
  let leaf := (coordinates.get cell).leaf mesh position.1
  let sheet := position.2.1
  let half := position.2.2
  let triangle := (leaf.2.quadrilateralAt sheet).face half
  let first := mesh.vertices.coordinate triangle.first
  let second := mesh.vertices.coordinate triangle.second
  let third := mesh.vertices.coordinate triangle.third
  have zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1 := ⟨by decide, by decide⟩
  have oneUnit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1 := ⟨by decide, by decide⟩
  have firstRead : Affine.Triangle.point first second third 0 0 = first := Affine.line_zero _ _
  have secondRead : Affine.Triangle.point first second third 1 0 = second :=
    (Affine.Triangle.point_one first second third 0).trans (Affine.line_zero _ _)
  have thirdRead : Affine.Triangle.point first second third 1 1 = third :=
    (Affine.Triangle.point_one first second third 1).trans (Affine.line_one _ _)
  match slot with
  | ⟨0, _⟩ =>
    exact (congrArg leaf.1.val.Contains firstRead).mp
      (Faces.point_inside mesh.vertices leaf.2 sheet half zeroUnit zeroUnit)
  | ⟨1, _⟩ =>
    exact (congrArg leaf.1.val.Contains secondRead).mp
      (Faces.point_inside mesh.vertices leaf.2 sheet half oneUnit zeroUnit)
  | ⟨2, _⟩ =>
    exact (congrArg leaf.1.val.Contains thirdRead).mp
      (Faces.point_inside mesh.vertices leaf.2 sheet half oneUnit oneUnit)
  | ⟨value + 3, bound⟩ => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 value) bound)

include coordinates in
/-- Any two native face corners are separated by at most the original refined leaf squared diameter. -/
public theorem native_corner_distance_le (cell : Fin faces.regulars.length)
    (index : Fin (refined.mesh cell).triangles.length) (first second : Fin 3) :
    let mesh := refined.mesh cell
    let face := mesh.triangulation.faces index
    normSq (mesh.vertices.coordinate (corner face second) - mesh.vertices.coordinate (corner face first)) ≤
      quarterRadius (faces.regularAt cell).cell.box.diagonalSq chosenDepth := by
  let mesh := refined.mesh cell
  let position := Mesh.Coordinates.decode mesh (coordinates.get cell) index
  let leaf := (coordinates.get cell).leaf mesh position.1
  let face := mesh.triangulation.faces index
  let point (slot : Fin 3) := mesh.vertices.coordinate (corner face slot)
  have read := Mesh.Coordinates.face_decode mesh (coordinates.get cell) index
  have inside (slot : Fin 3) : leaf.1.val.Contains (point slot) :=
    (congrArg (fun face => leaf.1.val.Contains (mesh.vertices.coordinate (corner face slot))) read).mpr
      (corner_inside (coordinates := coordinates) cell position slot)
  have diameter := PreparedBoxPartitions.cells_diagonalSq _ _ leaf.1.property
  have exactDiameter := diameter.trans (congrArg (quarterRadius (faces.regularAt cell).cell.box.diagonalSq)
    (refined.depth_eq cell))
  exact (Box.normSq_sub_le_diagonalSq (inside second) (inside first)).trans_eq exactDiameter

/-- Read any original corner of either face in its retained whole-leaf model domain.

The native face decodes to its original row and physical sheet. The same
saved inverse-source depth payment extends the original closed leaf to
its aligned primitive domain, including boundary corners.
-/
public theorem native_corner_inside (models : Coordinates.LeafModels coordinates sources current start)
    (ordered : sources.depth ≤ chosenDepth) (cell : Fin faces.regulars.length)
    (index : Fin (refined.mesh cell).triangles.length) (slot : Fin 3) :
    let mesh := refined.mesh cell
    let position := Mesh.Coordinates.decode mesh (coordinates.get cell) index
    let model := ((models.get cell).get position.1).get position.2.1
    model.2.val.aligned.domain.2.val.Contains (mesh.vertices.coordinate
      (corner (mesh.triangulation.faces index) slot)) := by
  let mesh := refined.mesh cell
  let base := sources.get cell
  let position := Mesh.Coordinates.decode mesh (coordinates.get cell) index
  let model := ((models.get cell).get position.1).get position.2.1
  let leaf := (coordinates.get cell).leaf mesh position.1
  let point := mesh.vertices.coordinate (corner (mesh.triangulation.faces index) slot)
  have native := Mesh.Coordinates.face_decode mesh (coordinates.get cell) index
  have inside : leaf.1.val.Contains point :=
    (congrArg (fun face => leaf.1.val.Contains (mesh.vertices.coordinate (corner face slot))) native).mpr
      (corner_inside (coordinates := coordinates) cell position slot)
  have budgetRead :
      ((cells.get cell).budget.withDepthFloor (cells.get cell).comparison.floor |>.withDepthFloor chosenDepth) =
        base.1.val.withDepthFloor chosenDepth :=
    congrArg (fun budget => budget.withDepthFloor chosenDepth) base.1.property.symm
  exact Mesh.Coordinates.QueryAt.whole_leaf_inside base.2.2 model.2.val
    (model.2.property.trans_eq model.2.val.radius_eq) budgetRead
    ((sources.selection_le_depth cell).trans ordered) point inside

/-- The two original signed host endpoints lie in the exact saved primitive domain.

The retained owner identifies the original directed edge and triangle.
The same uniform inverse-source payment extends original leaf
containment to the aligned square selected by the paid primitive bank.
-/
public theorem host_ends_inside (models : Coordinates.LeafModels coordinates sources current start)
    (ordered : sources.depth ≤ chosenDepth)
    (cell : Fin faces.regulars.length) {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge) :
    let position := coordinates.hostPosition cell host
    let domain := (((models.get cell).get position.1).get position.2.1).2.val.aligned.domain.2.val
    domain.Contains ((refined.mesh cell).vertices.coordinate host.edge.start) ∧
      domain.Contains ((refined.mesh cell).vertices.coordinate host.edge.finish) := by
  let mesh := refined.mesh cell
  let position := coordinates.hostPosition cell host
  let domain := (((models.get cell).get position.1).get position.2.1).2.val.aligned.domain.2.val
  have triangle := mesh.faces_eq host.owner.position
  have inside (slot : Fin 3) : domain.Contains (mesh.vertices.coordinate
      (corner (mesh.triangles[host.owner.position.val]'host.owner.position.isLt) slot)) :=
    (congrArg (fun face => domain.Contains (mesh.vertices.coordinate (corner face slot))) triangle).mp
      (models.native_corner_inside ordered cell host.owner.position slot)
  exact ⟨(congrArg (fun value => domain.Contains (mesh.vertices.coordinate value)) host.owner.start_eq).mp
    (inside host.owner.first),
    (congrArg (fun value => domain.Contains (mesh.vertices.coordinate value)) host.owner.finish_eq).mp
      (inside host.owner.last)⟩

section

open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner_map)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}

set_option cleanup.letToHave false in
/-- The actual ordinary incidence corner lies in the selected model's saved primitive box. -/
public theorem assembled_corner_inside (models : Coordinates.LeafModels coordinates sources current start)
    (assembly : Incidence meshes)
    (ordered : sources.depth ≤ chosenDepth) (index : Fin assembly.count) (slot : Fin 3) :
    let cell := (assembly.decode index).1
    let mesh := refined.mesh cell
    let position := Mesh.Coordinates.decode mesh (coordinates.get cell) (assembly.localIndex index)
    let model := ((models.get cell).get position.1).get position.2.1
    model.2.val.aligned.domain.2.val.Contains
      (vertices.coordinate (corner (assembly.triangulation.faces index) slot)) := by
  let cell := (assembly.decode index).1
  let mesh := refined.mesh cell
  let nativeIndex := assembly.localIndex index
  let native := mesh.triangulation.faces nativeIndex
  have face := (assembly.faces_eq index).trans
    ((congrArg (fun current => current.faces nativeIndex) (meshes.get_eq cell)).trans
      (mesh.triangulation.map_faces (identified.cellMap cell) nativeIndex))
  have same := (congrArg (fun face => vertices.coordinate (corner face slot)) face).trans
    ((congrArg vertices.coordinate (corner_map (identified.cellMap cell) native slot)).trans
      (identified.cellMap_coordinate cell (corner native slot)).symm)
  let position := Mesh.Coordinates.decode mesh (coordinates.get cell) nativeIndex
  let model := ((models.get cell).get position.1).get position.2.1
  let domain := model.2.val.aligned.domain.2.val
  exact (congrArg domain.Contains same).mpr (models.native_corner_inside ordered cell nativeIndex slot)

end

end LeafModels

end PuncturedFaces.CellMeshes.Refinement.Coordinates

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
