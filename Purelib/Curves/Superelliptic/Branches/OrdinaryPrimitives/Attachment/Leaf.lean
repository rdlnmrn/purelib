module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy.Leaf
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
import Purelib.Topology.Polygon.Stokes.Map
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Original ordinary leaf faces and primitive corners in the attached table -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveFaces (corner corner_map)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Indexed)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Coordinates refined} {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start stage : Nat} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}

open Curve.RowPolynomials (FaceEvaluation)
open Curve.RowPolynomials.FaceEvaluation (Sampling Value Neighborhood)
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive (LeafTriangle)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (NonzeroGaussianVector)

namespace LeafPrimitives

set_option cleanup.letToHave false in
/-- The attached source prefix reads the original signed leaf face and its same three primitive values.

The native row and sheet select one retained whole-leaf primitive. The
ordinary incidence and the cap attachment embed its original triangle at
the same exact consecutive index, retaining the order of its corners.
-/
public theorem attached_leaf_read (primitives : LeafPrimitives rows models stage) (assembly : Incidence meshes)
    {targetVertexCount capCount : Nat} {vertex : Fin vertices.count → Fin targetVertexCount}
    {selected remaining : List (List (Stokes.OrientedEdge vertices.count))}
    {capTriangles : Fin capCount → List (Stokes.OrientedTriangle targetVertexCount)}
    (family : FamilyPreparation assembly.triangulation vertex selected remaining capCount capTriangles)
    (indexed : (row : Fin capCount) → Indexed (capTriangles row))
    (capValues : (row : Fin capCount) → Fin (capTriangles row).length → PrimitiveValues 3)
    (cell : Fin faces.regulars.length) (position : Mesh.Coordinates.FaceIndex (coordinates.get cell)) :
    let localIndex := Mesh.Coordinates.encode (refined.mesh cell) (coordinates.get cell) position
    let triangle := (refined.mesh cell).triangulation.faces localIndex
    let attached := FamilyPreparation.sourceIndex assembly.count capCount family (assembly.encode cell localIndex)
    family.attachment.indexed.faces attached = VertexSewing.OrientedTriangle.map vertex
      (VertexSewing.OrientedTriangle.map (identified.cellMap cell) triangle) ∧
    ∀ slot, (family.cornerValues (primitives.cornerValues assembly) capValues attached) slot =
      (primitives.polynomialAt cell position.1 position.2.1).eval
        ((refined.mesh cell).vertices.coordinate (corner triangle slot)) := by
  let mesh := refined.mesh cell
  let localIndex := Mesh.Coordinates.encode mesh (coordinates.get cell) position
  let triangle := mesh.triangulation.faces localIndex
  let source := assembly.encode cell localIndex
  let mapped := VertexSewing.OrientedTriangle.map (identified.cellMap cell) triangle
  have sourceRead : assembly.triangulation.faces source = mapped :=
    (assembly.faces_encode cell localIndex).trans
      ((congrArg (fun current => current.faces localIndex) (meshes.get_eq cell)).trans
        (mesh.triangulation.map_faces (identified.cellMap cell) localIndex))
  refine ⟨(FamilyPreparation.source_face assembly.count capCount family indexed source).trans
    (congrArg (VertexSewing.OrientedTriangle.map vertex) sourceRead), ?_⟩
  intro slot
  have attachedRead := family.cornerValues_ordinary (primitives.cornerValues assembly) capValues source
  have polyRead := primitives.facePolynomial_encode assembly cell position
  let originalCoordinate : Canonical := mesh.vertices.coordinate (corner triangle slot)
  have cornerRead : vertices.coordinate (corner (assembly.triangulation.faces source) slot) = originalCoordinate :=
    (congrArg (fun face => vertices.coordinate (corner face slot)) sourceRead).trans
      ((congrArg vertices.coordinate (corner_map (identified.cellMap cell) triangle slot)).trans
        (identified.cellMap_coordinate cell (corner triangle slot)).symm)
  have slotRead := primitives.cornerValues_at assembly source slot
  exact (congrArg (fun values : PrimitiveValues 3 => values slot) attachedRead).trans
    (slotRead.trans (congrArg₂ (fun (polynomial : CoefficientPolynomial) point => polynomial.eval point)
      polyRead cornerRead))

set_option cleanup.letToHave false in
/-- Identify the actual attached face and primitive values of the selected paid positive leaf.

The paid triangle is indexed by the primitive already stored at this
original row, physical sheet and common stage. The ordinary and cap
inclusions retain the exact selected face and its ordered corner values.
-/
public theorem paid_leaf_attached_read (primitives : LeafPrimitives rows models stage) (assembly : Incidence meshes)
    {targetVertexCount capCount : Nat} {vertex : Fin vertices.count → Fin targetVertexCount}
    {selected remaining : List (List (Stokes.OrientedEdge vertices.count))}
    {capTriangles : Fin capCount → List (Stokes.OrientedTriangle targetVertexCount)}
    (family : FamilyPreparation assembly.triangulation vertex selected remaining capCount capTriangles)
    (indexed : (row : Fin capCount) → Indexed (capTriangles row))
    (capValues : (row : Fin capCount) → Fin (capTriangles row).length → PrimitiveValues 3)
    (cell : Fin faces.regulars.length) {nonzero : NonzeroGaussianVector coefficients}
    {prepared : FaceEvaluation rows nonzero _ (refined.mesh cell) (coordinates.get cell)}
    {sourcePolynomial : CoefficientPolynomial} {observation : Nat}
    {sampled : Sampling prepared sourcePolynomial observation} {value : Value prepared sourcePolynomial sampled}
    {cap : Rational} (neighborhood : Neighborhood prepared sourcePolynomial sampled value cap)
    {localBox : Box} {radius epsilon : Rational} {reading : Canonical}
    (saved : LeafTriangle
      ((((primitives.get cell).get (Mesh.Coordinates.firstRow (refined.mesh cell)
        (coordinates.get cell))).get sampled.physicalSheet).primitive)
      localBox prepared.point radius epsilon reading) :
    let attached := FamilyPreparation.sourceIndex assembly.count capCount family
      (assembly.encode cell neighborhood.faceIndex)
    family.attachment.indexed.faces attached = VertexSewing.OrientedTriangle.map vertex
      (VertexSewing.OrientedTriangle.map (identified.cellMap cell) neighborhood.triangle) ∧
    ∀ slot, (family.cornerValues (primitives.cornerValues assembly) capValues attached) slot =
      saved.1.val.value.eval ((refined.mesh cell).vertices.coordinate (corner neighborhood.triangle slot)) := by
  let mesh := refined.mesh cell
  let position : Mesh.Coordinates.FaceIndex (coordinates.get cell) :=
    ⟨Mesh.Coordinates.firstRow mesh (coordinates.get cell), sampled.physicalSheet, 0⟩
  let embed := fun index => FamilyPreparation.sourceIndex assembly.count capCount family (assembly.encode cell index)
  have faceRead : neighborhood.faceIndex = Mesh.Coordinates.encode mesh (coordinates.get cell) position :=
    neighborhood.faceIndex_eq
  have triangleRead := neighborhood.triangle_eq.trans (congrArg mesh.triangulation.faces faceRead)
  have attachedRead := congrArg embed faceRead
  have read := primitives.attached_leaf_read assembly family indexed capValues cell position
  let map := fun triangle => VertexSewing.OrientedTriangle.map vertex
    (VertexSewing.OrientedTriangle.map (identified.cellMap cell) triangle)
  have geometry := (congrArg family.attachment.indexed.faces attachedRead).trans
    (read.1.trans (congrArg map triangleRead.symm))
  refine ⟨geometry, ?_⟩
  intro slot
  let evaluate := fun (polynomial : CoefficientPolynomial) triangle =>
    polynomial.eval (mesh.vertices.coordinate (corner triangle slot))
  exact (congrArg (fun index => (family.cornerValues (primitives.cornerValues assembly) capValues index) slot)
    attachedRead).trans ((read.2 slot).trans (congrArg₂ evaluate saved.1.property.1.symm triangleRead.symm))

end LeafPrimitives
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
