module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.Data.Fin.Family
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # The mixed primitive corner readings of the original ordinary source faces -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceEdge SourceContact)
open SewnPrimitiveFaces (corner corner_map)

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
  {coordinates : Coordinates refined} {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start stage : Nat} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}

namespace LeafPrimitives

/-- Read the existing dense primitive polynomial at one original leaf and sheet. -/
@[expose] public def polynomialAt (primitives : LeafPrimitives rows models stage)
    (cell : Fin faces.regulars.length) (leaf : Fin (coordinates.get cell).count) (sheet : Fin degree.value) :
    CoefficientPolynomial :=
  (((primitives.get cell).get leaf).get sheet).primitive.value

/-- Read the primitive polynomial of the original leaf and sheet of an assembled face.

The bounded source face chooses the same original cell and native triangle.
Both halves of its retained leaf and sheet use one saved primitive.
-/
@[expose] public def facePolynomial (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (index : Fin assembly.count) : CoefficientPolynomial :=
  let cell := (assembly.decode index).1
  let position := Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell) (assembly.localIndex index)
  primitives.polynomialAt cell position.1 position.2.1

/-- The encoded source face reads its exact original leaf and sheet polynomial. -/
public theorem facePolynomial_encode (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (cell : Fin faces.regulars.length)
    (position : Mesh.Coordinates.FaceIndex (coordinates.get cell)) :
    primitives.facePolynomial assembly
        (assembly.encode cell (Mesh.Coordinates.encode (refined.mesh cell) (coordinates.get cell) position)) =
      primitives.polynomialAt cell position.1 position.2.1 := by
  let localFace := Mesh.Coordinates.encode (refined.mesh cell) (coordinates.get cell) position
  let Owner := Fin.Family.Coordinate faces.regulars.length (sizeAt assembly.sizes)
  let read (owner : Owner) :=
    let native := Fin.cast (assembly.sizes_eq owner.1) owner.2
    let nativePosition := Mesh.Coordinates.decode (refined.mesh owner.1) (coordinates.get owner.1) native
    primitives.polynomialAt owner.1 nativePosition.1 nativePosition.2.1
  let native := Fin.cast (assembly.sizes_eq cell) (Fin.cast (assembly.sizes_eq cell).symm localFace)
  have nativeRead : native = localFace := Fin.ext rfl
  have decoded : Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell) native = position :=
    (congrArg (Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell)) nativeRead).trans
      (Mesh.Coordinates.decode_encode (refined.mesh cell) (coordinates.get cell) position)
  exact (congrArg read (assembly.decode_encode cell localFace)).trans
    (congrArg (fun decodedPosition => primitives.polynomialAt cell decodedPosition.1 decodedPosition.2.1) decoded)

/-- Evaluate each source face's same retained primitive at its three original corners.

The bounded face remains the source of both the primitive and all corner
indices. The resulting table can be read by the finite sewing operations.
-/
public def cornerValues (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (index : Fin assembly.count) : PrimitiveValues 3 :=
  let polynomial := primitives.facePolynomial assembly index
  let triangle := assembly.triangulation.faces index
  vectorOfFn fun slot => polynomial.eval (vertices.coordinate (corner triangle slot))

/-- Read the original primitive sample at one bounded corner of the same source face. -/
public theorem cornerValues_at (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (index : Fin assembly.count) (slot : Fin 3) :
    (primitives.cornerValues assembly index) slot =
      (primitives.facePolynomial assembly index).eval (vertices.coordinate (corner (assembly.triangulation.faces index)
        slot)) := by
  let evaluate (slot : Fin 3) := (primitives.facePolynomial assembly index).eval
    (vertices.coordinate (corner (assembly.triangulation.faces index) slot))
  change (vectorOfFn evaluate).get slot = evaluate slot
  exact vectorOfFn_apply evaluate slot

/-- The assembled corner at a native face reads that same leaf polynomial at the native coordinate.

The original cell embedding supplies the face address and preserves both
the native corner index and its physical coordinate.
-/
public theorem cornerValues_encode_at (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (cell : Fin faces.regulars.length)
    (index : Fin (refined.mesh cell).triangles.length) (slot : Fin 3) :
    let native := refined.mesh cell
    let position := Mesh.Coordinates.decode native (coordinates.get cell) index
    let point := native.vertices.coordinate (corner (native.triangulation.faces index) slot)
    (primitives.cornerValues assembly (assembly.encode cell index)) slot =
      (primitives.polynomialAt cell position.1 position.2.1).eval point := by
  intro native position point
  let original := assembly.encode cell index
  let triangle := native.triangulation.faces index
  have owner := (assembly.faces_encode cell index).trans
    ((congrArg (fun mesh => mesh.faces index) (meshes.get_eq cell)).trans
      (native.triangulation.map_faces (identified.cellMap cell) index))
  have coordinateRead : vertices.coordinate (corner (assembly.triangulation.faces original) slot) = point :=
    (congrArg (fun face => vertices.coordinate (corner face slot)) owner).trans
      ((congrArg vertices.coordinate (corner_map (identified.cellMap cell) triangle slot)).trans
        (identified.cellMap_coordinate cell (corner triangle slot)).symm)
  have encoded := Mesh.Coordinates.encode_decode native (coordinates.get cell) index
  have polynomial : primitives.facePolynomial assembly original =
      primitives.polynomialAt cell position.1 position.2.1 :=
    (congrArg (fun index => primitives.facePolynomial assembly (assembly.encode cell index)) encoded).symm.trans
      (primitives.facePolynomial_encode assembly cell position)
  exact (primitives.cornerValues_at assembly original slot).trans
    (congrArg₂ (fun (p : CoefficientPolynomial) x => p.eval x) polynomial coordinateRead)

/-- One signed source increment is the difference of the same primitive's ordered evaluations. -/
public theorem source_increment (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (source : SourceEdge assembly.count) :
    let edge := source.project assembly.triangulation.faces
    let polynomial := primitives.facePolynomial assembly source.source
    source.increment (primitives.cornerValues assembly) =
      polynomial.eval (vertices.coordinate edge.finish) - polynomial.eval (vertices.coordinate edge.start) := by
  let triangle := assembly.triangulation.faces source.source
  let polynomial := primitives.facePolynomial assembly source.source
  let value (slot : Fin 3) : Canonical := polynomial.eval (vertices.coordinate (corner triangle slot))
  change (vectorOfFn value).get source.last - (vectorOfFn value).get source.first =
    value source.last - value source.first
  exact congrArg₂ (fun finish beginning : Canonical => finish - beginning)
    (vectorOfFn_apply value source.last) (vectorOfFn_apply value source.first)

/-- Add a backward primitive increment as a subtraction of its forward evaluation difference. -/
private theorem add_opposite_increments (firstStart firstFinish lastStart lastFinish : Canonical) :
    (firstFinish - firstStart) + (lastStart - lastFinish) =
      (firstFinish - firstStart) - (lastFinish - lastStart) := by ring1

/-- A contact's mismatch is the gap of both original primitives on its left directed span.

Only the contact's stored projected reversal transports the right
endpoints. Both primitive readings still come from their own bounded face
and original primitive at the shared stage.
-/
public theorem contact_mismatch (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (contact : SourceContact assembly.triangulation.faces) :
    let edge := contact.left.project assembly.triangulation.faces
    let first := primitives.facePolynomial assembly contact.left.source
    let last := primitives.facePolynomial assembly contact.right.source
    let beginning := vertices.coordinate edge.start
    let finish := vertices.coordinate edge.finish
    contact.mismatch (primitives.cornerValues assembly) =
      normSq ((first.eval finish - first.eval beginning) - (last.eval finish - last.eval beginning)) := by
  let edge := contact.left.project assembly.triangulation.faces
  let first := primitives.facePolynomial assembly contact.left.source
  let last := primitives.facePolynomial assembly contact.right.source
  let beginning := vertices.coordinate edge.start
  let finish := vertices.coordinate edge.finish
  have rightRead := congrArg (fun side : Stokes.OrientedEdge vertices.count =>
    last.eval (vertices.coordinate side.finish) - last.eval (vertices.coordinate side.start)) contact.opposite
  have leftIncrement := primitives.source_increment assembly contact.left
  have rightIncrement := (primitives.source_increment assembly contact.right).trans rightRead
  have sum := congrArg₂ (fun left right : Canonical => left + right) leftIncrement rightIncrement
  exact (congrArg normSq sum).trans
    (congrArg normSq (add_opposite_increments (first.eval beginning) (first.eval finish)
      (last.eval beginning) (last.eval finish)))

end LeafPrimitives

end PuncturedFaces.CellMeshes.Refinement.Coordinates

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
