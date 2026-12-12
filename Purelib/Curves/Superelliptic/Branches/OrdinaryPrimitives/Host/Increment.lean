module

import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Signed primitive increments on the original ordinary host -/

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
open Mesh.EdgeBank.Exterior (LiftedWord)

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

namespace LeafPrimitives

set_option cleanup.letToHave false in
/-- The source face's polynomial is the paid primitive of its original host. -/
public theorem facePolynomial_host (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (cell : Fin faces.regulars.length)
    {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge) :
    let source := sourceOfHost refined assembly cell host
    primitives.facePolynomial assembly source.source = (primitives.atHost cell host).primitive.value := by
  let position := coordinates.hostPosition cell host
  let mesh := refined.mesh cell
  let face := fun localFace => primitives.facePolynomial assembly (assembly.encode cell localFace)
  have native : Mesh.Coordinates.encode mesh (coordinates.get cell) position = host.owner.position :=
    Mesh.Coordinates.encode_decode mesh (coordinates.get cell) host.owner.position
  exact (congrArg face native).symm.trans (primitives.facePolynomial_encode assembly cell position)

set_option cleanup.letToHave false in
/-- The attached ordinary source increment reads the paid primitive on its native fine host.

The original host's triangle selects the same paid leaf and lifted sheet.
Its two native endpoints retain the original signed order under the common
vertex inclusion.
-/
public theorem host_increment (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (cell : Fin faces.regulars.length)
    {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge) :
    let source := sourceOfHost refined assembly cell host
    let polynomial := (primitives.atHost cell host).primitive.value
    let point := (refined.mesh cell).vertices.coordinate
    source.increment (primitives.cornerValues assembly) =
      polynomial.eval (point host.edge.finish) - polynomial.eval (point host.edge.start) := by
  let source := sourceOfHost refined assembly cell host
  let mesh := refined.mesh cell
  have polynomial := primitives.facePolynomial_host assembly cell host
  let projected := source.project assembly.triangulation.faces
  let read (edge : Stokes.OrientedEdge vertices.count) :=
    (vertices.coordinate edge.start, vertices.coordinate edge.finish)
  have points :
      read projected = (mesh.vertices.coordinate host.edge.start, mesh.vertices.coordinate host.edge.finish) :=
    (congrArg read (sourceOfHost_project refined assembly cell host)).trans (congrArg₂ Prod.mk
      (identified.cellMap_coordinate cell host.edge.start).symm
      (identified.cellMap_coordinate cell host.edge.finish).symm)
  let current := primitives.facePolynomial assembly source.source
  let target := (primitives.atHost cell host).primitive.value
  let p0 := vertices.coordinate projected.start
  let p1 := vertices.coordinate projected.finish
  let q0 := mesh.vertices.coordinate host.edge.start
  let q1 := mesh.vertices.coordinate host.edge.finish
  have p0Read : p0 = q0 := congrArg Prod.fst points
  have p1Read : p1 = q1 := congrArg Prod.snd points
  have startValue : current.eval p0 = target.eval q0 :=
    congrArg₂ (fun (value : CoefficientPolynomial) (point : Canonical) => value.eval point) polynomial p0Read
  have finishValue : current.eval p1 = target.eval q1 :=
    congrArg₂ (fun (value : CoefficientPolynomial) (point : Canonical) => value.eval point) polynomial p1Read
  have readIncrement : source.increment (primitives.cornerValues assembly) = current.eval p1 - current.eval p0 :=
    primitives.source_increment assembly source
  exact readIncrement.trans (congrArg₂ (fun first last : Canonical => last - first) startValue finishValue)

end LeafPrimitives

end PuncturedFaces.CellMeshes.Refinement.Coordinates

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
