module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.PairedTriangle
import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Paired primitive area on the original ordinary source faces -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Basic.Canonical (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Polygon.Stokes (PrimitivePoint triangleWedgeArea)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveFaces (corner)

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
  {current start firstStage lastStage : Nat}
  {firstCoefficients lastCoefficients : GaussianVector curve.differentialDimension}
  {firstRows : curve.RowPolynomials firstCoefficients} {lastRows : curve.RowPolynomials lastCoefficients}
  {models : LeafModels coordinates sources current start}

namespace LeafPrimitives

set_option cleanup.letToHave false in
/-- Both original ordinary primitive rows satisfy the paired wedge bound on one assembled face.

The original incidence reads both sets of corner values in the same order.
Its native leaf and sheet select the two retained primitive polynomials,
and the shared model domain supplies all three containment proofs.
-/
public theorem pairedFaceArea_le
    (left : LeafPrimitives firstRows models firstStage) (right : LeafPrimitives lastRows models lastStage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) (index : Fin assembly.count) :
    let cell := (assembly.decode index).1
    let position := Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell) (assembly.localIndex index)
    let first := (((left.get cell).get position.1).get position.2.1).primitive
    let last := (((right.get cell).get position.1).get position.2.1).primitive
    let point (slot : Fin 3) := vertices.coordinate (corner (assembly.triangulation.faces index) slot)
    let leftValues := left.cornerValues assembly index
    let rightValues := right.cornerValues assembly index
    let pair (slot : Fin 3) : PrimitivePoint := ⟨leftValues slot, rightValues slot⟩
    normSq (triangleWedgeArea (pair 0) (pair 1) (pair 2)) ≤
      first.pairedTriangleAllowance last (point 0) (point 1) (point 2) := by
  intro cell position first last point leftValues rightValues pair
  have inside (slot : Fin 3) := models.assembled_corner_inside assembly ordered index slot
  let make (first last : Canonical) : PrimitivePoint := ⟨first, last⟩
  have read (slot : Fin 3) : pair slot = ⟨first.value.eval (point slot), last.value.eval (point slot)⟩ :=
    congrArg₂ make (left.cornerValues_at assembly index slot) (right.cornerValues_at assembly index slot)
  rw [read 0, read 1, read 2]
  exact first.pairedTriangleArea_le last (inside 0) (inside 1) (inside 2) (inside 0) (inside 1) (inside 2)

end LeafPrimitives
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
