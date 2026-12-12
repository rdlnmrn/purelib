module

import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Attachment.Leaf
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy.LeafStars.Refinement
public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy.Leaf.Stars
public import Purelib.Geometry.Triangles.BoxRefinement.LineCuts
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # The paid leaf lower bound on the complete attached oriented face table -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Algebra.FiniteSum.Rational.Order.Positivity (sumFin_mono)
open Rat.Fraction.Order
open Purelib.Integration.Energy
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Geometry.Triangles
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
/-- Transfer the paid positive leaf and its six certified losses into the actual attached oriented area.

Only the unchanged original leaf occurrence uses the lower bound. Every
other source, cap or appended face contributes its original signed area,
with all three ordered samples from the same attached primitive table.
-/
public theorem paid_leaf_attached_energy_lower (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes)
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
    let point := (refined.mesh cell).vertices.coordinate
    let first := point neighborhood.triangle.first
    let second := point neighborhood.triangle.second
    let third := point neighborhood.triangle.third
    ∀ (refinement : BoxRefinement.Refinement ⟨first, second, third⟩ (saved.starFaces first second third))
      (starMesh : CoordinateTriangulation (saved.starFaces first second third))
      (values : Fin starMesh.vertices.length → Canonical)
      (reads : ∀ vertex, values vertex = saved.1.val.value.eval (starMesh.coordinate vertex))
      (coefficient : Fin (saved.starFaces first second third).length → Canonical)
      (budgets : ∀ (index : Fin (saved.starFaces first second third).length), index.val ≠ 4 →
        let face := starMesh.triangulation.faces index
        AffineTriangle.AffineTriangleErrorCertificate (coefficient index) (starMesh.coordinate face.first)
          (starMesh.coordinate face.second) (starMesh.coordinate face.third)
          (values face.first) (values face.second) (values face.third)),
      let original := FamilyPreparation.sourceIndex assembly.count capCount family
        (assembly.encode cell neighborhood.faceIndex)
      let area (face : Fin family.attachment.triangles.length) :=
        let corners := family.cornerValues (primitives.cornerValues assembly) capValues face
        AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (corners 0))
          (Polygon.energyPrimitivePoint (corners 1)) (Polygon.energyPrimitivePoint (corners 2))
      let inner : Fin (saved.starFaces first second third).length := ⟨4, show 4 < 7 from by decide⟩
      let paid := AffineTriangle.triangleEnergy (fun vertex => Polygon.energyPrimitivePoint (values vertex))
        (starMesh.triangulation.faces inner)
      let loss := sumFin (fun index => if middle : index.val = 4 then 0 else (budgets index middle).totalBudget)
      0 < paid ∧ sumFin (fun face => if face = original then paid - loss else area face) ≤ sumFin area := by
  intro point first second third refinement starMesh values reads coefficient budgets original area inner paid loss
  let native := refined.mesh cell
  let originalPrimitive := ((((primitives.get cell).get (Mesh.Coordinates.firstRow native
    (coordinates.get cell))).get sampled.physicalSheet).primitive)
  have parentNonnegative : 0 ≤ coordinateTriangleArea first second third :=
    ((native.triangle_positive neighborhood.faceIndex).trans_eq
      (congrArg native.vertices.triangleArea neighborhood.triangle_eq.symm)).le
  have readPrimitive (point : Canonical) : saved.1.val.value.eval point = originalPrimitive.value.eval point :=
    congrArg (fun (polynomial : CoefficientPolynomial) => polynomial.eval point) saved.1.property.1
  have originalReads (vertex : Fin starMesh.vertices.length) :
      values vertex = originalPrimitive.value.eval (starMesh.coordinate vertex) :=
    (reads vertex).trans (readPrimitive (starMesh.coordinate vertex))
  have localLower := saved.starMesh_energy_lower first second third refinement parentNonnegative starMesh values
    originalReads coefficient budgets
  have corners := (primitives.paid_leaf_attached_read assembly family indexed capValues cell neighborhood saved).2
  let table := family.cornerValues (primitives.cornerValues assembly) capValues original
  have firstRead : table 0 = originalPrimitive.value.eval first := (corners 0).trans (readPrimitive first)
  have secondRead : table 1 = originalPrimitive.value.eval second := (corners 1).trans (readPrimitive second)
  have thirdRead : table 2 = originalPrimitive.value.eval third := (corners 2).trans (readPrimitive third)
  let sample := fun point => Polygon.energyPrimitivePoint (originalPrimitive.value.eval point)
  have exactArea : area original = AffineTriangle.primitiveTriangleEnergy
      (sample first) (sample second) (sample third) :=
    (congrArg (fun start => AffineTriangle.primitiveTriangleEnergy start
        (Polygon.energyPrimitivePoint (table 1)) (Polygon.energyPrimitivePoint (table 2)))
      (congrArg Polygon.energyPrimitivePoint firstRead)).trans
      (congrArg₂ (AffineTriangle.primitiveTriangleEnergy (sample first))
        (congrArg Polygon.energyPrimitivePoint secondRead) (congrArg Polygon.energyPrimitivePoint thirdRead))
  refine ⟨localLower.1, sumFin_mono _ _ ?_⟩
  intro face
  by_cases same : face = original
  · exact (ite_eq_left same).le.trans (localLower.2.trans_eq
      (exactArea.symm.trans (congrArg area same.symm)))
  · exact (ite_eq_right same).le

end LeafPrimitives
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
