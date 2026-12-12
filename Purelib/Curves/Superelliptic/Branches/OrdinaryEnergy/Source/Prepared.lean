module

import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform.Family
public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform
public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source
import Purelib.Curves.Superelliptic.Branches.MeshCoords.InverseModel

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Ordinary energy loss on the actual source-paid refined assembly -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)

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
  {rows : curve.RowPolynomials coefficients}

open Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Integration.Energy
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy (PreparedTriangle)

namespace LeafPrimitives

variable {polynomial : CoefficientPolynomial} {box : Box} {primitive : DensePrimitive polynomial box}
  {center reading : Canonical} {radius epsilon : Rational} {floor : Nat}

set_option cleanup.letToHave false in
/-- Source-paid ordinary masks spend at most half of the saved child's energy.

All ordinary models are the actual entries prepared on the new depth.
Their original source identities follow from their constructor. The
lower bound works for any mask on that exact assembly.
-/
public theorem source_paid_child_energy_lower (child : PreparedTriangle primitive center radius epsilon reading)
    (paid : InverseSources.EnergyPayments rows sources (child.lossRequest faces.regulars.length) floor)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) (ready : paid.depth ≤ chosenDepth)
    (primitives : LeafPrimitives rows
      (prepareLeafModels degree cells chosenDepth refined coordinates sources ordered current start) stage)
    (keep : Fin assembly.count → Bool) (table : Fin assembly.count → PrimitiveValues 3)
    (reads : ∀ index, table index = primitives.cornerValues assembly index) :
    (-(child.paidEnergy / 2)) ≤ sumFin (fun index => if keep index then
      let values := table index
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
        (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)) else 0) := by
  have original := OrdinaryEnergyPayments.source_energy_lower paid primitives assembly ordered ready keep table reads
    (fun cell leaf sheet =>
      prepareLeafModels_source_bounds degree cells chosenDepth refined coordinates sources ordered
        current start cell leaf sheet)
  exact (Arithmetic.neg_le_neg_direct (child.lossRequests_le faces.regulars.length)).trans original

set_option cleanup.letToHave false in
/-- The actual refined affine sum keeps its full contribution while spending the saved child's ordinary payment.

The common pre-mesh request bounds the exact selected mask on the real
prepared leaf bank. Every affine term still reads its own original
mixed primitive and first corner.
-/
public theorem source_paid_child_affine_energy_lower (child : PreparedTriangle primitive center radius epsilon reading)
    (paid : InverseSources.EnergyPayments rows sources (child.lossRequest faces.regulars.length) floor)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) (ready : paid.depth ≤ chosenDepth)
    (primitives : LeafPrimitives rows
      (prepareLeafModels degree cells chosenDepth refined coordinates sources ordered current start) stage)
    (keep : Fin assembly.count → Bool) (table : Fin assembly.count → PrimitiveValues 3)
    (reads : ∀ index, table index = primitives.cornerValues assembly index) :
    let reference (cell : Fin faces.regulars.length) :=
      sumFin (fun index => if keep (assembly.encode cell index) then primitives.nativeAffineReference cell index else 0)
    sumFin reference - child.paidEnergy / 2 ≤ sumFin (fun index => if keep index then
      let values := table index
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
        (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)) else 0) := by
  intro reference
  have original := OrdinaryEnergyPayments.source_affine_energy_lower
    paid primitives assembly ordered ready keep table reads
    (fun cell leaf sheet =>
      prepareLeafModels_source_bounds degree cells chosenDepth refined coordinates sources ordered
        current start cell leaf sheet)
  exact (Arithmetic.sub_le_sub_left_direct (child.lossRequests_le faces.regulars.length) (sumFin reference)).trans
    original

end LeafPrimitives
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
