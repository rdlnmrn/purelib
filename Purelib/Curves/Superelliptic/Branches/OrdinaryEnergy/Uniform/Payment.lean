module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform.Payment.Build
import Purelib.Data.Vector.Dependent

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Signed energy bound paid by one original ordinary source cell -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.InverseModel
open Purelib.Roots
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

open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Coordinates refined} {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start stage : Nat} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}

open Rat.Fraction.Order
open Purelib.Integration.Energy

namespace CellEnergyPayment

variable {requested : Rational} {depthFloor : Nat} {cell : Fin faces.regulars.length}

set_option cleanup.letToHave false in
/-- The actual retained source cell pays the computed request when it reaches that spatial depth. -/
public theorem energy_lower (paid : CellEnergyPayment rows models cell requested depthFloor)
    (primitives : LeafPrimitives rows models stage) (assembly : Incidence meshes)
    (ordered : sources.depth ≤ chosenDepth) (ready : paid.depth ≤ chosenDepth)
    (keep : Fin (refined.mesh cell).triangles.length → Bool)
    (table : Fin assembly.count → PrimitiveValues 3)
    (reads : ∀ index, table index = primitives.cornerValues assembly index) :
    (-requested) ≤ Purelib.Algebra.FiniteSum.Fin.sumFin (fun index => if keep index then
      let values := table (assembly.encode cell index)
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
        (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)) else 0) :=
  primitives.native_cell_energy_lower assembly ordered cell paid.2.2 ready paid.2.1.property.1 keep table reads
    (fun leaf sheet => (paid.1.get leaf).get sheet) (fun leaf sheet => (paid.2.1.property.2.2 leaf sheet).1)
    (fun leaf sheet => (paid.2.1.property.2.2 leaf sheet).2)

end CellEnergyPayment
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
