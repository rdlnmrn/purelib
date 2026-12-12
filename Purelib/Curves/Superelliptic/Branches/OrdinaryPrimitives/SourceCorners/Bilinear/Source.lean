module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners.Bilinear.Preparation
import Purelib.Curves.Superelliptic.Branches.MeshCoords.InverseModel

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # The fixed original source payment bounds the original ordinary paired area -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Curve.RowPolynomials (BoundaryPrimitive)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Polygon.Stokes (PrimitivePoint triangleWedgeArea)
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
  {current start firstStage lastStage : Nat}
  {firstCoefficients lastCoefficients : GaussianVector curve.differentialDimension}
  {firstRows : curve.RowPolynomials firstCoefficients} {lastRows : curve.RowPolynomials lastCoefficients}
  {models : LeafModels coordinates sources current start}

namespace LeafPrimitives

set_option cleanup.letToHave false in
/-- The exact source payment bounds the original paired area on its later ordinary mesh.

Both primitive rows use the given original leaf models. The source
ambient and half-clearance readbacks identify those models with the
original fixed source bank that selected the common depth.
-/
public theorem pairedArea_lt_of_sources
    (left : LeafPrimitives firstRows models firstStage) (right : LeafPrimitives lastRows models lastStage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) {target : Rational} {floor : Nat}
    (paid : sources.PairedAreaPreparation firstRows lastRows target floor)
    (ready : paid.2.2.val ≤ chosenDepth) (positive : 0 < target) :
    let model (cell : Fin faces.regulars.length) (leaf : Fin (coordinates.get cell).count)
        (sheet : Fin degree.value) := (((models.get cell).get leaf).get sheet).2.val
    (∀ cell leaf sheet, (model cell leaf sheet).source.1.val = (sources.get cell).2.1.ambient ∧
      (model cell leaf sheet).region.bound = (faces.regularAt cell).clearance.bound / 2) →
    let paired (index : Fin assembly.count) (slot : Fin 3) : PrimitivePoint :=
      ⟨left.cornerValues assembly index slot, right.cornerValues assembly index slot⟩
    Gaussian.Norm.Basic.normSq (sumFin fun index =>
      triangleWedgeArea (paired index 0) (paired index 1) (paired index 2)) < target := by
  intro model owned paired
  have firstRead := congrArg Prod.fst paid.1.property.symm
  have lastRead := congrArg Prod.snd paid.1.property.symm
  have fit (cell : Fin faces.regulars.length) (leaf : Fin (coordinates.get cell).count) (sheet : Fin degree.value) :
      let retained := model cell leaf sheet
      let bounds := BoundaryPrimitive.prepareDerivativeBounds retained
      max (BoundaryPrimitive.valueCeiling firstRows retained.aligned.domain.2.val bounds.inverseUpper)
        (BoundaryPrimitive.valueCeiling lastRows retained.aligned.domain.2.val bounds.inverseUpper) ≤ paid.1.val.1 ∧
      max (4 * PowerSum.derivativeBound firstRows.val retained.aligned.domain.2.val bounds.inverseUpper bounds.bound)
        (4 * PowerSum.derivativeBound lastRows.val retained.aligned.domain.2.val bounds.inverseUpper bounds.bound) ≤
        paid.1.val.2 := by
    let source := (sources.get cell).2.1
    let retained := model cell leaf sheet
    have read := owned cell leaf sheet
    have half := read.2.trans source.halfData.property.1.symm
    have first := BoundaryPrimitive.source_ceilings firstRows retained source.ambient source.half read.1 half
    have last := BoundaryPrimitive.source_ceilings lastRows retained source.ambient source.half read.1 half
    have cellPaid := sources.pairedCeilingsAt_le firstRows lastRows cell
    let firstCap := BoundaryPrimitive.sourceCeilings firstRows source.ambient source.half
    let lastCap := BoundaryPrimitive.sourceCeilings lastRows source.ambient source.half
    have firstSlope := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (first.2.trans (Basic.le_max_left firstCap.2 lastCap.2)) (by decide : (0 : Rational) ≤ 4)
    have lastSlope := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (last.2.trans (Basic.le_max_right firstCap.2 lastCap.2)) (by decide : (0 : Rational) ≤ 4)
    have firstValue := first.1.trans (Basic.le_max_left firstCap.1 lastCap.1)
    have lastValue := last.1.trans (Basic.le_max_right firstCap.1 lastCap.1)
    exact ⟨(Basic.max_le firstValue lastValue).trans (cellPaid.1.trans_eq firstRead),
      (Basic.max_le firstSlope lastSlope).trans (cellPaid.2.trans_eq lastRead)⟩
  exact left.pairedArea_lt_of_modelBounds right assembly ordered paid.2 ready positive
    (fun cell leaf sheet => (fit cell leaf sheet).1) (fun cell leaf sheet => (fit cell leaf sheet).2)

set_option cleanup.letToHave false in
/-- The actual original prepared leaf models discharge the source ownership of both primitive rows. -/
public theorem pairedArea_lt_prepared
    (coordinates : Coordinates refined) (sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial
      constants ceiling) (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth)
    (current start firstStage lastStage : Nat) {target : Rational} {floor : Nat}
    (paid : sources.PairedAreaPreparation firstRows lastRows target floor)
    (ready : paid.2.2.val ≤ chosenDepth) (positive : 0 < target) :
    let prepared := prepareLeafModels degree cells chosenDepth refined coordinates sources ordered current start
    ∀ (left : LeafPrimitives firstRows prepared firstStage) (right : LeafPrimitives lastRows prepared lastStage),
      let paired (index : Fin assembly.count) (slot : Fin 3) : PrimitivePoint :=
        ⟨left.cornerValues assembly index slot, right.cornerValues assembly index slot⟩
      Gaussian.Norm.Basic.normSq (sumFin fun index =>
        triangleWedgeArea (paired index 0) (paired index 1) (paired index 2)) < target := by
  intro prepared left right paired
  exact left.pairedArea_lt_of_sources right assembly ordered paid ready positive
    (prepareLeafModels_source_bounds degree cells chosenDepth refined coordinates sources ordered current start)

end LeafPrimitives
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
