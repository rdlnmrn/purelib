module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform
public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy.Source

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Paying the actual native cell from its pre-mesh source request -/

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
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Integration.Energy
open Curve.RowPolynomials (BoundaryPrimitive)

namespace LeafPrimitives

set_option cleanup.letToHave false in
/-- The actual reanchored model bounds fit inside the same original pre-mesh paid ceilings. -/
private theorem modelBounds_fit (cell : Fin faces.regulars.length) {requested : Rational} {floor : Nat}
    (paid : InverseSources.EnergyRequest rows sources cell requested floor)
    (owned : ∀ leaf sheet,
      let model := (((models.get cell).get leaf).get sheet).2.val
      model.source.1.val = (sources.get cell).2.1.ambient ∧
        model.region.bound = (faces.regularAt cell).clearance.bound / 2) :
    ∀ leaf sheet,
      let model := (((models.get cell).get leaf).get sheet).2.val
      let bounds := BoundaryPrimitive.prepareDerivativeBounds model
      BoundaryPrimitive.valueCeiling rows model.aligned.domain.2.val bounds.inverseUpper ≤ paid.1.val ∧
        PowerSum.derivativeBound rows.val model.aligned.domain.2.val bounds.inverseUpper bounds.bound ≤
          paid.2.1.val := by
  let source := (sources.get cell).2.1
  let model (leaf : Fin (coordinates.get cell).count) (sheet : Fin degree.value) :=
    (((models.get cell).get leaf).get sheet).2.val
  let bounds (leaf : Fin (coordinates.get cell).count) (sheet : Fin degree.value) :=
    BoundaryPrimitive.prepareDerivativeBounds (model leaf sheet)
  have halfRead : source.half = (faces.regularAt cell).clearance.bound / 2 := source.halfData.property.1
  have fit (leaf : Fin (coordinates.get cell).count) (sheet : Fin degree.value) :
      BoundaryPrimitive.valueCeiling rows (model leaf sheet).aligned.domain.2.val
        (bounds leaf sheet).inverseUpper ≤ paid.1.val ∧
      PowerSum.derivativeBound rows.val (model leaf sheet).aligned.domain.2.val
        (bounds leaf sheet).inverseUpper (bounds leaf sheet).bound ≤ paid.2.1.val := by
    have actual := owned leaf sheet
    have fixed := BoundaryPrimitive.source_ceilings rows (model leaf sheet) source.ambient source.half
      actual.1 (actual.2.trans halfRead.symm)
    exact ⟨fixed.1.trans ((Basic.le_max_right _ _).trans_eq paid.1.property.symm),
      fixed.2.trans ((Basic.le_max_right _ _).trans_eq paid.2.1.property.symm)⟩
  exact fit

set_option cleanup.letToHave false in
/-- The pre-mesh request pays the exact fine native mask while keeping all its affine references. -/
public theorem source_cell_affine_energy_lower (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth)
    (cell : Fin faces.regulars.length) {requested : Rational} {floor : Nat}
    (paid : InverseSources.EnergyRequest rows sources cell requested floor) (ready : paid.depth ≤ chosenDepth)
    (keep : Fin (refined.mesh cell).triangles.length → Bool)
    (table : Fin assembly.count → PrimitiveValues 3)
    (reads : ∀ index, table index = primitives.cornerValues assembly index)
    (owned : ∀ leaf sheet,
      let model := (((models.get cell).get leaf).get sheet).2.val
      model.source.1.val = (sources.get cell).2.1.ambient ∧
        model.region.bound = (faces.regularAt cell).clearance.bound / 2) :
    sumFin (fun index => if keep index then primitives.nativeAffineReference cell index else 0) - requested ≤
      sumFin (fun index => if keep index then
      let values := table (assembly.encode cell index)
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
        (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)) else 0) := by
  let bounds (leaf : Fin (coordinates.get cell).count) (sheet : Fin degree.value) :=
    BoundaryPrimitive.prepareDerivativeBounds (((models.get cell).get leaf).get sheet).2.val
  have fit := modelBounds_fit (models := models) cell paid owned
  have nonnegative : 0 ≤ paid.1.val := (Basic.le_max_left _ _).trans_eq paid.1.property.symm
  exact primitives.native_cell_affine_energy_lower assembly ordered cell paid.2.2 ready nonnegative keep table reads
    bounds (fun leaf sheet => (fit leaf sheet).1) (fun leaf sheet => (fit leaf sheet).2)

set_option cleanup.letToHave false in
/-- The retained native cell pays the request selected before constructing its refined leaf bank.

The ambient and half-clearance readbacks refer to that bank's actual
models at the original bounded cell, leaf and sheet indices. The mask
and primitive table keep the unchanged assembled face positions.
-/
public theorem source_cell_energy_lower (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth)
    (cell : Fin faces.regulars.length) {requested : Rational} {floor : Nat}
    (paid : InverseSources.EnergyRequest rows sources cell requested floor) (ready : paid.depth ≤ chosenDepth)
    (keep : Fin (refined.mesh cell).triangles.length → Bool)
    (table : Fin assembly.count → PrimitiveValues 3)
    (reads : ∀ index, table index = primitives.cornerValues assembly index)
    (owned : ∀ leaf sheet,
      let model := (((models.get cell).get leaf).get sheet).2.val
      model.source.1.val = (sources.get cell).2.1.ambient ∧
        model.region.bound = (faces.regularAt cell).clearance.bound / 2) :
    (-requested) ≤ sumFin (fun index => if keep index then
      let values := table (assembly.encode cell index)
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
        (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)) else 0) := by
  let bounds (leaf : Fin (coordinates.get cell).count) (sheet : Fin degree.value) :=
    BoundaryPrimitive.prepareDerivativeBounds (((models.get cell).get leaf).get sheet).2.val
  have fit := modelBounds_fit (models := models) cell paid owned
  have nonnegative : 0 ≤ paid.1.val := (Basic.le_max_left _ _).trans_eq paid.1.property.symm
  exact primitives.native_cell_energy_lower assembly ordered cell paid.2.2 ready nonnegative keep table reads
    bounds (fun leaf sheet => (fit leaf sheet).1) (fun leaf sheet => (fit leaf sheet).2)

end LeafPrimitives
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
