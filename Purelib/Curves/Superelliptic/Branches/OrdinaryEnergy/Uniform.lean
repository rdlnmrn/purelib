module

import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy
public import Purelib.Roots.Power.Mesh.EnergyLoss
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Paid uniform energy losses on the exact ordinary source cell of an assembled mesh -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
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
open SewnPrimitiveFaces (corner corner_map)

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
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_sub)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative)
open Purelib.Algebra.FiniteSum.Rational.Order.Positivity (sumFin_mono)
open Purelib.Approximation.Rational.Geometric
open Purelib.Integration.Energy
open InverseModelDerivativeBounds (DerivativeBounds)
open Curve.RowPolynomials (BoundaryPrimitive)

namespace LeafPrimitives

/-- The actual original native face's affine reference from its same mixed polynomial and first corner. -/
@[expose] public def nativeAffineReference (primitives : LeafPrimitives rows models stage)
    (cell : Fin faces.regulars.length) (index : Fin (refined.mesh cell).triangles.length) : Rational :=
  let native := refined.mesh cell
  let position := Mesh.Coordinates.decode native (coordinates.get cell) index
  let mixed := ((primitives.get cell).get position.1).get position.2.1
  let triangle := native.triangulation.faces index
  native.vertices.triangleArea triangle * normSq (mixed.polynomial.eval (native.vertices.coordinate triangle.first))

set_option cleanup.letToHave false in
/-- Preserve the actual native affine references while paying the common uniform loss on a mask.

The original assembled table supplies all three signed values. The
references use the same physical primitives and native face coordinates.
-/
public theorem native_cell_affine_energy_lower (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes)
    (ordered : sources.depth ≤ chosenDepth) (cell : Fin faces.regulars.length)
    {coefficientBound derivativeBound requested : Rational} {energyStart : Nat}
    (paid : Mesh.EnergyLossRequest (faces.regularAt cell).cell.box degree coefficientBound derivativeBound
      requested energyStart) (later : paid.2.stage ≤ chosenDepth)
    (coefficientNonnegative : 0 ≤ coefficientBound)
    (keep : Fin (refined.mesh cell).triangles.length → Bool)
    (table : Fin assembly.count → PrimitiveValues 3)
    (reads : ∀ index, table index = primitives.cornerValues assembly index) :
    let native := refined.mesh cell
    let Leaf := Fin (coordinates.get cell).count
    let model (leaf : Leaf) (sheet : Fin degree.value) := (((models.get cell).get leaf).get sheet).2.val
    ∀ (bounds : ∀ leaf sheet, DerivativeBounds (BoundaryPrimitive.alignedClearance (model leaf sheet))
          (model leaf sheet).aligned.model)
      (_value : ∀ leaf sheet, BoundaryPrimitive.valueCeiling rows (model leaf sheet).aligned.domain.2.val
        (bounds leaf sheet).inverseUpper ≤ coefficientBound)
      (_derivative : ∀ leaf sheet, PowerSum.derivativeBound rows.val (model leaf sheet).aligned.domain.2.val
        (bounds leaf sheet).inverseUpper (bounds leaf sheet).bound ≤ derivativeBound),
      let energy (index : Fin native.triangles.length) :=
        let values := table (assembly.encode cell index)
        AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
          (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2))
      sumFin (fun index => if keep index then primitives.nativeAffineReference cell index else 0) - requested ≤
        sumFin (fun index => if keep index then energy index else 0) := by
  intro native Leaf model bounds ceiling slope energy
  let diameter := quarterRadius (faces.regularAt cell).cell.box.diagonalSq chosenDepth
  have diameterNonnegative : 0 ≤ diameter := quarterRadius_nonneg
    (faces.regularAt cell).cell.box.diagonalSq_nonneg _
  let charge := paid.1.val * diameter * (2 * coefficientBound + 3)
  have unit := paid.1.property.2.1.le
  have chargeNonnegative : 0 ≤ charge := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct unit diameterNonnegative)
    (add_nonneg (Arithmetic.mul_nonneg_direct (by decide) coefficientNonnegative) (by decide))
  have pointwise (index : Fin native.triangles.length) :
      primitives.nativeAffineReference cell index - charge ≤ energy index := by
    let position := Mesh.Coordinates.decode native (coordinates.get cell) index
    let mixed := ((primitives.get cell).get position.1).get position.2.1
    let inverseBounds := bounds position.1 position.2.1
    let triangle := native.triangulation.faces index
    let point (slot : Fin 3) := native.vertices.coordinate (corner triangle slot)
    let original := assembly.encode cell index
    let values := table original
    have cornerRead (slot : Fin 3) : values slot = mixed.primitive.value.eval (point slot) :=
      (congrArg (fun entry : PrimitiveValues 3 => entry slot) (reads original)).trans
        (primitives.cornerValues_encode_at assembly cell index slot)
    have inside (slot : Fin 3) := models.native_corner_inside ordered cell index slot
    have firstDistance : normSq (point 1 - point 0) ≤ diameter :=
      LeafModels.native_corner_distance_le (coordinates := coordinates) cell index 0 1
    have secondDistance : normSq (point 2 - point 0) ≤ diameter :=
      LeafModels.native_corner_distance_le (coordinates := coordinates) cell index 0 2
    have Taylor := (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (slope position.1 position.2.1) (by decide : (0 : Rational) ≤ 4))
      diameterNonnegative).trans (paid.taylor_le later)
    have paidFace := BoundaryPrimitive.uniform_affine_energy_lower mixed inverseBounds (point 0) (point 1) (point 2)
      (values 0) (values 1) (values 2) (inside 0) (inside 1) (inside 2) (cornerRead 0) (cornerRead 1) (cornerRead 2)
      paid.1.val diameter unit paid.1.property.2.2 diameterNonnegative firstDistance secondDistance Taylor
    have factor := Arithmetic.add_le_add_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (ceiling position.1 position.2.1) (by decide : (0 : Rational) ≤ 2)) 3
    exact (Arithmetic.sub_le_sub_left_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct factor
      (Arithmetic.mul_nonneg_direct unit diameterNonnegative)) (primitives.nativeAffineReference cell index))
        |>.trans paidFace
  let reference (index : Fin native.triangles.length) :=
    if keep index then primitives.nativeAffineReference cell index else 0
  have masked (index : Fin native.triangles.length) :
      reference index - charge ≤ (if keep index then energy index else 0) := by
    unfold reference
    cases keep index with
    | true => exact pointwise index
    | false =>
      change 0 - charge ≤ 0
      exact (Arithmetic.sub_le_sub_left_direct chargeNonnegative 0).trans_eq (by decide)
  have totalCharge : sumFin (fun _ : Fin native.triangles.length => charge) ≤ requested := by
    have sumBound := native.energyLoss_sum_le paid coefficientNonnegative
    rw [refined.depth_eq cell] at sumBound
    exact sumBound
  exact ((Arithmetic.sub_le_sub_left_direct totalCharge (sumFin reference)).trans_eq
    (sumFin_sub reference (fun _ => charge)).symm).trans (sumFin_mono _ _ masked)

set_option cleanup.letToHave false in
/-- The actual ordinary source cell pays its uniform energy request on any retained subset of its native faces.

Every included value is read from the same assembled corner table and
exact full mixed primitive. The common value and derivative bounds refer
to the original initial models, before the reciprocal observation stage.
The bounded geometric request pays every face of the source cell and
therefore also pays any selected complement of that same ordered family.
-/
public theorem native_cell_energy_lower (primitives : LeafPrimitives rows models stage) (assembly : Incidence meshes)
    (ordered : sources.depth ≤ chosenDepth) (cell : Fin faces.regulars.length)
    {coefficientBound derivativeBound requested : Rational} {energyStart : Nat}
    (paid : Mesh.EnergyLossRequest (faces.regularAt cell).cell.box degree coefficientBound derivativeBound
      requested energyStart) (later : paid.2.stage ≤ chosenDepth)
    (coefficientNonnegative : 0 ≤ coefficientBound)
    (keep : Fin (refined.mesh cell).triangles.length → Bool)
    (table : Fin assembly.count → PrimitiveValues 3)
    (reads : ∀ index, table index = primitives.cornerValues assembly index) :
    let native := refined.mesh cell
    let Leaf := Fin (coordinates.get cell).count
    let model (leaf : Leaf) (sheet : Fin degree.value) := (((models.get cell).get leaf).get sheet).2.val
    ∀ (bounds : ∀ leaf sheet, DerivativeBounds (BoundaryPrimitive.alignedClearance (model leaf sheet))
          (model leaf sheet).aligned.model)
      (_value : ∀ leaf sheet, BoundaryPrimitive.valueCeiling rows (model leaf sheet).aligned.domain.2.val
        (bounds leaf sheet).inverseUpper ≤ coefficientBound)
      (_derivative : ∀ leaf sheet, PowerSum.derivativeBound rows.val (model leaf sheet).aligned.domain.2.val
        (bounds leaf sheet).inverseUpper (bounds leaf sheet).bound ≤ derivativeBound),
      let energy (index : Fin native.triangles.length) :=
        let values := table (assembly.encode cell index)
        AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
          (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2))
      (-requested) ≤ sumFin (fun index => if keep index then energy index else 0) := by
  intro native Leaf model bounds ceiling slope energy
  let reference (index : Fin native.triangles.length) :=
    if keep index then primitives.nativeAffineReference cell index else 0
  have nonnegative (index : Fin native.triangles.length) : 0 ≤ reference index := by
    unfold reference
    cases keep index with
    | false => exact Basic.le_refl 0
    | true =>
      change 0 ≤ primitives.nativeAffineReference cell index
      exact Arithmetic.mul_nonneg_direct (native.triangle_positive index).le (Gaussian.Norm.Basic.normSq_nonneg _)
  exact ((show (-requested) = 0 - requested by ring1).trans_le
    (Arithmetic.sub_le_sub_right_direct (weight_sum_nonnegative reference nonnegative) requested)).trans
    (primitives.native_cell_affine_energy_lower assembly ordered cell paid later coefficientNonnegative keep
      table reads bounds ceiling slope)

end LeafPrimitives
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
