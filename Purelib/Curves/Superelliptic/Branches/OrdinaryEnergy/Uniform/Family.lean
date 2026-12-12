module

import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform.Payment
public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform.Payment.Request
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.Sum
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.LossAllocation
public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source
import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source.Native
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Vector.Dependent

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Original cell loss payments on the complete assembled ordinary index family -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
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
  {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}

open Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_neg sumFin_sub sumFin_congr)
open Purelib.Integration.Energy
open Purelib.Algebra.FiniteSum.Rational.Order.Positivity (sumFin_mono)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy (PreparedTriangle)
open InverseModelDerivativeBounds (DerivativeBounds)
open Curve.RowPolynomials (BoundaryPrimitive)

/-- Retain the paid requests of all original ordinary cells and their actual maximum depth. -/
@[expose] public def OrdinaryEnergyPayments (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start) (requested : Rational) (depthFloor : Nat) : Type _ :=
  (payments : DependentVector fun cell : Fin faces.regulars.length =>
    CellEnergyPayment rows models cell requested depthFloor) ×
    {depth : Nat // depth = payments.maximum (fun _ payment => payment.depth)}

namespace OrdinaryEnergyPayments

/-- Pay every original cell with the same positive share and retain the required common depth. -/
public def build (rows : curve.RowPolynomials coefficients) (models : LeafModels coordinates sources current start)
    (requested : Rational) (positive : 0 < requested) (depthFloor : Nat) :
    OrdinaryEnergyPayments rows models requested depthFloor :=
  let payments : DependentVector fun cell : Fin faces.regulars.length =>
      CellEnergyPayment rows models cell requested depthFloor :=
    DependentVector.ofFn fun cell => CellEnergyPayment.build rows models cell requested positive depthFloor
  ⟨payments, payments.maximum (fun _ payment => payment.depth), rfl⟩

variable {requested : Rational} {depthFloor : Nat}

/-- Read the actual maximum over the original finite cell payments. -/
@[expose] public def depth (paid : OrdinaryEnergyPayments rows models requested depthFloor) : Nat := paid.2.val

/-- The actual common depth covers the exact saved request of each original ordinary cell. -/
public theorem cell_depth_le (paid : OrdinaryEnergyPayments rows models requested depthFloor)
    (cell : Fin faces.regulars.length) : (paid.1.get cell).depth ≤ paid.depth :=
  (DependentVector.get_le_maximum (fun _ payment => payment.depth) paid.1 cell).trans_eq paid.2.property.symm

set_option cleanup.letToHave false in
/-- The original assembled ordinary mask pays the sum of the actual retained cell requests.

The check uses one shared geometric depth on the same original family.
The chosen mask is translated through the original encoding of each cell,
with every included indexed corner read from the supplied common table.
-/
public theorem energy_lower (paid : OrdinaryEnergyPayments rows models requested depthFloor)
    (primitives : LeafPrimitives rows models stage) (assembly : Incidence meshes)
    (ordered : sources.depth ≤ chosenDepth) (ready : paid.depth ≤ chosenDepth)
    (keep : Fin assembly.count → Bool) (table : Fin assembly.count → PrimitiveValues 3)
    (reads : ∀ index, table index = primitives.cornerValues assembly index) :
    (-(sumFin (fun _ : Fin faces.regulars.length => requested))) ≤ sumFin (fun index => if keep index then
      let values := table index
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
        (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)) else 0) := by
  let contribution (index : Fin assembly.count) := if keep index then
    let values := table index
    AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
      (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)) else 0
  have native (cell : Fin faces.regulars.length) :
      -requested ≤ sumFin (fun index => contribution (assembly.encode cell index)) :=
    (paid.1.get cell).energy_lower primitives assembly ordered ((paid.cell_depth_le cell).trans ready)
      (fun index => keep (assembly.encode cell index)) table reads
  exact (((sumFin_neg (fun _ : Fin faces.regulars.length => requested)).symm.le.trans
    (sumFin_mono _ _ native))).trans_eq (assembly.sum_by_cell contribution).symm

set_option cleanup.letToHave false in
/-- Every actual ordered ordinary mask is paid by the source requests selected before meshing. -/
public theorem source_energy_lower (paid : InverseSources.EnergyPayments rows sources requested depthFloor)
    (primitives : LeafPrimitives rows models stage) (assembly : Incidence meshes)
    (ordered : sources.depth ≤ chosenDepth) (ready : paid.depth ≤ chosenDepth)
    (keep : Fin assembly.count → Bool) (table : Fin assembly.count → PrimitiveValues 3)
    (reads : ∀ index, table index = primitives.cornerValues assembly index)
    (owned : ∀ (cell : Fin faces.regulars.length) leaf sheet,
      let model := (((models.get cell).get leaf).get sheet).2.val
      model.source.1.val = (sources.get cell).2.1.ambient ∧
        model.region.bound = (faces.regularAt cell).clearance.bound / 2) :
    (-(sumFin (fun _ : Fin faces.regulars.length => requested))) ≤ sumFin (fun index => if keep index then
      let values := table index
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
        (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)) else 0) := by
  let contribution (index : Fin assembly.count) := if keep index then
    let values := table index
    AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
      (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)) else 0
  have native (cell : Fin faces.regulars.length) :
      -requested ≤ sumFin (fun index => contribution (assembly.encode cell index)) :=
    primitives.source_cell_energy_lower assembly ordered cell (paid.1.get cell) ((paid.cell_depth_le cell).trans ready)
      (fun index => keep (assembly.encode cell index)) table reads (owned cell)
  exact (((sumFin_neg (fun _ : Fin faces.regulars.length => requested)).symm.le.trans
    (sumFin_mono _ _ native))).trans_eq (assembly.sum_by_cell contribution).symm

set_option cleanup.letToHave false in
/-- The actual ordinary signed energy is at least its retained affine sum minus the pre-mesh payments. -/
public theorem source_affine_energy_lower (paid : InverseSources.EnergyPayments rows sources requested depthFloor)
    (primitives : LeafPrimitives rows models stage) (assembly : Incidence meshes)
    (ordered : sources.depth ≤ chosenDepth) (ready : paid.depth ≤ chosenDepth)
    (keep : Fin assembly.count → Bool) (table : Fin assembly.count → PrimitiveValues 3)
    (reads : ∀ index, table index = primitives.cornerValues assembly index)
    (owned : ∀ (cell : Fin faces.regulars.length) leaf sheet,
      let model := (((models.get cell).get leaf).get sheet).2.val
      model.source.1.val = (sources.get cell).2.1.ambient ∧
        model.region.bound = (faces.regularAt cell).clearance.bound / 2) :
    let reference (cell : Fin faces.regulars.length) :=
      sumFin (fun index => if keep (assembly.encode cell index) then primitives.nativeAffineReference cell index else 0)
    sumFin reference - sumFin (fun _ : Fin faces.regulars.length => requested) ≤ sumFin (fun index => if keep index then
      let values := table index
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
        (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)) else 0) := by
  let contribution (index : Fin assembly.count) := if keep index then
    let values := table index
    AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
      (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)) else 0
  intro reference
  have native (cell : Fin faces.regulars.length) :
      reference cell - requested ≤ sumFin (fun index => contribution (assembly.encode cell index)) :=
    primitives.source_cell_affine_energy_lower assembly ordered cell (paid.1.get cell)
      ((paid.cell_depth_le cell).trans ready)
      (fun index => keep (assembly.encode cell index)) table reads (owned cell)
  exact ((sumFin_sub reference (fun _ => requested)).symm.le.trans
    (sumFin_mono _ _ native)).trans_eq (assembly.sum_by_cell contribution).symm

variable {polynomial : CoefficientPolynomial} {box : Box} {primitive : DensePrimitive polynomial box}
  {center reading : Canonical} {radius epsilon : Rational}

set_option cleanup.letToHave false in
/-- Allocate and prepare the original cell requests from the same selected child's saved positive energy. -/
public def ofPaidChild (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start)
    (child : PreparedTriangle primitive center radius epsilon reading) (depthFloor : Nat) :
    OrdinaryEnergyPayments rows models (child.lossRequest faces.regulars.length) depthFloor :=
  let count := faces.regulars.length
  build rows models (child.lossRequest count) (child.lossRequest_positive count) depthFloor

set_option cleanup.letToHave false in
/-- The complete ordinary complement loses at most half of the actual paid child's fixed positive energy. -/
public theorem paid_child_energy_lower (child : PreparedTriangle primitive center radius epsilon reading)
    (paid : OrdinaryEnergyPayments rows models (child.lossRequest faces.regulars.length) depthFloor)
    (primitives : LeafPrimitives rows models stage) (assembly : Incidence meshes)
    (ordered : sources.depth ≤ chosenDepth) (ready : paid.depth ≤ chosenDepth)
    (selected : Fin assembly.count) (table : Fin assembly.count → PrimitiveValues 3)
    (reads : ∀ index, table index = primitives.cornerValues assembly index) :
    (-(child.paidEnergy / 2)) ≤ sumFin (fun index => if index = selected then 0 else
      let values := table index
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
        (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2))) := by
  let keep (index : Fin assembly.count) := decide (index ≠ selected)
  let energy (index : Fin assembly.count) :=
    let values := table index
    AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
      (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2))
  have agreement (index : Fin assembly.count) : (if keep index then energy index else 0) =
      (if index = selected then 0 else energy index) := by
    by_cases same : index = selected
    · have excluded : keep index = false := decide_eq_false (fun different => different same)
      rw [excluded, ite_eq_left same]
      rfl
    · have included : keep index = true := decide_eq_true same
      rw [included, ite_eq_right same]
      rfl
  exact ((Arithmetic.neg_le_neg_direct (child.lossRequests_le faces.regulars.length)).trans
    (paid.energy_lower primitives assembly ordered ready keep table reads)).trans_eq (sumFin_congr agreement)

end OrdinaryEnergyPayments
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
