module

import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners.Bilinear.Native
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Roots.Power.Mesh.PairedArea
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy
public import Purelib.Approximation.Rational.Budget.Aggregate
public import Purelib.Data.Vector.Dependent
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.Sum
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # A common paired-area request on the original ordinary cell family -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Basic.Canonical (normSq)
open Purelib.Approximation.Rational.Geometric
open Purelib.Approximation.Rational.Budget
open Purelib.Data.Vector (DependentVector)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Fraction (Rational)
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
open SewnPrimitiveFaces (corner)

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces

/-- The original ordinary cell family retains its paid requests and one common spatial depth.

The finite allocation uses the actual regular-cell count. Each selected
depth pays the same prescribed coefficient and Taylor ceilings on its
original cell box.
-/
public abbrev PairedAreaPayments (faces : PuncturedFaces bank) (degree : Nat.Positive.RootDegree)
    (coefficient remainder target : Rational) (floor : Nat) :=
  let factor := 16 * (2 * coefficient * remainder + remainder ^ 2)
  let share := Aggregate.perTerm target faces.regulars.length
  (requests : DependentVector fun cell : Fin faces.regulars.length =>
    let box := (faces.regularAt cell).cell.box
    Search.Selection (max box.diagonalSq (Mesh.pairedAreaScale box degree factor)) floor (min 1 share)) ×
    {depth : Nat // depth = requests.maximum (fun _ request => request.stage)}

namespace PairedAreaPayments

/-- Compute the original per-cell requests once and retain the maximum of their required depths. -/
public def build (faces : PuncturedFaces bank) (degree : Nat.Positive.RootDegree)
    (coefficient remainder target : Rational) (floor : Nat) (positive : 0 < target) :
    faces.PairedAreaPayments degree coefficient remainder target floor :=
  let factor := 16 * (2 * coefficient * remainder + remainder ^ 2)
  let share := Aggregate.perTerm target faces.regulars.length
  let requests := DependentVector.ofFn fun cell : Fin faces.regulars.length =>
    let box := (faces.regularAt cell).cell.box
    Mesh.preparePairedAreaDepth box degree factor share floor (Aggregate.perTerm_positive positive _)
  ⟨requests, ⟨requests.maximum (fun _ request => request.stage), rfl⟩⟩

variable {coefficient remainder target : Rational} {floor : Nat}

/-- The common selected depth covers each original cell's cached request. -/
public theorem cell_depth_le (paid : faces.PairedAreaPayments degree coefficient remainder target floor)
    (cell : Fin faces.regulars.length) : (paid.1.get cell).stage ≤ paid.2.val :=
  (DependentVector.get_le_maximum (fun _ request => request.stage) paid.1 cell).trans_eq paid.2.property.symm

end PairedAreaPayments
end PuncturedFaces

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
/-- Compose the original assembled area bound from the actual ordinary cell sums. -/
private theorem pairedArea_lt_of_cells
    (left : LeafPrimitives firstRows models firstStage) (right : LeafPrimitives lastRows models lastStage)
    (assembly : Incidence meshes) {target : Rational} (positive : 0 < target) :
    let paired (index : Fin assembly.count) (slot : Fin 3) : PrimitivePoint :=
      ⟨left.cornerValues assembly index slot, right.cornerValues assembly index slot⟩
    let area (index : Fin assembly.count) :=
      triangleWedgeArea (paired index 0) (paired index 1) (paired index 2)
    let cellArea (cell : Fin faces.regulars.length) := sumFin (fun index => area (assembly.encode cell index))
    (∀ cell, Gaussian.Norm.Basic.normSq (cellArea cell) ≤ Aggregate.perTerm target faces.regulars.length) →
    Gaussian.Norm.Basic.normSq (sumFin area) < target := by
  intro paired area cellArea localPaid
  let share := Aggregate.perTerm target faces.regulars.length
  have finite := Gaussian.Norm.Sum.Indexed.normSq_sumFin_le cellArea share localPaid
  let count : Rational := faces.regulars.length
  have scaling : count ^ 2 * share = count * (count * share) := by ring1
  have total := (finite.trans_eq scaling).trans_lt (Aggregate.count_mul_perTerm_lt positive _)
  exact (congrArg Gaussian.Norm.Basic.normSq (assembly.sum_by_cell area)).trans_lt total

set_option cleanup.letToHave false in
/-- One paid depth gives the requested paired-area bound on the whole original ordinary face bank.

The two tables retain identical ordinary geometry and their own primitive
rows. The original incidence encodes every native face once. The finite
cell allocation pays the sum of those same paired areas.
-/
public theorem pairedArea_lt
    (left : LeafPrimitives firstRows models firstStage) (right : LeafPrimitives lastRows models lastStage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth)
    {coefficient remainder target : Rational} {floor : Nat}
    (paid : faces.PairedAreaPayments degree coefficient remainder target floor)
    (ready : paid.2.val ≤ chosenDepth) (positive : 0 < target) :
    let position (cell : Fin faces.regulars.length) :=
      Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell)
    let first (cell : Fin faces.regulars.length) (index : Fin (refined.mesh cell).triangles.length) :=
      ((left.get cell).get (position cell index).1).get (position cell index).2.1
    let last (cell : Fin faces.regulars.length) (index : Fin (refined.mesh cell).triangles.length) :=
      ((right.get cell).get (position cell index).1).get (position cell index).2.1
    let point (cell : Fin faces.regulars.length) (index : Fin (refined.mesh cell).triangles.length) :=
      (refined.mesh cell).vertices.coordinate (corner ((refined.mesh cell).triangulation.faces index) 0)
    let paired (index : Fin assembly.count) (slot : Fin 3) : PrimitivePoint :=
      ⟨left.cornerValues assembly index slot, right.cornerValues assembly index slot⟩
    (∀ cell index, max (normSq ((first cell index).polynomial.eval (point cell index)))
      (normSq ((last cell index).polynomial.eval (point cell index))) ≤ coefficient) →
    (∀ cell index, max (first cell index).primitive.remainderBound
      (last cell index).primitive.remainderBound ≤ remainder) →
    Gaussian.Norm.Basic.normSq (sumFin fun index =>
      triangleWedgeArea (paired index 0) (paired index 1) (paired index 2)) < target := by
  intro position first last point paired coefficientBound remainderBound
  apply pairedArea_lt_of_cells left right assembly positive
  intro cell
  exact (left.native_cell_pairedArea_lt right assembly ordered cell (paid.1.get cell)
    ((paid.cell_depth_le cell).trans ready) (coefficientBound cell) (remainderBound cell)).le

set_option cleanup.letToHave false in
/-- A common paid depth bounds the original paired area using the initial inverse models.

Both stages use their existing primitive values. The fixed coefficient
and Taylor ceilings cover the original leaf and sheet addresses, so
the common mesh can be selected before either observation stage.
-/
public theorem pairedArea_lt_of_modelBounds
    (left : LeafPrimitives firstRows models firstStage) (right : LeafPrimitives lastRows models lastStage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth)
    {coefficient remainder target : Rational} {floor : Nat}
    (paid : faces.PairedAreaPayments degree coefficient remainder target floor)
    (ready : paid.2.val ≤ chosenDepth) (positive : 0 < target) :
    let model (cell : Fin faces.regulars.length) (leaf : Fin (coordinates.get cell).count)
        (sheet : Fin degree.value) := (((models.get cell).get leaf).get sheet).2.val
    let bounds (cell : Fin faces.regulars.length) (leaf : Fin (coordinates.get cell).count)
        (sheet : Fin degree.value) := BoundaryPrimitive.prepareDerivativeBounds (model cell leaf sheet)
    let paired (index : Fin assembly.count) (slot : Fin 3) : PrimitivePoint :=
      ⟨left.cornerValues assembly index slot, right.cornerValues assembly index slot⟩
    (∀ cell leaf sheet, max
      (BoundaryPrimitive.valueCeiling firstRows (model cell leaf sheet).aligned.domain.2.val
        (bounds cell leaf sheet).inverseUpper)
      (BoundaryPrimitive.valueCeiling lastRows (model cell leaf sheet).aligned.domain.2.val
        (bounds cell leaf sheet).inverseUpper) ≤ coefficient) →
    (∀ cell leaf sheet, max
      (4 * PowerSum.derivativeBound firstRows.val (model cell leaf sheet).aligned.domain.2.val
        (bounds cell leaf sheet).inverseUpper (bounds cell leaf sheet).bound)
      (4 * PowerSum.derivativeBound lastRows.val (model cell leaf sheet).aligned.domain.2.val
        (bounds cell leaf sheet).inverseUpper (bounds cell leaf sheet).bound) ≤ remainder) →
    Gaussian.Norm.Basic.normSq (sumFin fun index =>
      triangleWedgeArea (paired index 0) (paired index 1) (paired index 2)) < target := by
  intro model bounds paired ceiling slope
  apply pairedArea_lt_of_cells left right assembly positive
  intro cell
  exact (left.native_cell_pairedArea_lt_of_modelBounds right assembly ordered cell (paid.1.get cell)
    ((paid.cell_depth_le cell).trans ready) (ceiling cell) (slope cell)).le

end LeafPrimitives
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
