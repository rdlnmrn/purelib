module

import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Integration.Energy.AffineTriangle
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Face energy certificates on the original common-stage ordinary primitive table -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Polygon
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
  {current start stage : Nat} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_neg)
open Purelib.Algebra.FiniteSum.Rational.Order.Positivity (sumFin_mono)
open Rat.Fraction.Order
open Purelib.Integration.Energy
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open AffineTriangle (AffineTriangleErrorCertificate primitiveTriangleEnergy)
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy (TriangleProductBudget)

namespace LeafPrimitives

set_option cleanup.letToHave false in
/-- The affine certificate on one actual ordinary face with its retained corner values.

The affine coefficient is the full mixed polynomial at the original
first corner. The face, its sheet and leaf, and all three corner readings
belong to the same common-stage primitive bank.
-/
@[expose] public def FaceEnergyCertificate (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (index : Fin assembly.count) (values : PrimitiveValues 3) : Type :=
  let cell := (assembly.decode index).1
  let position := Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell) (assembly.localIndex index)
  let mixed := ((primitives.get cell).get position.1).get position.2.1
  let point := fun slot => vertices.coordinate (corner (assembly.triangulation.faces index) slot)
  AffineTriangleErrorCertificate (mixed.polynomial.eval (point 0)) (point 0) (point 1) (point 2)
    (values 0) (values 1) (values 2)

set_option cleanup.letToHave false in
/-- Build the original face's three affine losses from one saved primitive and exact corner row.

The corner values are used as supplied. The exact first-corner coefficient
makes the coefficient error vanish; the actual primitive's Taylor bound
controls both displacement errors and their mixed contribution.
-/
public def prepareFaceEnergyCertificate (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) (index : Fin assembly.count)
    (values : PrimitiveValues 3) (valuesRead : values = primitives.cornerValues assembly index)
    (rounding : Rational) (positive : 0 < rounding) : primitives.FaceEnergyCertificate assembly index values := by
  let owner := assembly.decode index
  let cell := owner.1
  let nativeIndex := Fin.cast (assembly.sizes_eq cell) owner.2
  let position := Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell) nativeIndex
  let mixed := ((primitives.get cell).get position.1).get position.2.1
  let triangle := assembly.triangulation.faces index
  let point (slot : Fin 3) := vertices.coordinate (corner triangle slot)
  let coefficient := mixed.polynomial.eval (point 0)
  have inside (slot : Fin 3) := models.assembled_corner_inside assembly ordered index slot
  have read (slot : Fin 3) : values slot = mixed.primitive.value.eval (point slot) :=
    (congrArg (fun values : PrimitiveValues 3 => values slot) valuesRead).trans
      (primitives.cornerValues_at assembly index slot)
  have approximation : Gaussian.Basic.Canonical.normSq (coefficient - coefficient) ≤ 0 := by
    rw [Gaussian.Basic.sub_self, Gaussian.Basic.Canonical.normSq_zero]
  exact TriangleProductBudget.ofPrimitive mixed.primitive coefficient (point 0) (point 1) (point 2)
    (values 0) (values 1) (values 2) (inside 0) (inside 1) (inside 2) (read 0) (read 1) (read 2)
    0 approximation rounding positive

set_option cleanup.letToHave false in
/-- The original ordinary face loses at most its exact retained affine error budget. -/
public theorem face_energy_neg_budget_le (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (index : Fin assembly.count) (values : PrimitiveValues 3)
    (certificate : primitives.FaceEnergyCertificate assembly index values) :
    -certificate.totalBudget ≤ primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
      (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)) := by
  let cell := (assembly.decode index).1
  let position := Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell) (assembly.localIndex index)
  let mixed := ((primitives.get cell).get position.1).get position.2.1
  let point (slot : Fin 3) := vertices.coordinate (corner (assembly.triangulation.faces index) slot)
  let coefficient := mixed.polynomial.eval (point 0)
  have area : 0 ≤ coordinateTriangleArea (point 0) (point 1) (point 2) :=
    (assembly.triangle_positive index).le
  have referenceNonnegative : 0 ≤ coordinateTriangleArea (point 0) (point 1) (point 2) * normSq coefficient :=
    Arithmetic.mul_nonneg_direct area (Gaussian.Norm.Basic.normSq_nonneg coefficient)
  exact ((show -certificate.totalBudget = 0 - certificate.totalBudget by ring1).trans_le
    (Arithmetic.sub_le_sub_right_direct referenceNonnegative certificate.totalBudget)).trans
    certificate.affineEnergy_sub_totalBudget_le

set_option cleanup.letToHave false in
/-- The ordinary complement loses at most the sum of its actually constructed affine budgets.

The same supplied corner table determines every term. The selected face
is excluded before summation, since its original signed value is accounted
for by the retained positive child and its six complementary triangles.
-/
public theorem ordinary_complement_energy_lower (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth)
    (table : Fin assembly.count → PrimitiveValues 3)
    (reads : ∀ index, table index = primitives.cornerValues assembly index)
    (rounding : Rational) (positive : 0 < rounding) (selected : Fin assembly.count) :
    let energy (index : Fin assembly.count) :=
      let values := table index
      primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
        (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2))
    let loss (index : Fin assembly.count) := if index = selected then 0 else
      (primitives.prepareFaceEnergyCertificate assembly ordered index (table index) (reads index)
        rounding positive).totalBudget
    (-(sumFin loss)) ≤ sumFin (fun index => if index = selected then 0 else energy index) := by
  intro energy loss
  have pointwise (index : Fin assembly.count) : -loss index ≤ (if index = selected then 0 else energy index) := by
    by_cases same : index = selected
    · have zero : loss index = 0 := ite_eq_left same
      rw [zero, ite_eq_left same]
      exact (show -(0 : Rational) = 0 by decide).le
    · let certificate := primitives.prepareFaceEnergyCertificate assembly ordered index (table index) (reads index)
        rounding positive
      have selectedLoss : loss index = certificate.totalBudget := ite_eq_right same
      rw [selectedLoss, ite_eq_right same]
      exact primitives.face_energy_neg_budget_le assembly index (table index) certificate
  exact (sumFin_neg loss).symm.le.trans (sumFin_mono _ _ pointwise)

end LeafPrimitives
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
