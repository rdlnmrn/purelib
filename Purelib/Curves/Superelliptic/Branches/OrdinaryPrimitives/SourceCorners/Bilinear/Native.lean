module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Roots.Power.Mesh.PairedArea
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.PairedTriangle
import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Paired area of the original native faces of one ordinary cell -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Basic.Canonical (normSq)
open Purelib.Approximation.Rational.Geometric
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Curve.RowPolynomials (BoundaryPrimitive)
open Rat.Fraction.Order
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
/-- Read the paired wedge of both original native face samples on their common chart box. -/
private theorem native_pairedFaceArea_le
    (left : LeafPrimitives firstRows models firstStage) (right : LeafPrimitives lastRows models lastStage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth)
    (cell : Fin faces.regulars.length) (index : Fin (refined.mesh cell).triangles.length) :
    let native := refined.mesh cell
    let position := Mesh.Coordinates.decode native (coordinates.get cell) index
    let first := ((left.get cell).get position.1).get position.2.1
    let last := ((right.get cell).get position.1).get position.2.1
    let model := (((models.get cell).get position.1).get position.2.1).2.val
    let point (slot : Fin 3) := native.vertices.coordinate (corner (native.triangulation.faces index) slot)
    let pair (slot : Fin 3) : PrimitivePoint :=
      ⟨left.cornerValues assembly (assembly.encode cell index) slot,
        right.cornerValues assembly (assembly.encode cell index) slot⟩
    ∀ (firstCert : DensePrimitive first.polynomial model.aligned.domain.2.val)
      (lastCert : DensePrimitive last.polynomial model.aligned.domain.2.val),
      firstCert.value = first.primitive.value →
      lastCert.value = last.primitive.value →
      normSq (triangleWedgeArea (pair 0) (pair 1) (pair 2)) ≤
        firstCert.pairedTriangleAllowance lastCert (point 0) (point 1) (point 2) := by
  intro native position first last model point pair firstCert lastCert firstRead lastRead
  have inside (slot : Fin 3) := models.native_corner_inside ordered cell index slot
  let make (first last : Canonical) : PrimitivePoint := ⟨first, last⟩
  have read (slot : Fin 3) : pair slot = ⟨firstCert.value.eval (point slot), lastCert.value.eval (point slot)⟩ := by
    let evaluate (polynomial : CoefficientPolynomial) := polynomial.eval (point slot)
    exact congrArg₂ make
      ((left.cornerValues_encode_at assembly cell index slot).trans (congrArg evaluate firstRead.symm))
      ((right.cornerValues_encode_at assembly cell index slot).trans (congrArg evaluate lastRead.symm))
  rw [read 0, read 1, read 2]
  exact firstCert.pairedTriangleArea_le lastCert (inside 0) (inside 1) (inside 2) (inside 0) (inside 1) (inside 2)

set_option cleanup.letToHave false in
/-- The paid depth bounds the paired wedge sum using exact certificates of both readings.

Both primitive rows use the same retained geometry. The uniform
coefficient and Taylor ceilings pay every original native face. Its
exact count cancels two diameter factors in the squared-area estimate.
-/
private theorem native_cell_pairedArea_lt_using
    (left : LeafPrimitives firstRows models firstStage) (right : LeafPrimitives lastRows models lastStage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth)
    (cell : Fin faces.regulars.length) {coefficient remainder target : Rational} {floor : Nat} :
    let native := refined.mesh cell
    let box := (faces.regularAt cell).cell.box
    let factor := 16 * (2 * coefficient * remainder + remainder ^ 2)
    let position := Mesh.Coordinates.decode native (coordinates.get cell)
    let first (index : Fin native.triangles.length) :=
      ((left.get cell).get (position index).1).get (position index).2.1
    let last (index : Fin native.triangles.length) :=
      ((right.get cell).get (position index).1).get (position index).2.1
    let model (index : Fin native.triangles.length) :=
      (((models.get cell).get (position index).1).get (position index).2.1).2.val
    let point (index : Fin native.triangles.length) (slot : Fin 3) :=
      native.vertices.coordinate (corner (native.triangulation.faces index) slot)
    let paired (index : Fin native.triangles.length) (slot : Fin 3) : PrimitivePoint :=
      ⟨left.cornerValues assembly (assembly.encode cell index) slot,
        right.cornerValues assembly (assembly.encode cell index) slot⟩
    ∀ (firstCert : (index : Fin native.triangles.length) →
        DensePrimitive (first index).polynomial (model index).aligned.domain.2.val)
      (lastCert : (index : Fin native.triangles.length) →
        DensePrimitive (last index).polynomial (model index).aligned.domain.2.val),
      (∀ index, (firstCert index).value = (first index).primitive.value) →
      (∀ index, (lastCert index).value = (last index).primitive.value) →
      ∀ (paid : Search.Selection (max box.diagonalSq (Mesh.pairedAreaScale box degree factor)) floor (min 1 target)),
      paid.stage ≤ chosenDepth →
      (∀ index, max (normSq ((first index).polynomial.eval (point index 0)))
        (normSq ((last index).polynomial.eval (point index 0))) ≤ coefficient) →
      (∀ index, max (firstCert index).remainderBound (lastCert index).remainderBound ≤ remainder) →
      Gaussian.Norm.Basic.normSq (sumFin fun index =>
        triangleWedgeArea (paired index 0) (paired index 1) (paired index 2)) < target := by
  intro native box factor position first last model point paired firstCert lastCert firstRead lastRead
    paid later coefficientBound remainderBound
  let area (index : Fin native.triangles.length) :=
    triangleWedgeArea (paired index 0) (paired index 1) (paired index 2)
  let diameter := quarterRadius box.diagonalSq chosenDepth
  have paidDepth := Mesh.pairedAreaDepth_paid paid later
  have pointwise (index : Fin native.triangles.length) :
      Gaussian.Norm.Basic.normSq (area index) ≤ factor * diameter ^ 3 := by
    have startLast (slot : Fin 3) : normSq (point index slot - point index 0) ≤ diameter := by
      have distance := LeafModels.native_corner_distance_le (coordinates := coordinates) cell index 0 slot
      exact (Gaussian.Norm.Basic.normSq_eq_canonical _).symm.trans_le distance
    have nativeBound : normSq (area index) ≤ (firstCert index).pairedTriangleAllowance
        (lastCert index) (point index 0) (point index 1) (point index 2) :=
      native_pairedFaceArea_le left right assembly ordered cell index
        (firstCert index) (lastCert index) (firstRead index) (lastRead index)
    have size := (firstCert index).pairedTriangleAllowance_le (lastCert index)
      (point index 0) (point index 1) (point index 2) (coefficientBound index) (remainderBound index)
      (startLast 1) (startLast 2) paidDepth.1
    have grouped : 16 * ((2 * coefficient * remainder + remainder ^ 2) * diameter ^ 3) =
        factor * diameter ^ 3 := (Rat.Fraction.Field.mul_assoc _ _ _).symm
    exact (Gaussian.Norm.Basic.normSq_eq_canonical _).trans_le ((nativeBound.trans size).trans_eq grouped)
  have finite := native.pairedAreaSum_le area (factor := factor) (fun index => by
    rw [refined.depth_eq cell]
    exact pointwise index)
  rw [refined.depth_eq cell] at finite
  exact finite.trans_lt paidDepth.2

set_option cleanup.letToHave false in
/-- The paid depth bounds the paired wedge sum over the actual lifted faces of an ordinary cell.

Both primitive rows use the same retained geometry. The uniform
coefficient and Taylor ceilings pay every original native face. Its
exact count cancels two diameter factors in the squared-area estimate.
-/
public theorem native_cell_pairedArea_lt
    (left : LeafPrimitives firstRows models firstStage) (right : LeafPrimitives lastRows models lastStage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth)
    (cell : Fin faces.regulars.length) {coefficient remainder target : Rational} {floor : Nat} :
    let native := refined.mesh cell
    let box := (faces.regularAt cell).cell.box
    let factor := 16 * (2 * coefficient * remainder + remainder ^ 2)
    let position := Mesh.Coordinates.decode native (coordinates.get cell)
    let first (index : Fin native.triangles.length) :=
      ((left.get cell).get (position index).1).get (position index).2.1
    let last (index : Fin native.triangles.length) :=
      ((right.get cell).get (position index).1).get (position index).2.1
    let point (index : Fin native.triangles.length) (slot : Fin 3) :=
      native.vertices.coordinate (corner (native.triangulation.faces index) slot)
    let paired (index : Fin native.triangles.length) (slot : Fin 3) : PrimitivePoint :=
      ⟨left.cornerValues assembly (assembly.encode cell index) slot,
        right.cornerValues assembly (assembly.encode cell index) slot⟩
    ∀ (paid : Search.Selection (max box.diagonalSq (Mesh.pairedAreaScale box degree factor)) floor (min 1 target)),
      paid.stage ≤ chosenDepth →
      (∀ index, max (normSq ((first index).polynomial.eval (point index 0)))
        (normSq ((last index).polynomial.eval (point index 0))) ≤ coefficient) →
      (∀ index, max (first index).primitive.remainderBound (last index).primitive.remainderBound ≤ remainder) →
      Gaussian.Norm.Basic.normSq (sumFin fun index =>
        triangleWedgeArea (paired index 0) (paired index 1) (paired index 2)) < target := by
  intro native box factor position first last point paired paid later coefficientBound remainderBound
  exact native_cell_pairedArea_lt_using left right assembly ordered cell
    (fun index => (first index).primitive) (fun index => (last index).primitive)
    (fun _ => rfl) (fun _ => rfl) paid later coefficientBound remainderBound

set_option cleanup.letToHave false in
/-- The actual native cell's paired area is paid from its initial model bounds.

Both rows use the original primitive values and the same initial inverse
derivative cache on each retained leaf and sheet. The input ceilings
bound those certificates uniformly across reciprocal stages.
-/
public theorem native_cell_pairedArea_lt_of_modelBounds
    (left : LeafPrimitives firstRows models firstStage) (right : LeafPrimitives lastRows models lastStage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth)
    (cell : Fin faces.regulars.length) {coefficient remainder target : Rational} {floor : Nat} :
    let native := refined.mesh cell
    let box := (faces.regularAt cell).cell.box
    let factor := 16 * (2 * coefficient * remainder + remainder ^ 2)
    let Leaf := Fin (coordinates.get cell).count
    let model (leaf : Leaf) (sheet : Fin degree.value) := (((models.get cell).get leaf).get sheet).2.val
    let bounds (leaf : Leaf) (sheet : Fin degree.value) :=
      BoundaryPrimitive.prepareDerivativeBounds (model leaf sheet)
    let paired (index : Fin native.triangles.length) (slot : Fin 3) : PrimitivePoint :=
      ⟨left.cornerValues assembly (assembly.encode cell index) slot,
        right.cornerValues assembly (assembly.encode cell index) slot⟩
    ∀ (paid : Search.Selection (max box.diagonalSq (Mesh.pairedAreaScale box degree factor)) floor (min 1 target)),
      paid.stage ≤ chosenDepth →
      (∀ leaf sheet, max
        (BoundaryPrimitive.valueCeiling firstRows (model leaf sheet).aligned.domain.2.val
          (bounds leaf sheet).inverseUpper)
        (BoundaryPrimitive.valueCeiling lastRows (model leaf sheet).aligned.domain.2.val
          (bounds leaf sheet).inverseUpper) ≤ coefficient) →
      (∀ leaf sheet, max
        (4 * PowerSum.derivativeBound firstRows.val (model leaf sheet).aligned.domain.2.val
          (bounds leaf sheet).inverseUpper (bounds leaf sheet).bound)
        (4 * PowerSum.derivativeBound lastRows.val (model leaf sheet).aligned.domain.2.val
          (bounds leaf sheet).inverseUpper (bounds leaf sheet).bound) ≤ remainder) →
      Gaussian.Norm.Basic.normSq (sumFin fun index =>
        triangleWedgeArea (paired index 0) (paired index 1) (paired index 2)) < target := by
  intro native box factor Leaf model bounds paired paid later ceiling slope
  let position := Mesh.Coordinates.decode native (coordinates.get cell)
  let first (index : Fin native.triangles.length) :=
    ((left.get cell).get (position index).1).get (position index).2.1
  let last (index : Fin native.triangles.length) :=
    ((right.get cell).get (position index).1).get (position index).2.1
  let atFace (index : Fin native.triangles.length) := bounds (position index).1 (position index).2.1
  let point (index : Fin native.triangles.length) :=
    native.vertices.coordinate (corner (native.triangulation.faces index) 0)
  refine native_cell_pairedArea_lt_using left right assembly ordered cell
    (fun index => (first index).withDerivativeBounds (atFace index))
    (fun index => (last index).withDerivativeBounds (atFace index))
    (fun index => (first index).withDerivativeBounds_value (atFace index))
    (fun index => (last index).withDerivativeBounds_value (atFace index)) paid later ?_ ?_
  · intro index
    have inside := models.native_corner_inside ordered cell index 0
    have firstLe := (Gaussian.Norm.Basic.normSq_eq_canonical _).symm.trans_le
      ((first index).value_le (atFace index) (point index) inside)
    have lastLe := (Gaussian.Norm.Basic.normSq_eq_canonical _).symm.trans_le
      ((last index).value_le (atFace index) (point index) inside)
    have upper := ceiling (position index).1 (position index).2.1
    exact Basic.max_le (firstLe.trans ((Basic.le_max_left _ _).trans upper))
      (lastLe.trans ((Basic.le_max_right _ _).trans upper))
  · intro index
    have firstRead := (first index).withDerivativeBounds_remainderBound (atFace index)
    have lastRead := (last index).withDerivativeBounds_remainderBound (atFace index)
    exact (congrArg₂ max firstRead lastRead).trans_le (slope (position index).1 (position index).2.1)

end LeafPrimitives
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
