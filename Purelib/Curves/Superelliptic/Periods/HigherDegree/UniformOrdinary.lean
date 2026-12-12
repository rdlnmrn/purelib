module
public import Purelib.Integration.Energy.AffineTriangle

import Purelib.Curves.Superelliptic.Periods.HigherDegree.UniformBounds
import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source.Footprint.Normalized
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Payment
public import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source.FootprintCommon.Area
public import Purelib.Curves.Superelliptic.Branches.Collars.Refinement
import Purelib.Curves.Superelliptic.Differentials.FaceProbes.Normalized
import Purelib.Roots.Power.MeshCoords.Evaluation.Probes.Footprints
import Purelib.Roots.Power.MeshCoords.Value
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Readback
import Purelib.Curves.Superelliptic.Branches.Punctures.Neighbors
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Coefficient-independent ordinary energy floor and fine mesh depth

Uses a fixed regular cell, probe bank, and normalized envelope bounds to
select one positive ordinary energy floor, reciprocal tolerance, and fine
mesh depth covering every normalized coefficient vector.
-/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_nonnegative le_maximum)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Energy
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Mesh.Coordinates (ProbeQueries QueryAt firstRow prepareProbeQueries)
open Mesh.Coordinates.Evaluations (prepareBounds)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (Framed LiftedMeshes PuncturedFaces)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (ModelScalars)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.InverseSources.EnergyPayments
  (commonProbeHalfFloor commonProbeHalfFloor_positive commonProbeLoss commonProbeLoss_positive)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafModels LeafPrimitives LeafRefinements prepareLeafModels prepareLeafRefinements prepareLeafPrimitives
    prepareLeafPrimitives_remainderBound_le)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open Curve.RowPolynomials (BoundaryPrimitive)
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive (leafTolerance)

/-- Compact scalar ordinary floor, reciprocal tolerance, and depth certificate valid for all normalized vectors. -/
public structure UniformOrdinaryFloor {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : Framed.ChartDomains original}
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (scalars : ModelScalars prepared) where
  /-- Strictly positive ordinary energy floor common to all normalized coefficient vectors. -/
  ordinaryFloor : Rational
  /-- The ordinary energy floor is strictly positive. -/
  ordinaryFloor_pos : 0 < ordinaryFloor
  /-- Common reciprocal model tolerance valid for all normalized coefficient vectors. -/
  tolerance : Rational
  /-- The common tolerance is strictly positive. -/
  tolerance_pos : 0 < tolerance
  /-- Uniform fine mesh depth covering both inverse-source and energy-loss floors. -/
  minimumDepth : Nat
  /-- The uniform minimum depth covers the inverse-source depth. -/
  sources_le_minimum : scalars.2.2.depth ≤ minimumDepth
  /-- Every normalized coefficient vector attains the ordinary energy floor on any sufficiently fine mesh. -/
  ordinary_energy_lower :
    ∀ {chosenDepth : Nat} (depthReady : minimumDepth ≤ chosenDepth)
      (fine : Refinement prepared.cells chosenDepth)
      (fineCoordinates : Coordinates fine)
      {exteriors : Refinement.Exteriors fine} {sewing : exteriors.Sewing}
      {vertices : Refinement.VertexBank fine} {identified : sewing.Vertices vertices}
      {meshes : identified.Meshes}
      {coefficients : GaussianVector curve.differentialDimension}
      (rows : curve.RowPolynomials coefficients)
      (_nonzero : NonzeroGaussianVector coefficients)
      (_normalized : 1 ≤ Norm.vector coefficients)
      (_unit : ∀ index, normSq (coefficients index) ≤ 2)
      {fineTolerance : Rational} (_fineLe : fineTolerance ≤ tolerance)
      (finePaid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        (prepareLeafModels ⟨sheets, neighborhoods.sheetsPositive⟩
          prepared.cells chosenDepth fine fineCoordinates scalars.2.2
          (sources_le_minimum.trans depthReady) 0 0) fineTolerance)
      (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows
        (prepareLeafModels ⟨sheets, neighborhoods.sheetsPositive⟩
          prepared.cells chosenDepth fine fineCoordinates scalars.2.2
          (sources_le_minimum.trans depthReady) 0 0) finePaid.stage)
      (assembly : Incidence meshes) (table : Fin assembly.count → PrimitiveValues 3)
      (_reads : ∀ index, table index = primitives.cornerValues assembly index),
      ordinaryFloor ≤ sumFin (fun index =>
        let values := table index
        AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
          (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)))

/-- Zero-binder positivity of `(1 : Rational)`. -/
private theorem rat_zero_lt_one_uo : (0 : Rational) < 1 := by decide

/-- Zero-binder nonnegativity of `(1 : Rational)`. -/
private theorem rat_zero_le_one_uo : (0 : Rational) ≤ 1 := by decide

/-- Zero-binder nonnegativity of `(4 : Rational)`. -/
private theorem rat_zero_le_four_uo : (0 : Rational) ≤ 4 := by decide

/-- Zero-binder positivity of `(384 : Rational)`. -/
private theorem rat_zero_lt_384_uo : (0 : Rational) < 384 := by decide +kernel

/-- Sheet-independent reciprocal radius envelope from a positive lower bound. -/
private def uniformSheetRadius (floor : Rational) : Rational :=
  max (1 + 4 / floor) (1 / min 1 (floor / 4))

/-- Nonnegativity of `uniformSheetRadius` for any positive floor. -/
private theorem uniformSheetRadius_nonneg {floor : Rational} (hPos : 0 < floor) :
    0 ≤ uniformSheetRadius floor :=
  (add_nonneg rat_zero_le_one_uo (Field.div_nonneg_direct rat_zero_le_four_uo hPos.le)).trans
    (Basic.le_max_left _ _)

/-- Congruence relating a cached minimum bound to `uniformSheetRadius`. -/
private theorem uniformSheetRadius_eq {floor b : Rational} (h : b = min 1 (floor / 4)) :
    max (1 + 4 / floor) (1 / b) = uniformSheetRadius floor :=
  congrArg (fun x => max (1 + 4 / floor) (1 / x)) h

/-- Transport a leaf-tolerance payment pair across an equality in a zero-binder context. -/
private theorem transport_tolPaid.{u} {α : Type u} {x y : α} {eps tol : Rational}
    (h : x = y) (f : α → Rational)
    (hy : tol ≤ leafTolerance (eps ^ 2 / 2) (f y) ∧ f y * tol ≤ eps ^ 2 / 2) :
    tol ≤ leafTolerance (eps ^ 2 / 2) (f x) ∧ f x * tol ≤ eps ^ 2 / 2 := by
  cases h
  exact hy

/-- Nonnegativity of both components of `BoundaryPrimitive.sourceInverseCeilings`. -/
private theorem sourceInverseCeilings_nonneg {degree : Nat.Positive.RootDegree}
    {DegreeShape : CoefficientPolynomial → Type} (curve : Curve degree.value DegreeShape)
    (ambient : Box) {half : Rational} (halfPos : 0 < half) :
    0 ≤ (BoundaryPrimitive.sourceInverseCeilings curve ambient half).1 ∧
    0 ≤ (BoundaryPrimitive.sourceInverseCeilings curve ambient half).2 := by
  have inv1 : 0 ≤ (BoundaryPrimitive.sourceInverseCeilings curve ambient half).1 :=
    add_nonneg rat_zero_le_one_uo (Field.div_nonneg_direct rat_zero_le_four_uo halfPos.le)
  have inv2 : 0 ≤ (BoundaryPrimitive.sourceInverseCeilings curve ambient half).2 :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct rat_zero_le_four_uo (Gaussian.Basic.Canonical.normSq_nonneg _))
        (Dense.Gaussian.Bounds.Box.denseHornerNormBounds_nonneg _ _).1)
      (Arithmetic.pow_nonneg_direct inv1 _)
  exact ⟨inv1, inv2⟩

section DirectCells

variable {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type} {curve : Curve degree.value DegreeShape}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {bank : BranchGrid neighborhoods higher} {faces : PuncturedFaces bank}
  {frames : Power.Grid.FrameBank bank.grid degree} {edges : Power.Grid.EdgeBank frames}
  {cells : faces.CellMeshes edges}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}

set_option cleanup.letToHave false in
/-- Materialize the uniform per-cell energy-loss requests across all regular cells. -/
private def cellUniformLossRequests (sources : InverseSources cells savedPolynomial constants ceiling)
    (lossShare : Rational) (lossSharePos : 0 < lossShare) (lossFloor : Nat) :
    DependentVector (fun cell : Fin faces.regulars.length =>
      let src := (sources.get cell).2.1
      let inv := BoundaryPrimitive.sourceInverseCeilings curve src.ambient src.half
      Mesh.EnergyLossRequest (faces.regularAt cell).cell.box degree
        (max 0 (uniformValueCeiling curve src.ambient inv.1))
        (max 0 (uniformDerivativeBound curve src.ambient inv.1 inv.2))
        lossShare lossFloor) :=
  DependentVector.ofFn fun cell =>
    let src := (sources.get cell).2.1
    let inv := BoundaryPrimitive.sourceInverseCeilings curve src.ambient src.half
    Mesh.EnergyLossRequest.build (faces.regularAt cell).cell.box degree
      (max 0 (uniformValueCeiling curve src.ambient inv.1))
      (max 0 (uniformDerivativeBound curve src.ambient inv.1 inv.2))
      lossShare lossFloor (Basic.le_max_left _ _) (Basic.le_max_left _ _) lossSharePos

set_option cleanup.letToHave false in
/-- Compute the uniform cell loss depth dominating every normalized vector's pre-mesh energy payments. -/
private def cellUniformLossDepth (sources : InverseSources cells savedPolynomial constants ceiling)
    (lossShare : Rational) (lossSharePos : 0 < lossShare) (lossFloor : Nat) : Nat :=
  (cellUniformLossRequests sources lossShare lossSharePos lossFloor).maximum (fun _ req => req.2.stage)

set_option cleanup.letToHave false in
/-- Every normalized coefficient vector's pre-mesh energy payment depth is at most `cellUniformLossDepth`. -/
private theorem cellUniformLossDepth_ge (sources : InverseSources cells savedPolynomial constants ceiling)
    (lossShare : Rational) (lossSharePos : 0 < lossShare) (lossFloor : Nat)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (bounded : ∀ index, normSq (coefficients index) ≤ 2) :
    (InverseSources.EnergyPayments.build rows sources lossShare lossSharePos lossFloor).depth ≤
      cellUniformLossDepth sources lossShare lossSharePos lossFloor := by
  let cellRequests := cellUniformLossRequests sources lossShare lossSharePos lossFloor
  let actual := InverseSources.EnergyPayments.build rows sources lossShare lossSharePos lossFloor
  exact actual.2.property.trans_le (DependentVector.maximum_le _ _ _ fun cell => by
    let src := (sources.get cell).2.1
    let inv := BoundaryPrimitive.sourceInverseCeilings curve src.ambient src.half
    have invNonneg := sourceInverseCeilings_nonneg curve src.ambient src.halfData.property.2
    have coeffLe : max 0 (BoundaryPrimitive.sourceCeilings rows src.ambient src.half).1 ≤
        max 0 (uniformValueCeiling curve src.ambient inv.1) :=
      Basic.max_le (Basic.le_max_left _ _)
        ((valueCeiling_le_uniform rows bounded src.ambient invNonneg.1).trans (Basic.le_max_right _ _))
    have derivLe : max 0 (BoundaryPrimitive.sourceCeilings rows src.ambient src.half).2 ≤
        max 0 (uniformDerivativeBound curve src.ambient inv.1 inv.2) :=
      Basic.max_le (Basic.le_max_left _ _)
        ((derivativeBound_le_uniform rows bounded src.ambient invNonneg.1 invNonneg.2).trans
          (Basic.le_max_right _ _))
    have reqVal : (actual.1.get cell).1.val ≤ max 0 (uniformValueCeiling curve src.ambient inv.1) :=
      (actual.1.get cell).1.property.trans_le coeffLe
    have reqSlope : (actual.1.get cell).2.1.val ≤ max 0 (uniformDerivativeBound curve src.ambient inv.1 inv.2) :=
      (actual.1.get cell).2.1.property.trans_le derivLe
    have reqValNonneg : 0 ≤ (actual.1.get cell).1.val :=
      (Basic.le_max_left _ _).trans_eq (actual.1.get cell).1.property.symm
    have cellLe := energyLossRequest_stage_le reqValNonneg reqVal reqSlope lossSharePos
      (actual.1.get cell).2.2 (cellRequests.get cell)
    exact cellLe.trans (DependentVector.get_le_maximum (fun _ req => req.2.stage) cellRequests cell))

set_option cleanup.letToHave false in
/-- Sheet-indexed uniform reciprocal variation slope for one selected regular cell row. -/
private def uniformSheetSlope
    {coarseDepth : Nat} {coarse : Refinement cells coarseDepth} {coarseCoordinates : Coordinates coarse}
    {sources : InverseSources cells savedPolynomial constants ceiling}
    (oldModels : LeafModels coarseCoordinates sources 0 0)
    (selected : Fin faces.regulars.length)
    (oldRow : Fin (coarseCoordinates.get selected).count)
    (sheet : Fin degree.value) : Rational :=
  let entry := ((oldModels.get selected).get oldRow).get sheet
  uniformVariationBound curve entry.2.val.aligned.domain.2.val (uniformSheetRadius entry.2.val.region.bound)

set_option cleanup.letToHave false in
/-- Nonnegativity of `uniformSheetSlope` at every sheet. -/
private theorem uniformSheetSlope_nonneg
    {coarseDepth : Nat} {coarse : Refinement cells coarseDepth} {coarseCoordinates : Coordinates coarse}
    {sources : InverseSources cells savedPolynomial constants ceiling}
    (oldModels : LeafModels coarseCoordinates sources 0 0)
    (selected : Fin faces.regulars.length)
    (oldRow : Fin (coarseCoordinates.get selected).count)
    (sheet : Fin degree.value) :
    0 ≤ uniformSheetSlope oldModels selected oldRow sheet :=
  uniformVariationBound_nonnegative curve _
    (uniformSheetRadius_nonneg (((oldModels.get selected).get oldRow).get sheet).2.val.region.positive)

set_option cleanup.letToHave false in
/-- Prepare the uniform reciprocal tolerance for one selected regular cell row. -/
private def prepareUniformToleranceForCell
    {coarseDepth : Nat} {coarse : Refinement cells coarseDepth} {coarseCoordinates : Coordinates coarse}
    {sources : InverseSources cells savedPolynomial constants ceiling}
    (oldModels : LeafModels coarseCoordinates sources 0 0)
    (selected : Fin faces.regulars.length)
    (oldRow : Fin (coarseCoordinates.get selected).count)
    (epsilon : Rational) (epsPos : 0 < epsilon) :
    {tolerance : Rational // 0 < tolerance ∧
      ∀ (index : Fin degree.value) (actual : Rational), 0 ≤ actual →
        actual ≤ uniformSheetSlope oldModels selected oldRow index →
        tolerance ≤ leafTolerance (epsilon ^ 2 / 2) actual ∧ actual * tolerance ≤ epsilon ^ 2 / 2} :=
  prepareUniformTolerance (uniformSheetSlope oldModels selected oldRow)
    (uniformSheetSlope_nonneg oldModels selected oldRow) epsilon epsPos

set_option cleanup.letToHave false in
/-- Sheet-indexed coarse spatial Lipschitz-times-diagonal scale for one selected regular cell row. -/
private def uniformSheetSpatial
    {coarseDepth : Nat} {coarse : Refinement cells coarseDepth} {coarseCoordinates : Coordinates coarse}
    {sources : InverseSources cells savedPolynomial constants ceiling}
    (oldModels : LeafModels coarseCoordinates sources 0 0)
    (selected : Fin faces.regulars.length)
    (oldRow : Fin (coarseCoordinates.get selected).count)
    (coarseStage : Nat) (leaf : Box) (sheet : Fin degree.value) : Rational :=
  let model := (((oldModels.get selected).get oldRow).get sheet).2.val
  let fixed := model.aligned.model.refinePower model.aligned.scalars.inverse
    model.aligned.scalars.inverseData.property coarseStage
  (curve.reciprocalEnvelope fixed.value).lipschitzBound model.aligned.domain.2.val * leaf.diagonalSq

set_option cleanup.letToHave false in
/-- Prepare the coarse spatial stage selection for one selected regular cell row. -/
private def prepareUniformSpatialForCell
    {coarseDepth : Nat} {coarse : Refinement cells coarseDepth} {coarseCoordinates : Coordinates coarse}
    {sources : InverseSources cells savedPolynomial constants ceiling}
    (oldModels : LeafModels coarseCoordinates sources 0 0)
    (selected : Fin faces.regulars.length)
    (oldRow : Fin (coarseCoordinates.get selected).count)
    (coarseStage : Nat) (leaf : Box) (lower : Rational) (lowerPos : 0 < lower) :
    Selection (maximum (uniformSheetSpatial oldModels selected oldRow coarseStage leaf)) 0 (lower / 384) :=
  Selection.build (maximum (uniformSheetSpatial oldModels selected oldRow coarseStage leaf))
    (maximum_nonnegative _) 0 (lower / 384) (Field.div_pos_direct lowerPos rat_zero_lt_384_uo)

set_option cleanup.letToHave false in
/-- Compute the final scalar triple `(ordinaryFloor, tolerance, minimumDepth)` from scalar bounds only. -/
private def uniformOrdinaryFinal (sources : InverseSources cells savedPolynomial constants ceiling)
    (coarseDepth : Nat) (lower : Rational) (lowerPos : 0 < lower)
    (radius remainder eps : Rational) (radiusPos : 0 < radius) (remNonneg : 0 ≤ remainder) (epsPos : 0 < eps)
    (tol : Rational) (spatialStage : Nat) : Rational × Rational × Nat :=
  let rawArea := ProbeQueries.Footprints.commonArea radius remainder eps
  let rawAreaPos : 0 < rawArea := ProbeQueries.Footprints.commonArea_positive radiusPos remNonneg epsPos
  let ordinaryFloor := commonProbeHalfFloor lower rawArea
  let lossShare := commonProbeLoss lower rawArea faces.regulars.length
  let lossSharePos : 0 < lossShare := commonProbeLoss_positive lowerPos rawAreaPos faces.regulars.length
  let lossDepth := cellUniformLossDepth sources lossShare lossSharePos (max 0 (coarseDepth + spatialStage))
  (ordinaryFloor, tol, max coarseDepth lossDepth)

set_option cleanup.letToHave false in
/-- Bound the sheet-indexed reciprocal variation multiplier by the uniform envelope slope. -/
private theorem sheet_payment_le_uniform
    {coarseDepth : Nat} {coarse : Refinement cells coarseDepth} {coarseCoordinates : Coordinates coarse}
    {sources : InverseSources cells savedPolynomial constants ceiling}
    (oldModels : LeafModels coarseCoordinates sources 0 0)
    (selected : Fin faces.regulars.length)
    (oldRow : Fin (coarseCoordinates.get selected).count)
    {epsilon : Rational} (epsPos : 0 < epsilon)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (unit : ∀ index, normSq (coefficients index) ≤ 2) :
    let tolData := prepareUniformToleranceForCell oldModels selected oldRow epsilon epsPos
    ∀ sheet : Fin degree.value,
      let entry := ((oldModels.get selected).get oldRow).get sheet
      let payment := rows.preparePrimitivePayment entry.2.val.aligned.domain.2.val
        entry.2.val.region.bound entry.2.val.region.positive
      tolData.val ≤ leafTolerance (epsilon ^ 2 / 2) payment.2.2.val ∧
      payment.2.2.val * tolData.val ≤ epsilon ^ 2 / 2 := by
  intro tolData sheet entry payment
  have radiusNonneg : 0 ≤ uniformSheetRadius entry.2.val.region.bound :=
    uniformSheetRadius_nonneg entry.2.val.region.positive
  have radiusEq : payment.2.1.val = uniformSheetRadius entry.2.val.region.bound :=
    payment.2.1.property.1.trans (uniformSheetRadius_eq payment.1.property.1)
  have varLe : payment.2.2.val ≤ uniformSheetSlope oldModels selected oldRow sheet :=
    payment.2.2.property.1.trans_le
      ((congrArg (PowerSum.variationBound rows.val entry.2.val.aligned.domain.2.val) radiusEq).trans_le
        (variationBound_le_uniform rows unit entry.2.val.aligned.domain.2.val radiusNonneg))
  exact tolData.property.2 sheet payment.2.2.val payment.2.2.property.2 varLe

set_option cleanup.letToHave false in
/-- Bound the coarse primitive Lipschitz-times-diagonal scale by the fixed envelope maximum. -/
private theorem sheet_spatial_le_uniform
    {coarseDepth coarseStage : Nat} {coarse : Refinement cells coarseDepth} {coarseCoordinates : Coordinates coarse}
    {sources : InverseSources cells savedPolynomial constants ceiling}
    (oldModels : LeafModels coarseCoordinates sources 0 0)
    (selected : Fin faces.regulars.length)
    (oldRow : Fin (coarseCoordinates.get selected).count)
    (leaf : Box)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (unit : ∀ index, normSq (coefficients index) ≤ 2) :
    let coarsePrimitives := prepareLeafPrimitives rows oldModels coarseStage
    ∀ sheet : Fin degree.value,
      denseLipschitzBound (((coarsePrimitives.get selected).get oldRow).get sheet).polynomial
        (((oldModels.get selected).get oldRow).get sheet).2.val.aligned.domain.2.val * leaf.diagonalSq ≤
        maximum (uniformSheetSpatial oldModels selected oldRow coarseStage leaf) := by
  intro coarsePrimitives sheet
  let model := (((oldModels.get selected).get oldRow).get sheet).2.val
  let fixed := model.aligned.model.refinePower model.aligned.scalars.inverse
    model.aligned.scalars.inverseData.property coarseStage
  let entry := ((coarsePrimitives.get selected).get oldRow).get sheet
  have polyEq : entry.polynomial = rows.reciprocalPolynomial fixed.value :=
    entry.2.1.property.trans
      (congrArg rows.reciprocalPolynomial (congrArg InverseRootPolynomial.Model.value entry.1.property))
  have lipLe : denseLipschitzBound entry.polynomial model.aligned.domain.2.val ≤
      (curve.reciprocalEnvelope fixed.value).lipschitzBound model.aligned.domain.2.val :=
    (congrArg (fun p => denseLipschitzBound p model.aligned.domain.2.val) polyEq).trans_le
      ((rows.reciprocalEnvelope_fits unit fixed.value).lipschitzBound_le model.aligned.domain.2.val)
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct lipLe leaf.diagonalSq_nonneg).trans
    (le_maximum (uniformSheetSpatial oldModels selected oldRow coarseStage leaf) sheet)

end DirectCells

set_option cleanup.letToHave false in
/-- Closed statement applying `normalizedProbe_ordinary_energy_lower` cleanly without structure unfolding. -/
private def cell_normalized_ordinary_energy_lowerStatement : Prop :=
  ∀ {degree : Nat.Positive.RootDegree}
    {DegreeShape : CoefficientPolynomial → Type} {curve : Curve degree.value DegreeShape}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {bank : BranchGrid neighborhoods higher} {faces : PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid degree} {edges : Power.Grid.EdgeBank frames}
    {cells : faces.CellMeshes edges}
    {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants degree}
    {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
    {coarseDepth chosenDepth : Nat}
    {coarse : Refinement cells coarseDepth} {fine : Refinement cells chosenDepth}
    {coarseCoordinates : Coordinates coarse} {fineCoordinates : Coordinates fine}
    {exteriors : Refinement.Exteriors fine} {sewing : exteriors.Sewing}
    {vertices : Refinement.VertexBank fine} {identified : sewing.Vertices vertices}
    {meshes : identified.Meshes}
    {sources : InverseSources cells savedPolynomial constants ceiling}
    (coarseOrdered : sources.depth ≤ coarseDepth)
    (refDepth : coarseDepth ≤ chosenDepth),
    1 < degree.value →
    ∀ (selected : Fin faces.regulars.length)
      (probes : ProbeQueries (coarse.mesh selected) (coarseCoordinates.get selected) curve.differentialDimension)
      (footprints : probes.Footprints 1)
      (bounds : Mesh.Coordinates.Evaluations.Bounds (coarse.mesh selected) (coarseCoordinates.get selected))
      (denominator : QueryAt.UniformPayment (faces.regularAt selected).clearance 0)
      (lower epsilon : Rational),
      lower = Curve.ordinaryProbeNormalizedLower
        (coarse.mesh selected) (coarseCoordinates.get selected) bounds →
      ∀ (lowerPos : 0 < lower) (epsPos : 0 < epsilon),
        epsilon ≤ 1 →
        (∀ reading, normSq reading ≤
          Curve.ordinaryProbeNormalizedUpper curve (faces.regularAt selected).cell.box denominator.lower →
            epsilon * (2 * normSq reading + 3) < lower / 4) →
        ∀ (tolerance : Rational)
          (coarsePaid : LeafRefinements (prepareLeafModels degree cells coarseDepth coarse coarseCoordinates
            sources coarseOrdered 0 0) tolerance)
          (areaFloor : coarsePaid.ProbeAreaFloor selected footprints epsilon)
          (spatialScale : Rational)
          (spatial : Selection spatialScale 0 (lower / 384))
          {coefficients : GaussianVector curve.differentialDimension}
          (rows : curve.RowPolynomials coefficients),
          NonzeroGaussianVector coefficients →
          1 ≤ Norm.vector coefficients →
          (∀ index, normSq (coefficients index) ≤ 2) →
          (∀ sheet : Fin degree.value,
            let oldModels := prepareLeafModels degree cells coarseDepth coarse coarseCoordinates
              sources coarseOrdered 0 0
            let oldRow := firstRow (coarse.mesh selected) (coarseCoordinates.get selected)
            let entry := ((oldModels.get selected).get oldRow).get sheet
            let payment := rows.preparePrimitivePayment entry.2.val.aligned.domain.2.val
              entry.2.val.region.bound entry.2.val.region.positive
            tolerance ≤ leafTolerance (epsilon ^ 2 / 2) payment.2.2.val ∧
            payment.2.2.val * tolerance ≤ epsilon ^ 2 / 2) →
          (∀ sheet : Fin degree.value,
            let oldModels := prepareLeafModels degree cells coarseDepth coarse coarseCoordinates
              sources coarseOrdered 0 0
            let oldRow := firstRow (coarse.mesh selected) (coarseCoordinates.get selected)
            let coarsePrimitives := prepareLeafPrimitives rows oldModels coarsePaid.stage
            denseLipschitzBound (((coarsePrimitives.get selected).get oldRow).get sheet).polynomial
              (((oldModels.get selected).get oldRow).get sheet).2.val.aligned.domain.2.val *
              ((coarseCoordinates.get selected).leaf (coarse.mesh selected) oldRow).1.val.diagonalSq ≤
              spatialScale) →
          ((InverseSources.EnergyPayments.build rows sources
            (commonProbeLoss lower (ProbeQueries.Footprints.commonArea areaFloor.1.val areaFloor.2.1.val epsilon)
              faces.regulars.length)
            (commonProbeLoss_positive lowerPos
              (ProbeQueries.Footprints.commonArea_positive areaFloor.1.property.1 areaFloor.2.1.property.1 epsPos)
              faces.regulars.length)
            (max 0 (coarseDepth + spatial.stage))).depth ≤ chosenDepth) →
          ∀ {fineTolerance : Rational},
            fineTolerance ≤ tolerance →
            ∀ (finePaid : LeafRefinements (prepareLeafModels degree cells chosenDepth fine fineCoordinates
                sources (coarseOrdered.trans refDepth) 0 0) fineTolerance)
              (primitives : LeafPrimitives rows (prepareLeafModels degree cells chosenDepth fine fineCoordinates
                sources (coarseOrdered.trans refDepth) 0 0) finePaid.stage)
              (assembly : Incidence meshes) (table : Fin assembly.count → PrimitiveValues 3),
              (∀ index, table index = primitives.cornerValues assembly index) →
              commonProbeHalfFloor lower
                  (ProbeQueries.Footprints.commonArea areaFloor.1.val areaFloor.2.1.val epsilon) ≤
                sumFin (fun index =>
                  let values := table index
                  AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
                    (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)))

set_option cleanup.letToHave false in
/-- Apply `normalizedProbe_ordinary_energy_lower` cleanly without dependent casts or structure unfolding. -/
private theorem cell_normalized_ordinary_energy_lower : cell_normalized_ordinary_energy_lowerStatement := by
  intro degree _DegreeShape curve _neighborhoods _higher _bank faces _frames _edges cells
    _savedPolynomial _constants _ceiling coarseDepth _chosenDepth coarse fine coarseCoordinates fineCoordinates
    _exteriors _sewing _vertices _identified _meshes sources coarseOrdered refDepth multipleSheets selected
    probes footprints bounds denominator lower epsilon lowerEq lowerPos epsPos epsLeOne epsPaid tolerance
    coarsePaid areaFloor spatialScale spatial _coefficients rows nonzero normalized unit tolPaid spatialPaid
    paidReady _fineTolerance fineLe finePaid primitives assembly table reads
  let oldModels := prepareLeafModels degree cells coarseDepth coarse coarseCoordinates sources coarseOrdered 0 0
  let oldRow := firstRow (coarse.mesh selected) (coarseCoordinates.get selected)
  let mkReq (sheet : Fin degree.value) :=
    let entry := ((oldModels.get selected).get oldRow).get sheet
    rows.preparePrimitivePayment entry.2.val.aligned.domain.2.val
      entry.2.val.region.bound entry.2.val.region.positive
  let requests : LeafModels.ProbeBounds rows oldModels selected oldRow :=
    DependentVector.ofFn mkReq
  have reqPaid (sheet : Fin degree.value) :
      tolerance ≤ leafTolerance (epsilon ^ 2 / 2) (requests.get sheet).2.2.val ∧
      (requests.get sheet).2.2.val * tolerance ≤ epsilon ^ 2 / 2 :=
    transport_tolPaid (DependentVector.ofFn_get mkReq sheet) (fun p => p.2.2.val) (tolPaid sheet)
  let coarsePrimitives := prepareLeafPrimitives rows oldModels coarsePaid.stage
  have remBound (probe : Fin curve.differentialDimension) (sheet : Fin degree.value) :
      let square := (footprints.get probe).get sheet
      let mixed := ((coarsePrimitives.get selected).get oldRow).get sheet
      (mixed.primitive.onBox square.2.val).remainderBound ≤ areaFloor.2.1.val :=
    (prepareLeafPrimitives_remainderBound_le rows unit oldModels coarsePaid.stage selected oldRow sheet
      ((footprints.get probe).get sheet).2.val).trans (areaFloor.2.1.property.2 probe sheet)
  let paid := InverseSources.EnergyPayments.build rows sources
    (commonProbeLoss lower (ProbeQueries.Footprints.commonArea areaFloor.1.val areaFloor.2.1.val epsilon)
      faces.regulars.length)
    (commonProbeLoss_positive lowerPos
      (ProbeQueries.Footprints.commonArea_positive areaFloor.1.property.1 areaFloor.2.1.property.1 epsPos)
      faces.regulars.length)
    (max 0 (coarseDepth + spatial.stage))
  exact (LeafPrimitives.normalizedProbe_ordinary_energy_lower
    (coarse := coarse) (fine := fine)
    (coarseCoordinates := coarseCoordinates) (fineCoordinates := fineCoordinates)
    (coarseCurrent := 0) (coarseStart := 0) (current := 0) (start := 0)
    (coarseStage := coarsePaid.stage) (floor := 0) (denominatorStart := 0)
    rows nonzero normalized unit multipleSheets coarseOrdered (coarseOrdered.trans refDepth) refDepth
    selected probes footprints bounds denominator
    lower epsilon areaFloor.1.val lowerEq epsPos epsLeOne epsPaid
    areaFloor.1.property.1 areaFloor.1.property.2
    requests tolerance reqPaid coarsePaid coarsePrimitives (Nat.le_refl _)
    areaFloor.2.1.val areaFloor.2.1.property.1 remBound
    spatialScale spatialPaid spatial paid paidReady fineLe finePaid primitives assembly table reads).2

set_option cleanup.letToHave false in
/-- Compute `(ordinaryFloor, tolerance, minimumDepth)` from a prepared coarse mesh and coordinates. -/
private def uniformOrdinaryFromCoarse {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : Framed.ChartDomains original}
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (scalars : ModelScalars prepared)
    (atLeastTwo : 2 ≤ sheets) (positiveDim : 0 < curve.differentialDimension)
    (selected : Fin prepared.faces.regulars.length) (coarseDepth : Nat)
    (coarseOrdered : scalars.2.2.depth ≤ coarseDepth)
    (coarse : Refinement prepared.cells coarseDepth)
    (coarseCoordinates : Coordinates coarse) : Rational × Rational × Nat :=
  let degree : Nat.Positive.RootDegree := ⟨sheets, neighborhoods.sheetsPositive⟩
  let oldModels := prepareLeafModels degree prepared.cells coarseDepth coarse coarseCoordinates
    scalars.2.2 coarseOrdered 0 0
  let coarseMesh := coarse.mesh selected
  let coarseBank := coarseCoordinates.get selected
  let oldRow := firstRow coarseMesh coarseBank
  let probes := prepareProbeQueries _ coarseMesh coarseBank curve.differentialDimension
  let bounds := prepareBounds coarseMesh coarseBank
  let footprints := probes.prepareFootprints 1 rat_zero_lt_one_uo
  let denominator := QueryAt.prepareUniformPayment (prepared.faces.regularAt selected).clearance 0
  let lower := Curve.ordinaryProbeNormalizedLower coarseMesh coarseBank bounds
  let lowerPos : 0 < lower := Curve.ordinaryProbeNormalizedLower_pos bounds positiveDim atLeastTwo
  let epsData := Curve.prepareNormalizedProbeEpsilon coarseMesh coarseBank bounds denominator lowerPos
  let tolData := prepareUniformToleranceForCell (degree := degree) oldModels selected oldRow
    epsData.val epsData.property.1
  let coarsePaid := prepareLeafRefinements (degree := degree) oldModels tolData.val tolData.property.1
  let areaFloor := coarsePaid.prepareProbeAreaFloor selected footprints epsData.val epsData.property.1
  let leaf := (coarseBank.leaf coarseMesh oldRow).1.val
  let spatial := prepareUniformSpatialForCell (degree := degree) oldModels selected oldRow
    coarsePaid.stage leaf lower lowerPos
  uniformOrdinaryFinal (degree := degree) scalars.2.2 coarseDepth lower lowerPos
    areaFloor.1.val areaFloor.2.1.val epsData.val
    areaFloor.1.property.1 areaFloor.2.1.property.1 epsData.property.1
    tolData.val spatial.stage

set_option cleanup.letToHave false in
/-- Depth domination of `uniformOrdinaryFromCoarse` over the inverse-source depth. -/
private theorem uniformOrdinaryFromCoarse_sources_le {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : Framed.ChartDomains original}
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (scalars : ModelScalars prepared)
    (atLeastTwo : 2 ≤ sheets) (positiveDim : 0 < curve.differentialDimension)
    (selected : Fin prepared.faces.regulars.length) (coarseDepth : Nat)
    (coarseOrdered : scalars.2.2.depth ≤ coarseDepth)
    (coarse : Refinement prepared.cells coarseDepth)
    (coarseCoordinates : Coordinates coarse) :
    scalars.2.2.depth ≤ (uniformOrdinaryFromCoarse prepared scalars atLeastTwo positiveDim selected coarseDepth
      coarseOrdered coarse coarseCoordinates).2.2 :=
  coarseOrdered.trans (Nat.Order.le_max_left coarseDepth _)

set_option cleanup.letToHave false in
/-- Closed specification statement for `uniformOrdinaryFromCoarse`. -/
private def uniformOrdinaryFromCoarse_specStatement : Prop :=
  ∀ {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : Framed.ChartDomains original}
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (scalars : ModelScalars prepared)
    (atLeastTwo : 2 ≤ sheets) (positiveDim : 0 < curve.differentialDimension)
    (selected : Fin prepared.faces.regulars.length) (coarseDepth : Nat)
    (coarseOrdered : scalars.2.2.depth ≤ coarseDepth)
    (coarse : Refinement prepared.cells coarseDepth)
    (coarseCoordinates : Coordinates coarse),
    let s := uniformOrdinaryFromCoarse prepared scalars atLeastTwo positiveDim selected coarseDepth
      coarseOrdered coarse coarseCoordinates
    0 < s.1 ∧ 0 < s.2.1 ∧
      ∀ {chosenDepth : Nat} (depthReady : s.2.2 ≤ chosenDepth)
        (fine : Refinement prepared.cells chosenDepth)
        (fineCoordinates : Coordinates fine)
        {exteriors : Refinement.Exteriors fine} {sewing : exteriors.Sewing}
        {vertices : Refinement.VertexBank fine} {identified : sewing.Vertices vertices}
        {meshes : identified.Meshes}
        {coefficients : GaussianVector curve.differentialDimension}
        (rows : curve.RowPolynomials coefficients)
        (_nonzero : NonzeroGaussianVector coefficients)
        (_normalized : 1 ≤ Norm.vector coefficients)
        (_unit : ∀ index, normSq (coefficients index) ≤ 2)
        {fineTolerance : Rational} (_fineLe : fineTolerance ≤ s.2.1)
        (finePaid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
          (prepareLeafModels ⟨sheets, neighborhoods.sheetsPositive⟩
            prepared.cells chosenDepth fine fineCoordinates scalars.2.2
            ((uniformOrdinaryFromCoarse_sources_le prepared scalars atLeastTwo positiveDim selected coarseDepth
              coarseOrdered coarse coarseCoordinates).trans depthReady) 0 0) fineTolerance)
        (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows
          (prepareLeafModels ⟨sheets, neighborhoods.sheetsPositive⟩
            prepared.cells chosenDepth fine fineCoordinates scalars.2.2
            ((uniformOrdinaryFromCoarse_sources_le prepared scalars atLeastTwo positiveDim selected coarseDepth
              coarseOrdered coarse coarseCoordinates).trans depthReady) 0 0) finePaid.stage)
        (assembly : Incidence meshes) (table : Fin assembly.count → PrimitiveValues 3)
        (_reads : ∀ index, table index = primitives.cornerValues assembly index),
        s.1 ≤ sumFin (fun index =>
          let values := table index
          AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
            (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)))

set_option cleanup.letToHave false in
/-- Complete positivity and lower-bound specification of `uniformOrdinaryFromCoarse`. -/
private theorem uniformOrdinaryFromCoarse_spec : uniformOrdinaryFromCoarse_specStatement := by
  intro sheets _DegreeShape curve neighborhoods _higher _original _domains prepared scalars
    atLeastTwo positiveDim selected coarseDepth coarseOrdered coarse coarseCoordinates _s
  let degree : Nat.Positive.RootDegree := ⟨sheets, neighborhoods.sheetsPositive⟩
  let oldModels := prepareLeafModels degree prepared.cells coarseDepth coarse coarseCoordinates
    scalars.2.2 coarseOrdered 0 0
  let coarseMesh := coarse.mesh selected
  let coarseBank := coarseCoordinates.get selected
  let oldRow := firstRow coarseMesh coarseBank
  let probes := prepareProbeQueries _ coarseMesh coarseBank curve.differentialDimension
  let bounds := prepareBounds coarseMesh coarseBank
  let footprints := probes.prepareFootprints 1 rat_zero_lt_one_uo
  let denominator := QueryAt.prepareUniformPayment (prepared.faces.regularAt selected).clearance 0
  let lower := Curve.ordinaryProbeNormalizedLower coarseMesh coarseBank bounds
  let lowerPos : 0 < lower := Curve.ordinaryProbeNormalizedLower_pos bounds positiveDim atLeastTwo
  let epsData := Curve.prepareNormalizedProbeEpsilon coarseMesh coarseBank bounds denominator lowerPos
  let tolData := prepareUniformToleranceForCell (degree := degree) oldModels selected oldRow
    epsData.val epsData.property.1
  let coarsePaid := prepareLeafRefinements (degree := degree) oldModels tolData.val tolData.property.1
  let areaFloor := coarsePaid.prepareProbeAreaFloor selected footprints epsData.val epsData.property.1
  let rawArea := ProbeQueries.Footprints.commonArea areaFloor.1.val areaFloor.2.1.val epsData.val
  let rawAreaPos : 0 < rawArea :=
    ProbeQueries.Footprints.commonArea_positive areaFloor.1.property.1 areaFloor.2.1.property.1 epsData.property.1
  let leaf := (coarseBank.leaf coarseMesh oldRow).1.val
  let spatial := prepareUniformSpatialForCell (degree := degree) oldModels selected oldRow
    coarsePaid.stage leaf lower lowerPos
  let lossShare := commonProbeLoss lower rawArea prepared.faces.regulars.length
  let lossSharePos : 0 < lossShare := commonProbeLoss_positive lowerPos rawAreaPos prepared.faces.regulars.length
  refine ⟨commonProbeHalfFloor_positive lowerPos rawAreaPos,
    tolData.property.1,
    fun {_chosenDepth} depthReady fine fineCoordinates
      {_exteriors} {_sewing} {_vertices} {_identified} {_meshes} {_coefficients}
      rows nonzero normalized unit {_fineTolerance} fineLe finePaid primitives assembly table reads =>
      cell_normalized_ordinary_energy_lower (degree := degree) (cells := prepared.cells) (sources := scalars.2.2)
        coarseOrdered ((Nat.Order.le_max_left coarseDepth _).trans depthReady) atLeastTwo selected probes footprints
        bounds denominator lower epsData.val rfl lowerPos epsData.property.1 epsData.property.2.1 epsData.property.2.2
        tolData.val coarsePaid areaFloor
        (maximum (uniformSheetSpatial (degree := degree) oldModels selected oldRow coarsePaid.stage leaf))
        spatial rows nonzero normalized unit
        (sheet_payment_le_uniform (degree := degree) oldModels selected oldRow epsData.property.1 rows unit)
        (sheet_spatial_le_uniform (degree := degree) (coarseStage := coarsePaid.stage) oldModels selected oldRow
          leaf rows unit)
        ((cellUniformLossDepth_ge (degree := degree) scalars.2.2 lossShare lossSharePos
          (max 0 (coarseDepth + spatial.stage)) rows unit).trans
          ((Nat.Order.le_max_right coarseDepth _).trans depthReady))
        fineLe finePaid primitives assembly table reads⟩

set_option cleanup.letToHave false in
/-- Compute the cached scalar triple `(ordinaryFloor, tolerance, minimumDepth)` once. -/
private def uniformOrdinaryScalars {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : Framed.ChartDomains original}
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (scalars : ModelScalars prepared)
    (atLeastTwo : 2 ≤ sheets) (positiveDim : 0 < curve.differentialDimension) :
    Rational × Rational × Nat :=
  let selected : Fin prepared.faces.regulars.length := (domains.val.holeNeighbors prepared.faces).firstBottom.val
  let coarseDepth := max prepared.cells.depth scalars.2.2.depth
  let coarseOrdered : scalars.2.2.depth ≤ coarseDepth := Nat.Order.le_max_right _ _
  let coarse := (prepared.refined.withDepthFloor prepared.ambient prepared.ambient_eq coarseDepth
    (Nat.Order.le_max_left _ _)).val
  uniformOrdinaryFromCoarse prepared scalars atLeastTwo positiveDim selected coarseDepth coarseOrdered
    coarse coarse.prepareCoordinates

set_option cleanup.letToHave false in
/-- Positivity of the ordinary floor in `uniformOrdinaryScalars`. -/
private theorem uniformOrdinaryScalars_floor_pos {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : Framed.ChartDomains original}
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (scalars : ModelScalars prepared)
    (atLeastTwo : 2 ≤ sheets) (positiveDim : 0 < curve.differentialDimension) :
    0 < (uniformOrdinaryScalars prepared scalars atLeastTwo positiveDim).1 :=
  let selected : Fin prepared.faces.regulars.length := (domains.val.holeNeighbors prepared.faces).firstBottom.val
  let coarseDepth := max prepared.cells.depth scalars.2.2.depth
  let coarseOrdered : scalars.2.2.depth ≤ coarseDepth := Nat.Order.le_max_right _ _
  let coarse := (prepared.refined.withDepthFloor prepared.ambient prepared.ambient_eq coarseDepth
    (Nat.Order.le_max_left _ _)).val
  (uniformOrdinaryFromCoarse_spec prepared scalars atLeastTwo positiveDim selected coarseDepth coarseOrdered
    coarse coarse.prepareCoordinates).1

set_option cleanup.letToHave false in
/-- Positivity of the uniform tolerance in `uniformOrdinaryScalars`. -/
private theorem uniformOrdinaryScalars_tol_pos {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : Framed.ChartDomains original}
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (scalars : ModelScalars prepared)
    (atLeastTwo : 2 ≤ sheets) (positiveDim : 0 < curve.differentialDimension) :
    0 < (uniformOrdinaryScalars prepared scalars atLeastTwo positiveDim).2.1 :=
  let selected : Fin prepared.faces.regulars.length := (domains.val.holeNeighbors prepared.faces).firstBottom.val
  let coarseDepth := max prepared.cells.depth scalars.2.2.depth
  let coarseOrdered : scalars.2.2.depth ≤ coarseDepth := Nat.Order.le_max_right _ _
  let coarse := (prepared.refined.withDepthFloor prepared.ambient prepared.ambient_eq coarseDepth
    (Nat.Order.le_max_left _ _)).val
  (uniformOrdinaryFromCoarse_spec prepared scalars atLeastTwo positiveDim selected coarseDepth coarseOrdered
    coarse coarse.prepareCoordinates).2.1

set_option cleanup.letToHave false in
/-- Depth domination of `uniformOrdinaryScalars` over the inverse-source depth. -/
private theorem uniformOrdinaryScalars_sources_le {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : Framed.ChartDomains original}
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (scalars : ModelScalars prepared)
    (atLeastTwo : 2 ≤ sheets) (positiveDim : 0 < curve.differentialDimension) :
    scalars.2.2.depth ≤ (uniformOrdinaryScalars prepared scalars atLeastTwo positiveDim).2.2 :=
  let selected : Fin prepared.faces.regulars.length := (domains.val.holeNeighbors prepared.faces).firstBottom.val
  let coarseDepth := max prepared.cells.depth scalars.2.2.depth
  let coarseOrdered : scalars.2.2.depth ≤ coarseDepth := Nat.Order.le_max_right _ _
  let coarse := (prepared.refined.withDepthFloor prepared.ambient prepared.ambient_eq coarseDepth
    (Nat.Order.le_max_left _ _)).val
  uniformOrdinaryFromCoarse_sources_le prepared scalars atLeastTwo positiveDim selected coarseDepth coarseOrdered
    coarse coarse.prepareCoordinates

set_option cleanup.letToHave false in
/-- Closed lower-bound statement for `uniformOrdinaryScalars`. -/
private def uniformOrdinaryScalars_lowerStatement : Prop :=
  ∀ {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : Framed.ChartDomains original}
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (scalars : ModelScalars prepared)
    (atLeastTwo : 2 ≤ sheets) (positiveDim : 0 < curve.differentialDimension),
    let s := uniformOrdinaryScalars prepared scalars atLeastTwo positiveDim
    ∀ {chosenDepth : Nat} (depthReady : s.2.2 ≤ chosenDepth)
      (fine : Refinement prepared.cells chosenDepth)
      (fineCoordinates : Coordinates fine)
      {exteriors : Refinement.Exteriors fine} {sewing : exteriors.Sewing}
      {vertices : Refinement.VertexBank fine} {identified : sewing.Vertices vertices}
      {meshes : identified.Meshes}
      {coefficients : GaussianVector curve.differentialDimension}
      (rows : curve.RowPolynomials coefficients)
      (_nonzero : NonzeroGaussianVector coefficients)
      (_normalized : 1 ≤ Norm.vector coefficients)
      (_unit : ∀ index, normSq (coefficients index) ≤ 2)
      {fineTolerance : Rational} (_fineLe : fineTolerance ≤ s.2.1)
      (finePaid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        (prepareLeafModels ⟨sheets, neighborhoods.sheetsPositive⟩
          prepared.cells chosenDepth fine fineCoordinates scalars.2.2
          ((uniformOrdinaryScalars_sources_le prepared scalars atLeastTwo positiveDim).trans depthReady) 0 0)
        fineTolerance)
      (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows
        (prepareLeafModels ⟨sheets, neighborhoods.sheetsPositive⟩
          prepared.cells chosenDepth fine fineCoordinates scalars.2.2
          ((uniformOrdinaryScalars_sources_le prepared scalars atLeastTwo positiveDim).trans depthReady) 0 0)
        finePaid.stage)
      (assembly : Incidence meshes) (table : Fin assembly.count → PrimitiveValues 3)
      (_reads : ∀ index, table index = primitives.cornerValues assembly index),
      s.1 ≤ sumFin (fun index =>
        let values := table index
        AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
          (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)))

set_option cleanup.letToHave false in
/-- Ordinary energy lower bound certified for `uniformOrdinaryScalars`. -/
private theorem uniformOrdinaryScalars_lower : uniformOrdinaryScalars_lowerStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original domains prepared scalars
    atLeastTwo positiveDim _s
  let selected : Fin prepared.faces.regulars.length := (domains.val.holeNeighbors prepared.faces).firstBottom.val
  let coarseDepth := max prepared.cells.depth scalars.2.2.depth
  let coarseOrdered : scalars.2.2.depth ≤ coarseDepth := Nat.Order.le_max_right _ _
  let coarse := (prepared.refined.withDepthFloor prepared.ambient prepared.ambient_eq coarseDepth
    (Nat.Order.le_max_left _ _)).val
  exact fun {chosenDepth} => (uniformOrdinaryFromCoarse_spec prepared scalars atLeastTwo positiveDim selected
    coarseDepth coarseOrdered coarse coarse.prepareCoordinates).2.2 (chosenDepth := chosenDepth)

set_option cleanup.letToHave false in
/-- Prepare the coefficient-independent ordinary energy floor and fine mesh depth. -/
public def prepareUniformOrdinary {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : Framed.ChartDomains original}
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (scalars : ModelScalars prepared)
    (atLeastTwo : 2 ≤ sheets) (positiveDim : 0 < curve.differentialDimension) :
    UniformOrdinaryFloor prepared scalars :=
  let s := uniformOrdinaryScalars prepared scalars atLeastTwo positiveDim
  UniformOrdinaryFloor.mk
    s.1
    (uniformOrdinaryScalars_floor_pos prepared scalars atLeastTwo positiveDim)
    s.2.1
    (uniformOrdinaryScalars_tol_pos prepared scalars atLeastTwo positiveDim)
    s.2.2
    (uniformOrdinaryScalars_sources_le prepared scalars atLeastTwo positiveDim)
    (uniformOrdinaryScalars_lower prepared scalars atLeastTwo positiveDim)

end Purelib.Curves.Superelliptic.Periods.HigherDegree
