module

public import Purelib.Approximation.Rational.Geometric.Search
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Readings
import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanRequirements
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Tactic.Ring

/-! # Non-circular infinity-rim disk observation stage selection -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound denseLipschitzBound_pos)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments

/-- Positive endpoint observation target `(allowance / 16) / (4 * max 1 lipschitz)` for one disk rim. -/
@[expose] public def rimEndpointTarget (lipschitz allowance : Rational) (allowancePos : 0 < allowance) :
    { value : Rational // 0 < value } :=
  let sLip := max 1 lipschitz
  let sLipPos : (0 : Rational) < sLip := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  let pos16 : (0 : Rational) < 16 := by decide +kernel
  ⟨(allowance / 16) / (4 * sLip),
    Field.div_pos_direct (Field.div_pos_direct allowancePos pos16)
      (Arithmetic.mul_pos_direct (by decide) sLipPos)⟩

/-- Scalar algebraic bound: paying both rim endpoints with `rimEndpointTarget` keeps total error at most `allowance`. -/
public theorem rim_endpoint_total_le {lipschitz allowance obsFirst obsFinish : Rational}
    (allowancePos : 0 < allowance) (lipNonneg : 0 ≤ lipschitz)
    (obsFirstLe : obsFirst ≤ (rimEndpointTarget lipschitz allowance allowancePos).val)
    (obsFinishLe : obsFinish ≤ (rimEndpointTarget lipschitz allowance allowancePos).val) :
    let target := (rimEndpointTarget lipschitz allowance allowancePos).val
    let finishError := lipschitz * (2 * (target + obsFinish))
    let firstError := lipschitz * (2 * (target + obsFirst))
    2 * (allowance / 4 + 2 * (finishError + firstError)) ≤ allowance := by
  intro target finishError firstError
  let sLip := max 1 lipschitz
  have sLipPos : (0 : Rational) < sLip := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have denomPos : (0 : Rational) < 4 * sLip := Arithmetic.mul_pos_direct (by decide) sLipPos
  have targetPos : 0 < target := (rimEndpointTarget lipschitz allowance allowancePos).property
  have boundOne (obs : Rational) (h : obs ≤ target) : lipschitz * (2 * (target + obs)) ≤ allowance / 16 := by
    have s1 : 2 * (target + obs) ≤ 4 * target :=
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (Basic.le_refl target) h) (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1)
    have s2 : lipschitz * (2 * (target + obs)) ≤ sLip * (4 * target) := by
      have step := Arithmetic.mul_le_mul_of_nonneg_left_direct s1 lipNonneg
      have nonneg : 0 ≤ 4 * target := Arithmetic.mul_nonneg_direct (by decide) targetPos.le
      exact step.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_right 1 lipschitz) nonneg)
    refine s2.trans_eq ?_
    have cancel := Rat.Fraction.Field.div_mul_cancel_of_ne (allowance / 16) (4 * sLip) denomPos.ne'
    calc
      sLip * (4 * target) = target * (4 * sLip) := by ring1
      _ = allowance / 16 := cancel
  have hFin := boundOne obsFinish obsFinishLe
  have hFirst := boundOne obsFirst obsFirstLe
  have total := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (Basic.le_refl (allowance / 4))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct hFin hFirst)
        (by decide : (0 : Rational) ≤ 2)))
    (by decide : (0 : Rational) ≤ 2)
  refine total.trans_eq ?_
  have pos16 : (0 : Rational) < 16 := by decide +kernel
  have h4 := Rat.Fraction.Field.div_mul_cancel_of_ne allowance 4 (by decide : (4 : Rational) ≠ 0)
  have h16 := Rat.Fraction.Field.div_mul_cancel_of_ne allowance 16 pos16.ne'
  apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (4 : Rational) ≠ 0)
  calc
    2 * (allowance / 4 + 2 * (allowance / 16 + allowance / 16)) * 4 =
        (allowance / 4) * 4 * 2 + (allowance / 16) * 16 * 2 := by ring1
    _ = allowance * 2 + allowance * 2 := by rw [h4, h16]
    _ = allowance * 4 := by ring1

/-- Lipschitz constant of the prepared infinity disk primitive for one component and model stage. -/
@[expose] public def rimDiskLipschitz {sheets : Nat} {curve : Curve sheets}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (diskModelStage : Nat)
    (chart : Fin products.components.components.length) : Rational :=
  let retained := prepareReciprocals charts rows 3
  denseLipschitzBound (retained.prepareMixed chart diskModelStage).primitive.value (retained.seed chart).domain

section Schedule

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}
  {products : RootProducts curve} {charts : ComponentCoordinates products}
  {refCoeffs : GaussianVector curve.differentialDimension}
  {refRows : curve.RowPolynomials refCoeffs} {movementStart : Nat}
  {grid : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher movementStart}
  {sourceFloor frameRequest : Nat}
  {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- Select one common infinity-disk observation stage paying every rim endpoint error across all components. -/
public def prepareRimObservationStage
    (payments : SourcePayments.{0} grid (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (sameMesh :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (diskModelStage : Nat)
    (allowance : Rational) (allowancePos : 0 < allowance) : Nat :=
  let chartAt := (attachedComponentBijection payments sameMesh perimeter).val.forward
  finMaxNat 0 fun component : Fin perimeter.decomposition.components.length =>
    let lip := rimDiskLipschitz charts rows diskModelStage (chartAt component)
    let target := rimEndpointTarget lip allowance allowancePos
    finMaxNat 0 fun position : Fin (perimeter.componentWordAt component).length =>
      let param := (cappedRimParameters (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
        perimeter component position intervals intervalsRead).2.2.2.1.val
      (Selection.build param.errorScale param.errorScale_nonneg 0 target.val target.property).stage

end Schedule

set_option cleanup.letToHave false in
/-- Closed statement: every observation stage at or above `prepareRimObservationStage` pays every rim endpoint. -/
@[expose] public def RimObservationStagePaid : Prop :=
  ∀ {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} {charts : ComponentCoordinates products}
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs} {movementStart : Nat}
    {grid : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher movementStart}
    {sourceFloor frameRequest : Nat}
    {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}
    (payments : SourcePayments.{0} grid (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (sameMesh :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (diskModelStage : Nat)
    (allowance : Rational) (allowancePos : 0 < allowance)
    (obsStage : Nat),
    prepareRimObservationStage (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
      perimeter intervals intervalsRead rows diskModelStage allowance allowancePos ≤ obsStage →
    ∀ (component : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt component).length),
      let chart := (attachedComponentBijection payments sameMesh perimeter).val.forward component
      let lip := rimDiskLipschitz charts rows diskModelStage chart
      let param := (cappedRimParameters (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
        perimeter component position intervals intervalsRead).2.2.2.1.val
      quarterRadius param.errorScale obsStage ≤ (rimEndpointTarget lip allowance allowancePos).val

set_option cleanup.letToHave false in
/-- Every observation stage at or above `prepareRimObservationStage` pays every rim endpoint's `rimEndpointTarget`. -/
public theorem rimObservationStage_paid : RimObservationStagePaid := by
  intro sheets curve neighborhoods higher products charts refCoeffs refRows movementStart grid sourceFloor
    frameRequest source domains prepared realized collarStart collarRequest squareAt collars fine fineRealized
    caps attached payments sameOrdinary sameMesh perimeter intervals intervalsRead coefficients rows diskModelStage
    allowance allowancePos obsStage stageGe component position chart lip param
  let chartAt := (attachedComponentBijection payments sameMesh perimeter).val.forward
  let target := rimEndpointTarget lip allowance allowancePos
  let sel := Selection.build param.errorScale param.errorScale_nonneg 0 target.val target.property
  have posGe : sel.stage ≤ obsStage :=
    ((le_finMaxNat 0 (fun p : Fin (perimeter.componentWordAt component).length =>
        let pm := (cappedRimParameters (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
          perimeter component p intervals intervalsRead).2.2.2.1.val
        (Selection.build pm.errorScale pm.errorScale_nonneg 0 target.val target.property).stage) position).trans
      (le_finMaxNat 0 (fun c : Fin perimeter.decomposition.components.length =>
        let l := rimDiskLipschitz charts rows diskModelStage (chartAt c)
        let t := rimEndpointTarget l allowance allowancePos
        finMaxNat 0 fun p : Fin (perimeter.componentWordAt c).length =>
          let pm := (cappedRimParameters (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
            perimeter c p intervals intervalsRead).2.2.2.1.val
          (Selection.build pm.errorScale pm.errorScale_nonneg 0 t.val t.property).stage) component)).trans
      stageGe
  exact (sel.later_accurate posGe).le

end Purelib.Curves.Superelliptic.Periods.HigherDegree
