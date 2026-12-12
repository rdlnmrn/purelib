module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source.Footprint.Common
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Remainder
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.ProbeRadius
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Order

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # One Taylor remainder ceiling on the original retained ordinary probe bank -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes
namespace Refinement.Coordinates

open Purelib
open Purelib.Data
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.List.Rat (maximum le_maximum_of_mem maximum_nonneg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Bounds.Coefficients (Envelope)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Mesh.Coordinates (ProbeQueries firstRow)
open Curve.RowPolynomials (boundaryPrimitiveRemainderBound)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {depth : Nat} {coarse : Refinement cells depth} {coordinates : Coordinates coarse}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : InverseSources cells savedPolynomial constants ceiling} {current start : Nat}
  {models : LeafModels coordinates sources current start} {tolerance : Rational}

namespace LeafRefinements

/-- The fixed coefficient envelope of the original retained first-leaf Model on a physical sheet. -/
private def probeSheetEnvelope (paid : LeafRefinements models tolerance) (cell : Fin faces.regulars.length)
    (sheet : Fin degree.value) : Envelope :=
  let row := firstRow (coarse.mesh cell) (coordinates.get cell)
  let retained := (((models.get cell).get row).get sheet).2.val
  let fixed := retained.aligned.model.refinePower retained.aligned.scalars.inverse
    retained.aligned.scalars.inverseData.property paid.stage
  (curve.reciprocalEnvelope fixed.value).antiderivative

set_option cleanup.letToHave false in
/-- A common nonnegative Horner ceiling for every original probe and physical sheet.

Each scalar refers to the same first-leaf boundary Model at the common
original refinement index and to that probe's own retained footprint.
-/
@[expose] public def ProbeRemainder (paid : LeafRefinements models tolerance) (cell : Fin faces.regulars.length)
    {probes : ProbeQueries (coarse.mesh cell) (coordinates.get cell) curve.differentialDimension}
    {cap : Rational} (footprints : probes.Footprints cap) : Type :=
  let row := firstRow (coarse.mesh cell) (coordinates.get cell)
  {remainder : Rational // 0 ≤ remainder ∧ ∀ probe sheet,
    boundaryPrimitiveRemainderBound (((models.get cell).get row).get sheet).2.val paid.stage
      ((footprints.get probe).get sheet).2.val ≤ remainder}

set_option cleanup.letToHave false in
/-- Prepare the original probe bank's common coefficient-independent Horner ceiling.

The sheet callback reads its fixed Model and computes one coefficient
envelope before visiting all original probe boxes on that sheet.
-/
public def prepareProbeRemainder (paid : LeafRefinements models tolerance) (cell : Fin faces.regulars.length)
    {probes : ProbeQueries (coarse.mesh cell) (coordinates.get cell) curve.differentialDimension}
    {cap : Rational} (footprints : probes.Footprints cap) : paid.ProbeRemainder cell footprints := by
  let boxes (sheet : Fin degree.value) :=
    let envelope := probeSheetEnvelope paid cell sheet
    List.ofFn fun probe : Fin curve.differentialDimension =>
      envelope.remainderBound ((footprints.get probe).get sheet).2.val
  let perSheet (sheet : Fin degree.value) := maximum 1 (boxes sheet)
  let allSheets := List.ofFn perSheet
  refine ⟨maximum 1 allSheets, maximum_nonneg (by decide : (0 : Rational) ≤ 1) _, ?_⟩
  intro probe sheet
  let box := ((footprints.get probe).get sheet).2.val
  let single := (probeSheetEnvelope paid cell sheet).remainderBound box
  have probeBound : single ≤ perSheet sheet :=
    le_maximum_of_mem 1 (mem_ofFn.mpr ⟨probe, rfl⟩ : single ∈ boxes sheet)
  exact probeBound.trans (le_maximum_of_mem 1 (mem_ofFn.mpr ⟨sheet, rfl⟩ : perSheet sheet ∈ allSheets))

end LeafRefinements
end Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes
