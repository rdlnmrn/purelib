module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source.FootprintCommon.Area
import Purelib.Curves.Superelliptic.Differentials.FaceProbes.PositiveTriangle.Remainder
public import Purelib.Curves.Superelliptic.Differentials.FaceProbes.PositiveTriangle
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.InverseModel.Coverage

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Common area and ordinary loss for the actual prepared protected probe triangle -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes
namespace Refinement.Coordinates

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Mesh.Coordinates (ProbeQueries firstRow)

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

variable {coefficients : GaussianVector curve.differentialDimension}

set_option cleanup.letToHave false in
/-- The paid probe area and ordinary loss shares fit the exact original prepared triangle.

Both original model and observation indices are read from the same paid
coarse leaf table. The triangle uses the actual selected native probe,
its retained square and derivative reading.
-/
public theorem probeAreaFloor_le_prepared (paid : LeafRefinements models tolerance)
    (ordered : sources.depth ≤ depth) (cell : Fin faces.regulars.length)
    {probes : ProbeQueries (coarse.mesh cell) (coordinates.get cell) curve.differentialDimension}
    {cap : Rational} (footprints : probes.Footprints cap) {epsilon lower : Rational}
    (areaFloor : paid.ProbeAreaFloor cell footprints epsilon)
    (rows : curve.RowPolynomials coefficients) (normalized : ∀ coordinate, normSq (coefficients coordinate) ≤ 2)
    (probe : Fin curve.differentialDimension) (sheet : Fin degree.value)
    (epsilonPositive : 0 < epsilon) (epsilonUnit : epsilon ≤ 1) (lowerPositive : 0 < lower) :
    let row := firstRow (coarse.mesh cell) (coordinates.get cell)
    let native : Mesh.Coordinates.FaceIndex (coordinates.get cell) := ⟨row, sheet, 0⟩
    let retained := (((models.get cell).get row).get sheet).2.val
    let original := paid.get cell native
    let footprint := (footprints.get probe).get sheet
    let index := paid.stage
    let stage := paid.leafObservationStage cell row
    let point := (probes.get probe sheet).input.sample 0
    let reading := rows.ordinaryProbeReciprocalReading probes probe sheet stage
    ∀ (bounds : rows.PrimitivePayment retained.aligned.domain.2.val retained.region.bound)
      (centerPaid : bounds.2.2.val * tolerance ≤ epsilon ^ 2 / 2)
      (readingLower : lower ≤ normSq reading) (energyPaid : epsilon * (2 * normSq reading + 3) < lower / 4),
    let within := footprint.refines_leaf.trans (LeafModels.wholeLeaf_refines models ordered cell row sheet)
    let mixed := rows.prepareBoundaryPrimitive retained index
    let saved := rows.prepareProtectedProbeTriangle probes probe sheet footprint retained original bounds
      index mixed (paid.get_le_stage cell native) stage (paid.clock_le_leafObservationStage cell native)
      within point reading rfl rfl epsilon lower epsilonPositive epsilonUnit centerPaid readingLower energyPaid
    areaFloor.2.2.val ≤ saved.2.step ^ 2 / 2 ∧
      sumFin (fun _ : Fin faces.regulars.length =>
        InverseSources.EnergyPayments.commonProbeLoss lower areaFloor.2.2.val faces.regulars.length) ≤
        saved.2.affineFootprintFloor / 2 := by
  intro row native retained original footprint index stage point reading
    bounds centerPaid readingLower energyPaid within mixed saved
  have literal := rows.prepareProtectedProbeTriangle_remainderBound_le normalized probes probe sheet footprint
    retained original bounds index (paid.get_le_stage cell native) stage
    (paid.clock_le_leafObservationStage cell native) within point reading rfl rfl epsilon lower
    epsilonPositive epsilonUnit centerPaid readingLower energyPaid
  have remainder : saved.1.val.remainderBound ≤ areaFloor.2.1.val :=
    literal.trans (areaFloor.2.1.property.2 probe sheet)
  have area : areaFloor.2.2.val ≤ saved.2.step ^ 2 / 2 :=
    areaFloor.2.2.property.1.trans_le (ProbeQueries.Footprints.commonArea_le saved.2
      areaFloor.1.property.1 (areaFloor.1.property.2 probe sheet) remainder epsilonPositive)
  exact ⟨area, InverseSources.EnergyPayments.commonProbeLosses_le saved.2 readingLower area lowerPositive
    areaFloor.2.2.property.2 footprint.1.property.2.1 epsilonPositive faces.regulars.length⟩

end LeafRefinements
end Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes
