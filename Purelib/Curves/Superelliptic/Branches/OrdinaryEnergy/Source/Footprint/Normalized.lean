module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source.Footprint.Common
public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform.AffineReferenceFootprint.Tolerance
public import Purelib.Curves.Superelliptic.Differentials.FaceProbes.Normalized
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.ProbeRadius
import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source.Footprint.Probes
import Purelib.Curves.Superelliptic.Branches.MeshCoords.InverseModel.Coverage
import Purelib.Curves.Superelliptic.Differentials.FaceProbes.PositiveTriangle.Remainder
import Purelib.Data.Nat.Order

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Signed ordinary energy of the original normalized probes on one paid fine mesh -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Energy
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Mesh.Coordinates (FaceIndex ProbeQueries QueryAt firstRow)
open Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive (leafTolerance)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive.LeafTriangle
  (prepareDescendantPayment)

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

open Exteriors.Sewing.Vertices.Meshes (Incidence)
open InverseSources.EnergyPayments (commonProbeHalfFloor commonProbeLoss)

set_option cleanup.letToHave false in
/-- Closed statement that the paid fine ordinary assembly retains the common positive bound for a normalized vector. -/
@[expose] public def LeafPrimitives.NormalizedProbeOrdinaryEnergyLowerStatement : Prop :=
  ∀ {coarseDepth chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
    {DegreeShape : CoefficientPolynomial → Type} {curve : Curve degree.value DegreeShape}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {bank : BranchGrid neighborhoods higher} {faces : PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid degree} {edges : Power.Grid.EdgeBank frames}
    {cells : faces.CellMeshes edges} {coarse : PuncturedFaces.CellMeshes.Refinement cells coarseDepth}
    {fine : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}
    {coarseCoordinates : Coordinates coarse} {fineCoordinates : Coordinates fine}
    {exteriors : Exteriors fine} {sewing : exteriors.Sewing} {vertices : VertexBank fine}
    {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
    {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants degree}
    {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
    {sources : InverseSources cells savedPolynomial constants ceiling}
    {coarseCurrent coarseStart current start coarseStage floor denominatorStart : Nat}
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (_nonzero : NonzeroGaussianVector coefficients) (_normalized : 1 ≤ Norm.vector coefficients)
    (_unit : ∀ index, normSq (coefficients index) ≤ 2) (_multipleSheets : 1 < degree.value)
    (coarseOrdered : sources.depth ≤ coarseDepth) (fineOrdered : sources.depth ≤ chosenDepth)
    (_refinementDepth : coarseDepth ≤ chosenDepth) (selected : Fin faces.regulars.length)
    (probes : ProbeQueries (coarse.mesh selected) (coarseCoordinates.get selected) curve.differentialDimension)
    {cap : Rational} (footprints : probes.Footprints cap)
    (bounds : Mesh.Coordinates.Evaluations.Bounds (coarse.mesh selected) (coarseCoordinates.get selected))
    (denominator : QueryAt.UniformPayment (faces.regularAt selected).clearance denominatorStart)
    (lower epsilon radius : Rational)
    (_lowerRead : lower = Curve.ordinaryProbeNormalizedLower (coarse.mesh selected) (coarseCoordinates.get selected)
      bounds)
    (_epsilonPositive : 0 < epsilon) (_epsilonUnit : epsilon ≤ 1)
    (_epsilonPaid : ∀ reading, normSq reading ≤
      Curve.ordinaryProbeNormalizedUpper curve (faces.regularAt selected).cell.box denominator.lower →
        epsilon * (2 * normSq reading + 3) < lower / 4)
    (_radiusPositive : 0 < radius)
    (_radiusBound : ∀ probe sheet, radius ≤ ((footprints.get probe).get sheet).1.val),
    let coarseMesh := coarse.mesh selected
    let coarseBank := coarseCoordinates.get selected
    let oldRow := firstRow coarseMesh coarseBank
    let oldModels := prepareLeafModels degree cells coarseDepth coarse coarseCoordinates sources
      coarseOrdered coarseCurrent coarseStart
    let fineModels := prepareLeafModels degree cells chosenDepth fine fineCoordinates sources fineOrdered current start
    ∀ (requests : LeafModels.ProbeBounds rows oldModels selected oldRow)
      (tolerance : Rational)
      (_requestsPaid : ∀ sheet : Fin degree.value,
        tolerance ≤ leafTolerance (epsilon ^ 2 / 2) (requests.get sheet).2.2.val ∧
        (requests.get sheet).2.2.val * tolerance ≤ epsilon ^ 2 / 2)
      (coarsePaid : LeafRefinements oldModels tolerance)
      (coarsePrimitives : LeafPrimitives rows oldModels coarseStage)
      (_coarseLater : coarsePaid.stage ≤ coarseStage)
      (remainder : Rational) (_remainderNonnegative : 0 ≤ remainder)
      (_literalRemainder : ∀ probe sheet,
        let square := (footprints.get probe).get sheet
        let mixed := ((coarsePrimitives.get selected).get oldRow).get sheet
        (mixed.primitive.onBox square.2.val).remainderBound ≤ remainder),
    let area := ProbeQueries.Footprints.commonArea radius remainder epsilon
    ∀ (scale : Rational)
      (_scaleBound : ∀ sheet : Fin degree.value,
        denseLipschitzBound (((coarsePrimitives.get selected).get oldRow).get sheet).polynomial
          (((oldModels.get selected).get oldRow).get sheet).2.val.aligned.domain.2.val *
          (coarseBank.leaf coarseMesh oldRow).1.val.diagonalSq ≤ scale)
      (spatial : Selection scale 0 (lower / 384))
      (paid : InverseSources.EnergyPayments rows sources (commonProbeLoss lower area faces.regulars.length)
        (max floor (coarseDepth + spatial.stage)))
      (_paidReady : paid.depth ≤ chosenDepth)
      {fineTolerance : Rational} (_fineLe : fineTolerance ≤ tolerance)
      (finePaid : LeafRefinements fineModels fineTolerance)
      (primitives : LeafPrimitives rows fineModels finePaid.stage)
      (assembly : Incidence meshes) (table : Fin assembly.count → PrimitiveValues 3)
      (_reads : ∀ index, table index = primitives.cornerValues assembly index),
      0 < commonProbeHalfFloor lower area ∧
      commonProbeHalfFloor lower area ≤ sumFin (fun index =>
        let values := table index
        AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
          (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)))

set_option cleanup.letToHave false in
/-- The actual paid fine ordinary assembly has the common positive bound for a normalized coefficient vector.

The coarse and fine Models and their paid clocks are supplied once before
the proof inspects the finite probe family. The area input bounds the
literal restricted primitive on every original square at the retained
coarse stage. The original first-row probe and its physical sheet then
supply all center, triangle, native clipping and signed density data.
-/
public theorem LeafPrimitives.normalizedProbe_ordinary_energy_lower :
    LeafPrimitives.NormalizedProbeOrdinaryEnergyLowerStatement := by
  intro coarseDepth chosenDepth degree DegreeShape curve neighborhoods higher bank faces frames edges cells
    coarse fine coarseCoordinates fineCoordinates exteriors sewing vertices identified meshes savedPolynomial
    constants ceiling sources coarseCurrent coarseStart current start coarseStage floor denominatorStart
    coefficients rows nonzero normalized unit multipleSheets coarseOrdered fineOrdered refinementDepth selected
    probes cap footprints bounds denominator lower epsilon radius lowerRead epsilonPositive epsilonUnit
    epsilonPaid radiusPositive radiusBound coarseMesh coarseBank oldRow oldModels fineModels requests tolerance
    requestsPaid coarsePaid coarsePrimitives coarseLater remainder remainderNonnegative literalRemainder area
    scale scaleBound spatial paid paidReady fineTolerance fineLe finePaid primitives assembly table reads
  have lowerPositive := (Curve.ordinaryProbeNormalizedLower_pos bounds (Nat.zero_lt_of_lt nonzero.index.isLt)
    multipleSheets).trans_eq lowerRead.symm
  have areaPositive := ProbeQueries.Footprints.commonArea_positive radiusPositive
    remainderNonnegative epsilonPositive
  refine ⟨InverseSources.EnergyPayments.commonProbeHalfFloor_positive lowerPositive areaPositive, ?_⟩
  let clock := coarsePaid.leafObservationStage selected oldRow
  let observation := max denominator.selection.stage clock
  have denominatorLater : denominator.selection.stage ≤ observation :=
    (Data.Nat.Order.le_max_left _ _).trans_eq (Data.Nat.Order.max_eq_natMax _ _).symm
  have coarseClockLater : clock ≤ observation :=
    (Data.Nat.Order.le_max_right _ _).trans_eq (Data.Nat.Order.max_eq_natMax _ _).symm
  obtain ⟨probe, early, squareInside, normLower⟩ :=
    (rows.exists_normalized_protected_ordinaryProbe nonzero normalized probes bounds multipleSheets footprints
      denominator observation denominatorLater).2
  have readingLower := lowerRead.trans_le normLower
  let sheet := Fin.castLE (Nat.sub_le degree.value 1) early
  let square := (footprints.get probe).get sheet
  let old := ((oldModels.get selected).get oldRow).get sheet
  let oldPosition : FaceIndex coarseBank := ⟨oldRow, sheet, 0⟩
  let oldPaid := coarsePaid.get selected oldPosition
  let mixed := ((coarsePrimitives.get selected).get oldRow).get sheet
  let oldBounds := requests.get sheet
  let point := (probes.get probe sheet).input.sample 0
  let reading := rows.ordinaryProbeReciprocalReading probes probe sheet observation
  have oldRefined := (coarsePaid.get_le_stage selected oldPosition).trans coarseLater
  have oldObserved := (coarsePaid.clock_le_leafObservationStage selected oldPosition).trans coarseClockLater
  have centerPaid := (requestsPaid sheet).2
  have readingUpper := rows.ordinaryProbeReciprocalReading_le_normalizedUpper unit probes probe sheet denominator
    observation denominatorLater
  have energyPaid := epsilonPaid reading readingUpper
  have within := squareInside.trans (oldModels.wholeLeaf_refines coarseOrdered selected oldRow sheet)
  let saved := rows.prepareProtectedProbeTriangle probes probe sheet square old.2.val oldPaid oldBounds
    coarseStage mixed oldRefined observation oldObserved within point reading rfl rfl epsilon lower
    epsilonPositive epsilonUnit centerPaid readingLower energyPaid
  have remainderRead := rows.prepareProtectedProbeTriangle_remainderBound_eq probes probe sheet square
    old.2.val oldPaid oldBounds coarseStage mixed oldRefined observation oldObserved within point reading
    rfl rfl epsilon lower epsilonPositive epsilonUnit centerPaid readingLower energyPaid
  have remainderBound : saved.1.val.remainderBound ≤ remainder :=
    remainderRead.trans_le (literalRemainder probe sheet)
  have areaLower := ProbeQueries.Footprints.commonArea_le saved.2 radiusPositive
    (radiusBound probe sheet) remainderBound epsilonPositive
  let request := prepareDescendantPayment mixed oldBounds saved (lowerPositive.trans_le readingLower) epsilonPositive
  have affordable : tolerance ≤ request.2.val :=
    (requestsPaid sheet).1.trans_eq request.2.property.1.symm
  have spaceReady := InverseSources.EnergyPayments.commonProbeSpatial_depth_le spatial request.1
    (scaleBound sheet) readingLower coarseDepth floor
  have absoluteReady :
      request.depth ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
        |>.withDepthFloor coarseDepth).depth ≤ max floor (coarseDepth + spatial.stage) :=
    (congrArg request.depth (coarse.depth_eq selected)).trans_le spaceReady
  let extra := chosenDepth - coarseDepth
  have depth_eq : chosenDepth = coarseDepth + extra :=
    ((Nat.add_comm _ _).trans (Nat.sub_add_cancel refinementDepth)).symm
  have depthRead : ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
      |>.withDepthFloor chosenDepth).depth =
      ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
        |>.withDepthFloor coarseDepth).depth + extra :=
    (fine.depth_eq selected).trans (depth_eq.trans (congrArg (· + extra) (coarse.depth_eq selected).symm))
  let clipped := saved.2.prepareDescendantFootprint coarseMesh (fine.mesh selected) extra depthRead
    (Fin.cast coarseBank.count_eq oldRow)
  have lossBound := InverseSources.EnergyPayments.commonProbeLosses_le saved.2 readingLower areaLower lowerPositive
    areaPositive square.1.property.2.1 epsilonPositive faces.regulars.length
  have signed := LeafPrimitives.protectedProbe_ordinary_energy_lower
    (coarse := coarse) (fine := fine) (coarseCoordinates := coarseCoordinates) (fineCoordinates := fineCoordinates)
    (coarseCurrent := coarseCurrent) (coarseStart := coarseStart) (current := current) (start := start)
    rows coarseOrdered fineOrdered selected probes probe sheet square
    point reading rfl rfl epsilonPositive epsilonUnit lowerPositive readingLower energyPaid depthRead
    mixed oldBounds oldPaid oldRefined oldObserved centerPaid saved request affordable absoluteReady paid
    paidReady lossBound finePaid (fineLe.trans affordable) primitives clipped assembly
    table reads
  exact (InverseSources.EnergyPayments.commonProbeHalfFloor_le saved.2 readingLower areaLower
    lowerPositive.le areaPositive.le).trans signed

end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
