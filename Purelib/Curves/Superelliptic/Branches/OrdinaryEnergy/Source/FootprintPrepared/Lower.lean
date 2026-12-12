module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source.Footprint
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Payment
public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy.Leaf.DescendantPayment
import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source.Footprint.PreparedMass
import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Canonical.Reference.Point
public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy.Leaf.Footprint
import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform.AffineReferenceFootprint.ModelGap
import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform.AffineReferenceFootprint.Spatial
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.PaidReading
import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.Sheets
import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source.Footprint.PreparedDepth

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Positive energy of the actual fully prepared ordinary assembly -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian.Corners (lowerLeft)
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint
  (targetRow_box targetBox)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Curve.RowPolynomials (FaceEvaluation)
open Curve.RowPolynomials.FaceEvaluation
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive (LeafTriangle)
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive.LeafTriangle (DescendantPayment)
open Mesh.Coordinates (QueryAt firstRow)
open Purelib.Integration.Energy
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

open Exteriors.Sewing.Vertices.Meshes (Incidence)

set_option cleanup.letToHave false in
/-- The exact original prepared ordinary energy comparison takes the paid floor and the signed assembly sum. -/
@[expose] public def LeafPrimitives.PreparedOrdinaryEnergy (conclusion : Rational → Rational → Prop) : Prop :=
  ∀ {coarseDepth chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
    {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {coarse : PuncturedFaces.CellMeshes.Refinement cells coarseDepth}
    {fine : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}
    {exteriors : Exteriors fine} {sewing : exteriors.Sewing} {vertices : VertexBank fine}
    {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
    {coarseCoordinates : Coordinates coarse} {fineCoordinates : Coordinates fine}
    {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants degree}
    {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
    {sources : InverseSources cells savedPolynomial constants ceiling}
    {coarseCurrent coarseStart current start coarseStage extra : Nat}
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {observationStart floor : Nat} {coarseTolerance : Rational}
    {selected : Fin faces.regulars.length} {nonzero : NonzeroGaussianVector coefficients}
    {prepared : FaceEvaluation rows nonzero
    ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor |>.withDepthFloor coarseDepth)
    (coarse.mesh selected) (coarseCoordinates.get selected)}
    {sourcePolynomial : CoefficientPolynomial} {sampledStage : Nat}
    {sampled : Sampling prepared sourcePolynomial sampledStage}
    {value : Value prepared sourcePolynomial sampled} {cap : Rational}
    {neighborhood : Neighborhood prepared sourcePolynomial sampled value cap}
    {spatialStart : Nat} {spatialCap : Rational}
    {spatial : SpatialNeighborhood prepared sourcePolynomial sampled value spatialStart spatialCap}
    {outer inner : Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    {query : QueryAt _ (coarse.mesh selected) (coarseCoordinates.get selected)
    (firstRow (coarse.mesh selected) (coarseCoordinates.get selected), sampled.physicalSheet, 0)
    outer inner outerUnit innerUnit}
    {mixedPayment : SpatialNeighborhood.MixedPayment spatial}
    {coefficient : SpatialNeighborhood.MixedAt (rows := rows) query mixedPayment}
    {retained : AlignedInversePreparation neighborhood observationStart}
    {rootPayment : RefinementPayment retained} {rootBounds : PrimitivePayment retained}
    {program : SpatialNeighborhood.MixedAt.ReciprocalProgram coefficient}
    {canonicalStart : Nat} {tolerance : Rational} {positive : 0 < tolerance}
    (coarseOrdered : sources.depth ≤ coarseDepth) (fineOrdered : sources.depth ≤ chosenDepth)
    (energy : EnergyPayment coefficient)
    (observation : CanonicalPrimitive retained rootPayment rootBounds coefficient program
      canonicalStart tolerance positive)
    (_target : tolerance = energy.2.val ^ 2 / 2)
    (_centerRead : query.input.sample 0 = prepared.point)
    (_within : retained.domain.2.val.Refines neighborhood.box)
    (depthRead : ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
      |>.withDepthFloor chosenDepth).depth =
      ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
        |>.withDepthFloor coarseDepth).depth + extra),
    let coarseBank := coarseCoordinates.get selected
    let oldRow := firstRow (coarse.mesh selected) coarseBank
    let oldModels := prepareLeafModels degree cells coarseDepth coarse coarseCoordinates sources
      coarseOrdered coarseCurrent coarseStart
    let newModels := prepareLeafModels degree cells chosenDepth fine fineCoordinates sources fineOrdered current start
    let old := ((oldModels.get selected).get oldRow).get sampled.physicalSheet
    let leaf := (coarseBank.leaf (coarse.mesh selected) oldRow).1.val
    ∀ (oldMixed : rows.BoundaryPrimitive old.2.val coarseStage)
      (oldBounds : rows.PrimitivePayment old.2.val.aligned.domain.2.val old.2.val.region.bound)
      (oldPaid : old.2.val.RefinementBudget coarseTolerance)
      (_oldRefined : oldPaid.refinement.stage ≤ coarseStage)
      (_oldAfforded : coarseTolerance ≤ CanonicalPrimitive.leafTolerance tolerance oldBounds.2.2.val)
      (saved : LeafTriangle oldMixed.primitive retained.domain.2.val prepared.point retained.domain.1.val
        energy.2.val observation.reading)
      (request : DescendantPayment oldMixed.polynomial old.2.val.aligned.domain.2.val leaf observation.reading
        energy.2.val oldBounds.2.2.val)
      (paidLoss : InverseSources.EnergyPayments rows sources (saved.2.affineLossRequest faces.regulars.length)
        (max floor (request.depth ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
          |>.withDepthFloor coarseDepth).depth)))
      (_lossReady : paidLoss.depth ≤ chosenDepth)
      (finePaid : LeafRefinements newModels request.2.val)
      (primitives : LeafPrimitives rows newModels finePaid.stage)
      (_footprint : saved.2.DescendantFootprint (coarse.mesh selected) (fine.mesh selected) extra depthRead
        (Fin.cast coarseBank.count_eq oldRow))
      (assembly : Incidence meshes) (table : Fin assembly.count → PrimitiveValues 3)
      (_reads : ∀ index, table index = primitives.cornerValues assembly index),
      conclusion (saved.2.affineFootprintFloor / 2) (sumFin (fun index =>
        let values := table index
        AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
          (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2))))

/-- The paid original footprint floor lower-bounds the prepared ordinary signed energy. -/
@[expose] public def LeafPrimitives.PreparedOrdinaryLower : Prop :=
  LeafPrimitives.PreparedOrdinaryEnergy (· ≤ ·)

set_option cleanup.letToHave false in
/-- The actual prepared ordinary assembly retains half of the original paid child's affine energy floor.

The selected pre-mesh stages and both actual model banks pay fine
density on the saved original signed footprint. All original corner
values remain in the assembly energy.
-/
public theorem LeafPrimitives.prepared_ordinary_energy_lower : LeafPrimitives.PreparedOrdinaryLower := by
  intro coarseDepth chosenDepth degree DegreeShape curve neighborhoods higher bank faces frames edges cells coarse fine
    exteriors sewing vertices identified meshes coarseCoordinates fineCoordinates savedPolynomial constants ceiling
    sources coarseCurrent coarseStart current start coarseStage extra coefficients rows observationStart floor
    coarseTolerance selected nonzero prepared sourcePolynomial sampledStage sampled value cap neighborhood
    spatialStart spatialCap spatial outer inner outerUnit innerUnit query mixedPayment coefficient retained rootPayment
    rootBounds program canonicalStart tolerance positive coarseOrdered fineOrdered energy observation target centerRead
    within depthRead coarseBank oldRow oldModels newModels old leaf oldMixed oldBounds oldPaid oldRefined oldAfforded
    saved request paidLoss lossReady finePaid primitives footprint assembly table reads
  let radiusPositive := retained.domain.1.property.2
  let epsilonPositive := energy.2.property.2.1
  let epsilonUnit := energy.2.property.2.2
  have readingPositive := mixedPayment.lower_positive.trans_le observation.reading_lower
  have actualPayment := energy_paid coefficient energy observation.reading observation.reading_bounded
  have stageReady := InverseSources.EnergyPayments.footprint_stage_le (descendants := request)
    paidLoss fine lossReady selected depthRead
  let whole := old.2.val.aligned.domain.2.val
  have centerInside : whole.Contains prepared.point := saved.1.property.2.contains retained.domain.2.property.2.2.2.1
  have approximation := observation.leaf_coefficient_paid_at_center old.2.val oldBounds oldPaid oldAfforded
    coarseStage oldMixed oldRefined centerRead centerInside
  have centerError := approximation.trans_eq target
  have canonicalRequest : coarseTolerance ≤ request.2.val :=
    oldAfforded.trans_eq ((congrArg (fun tol => CanonicalPrimitive.leafTolerance tol oldBounds.2.2.val) target).trans
      request.2.property.1.symm)
  refine LeafPrimitives.prepared_footprint_energy_lower neighborhood saved radiusPositive epsilonPositive
    readingPositive retained.domain.2.property.1 within fineOrdered paidLoss lossReady primitives assembly table reads
    depthRead footprint ?_
  intro column clipPositive child moved point
  let fineBank := fineCoordinates.get selected
  let fineMixed := ((primitives.get selected).get child).get moved
  let coarseDepthRead := ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
    |>.withDepthFloor coarseDepth).depth
  have ready := (Nat.add_le_add_left stageReady coarseDepthRead).trans_eq depthRead.symm
  have spatial := LeafModels.footprint_spatial_ready (fine := fine) (rows := rows)
    (coarseStage := coarseStage) oldModels coarseOrdered selected oldRow sampled.physicalSheet depthRead
    oldMixed saved request ready footprint column clipPositive radiusPositive epsilonPositive
    retained.domain.2.property.1 readingPositive observation.reading_lower actualPayment
  have models := prepared_footprint_model_gap_le (rows := rows) (coarseCurrent := coarseCurrent)
    (coarseStart := coarseStart) (current := current) (start := start) coarseOrdered fineOrdered selected
    oldRow sampled.physicalSheet depthRead oldMixed oldBounds oldPaid oldRefined saved request canonicalRequest
    finePaid le_rfl primitives footprint epsilonPositive readingPositive observation.reading_lower actualPayment column
  have atClip : point = lowerLeft (targetBox footprint column) :=
    congrArg lowerLeft (targetRow_box footprint fineBank column)
  let gap (base : Canonical) := normSq (oldMixed.polynomial.eval prepared.point - oldMixed.polynomial.eval base)
  have atAnchor : gap point ≤ normSq observation.reading / 64 :=
    Eq.mp (congrArg (fun base => gap base ≤ normSq observation.reading / 64) atClip.symm) spatial
  exact Dense.Gaussian.Bounds.Box.normSq_of_paid_errors_le observation.reading
    (oldMixed.polynomial.eval prepared.point) (oldMixed.polynomial.eval point) (fineMixed.polynomial.eval point)
    epsilonPositive epsilonUnit observation.reading_lower actualPayment centerError atAnchor models

end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
