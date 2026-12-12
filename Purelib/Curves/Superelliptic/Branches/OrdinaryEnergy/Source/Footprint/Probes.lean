module

import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source.Footprint
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.OrdinaryLoss
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Payment
import Purelib.Curves.Superelliptic.Differentials.FaceProbes.PositiveTriangle
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint
public import Purelib.Curves.Superelliptic.Differentials.FaceProbes.Protected
public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy.Leaf.DescendantPayment
import Purelib.Curves.Superelliptic.Branches.MeshCoords.InverseModel.Coverage
import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform.AffineReferenceFootprint.ModelGap
import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform.AffineReferenceFootprint.Spatial
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.PaidReading
import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.Sheets

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Protected ordinary probe triangles in the actual signed ordinary assembly -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian.Corners (lowerLeft)
open Purelib.Integration.Energy
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.InverseModel
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint
  (targetBox targetRow_box)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Mesh.Coordinates (ProbeQueries firstRow)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive (LeafTriangle)
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive.LeafTriangle (DescendantPayment)

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

open Exteriors.Sewing.Vertices.Meshes (Incidence)

set_option cleanup.letToHave false in
/-- Closed statement that the signed ordinary assembly retains half the affine floor of a paid probe triangle. -/
@[expose] public def LeafPrimitives.ProtectedProbeOrdinaryEnergyLowerStatement : Prop :=
  ∀ {coarseDepth chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
    {DegreeShape : CoefficientPolynomial → Type} {curve : Curve degree.value DegreeShape}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {bank : BranchGrid neighborhoods higher} {faces : PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid degree} {edges : Power.Grid.EdgeBank frames}
    {cells : faces.CellMeshes edges} {coarse : PuncturedFaces.CellMeshes.Refinement cells coarseDepth}
    {fine : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}
    {exteriors : Exteriors fine} {sewing : exteriors.Sewing} {vertices : VertexBank fine}
    {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
    {coarseCoordinates : Coordinates coarse} {fineCoordinates : Coordinates fine}
    {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants degree}
    {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
    {sources : InverseSources cells savedPolynomial constants ceiling}
    {coarseCurrent coarseStart current start coarseStage extra observationStage floor : Nat}
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (coarseOrdered : sources.depth ≤ coarseDepth) (fineOrdered : sources.depth ≤ chosenDepth)
    (selected : Fin faces.regulars.length)
    (probes : ProbeQueries (coarse.mesh selected) (coarseCoordinates.get selected) curve.differentialDimension)
    (probe : Fin curve.differentialDimension) (sheet : Fin degree.value) {cap : Rational}
    (square : probes.Footprint cap probe sheet)
    (point reading : Canonical) (_pointRead : point = (probes.get probe sheet).input.sample 0)
    (_readingRead : reading = rows.ordinaryProbeReciprocalReading probes probe sheet observationStage)
    {epsilon lower coarseTolerance fineTolerance requested : Rational}
    (_epsilonPositive : 0 < epsilon) (_epsilonUnit : epsilon ≤ 1)
    (_lowerPositive : 0 < lower) (_readingLower : lower ≤ normSq reading)
    (_energyPaid : epsilon * (2 * normSq reading + 3) < lower / 4)
    (depthRead : ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
      |>.withDepthFloor chosenDepth).depth =
      ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
        |>.withDepthFloor coarseDepth).depth + extra),
    let coarseBank := coarseCoordinates.get selected
    let oldRow := firstRow (coarse.mesh selected) coarseBank
    let oldModels := prepareLeafModels degree cells coarseDepth coarse coarseCoordinates sources
      coarseOrdered coarseCurrent coarseStart
    let newModels := prepareLeafModels degree cells chosenDepth fine fineCoordinates sources fineOrdered current start
    let old := ((oldModels.get selected).get oldRow).get sheet
    let leaf := (coarseBank.leaf (coarse.mesh selected) oldRow).1.val
    ∀ (oldMixed : rows.BoundaryPrimitive old.2.val coarseStage)
      (oldBounds : rows.PrimitivePayment old.2.val.aligned.domain.2.val old.2.val.region.bound)
      (oldPaid : old.2.val.RefinementBudget coarseTolerance)
      (_oldRefined : oldPaid.refinement.stage ≤ coarseStage)
      (_oldObserved : oldPaid.clock.stage ≤ observationStage)
      (_centerPaid : oldBounds.2.2.val * coarseTolerance ≤ epsilon ^ 2 / 2)
      (saved : LeafTriangle oldMixed.primitive square.2.val point square.1.val epsilon reading)
      (request : DescendantPayment oldMixed.polynomial old.2.val.aligned.domain.2.val leaf reading
        epsilon oldBounds.2.2.val)
      (_oldAfforded : coarseTolerance ≤ request.2.val)
      (_spacePaid : request.depth ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
        |>.withDepthFloor coarseDepth).depth ≤ floor)
      (paidLoss : InverseSources.EnergyPayments rows sources requested floor)
      (_lossReady : paidLoss.depth ≤ chosenDepth)
      (_lossBound : sumFin (fun _ : Fin faces.regulars.length => requested) ≤ saved.2.affineFootprintFloor / 2)
      (finePaid : LeafRefinements newModels fineTolerance)
      (_fineAfforded : fineTolerance ≤ request.2.val)
      (primitives : LeafPrimitives rows newModels finePaid.stage)
      (_footprint : saved.2.DescendantFootprint (coarse.mesh selected) (fine.mesh selected) extra depthRead
        (Fin.cast coarseBank.count_eq oldRow))
      (assembly : Incidence meshes) (table : Fin assembly.count → PrimitiveValues 3)
      (_reads : ∀ index, table index = primitives.cornerValues assembly index),
      saved.2.affineFootprintFloor / 2 ≤ sumFin (fun index =>
        let values := table index
        AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
          (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)))

set_option cleanup.letToHave false in
/-- The actual signed ordinary assembly retains half the affine floor of a paid fixed-probe triangle.

The original fixed probe supplies the center and reciprocal reading.
The saved whole-leaf primitive pays center error; the same original
coarse-to-fine sheet movement and spatial payment pay every positive
native clip. The ordinary energy sum uses all its original corner values.
The fine bank keeps its independently paid common tolerance, which must
fit the local descendant request. The common loss and floor are retained.
-/
public theorem LeafPrimitives.protectedProbe_ordinary_energy_lower :
    LeafPrimitives.ProtectedProbeOrdinaryEnergyLowerStatement := by
  intro coarseDepth chosenDepth degree DegreeShape curve neighborhoods higher bank faces frames edges cells
    coarse fine exteriors sewing vertices identified meshes coarseCoordinates fineCoordinates savedPolynomial
    constants ceiling sources coarseCurrent coarseStart current start coarseStage extra observationStage floor
    coefficients rows coarseOrdered fineOrdered selected probes probe sheet cap square point reading pointRead
    readingRead epsilon lower coarseTolerance fineTolerance requested epsilonPositive epsilonUnit lowerPositive
    readingLower energyPaid depthRead coarseBank oldRow oldModels newModels old leaf oldMixed oldBounds oldPaid
    oldRefined oldObserved centerPaid saved request oldAfforded spacePaid paidLoss lossReady lossBound finePaid
    fineAfforded primitives footprint assembly table reads
  let query := probes.get probe sheet
  have squareWithin := square.refines_leaf.trans (oldModels.wholeLeaf_refines coarseOrdered selected oldRow sheet)
  have included : old.2.val.aligned.domain.2.val.Contains (query.input.sample 0) :=
    squareWithin.contains square.2.property.2.2.1
  have valuesRead := congrArg₂ (fun base value => normSq (oldMixed.polynomial.eval base - value)) pointRead readingRead
  have centerError : normSq (oldMixed.polynomial.eval point - reading) ≤ epsilon ^ 2 / 2 :=
    valuesRead.trans_le ((Curve.RowPolynomials.BoundaryPrimitive.mixed_reading_error_le
      old.2.val oldPaid oldBounds query included coarseStage oldMixed oldRefined observationStage oldObserved).trans
        centerPaid)
  let radiusPositive := square.1.property.2.1
  have boxRead := square.2.property.1.trans (congrArg
    (fun base => Box.Square.Centered.Affine.centeredSquare base square.1.val radiusPositive.le) pointRead.symm)
  have readingPositive := lowerPositive.trans_le readingLower
  have paidFloor : floor ≤ paidLoss.depth :=
    ((paidLoss.1.get selected).2.2.2.lower).trans (paidLoss.cell_depth_le selected)
  have ready := (spacePaid.trans (paidFloor.trans lossReady)).trans_eq (fine.depth_eq selected).symm
  have mass := Curve.RowPolynomials.protectedProbeTriangle_descendant_area square pointRead saved
    epsilonPositive (fine.mesh selected) extra depthRead footprint
  refine LeafPrimitives.footprint_ordinary_energy_lower_of_loss_bound (saved := saved.2) paidLoss assembly fineOrdered
    lossReady primitives (fun _ => true) table reads lossBound selected coarseBank oldRow
    sheet extra depthRead footprint mass.1 ?_ (fun _ _ => rfl)
  intro fineMesh fineBank column clipPositive child moved targetPoint
  have spatial := LeafModels.footprint_spatial_ready (fine := fine) (rows := rows)
    (coarseStage := coarseStage) oldModels coarseOrdered selected oldRow sheet depthRead
    oldMixed saved request ready footprint column clipPositive radiusPositive epsilonPositive
    boxRead readingPositive readingLower energyPaid
  have models := prepared_footprint_model_gap_le (rows := rows) (coarseCurrent := coarseCurrent)
    (coarseStart := coarseStart) (current := current) (start := start) coarseOrdered fineOrdered selected
    oldRow sheet depthRead oldMixed oldBounds oldPaid oldRefined saved request oldAfforded
    finePaid fineAfforded primitives footprint epsilonPositive readingPositive readingLower energyPaid column
  let fineMixed := ((primitives.get selected).get child).get moved
  have atClip : targetPoint = lowerLeft (targetBox footprint column) :=
    congrArg lowerLeft (targetRow_box footprint fineBank column)
  let gap (base : Canonical) := normSq (oldMixed.polynomial.eval point - oldMixed.polynomial.eval base)
  have atAnchor : gap targetPoint ≤ normSq reading / 64 :=
    Eq.mp (congrArg (fun base => gap base ≤ normSq reading / 64) atClip.symm) spatial
  exact Dense.Gaussian.Bounds.Box.normSq_of_paid_errors_le reading
    (oldMixed.polynomial.eval point) (oldMixed.polynomial.eval targetPoint) (fineMixed.polynomial.eval targetPoint)
    epsilonPositive epsilonUnit readingLower energyPaid centerError atAnchor models

end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
