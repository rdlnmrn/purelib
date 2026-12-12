module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host.Density
import Purelib.Curves.Superelliptic.Differentials.Charts.Infinity.NamedPullback.Derivative
import Purelib.Curves.Superelliptic.Differentials.Polynomial.Infinity.Reading.Program
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Comparison.Reading
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NamedPullback
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Affine.Tangent
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Parameter
public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Primitive
public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Word.Movement
import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanRequirements
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Roots.Power.Track.Neighborhood.Coordinates.Progressive.Value

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Cross-coefficient infinity-rim and ordinary-host coefficient comparison on a shared `BoundaryGrid` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Approximation.Gaussian.Coherent.Additive.Sum (sumNamed_respects)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison (exact_agreesWith mul_agreesWith)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence (coherentMul_respects)
open Purelib.Approximation.Gaussian.Sequence.Name.Equivalence (approximationEquivalent_toNamed)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_via normSq_sub_symm)
open Purelib.Data.Nat.Order (max_eq_natMax)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Roots.Power.Track.Neighborhood.Coordinates.Progressive (ValuePreparation)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Exteriors VertexBank Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafModels LeafRefinements LeafPrimitives)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates.LeafPrimitives (hostReciprocalVariation)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid (ComponentPoint)
open BoundaryGrid.ComponentPoint (Inputs boundaryTangentBound)
open BoundaryGrid.ComponentPoint.NativeSteps.Chords (movementRate)

set_option cleanup.letToHave false in
/-- Uniform upper bound on `hostReciprocalVariation` over all leaf models of a refined ordinary mesh. -/
public def maxHostVariation {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {bank : BranchGrid neighborhoods higher}
    {faces : BranchGrid.PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {fineDepth : Nat} {fine : Refinement cells fineDepth}
    {ordinaryCoordinates : Coordinates fine}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : BranchGrid.PuncturedFaces.CellMeshes.InverseSources cells ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart) : Rational :=
  finMaxRat3 (n1 := faces.regulars.length) (n2 := fun cell => (ordinaryCoordinates.get cell).count)
    (n3 := fun _ _ => sheets) 0 fun cell row sheet =>
    let saved := (((models.get cell).get row).get sheet).2.val
    let clearance := saved.region.bound
    rows.reciprocalVariationBound saved.aligned.domain.2.val
      (max (1 + 4 / clearance) (min 1 (clearance / 4) / 4)⁻¹)

set_option cleanup.letToHave false in
/-- Every host's `hostReciprocalVariation` is bounded above by `maxHostVariation`. -/
public theorem hostReciprocalVariation_le_maxHostVariation {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {bank : BranchGrid neighborhoods higher}
    {faces : BranchGrid.PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {fineDepth : Nat} {fine : Refinement cells fineDepth}
    {ordinaryCoordinates : Coordinates fine}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : BranchGrid.PuncturedFaces.CellMeshes.InverseSources cells ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart)
    (cell : Fin faces.regulars.length) {edge : OrientedEdge (fine.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (fine.mesh cell) edge) :
    hostReciprocalVariation (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) rows models cell host ≤ maxHostVariation rows models := by
  let position := Coordinates.hostPosition (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
    (refined := fine) ordinaryCoordinates cell host
  exact le_finMaxRat3 (n1 := faces.regulars.length) (n2 := fun c => (ordinaryCoordinates.get c).count)
    (n3 := fun _ _ => sheets) 0 (fun c r s =>
    let saved := (((models.get c).get r).get s).2.val
    let clearance := saved.region.bound
    rows.reciprocalVariationBound saved.aligned.domain.2.val
      (max (1 + 4 / clearance) (min 1 (clearance / 4) / 4)⁻¹))
    cell position.1 position.2.1

/-- Uniform upper bound on `8 * (movementRate saved source)^2` over all coarse rim sources. -/
public def maxRimSourceScale {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared}
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs} {start : Nat}
    {refRetained : ReciprocalPreparation charts refRows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid refRetained neighborhoods higher movementStart) : Rational :=
  finMaxRat 0 fun source => 8 * (movementRate saved source) ^ 2

/-- Every coarse rim source's squared movement scale is at most `maxRimSourceScale`. -/
public theorem rimSourceScale_le_maxRimSourceScale {sheets : Nat} {curve : Curve sheets}
    {prepared : RootProducts curve} {charts : ComponentCoordinates prepared}
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs} {start : Nat}
    {refRetained : ReciprocalPreparation charts refRows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid refRetained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length) :
    8 * (movementRate saved source) ^ 2 ≤ maxRimSourceScale saved :=
  le_finMaxRat 0 (fun s => 8 * (movementRate saved s) ^ 2) source

section CrossCoefficient

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared}
  {refCoeffs : GaussianVector curve.differentialDimension}
  {refRows : curve.RowPolynomials refCoeffs} {start : Nat}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid (prepareReciprocals charts refRows start) neighborhoods higher movementStart}
  {widths : Option (List Rational)} {payment : OuterRadius (prepareReciprocals charts refRows start) widths}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

/-- Evaluate an arbitrary row family's weighted infinity density on a shared `BoundaryGrid` point. -/
@[expose] public def mixedBoundaryReadingFor
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (stage : Nat) : Canonical :=
  let retained := prepareReciprocals charts rows start
  let position := entry.position.val
  let unit := (Inputs.get entry.inputs position.1 position.2).geometric.sample stage
  let parameter := entry.boundaryParameter.sample stage
  sumFin fun row => (retained.weighted.val row).eval parameter * (unit⁻¹) ^ (row.val + 1)

/-- Evaluate an arbitrary row family's affine density at a shared `BoundaryGrid` point and sheet. -/
@[expose] public def affineBoundaryReadingFor
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (stage : Nat) : Canonical :=
  let original := Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside) entry.readings
  sumFin fun row => (rows.val row).eval entry.point.val * (original.sample stage)⁻¹ ^ (row.val + 1)

set_option cleanup.letToHave false in
/-- Pay the mixed disk model for arbitrary `rows` against its synchronized moving boundary reading. -/
public theorem mixedBoundaryReadingFor_error
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    {modelStage : Nat}
    (mixed : (prepareReciprocals charts rows start).Mixed entry.position.val.1 modelStage)
    (stage : Nat) (paid : ((prepareReciprocals charts rows start).request entry.position.val.1).stage ≤ stage) :
    let retained := prepareReciprocals charts rows start
    normSq (mixed.polynomial.eval (entry.boundaryParameter.sample stage) -
      mixedBoundaryReadingFor rows entry stage) ≤
      quarterRadius (retained.modelScale entry.position.val.1) modelStage +
        quarterRadius (retained.readingScale entry.position.val.1) stage := by
  intro retained
  let position := entry.position.val
  let component := position.1
  let label := entry.roots.nativeIndex component position.2
  let input := Inputs.parameter entry.inputs label
  let output := Inputs.get entry.inputs component position.2
  have inputRead : entry.boundaryParameter = input :=
    congrArg (fun chosen : Position prepared.components.decomposition =>
      Inputs.parameter entry.inputs (entry.roots.nativeIndex chosen.1 chosen.2)) entry.selected_position
  let owned := entry.boundaryParameterIn entry.position_component.symm
  have sampleRead : owned.val.val.sample stage = input.sample stage :=
    congrArg (fun value : GeometricApproximation => value.sample stage) (owned.property.trans inputRead)
  have refInside : ((prepareReciprocals charts refRows start).seed component).domain.Contains (input.sample stage) :=
    (congrArg ((prepareReciprocals charts refRows start).seed component).domain.Contains sampleRead).mp
      (owned.val.property stage)
  have domEq := (prepareReciprocals_model_geometry_eq refRows rows charts start 0 component).1
  have inside : (retained.seed component).domain.Contains (input.sample stage) := domEq ▸ refInside
  have bound := retained.mixed_uniform_error component modelStage mixed output stage paid inside
  have scalarRead := congrArg (fun value : GeometricApproximation => value.sample stage) inputRead
  let unit := output.geometric.sample stage
  let law (parameter : Canonical) :=
    normSq (mixed.polynomial.eval parameter -
      sumFin (fun row => (retained.weighted.val row).eval parameter * (unit⁻¹) ^ (row.val + 1))) ≤
      quarterRadius (retained.modelScale component) modelStage +
        quarterRadius (retained.readingScale component) stage
  exact (congrArg law scalarRead).mpr bound

set_option cleanup.letToHave false in
/-- Moving disk coefficient program for arbitrary `rows` on a shared `BoundaryGrid` point. -/
public def prepareMixedBoundaryReadingFor
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (floor : ValuePreparation (charts.coordinates entry.position.val.1)) :
    let position := entry.position.val
    let label := entry.roots.nativeIndex position.1 position.2
    let q := Inputs.parameter entry.inputs label
    let qApart := Inputs.apart entry.inputs label
    let unit := Inputs.get entry.inputs position.1 position.2
    (value : {program : GeometricApproximation // ∀ stage,
      program.sample stage = mixedBoundaryReadingFor rows entry (max floor.val stage)}) ×
    NamedEquivalent value.val.toApproximation.toNamed
      (curve.infinityCoefficientCombinationAlong (fun index => Coherence.exact (coefficients index))
        (q.prepared qApart) (floor.value unit) (floor.apart unit)).name := by
  let retained := prepareReciprocals charts rows start
  let position := entry.position.val
  let label := entry.roots.nativeIndex position.1 position.2
  let q := Inputs.parameter entry.inputs label
  let qApart := Inputs.apart entry.inputs label
  let unit := Inputs.get entry.inputs position.1 position.2
  let qTail := q.tail floor.val
  let unitTail := floor.retained unit
  let unitPossible := floor.possibleApart unit
  let qRead := (approximationEquivalent_toNamed (q.tail_equivalent floor.val)).symm.trans
    (q.preparedEquivalent qApart)
  let unitRead := unitTail.preparedEquivalent unitPossible
  let reading := retained.weighted.prepareMovingReading qTail unitTail (q.prepared qApart)
    (floor.value unit) unitPossible (floor.apart unit) qRead unitRead
  have boundaryRead : entry.boundaryParameter = q :=
    congrArg (fun chosen : Position prepared.components.decomposition =>
      Inputs.parameter entry.inputs (entry.roots.nativeIndex chosen.1 chosen.2)) entry.selected_position
  have sample (stage : Nat) :
      reading.1.val.sample stage = mixedBoundaryReadingFor rows entry (max floor.val stage) := by
    have qSample : qTail.sample stage = entry.boundaryParameter.sample (max floor.val stage) :=
      (q.tail_sample floor.val stage).trans
        (congrArg (fun source : GeometricApproximation => source.sample (max floor.val stage)) boundaryRead.symm)
    have unitSample : unitTail.sample stage = unit.geometric.sample (max floor.val stage) :=
      floor.retained_sample unit stage
    exact (reading.1.property stage).trans (sumFin_congr fun row =>
      congrArg₂ (fun parameter reading : Canonical =>
        (retained.weighted.val row).eval parameter * (reading⁻¹) ^ (row.val + 1)) qSample unitSample)
  exact ⟨⟨reading.1.val, sample⟩, reading.2⟩

set_option cleanup.letToHave false in
/-- Synchronized affine density times base tangent for arbitrary `rows` on a shared `BoundaryGrid` point. -/
public def prepareAffineBoundaryReadingFor
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (floor : ValuePreparation (charts.coordinates entry.position.val.1))
    (sheetTail : GeometricApproximation.ApartTail
      (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside) entry.readings)) :
    let position := entry.position.val
    let native := entry.roots.nativeIndex position.1 position.2
    let q := Inputs.parameter entry.inputs native
    let qApart := Inputs.apart entry.inputs native
    let unit := Inputs.get entry.inputs position.1 position.2
    (reading : {value : GeometricApproximation // ∀ stage,
      value.sample stage = affineBoundaryReadingFor rows entry (max sheetTail.1 stage) *
        entry.boundaryTangent (max floor.val stage)}) ×
    NamedEquivalent reading.val.toApproximation.toNamed
      (curve.infinityCoefficientCombinationAlong (fun index => Coherence.exact (coefficients index))
        (q.prepared qApart) (floor.value unit) (floor.apart unit)).name := by
  let position := entry.position.val
  let native := entry.roots.nativeIndex position.1 position.2
  let q := Inputs.parameter entry.inputs native
  let qApart := Inputs.apart entry.inputs native
  let parameter := q.prepared qApart
  let slopeName := Charts.Infinity.baseDerivativeOfParameter curve parameter (q.preparedApart qApart)
  let baseInput := Occurrence.Samples.input (time := endpoint.parameter) (inside := endpoint.inside) entry.readings
  let base := CoherentNamed.ofApproximation baseInput.toApproximation
  let fixed := Coherence.exact entry.point.val
  let weights (index : Fin curve.differentialDimension) := Coherence.exact (coefficients index)
  let original := curve.coefficientCombination weights base sheetTail.value sheetTail.apart
  let affine := curve.coefficientCombination weights fixed sheetTail.value sheetTail.apart
  let reading := rows.prepareAffineReading entry.point.val sheetTail
  let tangent := Charts.Infinity.prepareBaseDerivativeReading curve q qApart floor.val
  let product := reading.1.val.mul tangent.1.val
  have baseSamples (stage : Nat) : baseInput.sample stage = entry.point.val :=
    (Occurrence.Samples.input_sample (time := endpoint.parameter) (inside := endpoint.inside)
      entry.readings stage).trans entry.point.property.1.symm
  have baseRead : NamedEquivalent base.name fixed.name :=
    (exact_agreesWith entry.point.val baseInput baseSamples).symm
  let term (point : CoherentNamed) (index : Fin curve.differentialDimension) :=
    (weights index).mul ((Differential.ofIndex curve index).coefficient point sheetTail.value sheetTail.apart)
  have equalTerms := sumNamed_respects (term base) (term fixed) fun index =>
    coherentMul_respects (weights index) (weights index) _ _ (NamedEquivalent.refl _)
      ((Differential.ofIndex curve index).coefficient_respects_coordinates base fixed
        sheetTail.value sheetTail.value sheetTail.apart sheetTail.apart baseRead (NamedEquivalent.refl _))
  have originalRead := curve.coefficientCombination_eq_sum weights base sheetTail.value sheetTail.apart
  have fixedRead := curve.coefficientCombination_eq_sum weights fixed sheetTail.value sheetTail.apart
  have affineRead : NamedEquivalent original.name affine.name :=
    equalTerms.transport (congrArg CoherentNamed.name originalRead.symm)
      (congrArg CoherentNamed.name fixedRead.symm)
  have originalName := entry.namedCoefficient_affine weights floor sheetTail
  have weighted := coherentMul_respects original affine slopeName slopeName affineRead (NamedEquivalent.refl _)
  have productName := mul_agreesWith affine slopeName reading.1.val tangent.1.val product
    reading.2.symm tangent.2.symm (reading.1.val.mul_sample tangent.1.val)
  have qRead : entry.boundaryParameter = q :=
    congrArg (fun chosen : Position prepared.components.decomposition =>
      Inputs.parameter entry.inputs (entry.roots.nativeIndex chosen.1 chosen.2)) entry.selected_position
  have sample (stage : Nat) : product.sample stage = affineBoundaryReadingFor rows entry (max sheetTail.1 stage) *
      entry.boundaryTangent (max floor.val stage) :=
    (reading.1.val.mul_sample tangent.1.val stage).trans
      (congrArg₂ (· * ·) (reading.1.property stage) ((tangent.1.property stage).trans
        (congrArg (fun stream : GeometricApproximation => -(curve.infinityBasePower : Canonical) *
          (stream.sample (max floor.val stage))⁻¹ ^ (curve.infinityBasePower + 1)) qRead.symm)))
  exact ⟨⟨product, sample⟩, productName.symm.trans (weighted.symm.trans originalName.symm)⟩

set_option cleanup.letToHave false in
/-- Pay the affine and disk coefficient comparison for arbitrary `rows` on a shared `BoundaryGrid` point. -/
public def prepareAffineBoundaryComparisonFor
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (floor : ValuePreparation (charts.coordinates entry.position.val.1))
    (sheetTail : GeometricApproximation.ApartTail
      (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside) entry.readings))
    (target : Rational) (positive : 0 < target) :
    {paid : Nat // ∀ stage, paid ≤ stage →
      normSq (affineBoundaryReadingFor rows entry stage * entry.boundaryTangent stage -
        mixedBoundaryReadingFor rows entry stage) ≤ target} := by
  let affine := prepareAffineBoundaryReadingFor rows entry floor sheetTail
  let disk := prepareMixedBoundaryReadingFor rows entry floor
  let comparison := affine.1.val.equivalent_of_named disk.1.val (affine.2.trans disk.2.symm)
  let startStage := Nat.max sheetTail.1 floor.val
  let observed := comparison.compare startStage startStage target positive
  let paid := Nat.max observed.leftIndex observed.rightIndex
  refine ⟨paid, ?_⟩
  intro stage later
  have left : observed.leftIndex ≤ stage := (Purelib.Data.Nat.Order.le_max_left _ _).trans later
  have right : observed.rightIndex ≤ stage := (Purelib.Data.Nat.Order.le_max_right _ _).trans later
  have floorLater : floor.val ≤ stage := (Purelib.Data.Nat.Order.le_max_right _ _).trans (observed.left_ge.trans left)
  have sheetLater : sheetTail.1 ≤ stage := (Purelib.Data.Nat.Order.le_max_left _ _).trans (observed.left_ge.trans left)
  have floorClock : max floor.val stage = stage := (max_eq_natMax _ _).trans (Nat.max_eq_right floorLater)
  have sheetClock : max sheetTail.1 stage = stage := (max_eq_natMax _ _).trans (Nat.max_eq_right sheetLater)
  have affineRead := (affine.1.property stage).trans (congrArg₂ (· * ·)
    (congrArg (affineBoundaryReadingFor rows entry) sheetClock)
    (congrArg entry.boundaryTangent floorClock))
  have diskRead := (disk.1.property stage).trans (congrArg (mixedBoundaryReadingFor rows entry) floorClock)
  exact (congrArg₂ (fun first last : Canonical => normSq (first - last)) affineRead diskRead).symm.trans_le
    (observed.close left right).le

/-- Combine the ordinary, affine, and disk coefficient gaps along their actual common readings. -/
private theorem rim_coefficient_gap (ordinary affine common disk : Canonical)
    (hostBound namedBound diskBound : Rational)
    (hostGap : normSq (ordinary - affine) ≤ hostBound)
    (namedGap : normSq (affine - common) ≤ namedBound)
    (diskGap : normSq (common - disk) ≤ diskBound) :
    normSq (disk - ordinary) ≤ 2 * (hostBound + 2 * (namedBound + diskBound)) := by
  have innerGap := (normSq_sub_le_via affine common disk).trans
    (mul_le_mul_of_nonneg_left_direct (add_le_add_direct namedGap diskGap) (by decide))
  exact (normSq_sub_symm disk ordinary).trans_le ((normSq_sub_le_via ordinary affine disk).trans
    (mul_le_mul_of_nonneg_left_direct (add_le_add_direct hostGap innerGap) (by decide)))

variable {fineDepth : Nat} {fine : Refinement saved.meshes.cells fineDepth}
  {fineExteriors : Exteriors fine}
  {sewing : fineExteriors.Sewing} {fineVertices : VertexBank fine} {identified : sewing.Vertices fineVertices}
  {meshes : identified.Meshes} {ordinaryCoordinates : Coordinates fine}
  {ordinaryPolynomial : CoefficientPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
  {ceiling : {value : Rational //
    value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
  {sources : BranchGrid.PuncturedFaces.CellMeshes.InverseSources saved.meshes.cells
    ordinaryPolynomial constants ceiling}
  {current modelStart : Nat}
  {models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
    ordinaryCoordinates sources current modelStart}
  {tolerance : Rational}

set_option cleanup.letToHave false in
/-- Pay the ordinary host vs affine density gap for arbitrary `rows` on a shared `BoundaryGrid` point. -/
public def prepareOrdinaryHostCoefficientFor
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (sheetTail : GeometricApproximation.ApartTail
      (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside) entry.readings))
    (paid : LeafRefinements (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) models tolerance)
    (positiveTolerance : 0 < tolerance)
    (ordinary : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) rows models paid.stage)
    (assembly : Incidence meshes) (cell : Fin saved.meshes.faces.regulars.length)
    {edge : OrientedEdge (fine.mesh cell).vertices.count} (host : LiftedWord.HostEntry (fine.mesh cell) edge)
    (clock : Subdivision.Endpoint)
    (query : Coordinates.SourceQuery fine ordinaryCoordinates assembly
      (Coordinates.sourceOfHost fine assembly cell host) clock.parameter clock.inside)
    (ordered : sources.depth ≤ fineDepth)
    (pointRead : entry.point.val = Affine.line ((fine.mesh cell).vertices.coordinate host.edge.start)
      ((fine.mesh cell).vertices.coordinate host.edge.finish - (fine.mesh cell).vertices.coordinate host.edge.start)
      clock.parameter)
    (sameSheet : NamedEquivalent (Occurrence.Samples.geometric (time := endpoint.parameter)
      (inside := endpoint.inside) entry.readings).toApproximation.toNamed query.get.geometric.toApproximation.toNamed)
    (target : Rational) (positive : 0 < target) :
    let hostPrimitive := LeafPrimitives.atHost (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (rows := rows) (models := models)
      (stage := paid.stage) ordinary cell host
    let allowance := hostReciprocalVariation (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates)
      rows models cell host * (2 * (tolerance + target)) * boundaryTangentBound saved
    {floor : Nat // ∀ stage, floor ≤ stage →
      normSq (hostPrimitive.polynomial.eval entry.point.val * entry.boundaryTangent stage -
        affineBoundaryReadingFor rows entry stage * entry.boundaryTangent stage) ≤ allowance} := by
  intro hostPrimitive allowance
  let original := Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside)
    entry.readings
  let variation := hostReciprocalVariation (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates)
    rows models cell host
  let observed := LeafPrimitives.prepareHostReciprocalObservation (curve := curve)
    (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) (refined := fine) (coordinates := ordinaryCoordinates)
    (models := models) paid ordinary assembly cell host clock.parameter clock.inside query ordered original sameSheet
    sheetTail.1 target positive
  refine ⟨observed.1.leftIndex, ?_⟩
  intro stage later
  let tangent := entry.boundaryTangent stage
  let affine := affineBoundaryReadingFor rows entry stage * tangent
  let x := hostPrimitive.polynomial.eval entry.point.val * tangent
  let hostSlope := variation * (2 * (tolerance + target))
  have fixedGap := LeafPrimitives.host_affineCoefficient_gap_le (curve := curve)
    (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) (refined := fine) (coordinates := ordinaryCoordinates)
    (models := models) paid ordinary assembly cell host
    clock.parameter clock.inside query ordered original sheetTail.1 target
    observed stage later tangent
  let defect (point : Canonical) := normSq (hostPrimitive.polynomial.eval point * tangent -
    (sumFin fun row => (rows.val row).eval point *
      (original.sample stage)⁻¹ ^ (row.val + 1)) * tangent)
  have ordinaryGap : normSq (x - affine) ≤ hostSlope * normSq tangent :=
    (congrArg defect pointRead).trans_le fixedGap
  have variationNonnegative : 0 ≤ variation :=
    LeafPrimitives.hostReciprocalVariation_nonnegative (curve := curve)
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) (refined := fine) (coordinates := ordinaryCoordinates)
      rows models cell host
  have slopeNonnegative : 0 ≤ hostSlope :=
    mul_nonneg_direct variationNonnegative
      (mul_nonneg_direct (by decide) ((add_pos_of_pos_of_nonneg_direct positiveTolerance positive.le).le))
  show normSq (x - affine) ≤ allowance
  exact ordinaryGap.trans (mul_le_mul_of_nonneg_left_direct (entry.boundaryTangent_le stage) slopeNonnegative)

set_option cleanup.letToHave false in
/-- Pay the mixed disk polynomial and ordinary host polynomial for arbitrary `rows` on a shared `BoundaryGrid`. -/
public def prepareHostCoefficientComparisonFor
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (unitFloor : ValuePreparation (charts.coordinates entry.position.val.1))
    (sheetTail : GeometricApproximation.ApartTail
      (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside) entry.readings))
    (paid : LeafRefinements (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) models tolerance)
    (positiveTolerance : 0 < tolerance)
    (ordinary : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) rows models paid.stage)
    (assembly : Incidence meshes) (cell : Fin saved.meshes.faces.regulars.length)
    {edge : OrientedEdge (fine.mesh cell).vertices.count} (host : LiftedWord.HostEntry (fine.mesh cell) edge)
    (clock : Subdivision.Endpoint)
    (query : Coordinates.SourceQuery fine ordinaryCoordinates assembly
      (Coordinates.sourceOfHost fine assembly cell host) clock.parameter clock.inside)
    (ordered : sources.depth ≤ fineDepth)
    (pointRead : entry.point.val = Affine.line ((fine.mesh cell).vertices.coordinate host.edge.start)
      ((fine.mesh cell).vertices.coordinate host.edge.finish - (fine.mesh cell).vertices.coordinate host.edge.start)
      clock.parameter)
    (sameSheet : NamedEquivalent (Occurrence.Samples.geometric (time := endpoint.parameter)
      (inside := endpoint.inside) entry.readings).toApproximation.toNamed query.get.geometric.toApproximation.toNamed)
    {modelStage : Nat}
    (disk : (prepareReciprocals charts rows start).Mixed entry.position.val.1 modelStage)
    (reciprocalTarget readingTarget : Rational) (reciprocalPositive : 0 < reciprocalTarget)
    (readingPositive : 0 < readingTarget) :
    let retained := prepareReciprocals charts rows start
    let component := entry.position.val.1
    let hostPrimitive := LeafPrimitives.atHost (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (rows := rows) (models := models)
      (stage := paid.stage) ordinary cell host
    let allowance := hostReciprocalVariation (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates)
      rows models cell host * (2 * (tolerance + reciprocalTarget)) * boundaryTangentBound saved
    {floor : Nat // ∀ stage, floor ≤ stage →
      normSq (disk.polynomial.eval (entry.boundaryParameter.sample stage) -
        hostPrimitive.polynomial.eval entry.point.val * entry.boundaryTangent stage) ≤
        2 * (allowance + 2 * (readingTarget + (quarterRadius (retained.modelScale component) modelStage +
          quarterRadius (retained.readingScale component) stage)))} := by
  intro retained component hostPrimitive allowance
  let observed := prepareOrdinaryHostCoefficientFor (fine := fine) (ordinaryCoordinates := ordinaryCoordinates)
    (models := models) rows entry sheetTail paid positiveTolerance ordinary assembly cell host clock query ordered
    pointRead sameSheet reciprocalTarget reciprocalPositive
  let compared := prepareAffineBoundaryComparisonFor rows entry unitFloor sheetTail readingTarget readingPositive
  let request := (retained.request component).stage
  let inputFloor := Nat.max compared.val request
  let floor := Nat.max observed.val inputFloor
  refine ⟨floor, ?_⟩
  intro stage later
  have observedLater : observed.val ≤ stage := (Purelib.Data.Nat.Order.le_max_left _ _).trans later
  have inputLater : inputFloor ≤ stage := (Purelib.Data.Nat.Order.le_max_right _ _).trans later
  have comparedLater : compared.val ≤ stage := (Purelib.Data.Nat.Order.le_max_left _ _).trans inputLater
  have diskLater : request ≤ stage := (Purelib.Data.Nat.Order.le_max_right _ _).trans inputLater
  let tangent := entry.boundaryTangent stage
  let affine := affineBoundaryReadingFor rows entry stage * tangent
  let x := hostPrimitive.polynomial.eval entry.point.val * tangent
  let q := disk.polynomial.eval (entry.boundaryParameter.sample stage)
  let common := mixedBoundaryReadingFor rows entry stage
  let diskAllowance := quarterRadius (retained.modelScale component) modelStage +
    quarterRadius (retained.readingScale component) stage
  have affineGap : normSq (x - affine) ≤ allowance := observed.property stage observedLater
  have namedGap : normSq (affine - common) ≤ readingTarget := compared.property stage comparedLater
  have diskGap : normSq (common - q) ≤ diskAllowance :=
    (normSq_sub_symm _ _).trans_le (mixedBoundaryReadingFor_error rows entry disk stage diskLater)
  exact rim_coefficient_gap x affine common q allowance readingTarget diskAllowance affineGap namedGap diskGap

end CrossCoefficient

end Purelib.Curves.Superelliptic.Periods.HigherDegree
