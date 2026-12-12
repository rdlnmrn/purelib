module

public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel.OwnerTrace.Move
public import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedCachedParentRoots
import Purelib.Curves.Legendre.Periods.Jets.Source.Path.Covered.Programs
public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Differential.Refinement.Primitive

import Purelib.Roots.PreparedSheetContinuationCore
import Purelib.Roots.PreparedSheetContinuation.Congruence
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Roots.OwnerTracePath
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Legendre.Periods.Fibre
import Purelib.Curves.Legendre.Periods.Jets.Source.Path.Prepared
import Purelib.Geometry.Path.Gaussian.Lifted.Basic
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentContainment
import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests
import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Differential.Cells
import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Differential.Refinement.Layer
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot.Primitive
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot.Primitive.Request
import Purelib.Polynomial.Dense.Power
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Power
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.List.DependentProduct
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot
import Purelib.Roots.SquareRoot.Continuation.SquareRootTrackEquivalence
import Purelib.Tactic.Ring

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Roots.Coherent
open Purelib.Roots.Continuation
open Purelib.Roots.SquareRoot.Continuation

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Cell-scoped scalar models, precision certificates, and parent integral comparisons

Coefficient budgets, scalar cells, scalar points, scalar model banks,
precision certificates, and parent integral comparisons on paid owner moves.
-/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

open Purelib.Approximation.Rational
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Waist.Differential.Bounds renaming Data → WaistBounds
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods.Bounds (PointRadius)

open Purelib.Data.Rat.Fraction.Order

open Purelib
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Basic.Canonical (normSq)
open Purelib.Data.Rat
open Purelib.Data.List (DependentProduct)
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter)
open Purelib.Curves.Hyperelliptic.RootContinuation
open Purelib.Roots.Coherent.CoherentRoot.StateCache (Entry)
open Purelib.Curves.Hyperelliptic.Paths
open Purelib.Roots.OwnerTracePath (OwnerPath OwnerLink)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedClearPathModels (CoveredTracedPath)
open Purelib.Roots.OwnerTraceReadings (OwnerTail OwnerJoin ownerApproximation)
open Purelib.Roots.PreparedSheetContinuation (StepRequest CachedSource)
open Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)
open Purelib.Polynomial.Clearance.Box.Region (RegionClearance)
open Purelib.Approximation
open Purelib.Roots.SquareRoot.Owner
open Purelib.Integration.Path.Dyadic
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Differential.Cells (Model)

variable {site : Fin 2} {parameter : Canonical} {quarter : UnitCircuitQuarter}
  {limit : Option AccuracyRequest}
  {leg : Leg site parameter quarter} {coarse : Leg.TraceBudget leg}
  {first last : Fraction.Rational} {firstInside : FixedRootBoxPath.Inside first}
  {lastInside : FixedRootBoxPath.Inside last}
  {reading : Reading leg.actual first firstInside} {targetReading : Reading leg.actual last lastInside}
  {payment : (last - first) ^ 2 ≤ quarterRadius 1 7}

/-- Positivity witness for the parallel scale factor `2`. -/
theorem zero_lt_two_scale : (0 : Fraction.Rational) < 2 := by decide +kernel

namespace OwnerMove

variable {geometry : Geometry reading targetReading leg.regular payment} {oldFirst oldLast : Canonical}
  {data : SquareRootTrace.EdgeData (Paths.polynomial parameter) oldFirst oldLast
    (coordinate site parameter 2 quarter zero_lt_two_scale first)
    (coordinate site parameter 2 quarter zero_lt_two_scale last)}
  {dataPaid : data.movementBound ≤ Radial.Clearance.rootFloor site parameter ^ 2 / 1024}
  {source : Owner ((Paths.polynomial parameter).eval
    (coordinate site parameter 2 quarter zero_lt_two_scale first))}
  {sourceAgreement : NamedEquivalent
    (source.certificate source.parameterNonzero).value.name reading.lift.value.name}

section Primitive

open Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods (Bounds)
open Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Geometry.Rational (Box)

variable {clearance : OwnerBudget.SourceClearance leg}
  (bounds : OwnerBudget.PrimitiveBounds leg coarse clearance)
  {budget : OwnerBudget leg coarse (some bounds.timeRequest)}
  {paid : (first - last) ^ 2 < (leg.source.residualTimeRequest
    (OwnerBudget.accuracy leg budget.floor (some bounds.timeRequest)).val
    (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)).tolerance}

namespace PrimitiveTarget

variable {original : OwnerMove budget geometry data paid dataPaid source sourceAgreement} {count : Nat}

variable {cached : PrimitiveTarget bounds original count} {sourcePoint : SourcePoint bounds cached}

section CellScopes

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)

variable {cellRadicand : Pair.Polynomial.Coefficients} {cellDifferential : OddPowerDifferential cellRadicand}
  {cellData : WaistBounds site parameter cellDifferential} {span : Interval.Bounds}
  {cellInside : FixedRootBoxPath.Inside span.lower} {cellReading : Reading leg.actual span.lower cellInside}
  {cellAccuracy : AccuracyRequest}

section CoefficientBudget

open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive (PrimitiveModel)
open Purelib.Polynomial.Dense.Power (OddPowers)
open Purelib.Approximation.Rational.Geometric

/-- The actual numerator ceiling multiplied by the original finite odd-power sensitivity.

The zero-pair branch is the literal original tangent-numerator ceiling.
Higher pairs use the same uniform inverse-model and root-comparison floors;
no scalar observation, future root or polynomial model is constructed.
-/
@[expose] def coefficientWeight (cached : PrimitiveTarget bounds original count)
    (data : WaistBounds site parameter cellDifferential) (pairCount : Nat) : Fraction.Rational :=
  let weight := Radial.Differential.Bounds.tangentNumeratorBound data
  match pairCount with
  | 0 => weight
  | remaining + 1 =>
      let upper := 2 * (cached.patch.inverseErrorScale + cached.patch.rootLower⁻¹) +
        (Model.comparisonFloor reading cached.patch)⁻¹
      weight * Norm.Power.differenceFactor upper (2 * (remaining + 1) + 1)

/-- The same original numerator and denominator payments make every computed coefficient weight nonnegative. -/
private theorem coefficientWeight_nonnegative (cached : PrimitiveTarget bounds original count)
    (data : WaistBounds site parameter cellDifferential) (pairCount : Nat) :
    0 ≤ coefficientWeight bounds cached data pairCount := by
  have weight := Radial.Differential.Bounds.tangentNumeratorBound_nonnegative data
  cases pairCount with
  | zero => exact weight
  | succ remaining =>
      have upperNonnegative : 0 ≤ 2 * (cached.patch.inverseErrorScale + cached.patch.rootLower⁻¹) +
          (Model.comparisonFloor reading cached.patch)⁻¹ :=
        Fraction.Order.add_nonnegative
          (Arithmetic.mul_nonneg_direct (by decide +kernel)
            (Fraction.Order.add_nonnegative cached.patch.inverseErrorScale_positive.le
              (Fraction.Order.Field.inv_pos_direct cached.patch.rootLower_positive).le))
          (Fraction.Order.Field.inv_pos_direct (Model.comparisonFloor_paid reading cached.patch leg.regular).1).le
      exact Arithmetic.mul_nonneg_direct weight
        (Norm.Power.differenceFactor_nonnegative upperNonnegative _)

/-- The uniform original coefficient scale for the common inverse model's geometric error. -/
@[expose] def modelErrorScale (cached : PrimitiveTarget bounds original count)
    (data : WaistBounds site parameter cellDifferential) (pairCount : optParam Nat 0) :
    Fraction.Rational :=
  2 * coefficientWeight bounds cached data pairCount * cached.patch.inverseErrorScale

/-- The original coefficient's uniform model-error scale is nonnegative. -/
private theorem modelErrorScale_nonnegative (cached : PrimitiveTarget bounds original count)
    (data : WaistBounds site parameter cellDifferential) (pairCount : Nat) :
    0 ≤ modelErrorScale bounds cached data pairCount :=
  Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide +kernel)
      (coefficientWeight_nonnegative bounds cached data pairCount)) cached.patch.inverseErrorScale_positive.le

/-- The uniform original coefficient scale for actual scalar-cell accuracy at a retained initial tolerance. -/
@[expose] def samplingErrorScale (cached : PrimitiveTarget bounds original count)
    (data : WaistBounds site parameter cellDifferential) (initialAccuracy : AccuracyRequest)
    (pairCount : optParam Nat 0) : Fraction.Rational :=
  2 * coefficientWeight bounds cached data pairCount *
    ((Model.comparisonFloor reading cached.patch)⁻¹ *
      (Model.comparisonFloor reading cached.patch)⁻¹) *
      (16 * (((25 / 4) * data.gapNorm.value) + 1) + 4) * initialAccuracy.tolerance

/-- The original coefficient's uniform sampling-error scale is nonnegative. -/
private theorem samplingErrorScale_nonnegative (cached : PrimitiveTarget bounds original count)
    (data : WaistBounds site parameter cellDifferential) (initialAccuracy : AccuracyRequest)
    (pairCount : Nat) : 0 ≤ samplingErrorScale bounds cached data initialAccuracy pairCount := by
  have inverseNonnegative :=
    (Fraction.Order.Field.inv_pos_direct (Model.comparisonFloor_paid reading cached.patch leg.regular).1).le
  exact Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (by decide +kernel)
          (coefficientWeight_nonnegative bounds cached data pairCount))
        (Arithmetic.mul_nonneg_direct inverseNonnegative inverseNonnegative))
      (Fraction.Order.add_nonnegative
        (Arithmetic.mul_nonneg_direct (by decide +kernel)
          (Fraction.Order.add_nonnegative
            (Arithmetic.mul_nonneg_direct (by decide +kernel) data.gapNorm_nonnegative)
            (by decide +kernel))) (by decide +kernel))) initialAccuracy.positive.le

/-- Compute and retain the actual finite model and scalar stages paying the same requested coefficient target.

One retained numerator ceiling and one common inverse floor feed both
original bounded quarter-radius searches. The target is divided once;
actual scale, quotient, fuel, stage and allowance caches remain in the two
original Selection objects. No future cell or root is acquired to select.
-/
def coefficientSelections (cached : PrimitiveTarget bounds original count)
    (data : WaistBounds site parameter cellDifferential) (initialAccuracy : AccuracyRequest)
    (modelFloor scalarFloor : Nat) (target : Fraction.Rational) (positive : 0 < target)
    (pairCount : optParam Nat 0) :
    Search.Selection (modelErrorScale bounds cached data pairCount) modelFloor (target / 2) ×
      Search.Selection (samplingErrorScale bounds cached data initialAccuracy pairCount) scalarFloor (target / 2) := by
  let weight := coefficientWeight bounds cached data pairCount
  let inverseFloor := (Model.comparisonFloor reading cached.patch)⁻¹
  let modelScale := 2 * weight * cached.patch.inverseErrorScale
  let sampleScale := 2 * weight * (inverseFloor * inverseFloor) *
    (16 * (((25 / 4) * data.gapNorm.value) + 1) + 4) * initialAccuracy.tolerance
  let halfTarget := target / 2
  have halfPositive : 0 < halfTarget := Fraction.Order.Field.div_pos_direct positive (by decide +kernel)
  have modelNonnegative : 0 ≤ modelScale := modelErrorScale_nonnegative bounds cached data pairCount
  have sampleNonnegative : 0 ≤ sampleScale :=
    samplingErrorScale_nonnegative bounds cached data initialAccuracy pairCount
  exact ⟨Search.Selection.build modelScale modelNonnegative modelFloor halfTarget halfPositive,
    Search.Selection.build sampleScale sampleNonnegative scalarFloor halfTarget halfPositive⟩

/-- The omitted pair index retains the complete original two-search factory and all of its finite payment caches.

Only proofs of the original two scalar-scale signs are parameters of this
readback. The original numerator, inverse floor, target split, ordered
searches and starting floors remain unchanged as complete Selection values.
-/
theorem coefficientSelections_zero_eq (cached : PrimitiveTarget bounds original count)
    (data : WaistBounds site parameter cellDifferential) (initialAccuracy : AccuracyRequest)
    (modelFloor scalarFloor : Nat) (target : Fraction.Rational) (positive : 0 < target)
    (modelNonnegative : 0 ≤ modelErrorScale bounds cached data)
    (sampleNonnegative : 0 ≤ samplingErrorScale bounds cached data initialAccuracy) :
    coefficientSelections bounds cached data initialAccuracy modelFloor scalarFloor target positive =
      (let weight := Radial.Differential.Bounds.tangentNumeratorBound data
       let inverseFloor := (Model.comparisonFloor reading cached.patch)⁻¹
       let modelScale := 2 * weight * cached.patch.inverseErrorScale
       let sampleScale := 2 * weight * (inverseFloor * inverseFloor) *
         (16 * (((25 / 4) * data.gapNorm.value) + 1) + 4) * initialAccuracy.tolerance
       let halfTarget := target / 2
       have halfPositive : 0 < halfTarget := Fraction.Order.Field.div_pos_direct positive (by decide +kernel)
       (Search.Selection.build modelScale modelNonnegative modelFloor halfTarget halfPositive,
         Search.Selection.build sampleScale sampleNonnegative scalarFloor halfTarget halfPositive)) := (rfl)

/-- The same actual paid coefficient request obeys separate uniform model-stage and scalar-depth geometric bounds.

The original scalar accuracy equation is an exact Layer readback. The
retained numerator/Horner and half-gap caches give a uniform sensitivity,
while the actual root request supplies both radius payments. Neither
coefficient decay nor a desired comparison inequality is an input.
-/
theorem coefficient_error_le (cached : PrimitiveTarget bounds original count)
    (cell : Model cellData cellReading cellAccuracy)
    {stage : Nat} {inverse : InverseRootPolynomial.Model (Paths.polynomial parameter) cached.patch.base.box}
    {powers : OddPowers inverse.value}
    {sample : ContinuedNeighborhood.Point cached.patch
      (point site parameter 2 (Waist.direction quarter span.lower) (by decide +kernel)).base}
    (sameModel : inverse = cached.patch.base.refine stage)
    {numerator : InverseRootPolynomial.Polynomial} {pairCount : Nat}
    (common : PrimitiveModel cached.patch stage numerator pairCount)
    (request : Model.CoefficientRequest (sample := sample) (powers := powers)
      cell sameModel common)
    (initialAccuracy : AccuracyRequest) (depth : Nat)
    (accuracy_eq : cellAccuracy.tolerance = quarterRadius initialAccuracy.tolerance depth) :
    cell.primitiveResidual common.coefficient ≤
      quarterRadius (modelErrorScale bounds cached cellData pairCount) stage +
        quarterRadius (samplingErrorScale bounds cached cellData initialAccuracy pairCount) depth := by
  have attained := request.residual_le
  have allowanceNonnegative : 0 ≤ cell.comparisonAllowance :=
    (Norm.Basic.normSq_nonneg request.comparison.residual).trans
      (request.comparison.residual_le.trans request.bound_le)
  have inverseNonnegative :=
    (Fraction.Order.Field.inv_pos_direct (Model.comparisonFloor_paid reading cached.patch leg.regular).1).le
  have errorNonnegative := Arithmetic.mul_nonneg_direct
    (by decide +kernel : (0 : Fraction.Rational) ≤ 2)
    (Fraction.Order.add_nonnegative
      (quarterRadius_nonneg cached.patch.inverseErrorScale_positive.le stage)
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct inverseNonnegative inverseNonnegative) allowanceNonnegative))
  have weightBound := Radial.Differential.Bounds.tangentNumerator_normSq_le
    cellData quarter leg.actual.data.bound span.lower
  have upperNonnegative : 0 ≤ 2 * (cached.patch.inverseErrorScale + cached.patch.rootLower⁻¹) +
      (Model.comparisonFloor cellReading cached.patch)⁻¹ :=
    Fraction.Order.add_nonnegative
      (Arithmetic.mul_nonneg_direct (by decide +kernel)
        (Fraction.Order.add_nonnegative cached.patch.inverseErrorScale_positive.le
          (Fraction.Order.Field.inv_pos_direct cached.patch.rootLower_positive).le)) inverseNonnegative
  have weightedErrorNonnegative : 0 ≤
      ((fun count : Nat => match count with
      | 0 => 2 * (quarterRadius cached.patch.inverseErrorScale stage +
          ((Model.comparisonFloor cellReading cached.patch)⁻¹ *
            (Model.comparisonFloor cellReading cached.patch)⁻¹) * cell.comparisonAllowance)
      | remaining + 1 => Norm.Power.differenceFactor
          (2 * (cached.patch.inverseErrorScale + cached.patch.rootLower⁻¹) +
            (Model.comparisonFloor cellReading cached.patch)⁻¹) (2 * (remaining + 1) + 1) *
          (2 * (quarterRadius cached.patch.inverseErrorScale stage +
            ((Model.comparisonFloor cellReading cached.patch)⁻¹ *
              (Model.comparisonFloor cellReading cached.patch)⁻¹) * cell.comparisonAllowance))) pairCount) := by
    cases pairCount with
    | zero => exact errorNonnegative
    | succ remaining =>
        exact Arithmetic.mul_nonneg_direct
          (Norm.Power.differenceFactor_nonnegative upperNonnegative _) errorNonnegative
  have uniform := attained.trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct weightBound weightedErrorNonnegative)
  have sameFloor : Model.comparisonFloor cellReading cached.patch =
      Model.comparisonFloor reading cached.patch := (rfl)
  rewrite [sameFloor] at uniform
  exact uniform.trans_eq (by
    unfold modelErrorScale samplingErrorScale coefficientWeight Model.comparisonAllowance
    set w := Differential.Bounds.tangentNumeratorBound cellData
    set g := cellData.gapNorm.value
    have hg : g = Norm.Basic.normSq (halfGap site parameter) := cellData.gapNorm.eq
    rewrite [accuracy_eq, ← hg]
    cases pairCount <;> simp only [quarterRadius_eq_mul_pow] <;> ring1)

/-- The computed two finite stages strictly pay the original coefficient request on the actual scalar cell and model.

The stages are selected by the original bounded searches, and the accuracy
equation is the scalar Layer's exact cached readback. Actual later stages
preserve both payments. No successful root search or residual-decay premise
is substituted for the original retained numerical observations.
-/
theorem coefficient_error_lt (cached : PrimitiveTarget bounds original count)
    (cell : Model cellData cellReading cellAccuracy)
    {stage : Nat} {inverse : InverseRootPolynomial.Model (Paths.polynomial parameter) cached.patch.base.box}
    {powers : OddPowers inverse.value}
    {sample : ContinuedNeighborhood.Point cached.patch
      (point site parameter 2 (Waist.direction quarter span.lower) (by decide +kernel)).base}
    (sameModel : inverse = cached.patch.base.refine stage)
    {numerator : InverseRootPolynomial.Polynomial} {pairCount : Nat}
    (common : PrimitiveModel cached.patch stage numerator pairCount)
    (request : Model.CoefficientRequest (sample := sample) (powers := powers)
      cell sameModel common)
    (initialAccuracy : AccuracyRequest) (depth modelFloor scalarFloor : Nat)
    (target : Fraction.Rational) (positive : 0 < target)
    (accuracy_eq : cellAccuracy.tolerance = quarterRadius initialAccuracy.tolerance depth)
    (modelAfter : (coefficientSelections bounds cached cellData initialAccuracy
      modelFloor scalarFloor target positive pairCount).1.stage ≤ stage)
    (scalarAfter : (coefficientSelections bounds cached cellData initialAccuracy
      modelFloor scalarFloor target positive pairCount).2.stage ≤ depth) :
    cell.primitiveResidual common.coefficient < target := by
  have bound := coefficient_error_le bounds cached cell sameModel common request initialAccuracy depth accuracy_eq
  have first := (coefficientSelections bounds cached cellData initialAccuracy
    modelFloor scalarFloor target positive pairCount).1.later_accurate modelAfter
  have last := (coefficientSelections bounds cached cellData initialAccuracy
    modelFloor scalarFloor target positive pairCount).2.later_accurate scalarAfter
  have grouped : target / 2 + target / 2 = target := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct]
    have half : (2 : Fraction.Rational)⁻¹ + (2 : Fraction.Rational)⁻¹ = 1 := by decide +kernel
    calc
      _ = target * ((2 : Fraction.Rational)⁻¹ + (2 : Fraction.Rational)⁻¹) := by ring1
      _ = target := by rewrite [half, Fraction.Field.mul_one_direct]; rfl
  exact bound.trans_lt ((Arithmetic.add_lt_add_direct first last).trans_eq grouped)

end CoefficientBudget

namespace CurvePoint

/-- Assemble the original interior cache from its actual supplied values without replaying any producer. -/
@[expose] def ofData (cached : PrimitiveTarget bounds original count) (prepared : CurveSource bounds cached)
    (time : Fraction.Rational) {timeInside : FixedRootBoxPath.Inside time}
    (pointReading : Reading leg.actual time timeInside) (interior : first < time ∧ time < last)
    (target : CurveTarget bounds cached prepared time ⟨interior.1.le, interior.2.le⟩)
    (residuals : Residuals reading pointReading leg.regular (Reading.ownerDistance target.val) 0 0)
    (compared : CurveCompared bounds cached prepared time pointReading ⟨interior.1.le, interior.2.le⟩
      target residuals.val)
    (sample : ContinuedNeighborhood.Point cached.patch
      (point site parameter 2 (Waist.direction quarter time) (by decide +kernel)).base)
    (equivalent : NamedEquivalent
      (target.val.certificate target.val.parameterNonzero).value.name sample.certificate.value.name) :
    CurvePoint bounds cached time pointReading interior :=
  ⟨cached, rfl, prepared, pointReading, rfl, target, residuals, compared, sample, equivalent⟩

variable {time : Fraction.Rational} {timeInside : FixedRootBoxPath.Inside time}
  {pointReading : Reading leg.actual time timeInside} {interior : first < time ∧ time < last}

/-- Read the same Point on the supplied original primitive parent through its whole retained equality.

The original exact neighborhood transport preserves the complete Point and
its numerical channel. This view lets the original supplied primitive bank
consume that same Point without rebuilding a model or acquiring an owner.
-/
@[expose] def sample (value : CurvePoint bounds cached time pointReading interior) :
    ContinuedNeighborhood.Point cached.patch
      (point site parameter 2 (Waist.direction quarter time) (by decide +kernel)).base :=
  ContinuedNeighborhood.Point.castPatch
    (congrArg (fun retained : PrimitiveTarget bounds original count => retained.patch) value.parent_eq).symm
    value.storedSample

/-- Reindexing to the original parent's patch retains the entire original Point heterogeneously. -/
theorem sample_heq (value : CurvePoint bounds cached time pointReading interior) :
    HEq value.sample value.storedSample :=
  ContinuedNeighborhood.Point.castPatch_heq _ _

/-- The exact original Point name is unchanged by its whole-parent patch view. -/
theorem sample_name (value : CurvePoint bounds cached time pointReading interior) :
    value.sample.certificate.value.name = value.storedSample.certificate.value.name :=
  ContinuedNeighborhood.Point.castPatch_name _ _

/-- Read the signed relation between the actual intermediate continuation and the identical original primitive Point. -/
@[expose] def equivalent (value : CurvePoint bounds cached time pointReading interior) :
    NamedEquivalent (value.target.val.certificate value.target.val.parameterNonzero).value.name
      value.sample.certificate.value.name :=
  NamedEquivalent.transport rfl value.sample_name.symm value.storedEquivalent

/-- The retained original scalar Reading has exactly its supplied input's numerical name. -/
theorem scalarReading_name (value : CurvePoint bounds cached time pointReading interior) :
    value.scalarReading.lift.value.name = pointReading.lift.value.name :=
  congrArg (fun retained : Reading leg.actual time timeInside => retained.lift.value.name) value.scalarReading_eq

/-- Read the original target-to-scalar relation without reducing the complete cached comparison record. -/
@[expose] def ownerAgreement (value : CurvePoint bounds cached time pointReading interior) :
    NamedEquivalent (value.target.val.certificate value.target.val.parameterNonzero).value.name
      value.scalarReading.lift.value.name :=
  CurveCompared.agrees bounds value.parent value.prepared time value.scalarReading
    ⟨interior.1.le, interior.2.le⟩ value.target value.residuals.val value.compared

/-- The retained scalar Reading agrees with the actual Point on the same stored parent before index transport. -/
@[expose] def storedReadingEquivalent (value : CurvePoint bounds cached time pointReading interior) :
    NamedEquivalent value.scalarReading.lift.value.name
      value.storedSample.certificate.value.name :=
  value.ownerAgreement.symm.trans value.storedEquivalent

/-- The original scalar Reading lies on the signed sheet of the same retained primitive Point.

Both computed relations consume their stored original owner and residual
caches. Whole Reading and parent equalities preserve the actual supplied
inputs and original Point; no scalar query or root is constructed again.
-/
@[expose] def readingEquivalent (value : CurvePoint bounds cached time pointReading interior) :
    NamedEquivalent pointReading.lift.value.name value.sample.certificate.value.name :=
  NamedEquivalent.transport value.scalarReading_name value.sample_name.symm
    value.storedReadingEquivalent

section ScalarCell

open Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot.ContinuedNeighborhood.Point (PrimitiveReading)
open Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive (PrimitiveModel)
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Polynomial.Dense.Power (OddPowers)
open Purelib.Approximation.Gaussian

variable {cellInterior : first < span.lower ∧ span.lower < last} {stage : Nat}
  {inverse : InverseRootPolynomial.Model (Paths.polynomial parameter) cached.patch.base.box}
  {powers : OddPowers inverse.value}

/-- Compare an actual scalar cell with the shared actual primitive-root reading on this same retained interior Point.

The signed relation is derived from the original cached continuation and
Point. Both existing Reading objects retain their real states and values;
the original finite comparison computes its own paid tails and radius bound.
No successful comparison, sheet identification or sample inequality is an input.
-/
def compareCell (value : CurvePoint bounds cached span.lower cellReading cellInterior)
    (cell : Model cellData cellReading cellAccuracy)
    (shared : PrimitiveReading value.sample stage inverse powers)
    (target : Fraction.Rational) (positive : 0 < target) :
    Equivalence.Observation.Comparison cell.rootReading shared.rootReading target :=
  cell.comparePrimitive value.readingEquivalent shared target positive

/-- The real zero-pair scalar coefficient is controlled by the same retained primitive and paid root comparison.

Original curve containment derives the inverse-model domain internally.
The computed minimum of the actual source and patch floors pays reciprocal
sensitivity on both original readings. The numerator, scale and common
primitive coefficient retain their actual complete original presentations.
-/
theorem cell_primitiveResidual_le (value : CurvePoint bounds cached span.lower cellReading cellInterior)
    (cell : Model cellData cellReading cellAccuracy)
    (pairs : cellDifferential.denominatorPairs = 0) (scale : cellDifferential.scale = 1)
    (shared : PrimitiveReading value.sample stage inverse powers)
    (common : PrimitiveModel cached.patch stage cellDifferential.numerator)
    {target : Fraction.Rational}
    (comparison : Equivalence.Observation.Comparison cell.rootReading shared.rootReading target) :
    cell.primitiveResidual common.coefficient ≤
      Norm.Basic.normSq ((cellDifferential.scale * cellDifferential.numerator.eval
        (Radial.point site parameter 2 (Waist.direction quarter span.lower) (by decide +kernel)).base) *
          Tangent.baseVelocity site parameter 2 quarter span.lower) *
        (2 * (quarterRadius cached.patch.inverseErrorScale stage +
          ((Model.comparisonFloor cellReading cached.patch)⁻¹ *
            (Model.comparisonFloor cellReading cached.patch)⁻¹) * comparison.bound)) := by
  exact cell.primitiveComparison_le pairs (fun location => ((congrArg (fun factor : Canonical =>
      factor * cellDifferential.numerator.eval location) scale).trans (Basic.one_mul _)).symm) shared common
    (curve_inside bounds cached span.lower ⟨cellInterior.1.le, cellInterior.2.le⟩) comparison

/-- Compute and retain the actual comparison whose paid residual controls the same original scalar coefficient.

This combines the original comparison producer with its internally derived
coefficient estimate. It retains the comparison itself as the existing
nominal owner; the additional coefficient guarantee is erased proof data.
-/
def coefficientComparison (value : CurvePoint bounds cached span.lower cellReading cellInterior)
    (cell : Model cellData cellReading cellAccuracy)
    (pairs : cellDifferential.denominatorPairs = 0) (scale : cellDifferential.scale = 1)
    (shared : PrimitiveReading value.sample stage inverse powers)
    (common : PrimitiveModel cached.patch stage cellDifferential.numerator)
    (target : Fraction.Rational) (positive : 0 < target) :
    {actual : Equivalence.Observation.Comparison cell.rootReading shared.rootReading target //
      cell.primitiveResidual common.coefficient ≤
        Norm.Basic.normSq ((cellDifferential.scale * cellDifferential.numerator.eval
          (Radial.point site parameter 2 (Waist.direction quarter span.lower) (by decide +kernel)).base) *
            Tangent.baseVelocity site parameter 2 quarter span.lower) *
          (2 * (quarterRadius cached.patch.inverseErrorScale stage +
            ((Model.comparisonFloor cellReading cached.patch)⁻¹ *
              (Model.comparisonFloor cellReading cached.patch)⁻¹) * actual.bound))} := by
  let comparison : Equivalence.Observation.Comparison cell.rootReading shared.rootReading target :=
    compareCell bounds value cell shared target positive
  exact ⟨comparison, cell_primitiveResidual_le bounds value cell pairs scale shared common comparison⟩

/-- The computed root-comparison allowance combines the actual scalar-cell sensitivity and two paid requests. -/
@[expose] def comparisonAllowance (_value : CurvePoint bounds cached span.lower cellReading cellInterior)
    (_cell : Model cellData cellReading cellAccuracy) : Fraction.Rational :=
  _cell.comparisonAllowance

/-- Actual paid root refinement and the same scalar cell pay the retained root-comparison allowance. -/
theorem comparison_bound_le (value : CurvePoint bounds cached span.lower cellReading cellInterior)
    (cell : Model cellData cellReading cellAccuracy)
    (sameModel : inverse = cached.patch.base.refine stage)
    (root : ContinuedNeighborhood.Point.PrimitiveRoot value.sample stage cellAccuracy.tolerance)
    (comparison : Equivalence.Observation.Comparison cell.rootReading
      (root.readModel inverse sameModel powers).rootReading cellAccuracy.tolerance) :
    comparison.bound ≤ comparisonAllowance bounds value cell :=
  cell.comparison_bound_le sameModel root comparison

/-- Retain the actual root request, shared primitive reading and paid comparison of this same scalar coefficient.

One original root request consumes the same retained interior Point. One
readModel consumes the supplied original inverse model and power cache.
The actual scalar observation and signed Point relation feed one original
comparison; its two actual radii and requested target pay the explicit
coefficient bound, without a supplied radius or coefficient payment.
-/
def coefficientRequest (value : CurvePoint bounds cached span.lower cellReading cellInterior)
    (cell : Model cellData cellReading cellAccuracy)
    {numerator : InverseRootPolynomial.Polynomial} {pairCount : Nat}
    (pairs : cellDifferential.denominatorPairs = pairCount)
    (scale : ∀ location, numerator.eval location = cellDifferential.scale * cellDifferential.numerator.eval location)
    (sameModel : inverse = cached.patch.base.refine stage)
    (common : PrimitiveModel cached.patch stage numerator pairCount) :
    Model.CoefficientRequest (sample := value.sample) (powers := powers) cell sameModel common :=
  cell.coefficientRequest (powers := powers) (numerator := numerator)
      (pairCount := pairCount) value.readingEquivalent pairs scale sameModel common
    (curve_inside bounds cached span.lower ⟨cellInterior.1.le, cellInterior.2.le⟩)

open Purelib.Approximation.Rational.Geometric

/-- The complete retained interior comparison is the original observation procedure on the same actual inputs. -/
theorem compareCell_eq (value : CurvePoint bounds cached span.lower cellReading cellInterior)
    (cell : Model cellData cellReading cellAccuracy)
    (shared : PrimitiveReading value.sample stage inverse powers)
    (target : Fraction.Rational) (positive : 0 < target) :
    compareCell bounds value cell shared target positive =
      Equivalence.Observation.Comparison.build cell.rootReading shared.rootReading
        value.readingEquivalent target positive := (rfl)

/-- The entire original interior request is the shared cell operation on its same retained signed Point and domain. -/
theorem coefficientRequest_cell (value : CurvePoint bounds cached span.lower cellReading cellInterior)
    (cell : Model cellData cellReading cellAccuracy)
    {numerator : InverseRootPolynomial.Polynomial} {pairCount : Nat}
    (pairs : cellDifferential.denominatorPairs = pairCount)
    (scale : ∀ location, numerator.eval location = cellDifferential.scale * cellDifferential.numerator.eval location)
    (sameModel : inverse = cached.patch.base.refine stage)
    (common : PrimitiveModel cached.patch stage numerator pairCount) :
    coefficientRequest (powers := powers) bounds value cell pairs scale sameModel common =
      cell.coefficientRequest (powers := powers) (numerator := numerator)
      (pairCount := pairCount) value.readingEquivalent pairs scale sameModel common
        (curve_inside bounds cached span.lower ⟨cellInterior.1.le, cellInterior.2.le⟩) := (rfl)

/-- The original interior request retains its complete comparison on the same actual shared reading. -/
theorem coefficientRequest_comparison (value : CurvePoint bounds cached span.lower cellReading cellInterior)
    (cell : Model cellData cellReading cellAccuracy)
    {numerator : InverseRootPolynomial.Polynomial} {pairCount : Nat}
    (pairs : cellDifferential.denominatorPairs = pairCount)
    (scale : ∀ location, numerator.eval location = cellDifferential.scale * cellDifferential.numerator.eval location)
    (sameModel : inverse = cached.patch.base.refine stage)
    (common : PrimitiveModel cached.patch stage numerator pairCount) :
    (coefficientRequest (powers := powers) bounds value cell pairs scale sameModel common).comparison =
      compareCell bounds value cell
        (coefficientRequest (powers := powers) bounds value cell pairs scale sameModel common).shared
        cellAccuracy.tolerance cellAccuracy.positive := (rfl)

end ScalarCell

end CurvePoint

/-- Construct an interior link using the actual supplied fixed source view of the same retained parent.

An entire interior bank can retain this source view outside its entry
producer. The genuine continuation, pair residuals, comparison and Point
are each computed once from this same source and original supplied Reading.
-/
@[expose] def curvePointFromSource (cached : PrimitiveTarget bounds original count)
    (prepared : CurveSource bounds cached)
    (time : Fraction.Rational) {timeInside : FixedRootBoxPath.Inside time}
    (pointReading : Reading leg.actual time timeInside) (interior : first < time ∧ time < last) :
    CurvePoint bounds cached time pointReading interior :=
  let target : CurveTarget bounds cached prepared time ⟨interior.1.le, interior.2.le⟩ :=
    curveTarget bounds cached prepared time ⟨interior.1.le, interior.2.le⟩
  let residuals : Residuals reading pointReading leg.regular (Reading.ownerDistance target.val) 0 0 :=
    ⟨Reading.PairResiduals.build reading pointReading leg.regular (Reading.ownerDistance target.val) 0 0, rfl⟩
  let compared : CurveCompared bounds cached prepared time pointReading ⟨interior.1.le, interior.2.le⟩
      target residuals.val :=
    curveCompared bounds cached prepared time pointReading ⟨interior.1.le, interior.2.le⟩ target residuals.val
  let sample : ContinuedNeighborhood.Point cached.patch
      (point site parameter 2 (Waist.direction quarter time) (by decide +kernel)).base :=
    ContinuedNeighborhood.Point.acquire cached.patch _ (curve_inside bounds cached time ⟨interior.1.le, interior.2.le⟩)
  let equivalent := curveTargetEquivalent bounds cached prepared time ⟨interior.1.le, interior.2.le⟩ target sample
  CurvePoint.ofData bounds cached prepared time pointReading interior target residuals compared sample equivalent

/-- Construct the actual interior scalar-to-primitive link from the same original retained move and supplied Reading.

The time must be strictly inside the paid interval. The original source
view is read once and consumed by the cache-aware constructor. Existing
source and endpoint Points, targets and preparation caches remain unchanged.
-/
@[expose] def curvePoint (cached : PrimitiveTarget bounds original count) (time : Fraction.Rational)
    {timeInside : FixedRootBoxPath.Inside time} (pointReading : Reading leg.actual time timeInside)
    (interior : first < time ∧ time < last) : CurvePoint bounds cached time pointReading interior :=
  curvePointFromSource bounds cached (curveSource bounds cached) time pointReading interior

/-- The default interior producer is the complete cache-aware procedure on the same actual retained source view. -/
theorem curvePoint_default (cached : PrimitiveTarget bounds original count) (time : Fraction.Rational)
    {timeInside : FixedRootBoxPath.Inside time} (pointReading : Reading leg.actual time timeInside)
    (interior : first < time ∧ time < last) :
    curvePoint bounds cached time pointReading interior =
      curvePointFromSource bounds cached (curveSource bounds cached) time pointReading interior := rfl

section ScalarPoints

open Purelib.Polynomial.Dense.Power (OddPowers)
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive (PrimitiveModel)

section

attribute [local irreducible] Paths.polynomial OwnerBudget.accuracy OwnerBudget.request
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval Fraction.mul Fraction.add Fraction.div

/-- The computed source or strict-interior view of an actual scalar occurrence on its original primitive parent.

Each branch retains either the identical source Point with its exact time
transport, or the original whole CurvePoint with its actual continuation and
signed comparison. No root, request or nominal Point family replaces either
original branch.
-/
inductive ScalarPoint (cached : PrimitiveTarget bounds original count)
    (sourcePoint : SourcePoint bounds cached) {span : Interval.Bounds}
    {scalarInside : FixedRootBoxPath.Inside span.lower} (scalarReading : Reading leg.actual span.lower scalarInside) :
    Type 1 where
  /-- The scalar occurrence lies at the exact original source time and reuses the transported source Point. -/
  | atSource (sameTime : span.lower = first)
      (point : SourcePoint.At bounds cached sourcePoint span.lower sameTime)
  /-- The scalar occurrence lies strictly inside the paid interval and retains its full interior CurvePoint. -/
  | interior (within : first < span.lower ∧ span.lower < last)
      (point : CurvePoint bounds cached span.lower scalarReading within)

end

/-- Construct the actual source or interior scalar link from retained original caches and intrinsic interval bounds.

Exact time equality retains the same original source Point. Otherwise the
strict interior follows from the retained lower/upper bounds, and the
original interior factory consumes the supplied fixed source view. Neither
branch accepts a successful comparison, domain or replacement owner.
-/
def scalarPoint (cached : PrimitiveTarget bounds original count) (sourcePoint : SourcePoint bounds cached)
    (prepared : CurveSource bounds cached) {span : Interval.Bounds}
    {scalarInside : FixedRootBoxPath.Inside span.lower} (scalarReading : Reading leg.actual span.lower scalarInside)
    (within : first ≤ span.lower ∧ span.lower < last) : ScalarPoint bounds cached sourcePoint scalarReading :=
  if sameTime : span.lower = first then
    .atSource sameTime (SourcePoint.atTime bounds cached sourcePoint span.lower sameTime)
  else
    have later : first < span.lower :=
      ⟨within.1, fun reverse => sameTime (Fraction.Order.Basic.le_antisymm _ _ reverse within.1)⟩
    .interior ⟨later, within.2⟩
      (curvePointFromSource bounds cached prepared span.lower scalarReading ⟨later, within.2⟩)

namespace ScalarPoint

variable {scalarInside : FixedRootBoxPath.Inside span.lower}
  {scalarReading : Reading leg.actual span.lower scalarInside}

/-- Read the same original source or interior Point without a query or acquisition. -/
@[expose] def sample (value : ScalarPoint bounds cached sourcePoint scalarReading) :
    ContinuedNeighborhood.Point cached.patch
      (coordinate site parameter 2 quarter (by decide +kernel) span.lower) :=
  match value with
  | .atSource _ retained => retained.val
  | .interior _ retained => retained.sample

/-- Request the actual scalar coefficient through its retained original source or strict-interior producer.

Both branches return the EXISTING CoefficientRequest on their same stored
Point and original scalar observation. The original inverse/power/common
model caches feed one original root request, shared reading and numerical
comparison; no separate branch algorithm or successful payment is supplied.
-/
def coefficientRequest (value : ScalarPoint bounds cached sourcePoint scalarReading)
    {cellRadicand : Purelib.Algebra.Quadratic.Pair.Polynomial.Coefficients}
    {cellDifferential : OddPowerDifferential cellRadicand}
    {cellData : WaistBounds site parameter cellDifferential} {cellAccuracy : AccuracyRequest}
    (cell : Model cellData scalarReading cellAccuracy)
    {numerator : InverseRootPolynomial.Polynomial} {pairCount : Nat}
    (pairs : cellDifferential.denominatorPairs = pairCount)
    (scale : ∀ location, numerator.eval location = cellDifferential.scale * cellDifferential.numerator.eval location)
    {stage : Nat} {inverse : InverseRootPolynomial.Model (Paths.polynomial parameter) cached.patch.base.box}
    (powers : OddPowers inverse.value) (sameModel : inverse = cached.patch.base.refine stage)
    (common : PrimitiveModel cached.patch stage numerator pairCount) :
    Model.CoefficientRequest (sample := value.sample) (powers := powers) cell sameModel common :=
  match value with
  | .atSource sameTime retained => sourceCoefficientRequest bounds cached sourcePoint sameTime retained cell
      pairs scale powers sameModel common
  | .interior _ retained => CurvePoint.coefficientRequest (powers := powers) bounds retained cell
      pairs scale sameModel common

end ScalarPoint

/-- Retain the computed original scalar branch and its complete paid coefficient request on the same cached primitive.

The target, source Point and fixed source view are supplied completed work.
One source/interior construction and one original coefficient request retain
their actual factory result, Point, root, reading, comparison and payments.
Intrinsic dyadic containment supplies the interval bounds at production
clients; no requested residual estimate is an input.
-/
def scalarCoefficientRequest (retained : Anchored bounds original count)
    (prepared : CurveSource bounds retained.target) {span : Interval.Bounds}
    {scalarInside : FixedRootBoxPath.Inside span.lower} {scalarReading : Reading leg.actual span.lower scalarInside}
    {cellRadicand : Purelib.Algebra.Quadratic.Pair.Polynomial.Coefficients}
    {cellDifferential : OddPowerDifferential cellRadicand}
    {cellData : WaistBounds site parameter cellDifferential} {cellAccuracy : AccuracyRequest}
    (cell : Model cellData scalarReading cellAccuracy) (within : first ≤ span.lower ∧ span.lower < last)
    {numerator : InverseRootPolynomial.Polynomial} {pairCount : Nat}
    (pairs : cellDifferential.denominatorPairs = pairCount)
    (scale : ∀ location, numerator.eval location = cellDifferential.scale * cellDifferential.numerator.eval location)
    {stage : Nat}
    {inverse : InverseRootPolynomial.Model (Paths.polynomial parameter) retained.target.patch.base.box}
    (powers : OddPowers inverse.value) (sameModel : inverse = retained.target.patch.base.refine stage)
    (common : PrimitiveModel retained.target.patch stage numerator pairCount) :
    Σ point : {actual : ScalarPoint bounds retained.target retained.sourcePoint scalarReading //
        actual = scalarPoint bounds retained.target retained.sourcePoint prepared scalarReading within},
      Model.CoefficientRequest (sample := point.val.sample) (powers := powers) cell sameModel common :=
  let point := scalarPoint bounds retained.target retained.sourcePoint prepared scalarReading within
  let request := ScalarPoint.coefficientRequest bounds point cell pairs scale powers sameModel common
  ⟨⟨point, rfl⟩, request⟩

end ScalarPoints

section ScalarModels

open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive (PrimitiveModel)
open Purelib.Polynomial.Dense.Power (OddPowers)
open Purelib.Polynomial.Bounds (Horner)
open Radial.Differential.Refinement (Piece Layer)

section

attribute [local irreducible] Paths.polynomial OwnerBudget.accuracy OwnerBudget.request
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval Fraction.mul Fraction.add Fraction.div

/-- The once-retained original inverse model, its complete odd powers and common primitive on one actual patch.

This structure retains all three original factory results. Their same patch,
refinement index and displayed numerator remain indices; no root, primitive
record or polynomial presentation is reconstructed.
-/
structure ScalarModels (cached : PrimitiveTarget bounds original count) (index : Nat)
    (numerator : Pair.Polynomial.Coefficients) (pairCount : optParam Nat 0)
    (supplied : Option (PrimitiveModel cached.patch index numerator pairCount) := none) : Type where
  /-- The complete original inverse model retained at this same actual refinement index. -/
  inverse : InverseRootPolynomial.Model (Paths.polynomial parameter) cached.patch.base.box
  /-- The retained whole inverse model is exactly the original refinement result. -/
  inverse_eq : inverse = cached.patch.base.refine index
  /-- The same complete odd-power cache computed on this actual retained inverse polynomial. -/
  powers : OddPowers inverse.value
  /-- The retained odd powers are the entire original factory result on this same inverse polynomial. -/
  powers_eq : powers = OddPowers.build inverse.value
  /-- The original common primitive retained on this same patch, numerator and model stage. -/
  common : PrimitiveModel cached.patch index numerator pairCount
  /-- The common primitive is the whole original factory result consuming the actual retained inverse model. -/
  common_eq : common = match supplied with
    | none => PrimitiveModel.ofPowers cached.patch index numerator inverse
        (congrArg (fun model => model.value) inverse_eq) powers pairCount
    | some retained => retained

end

variable {index : Nat} {numerator : Pair.Polynomial.Coefficients} {pairCount : Nat}

namespace ScalarModels

/-- The exact retained inverse and complete original odd powers at one indexed primitive parent.

Both whole factory equations retain the original cached objects. This
existing dependent pair is supplied work; reading it computes no model or
power polynomial.
-/
@[expose] def Factors (cached : PrimitiveTarget bounds original count) (index : Nat) : Type :=
  Σ inverse : {actual : InverseRootPolynomial.Model (Paths.polynomial parameter) cached.patch.base.box //
      actual = cached.patch.base.refine index},
    {actual : OddPowers inverse.val.value // actual = OddPowers.build inverse.val.value}

/-- Assemble the original three-cache model view from its actual factors and certified common primitive.

The complete input objects are forwarded literally. The supplied common
certificate carries the same existing default-or-retained factory equation;
this constructor performs no numerical operation or polynomial scaling.
-/
@[expose] def ofCached (cached : PrimitiveTarget bounds original count) (index : Nat)
    (numerator : Pair.Polynomial.Coefficients) (factors : Factors bounds cached index) (pairCount : Nat)
    (supplied : Option (PrimitiveModel cached.patch index numerator pairCount))
    (common : {actual : PrimitiveModel cached.patch index numerator pairCount //
      actual = match supplied with
        | none => PrimitiveModel.ofPowers cached.patch index numerator factors.1.val
            (congrArg (fun model => model.value) factors.1.property) factors.2.val pairCount
        | some retained => retained}) : ScalarModels bounds cached index numerator pairCount supplied :=
  ⟨factors.1.val, factors.1.property, factors.2.val, factors.2.property, common.val, common.property⟩

/-- Attach the actual retained factors and common primitive to the original three-cache model view.

An actual supplied primitive is forwarded literally. Without one, the
original power-aware constructor consumes the same retained factors; its
zero-pair branch is the complete former derivative-bound construction.
-/
@[expose] def ofFactors (cached : PrimitiveTarget bounds original count) (index : Nat)
    (numerator : Pair.Polynomial.Coefficients) (factors : Factors bounds cached index)
    (pairCount : optParam Nat 0)
    (supplied : Option (PrimitiveModel cached.patch index numerator pairCount) := none) :
    ScalarModels bounds cached index numerator pairCount supplied :=
  let common := match supplied with
    | none => PrimitiveModel.ofPowers cached.patch index numerator factors.1.val
        (congrArg (fun model => model.value) factors.1.property) factors.2.val pairCount
    | some retained => retained
  ofCached bounds cached index numerator factors pairCount supplied ⟨common, rfl⟩

end ScalarModels

/-- Compute or consume the same original inverse, powers and common primitive once outside scalar cell entries.

The omitted inputs retain the complete old inverse/powers/ofModel factory.
Supplied actual factors and primitive remain whole original cached objects;
no model, power, coefficient or primitive is recomputed for that branch.
-/
def scalarModels (cached : PrimitiveTarget bounds original count) (index : Nat)
    (numerator : Pair.Polynomial.Coefficients) (pairCount : optParam Nat 0)
    (supplied : Option (PrimitiveModel cached.patch index numerator pairCount) := none)
    (factors : Option (ScalarModels.Factors bounds cached index) := none) :
    ScalarModels bounds cached index numerator pairCount supplied :=
  let actual := match factors with
    | some retained => retained
    | none =>
        let inverse := cached.patch.base.refine index
        let powers := OddPowers.build inverse.value
        ⟨⟨inverse, rfl⟩, ⟨powers, rfl⟩⟩
  ScalarModels.ofFactors bounds cached index numerator actual pairCount supplied

/-- Omitting the odd-power and supplied-cache inputs retains the entire original three-cache factory result. -/
theorem scalarModels_default (cached : PrimitiveTarget bounds original count) (index : Nat)
    (numerator : Pair.Polynomial.Coefficients) :
    scalarModels bounds cached index numerator =
      (let inverse := cached.patch.base.refine index
       let powers := OddPowers.build inverse.value
       let common := PrimitiveModel.ofModel cached.patch index numerator inverse rfl
       ⟨inverse, rfl, powers, rfl, common, rfl⟩) := (rfl)

/-- Supplying retained original factors forwards the complete factor/common construction without a second factory. -/
theorem scalarModels_ofFactors (cached : PrimitiveTarget bounds original count) (index : Nat)
    (numerator : Pair.Polynomial.Coefficients) (pairCount : Nat)
    (supplied : Option (PrimitiveModel cached.patch index numerator pairCount))
    (factors : ScalarModels.Factors bounds cached index) :
    scalarModels bounds cached index numerator pairCount supplied (some factors) =
      ScalarModels.ofFactors bounds cached index numerator factors pairCount supplied := (rfl)

namespace ScalarModels

section Requests

open Purelib.Approximation.Rational.Geometric

/-- One actual original scalar Point and whole coefficient request consuming the same retained model cache.

The Point keeps its entire original factory equality for every proof of the
same time interval. The original request retains its selected root, shared
reading, comparison and payments. The final scalar bound concerns those
actual retained observations rather than a newly sampled coefficient.
-/
@[expose] def CellRequest (retained : Anchored bounds original count)
    (prepared : CurveSource bounds retained.target)
    {numerator : Pair.Polynomial.Coefficients} {pairCount : Nat}
    {retainedCommon : Option (PrimitiveModel retained.target.patch index numerator pairCount)}
    (models : ScalarModels bounds retained.target index numerator pairCount retainedCommon)
    (cell : Model cellData cellReading cellAccuracy) (target : Fraction.Rational) : Type 1 :=
  Σ linked : {actual : ScalarPoint bounds retained.target retained.sourcePoint cellReading //
      ∀ within : first ≤ span.lower ∧ span.lower < last,
        actual = scalarPoint bounds retained.target retained.sourcePoint prepared cellReading within},
    {_actual : Model.CoefficientRequest (sample := linked.val.sample) (powers := models.powers)
        cell models.inverse_eq models.common // cell.primitiveResidual models.common.coefficient < target}

/-- Consume one actual supplied scalar cell with the retained inverse, powers and common primitive.

Original finite selections and the exact scalar accuracy equation pay the
computed residual bound. The Point and complete original request are built
once by the original combined producer; proof transport changes no cache,
source, signed owner or numerical channel.
-/
def request (retained : Anchored bounds original count) (prepared : CurveSource bounds retained.target)
    {numerator : Pair.Polynomial.Coefficients} {pairCount : Nat}
    {retainedCommon : Option (PrimitiveModel retained.target.patch index numerator pairCount)}
    (models : ScalarModels bounds retained.target index numerator pairCount retainedCommon)
    (cell : Model cellData cellReading cellAccuracy) (within : first ≤ span.lower ∧ span.lower < last)
    (pairs : cellDifferential.denominatorPairs = pairCount)
    (scale : ∀ location, numerator.eval location = cellDifferential.scale * cellDifferential.numerator.eval location)
    (initialAccuracy : AccuracyRequest) (depth modelFloor scalarFloor : Nat)
    (target : Fraction.Rational) (positive : 0 < target)
    (accuracy_eq : cellAccuracy.tolerance = quarterRadius initialAccuracy.tolerance depth)
    (modelAfter : (coefficientSelections bounds retained.target cellData initialAccuracy
      modelFloor scalarFloor target positive pairCount).1.stage ≤ index)
    (scalarAfter : (coefficientSelections bounds retained.target cellData initialAccuracy
      modelFloor scalarFloor target positive pairCount).2.stage ≤ depth) :
    CellRequest bounds retained prepared models cell target := by
  let original := scalarCoefficientRequest bounds retained prepared cell within pairs scale
    models.powers models.inverse_eq models.common
  have attained := coefficient_error_lt bounds retained.target cell models.inverse_eq models.common original.2
    initialAccuracy depth modelFloor scalarFloor target positive accuracy_eq modelAfter scalarAfter
  exact ⟨⟨original.1.val, fun _ => original.1.property⟩, ⟨original.2, attained⟩⟩

/-- The original ordered dependent bank of actual scalar Points and coefficient requests on one retained parent.

The supplied scalar layer and its exact bounded occurrences remain the
indices. Every request consumes the same stored inverse, powers, common
primitive and fixed prepared source; the bank adds no nominal owner family.
-/
@[expose] def LayerRequests (retained : Anchored bounds original count)
    (prepared : CurveSource bounds retained.target)
    {numerator : Pair.Polynomial.Coefficients} {pairCount : Nat}
    {retainedCommon : Option (PrimitiveModel retained.target.patch index numerator pairCount)}
    (models : ScalarModels bounds retained.target index numerator pairCount retainedCommon)
    {initialAccuracy : AccuracyRequest} {initial : Piece cellData leg.actual initialAccuracy} {depth : Nat}
    (layer : Layer initial depth) (target : Fraction.Rational) : Type 1 :=
  DependentProduct layer.pieces (fun ordinal =>
    CellRequest bounds retained prepared models (layer.pieces[ordinal.val]'ordinal.isLt).cell target)

/-- Construct the actual ordered source/interior requests from the same supplied scalar factory layer.

Exact original spans derive every interval bound and positive child width.
The producer consumes the original paid cells; it does not rebuild the layer,
repeat its readings, prepare a source or compute models inside the entries.
The actual upper endpoint remains excluded from source/interior selection.
-/
def layerRequests (retained : Anchored bounds original count) (prepared : CurveSource bounds retained.target)
    {numerator : Pair.Polynomial.Coefficients} {pairCount : Nat}
    {retainedCommon : Option (PrimitiveModel retained.target.patch index numerator pairCount)}
    (models : ScalarModels bounds retained.target index numerator pairCount retainedCommon)
    {initialAccuracy : AccuracyRequest} (initial : Piece cellData leg.actual initialAccuracy)
    (span_eq : initial.span.lower = first ∧ initial.span.upper = last) (proper : first < last)
    {depth : Nat} (layer : Layer initial depth)
    (spans : layer.pieces.map (fun piece => piece.span) = Interval.Bisection.parts depth initial.span)
    (pairs : cellDifferential.denominatorPairs = pairCount)
    (scale : ∀ location, numerator.eval location = cellDifferential.scale * cellDifferential.numerator.eval location)
    (modelFloor scalarFloor : Nat) (target : Fraction.Rational) (positive : 0 < target)
    (modelAfter : (coefficientSelections bounds retained.target cellData initialAccuracy
      modelFloor scalarFloor target positive pairCount).1.stage ≤ index)
    (scalarAfter : (coefficientSelections bounds retained.target cellData initialAccuracy
      modelFloor scalarFloor target positive pairCount).2.stage ≤ depth) :
    LayerRequests bounds retained prepared models layer target := by
  refine DependentProduct.ofFn layer.pieces (fun ordinal => ?_)
  let piece := layer.pieces[ordinal.val]'ordinal.isLt
  have member : piece ∈ layer.pieces := List.getElem_mem ordinal.isLt
  have initialProper : initial.span.lower < initial.span.upper := by
    rewrite [span_eq.1, span_eq.2]
    exact proper
  have within : first ≤ piece.span.lower ∧ piece.span.lower < last := by
    have original := layer.lower_within spans initialProper piece member
    rewrite [span_eq.1, span_eq.2] at original
    exact original
  exact request bounds retained prepared models piece.cell within pairs scale initialAccuracy depth
    modelFloor scalarFloor target positive layer.accuracy_eq modelAfter scalarAfter

namespace LayerRequests

/-- Read the actual retained Point, whole coefficient request and payment at the original scalar occurrence. -/
@[expose] def get {retained : Anchored bounds original count} {prepared : CurveSource bounds retained.target}
    {numerator : Pair.Polynomial.Coefficients} {pairCount : Nat}
    {retainedCommon : Option (PrimitiveModel retained.target.patch index numerator pairCount)}
    {models : ScalarModels bounds retained.target index numerator pairCount retainedCommon}
    {initialAccuracy : AccuracyRequest} {initial : Piece cellData leg.actual initialAccuracy} {depth : Nat}
    {layer : Layer initial depth} {target : Fraction.Rational}
    (requests : LayerRequests bounds retained prepared models layer target) (ordinal : Fin layer.pieces.length) :
    CellRequest bounds retained prepared models (layer.pieces[ordinal.val]'ordinal.isLt).cell target :=
  DependentProduct.get layer.pieces requests ordinal

/-- The finite maximum of actual same-layer coefficient residuals is bounded by the computed request target.

The proof consumes the actual stored request at each original bounded
occurrence. The existing nonnegative finite maximum supplies the zero and
list cases; neither residual decay nor a desired sample inequality is a
caller premise of the request producer.
-/
theorem residual_le {retained : Anchored bounds original count} {prepared : CurveSource bounds retained.target}
    {numerator : Pair.Polynomial.Coefficients} {pairCount : Nat}
    {retainedCommon : Option (PrimitiveModel retained.target.patch index numerator pairCount)}
    {models : ScalarModels bounds retained.target index numerator pairCount retainedCommon}
    {initialAccuracy : AccuracyRequest} {initial : Piece cellData leg.actual initialAccuracy} {depth : Nat}
    {layer : Layer initial depth} {target : Fraction.Rational}
    (requests : LayerRequests bounds retained prepared models layer target) (positive : 0 < target) :
    layer.primitiveResidual models.common.coefficient ≤ target := by
  apply Data.Rat.List.Maximum.nonnegativeMaximum_le _ positive.le
  intro residual member
  rcases Data.List.Map.mem_map.mp member with ⟨piece, pieceMember, equal⟩
  rcases List.getElem_of_mem pieceMember with ⟨ordinal, bound, samePiece⟩
  have attained := (requests.get bounds ⟨ordinal, bound⟩).2.property.le
  rewrite [samePiece] at attained
  exact equal ▸ attained

end LayerRequests

end Requests

end ScalarModels

/-- An actual scalar factory layer on this original move has its finite primitive bound on the same retained patch.

The interval endpoint equations express the same original chart occurrence.
The actual paid move derives all curved-domain containment internally. The
original finite telescope consumes the supplied model, Horner cache and
actual cell residuals. An optional upper ceiling consumes a proved request
bank bound; the literal default remains its actual original residual
maximum. No inverse-root domain extension is performed.
-/
theorem scalarLayer_error_le (cached : PrimitiveTarget bounds original count)
    {cellRadicand : Pair.Polynomial.Coefficients}
    {cellDifferential : Hyperelliptic.Differentials.OddPower.Basic.OddPowerDifferential cellRadicand}
    {cellData : WaistBounds site parameter cellDifferential}
    {initialAccuracy : AccuracyRequest} (initial : Piece cellData leg.actual initialAccuracy)
    (span_eq : initial.span.lower = first ∧ initial.span.upper = last)
    {depth index : Nat} (layer : Layer initial depth)
    (spans : layer.pieces.map (fun piece => piece.span) = Interval.Bisection.parts depth initial.span)
    {numerator : Pair.Polynomial.Coefficients} {pairCount : Nat}
    {retainedCommon : Option (PrimitiveModel cached.patch index numerator pairCount)}
    (models : ScalarModels bounds cached index numerator pairCount retainedCommon) (horner : Horner)
    (horner_eq : horner = Purelib.Polynomial.Dense.Gaussian.Bounds.Box.denseHornerNormBounds
      models.common.coefficient cached.patch.box)
    (ceiling : {upper : Fraction.Rational // layer.primitiveResidual models.common.coefficient ≤ upper} :=
      ⟨layer.primitiveResidual models.common.coefficient, Fraction.Order.Basic.le_refl _⟩) :
    Norm.Basic.normSq (models.common.primitive.value.eval
        (coordinate site parameter 2 quarter (by decide +kernel) last) -
      models.common.primitive.value.eval (coordinate site parameter 2 quarter (by decide +kernel) first) -
      layer.model.integralSample) ≤
        4 * (models.common.primitive.remainderBound * ((25 / 4) * normSq (halfGap site parameter)) ^ 2 +
          horner.value * ((25 / 4) * normSq (halfGap site parameter))) * initial.span.width ^ 2 *
            quarterRadius (initial.span.width ^ 2) depth +
              2 * ceiling.val * initial.span.width ^ 2 := by
  have domain : ∀ time, initial.span.Contains time → cached.patch.box.Contains
      (point site parameter 2 (Waist.direction quarter time) (by decide +kernel)).base := by
    intro time contained
    apply curve_inside bounds cached time
    exact ⟨span_eq.1 ▸ contained.1, span_eq.2 ▸ contained.2⟩
  have estimated := layer.spatialPrimitive_error_le spans models.common.primitive horner horner_eq domain
  rewrite [span_eq.1, span_eq.2] at estimated
  simp only [Norm.Basic.normSq_eq_canonical] at estimated ⊢
  have residual := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct ceiling.property
      (by decide +kernel : (0 : Fraction.Rational) ≤ 2))
    (Arithmetic.sq_nonneg_direct initial.span.width)
  exact estimated.trans
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) residual)

namespace ScalarModels

open Purelib.Approximation.Rational.Geometric
open Purelib.Polynomial.Dense.Gaussian.Bounds

variable {initialAccuracy : AccuracyRequest}
  {initial : Piece cellData leg.actual initialAccuracy} {modelFloor scalarFloor : Nat}
  {target : Fraction.Rational} {positive : 0 < target}

/-- The coefficient target whose actual squared-width weighted contribution pays half the final integral request. -/
@[expose] def coefficientTarget (initial : Piece cellData leg.actual initialAccuracy)
    (target : Fraction.Rational) : Fraction.Rational :=
  Budget.Weighted.allowance (target / 2) (2 * initial.span.width ^ 2)

/-- The original weighted coefficient allowance is positive at every positive integral target. -/
theorem coefficientTarget_positive (initial : Piece cellData leg.actual initialAccuracy)
    {target : Fraction.Rational} (positive : 0 < target) : 0 < coefficientTarget initial target :=
  Budget.Weighted.allowance_positive
    (Fraction.Order.Field.div_pos_direct positive (by decide +kernel))
    (Arithmetic.mul_nonneg_direct (by decide +kernel)
      (Arithmetic.sq_nonneg_direct _))

/-- The original finite Taylor scale of this actual common primitive on the supplied original scalar interval.

The retained gap quadrance and actual Horner cache are used once. This scale
is chosen after the inverse polynomial, so no uniform Taylor bound over
changing inverse-model degrees or coefficients is presumed.
-/
@[expose] def taylorScale {cached : PrimitiveTarget bounds original count} {index : Nat}
    {numerator : Pair.Polynomial.Coefficients} {pairCount : Nat}
    {retainedCommon : Option (PrimitiveModel cached.patch index numerator pairCount)}
    (models : ScalarModels bounds cached index numerator pairCount retainedCommon)
    (initial : Piece cellData leg.actual initialAccuracy) (horner : Horner) : Fraction.Rational :=
  4 * (models.common.primitive.remainderBound * ((25 / 4) * cellData.gapNorm.value) ^ 2 +
    horner.value * ((25 / 4) * cellData.gapNorm.value)) * initial.span.width ^ 2 * initial.span.width ^ 2

/-- The actual retained primitive and original box Horner cache have a nonnegative finite Taylor scale. -/
theorem taylorScale_nonnegative {cached : PrimitiveTarget bounds original count} {index : Nat}
    {numerator : Pair.Polynomial.Coefficients} {pairCount : Nat}
    {retainedCommon : Option (PrimitiveModel cached.patch index numerator pairCount)}
    (models : ScalarModels bounds cached index numerator pairCount retainedCommon)
    (initial : Piece cellData leg.actual initialAccuracy) (horner : Horner)
    (horner_eq : horner = Box.denseHornerNormBounds models.common.coefficient cached.patch.box) :
    0 ≤ taylorScale bounds models initial horner := by
  have hornerNonnegative : 0 ≤ horner.value := by
    rewrite [horner_eq]
    exact (Box.denseHornerNormBounds_nonneg models.common.coefficient cached.patch.box).1
  exact Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel)
        (Fraction.Order.add_nonnegative
          (Arithmetic.mul_nonneg_direct models.common.primitive.remainderBound_nonnegative
            (Arithmetic.sq_nonneg_direct _))
          (Arithmetic.mul_nonneg_direct hornerNonnegative
            (Arithmetic.mul_nonneg_direct (by decide +kernel) cellData.gapNorm_nonnegative))))
      (Arithmetic.sq_nonneg_direct _))
    (Arithmetic.sq_nonneg_direct _)

namespace Precision

/-- The exact whole original coefficient-selection pair and its complete factory equation at the integral allowance. -/
@[expose] def Selections (cached : PrimitiveTarget bounds original count)
    (initial : Piece cellData leg.actual initialAccuracy) (modelFloor scalarFloor : Nat)
    (target : Fraction.Rational) (positive : 0 < target) (pairCount : Nat) : Type :=
  let error := coefficientTarget initial target
  {actual : Search.Selection (modelErrorScale bounds cached cellData pairCount) modelFloor (error / 2) ×
      Search.Selection (samplingErrorScale bounds cached cellData initialAccuracy pairCount)
          scalarFloor (error / 2) //
    actual = coefficientSelections bounds cached cellData initialAccuracy modelFloor scalarFloor error
      (coefficientTarget_positive initial positive) pairCount}

section

attribute [local irreducible] Paths.polynomial OwnerBudget.accuracy OwnerBudget.request
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval Fraction.mul Fraction.add Fraction.div

/-- An actual original three-cache model view at a retained sufficient model stage.

The optional common primitive remains its whole original input. The proof
compares only the original finite model Selection stage to this actual
retained index; it is not a residual bound or successful comparison premise.
-/
structure Retained (cached : PrimitiveTarget bounds original count)
    (initial : Piece cellData leg.actual initialAccuracy) (modelFloor scalarFloor : Nat)
    (target : Fraction.Rational) (positive : 0 < target)
    (numerator : Pair.Polynomial.Coefficients) (pairCount : Nat) : Type where
  /-- The actual retained model refinement stage index. -/
  index : Nat
  /-- The optional supplied common primitive model at the retained stage. -/
  common : Option (PrimitiveModel cached.patch index numerator pairCount)
  /-- The actual retained three-cache scalar models view at the retained stage. -/
  models : ScalarModels bounds cached index numerator pairCount common
  /-- The retained model stage satisfies the computed finite model Selection floor. -/
  stage_ge : (coefficientSelections bounds cached cellData initialAccuracy modelFloor scalarFloor
    (coefficientTarget initial target) (coefficientTarget_positive initial positive) pairCount).1.stage ≤ index

end

/-- Read the actual retained model index and common-primitive input, or the literal computed default stage. -/
@[expose] def parameters (cached : PrimitiveTarget bounds original count)
    (numerator : Pair.Polynomial.Coefficients) (pairCount : Nat) (selected : Nat)
    (suppliedModels : Option
      (Retained bounds cached initial modelFloor scalarFloor target positive numerator pairCount)) :
    Σ index : Nat, Option (PrimitiveModel cached.patch index numerator pairCount) :=
  match suppliedModels with
  | none => ⟨selected, none⟩
  | some retained => ⟨retained.index, retained.common⟩

/-- Consume the same supplied whole model view, or compute its original default once outside cell entries. -/
private def modelsAt (cached : PrimitiveTarget bounds original count)
    (numerator : Pair.Polynomial.Coefficients) (pairCount : Nat) (selected : Nat)
    (suppliedModels : Option
      (Retained bounds cached initial modelFloor scalarFloor target positive numerator pairCount)) :
    let actual := parameters bounds cached numerator pairCount selected suppliedModels
    ScalarModels bounds cached actual.1 numerator pairCount actual.2 := by
  cases suppliedModels with
  | none => exact scalarModels bounds cached selected numerator pairCount
  | some retained => exact retained.models

end Precision

section

attribute [local irreducible] Paths.polynomial OwnerBudget.accuracy OwnerBudget.request
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval Fraction.mul Fraction.add Fraction.div

/-- The original finite coefficient choices, actual model/Horner caches and subsequent Taylor selection.

The omitted numerator, pair and retained-model inputs are the complete old
zero-pair constructor. A supplied original view retains its actual later
model index and selected-floor proof; both the Taylor scale and subsequent
requests consume that same stored polynomial and common primitive.
-/
structure Precision (cached : PrimitiveTarget bounds original count)
    (initial : Piece cellData leg.actual initialAccuracy) (modelFloor scalarFloor : Nat)
    (target : Fraction.Rational) (positive : 0 < target)
    (numerator : Pair.Polynomial.Coefficients := cellDifferential.numerator) (pairCount : optParam Nat 0)
    (suppliedModels : Option
      (Precision.Retained bounds cached initial modelFloor scalarFloor target positive numerator pairCount) := none) :
    Type where
  /-- Both whole original coefficient Selections retained before the actual model view was consumed. -/
  coefficients :
    Search.Selection (modelErrorScale bounds cached cellData pairCount) modelFloor
      (coefficientTarget initial target / 2) ×
      Search.Selection (samplingErrorScale bounds cached cellData initialAccuracy pairCount)
        scalarFloor (coefficientTarget initial target / 2)
  /-- The actual retained coefficient pair is the original finite search on the same numerator and odd index. -/
  coefficients_eq : coefficients = coefficientSelections bounds cached cellData initialAccuracy
    modelFloor scalarFloor (coefficientTarget initial target) (coefficientTarget_positive initial positive) pairCount
  /-- The same original inverse, complete powers and common primitive at their actual retained stage. -/
  models : ScalarModels bounds cached
    (Precision.parameters bounds cached numerator pairCount coefficients.1.stage suppliedModels).1
    numerator pairCount
    (Precision.parameters bounds cached numerator pairCount coefficients.1.stage suppliedModels).2
  /-- The whole original coefficient/box Horner fold retained once after the common primitive. -/
  horner : Horner
  /-- The original stored Horner fold belongs to the same actual common coefficient and primitive box. -/
  horner_eq : horner = Box.denseHornerNormBounds models.common.coefficient cached.patch.box
  /-- The actual finite Taylor scale computed on this same primitive and retained Horner fold. -/
  scale : Fraction.Rational
  /-- The retained Taylor scale uses this original span, actual common model and retained Horner value. -/
  scale_eq : scale = taylorScale bounds models initial horner
  /-- The complete scalar-stage selection, retaining its original floor, finite fuel and actual allowance. -/
  taylor : Search.Selection scale coefficients.2.stage (target / 2)

end

namespace Precision

/-- Compute the original Horner and Taylor caches on supplied whole coefficient Selections and scalar models.

The original finite precision result retains both supplied inputs. Its
model stage and common primitive remain indexed by the same parameters;
no model, power, primitive or coefficient-stage factory is evaluated.
-/
def ofModels (cached : PrimitiveTarget bounds original count)
    (initial : Piece cellData leg.actual initialAccuracy) (modelFloor scalarFloor : Nat)
    (target : Fraction.Rational) (positive : 0 < target)
    (numerator : Pair.Polynomial.Coefficients) (pairCount : Nat)
    (suppliedModels : Option
      (Retained bounds cached initial modelFloor scalarFloor target positive numerator pairCount))
    (selections : Selections bounds cached initial modelFloor scalarFloor target positive pairCount)
    (models : let actual := parameters bounds cached numerator pairCount selections.val.1.stage suppliedModels
      ScalarModels bounds cached actual.1 numerator pairCount actual.2) :
    ScalarModels.Precision bounds cached initial modelFloor scalarFloor target positive
      numerator pairCount suppliedModels := by
  let selected := selections.val
  let horner := Box.denseHornerNormBounds models.common.coefficient cached.patch.box
  let scale := taylorScale bounds models initial horner
  let taylor := Search.Selection.build scale (taylorScale_nonnegative bounds models initial horner rfl)
    selected.2.stage (target / 2) (Fraction.Order.Field.div_pos_direct positive (by decide +kernel))
  exact ⟨selections.val, selections.property, models, horner, rfl, scale, rfl, taylor⟩

/-- The finite assembly retains both complete original input caches with their exact dependent indices. -/
theorem ofModels_caches (cached : PrimitiveTarget bounds original count)
    (initial : Piece cellData leg.actual initialAccuracy) (modelFloor scalarFloor : Nat)
    (target : Fraction.Rational) (positive : 0 < target)
    (numerator : Pair.Polynomial.Coefficients) (pairCount : Nat)
    (suppliedModels : Option
      (Retained bounds cached initial modelFloor scalarFloor target positive numerator pairCount))
    (selections : Selections bounds cached initial modelFloor scalarFloor target positive pairCount)
    (models : let actual := parameters bounds cached numerator pairCount selections.val.1.stage suppliedModels
      ScalarModels bounds cached actual.1 numerator pairCount actual.2) :
    let actual := ofModels bounds cached initial modelFloor scalarFloor target positive
      numerator pairCount suppliedModels selections models
    actual.coefficients = selections.val ∧ HEq actual.models models := by
  exact ⟨rfl, HEq.rfl⟩

end Precision

/-- Choose coefficient stages before one actual model cache, then pay its finite Taylor scale at a later scalar stage.

A supplied original model view is forwarded literally with its actual
index, inverse, powers and primitive. The default retains the complete old
factory sequence. No Point, source, scalar layer or numerical observation
is acquired by this finite selection procedure.
-/
def precision (cached : PrimitiveTarget bounds original count)
    (initial : Piece cellData leg.actual initialAccuracy) (modelFloor scalarFloor : Nat)
    (target : Fraction.Rational) (positive : 0 < target)
    (numerator : Pair.Polynomial.Coefficients := cellDifferential.numerator) (pairCount : optParam Nat 0)
    (suppliedModels : Option
      (Precision.Retained bounds cached initial modelFloor scalarFloor target positive numerator pairCount) := none)
    (retainedSelections : Option
      (Precision.Selections bounds cached initial modelFloor scalarFloor target positive pairCount) := none) :
    Precision bounds cached initial modelFloor scalarFloor target positive numerator pairCount suppliedModels := by
  let error := coefficientTarget initial target
  have errorPositive : 0 < error := coefficientTarget_positive initial positive
  let selections : Precision.Selections bounds cached initial modelFloor scalarFloor target positive pairCount :=
    match retainedSelections with
    | some retained => retained
    | none => ⟨coefficientSelections bounds cached cellData initialAccuracy
        modelFloor scalarFloor error errorPositive pairCount, rfl⟩
  let selected := selections.val
  let models := Precision.modelsAt bounds cached numerator pairCount selected.1.stage suppliedModels
  exact Precision.ofModels bounds cached initial modelFloor scalarFloor target positive
    numerator pairCount suppliedModels selections models

/-- Omitting the retained-model and odd-power inputs preserves the whole original finite precision construction. -/
theorem precision_default (cached : PrimitiveTarget bounds original count)
    (initial : Piece cellData leg.actual initialAccuracy) (modelFloor scalarFloor : Nat)
    (target : Fraction.Rational) (positive : 0 < target) :
    precision bounds cached initial modelFloor scalarFloor target positive =
      (let error := coefficientTarget initial target
       let errorPositive := coefficientTarget_positive initial positive
       let selected := coefficientSelections bounds cached cellData initialAccuracy
         modelFloor scalarFloor error errorPositive
       let models := scalarModels bounds cached selected.1.stage cellDifferential.numerator
       let horner := Box.denseHornerNormBounds models.common.coefficient cached.patch.box
       let scale := taylorScale bounds models initial horner
       let taylor := Search.Selection.build scale (taylorScale_nonnegative bounds models initial horner rfl)
         selected.2.stage (target / 2) (Fraction.Order.Field.div_pos_direct positive (by decide +kernel))
       ⟨selected, rfl, models, horner, rfl, scale, rfl, taylor⟩) := (rfl)

namespace Precision

variable {suppliedModels : Option
  (Retained bounds cached initial modelFloor scalarFloor target positive numerator pairCount)}

/-- Read the original model's actual retained stage or the exact default coefficient stage. -/
@[expose] def modelStage
    (value : Precision bounds cached initial modelFloor scalarFloor target positive
      numerator pairCount suppliedModels) :
    Nat := (parameters bounds cached numerator pairCount value.coefficients.1.stage suppliedModels).1

/-- The actual original model stage pays the same retained coefficient Selection floor. -/
theorem modelStage_ge
    (value : Precision bounds cached initial modelFloor scalarFloor target positive
      numerator pairCount suppliedModels) :
    value.coefficients.1.stage ≤ value.modelStage := by
  cases suppliedModels with
  | none => exact Nat.le_refl _
  | some retained =>
      exact (congrArg (fun pair => pair.1.stage) value.coefficients_eq).le.trans retained.stage_ge

/-- The original finite precision producer forwards the complete supplied inverse, powers and primitive view. -/
theorem precision_models (cached : PrimitiveTarget bounds original count)
    (initial : Piece cellData leg.actual initialAccuracy) (modelFloor scalarFloor : Nat)
    (target : Fraction.Rational) (positive : 0 < target)
    (numerator : Pair.Polynomial.Coefficients) (pairCount : Nat)
    (retained : Retained bounds cached initial modelFloor scalarFloor target positive numerator pairCount)
    (selections : Option (Selections bounds cached initial modelFloor scalarFloor target positive pairCount)) :
    (precision bounds cached initial modelFloor scalarFloor target positive numerator pairCount
      (some retained) selections).models = retained.models := (rfl)

/-- The original finite precision producer retains the complete supplied pair of coefficient Selections. -/
theorem precision_coefficients (cached : PrimitiveTarget bounds original count)
    (initial : Piece cellData leg.actual initialAccuracy) (modelFloor scalarFloor : Nat)
    (target : Fraction.Rational) (positive : 0 < target)
    (numerator : Pair.Polynomial.Coefficients) (pairCount : Nat)
    (supplied : Option (Retained bounds cached initial modelFloor scalarFloor target positive numerator pairCount))
    (selections : Selections bounds cached initial modelFloor scalarFloor target positive pairCount) :
    (precision bounds cached initial modelFloor scalarFloor target positive numerator pairCount
      supplied (some selections)).coefficients = selections.val := (rfl)

/-- Construct the ordered actual requests at the computed or a later scalar stage on this same original model.

Both model and scalar floors follow from the retained Selections and actual
supplied stage proof. The scaled numerator equation and pair identity
refer to this same original common primitive; no coefficient bound is a
caller premise.
-/
def requests (retained : Anchored bounds original count)
    {suppliedModels : Option
      (Retained bounds retained.target initial modelFloor scalarFloor target positive numerator pairCount)}
    (value : Precision bounds retained.target initial modelFloor scalarFloor target positive
      numerator pairCount suppliedModels)
    (prepared : CurveSource bounds retained.target)
    (stage : {later : Nat // value.taylor.stage ≤ later} := ⟨value.taylor.stage, Nat.le_refl _⟩)
    (span_eq : initial.span.lower = first ∧ initial.span.upper = last) (proper : first < last)
    (layer : Layer initial stage.val)
    (spans : layer.pieces.map (fun piece => piece.span) = Interval.Bisection.parts stage.val initial.span)
    (pairs : cellDifferential.denominatorPairs = pairCount)
    (scale : ∀ location, numerator.eval location = cellDifferential.scale * cellDifferential.numerator.eval location) :
    LayerRequests bounds retained prepared value.models layer (coefficientTarget initial target) := by
  have errorPositive : 0 < coefficientTarget initial target := coefficientTarget_positive initial positive
  have modelStage := congrArg (fun pair => pair.1.stage) value.coefficients_eq
  have scalarStage := congrArg (fun pair => pair.2.stage) value.coefficients_eq
  exact layerRequests bounds retained prepared value.models initial span_eq proper layer spans pairs scale
    modelFloor scalarFloor (coefficientTarget initial target) errorPositive
    (modelStage.symm.le.trans value.modelStage_ge)
    (scalarStage.symm.le.trans (value.taylor.lower.trans stage.property))

/-- The actual paid scalar layer approximates its same primitive boundary at every requested target.

The original finite telescope consumes the stored request bank. The same
weighted coefficient allowance and later Taylor Selection pay the bound;
no final sample inequality or successful sheet comparison is assumed.
-/
theorem accurate (retained : Anchored bounds original count)
    {suppliedModels : Option
      (Retained bounds retained.target initial modelFloor scalarFloor target positive numerator pairCount)}
    (value : Precision bounds retained.target initial modelFloor scalarFloor target positive
      numerator pairCount suppliedModels)
    {prepared : CurveSource bounds retained.target}
    (stage : {later : Nat // value.taylor.stage ≤ later} := ⟨value.taylor.stage, Nat.le_refl _⟩)
    (span_eq : initial.span.lower = first ∧ initial.span.upper = last)
    (layer : Layer initial stage.val)
    (spans : layer.pieces.map (fun piece => piece.span) = Interval.Bisection.parts stage.val initial.span)
    (requests : LayerRequests bounds retained prepared value.models layer (coefficientTarget initial target)) :
    Norm.Basic.normSq (value.models.common.primitive.value.eval
        (coordinate site parameter 2 quarter (by decide +kernel) last) -
      value.models.common.primitive.value.eval (coordinate site parameter 2 quarter (by decide +kernel) first) -
      layer.model.integralSample) < target := by
  have halfPositive : 0 < target / 2 := Fraction.Order.Field.div_pos_direct positive (by decide +kernel)
  have weightNonnegative : 0 ≤ 2 * initial.span.width ^ 2 :=
    Arithmetic.mul_nonneg_direct (by decide +kernel)
      (Arithmetic.sq_nonneg_direct _)
  have errorPositive : 0 < coefficientTarget initial target := coefficientTarget_positive initial positive
  have bound := scalarLayer_error_le bounds retained.target initial span_eq layer spans value.models
    value.horner value.horner_eq ⟨coefficientTarget initial target, requests.residual_le bounds errorPositive⟩
  have gapEqual := cellData.gapNorm.eq
  simp only [Norm.Basic.normSq_eq_canonical] at gapEqual bound ⊢
  have sameTaylor :
      4 * (value.models.common.primitive.remainderBound * ((25 / 4) * normSq (halfGap site parameter)) ^ 2 +
        value.horner.value * ((25 / 4) * normSq (halfGap site parameter))) * initial.span.width ^ 2 *
          quarterRadius (initial.span.width ^ 2) stage.val =
        quarterRadius value.scale stage.val := by
    have transported := congrArg (fun amount : Fraction.Rational =>
      quarterRadius amount stage.val) value.scale_eq
    apply Eq.trans ?_ transported.symm
    unfold taylorScale
    rewrite [← gapEqual]
    simp only [quarterRadius_eq_mul_pow]
    ring1
  rewrite [sameTaylor] at bound
  have errorPaid : 2 * coefficientTarget initial target * initial.span.width ^ 2 ≤ target / 2 := by
    calc
      _ = (2 * initial.span.width ^ 2) * coefficientTarget initial target := by ring1
      _ ≤ target / 2 := Budget.Weighted.mul_allowance_le halfPositive.le weightNonnegative
  have taylorPaid := value.taylor.later_accurate stage.property
  have total : quarterRadius value.scale stage.val +
      2 * coefficientTarget initial target * initial.span.width ^ 2 < target := by
    calc
      _ ≤ quarterRadius value.scale stage.val + target / 2 :=
        Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) errorPaid
      _ < target / 2 + target / 2 := Arithmetic.add_lt_add_right_direct taylorPaid (target / 2)
      _ = target := Fraction.half_add_half target
  exact bound.trans_lt total

end Precision

end ScalarModels

end ScalarModels

end CellScopes

/-- The original ordered interior Reading occurrences paired with their actual same-parent primitive Points.

The existing dependent product preserves every bounded time occurrence and
its original Reading index. Each entry contains the same original primitive
parent and its actual internally computed continuation/comparison caches.
-/
@[expose] def CurvePoints (cached : PrimitiveTarget bounds original count) (times : List Fraction.Rational)
    (inside : Inside times) (readings : Readings leg.actual times inside)
    (interior : ∀ index : Fin times.length,
      first < times[index.val]'index.isLt ∧ times[index.val]'index.isLt < last) : Type 1 :=
  DependentProduct times (fun index => CurvePoint bounds cached (times[index.val]'index.isLt)
    (Readings.get readings index) (interior index))

/-- Materialize the actual interior links once, sharing the same retained source outside the entry producer.

Only the original supplied Reading bank is read. Its original cofactor and
lift queries are not repeated, and the exact prepared source view is captured
once by the producer of all ordered dependent entries.
-/
@[expose] def curvePoints (cached : PrimitiveTarget bounds original count) (times : List Fraction.Rational)
    (inside : Inside times) (readings : Readings leg.actual times inside)
    (interior : ∀ index : Fin times.length,
      first < times[index.val]'index.isLt ∧ times[index.val]'index.isLt < last) :
    CurvePoints bounds cached times inside readings interior :=
  let prepared : CurveSource bounds cached := curveSource bounds cached
  DependentProduct.ofFn times (fun index => curvePointFromSource bounds cached prepared (times[index.val]'index.isLt)
    (Readings.get readings index) (interior index))

namespace CurvePoints

/-- Read one complete retained interior cache at its original bounded occurrence without invoking its producer. -/
@[expose] def get {cached : PrimitiveTarget bounds original count} {times : List Fraction.Rational}
    {inside : Inside times} {readings : Readings leg.actual times inside}
    {interior : ∀ index : Fin times.length,
      first < times[index.val]'index.isLt ∧ times[index.val]'index.isLt < last}
    (values : CurvePoints bounds cached times inside readings interior) (index : Fin times.length) :
    CurvePoint bounds cached (times[index.val]'index.isLt) (Readings.get readings index) (interior index) :=
  DependentProduct.get times values index

end CurvePoints

/-- An actual bank entry is the complete original cache-aware result on that same stored source and original Reading. -/
theorem curvePoints_get (cached : PrimitiveTarget bounds original count) (times : List Fraction.Rational)
    (inside : Inside times) (readings : Readings leg.actual times inside)
    (interior : ∀ index : Fin times.length,
      first < times[index.val]'index.isLt ∧ times[index.val]'index.isLt < last) (index : Fin times.length) :
    CurvePoints.get bounds (curvePoints bounds cached times inside readings interior) index =
      curvePointFromSource bounds cached (curveSource bounds cached) (times[index.val]'index.isLt)
        (Readings.get readings index) (interior index) := by
  unfold curvePoints CurvePoints.get
  exact DependentProduct.get_ofFn times _ index

section Parents

open Purelib.Curves.Legendre.Periods
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches.PreparedClearPathModels (ParentCache)

variable {differential : Differential 1} {sheet : Fin 2}

/-- The original cached parents lie in this same actual primitive patch by their original spatial-route containment.

The exact ParentCache and original occurrence membership transport the
retained route hull. Both endpoint domains follow from the paid move's
intrinsic cap, without successful overlap evidence or domain enlargement.
-/
theorem parent_endpoints_inside (cached : PrimitiveTarget bounds original count)
    (frame : Paths.Frame parameter) (covered : Covered geometry source)
    (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet)
    (parent : Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore.CenteredEdge (Fibre.frameCurve frame)
      differential)
    (member : parent ∈ cache.parents) :
    cached.patch.box.Contains (parent.edge.point 0) ∧ cached.patch.box.Contains (parent.edge.point 1) :=
  PreparedPathParentContainment.ParentCache.endpoints_inBox cache cached.spatial_path_inside parent member

/-- Every original parent-prefix vertex obeys the retained intrinsic Leg/Horner movement bound.

The original complete spatial cover derives its route containment. Parent
provenance identifies its exact source owner and literal original prefix;
this mathematical readback does not acquire a numerical parent or path.
-/
theorem parent_prefix_movement (frame : Paths.Frame parameter) (covered : Covered geometry source)
    (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet)
    (index : Fin cache.parents.length) (point : Canonical)
    (member : point ∈ OwnerPath.vertices
      (cache.ownerPrefixFromTrace geometry.route.within covered.block_eq covered.block.traced.trace.get rfl index)) :
    Norm.Basic.normSq ((Paths.polynomial parameter).eval point -
      (Paths.polynomial parameter).eval (coordinate site parameter 2 quarter (by decide +kernel) first)) ≤
      leg.traceMovement coarse.bounds * (first - last) ^ 2 := by
  have whole := cache.ownerPrefixFromTrace_member geometry.route.within covered.block_eq
    covered.block.traced.trace.get rfl index point member
  exact covered.trace_movement leg coarse point whole

/-- The same retained move payment bounds every original prefix vertex in the actual shared reference units. -/
private theorem parent_prefix_paid (cached : PrimitiveTarget bounds original count)
    {sourcePoint : SourcePoint bounds cached} (value : Reference bounds cached sourcePoint)
    (frame : Paths.Frame parameter) (covered : Covered geometry source)
    (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet)
    (index : Fin cache.parents.length) (vertex : Canonical)
    (member : vertex ∈ OwnerPath.vertices
      (cache.ownerPrefixFromTrace geometry.route.within covered.block_eq covered.block.traced.trace.get rfl index)) :
    Norm.Basic.normSq ((Paths.polynomial parameter).eval
        (coordinate site parameter 2 quarter (by decide +kernel) first) -
      (Paths.polynomial parameter).eval vertex) ≤ value.sourceReading.norm ^ 2 / 1024 := by
  have rootLower : Radial.Clearance.rootFloor site parameter ≤ value.sourceReading.norm := by
    rewrite [value.sourceReading.norm_eq, value.sourceReading.value_eq]
    have retained := Radial.Clearance.rootFloor_le_sample site parameter (Waist.direction quarter first)
      leg.regular leg.actual.data.bound (Parallel.source_inside leg.regular) source value.sourceReading.index
    rewrite [Norm.Basic.normSq_eq_canonical] at retained
    exact retained
  have movementPaid := (leg.source.residualTimeRequest_pays_lt
    (OwnerBudget.accuracy leg budget.floor (some bounds.timeRequest)).val
    (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)
    (first - last) paid).le.trans budget.tolerance_le_root
  have retained := parent_prefix_movement (leg := leg) (coarse := coarse) frame covered cache index vertex member
  have reverse : Norm.Basic.normSq ((Paths.polynomial parameter).eval
        (coordinate site parameter 2 quarter (by decide +kernel) first) - (Paths.polynomial parameter).eval vertex) =
      Norm.Basic.normSq ((Paths.polynomial parameter).eval vertex - (Paths.polynomial parameter).eval
        (coordinate site parameter 2 quarter (by decide +kernel) first)) := by
    rewrite [show (Paths.polynomial parameter).eval (coordinate site parameter 2 quarter (by decide +kernel) first) -
      (Paths.polynomial parameter).eval vertex = -((Paths.polynomial parameter).eval vertex -
        (Paths.polynomial parameter).eval (coordinate site parameter 2 quarter (by decide +kernel) first)) by ring1,
      Norm.Basic.normSq_neg]
    rfl
  rewrite [reverse]
  exact (retained.trans movementPaid).trans (Fraction.Order.Field.divide_mono
    (Arithmetic.pow_le_pow_direct
      (Radial.Clearance.rootFloor_positive site parameter leg.regular).le rootLower 2) (by decide +kernel))

section

attribute [local irreducible] Paths.polynomial OwnerBudget.accuracy OwnerBudget.request
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval Fraction.mul Fraction.add Fraction.div

/-- One actual parent's common Point, original raw comparison and original signed name relation.

The bounded original parent occurrence remains the source owner and exact
coordinate. This structure retains existing Point and comparison objects,
not a new owner or comparison family.
-/
structure ParentPoint (cached : PrimitiveTarget bounds original count) (frame : Paths.Frame parameter)
    (covered : Covered geometry source)
    (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet)
    (index : Fin cache.parents.length) : Type where
  /-- The common neighborhood Point at this bounded parent's starting coordinate. -/
  sample : ContinuedNeighborhood.Point cached.patch
    ((cache.parents[index.val]'index.isLt).edge.segment.pointAt
      (cache.parents[index.val]'index.isLt).edge.left.parameter)
  /-- The raw approximation equivalence between the parent edge's owner and the common Point owner. -/
  raw : Gaussian.Equivalence.Equivalent
    (ownerApproximation (cache.parents[index.val]'index.isLt).edge.owner)
    (ownerApproximation sample.owner)
  /-- The signed named root equivalence between the parent edge's owner and the common Point certificate. -/
  equivalent : NamedEquivalent
    ((cache.parents[index.val]'index.isLt).edge.owner.certificate
      (cache.parents[index.val]'index.isLt).edge.owner.parameterNonzero).value.name
    sample.certificate.value.name

end

/-- Construct the actual parent's signed common Point from the retained reference and intrinsic original provenance.

The supplied original cover derives the domain and movement payment. Its
prefix and trace are used only in proofs; no prefix bank is materialized or
retained solely for sign. The actual Point and raw/name results are retained.
-/
def parentPoint (cached : PrimitiveTarget bounds original count) {sourcePoint : SourcePoint bounds cached}
    (value : Reference bounds cached sourcePoint) (frame : Paths.Frame parameter) (covered : Covered geometry source)
    (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet)
    (index : Fin cache.parents.length) : ParentPoint bounds cached frame covered cache index := by
  let parent := cache.parents[index.val]'index.isLt
  have endpoints := parent_endpoints_inside bounds cached frame covered cache parent
    (_root_.List.getElem_mem index.isLt)
  have inside : cached.patch.box.Contains (parent.edge.segment.pointAt parent.edge.left.parameter) := by
    have first := endpoints.1
    rewrite [parent.edge.point_zero] at first
    exact first
  let sample := ContinuedNeighborhood.Point.acquire cached.patch
    (parent.edge.segment.pointAt parent.edge.left.parameter) inside
  let initialPath := cache.ownerPrefixFromTrace geometry.route.within covered.block_eq
    covered.block.traced.trace.get rfl index
  have movement : ∀ vertex ∈ initialPath.vertices,
      normSq ((Paths.polynomial parameter).eval (coordinate site parameter 2 quarter (by decide +kernel) first) -
        (Paths.polynomial parameter).eval vertex) ≤ value.sourceReading.norm ^ 2 / 1024 := by
    intro vertex member
    have retained := parent_prefix_paid bounds cached value frame covered cache index vertex member
    rewrite [Norm.Basic.normSq_eq_canonical] at retained
    exact retained
  let raw := Reference.pathEquivalent bounds value (target := parent.edge.owner) initialPath movement sample
  let related := SquareRootTrackEquivalence.rootEquivalent_of_approximationEquivalent
    parent.edge.owner.parameterNonzero parent.edge.owner.track sample.owner.track raw
  exact ⟨sample, raw, related⟩

/-- The once-retained original Reference and whole original bounded Point bank with exact factory equations.

Only actual comparison/Point results are retained. Prefix and trace
provenance belong to the sign proofs and are not additional runtime banks.
-/
@[expose] def ParentPoints (cached : PrimitiveTarget bounds original count) (sourcePoint : SourcePoint bounds cached)
    (frame : Paths.Frame parameter) (covered : Covered geometry source)
    (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet) : Type :=
  Σ retained : {actual : Reference bounds cached sourcePoint // actual = reference bounds cached sourcePoint},
    {points : DependentProduct cache.parents (fun index => ParentPoint bounds cached frame covered cache index) //
      points = DependentProduct.ofFn cache.parents
        (fun index => parentPoint bounds cached retained.val frame covered cache index)}

/-- Build one actual signed parent-Point bank with its shared reference outside the entry producer.

The same original cached patch, source Point, cover, actual parent list and
bounded occurrences are consumed. A supplied whole Reference is reused;
the default retains the entire original factory result. No source
preparation or prefix bank is repeated to manufacture annotations.
-/
def parentPoints (cached : PrimitiveTarget bounds original count) (sourcePoint : SourcePoint bounds cached)
    (frame : Paths.Frame parameter) (covered : Covered geometry source)
    (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet)
    (retained : {actual : Reference bounds cached sourcePoint //
      actual = reference bounds cached sourcePoint} := ⟨reference bounds cached sourcePoint, rfl⟩) :
    ParentPoints bounds cached sourcePoint frame covered cache :=
  let points := DependentProduct.ofFn cache.parents
    (fun index => parentPoint bounds cached retained.val frame covered cache index)
  ⟨retained, ⟨points, rfl⟩⟩

/-- The complete original parent-Point constructor consumes the same supplied Reference and exact ordered Point bank.

The default argument is the entire original reference factory result. Its
specialization therefore preserves the whole former constructor value,
while a supplied retained reference is passed literally to each original
Point producer, outside the finite entry traversal.
-/
theorem parentPoints_eq (cached : PrimitiveTarget bounds original count) (sourcePoint : SourcePoint bounds cached)
    (frame : Paths.Frame parameter) (covered : Covered geometry source)
    (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet)
    (retained : {actual : Reference bounds cached sourcePoint //
      actual = reference bounds cached sourcePoint} := ⟨reference bounds cached sourcePoint, rfl⟩) :
    parentPoints bounds cached sourcePoint frame covered cache retained =
      ⟨retained, ⟨DependentProduct.ofFn cache.parents
        (fun index => parentPoint bounds cached retained.val frame covered cache index), rfl⟩⟩ := (rfl)

namespace ParentPoints

variable {frame : Paths.Frame parameter} {covered : Covered geometry source}
  {cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet}

/-- Read the identical retained whole shared Reference. -/
@[expose] def reference (bank : ParentPoints bounds cached sourcePoint frame covered cache) :
    Reference bounds cached sourcePoint := bank.1.val

/-- The shared Reference is the whole original reference factory on these same actual inputs. -/
theorem reference_eq (bank : ParentPoints bounds cached sourcePoint frame covered cache) :
    bank.reference = PrimitiveTarget.reference bounds cached sourcePoint := bank.1.property

/-- Read the original stored bounded Point/raw/name bank without traversing a prefix or acquiring a root. -/
@[expose] def points (bank : ParentPoints bounds cached sourcePoint frame covered cache) :
    DependentProduct cache.parents (fun index => ParentPoint bounds cached frame covered cache index) := bank.2.val

/-- The entire stored Point bank is the original producer on the same shared reference and actual parent occurrences. -/
theorem points_eq (bank : ParentPoints bounds cached sourcePoint frame covered cache) :
    bank.points = DependentProduct.ofFn cache.parents
      (fun index => parentPoint bounds cached bank.reference frame covered cache index) := bank.2.property

/-- Every bounded lookup returns the complete original cache-aware Point/raw/name result. -/
theorem points_get (bank : ParentPoints bounds cached sourcePoint frame covered cache)
    (index : Fin cache.parents.length) :
    DependentProduct.get cache.parents bank.points index =
      parentPoint bounds cached bank.reference frame covered cache index := by
  rewrite [bank.points_eq]
  exact DependentProduct.get_ofFn cache.parents _ index

section SourceParents

open Purelib.Curves.Legendre.Periods
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Integration.InverseModel.InverseModelEdgeTransition (EdgeTransition)

/-- Construct one original source/common model edge from this same bounded retained parent Point.

The original parent occurrence, stored Point and signed name comparison are
read directly. Its actual cover and intrinsic route containment derive both
common endpoint domains. The original prepared-source operation consumes
its own stored firstSample and model; no Point, reference, source request
or owner prefix is acquired by this construction.
-/
def sourceEdge (bank : ParentPoints bounds cached sourcePoint frame covered cache)
    (index : Fin cache.parents.length)
    {localCount localFloor : Nat}
    {patch : PreparedPatch (cache.parents[index.val]'index.isLt)}
    {localInside : (patch.neighborhood localCount).box.Contains
      ((cache.parents[index.val]'index.isLt).edge.point 1)}
    {baseStart baseFinish : LiftedPoint 2} {path : LiftedPath 2 baseStart baseFinish} {stage : Nat}
    {targets : CellEndpoints.Targets path stage}
    (prepared : Jets.Source.Cell.PreparedParent (frame := frame) (basis := differential)
      patch localCount localFloor localInside targets)
    {commonFloor : Nat} {commonTarget : Fraction.Rational} {commonCache : Jets.Source.Cache cached.patch}
    (requested : Jets.Source.Request commonCache commonFloor commonTarget) :
    {edge : EdgeTransition ((patch.neighborhood localCount).base.refine
        prepared.preparation.attached.source.selection.stage)
      (cached.patch.base.refine requested.selection.stage)
      (Jets.Source.Cell.PreparedParent.startPoint (cache.parents[index.val]'index.isLt)).coordinate
      (Jets.Source.Cell.PreparedParent.finishPoint (cache.parents[index.val]'index.isLt)).coordinate //
      edge.sample.alignment.flip = false} := by
  let parent := cache.parents[index.val]'index.isLt
  let retained := DependentProduct.get cache.parents bank.points index
  have endpoints := parent_endpoints_inside bounds cached frame covered cache parent
    (_root_.List.getElem_mem index.isLt)
  have firstInside : cached.patch.box.Contains (Jets.Source.Cell.PreparedParent.startPoint parent).coordinate := by
    have selected := endpoints.1
    rewrite [parent.edge.point_zero] at selected
    exact selected
  have lastInside : cached.patch.box.Contains (Jets.Source.Cell.PreparedParent.finishPoint parent).coordinate := by
    have selected := endpoints.2
    rewrite [parent.edge.point_one] at selected
    exact selected
  exact Jets.Source.Cell.PreparedParent.commonEdge prepared requested
    retained.sample retained.equivalent firstInside lastInside

end SourceParents

end ParentPoints

section IntegralComparison

open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (RequestedParents PrimitiveSumRequest)
open Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples (differentialNumerator)
open Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive (PrimitiveModel)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)

variable {localCount : Nat} {target : Fraction.Rational}

/-- Compute each original spatial parent's retained pair budget and finite selection from intrinsic common domains.

The same actual cover and parent cache derive all endpoint containments.
The supplied ordered request bank fixes the original local neighborhoods;
no caller successful overlap, signed relation or precision bound is needed.
-/
def parentPairSelections (cached : PrimitiveTarget bounds original count) (frame : Paths.Frame parameter)
    (covered : Covered geometry source)
    (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet)
    (requests : RequestedParents localCount target cache.parents)
    (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    RequestedParents.PairSelections requests cached.patch tolerance :=
  requests.pairSelections cached.patch tolerance positive (fun index => by
    have endpoints := parent_endpoints_inside bounds cached frame covered cache
      (cache.parents[index.val]'index.isLt) (_root_.List.getElem_mem index.isLt)
    have first := endpoints.1
    rewrite [(cache.parents[index.val]'index.isLt).edge.point_zero] at first
    exact ⟨first, endpoints.2⟩)

/-- The actual refined parent bank's sum meets its common primitive boundary at the chosen aggregate mismatch target.

All original endpoint domains, strict parent order, source ownership and
signed relations come from the same retained geometric and Point banks.
The original connected parent chain performs cancellation. This compares
primitive increments; it does not discard the separate integration error.
-/
theorem parent_boundary_mismatch_lt (cached : PrimitiveTarget bounds original count)
    {sourcePoint : SourcePoint bounds cached} (frame : Paths.Frame parameter) (covered : Covered geometry source)
    (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet)
    (points : ParentPoints bounds cached sourcePoint frame covered cache)
    (requests : RequestedParents localCount target cache.parents) (positive : 0 < target)
    (mismatchTarget : Fraction.Rational) (mismatchPositive : 0 < mismatchTarget)
    (selections : RequestedParents.PairSelections requests cached.patch
      (Budget.Aggregate.perTerm mismatchTarget cache.parents.length))
    {modelIndex : Nat} (model : PrimitiveModel cached.patch modelIndex (differentialNumerator differential))
    (later : selections.stage ≤ modelIndex)
    (floor : {minimum : Nat // selections.stage ≤ minimum} := ⟨selections.stage, Nat.le_refl _⟩) :
    normSq (gaussianSum (requests.refine positive cache.proper floor.val).increments -
      (model.primitive.value.eval (coordinate site parameter 2 quarter (by decide +kernel) last) -
        model.primitive.value.eval (coordinate site parameter 2 quarter (by decide +kernel) first))) <
      mismatchTarget := by
  obtain ⟨chain⟩ := cache.chain
  have bound := selections.refined_boundary_le positive cache.proper
    (fun index => (DependentProduct.get cache.parents (ParentPoints.points bounds points) index).sample)
    (fun index => (DependentProduct.get cache.parents (ParentPoints.points bounds points) index).equivalent)
    model later chain.toDirectPathChain floor
  have paid := Budget.Aggregate.count_mul_perTerm_lt mismatchPositive cache.parents.length
  have units : (cache.parents.length : Fraction.Rational) ^ 2 *
      Budget.Aggregate.perTerm mismatchTarget cache.parents.length =
      (cache.parents.length : Fraction.Rational) * ((cache.parents.length : Fraction.Rational) *
        Budget.Aggregate.perTerm mismatchTarget cache.parents.length) := by ring1
  exact bound.trans_lt (units.trans_lt paid)

namespace ParentIntegralRequest

/-- The actual ordered pair-selection cache with its complete original factory identity.

This exact subtype view retains the supplied original PairSelections bank.
Its whole procedure equality connects the model floor and parent request
without executing either selection procedure again.
-/
@[expose] def Selections (cached : PrimitiveTarget bounds original count) (frame : Paths.Frame parameter)
    (covered : Covered geometry source)
    (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet)
    (requests : RequestedParents localCount (Budget.Aggregate.perTerm target cache.parents.length)
      cache.parents) (mismatchTarget : Fraction.Rational) (mismatchPositive : 0 < mismatchTarget) : Type :=
  {actual : RequestedParents.PairSelections requests cached.patch
      (Budget.Aggregate.perTerm mismatchTarget cache.parents.length) //
    actual = parentPairSelections bounds cached frame covered cache requests
      (Budget.Aggregate.perTerm mismatchTarget cache.parents.length)
      (Budget.Aggregate.perTerm_positive mismatchPositive cache.parents.length)}

/-- One actual original common model with its complete factory equation and computed all-parent stage payment.

The existing dependent pair and subtype retain the actual model index and
whole supplied PrimitiveModel. The paid floor comes from this same original
ordered parent's computed pair selections; it is not a comparison or domain
success premise and creates no replacement request or root owner.
-/
@[expose] def Model (cached : PrimitiveTarget bounds original count) (frame : Paths.Frame parameter)
    (covered : Covered geometry source)
    (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet)
    (requests : RequestedParents localCount (Budget.Aggregate.perTerm target cache.parents.length)
      cache.parents) (mismatchTarget : Fraction.Rational) (mismatchPositive : 0 < mismatchTarget) : Type :=
  Σ index : Nat,
    {actual : PrimitiveModel cached.patch index (differentialNumerator differential) //
      actual = PrimitiveModel.ofIndex cached.patch index (differentialNumerator differential) ∧
      (parentPairSelections bounds cached frame covered cache requests
        (Budget.Aggregate.perTerm mismatchTarget cache.parents.length)
        (Budget.Aggregate.perTerm_positive mismatchPositive cache.parents.length)).stage ≤ index}

/-- Select the actual supplied model index, or the same retained bank's original common stage.

The explicit natural result keeps the original request's dependent floor
small. The supplied-model branch reads only its stored index; the default
alone traverses the actual retained selection bank's finite maximum.
-/
@[expose] def floor (cached : PrimitiveTarget bounds original count) (frame : Paths.Frame parameter)
    (covered : Covered geometry source)
    (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet)
    (requests : RequestedParents localCount (Budget.Aggregate.perTerm target cache.parents.length)
      cache.parents) (mismatchTarget : Fraction.Rational) (mismatchPositive : 0 < mismatchTarget)
    (selections : Selections bounds cached frame covered cache requests mismatchTarget mismatchPositive)
    (model : Option (Model bounds cached frame covered cache requests mismatchTarget mismatchPositive)) : Nat :=
  match model with
  | none => selections.val.stage
  | some retained => retained.1

section

variable (cached : PrimitiveTarget bounds original count) (frame : Paths.Frame parameter)
  (covered : Covered geometry source)
  (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet)
  (requests : RequestedParents localCount (Budget.Aggregate.perTerm target cache.parents.length) cache.parents)
  (positive : 0 < target) (mismatchTarget : Fraction.Rational) (mismatchPositive : 0 < mismatchTarget)
  (retainedModel : Option (Model bounds cached frame covered cache requests mismatchTarget mismatchPositive))

attribute [local irreducible] Paths.polynomial OwnerBudget.accuracy OwnerBudget.request
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval Fraction.mul Fraction.add Fraction.div

/-- Defining factory equalities and accuracy laws for one parent integral request cache. -/
structure Laws
    (selections : Selections bounds cached frame covered cache requests mismatchTarget mismatchPositive)
    (index : Nat)
    (refined : RequestedParents localCount (Budget.Aggregate.perTerm target cache.parents.length) cache.parents)
    (model : PrimitiveModel cached.patch index (differentialNumerator differential))
    (boundary : Canonical)
    (request : PrimitiveSumRequest cache.parents localCount target) : Prop where
  /-- The stored model stage matches the computed or supplied floor selection. -/
  index_eq : index = floor bounds cached frame covered cache requests mismatchTarget mismatchPositive
    selections retainedModel
  /-- The refined parent requests match the original refinement factory at the stored stage. -/
  refined_eq : refined = requests.refine (Budget.Aggregate.perTerm_positive positive cache.parents.length)
    cache.proper index
  /-- The stored common primitive model matches the original indexed factory at the stored stage. -/
  model_eq : model = PrimitiveModel.ofIndex cached.patch index (differentialNumerator differential)
  /-- The retained boundary equals the difference of the common primitive at the two chart endpoints. -/
  boundary_eq : boundary =
    model.primitive.value.eval (coordinate site parameter 2 quarter (by decide +kernel) last) -
      model.primitive.value.eval (coordinate site parameter 2 quarter (by decide +kernel) first)
  /-- The aggregate request matches the original sum-request factory on the refined parent bank. -/
  request_eq : request = PrimitiveSumRequest.ofRequests cache.parents target positive refined
  /-- The stored original primitive sum meets its separately paid common-boundary mismatch target. -/
  mismatch : normSq (request.primitiveSum - boundary) < mismatchTarget
  /-- The actual retained child-block integral meets the sum of its original and common-boundary allowances. -/
  accurate : normSq (boundary - request.integralSample) < 2 * (mismatchTarget + target)

end

end ParentIntegralRequest

section

attribute [local irreducible] Paths.polynomial OwnerBudget.accuracy OwnerBudget.request
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval Fraction.mul Fraction.add Fraction.div

/-- The actual all-parent finite selections, common model, boundary value and paid original aggregate request.

This structure retains the original ordered bank refined to its computed
common floor, or a supplied later paid model, and its once-evaluated
boundary. Both mismatch and integration allowances remain explicit and
separate, with the full original request factory retained by equality.
-/
structure ParentIntegralRequest (cached : PrimitiveTarget bounds original count) (frame : Paths.Frame parameter)
    (covered : Covered geometry source)
    (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet)
    (requests : RequestedParents localCount (Budget.Aggregate.perTerm target cache.parents.length)
      cache.parents) (positive : 0 < target) (mismatchTarget : Fraction.Rational)
    (mismatchPositive : 0 < mismatchTarget)
    (retainedModel : Option (ParentIntegralRequest.Model bounds cached frame covered cache requests
      mismatchTarget mismatchPositive) := none) : Type 2 where
  /-- The actual ordered pair-selection cache with its complete original factory identity. -/
  selections : ParentIntegralRequest.Selections bounds cached frame covered cache requests
    mismatchTarget mismatchPositive
  /-- The actual common-model stage stored in the original parent request. -/
  index : Nat
  /-- The original ordered parent requests refined to the common model stage. -/
  refined : RequestedParents localCount (Budget.Aggregate.perTerm target cache.parents.length) cache.parents
  /-- The whole actual common primitive model stored before evaluating its boundary. -/
  model : PrimitiveModel cached.patch index (differentialNumerator differential)
  /-- The exact once-computed boundary of the retained common primitive. -/
  boundary : Canonical
  /-- The complete original aggregate request and its actual child-block integral cache. -/
  request : PrimitiveSumRequest cache.parents localCount target
  /-- Defining factory equalities and accuracy laws for the retained parent request caches. -/
  laws : ParentIntegralRequest.Laws bounds cached frame covered cache requests positive
    mismatchTarget mismatchPositive retainedModel selections index refined model boundary request

end

namespace ParentIntegralRequest

section

variable {bounds} {cached : PrimitiveTarget bounds original count} {frame : Paths.Frame parameter}
  {covered : Covered geometry source}
  {cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet}
  {requests : RequestedParents localCount (Budget.Aggregate.perTerm target cache.parents.length) cache.parents}
  {positive : 0 < target} {mismatchTarget : Fraction.Rational} {mismatchPositive : 0 < mismatchTarget}
  {retainedModel : Option (Model bounds cached frame covered cache requests mismatchTarget mismatchPositive)}
  (actual : ParentIntegralRequest bounds cached frame covered cache requests positive
    mismatchTarget mismatchPositive retainedModel)

/-- The stored model stage matches the computed or supplied floor selection. -/
theorem index_eq : actual.index = floor bounds cached frame covered cache requests
    mismatchTarget mismatchPositive actual.selections retainedModel :=
  actual.laws.index_eq

/-- The refined parent requests match the original refinement factory at the stored stage. -/
theorem refined_eq : actual.refined = requests.refine (Budget.Aggregate.perTerm_positive positive cache.parents.length)
    cache.proper actual.index :=
  actual.laws.refined_eq

/-- The stored common primitive model matches the original indexed factory at the stored stage. -/
theorem model_eq :
    actual.model = PrimitiveModel.ofIndex cached.patch actual.index (differentialNumerator differential) :=
  actual.laws.model_eq

/-- The retained boundary equals the difference of the common primitive at the two chart endpoints. -/
theorem boundary_eq : actual.boundary =
    actual.model.primitive.value.eval (coordinate site parameter 2 quarter (by decide +kernel) last) -
      actual.model.primitive.value.eval (coordinate site parameter 2 quarter (by decide +kernel) first) :=
  actual.laws.boundary_eq

/-- The aggregate request matches the original sum-request factory on the refined parent bank. -/
theorem request_eq : actual.request = PrimitiveSumRequest.ofRequests cache.parents target positive actual.refined :=
  actual.laws.request_eq

/-- The stored original primitive sum meets its separately paid common-boundary mismatch target. -/
theorem mismatch : normSq (actual.request.primitiveSum - actual.boundary) < mismatchTarget := actual.laws.mismatch

/-- The actual retained child-block integral meets the sum of its original and common-boundary allowances. -/
theorem accurate : normSq (actual.boundary - actual.request.integralSample) < 2 * (mismatchTarget + target) :=
  actual.laws.accurate

end

end ParentIntegralRequest

/-- Compare the common boundary with the actual retained spatial parents and original integral caches.

One supplied or once-computed original pair/Selection bank fixes the common
floor. A supplied actual aggregate refines once and retains its adequate scalar caches; the
default uses the original bank/assembler. One common primitive and boundary
are built or retained outside entries. A supplied common model retains its
actual index and computed floor payment. The actual aggregate's PAID target remains
explicit, so the squared error is twice the sum of both allowances.
-/
def parentIntegralRequest (cached : PrimitiveTarget bounds original count)
    {sourcePoint : SourcePoint bounds cached} (frame : Paths.Frame parameter) (covered : Covered geometry source)
    (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet)
    (points : ParentPoints bounds cached sourcePoint frame covered cache)
    (requests : RequestedParents localCount (Budget.Aggregate.perTerm target cache.parents.length)
      cache.parents) (positive : 0 < target) (mismatchTarget : Fraction.Rational)
    (mismatchPositive : 0 < mismatchTarget)
    (retained : Option {actual : PrimitiveSumRequest cache.parents localCount target //
      actual.requestsAtTarget = requests} := none)
    (retainedSelections : ParentIntegralRequest.Selections bounds cached frame covered cache requests
      mismatchTarget mismatchPositive :=
      ⟨parentPairSelections bounds cached frame covered cache requests
        (Budget.Aggregate.perTerm mismatchTarget cache.parents.length)
        (Budget.Aggregate.perTerm_positive mismatchPositive cache.parents.length), rfl⟩)
    (retainedModel : Option (ParentIntegralRequest.Model bounds cached frame covered cache requests
      mismatchTarget mismatchPositive) := none) :
    ParentIntegralRequest bounds cached frame covered cache requests positive mismatchTarget mismatchPositive
      retainedModel := by
  let selections := retainedSelections.val
  let floor := ParentIntegralRequest.floor bounds cached frame covered cache requests
    mismatchTarget mismatchPositive retainedSelections retainedModel
  have later : selections.stage ≤ floor := by
    cases retainedModel with
    | none => exact Nat.le_refl _
    | some kept =>
        exact (congrArg (fun actual : RequestedParents.PairSelections requests cached.patch
          (Budget.Aggregate.perTerm mismatchTarget cache.parents.length) => actual.stage)
          retainedSelections.property).le.trans kept.2.property.2
  have localPositive := Budget.Aggregate.perTerm_positive positive cache.parents.length
  let integral : Σ refined : {actual : RequestedParents localCount
        (Budget.Aggregate.perTerm target cache.parents.length) cache.parents //
      actual = requests.refine localPositive cache.proper floor},
      {result : PrimitiveSumRequest cache.parents localCount target //
        result = PrimitiveSumRequest.ofRequests cache.parents target positive refined.val} :=
    match retained with
    | none =>
        let refined := requests.refine localPositive cache.proper floor
        let result := PrimitiveSumRequest.ofRequests cache.parents target positive refined
        ⟨⟨refined, rfl⟩, ⟨result, rfl⟩⟩
    | some original =>
        let result := original.val.refine cache.proper floor
        let refined := result.requestsAtTarget
        have refinedEq : refined = requests.refine localPositive cache.proper floor := by
          exact (original.val.requestsAtTarget_refine cache.proper floor).trans
            (congrArg (fun actual => actual.refine localPositive cache.proper floor) original.property)
        ⟨⟨refined, refinedEq⟩, ⟨result, result.ofRequests_requestsAtTarget_eq.symm⟩⟩
  let model : PrimitiveModel cached.patch floor (differentialNumerator differential) := by
    cases retainedModel with
    | none => exact PrimitiveModel.ofIndex cached.patch floor (differentialNumerator differential)
    | some kept => exact kept.2.val
  have modelEq : model = PrimitiveModel.ofIndex cached.patch floor (differentialNumerator differential) := by
    cases retainedModel with
    | none => rfl
    | some kept => exact kept.2.property.1
  let boundary := model.primitive.value.eval (coordinate site parameter 2 quarter (by decide +kernel) last) -
    model.primitive.value.eval (coordinate site parameter 2 quarter (by decide +kernel) first)
  let result := integral.2.val
  have mismatch := parent_boundary_mismatch_lt bounds cached frame covered cache points requests localPositive
    mismatchTarget mismatchPositive selections model later ⟨floor, later⟩
  have resultSum : result.primitiveSum = gaussianSum (requests.refine localPositive cache.proper floor).increments := by
    have readback := congrArg (fun actual : PrimitiveSumRequest cache.parents localCount target =>
      actual.primitiveSum) integral.2.property
    exact readback.trans (congrArg (fun actual : RequestedParents localCount
      (Budget.Aggregate.perTerm target cache.parents.length) cache.parents =>
        gaussianSum actual.increments) integral.1.property)
  have resultMismatch : normSq (result.primitiveSum - boundary) < mismatchTarget := by
    rewrite [resultSum]
    exact mismatch
  have reverse := Norm.Bounds.normSq_sub_symm boundary result.primitiveSum
  simp only [Norm.Basic.normSq_eq_canonical] at reverse
  have firstBound : normSq (boundary - result.primitiveSum) < mismatchTarget := reverse.trans_lt resultMismatch
  have lastBound := result.accurate
  have combined := Norm.Bounds.normSq_sub_le_via boundary result.primitiveSum result.integralSample
  simp only [Norm.Basic.normSq_eq_canonical] at combined
  have attained := combined.trans_lt (Arithmetic.mul_lt_mul_of_pos_left_direct
    (by decide +kernel : (0 : Fraction.Rational) < 2)
    (Arithmetic.add_lt_add_direct firstBound lastBound))
  exact ⟨⟨selections, retainedSelections.property⟩, floor, integral.1.val, model, boundary, result,
    ⟨rfl, integral.1.property, modelEq, rfl, integral.2.property, resultMismatch, attained⟩⟩

/-- The actual parent comparison refines a supplied aggregate once and reads its same whole result. -/
theorem parentIntegralRequest_request_retained (cached : PrimitiveTarget bounds original count)
    {sourcePoint : SourcePoint bounds cached} (frame : Paths.Frame parameter) (covered : Covered geometry source)
    (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet)
    (points : ParentPoints bounds cached sourcePoint frame covered cache)
    (requests : RequestedParents localCount (Budget.Aggregate.perTerm target cache.parents.length)
      cache.parents) (positive : 0 < target) (mismatchTarget : Fraction.Rational)
    (mismatchPositive : 0 < mismatchTarget)
    (retained : {actual : PrimitiveSumRequest cache.parents localCount target // actual.requestsAtTarget = requests})
    (retainedSelections : ParentIntegralRequest.Selections bounds cached frame covered cache requests
      mismatchTarget mismatchPositive :=
      ⟨parentPairSelections bounds cached frame covered cache requests
        (Budget.Aggregate.perTerm mismatchTarget cache.parents.length)
        (Budget.Aggregate.perTerm_positive mismatchPositive cache.parents.length), rfl⟩)
    (retainedModel : Option (ParentIntegralRequest.Model bounds cached frame covered cache requests
      mismatchTarget mismatchPositive) := none) :
    (parentIntegralRequest bounds cached frame covered cache points requests positive mismatchTarget mismatchPositive
      (some retained) retainedSelections retainedModel).request = retained.val.refine cache.proper
      (ParentIntegralRequest.floor bounds cached frame covered cache requests mismatchTarget mismatchPositive
        retainedSelections retainedModel) := (rfl)

/-- The actual supplied-model branch reads the same whole retained primitive model.

The heterogeneous equality preserves its actual stored index together with
the original patch and numerator. It requires no reduction of the opaque
parent-request producer in an ordinary client.
-/
theorem parentIntegralRequest_model_retained (cached : PrimitiveTarget bounds original count)
    {sourcePoint : SourcePoint bounds cached} (frame : Paths.Frame parameter) (covered : Covered geometry source)
    (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet)
    (points : ParentPoints bounds cached sourcePoint frame covered cache)
    (requests : RequestedParents localCount (Budget.Aggregate.perTerm target cache.parents.length)
      cache.parents) (positive : 0 < target) (mismatchTarget : Fraction.Rational)
    (mismatchPositive : 0 < mismatchTarget)
    (retained : Option {actual : PrimitiveSumRequest cache.parents localCount target //
      actual.requestsAtTarget = requests})
    (selections : ParentIntegralRequest.Selections bounds cached frame covered cache requests
      mismatchTarget mismatchPositive)
    (model : ParentIntegralRequest.Model bounds cached frame covered cache requests mismatchTarget mismatchPositive) :
    HEq (parentIntegralRequest bounds cached frame covered cache points requests positive
      mismatchTarget mismatchPositive
      retained selections (some model)).model model.2.val :=
  (HEq.rfl)

/-- The actual boundary cache evaluates the same supplied whole primitive at the original two chart endpoints. -/
theorem parentIntegralRequest_boundary_retained (cached : PrimitiveTarget bounds original count)
    {sourcePoint : SourcePoint bounds cached} (frame : Paths.Frame parameter) (covered : Covered geometry source)
    (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet)
    (points : ParentPoints bounds cached sourcePoint frame covered cache)
    (requests : RequestedParents localCount (Budget.Aggregate.perTerm target cache.parents.length)
      cache.parents) (positive : 0 < target) (mismatchTarget : Fraction.Rational)
    (mismatchPositive : 0 < mismatchTarget)
    (retained : Option {actual : PrimitiveSumRequest cache.parents localCount target //
      actual.requestsAtTarget = requests})
    (selections : ParentIntegralRequest.Selections bounds cached frame covered cache requests
      mismatchTarget mismatchPositive)
    (model : ParentIntegralRequest.Model bounds cached frame covered cache requests mismatchTarget mismatchPositive) :
    (parentIntegralRequest bounds cached frame covered cache points requests positive mismatchTarget mismatchPositive
      retained selections (some model)).boundary =
      model.2.val.primitive.value.eval (coordinate site parameter 2 quarter (by decide +kernel) last) -
        model.2.val.primitive.value.eval (coordinate site parameter 2 quarter (by decide +kernel) first) := (rfl)

/-- An adequate supplied aggregate remains the same complete original value in the actual parent comparison. -/
theorem parentIntegralRequest_request_of_ge (cached : PrimitiveTarget bounds original count)
    {sourcePoint : SourcePoint bounds cached} (frame : Paths.Frame parameter) (covered : Covered geometry source)
    (cache : ParentCache (curve := Fibre.frameCurve frame) covered.block differential sheet)
    (points : ParentPoints bounds cached sourcePoint frame covered cache)
    (requests : RequestedParents localCount (Budget.Aggregate.perTerm target cache.parents.length)
      cache.parents) (positive : 0 < target) (mismatchTarget : Fraction.Rational)
    (mismatchPositive : 0 < mismatchTarget)
    (retained : {actual : PrimitiveSumRequest cache.parents localCount target // actual.requestsAtTarget = requests})
    (adequate : ∀ index : Fin cache.parents.length,
      (parentPairSelections bounds cached frame covered cache requests
        (Budget.Aggregate.perTerm mismatchTarget cache.parents.length)
        (Budget.Aggregate.perTerm_positive mismatchPositive cache.parents.length)).stage ≤
      (retained.val.requests.get index).request.index) :
    (parentIntegralRequest bounds cached frame covered cache points requests positive mismatchTarget mismatchPositive
      (some retained)).request = retained.val :=
  (parentIntegralRequest_request_retained bounds cached frame covered cache points requests positive
    mismatchTarget mismatchPositive retained).trans (retained.val.refine_of_ge cache.proper _ adequate)

end IntegralComparison

end Parents

end PrimitiveTarget

end Primitive

end OwnerMove

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

end
