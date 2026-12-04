module

public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Refinement
import Purelib.Approximation.Gaussian.Geometric.Comparison
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Nat.Order
import Purelib.Data.Nat.Subtraction
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Dyadic.Power
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order
import Purelib.Tactic.Ring

/-! # Productive signed curvature of the original lifted mesh

A stage increments both quadrature depths and gives the original crossing
clock at least the spatial depth. The sample uses the original indexed
face and derivative data directly.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow quarterRadius_scale_mono)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_sub normSq_realPoint)
open Purelib.Data.Nat.Subtraction (add_sub_of_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {depth firstClock : Nat} {quarter : QuarterPeriod.Quadrature}

/-- Read one synchronized spatial, crossing and auxiliary refinement of the original mesh.

Both quadrature depths advance by the stage index. The crossing clock
keeps the original extra depth and meets the uniform spatial comparison
hypothesis. Each requested stage is evaluated directly.
-/
public def geometricStage (initial : CurvatureReading prepared depth firstClock quarter) (stage : Nat) :
    CurvatureReading prepared (depth + stage) (max firstClock (max 1 (depth + stage)))
      (QuarterPeriod.Quadrature.build (quarter.depth + stage)) :=
  initial.resample (depth + stage) (max firstClock (max 1 (depth + stage)))
    (QuarterPeriod.Quadrature.build (quarter.depth + stage))

/-- Each synchronized stage retains the original checked mesh. -/
public theorem geometricStage_mesh (initial : CurvatureReading prepared depth firstClock quarter) (stage : Nat) :
    (initial.geometricStage stage).mesh = initial.mesh :=
  initial.resample_mesh _ _ _

/-- Each synchronized stage uses the original retained polynomial derivative bank. -/
public theorem geometricStage_jets (initial : CurvatureReading prepared depth firstClock quarter) (stage : Nat) :
    (initial.geometricStage stage).jets = initial.jets :=
  initial.resample_jets _ _ _

/-- Every synchronized stage reads each exact original indexed lift and its derivative orders. -/
public theorem geometricStage_faceJet (initial : CurvatureReading prepared depth firstClock quarter)
    (stage : Nat) (index : Fin prepared.flat.faceCount) :
    (initial.geometricStage stage).faceJet index = initial.faceJet index :=
  initial.resample_faceJet _ _ _ index

/-- Scale the original spatial and auxiliary rates by their starting depths. -/
private def geometricRateOf (spatialRate quarterRate : Rational) (depth quarterDepth : Nat) : Rational :=
  spatialRate * (1 / 2 : Rational) ^ depth +
    2 * ratAbs quarterRate * (1 / 2 : Rational) ^ quarterDepth

/-- The starting spatial and quarter depths scale the two original uniform rates. -/
public def geometricRate (initial : CurvatureReading prepared depth firstClock quarter) : Rational :=
  geometricRateOf initial.uniformSpatialRate initial.uniformQuarterRate depth quarter.depth

/-- Read the original geometric rate from one shared materialization of the two face rates.

The spatial and auxiliary contributions reuse the same original variation
on each face. The retained value is exactly the original geometric rate.
-/
public def prepareGeometricRate (initial : CurvatureReading prepared depth firstClock quarter) :
    {rate : Rational // rate = initial.geometricRate} :=
  let rates := initial.uniformRates
  ⟨geometricRateOf rates.val.1 rates.val.2 depth quarter.depth, by
    unfold geometricRate
    rw [rates.property.1, rates.property.2]⟩

/-- The geometric rate is nonnegative. -/
public theorem geometricRate_nonneg (initial : CurvatureReading prepared depth firstClock quarter) :
    0 ≤ initial.geometricRate :=
  add_nonnegative
    (Arithmetic.mul_nonneg_direct initial.uniformSpatialRate_nonneg (Arithmetic.pow_nonneg_direct (by decide) _))
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.abs_nonneg_direct _))
      (Arithmetic.pow_nonneg_direct (by decide) _))

/-- Compare one synchronized stage with any adequately refined direct resampling of the same original faces.

The spatial and quarter depths can advance independently. A sufficient
crossing clock certifies the same joint bound as a synchronized descendant.
-/
public theorem geometricStage_resample_le (initial : CurvatureReading prepared depth firstClock quarter)
    (earlier : Nat) {targetDepth clock : Nat} (next : QuarterPeriod.Quadrature)
    (spatialLater : depth + earlier ≤ targetDepth) (clockLater : max 1 (depth + earlier) ≤ clock)
    (quarterLater : quarter.depth + earlier ≤ next.depth) :
    ratAbs ((initial.geometricStage earlier).value - (initial.resample targetDepth clock next).value) ≤
      initial.geometricRate * (1 / 2 : Rational) ^ earlier := by
  let early := initial.geometricStage earlier
  let extra := targetDepth - (depth + earlier)
  have earlyDeep : max 1 (depth + earlier) ≤ max firstClock (max 1 (depth + earlier)) :=
    Data.Nat.Order.le_max_right _ _
  have paid := early.jointGap_le_uniform extra clock next earlyDeep clockLater
  have sameDepth : (depth + earlier) + extra = targetDepth := add_sub_of_le spatialLater
  have laterRead : ((early.refineSpatial extra clock).withQuarter next).value =
      (initial.resample targetDepth clock next).value := calc
    _ = (early.resample ((depth + earlier) + extra) clock next).value :=
      early.refineSpatial_withQuarter_value extra clock next
    _ = (early.resample targetDepth clock next).value :=
      congrArg (fun spatial => (early.resample spatial clock next).value) sameDepth
    _ = _ := initial.resample_resample_value _ _ _ _ _ _
  change ratAbs (early.value - ((early.refineSpatial extra clock).withQuarter next).value) ≤ _ at paid
  rw [laterRead] at paid
  have spatialRate : early.uniformSpatialRate = initial.uniformSpatialRate :=
    initial.uniformSpatialRate_resample _ _ _
  have quarterRate : early.uniformQuarterRate = initial.uniformQuarterRate :=
    initial.uniformQuarterRate_resample _ _ _
  rw [spatialRate, quarterRate, QuarterPeriod.Quadrature.build_depth] at paid
  let half : Rational := 1 / 2
  let spatial := initial.uniformSpatialRate * half ^ (depth + earlier)
  let width := half ^ (quarter.depth + earlier)
  let lastWidth := half ^ next.depth
  have halfNonneg : 0 ≤ half := by decide +kernel
  have lastLe : lastWidth ≤ width := Dyadic.Power.halfPow_antitone quarterLater
  have widthNonneg : 0 ≤ width + lastWidth := add_nonnegative
    (Arithmetic.pow_nonneg_direct halfNonneg _) (Arithmetic.pow_nonneg_direct halfNonneg _)
  calc
    _ ≤ spatial + initial.uniformQuarterRate * (width + lastWidth) := paid
    _ ≤ spatial + ratAbs initial.uniformQuarterRate * (width + lastWidth) :=
      Arithmetic.add_le_add_direct (Basic.le_refl spatial)
        (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_left _ _) widthNonneg)
    _ ≤ spatial + ratAbs initial.uniformQuarterRate * (width + width) :=
      Arithmetic.add_le_add_direct (Basic.le_refl spatial) (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (Basic.le_refl width) lastLe) (Arithmetic.abs_nonneg_direct _))
    _ = _ := by
      change initial.uniformSpatialRate * half ^ (depth + earlier) +
        ratAbs initial.uniformQuarterRate * (half ^ (quarter.depth + earlier) + half ^ (quarter.depth + earlier)) =
          (initial.uniformSpatialRate * half ^ depth + 2 * ratAbs initial.uniformQuarterRate * half ^ quarter.depth) *
            half ^ earlier
      rw [pow_add, pow_add]
      ring1

/-- Every later synchronized stage lies inside the earlier stage's rational error radius.

The joint comparison pays the actual spatial and auxiliary changes using
the same original lifts and exact jets. The resulting bound decreases by
one half at every stage.
-/
public theorem geometricStage_later_le (initial : CurvatureReading prepared depth firstClock quarter)
    {earlier later : Nat} (ordered : earlier ≤ later) :
    ratAbs ((initial.geometricStage earlier).value - (initial.geometricStage later).value) ≤
      initial.geometricRate * (1 / 2 : Rational) ^ earlier :=
  initial.geometricStage_resample_le earlier (QuarterPeriod.Quadrature.build (quarter.depth + later))
    (Nat.add_le_add_left ordered depth)
    ((Data.Nat.Order.max_le_max (Nat.le_refl 1) (Nat.add_le_add_left ordered depth)).trans
      (Data.Nat.Order.le_max_right _ _))
    ((QuarterPeriod.Quadrature.build_depth _).symm ▸ Nat.add_le_add_left ordered quarter.depth)

/-- The squared radius of the signed stage bound is the geometric quarter radius. -/
private theorem squared_radius (rate : Rational) (stage : Nat) :
    (rate * (1 / 2 : Rational) ^ stage) ^ 2 = quarterRadius (rate ^ 2) stage := by
  rw [quarterRadius_eq_mul_pow, show (1 / 4 : Rational) = (1 / 2) * (1 / 2) by decide +kernel,
    Fraction.Field.mul_pow_direct, Fraction.Field.mul_pow_direct]
  ring1

/-- Every actual synchronized stage satisfies the original auxiliary factor's magnitude bound. -/
private theorem geometricStage_abs_le (initial : CurvatureReading prepared depth firstClock quarter)
    (stage : Nat) :
    ratAbs (initial.geometricStage stage).value ≤ initial.uniformQuarterRate := by
  have refined : 0 < max firstClock (max 1 (depth + stage)) :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one ((Data.Nat.Order.le_max_left _ _).trans (Data.Nat.Order.le_max_right _ _))
  exact ((initial.geometricStage stage).value_abs_le_uniform refined).trans_eq
    (initial.uniformQuarterRate_resample _ _ _)

/-- Compute the actual stage sample using the joined evaluation of the original face bank. -/
private def geometricSample (initial : CurvatureReading prepared depth firstClock quarter) (stage : Nat) :=
  realPoint (initial.resampleParallel (depth + stage) (max firstClock (max 1 (depth + stage)))
    (QuarterPeriod.Quadrature.build (quarter.depth + stage))).value

/-- The joined sample is exactly the signed reading of the same synchronized stage. -/
private theorem geometricSample_eq (initial : CurvatureReading prepared depth firstClock quarter) (stage : Nat) :
    initial.geometricSample stage = realPoint (initial.geometricStage stage).value := by
  unfold geometricSample geometricStage
  rw [initial.resampleParallel_eq]

/-- A productive geometric approximation to the original mesh's signed curvature in full turns.

Each sample is the exact rational signed total of a synchronized stage,
embedded on the real axis. Its squared error uses the original joint rate
and permits the ordinary finite refinement selector. The center bound
comes from the original period magnitudes without evaluating another grid.
-/
public def geometricApproximation (initial : CurvatureReading prepared depth firstClock quarter) :
    GeometricApproximation :=
  let rates := initial.uniformRates
  let rate := geometricRateOf rates.val.1 rates.val.2 depth quarter.depth
  { sample := initial.geometricSample
    errorScale := rate ^ 2
    errorScale_nonneg := Arithmetic.sq_nonneg_direct _
    later_close := by
      intro earlier later ordered
      rw [initial.geometricSample_eq, initial.geometricSample_eq, realPoint_sub, normSq_realPoint,
        ← Bounds.Abs.abs_sq_direct, Bounds.Abs.abs_sub_comm_direct, ← squared_radius]
      have rate_eq : rate = initial.geometricRate := by
        unfold rate geometricRate
        rw [rates.property.1, rates.property.2]
      rw [rate_eq]
      exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _)
        (initial.geometricStage_later_le ordered) 2
    centerBound := rates.val.2 ^ 2
    centerBound_nonneg := Arithmetic.sq_nonneg_direct _
    sample_bounded := by
      intro stage
      rw [initial.geometricSample_eq, normSq_realPoint, ← Bounds.Abs.abs_sq_direct, rates.property.2]
      exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) (initial.geometricStage_abs_le stage) 2 }

/-- The productive stream reads the exact signed total of the original mesh at each requested stage. -/
public theorem geometricApproximation_sample (initial : CurvatureReading prepared depth firstClock quarter)
    (stage : Nat) :
    initial.geometricApproximation.sample stage = ⟨(initial.geometricStage stage).value, 0⟩ :=
  initial.geometricSample_eq stage

/-- The retained name scale is the square of the original whole-mesh geometric rate. -/
private theorem geometricApproximation_errorScale (initial : CurvatureReading prepared depth firstClock quarter) :
    initial.geometricApproximation.errorScale = initial.geometricRate ^ 2 := by
  unfold geometricApproximation geometricRate
  dsimp only
  rw [initial.uniformRates.property.1, initial.uniformRates.property.2]

/-- The signed rational comparison gives its squared real-axis Gaussian bound. -/
private theorem normSq_real_sub_le_quarter {left right rate : Rational} {index : Nat}
    (paid : ratAbs (left - right) ≤ rate * (1 / 2 : Rational) ^ index) :
    normSq (realPoint left - realPoint right) ≤ quarterRadius (rate ^ 2) index := by
  rw [realPoint_sub, normSq_realPoint, ← Bounds.Abs.abs_sq_direct, ← squared_radius]
  exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) paid 2

/-- Compare two original stage values using their exact common spatial, crossing and auxiliary grids. -/
private theorem geometricStage_gap_le (initial : CurvatureReading prepared depth firstClock quarter)
    {lastDepth lastClock : Nat} {lastQuarter : QuarterPeriod.Quadrature}
    (last : CurvatureReading prepared lastDepth lastClock lastQuarter)
    (same : ∀ index, last.faceJet index = initial.faceJet index) (stage : Nat) :
    ratAbs ((initial.geometricStage stage).value - (last.geometricStage stage).value) ≤
      (initial.geometricRate + last.geometricRate) * (1 / 2 : Rational) ^ stage := by
  let spatial := max (depth + stage) (lastDepth + stage)
  let clock := max (max firstClock lastClock) (max 1 spatial)
  let next := QuarterPeriod.Quadrature.build (max (quarter.depth + stage) (lastQuarter.depth + stage))
  let common := (initial.resample spatial clock next).value
  have firstSpace : depth + stage ≤ spatial := Data.Nat.Order.le_max_left _ _
  have lastSpace : lastDepth + stage ≤ spatial := Data.Nat.Order.le_max_right _ _
  have clockBound : max 1 spatial ≤ clock := Data.Nat.Order.le_max_right _ _
  have firstPeriod : quarter.depth + stage ≤ next.depth :=
    (Data.Nat.Order.le_max_left _ _).trans_eq (QuarterPeriod.Quadrature.build_depth _).symm
  have lastPeriod : lastQuarter.depth + stage ≤ next.depth :=
    (Data.Nat.Order.le_max_right _ _).trans_eq (QuarterPeriod.Quadrature.build_depth _).symm
  have firstGap := initial.geometricStage_resample_le stage next firstSpace
    ((Data.Nat.Order.max_le_max (Nat.le_refl 1) firstSpace).trans clockBound) firstPeriod
  have lastGap := last.geometricStage_resample_le stage next lastSpace
    ((Data.Nat.Order.max_le_max (Nat.le_refl 1) lastSpace).trans clockBound) lastPeriod
  rw [initial.resample_value_eq_of_faceJet last same spatial clock next] at lastGap
  let firstValue := (initial.geometricStage stage).value
  let lastValue := (last.geometricStage stage).value
  let half : Rational := 1 / 2
  have split : firstValue - lastValue = (firstValue - common) + (common - lastValue) := by ring1
  rw [Bounds.Abs.abs_sub_comm_direct lastValue common] at lastGap
  calc
    ratAbs (firstValue - lastValue) = ratAbs ((firstValue - common) + (common - lastValue)) :=
      congrArg ratAbs split
    _ ≤ ratAbs (firstValue - common) + ratAbs (common - lastValue) := Bounds.Abs.abs_add_le_direct _ _
    _ ≤ initial.geometricRate * half ^ stage + last.geometricRate * half ^ stage :=
      Arithmetic.add_le_add_direct firstGap lastGap
    _ = _ := by ring1

/-- The two names pay a same-stage squared comparison using their retained rate scales. -/
private theorem geometricApproximation_sameStage_le
    (initial : CurvatureReading prepared depth firstClock quarter)
    {lastDepth lastClock : Nat} {lastQuarter : QuarterPeriod.Quadrature}
    (last : CurvatureReading prepared lastDepth lastClock lastQuarter)
    (same : ∀ index, last.faceJet index = initial.faceJet index) (stage : Nat) :
    normSq (initial.geometricApproximation.sample stage - last.geometricApproximation.sample stage) ≤
      quarterRadius (2 * (initial.geometricApproximation.errorScale + last.geometricApproximation.errorScale))
        stage := by
  rw [initial.geometricApproximation_sample, last.geometricApproximation_sample,
    initial.geometricApproximation_errorScale, last.geometricApproximation_errorScale]
  exact (normSq_real_sub_le_quarter (initial.geometricStage_gap_le last same stage)).trans
    (quarterRadius_scale_mono (Bounds.Square.add_sq_le_two initial.geometricRate last.geometricRate) stage)

/-- Two geometric curvature names with the same original indexed face jets are operationally equivalent.

At each comparison stage, the two independent spatial depths and the
two auxiliary depths determine a common direct resampling. The common
crossing clock is sufficient for both. Both original names retain their
own stages and rates, which give the comparison at every later index.
-/
public def geometricApproximation_equivalent (initial : CurvatureReading prepared depth firstClock quarter)
    {lastDepth lastClock : Nat} {lastQuarter : QuarterPeriod.Quadrature}
    (last : CurvatureReading prepared lastDepth lastClock lastQuarter)
    (same : ∀ index, last.faceJet index = initial.faceJet index) :
    Equivalent initial.geometricApproximation.toApproximation last.geometricApproximation.toApproximation := by
  let firstName := initial.geometricApproximation
  let lastName := last.geometricApproximation
  let bridge := 2 * (firstName.errorScale + lastName.errorScale)
  exact firstName.equivalentOfSamplesClose lastName bridge
    (Arithmetic.mul_nonneg_direct (by decide) (add_nonnegative firstName.errorScale_nonneg
      lastName.errorScale_nonneg)) (initial.geometricApproximation_sameStage_le last same)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}

/-- Ordinary curvature readings of the same prepared geometry give equivalent names at arbitrary starting depths. -/
public def readCurvature_geometricEquivalent (prepared : Prepared input equation)
    (leftMesh rightMesh : SectionMesh (MeshProposal.ofSource prepared.flat.source))
    (leftDepth leftClock rightDepth rightClock : Nat)
    (leftQuarter rightQuarter : QuarterPeriod.Quadrature) :
    Equivalent (prepared.readCurvature leftMesh leftDepth leftClock leftQuarter).geometricApproximation.toApproximation
      (prepared.readCurvature rightMesh rightDepth rightClock rightQuarter).geometricApproximation.toApproximation :=
  (prepared.readCurvature leftMesh leftDepth leftClock leftQuarter).geometricApproximation_equivalent
    (prepared.readCurvature rightMesh rightDepth rightClock rightQuarter)
    (prepared.readCurvature_faceJet_eq rightMesh leftMesh rightDepth rightClock leftDepth leftClock
      rightQuarter leftQuarter)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
