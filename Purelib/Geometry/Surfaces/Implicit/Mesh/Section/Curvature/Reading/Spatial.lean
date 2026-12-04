module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialFloor
import Purelib.Algebra.FiniteSum.Fin.Balanced
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Nat.Order
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Tactic.Ring

/-!
# Spatial refinement on every original face of an implicit mesh

Refined radial grids use the original indexed lift and cached derivatives
of each face. The whole-mesh allowance sums the signed face comparisons
using the shared full-turn normalization.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open FaceLift
  (CurvatureObservation weightedInputRadiusSq weightedInputRadiusSq_nonneg weightedInputRateSq
   weightedInputRateSq_nonneg)
open Transversal (weightedVariation)
open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFinBalanced sumFinBalanced_eq sumFin_congr sumFin_mul_right sumFin_sub sumFin_zero)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_antitone quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Fin (divNat)
open Purelib.Data.Nat.Order (le_max_left le_max_right)
open Purelib.Data.Rat.Bounds.Square (lt_of_sq_lt_sq_of_nonneg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct mul_pow_direct)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {depth firstClock : Nat} {quarter : QuarterPeriod.Quadrature}

/-- Sample the exact original face bank with either admitted materialization. -/
private def resampleUsing (initial : CurvatureReading prepared depth firstClock quarter)
    (spatialDepth lastClock : Nat) (next : QuarterPeriod.Quadrature) (parallel : Bool) :
    CurvatureReading prepared spatialDepth lastClock next := by
  let evaluate := fun index : Fin prepared.flat.faceCount =>
    let found := initial.faces.get index
    (⟨found.1, found.1.observeCurvatureWith found.2.jet spatialDepth lastClock next⟩ :
      Σ seed : FaceLift prepared index curvatureSeedWeights, CurvatureObservation seed spatialDepth lastClock next)
  let finish (saved : {entries : DependentVector _ // entries = DependentVector.ofFn evaluate}) :
      CurvatureReading prepared spatialDepth lastClock next := by
    let values := fun index : Fin prepared.flat.faceCount => (saved.val.get index).2.value
    refine ⟨initial.mesh, initial.jets, saved.val, ?_, sumFinBalanced values, sumFinBalanced_eq values⟩
    intro index
    rw [saved.property, DependentVector.ofFn_get]
    let found := initial.faces.get index
    exact (found.1.observeCurvatureWith_jet found.2.jet spatialDepth lastClock next).trans (initial.usesJet index)
  exact finish (curvatureFaces parallel evaluate)

/-- Reevaluate every original face using its retained derivative bank and the selected grids.

The mesh and exact original face charts stay fixed. The requested spatial
and quarter grids are evaluated directly and their signed values are
summed in the original face order.
-/
public def resample (initial : CurvatureReading prepared depth firstClock quarter)
    (spatialDepth lastClock : Nat) (next : QuarterPeriod.Quadrature) :
    CurvatureReading prepared spatialDepth lastClock next :=
  initial.resampleUsing spatialDepth lastClock next false

/-- Reevaluate the same original face bank in joined independent groups. -/
public def resampleParallel (initial : CurvatureReading prepared depth firstClock quarter)
    (spatialDepth lastClock : Nat) (next : QuarterPeriod.Quadrature) :
    CurvatureReading prepared spatialDepth lastClock next :=
  initial.resampleUsing spatialDepth lastClock next true

/-- The joined reevaluation preserves the complete exact sequential reading. -/
public theorem resampleParallel_eq (initial : CurvatureReading prepared depth firstClock quarter)
    (spatialDepth lastClock : Nat) (next : QuarterPeriod.Quadrature) :
    initial.resampleParallel spatialDepth lastClock next = initial.resample spatialDepth lastClock next := by
  unfold resampleParallel resample resampleUsing
  dsimp only
  rw [curvatureFaces_eq]

/-- Direct resampling keeps the original checked mesh with all its incidence and links. -/
public theorem resample_mesh (initial : CurvatureReading prepared depth firstClock quarter)
    (spatialDepth lastClock : Nat) (next : QuarterPeriod.Quadrature) :
    (initial.resample spatialDepth lastClock next).mesh = initial.mesh := (rfl)

/-- Direct resampling keeps the original bank of exact polynomial derivatives. -/
public theorem resample_jets (initial : CurvatureReading prepared depth firstClock quarter)
    (spatialDepth lastClock : Nat) (next : QuarterPeriod.Quadrature) :
    (initial.resample spatialDepth lastClock next).jets = initial.jets := (rfl)

/-- Resampling reads the chosen grids on the corresponding original lift and cache. -/
public theorem resample_get (initial : CurvatureReading prepared depth firstClock quarter)
    (spatialDepth lastClock : Nat) (next : QuarterPeriod.Quadrature) (index : Fin prepared.flat.faceCount) :
    let found := initial.faces.get index
    (initial.resample spatialDepth lastClock next).faces.get index =
      ⟨found.1, found.1.observeCurvatureWith found.2.jet spatialDepth lastClock next⟩ := by
  unfold resample resampleUsing
  dsimp only
  rw [(curvatureFaces _ _).property]
  exact DependentVector.ofFn_get _ _

/-- The indexed lift and both derivative orders are unchanged by direct resampling. -/
public theorem resample_faceJet (initial : CurvatureReading prepared depth firstClock quarter)
    (spatialDepth lastClock : Nat) (next : QuarterPeriod.Quadrature) (index : Fin prepared.flat.faceCount) :
    (initial.resample spatialDepth lastClock next).faceJet index = initial.faceJet index := by
  unfold faceJet
  rw [initial.resample_get spatialDepth lastClock next index]
  let found := initial.faces.get index
  exact congrArg (Sigma.mk found.1) (found.1.observeCurvatureWith_jet found.2.jet spatialDepth lastClock next)

/-- Retain the original mesh and derivative bank while refining every original face's spatial grid.

The new observations use the original auxiliary grid and the selected finer
clock depth. Their normalized values sum in the original face order.
-/
public def refineSpatial (initial : CurvatureReading prepared depth firstClock quarter)
    (extra lastClock : Nat) : CurvatureReading prepared (depth + extra) lastClock quarter :=
  initial.resample (depth + extra) lastClock quarter

/-- Spatial refinement retains the original checked mesh with all its incidence and links. -/
public theorem refineSpatial_mesh (initial : CurvatureReading prepared depth firstClock quarter)
    (extra lastClock : Nat) : (initial.refineSpatial extra lastClock).mesh = initial.mesh := (rfl)

/-- Spatial refinement keeps the original bank of exact polynomial derivatives. -/
public theorem refineSpatial_jets (initial : CurvatureReading prepared depth firstClock quarter)
    (extra lastClock : Nat) : (initial.refineSpatial extra lastClock).jets = initial.jets := (rfl)

/-- Refined entries are exactly the new observations of the corresponding original lift and cache. -/
public theorem refineSpatial_get (initial : CurvatureReading prepared depth firstClock quarter)
    (extra lastClock : Nat) (index : Fin prepared.flat.faceCount) :
    let found := initial.faces.get index
    (initial.refineSpatial extra lastClock).faces.get index =
      ⟨found.1, found.1.observeCurvatureWith found.2.jet (depth + extra) lastClock quarter⟩ :=
  initial.resample_get (depth + extra) lastClock quarter index

/-- A spatial refinement retains each original lift and its cached derivatives. -/
public theorem refineSpatial_faceJet (initial : CurvatureReading prepared depth firstClock quarter)
    (extra lastClock : Nat) (index : Fin prepared.flat.faceCount) :
    (initial.refineSpatial extra lastClock).faceJet index = initial.faceJet index :=
  initial.resample_faceJet (depth + extra) lastClock quarter index

/-- The face contribution from a weighted variation and a squared source movement allowance. -/
public def spatialVariationRate (rate movement : Rational) : Rational :=
  1 + rate * movement

/-- Calculate the face's growth factor using its retained jet and a positive squared denominator floor. -/
private def faceRate {index : Fin prepared.flat.faceCount} (seed : FaceLift prepared index curvatureSeedWeights)
    {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))} (jet : PolynomialJet first)
    (floor : Rational) (positive : 0 < floor) : Rational :=
  let radius := weightedInputRadiusSq (seed := seed) jet
  let variation := weightedVariation radius floor (weightedInputRadiusSq_nonneg (seed := seed) jet) positive
  spatialVariationRate variation.rate (weightedInputRateSq (seed := seed) jet)

/-- Sum the original face's unnormalized spatial factors in their original whole-mesh order. -/
private def spatialRateNumerator (initial : CurvatureReading prepared depth firstClock quarter)
    (floors : Fin prepared.flat.faceCount → Rational) (positive : ∀ index, 0 < floors index) : Rational :=
  let rates := fun index =>
    let found := initial.faces.get index
    faceRate found.1 found.2.jet (floors index) (positive index)
  sumFinBalanced rates

/-- Add the spatial comparison factors of every original face in normalized full-turn units. -/
public def spatialRate (initial : CurvatureReading prepared depth firstClock quarter)
    (floors : Fin prepared.flat.faceCount → Rational) (positive : ∀ index, 0 < floors index) : Rational :=
  initial.spatialRateNumerator floors positive / quarter.fullTurnDenominator

/-- The rate depends on the original lifts, derivative caches and floors, and survives spatial refinement. -/
public theorem spatialRate_refineSpatial (initial : CurvatureReading prepared depth firstClock quarter)
    (extra lastClock : Nat) (floors : Fin prepared.flat.faceCount → Rational)
    (positive : ∀ index, 0 < floors index) :
    (initial.refineSpatial extra lastClock).spatialRate floors positive = initial.spatialRate floors positive := by
  unfold spatialRate spatialRateNumerator
  dsimp only
  rw [sumFinBalanced_eq, sumFinBalanced_eq]
  apply congrArg (fun value => value / quarter.fullTurnDenominator)
  apply sumFin_congr
  intro index
  let original := initial.faces.get index
  let read {spatial clock : Nat}
      (found : Σ seed : FaceLift prepared index curvatureSeedWeights,
        CurvatureObservation seed spatial clock quarter) :=
    faceRate found.1 found.2.jet (floors index) (positive index)
  have originalJet := original.1.observeCurvatureWith_jet original.2.jet (depth + extra) lastClock quarter
  have reading := congrArg read (initial.refineSpatial_get extra lastClock index)
  exact reading.trans (congrArg (fun pair => faceRate original.1 pair.2 (floors index) (positive index)) originalJet)

/-- Bound the change between an original signed reading and its actual spatial refinement.

Each face uses a positive squared denominator floor valid on both actual
sets of spatial and auxiliary tags. The clock depths and matching
dyadic descendants give a geometric error in the original spatial depth.
-/
public theorem spatialGap_le (initial : CurvatureReading prepared depth firstClock quarter)
    (extra lastClock : Nat) (floors : Fin prepared.flat.faceCount → Rational)
    (positive : ∀ index, 0 < floors index) (earlyDeep : depth ≤ firstClock) (lateDeep : depth ≤ lastClock)
    (earlyFloor : ∀ index row column cell, cell ∈ quarter.cells →
      floors index ≤ (((initial.faces.get index).2.sampleAt row column).periodInput cell.start).denominator ^ 2)
    (lateFloor : ∀ index row column cell, cell ∈ quarter.cells →
      floors index ≤
        ((((initial.refineSpatial extra lastClock).faces.get index).2.sampleAt row column).periodInput
          cell.start).denominator ^ 2) :
    ratAbs (initial.value - (initial.refineSpatial extra lastClock).value) ≤
      initial.spatialRate floors positive * (1 / 2 : Rational) ^ depth := by
  let refined := initial.refineSpatial extra lastClock
  let rate := fun index =>
    let found := initial.faces.get index
    faceRate found.1 found.2.jet (floors index) (positive index)
  let step := (1 / 2 : Rational) ^ depth
  let denom := quarter.fullTurnDenominator
  let entry := fun index => (initial.faces.get index).2.value - (refined.faces.get index).2.value
  have payment (index : Fin prepared.flat.faceCount) :
      ratAbs (entry index) ≤ rate index * step / denom := by
    let found := initial.faces.get index
    let new := found.1.observeCurvatureWith found.2.jet (depth + extra) lastClock quarter
    have aligned : refined.faces.get index = ⟨found.1, new⟩ := initial.refineSpatial_get extra lastClock index
    have firstEq := found.1.observeCurvatureWith_jet found.2.jet (depth + extra) lastClock quarter
    have links := Sigma.mk.inj firstEq
    have lastPaid row column cell (member : cell ∈ quarter.cells) :
        floors index ≤ ((new.sampleAt row column).periodInput cell.start).denominator ^ 2 := by
      have late := lateFloor index row column cell member
      rw [aligned] at late
      exact late
    have compared := found.2.valueGap_le_refinement new links.1.symm links.2.symm
      (weightedVariation (weightedInputRadiusSq found.2.jet) (floors index)
        (weightedInputRadiusSq_nonneg found.2.jet) (positive index))
      earlyDeep lateDeep (earlyFloor index) lastPaid
    change ratAbs ((initial.faces.get index).2.value - (refined.faces.get index).2.value) ≤ _
    rw [aligned]
    exact compared
  rw [initial.value_eq, refined.value_eq, ← sumFin_sub]
  calc
    _ ≤ sumFin (fun index => rate index * step / denom) := (abs_sumFin_le entry).trans (sumFin_le payment)
    _ = sumFin rate * (step * denom⁻¹) := by
      rw [← sumFin_mul_right]
      exact sumFin_congr (fun _ => by rw [div_eq_mul_inv_direct, mul_assoc])
    _ = initial.spatialRate floors positive * (1 / 2 : Rational) ^ depth := by
      unfold spatialRate spatialRateNumerator
      dsimp only
      rw [sumFinBalanced_eq, div_eq_mul_inv_direct]
      change sumFin rate * (step * denom⁻¹) = (sumFin rate * denom⁻¹) * step
      ring1

/-- Select a finite spatial depth that pays a positive request for the normalized mesh comparison. -/
public def spatialDepthFor (initial : CurvatureReading prepared depth firstClock quarter)
    (floors : Fin prepared.flat.faceCount → Rational) (positive : ∀ index, 0 < floors index)
    (accuracy : Rational) : Nat :=
  firstQuarterBelow (initial.spatialRate floors positive ^ 2) 0 (accuracy ^ 2)

/-- At the selected depth or any later depth, the spatial allowance is below the requested accuracy. -/
public theorem spatialAllowance_lt (initial : CurvatureReading prepared depth firstClock quarter)
    (floors : Fin prepared.flat.faceCount → Rational) (positive : ∀ index, 0 < floors index)
    {accuracy : Rational} (accuracyPositive : 0 < accuracy) {observedDepth : Nat}
    (enough : initial.spatialDepthFor floors positive accuracy ≤ observedDepth) :
    initial.spatialRate floors positive * (1 / 2 : Rational) ^ observedDepth < accuracy := by
  let rate := initial.spatialRate floors positive
  have nonnegative := Arithmetic.sq_nonneg_direct rate
  have paid := (quarterRadius_antitone nonnegative enough).trans_lt
    (firstQuarterBelow_accurate _ nonnegative 0 _ (Arithmetic.exact_rational_sq_pos accuracyPositive.ne'))
  rw [quarterRadius_eq_mul_pow, show (1 / 4 : Rational) = (1 / 2) * (1 / 2) by decide +kernel,
    mul_pow_direct] at paid
  apply lt_of_sq_lt_sq_of_nonneg accuracyPositive.le
  rw [mul_pow_direct]
  exact (show rate ^ 2 * ((1 / 2 : Rational) ^ observedDepth) ^ 2 =
    rate ^ 2 * ((1 / 2 : Rational) ^ observedDepth * (1 / 2 : Rational) ^ observedDepth) by ring1).trans_lt paid

/-- A shared squared denominator floor follows from each original face's retained crossing. -/
private def admittedFloors (initial : CurvatureReading prepared depth firstClock quarter)
    (index : Fin prepared.flat.faceCount) : Rational :=
  (initial.faces.get index).1.spatialPeriodFloor quarter

/-- The original crossing and common quarter grid give every retained face a positive floor. -/
private theorem admittedFloors_pos (initial : CurvatureReading prepared depth firstClock quarter)
    (index : Fin prepared.flat.faceCount) : 0 < initial.admittedFloors index :=
  (initial.faces.get index).1.spatialPeriodFloor_pos quarter

/-- Compute the whole-mesh comparison rate from the original face certificates. -/
public def spatialRateOfAdmission (initial : CurvatureReading prepared depth firstClock quarter) : Rational :=
  initial.spatialRate initial.admittedFloors initial.admittedFloors_pos

/-- The original admitted geometry pays spatial refinement without a supplied denominator estimate. -/
public theorem spatialGap_le_ofAdmission (initial : CurvatureReading prepared depth firstClock quarter)
    (extra lastClock : Nat) (earlyDeep : depth ≤ firstClock) (lateDeep : depth ≤ lastClock) :
    ratAbs (initial.value - (initial.refineSpatial extra lastClock).value) ≤
      initial.spatialRateOfAdmission * (1 / 2 : Rational) ^ depth := by
  apply initial.spatialGap_le extra lastClock initial.admittedFloors initial.admittedFloors_pos earlyDeep lateDeep
  · intro index row column cell member
    exact ((initial.faces.get index).2.sampleAt row column).spatialPeriodFloor_le member
  · intro index row column cell member
    let refined := initial.refineSpatial extra lastClock
    have same : (refined.faces.get index).1.spatialPeriodFloor quarter = initial.admittedFloors index :=
      congrArg (fun entry => entry.1.spatialPeriodFloor quarter) (initial.refineSpatial_get extra lastClock index)
    have paid := ((refined.faces.get index).2.sampleAt row column).spatialPeriodFloor_le member
    exact same.ge.trans paid

/-- Choose the spatial depth from the original certificates and a rational accuracy. -/
public def spatialDepthForAdmission (initial : CurvatureReading prepared depth firstClock quarter)
    (accuracy : Rational) : Nat :=
  initial.spatialDepthFor initial.admittedFloors initial.admittedFloors_pos accuracy

/-- At sufficient depth the whole normalized reading and its actual refinement meet the accuracy request. -/
public theorem spatialGap_lt_ofAdmission (initial : CurvatureReading prepared depth firstClock quarter)
    (extra lastClock : Nat) (earlyDeep : depth ≤ firstClock) (lateDeep : depth ≤ lastClock)
    {accuracy : Rational} (accuracyPositive : 0 < accuracy)
    (enough : initial.spatialDepthForAdmission accuracy ≤ depth) :
    ratAbs (initial.value - (initial.refineSpatial extra lastClock).value) < accuracy :=
  (initial.spatialGap_le_ofAdmission extra lastClock earlyDeep lateDeep).trans_lt
    (initial.spatialAllowance_lt initial.admittedFloors initial.admittedFloors_pos accuracyPositive enough)

/-- Every original face supplies one squared denominator floor for all auxiliary grids. -/
private def uniformFloors (initial : CurvatureReading prepared depth firstClock quarter)
    (index : Fin prepared.flat.faceCount) : Rational :=
  (initial.faces.get index).1.uniformSpatialPeriodFloor

/-- Each uniform floor comes from the admitted geometry of the same indexed face. -/
private theorem uniformFloors_pos (initial : CurvatureReading prepared depth firstClock quarter)
    (index : Fin prepared.flat.faceCount) : 0 < initial.uniformFloors index :=
  (initial.faces.get index).1.uniformSpatialPeriodFloor_pos

/-- The original indexed sum of face rates has nonnegative sign. -/
private theorem spatialRateNumerator_nonnegative (initial : CurvatureReading prepared depth firstClock quarter)
    (floors : Fin prepared.flat.faceCount → Rational) (positive : ∀ index, 0 < floors index) :
    0 ≤ initial.spatialRateNumerator floors positive := by
  unfold spatialRateNumerator
  rw [sumFinBalanced_eq]
  refine (sumFin_zero (n := prepared.flat.faceCount)).symm.trans_le (sumFin_le (fun index => ?_))
  let found := initial.faces.get index
  let variation := weightedVariation (weightedInputRadiusSq found.2.jet) (floors index)
    (weightedInputRadiusSq_nonneg found.2.jet) (positive index)
  exact (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel)
    (Arithmetic.mul_nonneg_direct variation.rate_nonnegative (weightedInputRateSq_nonneg found.2.jet))).le

/-- The same normalized whole-mesh spatial rate is valid on every shared auxiliary grid. -/
public def uniformSpatialRate (initial : CurvatureReading prepared depth firstClock quarter) : Rational :=
  initial.spatialRateNumerator initial.uniformFloors initial.uniformFloors_pos / 4

/-- The spatial total sums the actual uniform contribution of each original indexed face. -/
public theorem uniformSpatialRate_eq (initial : CurvatureReading prepared depth firstClock quarter) :
    initial.uniformSpatialRate = (sumFin (fun index : Fin prepared.flat.faceCount =>
      let found := initial.faces.get index
      let variation := found.1.prepareUniformSpatialVariation found.2.jet
      spatialVariationRate variation.rate (weightedInputRateSq found.2.jet))) / 4 := by
  unfold uniformSpatialRate spatialRateNumerator
  dsimp only
  rw [sumFinBalanced_eq]
  apply congrArg (fun value : Rational => value / 4)
  apply sumFin_congr
  intro index
  rw [FaceLift.prepareUniformSpatialVariation_eq]
  rfl

/-- The original signed mesh comparison uses a nonnegative uniform spatial rate. -/
public theorem uniformSpatialRate_nonneg (initial : CurvatureReading prepared depth firstClock quarter) :
    0 ≤ initial.uniformSpatialRate :=
  Field.div_nonneg_direct
    (initial.spatialRateNumerator_nonnegative initial.uniformFloors initial.uniformFloors_pos)
    (by decide +kernel)

/-- The indexed original lifts and jets determine the uniform spatial rate. -/
public theorem uniformSpatialRate_eq_of_faceJet (initial : CurvatureReading prepared depth firstClock quarter)
    {spatialDepth lastClock : Nat} {next : QuarterPeriod.Quadrature}
    (reading : CurvatureReading prepared spatialDepth lastClock next)
    (same : ∀ index, reading.faceJet index = initial.faceJet index) :
    reading.uniformSpatialRate = initial.uniformSpatialRate := by
  unfold uniformSpatialRate spatialRateNumerator
  dsimp only
  rw [sumFinBalanced_eq, sumFinBalanced_eq]
  apply congrArg (fun value : Rational => value / 4)
  apply sumFin_congr
  intro index
  exact congrArg (fun source => faceRate source.1 source.2.2 source.1.uniformSpatialPeriodFloor
    source.1.uniformSpatialPeriodFloor_pos) (same index)

/-- Changing both finite grids preserves the uniform spatial factor. -/
public theorem uniformSpatialRate_resample (initial : CurvatureReading prepared depth firstClock quarter)
    (spatialDepth lastClock : Nat) (next : QuarterPeriod.Quadrature) :
    (initial.resample spatialDepth lastClock next).uniformSpatialRate = initial.uniformSpatialRate :=
  initial.uniformSpatialRate_eq_of_faceJet _ (initial.resample_faceJet spatialDepth lastClock next)

/-- The uniform spatial factor is unchanged when only the spatial grid is refined. -/
public theorem uniformSpatialRate_refineSpatial (initial : CurvatureReading prepared depth firstClock quarter)
    (extra lastClock : Nat) :
    (initial.refineSpatial extra lastClock).uniformSpatialRate = initial.uniformSpatialRate :=
  initial.uniformSpatialRate_resample (depth + extra) lastClock quarter

/-- The actual full-turn normalization only decreases the uniform spatial rate. -/
private theorem spatialRate_le_uniform (initial : CurvatureReading prepared depth firstClock quarter) :
    initial.spatialRate initial.uniformFloors initial.uniformFloors_pos ≤ initial.uniformSpatialRate :=
  Field.div_le_div_of_nonneg_left_direct
    (initial.spatialRateNumerator_nonnegative initial.uniformFloors initial.uniformFloors_pos)
    (by decide +kernel : (0 : Rational) < 4) quarter.four_le_fullTurnDenominator

/-- Compare spatial refinements of the entire original mesh with a rate uniform in the auxiliary grid.

Both extra clock depths are at least the original spatial depth and include
one extra round for the uniform original frame floor. The exact same lifts
and both original derivative orders are used on every indexed face.
-/
public theorem spatialGap_le_uniform (initial : CurvatureReading prepared depth firstClock quarter)
    (extra lastClock : Nat) (earlyDeep : max 1 depth ≤ firstClock) (lateDeep : max 1 depth ≤ lastClock) :
    ratAbs (initial.value - (initial.refineSpatial extra lastClock).value) ≤
      initial.uniformSpatialRate * (1 / 2 : Rational) ^ depth := by
  let refined := initial.refineSpatial extra lastClock
  have earlyFloor index row column cell (_member : cell ∈ quarter.cells) :
      initial.uniformFloors index ≤
        (((initial.faces.get index).2.sampleAt row column).periodInput cell.start).denominator ^ 2 :=
    ((initial.faces.get index).2.sampleAt row column).uniformSpatialPeriodFloor_le
      ((le_max_left _ _).trans earlyDeep) cell.start
  have lateFloor index row column cell (_member : cell ∈ quarter.cells) :
      initial.uniformFloors index ≤
        (((refined.faces.get index).2.sampleAt row column).periodInput cell.start).denominator ^ 2 := by
    have same : (refined.faces.get index).1.uniformSpatialPeriodFloor = initial.uniformFloors index :=
      congrArg (fun entry => entry.1.uniformSpatialPeriodFloor) (initial.refineSpatial_get extra lastClock index)
    exact same.ge.trans (((refined.faces.get index).2.sampleAt row column).uniformSpatialPeriodFloor_le
      ((le_max_left _ _).trans lateDeep) cell.start)
  have original := initial.spatialGap_le extra lastClock initial.uniformFloors initial.uniformFloors_pos
    ((le_max_right _ _).trans earlyDeep) ((le_max_right _ _).trans lateDeep) earlyFloor lateFloor
  exact original.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct initial.spatialRate_le_uniform
    (Arithmetic.pow_nonneg_direct (by decide +kernel) _))

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
