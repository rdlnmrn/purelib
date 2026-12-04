module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Auxiliary
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Spatial
import Purelib.Algebra.FiniteSum.Fin.Balanced
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Vector.Dependent.Parallel
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialFloor
import Purelib.Data.Nat.Order
import Purelib.Tactic.Ring

/-! # Joint refinement of the original spatial and auxiliary mesh readings -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open FaceLift (weightedInputRateSq)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFinBalanced sumFinBalanced_eq)
open Purelib.Data.Nat.Order (le_max_left)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {depth firstClock : Nat} {quarter : QuarterPeriod.Quadrature}

/-- Pay the joint difference with a bound for the original auxiliary refinement. -/
private theorem jointGap_le_of (initial : CurvatureReading prepared depth firstClock quarter)
    (extra lastClock : Nat) (next : QuarterPeriod.Quadrature)
    (earlyDeep : max 1 depth ≤ firstClock) (lateDeep : max 1 depth ≤ lastClock) {allowance : Rational}
    (paid :
      let refined := initial.refineSpatial extra lastClock
      ratAbs (refined.value - (refined.withQuarter next).value) ≤ allowance) :
    let refined := initial.refineSpatial extra lastClock
    ratAbs (initial.value - (refined.withQuarter next).value) ≤
      initial.uniformSpatialRate * (1 / 2 : Rational) ^ depth + allowance := by
  let refined := initial.refineSpatial extra lastClock
  let final := refined.withQuarter next
  have separated : initial.value - final.value =
      (initial.value - refined.value) + (refined.value - final.value) := by ring1
  change ratAbs (initial.value - final.value) ≤ _
  rw [separated]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct (initial.spatialGap_le_uniform extra lastClock earlyDeep lateDeep) paid)

/-- Compare joint spatial and auxiliary refinements using the actual retained quarter allowances. -/
public theorem jointGap_le (initial : CurvatureReading prepared depth firstClock quarter)
    (extra lastClock : Nat) (next : QuarterPeriod.Quadrature)
    (earlyDeep : max 1 depth ≤ firstClock) (lateDeep : max 1 depth ≤ lastClock) :
    let refined := initial.refineSpatial extra lastClock
    ratAbs (initial.value - (refined.withQuarter next).value) ≤
      initial.uniformSpatialRate * (1 / 2 : Rational) ^ depth +
        sumFin (fun index : Fin prepared.flat.faceCount => (refined.faces.get index).2.withQuarterAllowance next) :=
  initial.jointGap_le_of extra lastClock next earlyDeep lateDeep
    ((initial.refineSpatial extra lastClock).withQuarter_value_sub_le next)

/-- Changing the auxiliary grid keeps each original face and its derivative orders. -/
public theorem withQuarter_faceJet (initial : CurvatureReading prepared depth firstClock quarter)
    (next : QuarterPeriod.Quadrature) (index : Fin prepared.flat.faceCount) :
    (initial.withQuarter next).faceJet index = initial.faceJet index := by
  unfold faceJet
  rw [initial.withQuarter_get next index]
  let found := initial.faces.get index
  exact congrArg (Sigma.mk found.1) (found.2.withQuarter_jet next)

/-- The uniform spatial rate uses the original indexed lifts and is independent of the quarter grid. -/
public theorem uniformSpatialRate_withQuarter (initial : CurvatureReading prepared depth firstClock quarter)
    (next : QuarterPeriod.Quadrature) :
    (initial.withQuarter next).uniformSpatialRate = initial.uniformSpatialRate :=
  initial.uniformSpatialRate_eq_of_faceJet _ (initial.withQuarter_faceJet next)

/-- The indexed original lifts and jets determine the uniform auxiliary rate. -/
private theorem uniformQuarterRate_eq_of_faceJet (initial : CurvatureReading prepared depth firstClock quarter)
    {spatialDepth lastClock : Nat} {next : QuarterPeriod.Quadrature}
    (reading : CurvatureReading prepared spatialDepth lastClock next)
    (same : ∀ index, reading.faceJet index = initial.faceJet index) :
    reading.uniformQuarterRate = initial.uniformQuarterRate := by
  rw [reading.uniformQuarterRate_eq, initial.uniformQuarterRate_eq]
  apply sumFin_congr
  intro index
  exact congrArg (fun source => FaceLift.CurvatureObservation.uniformQuarterRate
    (source.1.prepareUniformSpatialVariation source.2.2)) (same index)

/-- Resampling neither original lifts nor jets changes the comparison rate for the quarter grid. -/
public theorem uniformQuarterRate_resample (initial : CurvatureReading prepared depth firstClock quarter)
    (spatialDepth lastClock : Nat) (next : QuarterPeriod.Quadrature) :
    (initial.resample spatialDepth lastClock next).uniformQuarterRate = initial.uniformQuarterRate :=
  initial.uniformQuarterRate_eq_of_faceJet _ (initial.resample_faceJet spatialDepth lastClock next)

/-- The same original faces and cached derivative orders retain the uniform auxiliary rate. -/
public theorem uniformQuarterRate_refineSpatial (initial : CurvatureReading prepared depth firstClock quarter)
    (extra lastClock : Nat) :
    (initial.refineSpatial extra lastClock).uniformQuarterRate = initial.uniformQuarterRate :=
  initial.uniformQuarterRate_eq_of_faceJet _ (initial.refineSpatial_faceJet extra lastClock)

/-- Changing the auxiliary grid alone preserves its uniform comparison rate. -/
public theorem uniformQuarterRate_withQuarter (initial : CurvatureReading prepared depth firstClock quarter)
    (next : QuarterPeriod.Quadrature) :
    (initial.withQuarter next).uniformQuarterRate = initial.uniformQuarterRate :=
  initial.uniformQuarterRate_eq_of_faceJet _ (initial.withQuarter_faceJet next)

/-- Reading both new grids directly has the signed value of a spatial refinement and quarter replay. -/
public theorem refineSpatial_withQuarter_value (initial : CurvatureReading prepared depth firstClock quarter)
    (extra lastClock : Nat) (next : QuarterPeriod.Quadrature) :
    ((initial.refineSpatial extra lastClock).withQuarter next).value =
      (initial.resample (depth + extra) lastClock next).value := by
  let refined := initial.refineSpatial extra lastClock
  rw [(refined.withQuarter next).value_eq, (initial.resample (depth + extra) lastClock next).value_eq]
  apply sumFin_congr
  intro index
  rw [refined.withQuarter_get next index, initial.refineSpatial_get extra lastClock index,
    initial.resample_get (depth + extra) lastClock next index]
  let found := initial.faces.get index
  exact found.1.observeCurvatureWith_withQuarter_value found.2.jet (depth + extra) lastClock quarter next

/-- The same indexed original face jets give the same value on any common set of grids. -/
public theorem resample_value_eq_of_faceJet (initial : CurvatureReading prepared depth firstClock quarter)
    {spatialDepth lastClock : Nat} {next : QuarterPeriod.Quadrature}
    (reading : CurvatureReading prepared spatialDepth lastClock next)
    (same : ∀ index, reading.faceJet index = initial.faceJet index)
    (targetDepth targetClock : Nat) (target : QuarterPeriod.Quadrature) :
    (reading.resample targetDepth targetClock target).value =
      (initial.resample targetDepth targetClock target).value := by
  rw [(reading.resample targetDepth targetClock target).value_eq,
    (initial.resample targetDepth targetClock target).value_eq]
  apply sumFin_congr
  intro index
  rw [reading.resample_get targetDepth targetClock target index, initial.resample_get targetDepth targetClock
    target index]
  exact congrArg (fun source => (source.1.observeCurvatureWith source.2.2 targetDepth targetClock target).value)
    (same index)

/-- Direct sampling of a resampled reading gives the same signed value as using its original face bank. -/
public theorem resample_resample_value (initial : CurvatureReading prepared depth firstClock quarter)
    (spatialDepth lastClock : Nat) (next : QuarterPeriod.Quadrature)
    (targetDepth targetClock : Nat) (target : QuarterPeriod.Quadrature) :
    ((initial.resample spatialDepth lastClock next).resample targetDepth targetClock target).value =
      (initial.resample targetDepth targetClock target).value :=
  initial.resample_value_eq_of_faceJet _ (initial.resample_faceJet spatialDepth lastClock next)
    targetDepth targetClock target

/-- Prepare the two independent whole-mesh rates with one weighted variation per original face.

The ordered pair retains the normalized spatial factor and the auxiliary
factor. Independent original faces are prepared in joined blocks and
both totals satisfy their original individual readers.
-/
public def uniformRates (initial : CurvatureReading prepared depth firstClock quarter) :
    {rates : Rational × Rational //
      rates.1 = initial.uniformSpatialRate ∧ rates.2 = initial.uniformQuarterRate} := by
  let contributions := fun index : Fin prepared.flat.faceCount =>
    let found := initial.faces.get index
    let variation := found.1.prepareUniformSpatialVariation found.2.jet
    (spatialVariationRate variation.rate (weightedInputRateSq found.2.jet),
      FaceLift.CurvatureObservation.uniformQuarterRate variation)
  let saved := DependentVector.ofFnParallel contributions
  have saved_get (index : Fin prepared.flat.faceCount) : saved.get index = contributions index := by
    unfold saved
    rw [DependentVector.ofFnParallel_eq]
    exact DependentVector.ofFn_get _ _
  let spatial := fun index => (saved.get index).1
  let auxiliary := fun index => (saved.get index).2
  refine ⟨⟨sumFinBalanced spatial / 4, sumFinBalanced auxiliary⟩, ?_, ?_⟩
  · change sumFinBalanced spatial / 4 = _
    rw [initial.uniformSpatialRate_eq, sumFinBalanced_eq]
    apply congrArg (fun value : Rational => value / 4)
    apply sumFin_congr
    intro index
    exact congrArg Prod.fst (saved_get index)
  · change sumFinBalanced auxiliary = _
    rw [initial.uniformQuarterRate_eq, sumFinBalanced_eq]
    apply sumFin_congr
    intro index
    exact congrArg Prod.snd (saved_get index)

/-- The actual joint refinement is paid by two geometric rates from the original mesh.

The spatial allowance is independent of the quarter depths. The auxiliary
allowance is independent of the original and refined spatial depths.
-/
public theorem jointGap_le_uniform (initial : CurvatureReading prepared depth firstClock quarter)
    (extra lastClock : Nat) (next : QuarterPeriod.Quadrature)
    (earlyDeep : max 1 depth ≤ firstClock) (lateDeep : max 1 depth ≤ lastClock) :
    let refined := initial.refineSpatial extra lastClock
    ratAbs (initial.value - (refined.withQuarter next).value) ≤
      initial.uniformSpatialRate * (1 / 2 : Rational) ^ depth +
        initial.uniformQuarterRate * ((1 / 2 : Rational) ^ quarter.depth + (1 / 2 : Rational) ^ next.depth) := by
  have auxiliary := (initial.refineSpatial extra lastClock).withQuarter_value_sub_le_uniform next
    ((le_max_left _ _).trans lateDeep)
  rw [initial.uniformQuarterRate_refineSpatial] at auxiliary
  exact initial.jointGap_le_of extra lastClock next earlyDeep lateDeep auxiliary

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
