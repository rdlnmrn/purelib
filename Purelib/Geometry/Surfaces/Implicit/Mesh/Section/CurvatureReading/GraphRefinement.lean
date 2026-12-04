module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.GraphTransport
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Geometric
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # A common spatial stage for two independently chosen native graph readings -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_sub_comm_direct)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {baseDepth baseClock : Nat} {baseGrid : QuarterPeriod.Quadrature}
  {firstDepth lastDepth firstClock lastClock : Nat} {firstGrid lastGrid : QuarterPeriod.Quadrature}

/-- Both original native grids are checked against the same admitted spatial stage.

The spatial, crossing and period depths can be chosen independently.
The bound comes from the original dyadic descendants and retained
derivative ranges. Computing its allowance needs no new reading of the
common stage.
-/
public def resamplePairAllowance (initial : CurvatureReading prepared baseDepth baseClock baseGrid)
    (stage : Nat) (firstGrid lastGrid : QuarterPeriod.Quadrature)
    (firstSpace : baseDepth + stage ≤ firstDepth) (lastSpace : baseDepth + stage ≤ lastDepth)
    (firstTime : max 1 (baseDepth + stage) ≤ firstClock) (lastTime : max 1 (baseDepth + stage) ≤ lastClock)
    (firstPeriod : baseGrid.depth + stage ≤ firstGrid.depth) (lastPeriod : baseGrid.depth + stage ≤ lastGrid.depth) :
    {fee : Rational // Fraction.abs ((initial.resample lastDepth lastClock lastGrid).value -
      (initial.resample firstDepth firstClock firstGrid).value) ≤ fee} := by
  let first := (initial.resample firstDepth firstClock firstGrid).value
  let last := (initial.resample lastDepth lastClock lastGrid).value
  let anchor := (initial.geometricStage stage).value
  let rate := initial.prepareGeometricRate
  let allowance := rate.val * (1 / 2 : Rational) ^ stage
  refine ⟨allowance + allowance, ?_⟩
  have allowance_eq : allowance = initial.geometricRate * (1 / 2 : Rational) ^ stage :=
    congrArg (fun value : Rational => value * (1 / 2 : Rational) ^ stage) rate.property
  have firstPaid : Fraction.abs (anchor - first) ≤ allowance := by
    rw [allowance_eq]
    exact initial.geometricStage_resample_le stage firstGrid firstSpace firstTime firstPeriod
  have lastPaid : Fraction.abs (last - anchor) ≤ allowance := by
    rw [allowance_eq]
    exact (abs_sub_comm_direct _ _).le.trans
      (initial.geometricStage_resample_le stage lastGrid lastSpace lastTime lastPeriod)
  change Fraction.abs (last - first) ≤ _
  rw [show last - first = (last - anchor) + (anchor - first) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct lastPaid firstPaid)

/-- Compare two original graph totals with independently refined radial and period grids.

The reference terms keep their own charts, projected Jacobians,
ambient tags and normalizers. Their original native values share the
actual prepared face bank, which supplies the quantitative retagging.
-/
public def GraphComparison.gapOfResamplePair (initial : CurvatureReading prepared baseDepth baseClock baseGrid)
    {firstAttempts : (initial.resample firstDepth firstClock firstGrid).GraphAttempts}
    {lastAttempts : (initial.resample lastDepth lastClock lastGrid).GraphAttempts}
    (before : GraphComparison (initial.resample firstDepth firstClock firstGrid) firstAttempts)
    (after : GraphComparison (initial.resample lastDepth lastClock lastGrid) lastAttempts)
    (stage : Nat) (firstSpace : baseDepth + stage ≤ firstDepth) (lastSpace : baseDepth + stage ≤ lastDepth)
    (firstTime : max 1 (baseDepth + stage) ≤ firstClock) (lastTime : max 1 (baseDepth + stage) ≤ lastClock)
    (firstPeriod : baseGrid.depth + stage ≤ firstGrid.depth) (lastPeriod : baseGrid.depth + stage ≤ lastGrid.depth) :
    {fee : Rational // Fraction.abs (after.value - before.value) ≤ fee} :=
  before.gapOfNative after
    (initial.resamplePairAllowance stage firstGrid lastGrid firstSpace lastSpace firstTime lastTime
      firstPeriod lastPeriod)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
