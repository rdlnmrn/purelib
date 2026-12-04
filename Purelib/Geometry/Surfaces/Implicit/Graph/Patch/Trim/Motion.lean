module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Differential
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Geometry.Surfaces.Implicit.Graph.Sample
import Purelib.Tactic.Ring

/-! # Exact motion on the two original implicit equations -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_mul_direct)
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}

/-- Coordinate secants can be summed in the original clock, solve and graph height order. -/
private theorem coordinatePairing_clock (normal : Fin 3) (clock : Bool) (delta factors : Fin 3 → Rational) :
    SecantRanges.coordinatePairing delta factors =
      delta (Trim.clockAxis normal clock) * factors (Trim.clockAxis normal clock) +
      delta (Trim.solvingAxis normal clock) * factors (Trim.solvingAxis normal clock) +
      delta normal * factors normal := by
  rw [pairing_graph]
  let axes := graphAxes normal
  cases clock
  · change delta axes.t * factors axes.t + delta axes.r * factors axes.r + delta normal * factors normal =
      delta axes.r * factors axes.r + delta axes.t * factors axes.t + delta normal * factors normal
    ring1
  · rfl

/-- Recover both transverse steps and the original graph residual in the actual trim increment.

Three exact coordinate secants for each original polynomial are summed in
the original clock, solve and height order. Eliminating the height uses
the original admitted common normal factor. Both remaining trim factors
lie in the same checked graph-trim slope intervals as the derivatives.
-/
public theorem trim_clock_factors (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    (clock : Bool) {first last : Fin 3 → Rational} (firstInside : box.Contains first)
    (lastInside : box.Contains last) :
    let along := Trim.clockAxis normal clock
    let solve := Trim.solvingAxis normal clock
    ∃ alongSlope solveSlope residual, (patch.trimSlopeRange ranges along).Contains alongSlope ∧
      (patch.trimSlopeRange ranges solve).Contains solveSlope ∧
      (patch.trimResidualRange ranges).Contains residual ∧
      trim.eval last - trim.eval first = (last along - first along) * alongSlope +
        (last solve - first solve) * solveSlope + (equation.eval last - equation.eval first) * residual := by
  let along := Trim.clockAxis normal clock
  let solve := Trim.solvingAxis normal clock
  let dx := last along - first along
  let dy := last solve - first solve
  let dz := last normal - first normal
  obtain ⟨f, fInside, fRead⟩ := patch.tests.secants.coordinateFactors firstInside lastInside
  obtain ⟨g, gInside, gRead⟩ := ranges.coordinateFactors firstInside lastInside
  let alongTop := g along * f normal - f along * g normal
  let solveTop := g solve * f normal - f solve * g normal
  let alongSlope := alongTop / f normal
  let solveSlope := solveTop / f normal
  let residual := g normal / f normal
  have fInvariant : equation.eval last - equation.eval first = dx * f along + dy * f solve + dz * f normal :=
    fRead.trans (coordinatePairing_clock normal clock _ f)
  have gInvariant : trim.eval last - trim.eval first = dx * g along + dy * g solve + dz * g normal :=
    gRead.trans (coordinatePairing_clock normal clock _ g)
  refine ⟨alongSlope, solveSlope, residual, patch.trimSlopeRange_contains ranges along
    (fInside along) (fInside normal) (gInside along) (gInside normal), patch.trimSlopeRange_contains ranges solve
    (fInside solve) (fInside normal) (gInside solve) (gInside normal), patch.trimResidualRange_contains ranges
    (fInside normal) (gInside normal), ?_⟩
  have pivot := patch.orientation.ne_zero (fInside normal)
  have alongClear : alongSlope * f normal = alongTop := Fraction.Field.div_mul_cancel_of_ne _ _ pivot
  have solveClear : solveSlope * f normal = solveTop := Fraction.Field.div_mul_cancel_of_ne _ _ pivot
  have residualClear : residual * f normal = g normal := Fraction.Field.div_mul_cancel_of_ne _ _ pivot
  change trim.eval last - trim.eval first = dx * alongSlope + dy * solveSlope +
    (equation.eval last - equation.eval first) * residual
  apply Fraction.Field.mul_right_cancel_of_ne pivot
  calc
    _ = dx * alongTop + dy * solveTop + (equation.eval last - equation.eval first) * g normal := by
      rw [fInvariant, gInvariant]
      unfold alongTop solveTop
      ring1
    _ = _ := by
      rw [show (dx * alongSlope + dy * solveSlope + (equation.eval last - equation.eval first) * residual) *
        f normal = dx * (alongSlope * f normal) + dy * (solveSlope * f normal) +
        (equation.eval last - equation.eval first) * (residual * f normal) by ring1,
        alongClear, solveClear, residualClear]

/-- A strict original trim slope controls motion in the solved coordinate at finite physical tags.

Motion along the original boundary clock is charged to the other
retained trim slope. The actual differences of both original equation
readings account for finite height and trim bracket residuals.
-/
public theorem abs_trim_solve_step_le (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    (clock : Bool) (signed : StrictSign (patch.trimSlopeRange ranges (Trim.solvingAxis normal clock)))
    {first last : Fin 3 → Rational} (firstInside : box.Contains first) (lastInside : box.Contains last) :
    let along := Trim.clockAxis normal clock
    let solve := Trim.solvingAxis normal clock
    Fraction.abs (last solve - first solve) ≤
      (Fraction.abs (trim.eval last - trim.eval first) +
        Fraction.abs (last along - first along) * (patch.trimSlopeRange ranges along).magnitude +
        Fraction.abs (equation.eval last - equation.eval first) * (patch.trimResidualRange ranges).magnitude) /
        signed.margin := by
  let along := Trim.clockAxis normal clock
  let solve := Trim.solvingAxis normal clock
  let dx := last along - first along
  let dy := last solve - first solve
  let df := equation.eval last - equation.eval first
  let dg := trim.eval last - trim.eval first
  obtain ⟨u, v, residual, uInside, vInside, residualInside, read⟩ :=
    patch.trim_clock_factors ranges clock firstInside lastInside
  change dg = dx * u + dy * v + df * residual at read
  have isolate : dy * v = dg + -(dx * u) + -(df * residual) := by
    rw [read]
    ring1
  apply (Field.le_div_iff_pos signed.margin_pos).2
  calc
    _ ≤ Fraction.abs (dy * v) := by
      rw [abs_mul_direct]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct (signed.margin_le_abs vInside)
        (Arithmetic.abs_nonneg_direct dy)
    _ ≤ Fraction.abs dg + Fraction.abs (dx * u) + Fraction.abs (df * residual) := by
      rw [isolate]
      have triangle := (abs_add_le_direct (dg + -(dx * u)) (-(df * residual))).trans
        (Arithmetic.add_le_add_direct (abs_add_le_direct dg (-(dx * u))) le_rfl)
      rw [Bounds.Abs.abs_neg_direct, Bounds.Abs.abs_neg_direct] at triangle
      exact triangle
    _ ≤ _ := by
      rw [abs_mul_direct, abs_mul_direct]
      exact Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct le_rfl
          (Arithmetic.mul_le_mul_of_nonneg_left_direct (Bounds.abs_le_magnitude uInside)
            (Arithmetic.abs_nonneg_direct dx)))
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Bounds.abs_le_magnitude residualInside)
          (Arithmetic.abs_nonneg_direct df))

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
