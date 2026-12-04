module

public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Data.List.Map
import Purelib.Integration.Polynomial.Gaussian.Cell.Bounds
import Purelib.Tactic.Ring

/-!
# Zero-source payment for original finite paths

Each original cell pays its own displaced coefficient on the whole unit
interval. The ordered sample sum uses the actual occurrence count and the
original aggregate allowance, including empty and repeated cells.
-/

public section

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Program
open Purelib.Riemann.Periods

/-- Every original cell pays its own displaced polynomial throughout its unit interval. -/
abbrev AdmitsZero (program : RefinementProgram) : Prop :=
  ∀ stage cell, cell ∈ (program.model stage).cells →
    ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      Canonical.normSq (cell.displacement * Evaluation.eval cell.polynomial ⟨parameter, 0⟩) ≤
        cell.weightedAllowance

namespace AdmitsZero

/-- The finite sum of the cell payments is twice the original total allowance. -/
private theorem payment_sum (cells : List CellModel) :
    Squares.coordinateSum (cells.map (fun cell => 2 * cell.weightedAllowance)) =
      2 * (PathModel.mk cells).totalWeightedAllowance := by
  induction cells with
  | nil => change (0 : Rational) = 2 * 0; ring1
  | cons cell tail ih =>
      rewrite [PathModel.totalWeightedAllowance_cons]
      change 2 * cell.weightedAllowance +
        Squares.coordinateSum (tail.map (fun cell => 2 * cell.weightedAllowance)) =
          2 * (cell.weightedAllowance + (PathModel.mk tail).totalWeightedAllowance)
      rewrite [ih]
      ring1

/-- Whole-cell payments bound the original ordered path sample by twice its aggregate allowance. -/
theorem aggregate_sample_le {program : RefinementProgram} (admitted : program.AdmitsZero) (stage : Nat) :
    Canonical.normSq (program.model stage).integralSample ≤ 2 * (program.model stage).aggregateAllowance := by
  let cells := (program.model stage).cells
  have sumBound := Norm.Sum.Bounds.normSum_map_le cells (fun cell => cell.integralSample)
    (fun cell => 2 * cell.weightedAllowance) (by
      intro cell member
      rewrite [Norm.Basic.normSq_eq_canonical]
      exact cell.integralSample_normSq_le cell.weightedAllowance (admitted stage cell member))
  have sumNorm := Norm.Sum.Basic.normSq_gaussianSum_le (cells.map (fun cell => cell.integralSample))
  rewrite [Data.List.Map.length_map] at sumNorm
  have result := sumNorm.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct sumBound
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le cells.length)))
  rewrite [payment_sum] at result
  change Canonical.normSq (Norm.Sum.Basic.gaussianSum (cells.map (fun cell => cell.integralSample))) ≤
    (cells.length : Rational) * (2 * (PathModel.mk cells).totalWeightedAllowance) at result
  rewrite [(program.model stage).integralSample_eq_gaussianSum]
  change _ ≤ 2 * ((cells.length : Rational) * (PathModel.mk cells).totalWeightedAllowance)
  exact result.trans_eq (by ring1)

/-- The same original path sample is paid by twice its program's geometric allowance. -/
theorem sample_le {program : RefinementProgram} (admitted : program.AdmitsZero) (stage : Nat) :
    Canonical.normSq (program.model stage).integralSample ≤ quarterRadius (2 * program.errorScale) stage := by
  exact ((admitted.aggregate_sample_le stage).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (program.modelAllowance_le stage) (by decide))).trans_eq (by
      rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]; ring1)

/-- Compare the supplied original output and geometric observation with coherent zero.

The per-cell payments use the same stage models and ordered samples as both
supplied observations. The comparison makes no claim that a finite sample is zero.
-/
def output_zero_ofObservations {program : RefinementProgram} (admitted : program.AdmitsZero)
    (output : CoherentNamed) (geometric : GeometricApproximation)
    (outputOriginal : output = program.output) (geometricOriginal : geometric = program.geometric) :
    Equivalence.NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name := by
  have nonnegative : 0 ≤ 2 * program.errorScale :=
    Arithmetic.mul_nonneg_direct (by decide) program.errorScale_nonneg
  have paid (stage : Nat) : Norm.Basic.normSq (geometric.sample stage -
      (GeometricApproximation.exact 0).sample stage) ≤ quarterRadius (2 * program.errorScale) stage := by
    rewrite [geometricOriginal, RefinementProgram.geometric_sample, GeometricApproximation.exact_sample,
      Data.Gaussian.Basic.sub_zero, Norm.Basic.normSq_eq_canonical]
    exact admitted.sample_le stage
  exact (Comparison.output_equivalent_geometric_ofObservations program output geometric
    outputOriginal geometricOriginal).trans
      ((Comparison.geometricNamed_equivalent_of_samples_close geometric (GeometricApproximation.exact 0)
        (2 * program.errorScale) nonnegative paid).trans
          (Geometric.Coherent.Comparison.geometricExact_equivalent_exact 0))

end AdmitsZero
end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram
