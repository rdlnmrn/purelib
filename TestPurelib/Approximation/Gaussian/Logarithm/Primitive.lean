module

import Purelib.Approximation.Gaussian.Logarithm.Chart.Primitive
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm
import Purelib.Integration.Program.Gaussian.Name
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Literal

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Actual anchored-logarithm primitive and circle-kernel regressions

The nontrivial original endpoint is a point on the original circle. The
supplied exact chart retains its original correction, reduction guard and
Horner samples. Genuine source-stage integration cells read those samples,
while their actual derivatives admit the same original turning differential.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.Primitive

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Logarithm.Chart.Exact
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.RationalFunctions.Curve.Canonical

/-- The original endpoint is the actual finite unit-circle point at parameter one third. -/
private def terminalPoint : Canonical := (Circle.circle 1).point (1 / 3)

/-- The actual original endpoint has the rational unit-circle coordinates four fifths and three fifths. -/
private theorem terminalPoint_eq : terminalPoint = (⟨4 / 5, 3 / 5⟩ : Canonical) := by decide

/-- The actual original endpoint has a retained unit-factor chart with its original exact-zero correction. -/
private def terminalChart : Chart (Named.exact terminalPoint) :=
  Chart.ofBounds (Named.exact terminalPoint) 1 1 (by decide)
    (by
      intro state point possible
      change point = terminalPoint at possible
      subst point
      rw [terminalPoint_eq]
      decide)
    (by
      intro numerator denominator numeratorPossible denominatorPossible
      change numerator = terminalPoint at numeratorPossible
      change denominator = terminalPoint at denominatorPossible
      subst numerator
      subst denominator
      rw [terminalPoint_eq]
      decide)
    (Named.exact 0)

/-- The original terminal chart is anchored by the original automatic exponential certificate at exact zero. -/
private def terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact terminalPoint) where
  chart := terminalChart
  certificate :=
    { factor_ne_zero := by change (1 : Canonical) ≠ 0; decide
      correction_exponential := by
        change Equivalence.NamedEquivalent
          (Exponential.Progressive.Range.Name.named (Named.exact 0))
          (Named.exact 1)
        exact Exponential.Progressive.Range.Exact.automaticExp_zero }
  correctionCoherent := by
    change Approximation.Gaussian.Process.Coherence.Basic.Coherent
      (Named.exact 0).process
    exact Approximation.Gaussian.Process.Coherence.Basic.Coherent.exact 0

/-- The retained coordinate cache connects the actual original exact-chart reduced inputs. -/
private def coordinate := Spatial.Coordinate.build
  (Reconstruction.exactReducedValue 1 Chart.Anchor.Unit.exactOneAnchor.chart)
  (Reconstruction.exactReducedValue terminalPoint terminal.chart)

/-- Each requested original finite source stage retains its actual derivative and integration cell once. -/
private def stages (depth : Nat) : Local.Primitive.Stage coordinate depth :=
  Local.Primitive.Stage.build coordinate depth

/-- The original endpoint reductions read the actual zero and one-third imaginary coordinates. -/
theorem original_reduced_endpoints :
    Reconstruction.exactReducedValue 1 Chart.Anchor.Unit.exactOneAnchor.chart = 0 ∧
    Reconstruction.exactReducedValue terminalPoint terminal.chart = (⟨0, 1 / 3⟩ : Canonical) := by
  constructor
  · change (1 * (1 : Canonical) - 1) / (1 * 1 + 1) = 0
    decide
  · exact Circle.exactReducedValue (1 / 3) terminal.chart rfl

/-- The depth-one original cell integral is the actual Horner increment, not an assigned winding value. -/
theorem original_integral_value : (stages 1).pullback.model.integralSample =
    (⟨0, Rat.Fraction.Literal.rationalLiteral 52 81 (by decide)⟩ : Canonical) := by
  rw [(stages 1).integralSample, original_reduced_endpoints.1, original_reduced_endpoints.2]
  rw [← Local.Polynomial.eval_localLog, ← Local.Polynomial.eval_localLog]
  have table : Local.Polynomial.localLog 1 = ⟨[0, 2, 0, 2 / 3]⟩ := by decide
  rw [table]
  apply Gaussian.Basic.ext
  · decide
  · change (2 * (1 / 3 : Rational) - (1 / 3) * ((1 / 3) * ((2 / 3) * (1 / 3)))) - 0 =
        Rat.Fraction.Literal.rationalLiteral 52 81 (by decide)
    decide

/-- The retained actual source derivative has its exact nonzero finite error against the Cayley kernel. -/
theorem original_derivative_error :
    (stages 1).derivative.eval (⟨0, 1 / 3⟩ : Canonical) -
      2 / (1 - (⟨0, 1 / 3⟩ : Canonical) ^ 2) =
      (⟨Rat.Fraction.Literal.rationalLiteral (-1) 45 (by decide), 0⟩ : Canonical) := by
  rw [(stages 1).derivative_eval, Circle.cayley_kernel]
  have table : Local.Polynomial.evenGeometric 1 = ⟨[2, 0, 2]⟩ := by decide
  rw [table]
  apply Gaussian.Basic.ext
  · change (2 - (1 / 3 : Rational) * ((1 / 3) * 2)) - 2 / (1 + (1 / 3) ^ 2) =
        Rat.Fraction.Literal.rationalLiteral (-1) 45 (by decide)
    decide
  · decide

/-- The genuine refinement program consumes the same retained original source cell. -/
theorem original_program_cache (depth : Nat) :
    (Local.Primitive.program stages
      (Reconstruction.exactReducedValue_disk 1 Chart.Anchor.Unit.exactOneAnchor.chart)
      (Reconstruction.exactReducedValue_disk terminalPoint terminal.chart)).model depth =
        (stages depth).path := rfl

/-- The actual anchored-output primitive edge retains the supplied original source-stage integration program. -/
private def anchoredEdge := Chart.Primitive.edge 1 terminalPoint Chart.Anchor.Unit.exactOneAnchor terminal coordinate
  stages (Equivalence.NamedEquivalent.refl (Named.exact 0))

/-- The actual original anchored outputs receive the finite source-model endpoint comparison. -/
def original_anchored_FTC : Equivalence.NamedEquivalent anchoredEdge.program.output.name
    (Integration.Path.Primitive.primitiveDifference Chart.Anchor.Unit.exactOneAnchor.output terminal.output).name :=
  anchoredEdge.integral_eq_difference

/-- The same original source stage admits the supplied original circle tangent's turning form. -/
theorem original_circle_eta : Gaussian.Norm.Basic.normSq
    ((stages 1).derivative.eval (⟨0, 1 / 3⟩ : Canonical) * Gaussian.Constants.imaginaryUnit -
      (⟨0, 2 / (1 + (1 / 3 : Rational) ^ 2)⟩ : Canonical)) ≤
      quarterRadius 9 1 := by
  have law := Circle.source_derivative_eta (stages 1)
    (RationalFunctions.Curve.RationalCurve.Differential.ofCurve (Circle.circle 1)) (1 / 3) (by decide)
  rw [Circle.unit_turning_pullback] at law
  exact law

/-- The anchored endpoint comparison consumes the same original supplied source cell at each depth. -/
theorem original_anchored_program_cache (depth : Nat) : anchoredEdge.program.model depth = (stages depth).path := by
  unfold anchoredEdge
  exact congrArg (fun program => program.model depth)
    (Chart.Primitive.edge_program 1 terminalPoint Chart.Anchor.Unit.exactOneAnchor terminal coordinate stages
      (Equivalence.NamedEquivalent.refl (Named.exact 0)))

/-- The actual original cell pays its nonzero differential allowance with its retained displacement. -/
theorem original_paid_allowance : (stages 1).path.aggregateAllowance = (1 / 4 : Rational) := by
  rw [(stages 1).path_allowance, original_reduced_endpoints.1, original_reduced_endpoints.2]
  decide

/-- Every point of the actual retained source cell has a paid original differential admission. -/
theorem original_whole_cell (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    Gaussian.Norm.Basic.normSq
      (Polynomial.Ascending.Gaussian.Evaluation.eval (stages 1).pullback.model.polynomial
        (Gaussian.Cast.Path.ofCoordinate parameter) -
        2 / (1 - coordinate.polynomial.eval (Gaussian.Cast.Path.ofCoordinate parameter) ^ 2)) ≤
      (stages 1).pullback.model.localAllowance := by
  rw [coordinate.eval]
  exact (stages 1).cell_differential_error_le
    (Reconstruction.exactReducedValue_disk 1 Chart.Anchor.Unit.exactOneAnchor.chart)
    (Reconstruction.exactReducedValue_disk terminalPoint terminal.chart) parameter lower upper

/-- The actual displaced integration cell admits the original circle kernel with the same parameter Jacobian. -/
theorem original_circle_cell : Gaussian.Norm.Basic.normSq
    ((stages 1).pullback.model.displacement *
      Polynomial.Ascending.Gaussian.Evaluation.eval (stages 1).pullback.model.polynomial
        (Gaussian.Cast.Path.ofCoordinate (1 / 2)) -
      (⟨0, ((1 / 3 : Rational) - 0) * (2 / (1 + (0 + (1 / 2) * ((1 / 3) - 0)) ^ 2))⟩ : Canonical)) ≤
    ((1 / 3 : Rational) - 0) ^ 2 * quarterRadius 9 1 := by
  have law := Circle.source_cell_eta (stages 1)
    (RationalFunctions.Curve.RationalCurve.Differential.ofCurve (Circle.circle 1)) 0 (1 / 3) (1 / 2)
    original_reduced_endpoints.1 original_reduced_endpoints.2 (by decide)
  rw [Circle.unit_turning_pullback] at law
  exact law

end TestPurelib.Approximation.Gaussian.Logarithm.Primitive
