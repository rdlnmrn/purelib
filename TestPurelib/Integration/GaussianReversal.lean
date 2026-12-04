module

import Purelib.Integration.Polynomial.Gaussian.Cell.Reversal
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Integration.Path.Primitive.Reversal
import Purelib.Integration.Program.Gaussian.Exact
import Purelib.Approximation.Gaussian.Arithmetic.Add

/-!
# Actual parameter reversal of Gaussian integration cells

A nonconstant polynomial and two distinct retained observations exercise
the original coefficient substitution, reversed geometry and observation
order, and unchanged squared allowances.
-/

namespace TestPurelib.Integration.GaussianReversal

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel LocalObservation)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Path.Primitive
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Retain an original nonconstant Gaussian coefficient table. -/
private def polynomial : CoefficientPolynomial := ⟨[⟨2, 0⟩, ⟨1, 1⟩]⟩

/-- Retain an actual first observation with its nonzero real residual. -/
private def first : LocalObservation polynomial 1 where
  parameter := 1 / 3
  integrandReading := ⟨10 / 3, 1 / 3⟩
  error := 1
  decomposition := by decide
  error_le := by decide

/-- Retain an actual second observation with its distinct imaginary residual. -/
private def second : LocalObservation polynomial 1 where
  parameter := 3 / 4
  integrandReading := ⟨11 / 4, -(1 / 4)⟩
  error := ⟨0, -1⟩
  decomposition := by decide
  error_le := by decide

/-- Retain the original oriented cell and both original certified observations. -/
private def cell : CellModel := ⟨⟨2, 1⟩, ⟨5, 3⟩, polynomial, 1, by decide, [first, second]⟩

/-- Compute the actual original coefficient-reversal cache once. -/
private def certificate := CellModel.ReversalCertificate.parameter cell

/-- Adopt the exact reversal cache while transporting every original observation. -/
private def reversed := cell.reverseParameterWith certificate (CellModel.ReversalCertificate.parameter_eval cell)

/-- The reversed cell adopts the exact supplied polynomial cache literally. -/
theorem original_polynomial_cache : reversed.polynomial = certificate.reversedPolynomial := rfl

/-- Every actual parameter reads the original retained polynomial at the reversed original point. -/
theorem original_parameter (parameter : Canonical) :
    Evaluation.eval reversed.polynomial parameter = Evaluation.eval cell.polynomial (1 - parameter) :=
  CellModel.ReversalCertificate.parameter_eval cell parameter

/-- The actual ordered endpoints reverse without replacing their original coordinates. -/
theorem original_endpoints : reversed.start = cell.finish ∧ reversed.finish = cell.start := ⟨rfl, rfl⟩

/-- Both original observations survive in reversed order at complementary parameters with their original data. -/
theorem original_observations : reversed.observations.map
    (fun observation => (observation.parameter, observation.integrandReading, observation.error)) =
      [(1 / 4, (⟨11 / 4, -(1 / 4)⟩ : Canonical), (⟨0, -1⟩ : Canonical)),
       (2 / 3, (⟨10 / 3, 1 / 3⟩ : Canonical), (1 : Canonical))] := by decide

/-- The original and reversed displacement-weighted allowances are the same exact positive rational. -/
theorem original_allowances : cell.weightedAllowance = 13 ∧ reversed.weightedAllowance = 13 := by decide

/-- The actual reversed coefficient integral is the negative original coefficient integral. -/
theorem original_integrals : cell.integralSample = (⟨13 / 2, 13 / 2⟩ : Canonical) ∧
    reversed.integralSample = (⟨-(13 / 2), -(13 / 2)⟩ : Canonical) := by decide

/-- Retain a second different cell occurrence after the observed original cell. -/
private def cellPath : PathModel := ⟨[cell, CellModel.exact ⟨5, 3⟩ ⟨6, 3⟩ ⟨[⟨3, -2⟩]⟩]⟩

/-- The reversed cell word reads the actual second endpoint before the original first endpoint. -/
theorem original_cell_word : cellPath.reverseParameter.cells.map (fun item => (item.start, item.finish)) =
    [((⟨6, 3⟩ : Canonical), (⟨5, 3⟩ : Canonical)), ((⟨5, 3⟩ : Canonical), (⟨2, 1⟩ : Canonical))] := by decide

/-- The nonempty original cell word retains its genuine negative integral and identical aggregate payment. -/
theorem original_cell_sum : cellPath.reverseParameter.integralSample = (⟨-(19 / 2), -(9 / 2)⟩ : Canonical) ∧
    cellPath.reverseParameter.aggregateAllowance = cellPath.aggregateAllowance :=
  ⟨by decide, cellPath.reverseParameter_aggregateAllowance⟩

/-- Retain the exact original nonconstant polynomial source program. -/
private def firstProgram := RefinementProgram.exactPolynomial cell.start cell.finish polynomial

/-- Retain an actual different second source program. -/
private def secondProgram := RefinementProgram.exactPolynomial ⟨5, 3⟩ ⟨6, 3⟩ ⟨[⟨3, -2⟩]⟩

/-- Retain the original seed and an actual first primitive endpoint. -/
private def seed := CoherentNamed.Coherence.exact 0

/-- Retain the first program's actual cumulative primitive endpoint. -/
private def middle := CoherentNamed.add seed firstProgram.output

/-- Retain a distinct operational presentation of the same original joining endpoint. -/
private def overlapMiddle := CoherentNamed.add middle (CoherentNamed.Coherence.exact 0)

/-- Retain an original edge whose endpoint increment is supplied by its original source program. -/
private def firstEdge : PrimitiveEdge seed middle :=
  ⟨firstProgram, increment_eq_primitiveDifference seed firstProgram.output⟩

/-- Retain a genuine nonempty original source path with an operational overlap and two distinct original programs. -/
private def sourcePath := PrimitivePath.overlap firstEdge
  (cumulativePrimitivePath overlapMiddle (fun _ : Fin 1 => secondProgram))
  (Arithmetic.Add.coherentAdd_zero_right middle).symm

/-- The overlap reversal preserves precisely the two original reversed programs in their actual reverse order. -/
theorem original_source_word : sourcePath.reverseParameter.programs =
    [secondProgram.reverseParameter, firstProgram.reverseParameter] := by
  rw [sourcePath.reverseParameter_programs]
  rfl

/-- The actual reversed source increment is operationally the negative of the supplied original path's increment. -/
def original_source_integral : Equivalence.NamedEquivalent sourcePath.reverseParameter.integralSum.name
    (CoherentNamed.neg sourcePath.integralSum).name := sourcePath.reverseParameter_integralSum

/-- The nonconstant original source program has the negative coefficient integral at every genuinely reversed stage. -/
theorem original_program_samples (depth : Nat) :
    (firstProgram.reverseParameter.model depth).integralSample = (⟨-(13 / 2), -(13 / 2)⟩ : Canonical) := by
  rw [firstProgram.reverseParameter_integralSample]
  change -(CellModel.exact cell.start cell.finish polynomial).integralSample = _
  decide

end TestPurelib.Integration.GaussianReversal
