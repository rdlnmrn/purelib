module

import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
public import Purelib.Integration.Polynomial.Gaussian.Cell.Allowance
import Purelib.Polynomial.Ascending.Gaussian.Restriction.Basic
public import Purelib.Polynomial.Ascending.Gaussian.Restriction.Integral
import Purelib.Data.List.Reverse
import Purelib.Data.List.Map
import Purelib.Polynomial.Ascending.Gaussian.Basic
import Purelib.Polynomial.Ascending.Gaussian.Integral
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

section
@[expose] public section

/-!
# Progressive finite integration with Gaussian coefficients

This is the period-facing integration kernel.  Every model is still a finite
list of rationally parameterized cells, but its local polynomial coefficients
are Gaussian rationals.  Hence a cell can approximate a genuinely complex
coefficient before multiplication by the complex path displacement.
-/

namespace Purelib.Integration.Polynomial.Gaussian.Cell
section CellModel

open Purelib.Integration.Polynomial.Gaussian.Cell in
open Purelib.Polynomial.Ascending in
set_option genInjectivity false in
/-- A retained replacement polynomial with the same unit-interval integral as the original cell polynomial. -/
structure Basic.CellModel.ReversalCertificate (cell :
  Basic.CellModel) where
  /-- The retained replacement polynomial for the reversed cell. -/ reversedPolynomial :
    Polynomial.Ascending.Gaussian.CoefficientPolynomial
  /-- Its unit-interval integral equals that of the original cell polynomial. -/ integral_eq :
    Gaussian.Integral.definiteIntegral reversedPolynomial 0 1 =
      Gaussian.Integral.definiteIntegral cell.polynomial 0 1

constructive_injectivity Basic.CellModel.ReversalCertificate

open Purelib.Data.Gaussian in
open Purelib.Integration.Polynomial.Gaussian.Cell in
open Purelib.Polynomial.Ascending in
/-- Certify the exact original constant polynomial as its own integral-preserving reversal polynomial. -/
def Reversal.CellModel.ReversalCertificate.constant (cell :
  Basic.CellModel) (value : Basic.Canonical)
    (polynomial_eq : cell.polynomial =
      Gaussian.Basic.constant value) :
    Basic.CellModel.ReversalCertificate cell where
  reversedPolynomial := Gaussian.Basic.constant value
  integral_eq := by rw [polynomial_eq]

open Purelib.Integration.Polynomial.Gaussian.Cell in
/-- Reverse the original cell endpoints using its certified replacement polynomial and retained allowance.

The original nonnegative local allowance is preserved; the reversed model has an empty observation list. -/
def Basic.CellModel.reverse (cell : Basic.CellModel) (certificate :
  Basic.CellModel.ReversalCertificate cell) :
    Basic.CellModel :=
  { start := cell.finish
    finish := cell.start
    polynomial := certificate.reversedPolynomial
    localAllowance := cell.localAllowance
    localAllowance_nonneg := cell.localAllowance_nonneg
    observations := [] }

open Purelib.Data.Gaussian in
open Purelib.Integration.Polynomial.Gaussian.Cell in
/-- The certified reversed cell's integral sample is the negative of its exact original sample. -/
theorem Basic.CellModel.reverse_integralSample (cell :
  Basic.CellModel)
    (certificate : Basic.CellModel.ReversalCertificate cell) :
    (cell.reverse certificate).integralSample = -cell.integralSample := by
  unfold Basic.CellModel.reverse Basic.CellModel.integralSample Basic.CellModel.displacement
  rw [certificate.integral_eq]
  apply Basic.ext <;>
    simp only [Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im, Basic.neg_re, Basic.neg_im] <;> ring1

end CellModel

end Purelib.Integration.Polynomial.Gaussian.Cell

end

public section

namespace Purelib.Integration.Polynomial.Gaussian.Cell.Basic

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Ascending

namespace CellModel.ReversalCertificate

/-- Compile the actual reversed parameter polynomial once in the original reversal-certificate owner.

The retained table reads the original polynomial at `1 - parameter`. Its
unit-integral identity follows from the original finite affine substitution
law, rather than from an assigned reversed integral.
-/
@[expose] def parameter (cell : CellModel) : cell.ReversalCertificate :=
  let polynomial := Gaussian.Restriction.Basic.reverse cell.polynomial
  ⟨polynomial, Gaussian.Restriction.Integral.definiteIntegral_reverse_parameter cell.polynomial⟩

/-- The computed reversal cache reads the original polynomial at the actual reversed parameter. -/
theorem parameter_eval (cell : CellModel) (input : Canonical) :
    Gaussian.Evaluation.eval (parameter cell).reversedPolynomial input =
      Gaussian.Evaluation.eval cell.polynomial (1 - input) :=
  Gaussian.Restriction.Basic.eval_reverse cell.polynomial input

end CellModel.ReversalCertificate

namespace LocalObservation

/-- Reverse an original observation parameter while adopting its same reading, residual and allowance.

The supplied retained polynomial has a proved pointwise parameter-reversal
law. Evaluation at the new parameter therefore reads the same original
polynomial value; the residual and its squared-error certificate are reused.
-/
@[expose] def reverseParameter {polynomial : Gaussian.CoefficientPolynomial} {allowance}
    (reversed : Gaussian.CoefficientPolynomial)
    (evaluation : ∀ input, Gaussian.Evaluation.eval reversed input =
      Gaussian.Evaluation.eval polynomial (1 - input))
    (observation : LocalObservation polynomial allowance) : LocalObservation reversed allowance where
  parameter := 1 - observation.parameter
  integrandReading := observation.integrandReading
  error := observation.error
  decomposition := by
    rw [evaluation]
    have parameter : (1 : Canonical) - ⟨1 - observation.parameter, 0⟩ = ⟨observation.parameter, 0⟩ := by
      apply Basic.ext <;> simp only [Basic.one_re, Basic.one_im, Basic.sub_re, Basic.sub_im] <;> ring1
    rw [parameter]
    exact observation.decomposition
  error_le := observation.error_le

end LocalObservation

namespace CellModel

/-- Reverse the original cell with a supplied genuine parameter certificate, retaining every original observation.

The original endpoints exchange places, the supplied polynomial cache is
adopted literally, and observations appear in reversed order at complementary
parameters with their unchanged original readings, residuals and allowance.
-/
@[expose] def reverseParameterWith (cell : CellModel) (certificate : cell.ReversalCertificate)
    (evaluation : ∀ input, Gaussian.Evaluation.eval certificate.reversedPolynomial input =
      Gaussian.Evaluation.eval cell.polynomial (1 - input)) : CellModel where
  start := cell.finish
  finish := cell.start
  polynomial := certificate.reversedPolynomial
  localAllowance := cell.localAllowance
  localAllowance_nonneg := cell.localAllowance_nonneg
  observations := cell.observations.reverse.map
    (LocalObservation.reverseParameter certificate.reversedPolynomial evaluation)

/-- Genuine parameter reversal adopts the two original endpoints in opposite order. -/
theorem reverseParameterWith_endpoints (cell : CellModel) (certificate : cell.ReversalCertificate)
    (evaluation : ∀ input, Gaussian.Evaluation.eval certificate.reversedPolynomial input =
      Gaussian.Evaluation.eval cell.polynomial (1 - input)) :
    (cell.reverseParameterWith certificate evaluation).start = cell.finish ∧
      (cell.reverseParameterWith certificate evaluation).finish = cell.start := ⟨rfl, rfl⟩

/-- The actual reversed displacement is the negative original endpoint displacement. -/
theorem reverseParameterWith_displacement (cell : CellModel) (certificate : cell.ReversalCertificate)
    (evaluation : ∀ input, Gaussian.Evaluation.eval certificate.reversedPolynomial input =
      Gaussian.Evaluation.eval cell.polynomial (1 - input)) :
    (cell.reverseParameterWith certificate evaluation).displacement = -cell.displacement := by
  change cell.start - cell.finish = -(cell.finish - cell.start)
  apply Basic.ext <;> simp only [Basic.sub_re, Basic.sub_im, Basic.neg_re, Basic.neg_im] <;> ring1

/-- Genuine parameter reversal retains the original displacement-weighted squared allowance. -/
theorem reverseParameterWith_weightedAllowance (cell : CellModel) (certificate : cell.ReversalCertificate)
    (evaluation : ∀ input, Gaussian.Evaluation.eval certificate.reversedPolynomial input =
      Gaussian.Evaluation.eval cell.polynomial (1 - input)) :
    (cell.reverseParameterWith certificate evaluation).weightedAllowance = cell.weightedAllowance := by
  change Canonical.normSq (cell.reverseParameterWith certificate evaluation).displacement * cell.localAllowance = _
  rw [reverseParameterWith_displacement, Canonical.normSq_neg]
  rfl

/-- The actual parameter-reversed coefficient integral is the negative original cell integral. -/
theorem reverseParameterWith_integralSample (cell : CellModel) (certificate : cell.ReversalCertificate)
    (evaluation : ∀ input, Gaussian.Evaluation.eval certificate.reversedPolynomial input =
      Gaussian.Evaluation.eval cell.polynomial (1 - input)) :
    (cell.reverseParameterWith certificate evaluation).integralSample = -cell.integralSample :=
  cell.reverse_integralSample certificate

/-- A genuine whole-cell pullback error reverses its parameter and oriented target with unchanged payment. -/
theorem reverseParameterWith_weighted_error (cell : CellModel) (certificate : cell.ReversalCertificate)
    (evaluation : ∀ input, Gaussian.Evaluation.eval certificate.reversedPolynomial input =
      Gaussian.Evaluation.eval cell.polynomial (1 - input)) (parameter reading : Canonical)
    (bounded : Canonical.normSq
      (cell.displacement * Gaussian.Evaluation.eval cell.polynomial (1 - parameter) - reading) ≤
        cell.weightedAllowance) :
    Canonical.normSq ((cell.reverseParameterWith certificate evaluation).displacement *
      Gaussian.Evaluation.eval (cell.reverseParameterWith certificate evaluation).polynomial parameter - (-reading)) ≤
        (cell.reverseParameterWith certificate evaluation).weightedAllowance := by
  have value : (cell.reverseParameterWith certificate evaluation).displacement *
      Gaussian.Evaluation.eval (cell.reverseParameterWith certificate evaluation).polynomial parameter - (-reading) =
      -(cell.displacement * Gaussian.Evaluation.eval cell.polynomial (1 - parameter) - reading) := by
    rw [reverseParameterWith_displacement]
    change (-cell.displacement) * Gaussian.Evaluation.eval certificate.reversedPolynomial parameter - (-reading) = _
    rw [evaluation]
    ring1
  rw [value, Canonical.normSq_neg, reverseParameterWith_weightedAllowance]
  exact bounded

/-- Compute a genuine reversed cell from one original coefficient-reversal cache and all original observations. -/
@[expose] def reverseParameter (cell : CellModel) : CellModel :=
  let certificate := ReversalCertificate.parameter cell
  cell.reverseParameterWith certificate (ReversalCertificate.parameter_eval cell)

/-- Canonical parameter reversal exchanges the same original endpoint coordinates. -/
theorem reverseParameter_endpoints (cell : CellModel) :
    cell.reverseParameter.start = cell.finish ∧ cell.reverseParameter.finish = cell.start := ⟨rfl, rfl⟩

/-- The canonical reversed cell evaluates the original coefficient at the complementary parameter. -/
theorem reverseParameter_eval (cell : CellModel) (input : Canonical) :
    Gaussian.Evaluation.eval cell.reverseParameter.polynomial input =
      Gaussian.Evaluation.eval cell.polynomial (1 - input) :=
  ReversalCertificate.parameter_eval cell input

/-- Canonical parameter reversal negates the original retained displacement. -/
theorem reverseParameter_displacement (cell : CellModel) :
    cell.reverseParameter.displacement = -cell.displacement := cell.reverseParameterWith_displacement _ _

/-- Canonical parameter reversal negates the actual original cell integral. -/
theorem reverseParameter_integralSample (cell : CellModel) :
    cell.reverseParameter.integralSample = -cell.integralSample :=
  cell.reverseParameterWith_integralSample _ _

/-- Canonical parameter reversal preserves the actual original weighted allowance. -/
theorem reverseParameter_weightedAllowance (cell : CellModel) :
    cell.reverseParameter.weightedAllowance = cell.weightedAllowance :=
  cell.reverseParameterWith_weightedAllowance _ _

/-- The actual reversed cell keeps every original certified observation occurrence. -/
theorem reverseParameter_observation_count (cell : CellModel) :
    cell.reverseParameter.observations.length = cell.observations.length :=
  (Purelib.Data.List.Map.length_map _ _).trans (Purelib.Data.List.Reverse.length_reverse _)

/-- Canonical geometric reversal transports an original whole-cell error at the complementary parameter. -/
theorem reverseParameter_weighted_error (cell : CellModel) (parameter reading : Canonical)
    (bounded : Canonical.normSq
      (cell.displacement * Gaussian.Evaluation.eval cell.polynomial (1 - parameter) - reading) ≤
        cell.weightedAllowance) :
    Canonical.normSq (cell.reverseParameter.displacement *
      Gaussian.Evaluation.eval cell.reverseParameter.polynomial parameter - (-reading)) ≤
        cell.reverseParameter.weightedAllowance :=
  cell.reverseParameterWith_weighted_error _ _ parameter reading bounded

end CellModel

end Purelib.Integration.Polynomial.Gaussian.Cell.Basic

end
