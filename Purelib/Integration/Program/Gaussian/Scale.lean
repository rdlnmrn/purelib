module

public import Purelib.Integration.Polynomial.Gaussian.Path.Scale
public import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Scaling retained Gaussian source integration programs

Each stage scales the same original path model, including its original
cell observations. Its squared Gaussian factor pays the actual allowance,
movement and center bounds. This operation does not reverse a curve.
-/

public section

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius

/-- Scale the actual retained model integrands and all their certified errors with one Gaussian factor. -/
@[expose] def scale (factor : Canonical) (program : RefinementProgram) : RefinementProgram where
  model := fun index => (program.model index).scale factor
  errorScale := Canonical.normSq factor * program.errorScale
  errorScale_nonneg := Arithmetic.mul_nonneg_direct (Canonical.normSq_nonneg factor) program.errorScale_nonneg
  modelAllowance_le := by
    intro index
    rw [PathModel.scale_aggregateAllowance, quarterRadius_eq_mul_pow]
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (program.modelAllowance_le index) (Canonical.normSq_nonneg factor)
    rw [quarterRadius_eq_mul_pow] at scaled
    simpa only [Fraction.Field.mul_assoc] using scaled
  later_close := by
    intro earlier later order
    rw [PathModel.scale_integralSample,
      PathModel.scale_integralSample]
    have reading : factor * (program.model later).integralSample - factor * (program.model earlier).integralSample =
        factor * ((program.model later).integralSample - (program.model earlier).integralSample) := by ring1
    rw [reading, Canonical.normSq_mul, quarterRadius_eq_mul_pow]
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (program.later_close order) (Canonical.normSq_nonneg factor)
    rw [quarterRadius_eq_mul_pow] at scaled
    simpa only [Fraction.Field.mul_assoc] using scaled
  centerBound := Canonical.normSq factor * program.centerBound
  centerBound_nonneg := Arithmetic.mul_nonneg_direct (Canonical.normSq_nonneg factor) program.centerBound_nonneg
  sample_bounded := by
    intro index
    rw [PathModel.scale_integralSample, Canonical.normSq_mul]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (program.sample_bounded index) (Canonical.normSq_nonneg factor)

/-- Every scaled source stage retains the actual original path with its integrand and observations scaled. -/
theorem scale_model (factor : Canonical) (program : RefinementProgram) (index : Nat) :
    (program.scale factor).model index = (program.model index).scale factor := rfl

/-- Actual coefficient integration reads the same factor times the original source-model sample. -/
theorem scale_integralSample (factor : Canonical) (program : RefinementProgram) (index : Nat) :
    ((program.scale factor).model index).integralSample = factor * (program.model index).integralSample :=
  PathModel.scale_integralSample factor (program.model index)

/-- The actual source allowance scale is multiplied by the same squared Gaussian factor. -/
theorem scale_errorScale (factor : Canonical) (program : RefinementProgram) :
    (program.scale factor).errorScale = Canonical.normSq factor * program.errorScale := rfl

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram

end
