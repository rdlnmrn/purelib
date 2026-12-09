module

public import Purelib.Polynomial.Dense.Gaussian.Roots.Linear
public import Purelib.Calculus.Jet.Quadratic.Basic
import Purelib.Data.Gaussian.Field
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Quadratic transport through an original affine polynomial inverse

The original retained leading coefficient and center determine the inverse.
Transporting an exact quadratic certificate scales its actual remainder and
factor by that same reciprocal coefficient; no new root is selected.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.Roots.Linear.RootData

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Calculus.Jet.Quadratic.Basic

variable {polynomial : Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}

/-- Transport a quadratic jet through the original affine inverse based at the retained center.

The base and output are the inverse images of the original certificate's
values. The slope and remainder use the same original reciprocal leading
coefficient, and its quadrance scales the original quadratic factor.
-/
@[expose] def inverseJet (data : RootData polynomial) (center : Data.Gaussian.Basic.Canonical)
    {increment : Data.Gaussian.Basic.Canonical} (inner : Certificate increment) : Certificate increment where
  base := data.inverseAt center inner.base
  output := data.inverseAt center inner.output
  slope := inner.slope * data.leading⁻¹
  remainder := inner.remainder * data.leading⁻¹
  expansion := by
    rw [← inner.expansion]
    unfold inverseAt
    ring1
  factor := inner.factor * Data.Gaussian.Basic.Canonical.normSq data.leading⁻¹
  factor_nonneg := Fraction.Order.Arithmetic.mul_nonneg_direct inner.factor_nonneg
    (Data.Gaussian.Basic.Canonical.normSq_nonneg data.leading⁻¹)
  remainder_le := by
    rw [Data.Gaussian.Basic.Canonical.normSq_mul]
    exact (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct inner.remainder_le
      (Data.Gaussian.Basic.Canonical.normSq_nonneg data.leading⁻¹)).trans_eq (by ring1)

/-- The affine inverse jet retains the inverse image of its original output. -/
theorem inverseJet_output (data : RootData polynomial) (center : Data.Gaussian.Basic.Canonical)
    {increment : Data.Gaussian.Basic.Canonical} (inner : Certificate increment) :
    (data.inverseJet center inner).output = data.inverseAt center inner.output := rfl

/-- The affine inverse jet uses the original reciprocal leading coefficient for its slope. -/
theorem inverseJet_slope (data : RootData polynomial) (center : Data.Gaussian.Basic.Canonical)
    {increment : Data.Gaussian.Basic.Canonical} (inner : Certificate increment) :
    (data.inverseJet center inner).slope = inner.slope * data.leading⁻¹ := rfl

end Purelib.Polynomial.Dense.Gaussian.Roots.Linear.RootData
