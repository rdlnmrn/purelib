module

public import Purelib.LinearAlgebra.Gaussian.Energy
public import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.Algebra.FiniteSum.Fin
import Purelib.LinearAlgebra.Gaussian.Norm.Perturbation
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.LinearAlgebra.Gaussian.Norm.Rescaling
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Uniform energy bounds from a bounded coefficient class -/

namespace Purelib.LinearAlgebra.Gaussian.Energy

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_zero)
open Purelib.Data.Gaussian.Basic (conj)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (map)
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Matrix.Multiplication (vectorMatrix_apply)

/-- A lower bound on the normalized coefficient class gives coercivity on every nonzero coefficient vector.

The displayed A/B matrices are fixed while the original vector is divided by
its largest absolute component. The signed energy and vector quadrance
scale by the same positive rational square. The factor `2 * size`
comes from summing the coordinate quadrance ceiling on the normalized class.
-/
private theorem unnormalizedEnergyForm_lower_of_rescaled_nonzero {size : Nat} {lower : Rational}
    (nonnegative : 0 ≤ lower) (aMatrix bMatrix : GaussianMatrix size)
    (normalizedLower : ∀ values : GaussianVector size,
      (∀ index, normSq (values index) ≤ 2) → 1 ≤ Norm.vector values →
        lower ≤ unnormalizedEnergyForm values aMatrix bMatrix)
    (values : GaussianVector size) (nonzero : ∃ index, values index ≠ 0) :
    lower / ((size : Rational) * 2) * Norm.vector values ≤ unnormalizedEnergyForm values aMatrix bMatrix := by
  let denominator := (size : Rational) * 2
  let factor := (Norm.coordinateScale values)⁻¹
  let rescaled := map (scale factor) values
  let gain := lower / denominator
  have scalePositive := Norm.coordinateScale_positive values nonzero
  have factorPositive := Fraction.Order.Field.inv_pos_direct scalePositive
  have squaredPositive := exact_rational_sq_pos factorPositive.ne'
  have dimensionPositive : 0 < size := by
    rcases nonzero with ⟨index, _⟩
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) index.isLt
  have denominatorPositive : 0 < denominator :=
    mul_pos_direct (Fraction.Cast.Order.natCast_pos_direct dimensionPositive) (by decide)
  have gainNonnegative : 0 ≤ gain := Fraction.Order.Field.div_nonneg_direct nonnegative denominatorPositive.le
  have normalized := Norm.coordinateScale_rescaled_bounds values scalePositive
  have ceiling : Norm.vector rescaled ≤ denominator := Norm.vector_le_of_coordinate_le rescaled normalized.1
  have energy := normalizedLower rescaled normalized.1 normalized.2
  apply le_of_mul_le_mul_right_direct (c := factor ^ 2) _ squaredPositive
  calc
    (gain * Norm.vector values) * factor ^ 2 = gain * Norm.vector rescaled := by
      rw [Norm.vector_scale]
      ring1
    _ ≤ gain * denominator := mul_le_mul_of_nonneg_left_direct ceiling gainNonnegative
    _ = lower := Fraction.Field.div_mul_cancel_of_ne lower denominator denominatorPositive.ne'
    _ ≤ unnormalizedEnergyForm rescaled aMatrix bMatrix := energy
    _ = unnormalizedEnergyForm values aMatrix bMatrix * factor ^ 2 :=
      (unnormalizedEnergyForm_scale factor values aMatrix bMatrix).trans (mul_comm _ _)

/-- A bound on the normalized coefficient class gives an all-vector coercivity estimate.

The zero coefficient vector has exactly zero signed energy. Every other
vector uses the original positive rational rescaling, with the same
finite A/B matrices kept fixed.
-/
public theorem unnormalizedEnergyForm_lower_of_rescaled {size : Nat} {lower : Rational}
    (nonnegative : 0 ≤ lower) (aMatrix bMatrix : GaussianMatrix size)
    (normalizedLower : ∀ values : GaussianVector size,
      (∀ index, normSq (values index) ≤ 2) → 1 ≤ Norm.vector values →
        lower ≤ unnormalizedEnergyForm values aMatrix bMatrix)
    (values : GaussianVector size) :
    lower / ((size : Rational) * 2) * Norm.vector values ≤ unnormalizedEnergyForm values aMatrix bMatrix := by
  by_cases zero : ∀ index, values index = 0
  · have vectorZero : Norm.vector values = 0 :=
      (sumFin_congr (fun index => (congrArg normSq (zero index)).trans normSq_zero)).trans sumFin_zero
    have periodZero (matrix : GaussianMatrix size) (cycle : Fin size) :
        periodCombination values matrix cycle = 0 :=
      (vectorMatrix_apply values matrix cycle).trans
        ((sumFin_congr (fun row => (congrArg (· * matrix row cycle) (zero row)).trans
          (Purelib.Data.Gaussian.Basic.zero_mul _))).trans sumFin_zero)
    have termZero (cycle : Fin size) :
        (periodCombination values bMatrix cycle * conj (periodCombination values aMatrix cycle) -
          periodCombination values aMatrix cycle * conj (periodCombination values bMatrix cycle)).im = 0 := by
      rw [periodZero aMatrix cycle, periodZero bMatrix cycle]
      rfl
    have energyZero : unnormalizedEnergyForm values aMatrix bMatrix = 0 := by
      unfold unnormalizedEnergyForm periodPairingEnergy
      rw [(sumFin_congr termZero).trans sumFin_zero]
      decide
    rw [vectorZero, energyZero, Fraction.Field.mul_zero_direct]
  · exact unnormalizedEnergyForm_lower_of_rescaled_nonzero nonnegative aMatrix bMatrix normalizedLower values
      (exists_ne_zero_of_not_all_zero values zero)

end Purelib.LinearAlgebra.Gaussian.Energy
