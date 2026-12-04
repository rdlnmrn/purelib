module
import Purelib.Approximation.Rational.Bernstein.TensorBound

/-! Ordinary-import checks for the rectangular rational tail bound. -/

namespace TestPurelib.Approximation.BernsteinTensorBound

open Purelib.Data.Rat
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Approximation.Rational.Bernstein

/-- A sample outside the near region is paid by its actual squared displacement. -/
example :
    ((1 : Fraction.Rational) - sumFin (fun _ : Fin 1 =>
      sumFin (fun _ : Fin 1 => (-1 : Fraction.Rational) * (1 * 1)))) ^ 2 ≤
      0 + (4 * 1 / 1) * (sumFin (fun _ : Fin 1 => (1 : Fraction.Rational) * 2 ^ 2) +
        sumFin (fun _ : Fin 1 => (1 : Fraction.Rational) * 0 ^ 2)) := by
  apply TensorBound.weighted_tail (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1)
    (fun _ : Fin 1 => 2) (fun _ : Fin 1 => 0) 1 (fun _ _ => -1) 1 1 0
  · intro i; decide +kernel
  · intro j; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i j; decide +kernel
  · intro i j hx; exact (show ¬ (2 : Fraction.Rational) ^ 2 ≤ 1 by decide +kernel) hx |>.elim

/-- A zero sample and zero displacements satisfy the bound with zero error. -/
example :
    ((0 : Fraction.Rational) - sumFin (fun _ : Fin 1 =>
      sumFin (fun _ : Fin 1 => (0 : Fraction.Rational) * (1 * 1)))) ^ 2 ≤
      0 + (4 * 0 / 1) * (sumFin (fun _ : Fin 1 => (1 : Fraction.Rational) * 0 ^ 2) +
        sumFin (fun _ : Fin 1 => (1 : Fraction.Rational) * 0 ^ 2)) := by
  apply TensorBound.weighted_tail (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1)
    (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0) 0 (fun _ _ => 0) 0 1 0
  · intro i; decide +kernel
  · intro j; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i j; decide +kernel
  · intro i j hx hy; decide +kernel

/-- One endpoint has unit weight and the other has zero weight. -/
private def endpointWeight (i : Fin 2) : Fraction.Rational := if i = 0 then 1 else 0

/-- A normalized family may contain an actual zero-weight occurrence. -/
example :
    ((0 : Fraction.Rational) - sumFin (fun i : Fin 2 =>
      sumFin (fun _ : Fin 1 => (0 : Fraction.Rational) * (endpointWeight i * 1)))) ^ 2 ≤
      0 + (4 * 0 / 1) * (sumFin (fun i : Fin 2 => endpointWeight i * 0 ^ 2) +
        sumFin (fun _ : Fin 1 => (1 : Fraction.Rational) * 0 ^ 2)) := by
  apply TensorBound.weighted_tail endpointWeight (fun _ : Fin 1 => 1)
    (fun _ : Fin 2 => 0) (fun _ : Fin 1 => 0) 0 (fun _ _ => 0) 0 1 0
  · intro i; unfold endpointWeight; split <;> decide +kernel
  · intro j; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i j; decide +kernel
  · intro i j hx hy; decide +kernel

end TestPurelib.Approximation.BernsteinTensorBound
