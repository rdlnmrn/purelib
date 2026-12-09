module

public import Purelib.Calculus.Analytic.ComplexVal
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Geometric CCL names for sharp rational-tolerance complex approximators. -/

public section
namespace Purelib.Calculus.Analytic.ComplexVal

open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- The linear tolerance of the original analytic reading at a geometric CCL index. -/
@[expose] def sampleTolerance (n : Nat) : Rational := (1 / 2 : Rational) ^ n

/-- Every finite tolerance is strictly positive. -/
theorem sampleTolerance_pos (n : Nat) : 0 < sampleTolerance n :=
  Arithmetic.pow_pos_direct (by decide) n

/-- Four times the squared analytic tolerance is exactly the CCL movement allowance. -/
theorem sampleTolerance_budget (n : Nat) : 4 * sampleTolerance n ^ 2 = quarterRadius 4 n := by
  rw [sampleTolerance, Purelib.Data.Rat.Dyadic.half_pow_sq, quarterRadius_eq_mul_pow]

/-- The squared tolerance is the unit-scale quarter radius at the same finite index. -/
theorem sampleTolerance_sq (n : Nat) : sampleTolerance n ^ 2 = quarterRadius 1 n := by
  rw [sampleTolerance, Purelib.Data.Rat.Dyadic.half_pow_sq, quarterRadius_eq_mul_pow, _root_.one_mul]

/-- Later geometric indices request at least as much linear accuracy. -/
theorem sampleTolerance_antitone {i j : Nat} (ordered : i ≤ j) : sampleTolerance j ≤ sampleTolerance i := by
  apply Arithmetic.nonnegative_le_of_sq_le_sq (sampleTolerance_pos i).le
  have small := quarterRadius_antitone (scale := 4) (by decide) ordered
  rw [← sampleTolerance_budget, ← sampleTolerance_budget, _root_.mul_comm 4, _root_.mul_comm 4] at small
  exact Arithmetic.le_of_mul_le_mul_right_direct small (by decide)

/-- Sample the original approximator at the positive tolerances 1, 1/2, 1/4, and so on.

Later tolerances decrease, so every later sample remains within the earlier squared-error budget. -/
@[expose] def geometric (x : ComplexVal) : Geometric.GeometricApproximation where
  sample n := x.approx (sampleTolerance n) (sampleTolerance_pos n)
  errorScale := 4
  errorScale_nonneg := by decide
  later_close := by
    intro i j ordered
    have near := x.cauchy _ _ (sampleTolerance_pos j) (sampleTolerance_pos i)
    let t := sampleTolerance i
    calc
      _ ≤ (sampleTolerance j + t) ^ 2 := near
      _ ≤ (t + t) ^ 2 := Arithmetic.pow_le_pow_direct
        (add_nonneg (sampleTolerance_pos j).le (sampleTolerance_pos i).le)
        (Arithmetic.add_le_add_right_direct (sampleTolerance_antitone ordered) t) 2
      _ = 4 * t ^ 2 := by ring1
      _ = quarterRadius 4 i := sampleTolerance_budget i
  centerBound := (boundOf x + 1) ^ 2
  centerBound_nonneg := Arithmetic.sq_nonneg_direct _
  sample_bounded := by
    intro i
    have bounded := normLe_boundOf x
    have pos := sampleTolerance_pos i
    have unit : sampleTolerance i ≤ 1 := (sampleTolerance_antitone (Nat.zero_le i)).trans_eq (by decide)
    exact (bounded.2 _ pos).trans (Arithmetic.pow_le_pow_direct (add_nonneg bounded.1 pos.le)
      (Arithmetic.add_le_add_direct le_rfl unit) 2)

/-- The coherent name whose original source states and readings are finite approximation indices. -/
@[expose] def sampledChannel (x : ComplexVal) : Name.Coherent.CoherentNamed :=
  Name.Coherent.CoherentNamed.ofApproximation x.geometric.toApproximation

/-- Recover the original coherent source when present, otherwise sample the supplied sharp approximator. -/
@[expose] def toChannel (x : ComplexVal) : Name.Coherent.CoherentNamed :=
  match x.source with
  | .samples => x.sampledChannel
  | .cursor channel _ _ => channel

end Purelib.Calculus.Analytic.ComplexVal
