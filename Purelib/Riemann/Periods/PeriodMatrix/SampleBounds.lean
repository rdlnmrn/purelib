module

public import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.LinearAlgebra.Matrix.Basic

/-! # Common bounds for the samples of two named period matrices -/

namespace Purelib.Riemann.Periods.PeriodMatrix.NamedMatrix

open Purelib.Algebra.FiniteSum
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Approximation.Gaussian.Name
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.LinearAlgebra (Matrix)

set_option genInjectivity false in
/-- The cached center bounds for two named matrices and their total.

The finite total bounds the quadrance of every retained A and B sample at
every shared stage. Both center-bound matrices keep their original row and
cycle indices.
-/
public structure SampleBounds {size : Nat} (aNames bNames : NamedMatrix size) where
  /-- The center bounds of the A-matrix names. -/
  a : Matrix Coordinate size
  /-- The center bounds of the B-matrix names. -/
  b : Matrix Coordinate size
  /-- The A bounds are those of the original name approximations. -/
  a_eq : ∀ row cycle, a row cycle = (Sampling.approximation (aNames row cycle).name).centerBound
  /-- The B bounds are those of the original name approximations. -/
  b_eq : ∀ row cycle, b row cycle = (Sampling.approximation (bNames row cycle).name).centerBound
  /-- The common bound for both matrices. -/
  magnitude : Coordinate
  /-- The common bound is the nested finite sum of both center-bound matrices. -/
  magnitude_eq : magnitude = sumFin (fun row => sumFin (fun cycle => a row cycle + b row cycle))

namespace SampleBounds

/-- Cache both actual matrices' center bounds and compute their finite total once. -/
@[expose, inline] public def build {size : Nat} (aNames bNames : NamedMatrix size) : SampleBounds aNames bNames :=
  let a := Matrix.matrixOfFn fun row cycle => (Sampling.approximation (aNames row cycle).name).centerBound
  let b := Matrix.matrixOfFn fun row cycle => (Sampling.approximation (bNames row cycle).name).centerBound
  ⟨a, b, Matrix.matrixOfFn_apply _, Matrix.matrixOfFn_apply _,
    sumFin (fun row => sumFin (fun cycle => a row cycle + b row cycle)), rfl⟩

variable {size : Nat} {aNames bNames : NamedMatrix size} (bounds : SampleBounds aNames bNames)

/-- Every retained A center bound is nonnegative. -/
public theorem a_nonnegative (row cycle : Fin size) : 0 ≤ bounds.a row cycle :=
  (bounds.a_eq row cycle).symm ▸ (Sampling.approximation (aNames row cycle).name).centerBound_nonneg

/-- Every retained B center bound is nonnegative. -/
public theorem b_nonnegative (row cycle : Fin size) : 0 ≤ bounds.b row cycle :=
  (bounds.b_eq row cycle).symm ▸ (Sampling.approximation (bNames row cycle).name).centerBound_nonneg

/-- The cached total of both center-bound matrices is nonnegative. -/
public theorem magnitude_nonnegative : 0 ≤ bounds.magnitude := by
  rw [bounds.magnitude_eq]
  exact Rational.Order.weight_sum_nonnegative _ fun row =>
    Rational.Order.weight_sum_nonnegative _ fun cycle =>
      add_nonneg (bounds.a_nonnegative row cycle) (bounds.b_nonnegative row cycle)

/-- Each pair of center bounds is at most the cached total. -/
private theorem entry_le_magnitude (row cycle : Fin size) :
    bounds.a row cycle + bounds.b row cycle ≤ bounds.magnitude := by
  rw [bounds.magnitude_eq]
  have each := fun row cycle => add_nonneg (bounds.a_nonnegative row cycle) (bounds.b_nonnegative row cycle)
  exact (Rational.Order.entry_le_sumFin
    (fun cycle => bounds.a row cycle + bounds.b row cycle) (each row) cycle).trans
    (Rational.Order.entry_le_sumFin
      (fun row => sumFin (fun cycle => bounds.a row cycle + bounds.b row cycle))
      (fun row => Rational.Order.weight_sum_nonnegative _ (each row)) row)

/-- Every actual A sample has quadrance at most the common magnitude. -/
public theorem a_bounded (stage : Nat) (row cycle : Fin size) :
    normSq (sampledMatrix aNames stage row cycle) ≤ bounds.magnitude := by
  rw [sampledMatrix_apply]
  exact ((Sampling.approximation (aNames row cycle).name).sample_bounded stage).trans
    ((bounds.a_eq row cycle).symm.trans_le
      ((le_add_of_nonneg_right (bounds.b_nonnegative row cycle)).trans (bounds.entry_le_magnitude row cycle)))

/-- Every actual B sample has quadrance at most the common magnitude. -/
public theorem b_bounded (stage : Nat) (row cycle : Fin size) :
    normSq (sampledMatrix bNames stage row cycle) ≤ bounds.magnitude := by
  rw [sampledMatrix_apply]
  exact ((Sampling.approximation (bNames row cycle).name).sample_bounded stage).trans
    ((bounds.b_eq row cycle).symm.trans_le
      ((le_add_of_nonneg_left (bounds.a_nonnegative row cycle)).trans (bounds.entry_le_magnitude row cycle)))

end SampleBounds
end Purelib.Riemann.Periods.PeriodMatrix.NamedMatrix
