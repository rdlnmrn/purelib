module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
public import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic

public import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
import Purelib.Topology.Polygon.Stokes
public import Purelib.Topology.Surface.Word.Pairing
public import Purelib.Approximation.Budget.WeightedPeriods
public import Purelib.Data.Vector.Dependent
import Init.Data.Int.Basic
import Init.Prelude
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic

open Purelib

open Purelib.Algebra

open Purelib.Algebra.FiniteSum.Rational

open Purelib.Approximation.Rational.Budget

open Purelib.Data.Rat

open Purelib.Data.Vector

open Purelib.Approximation.Budget.WeightedPeriods

open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds

open Purelib.Topology.Polygon

open Purelib.Topology.Surface.Word

@[expose] public section

/-!
# Cached coefficient amplification for an entire finite row bank

One positive component tolerance pays every row, including empty and zero
rows. Exact coefficient caches can be reused from the actual period rows;
the allocation never assumes that the change of basis has unit norm.
-/

namespace Purelib.Topology.Surface.Boundary.WeightedRowBudgets

open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Topology.Polygon.Stokes
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.QuadraticForm (GaussianMatrix)
open Purelib.Approximation.Budget.WeightedPeriods (Coordinate Coefficients)

/-- A retained coefficient row scales a uniform primitive-point bound by its cached coefficient mass. -/
theorem Coefficients.point_bounded {count : Nat} {weights : Data.Vector Int count} (coefficients :
  Coefficients weights)
    (values : Fin count → PrimitivePoint) {bound : Coordinate} (bounded : ∀ index,
      PrimitivePoint.Bounded (values index) bound) :
    PrimitivePoint.Bounded (Pairing.linear weights values) (coefficients.mass * bound) := by
  constructor
  · have estimate := coefficients.normSq_combine_le (fun index => (values index).left) (fun _ => bound)
      (fun index => (bounded index).1)
    rw [coefficients.combine_eq, coefficients.charge_constant] at estimate
    exact estimate
  · have estimate := coefficients.normSq_combine_le (fun index => (values index).right) (fun _ => bound)
      (fun index => (bounded index).2)
    rw [coefficients.combine_eq, coefficients.charge_constant] at estimate
    exact estimate

/-- A bank of retained coefficient rows with exact cached masses and total amplification.

Each row remains indexed by its original weight vector; cached masses and their finite total are certified against those
exact coefficient records. -/
structure CoefficientRows {count rows : Nat} (weights : Data.Vector (Data.Vector Int count)
  rows) where
  /-- The original dependent coefficient records for each retained weight row. -/ coefficients :
    DependentVector (fun row => Coefficients (weights row))
  /-- The cached rational mass of every coefficient row. -/ masses : Data.Vector Coordinate
    rows
  /-- Each cached row mass equals the mass of its original coefficient record. -/ masses_eq : ∀ row, masses row =
    (coefficients.get row).mass
  /-- The cached total mass of all coefficient rows. -/ total : Coordinate
  /-- The cached total equals the finite sum of the retained row masses. -/ total_eq : total = sumFin
    masses

constructive_injectivity CoefficientRows

namespace CoefficientRows

variable {count rows : Nat} {weights : Data.Vector (Data.Vector Int count)
  rows}

/-- Cache the masses and finite total of an existing dependent bank of coefficient records.

The constructor retains those exact records and computes each row mass once. -/
def ofCoefficients (coefficients : DependentVector (fun row => Coefficients (weights row)))
  : CoefficientRows weights :=
  let masses := vectorOfFn fun row => (coefficients.get row).mass
  ⟨coefficients, masses, vectorOfFn_apply _, sumFin masses, rfl⟩

/-- Build coefficient records for the supplied finite weight rows and cache their total mass. -/
def build (weights : Data.Vector (Data.Vector Int count) rows) :
  CoefficientRows weights :=
  ofCoefficients (DependentVector.ofFn fun row =>
    Coefficients.build (weights row))

/-- The retained total coefficient mass is nonnegative. -/
theorem total_nonnegative (bank : CoefficientRows weights) : 0 ≤ bank.total :=
  by
  rw [bank.total_eq]
  exact Order.weight_sum_nonnegative _ (fun row => by
      rw [bank.masses_eq];
      exact (bank.coefficients.get row).mass_nonnegative)

/-- Each original row's mass is at most the retained total coefficient mass. -/
theorem mass_le_total (bank : CoefficientRows weights) (row : Fin rows) :
  (bank.coefficients.get row).mass ≤ bank.total := by
  rw [bank.total_eq, ← bank.masses_eq]
  exact Order.weight_le_sum _ (fun row => by
      rw [bank.masses_eq];
      exact (bank.coefficients.get row).mass_nonnegative) row

/-- Allocate one common component tolerance using the retained total row mass.

The incremented denominator also covers empty banks and rows with zero amplification. -/
def perComponent (bank : CoefficientRows weights) (target :
  Coordinate) : Fraction.Rational :=
  Weighted.allowance target bank.total

/-- A positive target gives a positive common component tolerance. -/
theorem perComponent_positive (bank : CoefficientRows weights) {target :
  Coordinate} (positive : 0 < target) :
    0 < bank.perComponent target := Weighted.allowance_positive positive bank.total_nonnegative

/-- The total coefficient amplification times the allocated tolerance is strictly below the positive target. -/
theorem total_mul_perComponent_lt (bank : CoefficientRows weights) {target :
  Coordinate} (positive : 0 < target) :
    bank.total * bank.perComponent target < target :=
  Weighted.mul_allowance_lt positive bank.total_nonnegative

/-- The common component tolerance pays both primitive components of every retained coefficient row. -/
theorem point_accurate (bank : CoefficientRows weights) (values : Fin count →
  PrimitivePoint)
    {target : Coordinate} (positive : 0 < target) (bounded : ∀ index, PrimitivePoint.Bounded (values
      index) (bank.perComponent target))
    (row : Fin rows) :
    normSq (Pairing.linear (weights row) values).left < target ∧
      normSq (Pairing.linear (weights row) values).right < target := by
  have estimate := Coefficients.point_bounded (bank.coefficients.get row) values
    bounded
  have paid := (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (bank.mass_le_total row)
    (bank.perComponent_positive positive).le).trans_lt (bank.total_mul_perComponent_lt positive)
  rw [Data.Gaussian.Norm.Basic.normSq_eq_canonical,
    Data.Gaussian.Norm.Basic.normSq_eq_canonical]
  exact ⟨estimate.1.trans_lt paid, estimate.2.trans_lt paid⟩

end CoefficientRows
end Purelib.Topology.Surface.Boundary.WeightedRowBudgets
