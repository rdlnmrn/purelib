module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalLoopSplit
import Purelib.Riemann.Meshes.FramedPuncturedGrid
import Purelib.Riemann.Meshes.LiftedPuncturedGrid
import Purelib.Riemann.Periods.WeightedPeriods
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OddExteriorWeights
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Riemann.Meshes.GridLiftedBoundaryLoops
import Purelib.RootIsolation.SquareRoot.Grid.LiftedVertices
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

open Purelib.Data.Gaussian.Norm

open Purelib

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

open Purelib.Data.Rat

open Purelib.Riemann.Periods

open Purelib.Topology.Polygon

open Purelib.Topology.Surface.Sewing

public section

/-! One cached exterior allowance pays both original A/B coefficients. -/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Topology.Polygon.Stokes
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.QuadraticForm (GaussianMatrix)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (Coordinate)
open Purelib.Riemann.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Basic (normSq_nonneg)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base}
  {aRows bRows : List (Int × List (OrientedEdge lifted.vertices.count))}

set_option genInjectivity false in
/-- Cached Gaussian cast and squared norm for one exterior coefficient of `TwoExteriorBudget`. -/
structure TwoExteriorRow where
  /-- The cached Gaussian cast of the original exterior coefficient. -/
  value : Canonical
  /-- The cached squared norm of the retained coefficient value. -/
  norm : Coordinate

set_option genInjectivity false in
/-- Cast, squared-norm and payment laws for one exterior row of `TwoExteriorBudget`. -/
structure TwoExteriorRowLaws {rows : List (Int × List (OrientedEdge lifted.vertices.count))}
    (split : PhysicalLoopSplit lifted rows) (target allowance : Coordinate)
    (row : TwoExteriorRow) : Prop where
  /-- The cached value is exactly the original exterior coefficient cast. -/
  value_eq : row.value = (split.exteriorCoefficient : Canonical)
  /-- The cached norm reads that exact original retained Gaussian coefficient. -/
  norm_eq : row.norm = Basic.normSq row.value
  /-- The retained allowance pays the original coefficient weight within one quarter of the requested target. -/
  paid : (row.norm + 1) * allowance ≤ target / 4

set_option genInjectivity false in
/-- Denominator, allowance, positivity and row-payment laws for `TwoExteriorBudget`. -/
structure TwoExteriorBudgetLaws (a : PhysicalLoopSplit lifted aRows) (b : PhysicalLoopSplit lifted bRows)
    (target : Coordinate) (aRow bRow : TwoExteriorRow) (coefficient allowance : Coordinate) : Prop where
  /-- The common denominator is exactly the two retained squared norms plus one. -/
  coefficient_eq : coefficient = aRow.norm + bRow.norm + 1
  /-- The allowance is one quarter of the target divided by the retained common denominator. -/
  allowance_eq : allowance = (target / 4) / coefficient
  /-- The retained common allowance is strictly positive. -/
  positive : 0 < allowance
  /-- Cast, squared-norm and payment laws for the A exterior row. -/
  aLaws : TwoExteriorRowLaws a target allowance aRow
  /-- Cast, squared-norm and payment laws for the B exterior row. -/
  bLaws : TwoExteriorRowLaws b target allowance bRow

set_option genInjectivity false in
/-- A common positive exterior allowance paying the two original weighted boundary coefficients.

The actual Gaussian coefficient casts and their squared norms are cached, and both weighted errors are bounded by one
quarter of the original target. -/
structure TwoExteriorBudget (a : PhysicalLoopSplit lifted aRows) (b : PhysicalLoopSplit lifted bRows)
    (target : Coordinate) where
  /-- Cached Gaussian cast and squared norm for the A exterior coefficient. -/
  aRow : TwoExteriorRow
  /-- Cached Gaussian cast and squared norm for the B exterior coefficient. -/
  bRow : TwoExteriorRow
  /-- The cached sum of the two original coefficient squared norms plus one. -/
  coefficient : Coordinate
  /-- The retained common exterior allowance for both original rows. -/
  allowance : Coordinate
  /-- Denominator, allowance, positivity and row-payment laws for this budget. -/
  laws : TwoExteriorBudgetLaws a b target aRow bRow coefficient allowance

constructive_injectivity TwoExteriorBudget

namespace TwoExteriorBudget

/-- The cached Gaussian cast of the original A exterior coefficient. -/
abbrev aValue {a : PhysicalLoopSplit lifted aRows} {b : PhysicalLoopSplit lifted bRows} {target : Coordinate}
    (budget : TwoExteriorBudget a b target) : Canonical :=
  budget.aRow.value

/-- The cached A value is exactly the original exterior coefficient cast. -/
theorem aValue_eq {a : PhysicalLoopSplit lifted aRows} {b : PhysicalLoopSplit lifted bRows} {target : Coordinate}
    (budget : TwoExteriorBudget a b target) :
    budget.aValue = (a.exteriorCoefficient : Canonical) :=
  budget.laws.aLaws.value_eq

/-- The cached Gaussian cast of the original B exterior coefficient. -/
abbrev bValue {a : PhysicalLoopSplit lifted aRows} {b : PhysicalLoopSplit lifted bRows} {target : Coordinate}
    (budget : TwoExteriorBudget a b target) : Canonical :=
  budget.bRow.value

/-- The cached B value is exactly the original exterior coefficient cast. -/
theorem bValue_eq {a : PhysicalLoopSplit lifted aRows} {b : PhysicalLoopSplit lifted bRows} {target : Coordinate}
    (budget : TwoExteriorBudget a b target) :
    budget.bValue = (b.exteriorCoefficient : Canonical) :=
  budget.laws.bLaws.value_eq

/-- The cached squared norm of the retained A coefficient value. -/
abbrev aNorm {a : PhysicalLoopSplit lifted aRows} {b : PhysicalLoopSplit lifted bRows} {target : Coordinate}
    (budget : TwoExteriorBudget a b target) : Coordinate :=
  budget.aRow.norm

/-- The cached A norm reads that exact original retained Gaussian coefficient. -/
theorem aNorm_eq {a : PhysicalLoopSplit lifted aRows} {b : PhysicalLoopSplit lifted bRows} {target : Coordinate}
    (budget : TwoExteriorBudget a b target) :
    budget.aNorm = Basic.normSq budget.aValue :=
  budget.laws.aLaws.norm_eq

/-- The cached squared norm of the retained B coefficient value. -/
abbrev bNorm {a : PhysicalLoopSplit lifted aRows} {b : PhysicalLoopSplit lifted bRows} {target : Coordinate}
    (budget : TwoExteriorBudget a b target) : Coordinate :=
  budget.bRow.norm

/-- The cached B norm reads that exact original retained Gaussian coefficient. -/
theorem bNorm_eq {a : PhysicalLoopSplit lifted aRows} {b : PhysicalLoopSplit lifted bRows} {target : Coordinate}
    (budget : TwoExteriorBudget a b target) :
    budget.bNorm = Basic.normSq budget.bValue :=
  budget.laws.bLaws.norm_eq

/-- The common denominator is exactly the two retained squared norms plus one. -/
theorem coefficient_eq {a : PhysicalLoopSplit lifted aRows} {b : PhysicalLoopSplit lifted bRows} {target : Coordinate}
    (budget : TwoExteriorBudget a b target) :
    budget.coefficient = budget.aNorm + budget.bNorm + 1 :=
  budget.laws.coefficient_eq

/-- The allowance is one quarter of the target divided by the retained common denominator. -/
theorem allowance_eq {a : PhysicalLoopSplit lifted aRows} {b : PhysicalLoopSplit lifted bRows} {target : Coordinate}
    (budget : TwoExteriorBudget a b target) :
    budget.allowance = (target / 4) / budget.coefficient :=
  budget.laws.allowance_eq

/-- The retained common allowance is strictly positive. -/
theorem positive {a : PhysicalLoopSplit lifted aRows} {b : PhysicalLoopSplit lifted bRows} {target : Coordinate}
    (budget : TwoExteriorBudget a b target) :
    0 < budget.allowance :=
  budget.laws.positive

/-- The retained allowance pays the original A coefficient weight within one quarter of the requested target. -/
theorem aPaid {a : PhysicalLoopSplit lifted aRows} {b : PhysicalLoopSplit lifted bRows} {target : Coordinate}
    (budget : TwoExteriorBudget a b target) :
    (budget.aNorm + 1) * budget.allowance ≤ target / 4 :=
  budget.laws.aLaws.paid

/-- The retained allowance pays the original B coefficient weight within one quarter of the requested target. -/
theorem bPaid {a : PhysicalLoopSplit lifted aRows} {b : PhysicalLoopSplit lifted bRows} {target : Coordinate}
    (budget : TwoExteriorBudget a b target) :
    (budget.bNorm + 1) * budget.allowance ≤ target / 4 :=
  budget.laws.bLaws.paid

/-- Two nonnegative coefficient norms share a positive allowance that pays each weighted error within one quarter of the
target. -/
theorem pay {a b target : Coordinate} (aNonnegative : 0 ≤ a) (bNonnegative : 0 ≤ b)
    (positive : 0 < target) :
    0 < (target / 4) / (a + b + 1) ∧
      (a + 1) * ((target / 4) / (a + b + 1)) ≤ target / 4 ∧
      (b + 1) * ((target / 4) / (a + b + 1)) ≤ target / 4 := by
  have denominatorPositive : 0 < a + b + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (add_nonneg aNonnegative bNonnegative) (by decide)
  have smallPositive := Field.div_pos_direct
    (Field.div_pos_direct positive (by decide : (0 : Coordinate) < 4))
      denominatorPositive
  have exactPayment : (a + b + 1) * ((target / 4) / (a + b + 1)) = target / 4 :=
    (by
        ring1 : (a + b + 1) * ((target / 4) / (a + b + 1)) = ((target / 4) / (a + b + 1)) * (a + b + 1)).trans
      (Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne')
  have aLe : a + 1 ≤ a + b + 1 := Arithmetic.add_le_add_direct (((Fraction.Field.zero_add
    a).symm.trans_le (Arithmetic.add_le_add_right_direct bNonnegative a)).trans_eq
    (Fraction.Field.add_comm b a)) (le_refl 1)
  have bLe : b + 1 ≤ a + b + 1 := Arithmetic.add_le_add_direct ((Fraction.Field.zero_add b).symm.trans_le
    (Arithmetic.add_le_add_right_direct aNonnegative b)) (le_refl 1)
  exact ⟨smallPositive,
    (Arithmetic.mul_le_mul_of_nonneg_right_direct aLe smallPositive.le).trans_eq exactPayment,
    (Arithmetic.mul_le_mul_of_nonneg_right_direct bLe smallPositive.le).trans_eq exactPayment⟩

/-- Cache the actual original A and B exterior coefficient casts and norms, then construct their single paid exterior
allowance. -/
@[expose] def build (a : PhysicalLoopSplit lifted aRows) (b : PhysicalLoopSplit
  lifted bRows)
    (target : Coordinate) (positive : 0 < target) :
      TwoExteriorBudget a b target :=
  let aValue := WeightedPeriods.integer a.exteriorCoefficient
  let bValue := WeightedPeriods.integer b.exteriorCoefficient
  let aNorm := Basic.normSq aValue
  let bNorm := Basic.normSq bValue
  let coefficient := aNorm + bNorm + 1
  let allowance := (target / 4) / coefficient
  have paid := pay
    (Basic.normSq_nonneg aValue) (Basic.normSq_nonneg bValue) positive
  ⟨⟨aValue, aNorm⟩, ⟨bValue, bNorm⟩, coefficient, allowance,
    ⟨rfl, rfl, paid.1, ⟨WeightedPeriods.integer_eq _, rfl, paid.2.1⟩,
      ⟨WeightedPeriods.integer_eq _, rfl, paid.2.2⟩⟩⟩

variable {a : PhysicalLoopSplit lifted aRows} {b :
  PhysicalLoopSplit lifted bRows} {target :
  Coordinate}

/-- The original A exterior coefficient weight times the retained allowance is at most one quarter of the target. -/
theorem a_paid (budget : TwoExteriorBudget a b target) :
    (Basic.normSq (a.exteriorCoefficient : Canonical) + 1) *
      budget.allowance ≤ target / 4 := by
  have equal := budget.aNorm_eq.trans (congrArg Basic.normSq budget.aValue_eq)
  exact (congrArg (fun scalar => (scalar + 1) * budget.allowance) equal).symm.trans_le budget.aPaid

/-- The original B exterior coefficient weight times the retained allowance is at most one quarter of the target. -/
theorem b_paid (budget : TwoExteriorBudget a b target) :
    (Basic.normSq (b.exteriorCoefficient : Canonical) + 1) *
      budget.allowance ≤ target / 4 := by
  have equal := budget.bNorm_eq.trans (congrArg Basic.normSq budget.bValue_eq)
  exact (congrArg (fun scalar => (scalar + 1) * budget.allowance) equal).symm.trans_le budget.bPaid

/-- One canonical boundary estimate pays both original weighted rows. -/
theorem accurate (budget : TwoExteriorBudget a b target)
    (branch : HyperellipticReciprocal.originOrder curve = 1)
    (value : OrientedEdge lifted.vertices.count → Canonical)
    (small : Basic.normSq (SewingRetraction.wordValue value
      lifted.exteriorBoundaries.flatten) < budget.allowance) :
    Basic.normSq (Sum.Basic.gaussianSum (a.exterior.map (fun entry
      =>
      (entry.1 : Canonical) * SewingRetraction.wordValue value entry.2))) < target / 4 ∧
    Basic.normSq (Sum.Basic.gaussianSum (b.exterior.map (fun entry
      =>
      (entry.1 : Canonical) * SewingRetraction.wordValue value entry.2))) < target / 4 :=
  ⟨(a.odd_bound branch value budget.positive small).trans_le budget.a_paid,
    (b.odd_bound branch value budget.positive small).trans_le budget.b_paid⟩

end TwoExteriorBudget
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid
