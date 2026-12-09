module

import Purelib.Curves.Superelliptic.Charts.Branch.Cap.PowerBound

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Error.Request
public import Purelib.Data.Vector.Dependent
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Superelliptic.Charts.Branch.Cap.Support
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

/-! # One branch density request across a finite coefficient family -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial.DensitySelection

open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_nonnegative le_maximum)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Branches.Neighborhoods (Cap)

variable {sheets count : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : Fin count → GaussianVector curve.differentialDimension}
  {original : Branches.Neighborhoods curve} {index : Fin curve.polynomial.natDegree}

set_option genInjectivity false in
/-- One physical refinement and one observation floor pay the entire coefficient family.

The saved spatial and temporal bounds use the same budget. Its bound
for each original coefficient row recovers that row's own density
selection with the shared geometric cap and actual observation stage.
-/
public structure SharedSelection
    (rows : DependentVector fun position => curve.RowPolynomials (coefficients position))
    (source : Cap original index) (floor : Nat) (allowance : Rational) where
  /-- The common spatial and temporal budget valid for every coefficient row. -/
  budget : {value : Rational // ∀ position,
    value ≤ allowance / (3 * errorGain (rows.get position) source.neighborhoods index source.box)}
  /-- The selected spatial refinement radius. -/
  radius : Rational
  /-- The shared refined cap paying the common budget and half-radius bound. -/
  refinedCap : {cap : source.Refinement radius // cap.val.box.normSqBound ^ sheets ≤ budget.val ∧
    cap.val.radius * 2 ≤ source.radius}
  /-- The shared observation stage paying the supplied floor and common temporal budget. -/
  selectedStage : {stage : Nat // floor ≤ stage ∧ quarterRadius 1 stage ≤ budget.val}

/-- Choose one cap and stage by paying the largest original density gain. -/
public def prepareSharedSelection
    (rows : DependentVector fun position => curve.RowPolynomials (coefficients position))
    (source : Cap original index) (floor : Nat) (allowance : Rational) (positive : 0 < allowance) :
    SharedSelection rows source floor allowance := by
  let gains (position : Fin count) := errorGain (rows.get position) source.neighborhoods index source.box
  let upper := maximum gains + 1
  have upperPositive : 0 < upper :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (maximum_nonnegative gains) (by decide)
  let budget := allowance / (3 * upper)
  have budgetPositive : 0 < budget := Field.div_pos_direct positive
    (Arithmetic.mul_pos_direct (by decide) upperPositive)
  have localBudget (position : Fin count) : budget ≤ allowance / (3 * gains position) := by
    have paid := (le_maximum gains position).trans (le_add_of_nonneg_right (by decide : (0 : Rational) ≤ 1))
    have gainPositive : 0 < gains position := errorGain_positive (rows.get position) source.neighborhoods
      index source.box
    exact Field.div_le_div_of_nonneg_left_direct positive.le
      (Arithmetic.mul_pos_direct (by decide) gainPositive)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct paid (by decide))
  let spatial := source.refineForSpatialBound budget budgetPositive
  let time := Search.Selection.build 1 (by decide) floor budget budgetPositive
  have timePaid : quarterRadius 1 time.stage ≤ budget := time.allowance_eq ▸ time.accurate.le
  exact ⟨⟨budget, localBudget⟩, spatial.1,
    ⟨spatial.2.val, spatial.2.property.2, source.refineForSpatialBound_twice_radius_le budget budgetPositive⟩,
    ⟨time.stage, time.lower, timePaid⟩⟩

namespace SharedSelection

variable {rows : DependentVector fun position => curve.RowPolynomials (coefficients position)}
  {source : Cap original index} {floor : Nat} {allowance : Rational}

/-- Read the exact original cap refinement chosen for the whole family. -/
public def cap (shared : SharedSelection rows source floor allowance) : Cap original index :=
  shared.refinedCap.val.val

/-- Read the single retained stage of the whole family. -/
public def stage (shared : SharedSelection rows source floor allowance) : Nat :=
  shared.selectedStage.val

/-- Reuse the same stored cap and stage as the selection for one original coefficient row. -/
public def get (shared : SharedSelection rows source floor allowance) (position : Fin count) :
    DensitySelection (rows.get position) source floor allowance :=
  ⟨shared.radius, ⟨shared.refinedCap.val, shared.refinedCap.property.1.trans (shared.budget.property position)⟩,
    shared.stage, shared.selectedStage.property.1,
    shared.selectedStage.property.2.trans (shared.budget.property position)⟩

/-- The shared cap keeps the strict source margin required by the original collar construction. -/
public theorem source_support (shared : SharedSelection rows source floor allowance) :
    shared.cap.box.StrictInterior source.box ∧
      shared.cap.radius ≤ Box.Interior.strictBoxGap shared.cap.box source.box :=
  shared.cap.strict_support_of_twice_radius_le source shared.refinedCap.property.2

/-- Each original row model at a paid stage satisfies the same requested shared bound. -/
public theorem errorBound_le (shared : SharedSelection rows source floor allowance)
    (position : Fin count) {stage : Nat} (later : shared.stage ≤ stage)
    (model : (rows.get position).BranchPolynomial shared.cap.center.coordinate stage) :
    model.errorBound shared.cap.box ≤ allowance :=
  (shared.get position).errorBound_le later model

/-- A projected density selection reads the original shared cap and stage. -/
public theorem get_cap_stage (shared : SharedSelection rows source floor allowance) (position : Fin count) :
    (shared.get position).cap = shared.cap ∧ (shared.get position).stage = shared.stage :=
  ⟨rfl, rfl⟩

end SharedSelection

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial.DensitySelection
