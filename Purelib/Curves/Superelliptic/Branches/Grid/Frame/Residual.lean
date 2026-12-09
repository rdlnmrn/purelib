module

public import Purelib.Curves.Superelliptic.Branches.Grid.Frame
public import Purelib.Curves.Superelliptic.Charts.Branch.Cap
import Purelib.Curves.Superelliptic.Branches.Grid
import Purelib.Curves.Superelliptic.Branches.Grid.Classification
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Polynomial.Winding.Box.Residual
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Residual
import Purelib.RootIsolation.Track.Basic
import Purelib.RootIsolation.State.WindingOne.Basic
import Purelib.RootIsolation.State.WindingOne.Raw
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Dependent
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Framed branch cells with computed polynomial residual budgets

The original shrinking tracks refine their stored states to a prescribed
positive residual budget. Their retained side lines refine the same common
grid, and every actual selected cell inherits the whole-box residual bound.
The original branch chart radii supply these budgets automatically.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry.Rational

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

/-- Refine the original branch grid so every selected closed cell pays its prescribed positive polynomial budget.

The original ambient Lipschitz coefficient is read from the retained bank
once. Each original track constructs one paid source state; those states
are materialized before their side lines and new grid locations are built.
The resulting framed bank retains all original inverse owners and labels.
-/
def ofResidualBounds (original : BranchGrid neighborhoods higher)
    (threshold : Fin curve.polynomial.natDegree → Fraction.Rational) (positive : ∀ index, 0 < threshold index) :
    { framed : Framed original // ∀ index {point : Gaussian.Basic.Canonical},
      (framed.bank.cell index).box.Contains point → Gaussian.Norm.Basic.normSq (curve.polynomial.eval point) ≤
        threshold index } := by
  let lipschitz := original.budget.lipschitz
  have lipschitzPositive : 0 < lipschitz := by
    change 0 < original.budget.lipschitz
    rw [original.budget.lipschitz_eq]
    exact Dense.Gaussian.Bounds.Box.denseLipschitzBound_pos _ _
  let retained := Data.Vector.DependentVector.ofFn fun index : Fin curve.polynomial.natDegree => by
    let radius := min 1 (threshold index / (4 * lipschitz))
    have factorPositive : 0 < 4 * lipschitz :=
      Fraction.Order.Arithmetic.mul_pos_direct (by decide) lipschitzPositive
    have radiusPositive : 0 < radius := Fraction.Order.Basic.lt_min (by decide)
      (Fraction.Order.Field.div_pos_direct (positive index) factorPositive)
    let track := neighborhoods.track higher index
    let state := track.refine (original.state index) radius radiusPositive
    refine (show { state : State.WindingOne.Basic.WindingOneState curve.polynomial
        (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox curve.polynomial) //
      state.box.Refines (original.state index).box ∧ ∀ point, state.box.Contains point →
        Gaussian.Norm.Basic.normSq (curve.polynomial.eval point) ≤ threshold index } from ⟨state, ?_, ?_⟩)
    · exact track.nested (original.state index) radius radiusPositive
    · intro point inside
      have upper := Winding.Box.Residual.normSq_eval_le_four_anchorResidualBound curve.polynomial
        (Nat.lt_trans (by decide : 0 < 1) higher)
        (state.refinesAmbient.trans original.root_refines_ambient) state.proper state.raw.rawWinding_ne inside
      change Gaussian.Norm.Basic.normSq (curve.polynomial.eval point) ≤
        4 * (Dense.Gaussian.Bounds.Box.denseLipschitzBound curve.polynomial
          original.ambient * state.box.diagonalSq) at upper
      rw [← original.budget.lipschitz_eq] at upper
      have squareSmall : radius ^ 2 ≤ radius := by
        rw [pow_two]
        exact (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Fraction.Order.Basic.min_le_left _ _) radiusPositive.le).trans_eq (Fraction.Field.one_mul _)
      have ratioPaid : radius * (4 * lipschitz) ≤ threshold index :=
        (Fraction.Order.Field.le_div_iff_pos factorPositive).mp (Fraction.Order.Basic.min_le_right _ _)
      calc
        Gaussian.Norm.Basic.normSq (curve.polynomial.eval point) ≤ 4 * (lipschitz * state.box.diagonalSq) := upper
        _ = (4 * lipschitz) * state.box.diagonalSq := by ring1
        _ ≤ (4 * lipschitz) * radius ^ 2 :=
          Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
            (track.accurate (original.state index) radius radiusPositive) factorPositive.le
        _ ≤ (4 * lipschitz) * radius :=
          Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct squareSmall factorPositive.le
        _ = radius * (4 * lipschitz) := by ring1
        _ ≤ threshold index := ratioPaid
  let sources : Sources original := Data.Vector.DependentVector.ofFn fun index =>
    ⟨(retained.get index).val, (retained.get index).property.1⟩
  let framed := ofSources original sources
  refine ⟨framed.val, ?_⟩
  intro index point inside
  have contained := (framed.property index).contains inside
  change (sources.get index).val.box.Contains point at contained
  rw [Data.Vector.DependentVector.ofFn_get] at contained
  exact (retained.get index).property.2 point contained

set_option genInjectivity false in
/-- An original framed branch bank with cached cap budgets and paid sheet-sample containments.

The original framed bank remains its retained value. Each branch stores
its actual default-cap allowance once, with the exact defining identity.
The original full-chart certificate is preserved, and the stronger bound
places paid samples in the same branch's smaller geometric cap square.
-/
structure ChartDomains (original : BranchGrid neighborhoods higher) : Type 1 where
  /-- The same original framed branch grid and retained source states. -/
  val : Framed original
  /-- The actual original neighborhood family retained for later geometric cap construction. -/
  family : { family : Neighborhoods curve // family = neighborhoods }
  /-- One materialized original cap-power allowance for each retained branch occurrence. -/
  allowances : Data.Vector.DependentVector fun index : Fin curve.polynomial.natDegree =>
    { allowance : Fraction.Rational // allowance = neighborhoods.capPowerAllowance index }
  /-- The original full-chart target and paid sheet-sample containment contract. -/
  property : ∀ index {point : Gaussian.Basic.Canonical}, (val.bank.cell index).box.Contains point →
    Gaussian.Norm.Basic.normSq (curve.polynomial.eval point) ≤ neighborhoods.powerAllowance index ∧
    ∀ parameter : Gaussian.Basic.Canonical,
      Gaussian.Norm.Basic.normSq (parameter ^ sheets - curve.polynomial.eval point) ≤
        neighborhoods.powerAllowance index → (neighborhoods.box index).Contains parameter
  /-- The complete selected branch cell pays the same actual cached cap allowance. -/
  capBound : ∀ index {point : Gaussian.Basic.Canonical}, (val.bank.cell index).box.Contains point →
    Gaussian.Norm.Basic.normSq (curve.polynomial.eval point) ≤ (allowances.get index).val

constructive_injectivity ChartDomains

namespace ChartDomains

variable {original : BranchGrid neighborhoods higher}

/-- Read the actual cap-power allowance stored for the original branch occurrence. -/
@[expose] def allowance (domains : ChartDomains original) (index : Fin curve.polynomial.natDegree) :
    Fraction.Rational := (domains.allowances.get index).val

/-- The retained allowance is exactly the same original branch cap's computed power budget. -/
theorem allowance_eq (domains : ChartDomains original) (index : Fin curve.polynomial.natDegree) :
    domains.allowance index = neighborhoods.capPowerAllowance index := (domains.allowances.get index).property

/-- Every stored original cap-power budget is strictly positive. -/
theorem allowance_positive (domains : ChartDomains original) (index : Fin curve.polynomial.natDegree) :
    0 < domains.allowance index := by
  rw [domains.allowance_eq]
  exact neighborhoods.capPowerAllowance_positive index

/-- A paid original sheet sample belongs to its same geometric cap's actual smaller parameter square.

The selected cell bounds the polynomial target by the retained allowance.
The same allowance pays the supplied power residual; both identities are
transported to the original cap radius before the common containment law.
-/
theorem cap_contains_of_residual_le (domains : ChartDomains original) (index : Fin curve.polynomial.natDegree)
    {point parameter : Gaussian.Basic.Canonical} (inside : (domains.val.bank.cell index).box.Contains point)
    (residual : Gaussian.Norm.Basic.normSq (parameter ^ sheets - curve.polynomial.eval point) ≤
      domains.allowance index) : (neighborhoods.capBox index).Contains parameter :=
  neighborhoods.capBox_contains_of_residual_le index
    ((domains.capBound index inside).trans_eq (domains.allowance_eq index))
    (residual.trans_eq (domains.allowance_eq index))

/-- Two points of the same retained branch cell satisfy its original quantitative inverse bound.

The original source containment and cap residual budget pay every
hypothesis internally. The displayed margin belongs to the same retained
neighborhood preparation used to construct that branch's inverse bank.
-/
theorem inverse_bound (domains : ChartDomains original) (index : Fin curve.polynomial.natDegree)
    {first second : Gaussian.Basic.Canonical}
    (firstInside : (domains.val.bank.cell index).box.Contains first)
    (secondInside : (domains.val.bank.cell index).box.Contains second) :
    Gaussian.Norm.Basic.normSq (first - second) ≤
      4 * Gaussian.Norm.Basic.normSq (curve.polynomial.eval first - curve.polynomial.eval second) /
        (neighborhoods.separation higher).margin :=
  neighborhoods.source_inverse_bound higher index
    ((domains.val.bank.cell_refines_source index).contains firstInside)
    ((domains.val.bank.cell_refines_source index).contains secondInside)
    ((domains.capBound index secondInside).trans ((domains.allowance_eq index).trans_le
      ((neighborhoods.capPowerAllowance_le index).trans (neighborhoods.powerAllowance_le_threshold higher index))))

/-- Construct the same original branch cap from the domain's retained actual neighborhood cache.

The original family identity changes only the cap's owner view. Its complete
coordinate caches and prescribed parameter square are retained, and the
result certifies the square paid by these same chart-domain allowances.
-/
def cap (domains : ChartDomains original) (index : Fin curve.polynomial.natDegree) :
    { cap : Cap neighborhoods index // cap.box = neighborhoods.capBox index } :=
  let original := Cap.ofNeighborhoods domains.family.val index
  let retained := original.castOriginal domains.family.property
  ⟨retained, (original.castOriginal_box domains.family.property).trans
    ((Cap.ofNeighborhoods_box domains.family.val index).trans
      (congrArg (fun family => family.capBox index) domains.family.property))⟩

end ChartDomains

/-- Construct framed branch cells whose paid sheet samples lie inside their original branch charts.

The original cap radii compute every polynomial residual threshold once.
The retained closed cells satisfy those same cached thresholds everywhere.
A sample paying that allowance belongs to the original smaller cap square;
the original full-chart contract also remains available to existing clients.
-/
def ofBranchCharts (original : BranchGrid neighborhoods higher) : ChartDomains original := by
  let allowances : Data.Vector.DependentVector fun index : Fin curve.polynomial.natDegree =>
      { allowance : Fraction.Rational // allowance = neighborhoods.capPowerAllowance index } :=
    Data.Vector.DependentVector.ofFn fun index => ⟨neighborhoods.capPowerAllowance index, rfl⟩
  let threshold := fun index => (allowances.get index).val
  have positive : ∀ index, 0 < threshold index := by
    intro index
    change 0 < (allowances.get index).val
    rw [(allowances.get index).property]
    exact neighborhoods.capPowerAllowance_positive index
  let framed := ofResidualBounds original threshold positive
  refine
    { val := framed.val
      family := ⟨neighborhoods, rfl⟩
      allowances := allowances
      property := ?_
      capBound := ?_ }
  · intro index point inside
    have bounded := ((framed.property index inside).trans_eq (allowances.get index).property).trans
      (neighborhoods.capPowerAllowance_le index)
    exact ⟨bounded, fun _ residual => neighborhoods.contains_of_residual_le index bounded residual⟩
  · intro index point inside
    exact framed.property index inside

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed
