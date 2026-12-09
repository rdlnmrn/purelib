module

public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual
public import Purelib.Curves.Superelliptic.Charts.Branch.Cap.PowerBound
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Box.Basic

/-! # Selected cap payments on the original framed branch grid -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Geometry.Rational

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}

namespace ChartDomains

/-- A selected original cap and its budget paid on the actual retained branch cell.

The cached residual allowance belongs to the supplied cap square. It
pays every point of the same cell retained by the chart domains.
-/
public abbrev CapPayment (domains : ChartDomains original) (index : Fin curve.polynomial.natDegree) :=
  (cap : Cap neighborhoods index) ×
    { allowance : Fraction.Rational // allowance = cap.powerAllowance ∧ allowance ≤ domains.allowance index ∧
      ∀ point : Gaussian.Basic.Canonical, (domains.val.bank.cell index).box.Contains point →
        Gaussian.Norm.Basic.normSq (curve.polynomial.eval point) ≤ allowance }

namespace CapPayment

variable {domains : ChartDomains original} {index : Fin curve.polynomial.natDegree}

/-- Read the same selected cap whose square is paid by this actual cell. -/
public abbrev cap (paid : domains.CapPayment index) : Cap neighborhoods index := paid.1

/-- Read the cached polynomial and sheet-power allowance of the selected cap. -/
public abbrev allowance (paid : domains.CapPayment index) : Fraction.Rational := paid.2.val

/-- The cached allowance is the selected cap's positive allowance. -/
public theorem allowance_positive (paid : domains.CapPayment index) : 0 < paid.allowance :=
  paid.cap.powerAllowance_positive.trans_eq paid.2.property.1.symm

/-- The selected allowance fits the retained chart domain's original allowance. -/
public theorem allowance_le (paid : domains.CapPayment index) : paid.allowance ≤ domains.allowance index :=
  paid.2.property.2.1

/-- The selected cap contains a paid sample over any point of its actual retained cell. -/
public theorem contains_of_residual_le (paid : domains.CapPayment index)
    {point parameter : Gaussian.Basic.Canonical} (inside : (domains.val.bank.cell index).box.Contains point)
    (residual : Gaussian.Norm.Basic.normSq (parameter ^ sheets - curve.polynomial.eval point) ≤ paid.allowance) :
    paid.cap.box.Contains parameter :=
  paid.cap.contains_of_residual_le
    ((paid.2.property.2.2 point inside).trans_eq paid.2.property.1)
    (residual.trans_eq paid.2.property.1)

end CapPayment

end ChartDomains

/-- A cap no wider than the default needs at most that chart's original cap allowance. -/
private theorem selected_allowance_le {index : Fin curve.polynomial.natDegree} (cap : Cap neighborhoods index)
    (narrower : cap.radius ≤ neighborhoods.capRadius index) :
    cap.powerAllowance ≤ neighborhoods.capPowerAllowance index := by
  have square := Fraction.Order.Arithmetic.pow_le_pow_direct cap.radius_positive.le narrower 2
  have power := Fraction.Order.Arithmetic.pow_le_pow_direct
    (Fraction.Order.Arithmetic.sq_nonneg_direct cap.radius) square sheets
  apply (Fraction.Order.Field.div_le_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mpr
  exact power.trans_eq (Fraction.Field.div_mul_cancel_of_ne _ 4 (by decide)).symm

/-- Frame the original grid with the supplied smaller original branch caps.

The same original shrinking tracks use the selected caps' actual
allowances. The resulting framed cells also pay every original default
chart law without re-preparing the grid. Each payment retains its supplied
cap and previously computed allowance.
-/
public def ofSelectedCaps (original : BranchGrid neighborhoods higher)
    (caps : DependentVector fun index : Fin curve.polynomial.natDegree =>
      { cap : Cap neighborhoods index // cap.radius ≤ neighborhoods.capRadius index }) :
    (domains : ChartDomains original) ×
      DependentVector fun index => { paid : domains.CapPayment index // paid.cap = (caps.get index).val } := by
  let defaults : DependentVector fun index : Fin curve.polynomial.natDegree =>
      { allowance : Fraction.Rational // allowance = neighborhoods.capPowerAllowance index } :=
    DependentVector.ofFn fun index => ⟨neighborhoods.capPowerAllowance index, rfl⟩
  let selected : DependentVector fun index : Fin curve.polynomial.natDegree =>
      { allowance : Fraction.Rational // allowance = (caps.get index).val.powerAllowance } :=
    DependentVector.ofFn fun index => ⟨(caps.get index).val.powerAllowance, rfl⟩
  let threshold := fun index => (selected.get index).val
  have positive : ∀ index, 0 < threshold index := fun index =>
    (caps.get index).val.powerAllowance_positive.trans_eq (selected.get index).property.symm
  let framed := ofResidualBounds original threshold positive
  have narrower : ∀ index, threshold index ≤ (defaults.get index).val := fun index =>
    ((selected.get index).property.trans_le
      (selected_allowance_le (caps.get index).val (caps.get index).property)).trans_eq
        (defaults.get index).property.symm
  let domains : ChartDomains original := {
    val := framed.val
    family := ⟨neighborhoods, rfl⟩
    allowances := defaults
    property := by
      intro index point inside
      have residual := ((framed.property index inside).trans (narrower index)).trans_eq
        (defaults.get index).property
      have full := residual.trans (neighborhoods.capPowerAllowance_le index)
      exact ⟨full, fun _ paid => neighborhoods.contains_of_residual_le index full paid⟩
    capBound := by
      intro index point inside
      exact (framed.property index inside).trans (narrower index) }
  exact ⟨domains, DependentVector.ofFn fun index =>
    ⟨⟨(caps.get index).val, threshold index, (selected.get index).property, narrower index,
      fun _ inside => framed.property index inside⟩, rfl⟩⟩

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed
