module

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Error.Request.Family
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual.CapPayments
import Purelib.Geometry.Rational.Box.Refinement

/-! # Framing the original grid with the selected density caps -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial.DensitySelection

open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Branches.Neighborhoods (BranchGrid Cap)
open Branches.Neighborhoods.BranchGrid.Framed (ChartDomains ofSelectedCaps)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {neighborhoods : Branches.Neighborhoods curve} {floor : Nat}
  {sourceCaps : (index : Fin curve.polynomial.natDegree) → Cap neighborhoods index}
  {allowance : Fin curve.polynomial.natDegree → Rational}
  {rows : curve.RowPolynomials coefficients} {higher : 1 < curve.polynomial.natDegree}

/-- The selected cap has strictly smaller radius than the original source cap. -/
public theorem cap_radius_lt_source {index : Fin curve.polynomial.natDegree}
    (selection : DensitySelection rows (sourceCaps index) floor (allowance index)) :
    selection.cap.radius < (sourceCaps index).radius :=
  selection.2.1.val.property.2.2.2.right

variable (selections : DependentVector fun index => DensitySelection rows (sourceCaps index) floor (allowance index))
  (narrower : ∀ index, (selections.get index).cap.radius ≤ neighborhoods.capRadius index)

/-- A source cap within the default framing radius certifies its actual selected refinement for framing. -/
public theorem framing_radius_le_of_source
    (sourceBound : ∀ index, (sourceCaps index).radius ≤ neighborhoods.capRadius index)
    (index : Fin curve.polynomial.natDegree) :
    (selections.get index).cap.radius ≤ neighborhoods.capRadius index :=
  ((selections.get index).cap_radius_lt_source.le).trans (sourceBound index)

/-- Read the same selected caps in their original index order with the radius bounds needed for framing. -/
public def framingCaps :
    DependentVector fun index : Fin curve.polynomial.natDegree =>
      { cap : Cap neighborhoods index // cap.radius ≤ neighborhoods.capRadius index } :=
  selections.map fun index entry read =>
    ⟨entry.cap, (congrArg (fun value => value.cap.radius) read).trans_le (narrower index)⟩

/-- The framing vector reads the exact original selected cap at each bounded index. -/
public theorem framingCaps_get (index : Fin curve.polynomial.natDegree) :
    ((framingCaps selections narrower).get index).val = (selections.get index).cap := by
  unfold framingCaps
  rw [DependentVector.map_get]

/-- The framed chart domains and their retained payments for the original selected caps. -/
@[expose] public def CapFrame (original : BranchGrid neighborhoods higher) : Type _ :=
  (domains : ChartDomains original) ×
    DependentVector fun index =>
      { paid : domains.CapPayment index // paid.cap = ((framingCaps selections narrower).get index).val }

/-- Frame the original grid once at the selected density caps and retain the resulting cell payments. -/
public def prepareCapFrame (original : BranchGrid neighborhoods higher) : CapFrame selections narrower original :=
  ofSelectedCaps original (framingCaps selections narrower)

namespace CapFrame

variable {selections narrower} {original : BranchGrid neighborhoods higher}
  (frame : CapFrame selections narrower original)

/-- Every retained raw payment belongs to the exact density cap at the same original index. -/
public theorem stored_cap_eq (index : Fin curve.polynomial.natDegree) :
    (frame.2.get index).val.cap = (selections.get index).cap :=
  (frame.2.get index).property.trans (framingCaps_get selections narrower index)

/-- Read the selected cap and the saved cell allowance in the original payment type.

The cap projection is the literal density selection's cap. The amount and
cell bounds come from the same stored payment in the framed grid.
-/
@[expose] public def paidAt (index : Fin curve.polynomial.natDegree) : frame.1.CapPayment index :=
  let stored := (frame.2.get index).val
  ⟨(selections.get index).cap,
    ⟨stored.allowance, stored.2.property.1.trans
      (congrArg Cap.powerAllowance (frame.stored_cap_eq index)), stored.2.property.2⟩⟩

/-- The paid cap reads the exact cap used by the retained model bank. -/
public theorem paidAt_cap (index : Fin curve.polynomial.natDegree) :
    (frame.paidAt index).cap = (selections.get index).cap := rfl

/-- The paid amount reads the same retained framed-grid payment. -/
public theorem paidAt_allowance (index : Fin curve.polynomial.natDegree) :
    (frame.paidAt index).allowance = (frame.2.get index).val.allowance := rfl

/-- Equal cap and amount fields identify two payments for the same saved cell. -/
private theorem payment_eq {index : Fin curve.polynomial.natDegree} (first last : frame.1.CapPayment index)
    (cap_eq : first.cap = last.cap) (allowance_eq : first.allowance = last.allowance) :
    first = last := by
  cases first with
  | mk firstCap firstPaid =>
    cases last with
    | mk lastCap lastPaid =>
      cases cap_eq
      exact congrArg (Sigma.mk firstCap) (Subtype.ext allowance_eq)

/-- The indexed getter preserves the entire original cell payment. -/
public theorem paidAt_eq (index : Fin curve.polynomial.natDegree) :
    frame.paidAt index = (frame.2.get index).val :=
  frame.payment_eq _ _ (frame.stored_cap_eq index).symm (frame.paidAt_allowance index)

/-- Read the already prepared model vector on the caps of the saved framed-grid payments.

The payment cap projection reads the same selection as the vector.
Every model retains its original center and common stage.
-/
public def models (held : Models selections) :
    DependentVector fun index => rows.BranchPolynomial (frame.paidAt index).cap.center.coordinate held.1.val :=
  held.2.val

/-- The model at each saved grid payment still pays its original density allowance on that cap. -/
public theorem models_error_le (held : Models selections) (index : Fin curve.polynomial.natDegree) :
    ((frame.models held).get index).errorBound (frame.paidAt index).cap.box ≤ allowance index :=
  held.2.property index

end CapFrame

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial.DensitySelection
