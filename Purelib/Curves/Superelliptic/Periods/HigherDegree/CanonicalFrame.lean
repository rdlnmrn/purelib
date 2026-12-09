module

public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual.FixedSlope
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.BaseFrame -- shake: keep
public import Purelib.Curves.Superelliptic.Infinity.Boundary.Grid

/-! # Canonical fixed-slope frame transport with definitional `saved.framed` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.Framed (ChartDomains FixedSlopeCap FixedSlopeFrame fixedSlopeFramingCaps)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid

set_option genInjectivity false in
/-- Nominal fixed-slope frame whose `ChartDomains.val` is `saved.framed` definitionally. -/
public structure CanonicalFixedSlopeFrame {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} {charts : ComponentCoordinates products}
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs} {start : Nat}
    {refRetained : ReciprocalPreparation charts refRows start} {movementStart : Nat}
    (saved : BoundaryGrid refRetained neighborhoods higher movementStart) where
  /-- Neighborhood family equality witness. -/
  domFamily : { family : Neighborhoods curve // family = neighborhoods }
  /-- Cap power allowances matching `neighborhoods`. -/
  domAllowances : DependentVector fun index : Fin curve.polynomial.natDegree =>
    { allowance : Rational // allowance = neighborhoods.capPowerAllowance index }
  /-- Power-allowance containment on `saved.framed.bank`. -/
  domProp : ∀ index {point : Canonical},
    (saved.framed.bank.cell index).box.Contains point →
    normSq (curve.polynomial.eval point) ≤ neighborhoods.powerAllowance index ∧
    ∀ parameter : Canonical,
      normSq (parameter ^ sheets - curve.polynomial.eval point) ≤
        neighborhoods.powerAllowance index → (neighborhoods.box index).Contains parameter
  /-- Cap power-allowance bound on `saved.framed.bank`. -/
  domCap : ∀ index {point : Canonical},
    (saved.framed.bank.cell index).box.Contains point →
    normSq (curve.polynomial.eval point) ≤ (domAllowances.get index).val
  /-- Retained fixed-slope cap entries. -/
  entries : DependentVector fun index => FixedSlopeCap neighborhoods higher index
  /-- Cap payments over `ChartDomains.mk saved.framed ...`. -/
  capsPaid : DependentVector fun index =>
    { paid : (ChartDomains.mk saved.framed domFamily domAllowances domProp domCap).CapPayment index //
      paid.cap = ((fixedSlopeFramingCaps entries).get index).val }

/-- The underlying `FixedSlopeFrame saved.source` whose `.domains.val` is `saved.framed` definitionally. -/
@[expose] public def CanonicalFixedSlopeFrame.toFrame {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} {charts : ComponentCoordinates products}
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs} {start : Nat}
    {refRetained : ReciprocalPreparation charts refRows start} {movementStart : Nat}
    {saved : BoundaryGrid refRetained neighborhoods higher movementStart}
    (canon : CanonicalFixedSlopeFrame saved) : FixedSlopeFrame saved.source :=
  ⟨canon.entries,
    ChartDomains.mk saved.framed canon.domFamily canon.domAllowances canon.domProp canon.domCap,
    canon.capsPaid⟩

set_option cleanup.letToHave false in
/-- Transport a `FixedSlopeFrame` across `sameOwner` into a `CanonicalFixedSlopeFrame`. -/
public def canonicalFixedSlopeFrame {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} {charts : ComponentCoordinates products}
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs} {start : Nat}
    {refRetained : ReciprocalPreparation charts refRows start} {movementStart : Nat}
    (saved : BoundaryGrid refRetained neighborhoods higher movementStart)
    (source : BoundaryGrid.Source neighborhoods higher)
    (frame : FixedSlopeFrame source)
    (sameOwner : (⟨saved.source, saved.framed⟩ : FrameOwner neighborhoods higher) =
      ⟨source, frame.domains.val⟩) :
    CanonicalFixedSlopeFrame saved := by
  rcases frame with ⟨entries, ⟨domVal, domFamily, domAllowances, domProp, domCap⟩, capsPaid⟩
  have step :
      ∀ (owner : FrameOwner neighborhoods higher),
        (⟨saved.source, saved.framed⟩ : FrameOwner neighborhoods higher) = owner →
        ∀ (dP : ∀ index {point : Canonical},
            (owner.2.bank.cell index).box.Contains point →
            normSq (curve.polynomial.eval point) ≤ neighborhoods.powerAllowance index ∧
            ∀ parameter : Canonical,
              normSq (parameter ^ sheets - curve.polynomial.eval point) ≤
                neighborhoods.powerAllowance index → (neighborhoods.box index).Contains parameter)
          (dC : ∀ index {point : Canonical},
            (owner.2.bank.cell index).box.Contains point →
            normSq (curve.polynomial.eval point) ≤ (domAllowances.get index).val),
          (DependentVector fun index =>
            { paid : (ChartDomains.mk owner.2 domFamily domAllowances dP dC).CapPayment index //
              paid.cap = ((fixedSlopeFramingCaps entries).get index).val }) →
          CanonicalFixedSlopeFrame saved := by
    intro owner hEq
    cases hEq
    intro dP dC cP
    exact ⟨domFamily, domAllowances, dP, dC, entries, cP⟩
  exact step ⟨source, domVal⟩ sameOwner domProp domCap capsPaid

end Purelib.Curves.Superelliptic.Periods.HigherDegree
