module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Transport
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Provenance.Power
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Parameters
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Localization
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products

/-!
# Root selection in retained boundary parameter frames

The selected original localization retains the original root owner and its
named comparison to the supplied program.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power (Frame)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent Comparison)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section ParameterFrameHeaders

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

namespace ComponentPoint.CacheHeader

set_option cleanup.letToHave false in
/-- A nontrivial original base power extracts the same higher-root parent from this saved header. -/
def higherRoots (header : CacheHeader saved payment source requested endpoint)
    (higherPower : 2 ≤ curve.infinityBasePower) :
    {value : payment.ParameterRoots header.point.val header.point.property.2 requested //
      header.roots = PSum.inr value} :=
  PSum.casesOn (motive := fun roots =>
    {value : payment.ParameterRoots header.point.val header.point.property.2 requested // roots = PSum.inr value})
    header.roots
    (fun linear => (Nat.not_succ_le_self 1
      (Eq.mp (congrArg (fun power : Nat => 2 ≤ power) linear.1) higherPower)).elim)
    (fun roots => ⟨roots, rfl⟩)

namespace Selection

set_option cleanup.letToHave false in
/-- The retained higher-root parameter bank matching this endpoint header. -/
@[expose] def HigherRoots (header : CacheHeader saved payment source requested endpoint) : Type _ :=
  {value : payment.ParameterRoots header.point.val header.point.property.2 requested //
    header.roots = PSum.inr value}

set_option cleanup.letToHave false in
/-- The cached localization view equal to the retained root bank's frame localization. -/
@[expose] def Localized {header : CacheHeader saved payment source requested endpoint}
    (roots : HigherRoots header) : Type _ :=
  {value : Residual.Global.Assignment.Preparation
      (Power.Isolation.isolationInput
        (Gaussian.Field.inv_ne_zero_direct (payment.reciprocal_bound header.point.property.2).1)
        roots.val.degree.val roots.val.degreeTwo) //
    value = roots.val.frame.localization}

set_option cleanup.letToHave false in
/-- The localized root selection of the supplied geometric program. -/
@[expose] def Selected {header : CacheHeader saved payment source requested endpoint}
    {roots : HigherRoots header} (localized : Localized roots) (program : GeometricApproximation) : Type :=
  localized.val.RootSelection program

set_option cleanup.letToHave false in
/-- The named equivalence between the supplied program and the selected paid parameter. -/
@[expose] def Equivalent {header : CacheHeader saved payment source requested endpoint}
    {roots : HigherRoots header} {localized : Localized roots} {program : GeometricApproximation}
    (selected : Selected localized program) : Type :=
  NamedEquivalent program.toApproximation.toNamed
    (CoherentNamed.ofApproximation
      (roots.val.parameter (Power.Localization.ownerIndex selected)).toApproximation).name

end Selection

section SelectionMetadata

attribute [local irreducible] RootProducts ComponentCoordinates OuterRadius
  Selection.HigherRoots Selection.Localized Selection.Selected Selection.Equivalent

set_option genInjectivity false in
set_option cleanup.letToHave false in
/-- One actual program's selection in the same higher-root preparation retained by an endpoint header.

The original root bank, localization view and whole RootSelection remain
values. Its readback compares the supplied program to the selected paid
parameter stream, without preparing another frame or root bank.
-/
structure Selection (header : CacheHeader saved payment source requested endpoint)
    (program : GeometricApproximation) where
  /-- The retained higher-root parameter bank of the supplied header. -/
  roots : Selection.HigherRoots header
  /-- The cached localization view read from the retained root bank's frame. -/
  localized : Selection.Localized roots
  /-- The localized root selection of the supplied geometric program. -/
  selected : Selection.Selected localized program
  /-- The named equivalence between the supplied program and the selected paid parameter. -/
  equivalent : Selection.Equivalent selected

end SelectionMetadata

set_option cleanup.letToHave false in
/-- Select a supplied program in the original higher-root preparation and compare its paid parameter.

The actual root bank supplies its cached localization and original output
family. The selected owner indexes the same paid parameter read by the
resulting comparison.
-/
private def selectHigher
    {point : Canonical} {outside : payment.radius.val ^ 2 ≤ normSq point}
    (roots : payment.ParameterRoots point outside requested) (program : GeometricApproximation)
    (equation : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation program.toApproximation)
      curve.infinityBasePower point⁻¹) :
    (localized : {value : Residual.Global.Assignment.Preparation
        (Power.Isolation.isolationInput (Gaussian.Field.inv_ne_zero_direct (payment.reciprocal_bound outside).1)
          roots.degree.val roots.degreeTwo) //
      value = roots.frame.localization}) ×
      (selected : localized.val.RootSelection program) ×
        NamedEquivalent program.toApproximation.toNamed
          (CoherentNamed.ofApproximation
            (roots.parameter (Power.Localization.ownerIndex selected)).toApproximation).name := by
  have localized : {value : Residual.Global.Assignment.Preparation
      (Power.Isolation.isolationInput (Gaussian.Field.inv_ne_zero_direct (payment.reciprocal_bound outside).1)
        roots.degree.val roots.degreeTwo) //
    value = roots.frame.localization} := ⟨roots.frame.localization, rfl⟩
  have actualEquation : Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation program.toApproximation) roots.degree.val.value point⁻¹ :=
    NamedEquivalent.transport
      (congrArg (fun count : Nat =>
        (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation program.toApproximation) count).name)
          roots.degree.property.symm) rfl equation
  have selected : localized.val.RootSelection program := Power.Localization.selectRoot
    (Gaussian.Field.inv_ne_zero_direct (payment.reciprocal_bound outside).1)
    roots.degree.val roots.degreeTwo localized.val program actualEquation
  have read : NamedEquivalent program.toApproximation.toNamed
      (roots.outputs.get (Power.Localization.ownerIndex selected)).val.toApproximation.toNamed :=
    roots.frame.selected_output roots.family roots.outputs localized.val localized.property program selected
  exact ⟨localized, selected, read.trans (roots.get (Power.Localization.ownerIndex selected)).1.equivalent⟩

set_option cleanup.letToHave false in
/-- Select a supplied root program using only the header's original higher-root cache and its exact power equation. -/
def select (header : CacheHeader saved payment source requested endpoint)
    (higherPower : 2 ≤ curve.infinityBasePower) (program : GeometricApproximation)
    (equation : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation program.toApproximation)
      curve.infinityBasePower header.point.val⁻¹) : header.Selection program :=
  let roots := header.higherRoots higherPower
  let found := selectHigher roots.val program equation
  ⟨roots, found.1, found.2.1, found.2.2⟩

end ComponentPoint.CacheHeader

end ParameterFrameHeaders

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
