module

public import Purelib.Curves.Superelliptic.Infinity.Parameters.Roots
import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Polynomial.Power.Gaussian
import Purelib.Data.Gaussian.Power.Residual.Bounds
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
import Purelib.Curves.Superelliptic.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Domain
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Parameters

/-!
# Quadrance floors of actual retained infinity parameter roots

The original paid tail already meets a quarter-radicand residual request.
Its same degree and original power residual provide a clipped sample
floor. A shared radicand floor transports that scalar bound across actual
point banks without changing any root, sample or request owner.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace OuterRadius.ParameterRoots

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation
open Purelib.Polynomial.Power.Gaussian (rootPolynomial_eval)

section PaidSamples

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Track.Neighborhood (Coordinates)
open Purelib.RootIsolation.Progressive.Power.Frame
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {extra : Option (List Fraction.Rational)}

variable {payment : OuterRadius retained extra} {point : Canonical}
  {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}

/-- Read the same actual saved parameter sample's paid original power residual. -/
theorem sample_residual (roots : payment.ParameterRoots point outside requested)
    (index : Fin roots.degree.val.value) (stage : Nat) :
    normSq ((roots.parameter index).sample stage ^ curve.infinityBasePower - point⁻¹) ≤ payment.target.val := by
  have original := (roots.get index).1.sample_residual_lt stage
  have residual : normSq ((roots.parameter index).sample stage ^ curve.infinityBasePower - point⁻¹) ≤
      payment.target.val :=
    ((congrArg (fun degree : Nat => normSq ((roots.parameter index).sample stage ^ degree - point⁻¹))
      roots.degree.property.symm).trans_le
        ((congrArg normSq (Power.Gaussian.rootPolynomial_eval point⁻¹
          ((roots.parameter index).sample stage) roots.degree.val)).symm.trans_lt original).le).trans
            (Basic.min_le_left _ _)
  exact residual

/-- Every actual parameter sample lies in the SAME retained common paid square. -/
theorem sample_box (roots : payment.ParameterRoots point outside requested)
    (index : Fin roots.degree.val.value) (stage : Nat) : payment.box.Contains ((roots.parameter index).sample stage) :=
  payment.parameter_box outside (roots.sample_residual index stage)

/-- Every actual parameter sample is strictly inside each same retained component Model domain. -/
theorem sample_inside (roots : payment.ParameterRoots point outside requested)
    (index : Fin roots.degree.val.value) (stage : Nat) (component : Fin prepared.components.components.length) :
    (retained.seed component).domain.StrictContains ((roots.parameter index).sample stage) :=
  (payment.parameter_inside outside (roots.sample_residual index stage) component).2

/-- The same retained parameter samples belong to the original component inverse-coordinate source. -/
theorem input_inside (roots : payment.ParameterRoots point outside requested)
    (index : Fin roots.degree.val.value) (component : Fin prepared.components.components.length) (stage : Nat) :
    (charts.coordinates component).box.Contains ((roots.parameter index).sample stage) :=
  (retained.seed component).domain_refines.contains (roots.sample_inside index stage component).contains

end PaidSamples

/-- Every original paid parameter sample meets its same radicand's quarter-residual request. -/
theorem sample_quarter_residual
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start} {extra : Option (List Rational)}
    {payment : OuterRadius retained extra} {point : Canonical}
    {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}
    (roots : payment.ParameterRoots point outside requested) (index : Fin roots.degree.val.value) (stage : Nat) :
    normSq ((roots.parameter index).sample stage ^ roots.degree.val.value - point⁻¹) ≤ normSq point⁻¹ / 4 :=
  ((congrArg normSq (rootPolynomial_eval point⁻¹ ((roots.parameter index).sample stage)
    roots.degree.val)).symm.trans_lt ((roots.get index).1.sample_residual_lt stage)).le.trans
      (Basic.min_le_right _ _)

/-- A retained parameter sample has its same original radicand's positive clipped quadrance floor. -/
theorem sample_lower
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start} {extra : Option (List Rational)}
    {payment : OuterRadius retained extra} {point : Canonical}
    {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}
    (roots : payment.ParameterRoots point outside requested) (index : Fin roots.degree.val.value) (stage : Nat) :
    min 1 (normSq point⁻¹ / 4) ≤ normSq ((roots.parameter index).sample stage) :=
  Gaussian.Power.Residual.Bounds.normSq_lower_of_power_residual roots.degree.val.positive
    (sample_quarter_residual roots index stage)

/-- One actual lower radicand quadrance supplies the same clipped floor on every original bank sample.

The supplied scalar inequality transports only the root's finite power
residual floor. The original positive degree, paid tail, native index and
sample stage remain unchanged.
-/
theorem sample_lower_of_parameter_floor
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start} {extra : Option (List Rational)}
    {payment : OuterRadius retained extra} {point : Canonical}
    {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}
    (roots : payment.ParameterRoots point outside requested) (lower : Rational)
    (paid : lower ≤ normSq point⁻¹) (index : Fin roots.degree.val.value) (stage : Nat) :
    min 1 (lower / 4) ≤ normSq ((roots.parameter index).sample stage) :=
  (Basic.min_le_min (Basic.le_refl 1)
    ((Field.div_le_iff_pos (by decide : (0 : Rational) < 4)).mpr
      (paid.trans_eq (Fraction.Field.div_mul_cancel_of_ne _ _
        (by decide : (4 : Rational) ≠ 0)).symm))).trans (sample_lower roots index stage)

end OuterRadius.ParameterRoots
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
