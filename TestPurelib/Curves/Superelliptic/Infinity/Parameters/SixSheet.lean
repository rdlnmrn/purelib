module

import TestPurelib.Curves.Superelliptic.Inputs
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Ramification
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.Boundary
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Power.Gaussian.Bezout
import Purelib.Polynomial.Power.Gaussian.Squarefree
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Data.Nat.GCD.Extended
import Purelib.Data.Vector.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-!
# Six-sheet mixed infinity parameter banks

Fixed six-sheet curves `y^6 = x^4 - 1` and `y^6 = x^3 - 1` exercising
mixed gcd/base-power automatic infinity-frame payments and moving outputs.
-/

namespace TestPurelib.Curves.Superelliptic.Infinity.Parameters.SixSheet

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts.ComponentCoordinates
open RootProducts.ComponentCoordinates.ReciprocalPreparation
open RootProducts.ComponentCoordinates.ReciprocalPreparation.OuterRadius
open Purelib.Polynomial
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)
open TestPurelib.Curves.Superelliptic.Inputs

/-- Six sheets retain the same original quartic polynomial and validity certificates. -/
private def mixed64 : Curve 6 where
  polynomial := quarticCurve.polynomial
  nonzero := quarticCurve.nonzero
  squarefree := quarticCurve.squarefree
  degreeShape := ⟨quarticCurve.toCurve.degreePositive, by decide⟩

/-- Six sheets and the original squarefree cubic power polynomial give a distinct mixed gcd case. -/
private def mixed63 : Curve 6 where
  polynomial := Power.Gaussian.rootPolynomial 1 ⟨3, by decide⟩
  nonzero := Power.Gaussian.Bezout.polynomial_nonzero 1 ⟨3, by decide⟩
  squarefree := Power.Gaussian.Squarefree.squarefree (by decide : (1 : Canonical) ≠ 0) ⟨3, by decide⟩
  degreeShape :=
    ⟨Eq.mpr (congrArg (fun degree : Nat => 0 < degree)
      (Power.Gaussian.rootPolynomial_degree 1 ⟨3, by decide⟩)) (by decide), by decide⟩

/-- The original quartic fixture retains its scalar degree readback. -/
private theorem quartic_degree : quarticCurve.polynomial.natDegree = 4 :=
  Power.Gaussian.rootPolynomial_degree 1 ⟨4, by decide⟩

/-- A real-axis point on a supplied radius has the same scalar squared norm. -/
private theorem radius_point (radius : Fraction.Rational) :
    radius ^ 2 ≤ normSq (⟨radius, 0⟩ : Canonical) := by
  have coordinates : Canonical.normSq (⟨radius, 0⟩ : Canonical) = radius ^ 2 := by
    change radius * radius + 0 * 0 = radius ^ 2
    ring1
  have scalar := (normSq_eq_canonical (⟨radius, 0⟩ : Canonical)).trans coordinates
  exact Eq.mpr (congrArg (fun value : Fraction.Rational => radius ^ 2 ≤ value) scalar)
    (Fraction.Order.Basic.le_refl _)

namespace SixFour

/-- Read the original fixed polynomial degree before the scalar Euclidean calculation. -/
private theorem degree : (mixed64).polynomial.natDegree = 4 :=
  quartic_degree

/-- The fixed original curve has its actual computed ramification divisor. -/
private theorem divisor : (mixed64).ramificationDivisor = 2 := by
  change (Nat.GCD.Extended.compute 6 (mixed64).polynomial.natDegree).gcd = 2
  rewrite [degree]
  decide

/-- The divided base power is read through the same original divisor. -/
private theorem base : (mixed64).infinityBasePower = 3 := by
  change 6 / (mixed64).ramificationDivisor = 3
  rewrite [divisor]
  decide

/-- Prepare the actual original saved loop, leading-root products and complete matching once. -/
private def products : RootProducts (mixed64) := RootProducts.ofCurve (mixed64)

/-- Retain the original component inverse-coordinate family over those same saved products. -/
private def charts : RootProducts.ComponentCoordinates products :=
  RootProducts.ComponentCoordinates.ofProducts products

/-- Retain the complete original coefficient vector, including an empty degree-one family. -/
private def coefficients : GaussianVector (mixed64).differentialDimension := vectorOfFn (fun _ => 1)

/-- Materialize the original full ordered polynomial rows from that same coefficient vector. -/
private def rows : (mixed64).RowPolynomials coefficients :=
  (mixed64).prepareRowPolynomials coefficients

/-- Retain the original actual unit Models, floors, slopes and component seed domains. -/
private def retained : ReciprocalPreparation charts rows 3 := prepareReciprocals charts rows 3

/-- Prepare the automatic radius at its independent moving-output request. -/
private def automatic : ParameterRadius retained 7 :=
  prepareParameterRadius (mixed64) products charts rows 3 retained 7

/-- The actual component list has the original gcd count without reducing its numerical construction. -/
private theorem count : products.components.components.length = 2 :=
  products.components.components_length.trans divisor

/-- The mixed arithmetic case retains the SAME aligned payload of the automatic result. -/
private def aligned : AlignedOuterRadius retained 7 :=
  match automatic with
  | PSum.inl original => False.elim (original.property.elim
      (fun one => (by decide : (2 : Nat) ≠ 1) (divisor.symm.trans one))
      (fun one => (by decide : (3 : Nat) ≠ 1) (base.symm.trans one)))
  | PSum.inr saved => saved

/-- Read the SAME saved leading-power Family from that actual selected payload. -/
private def powers := AlignedOuterRadius.powers aligned

/-- Read the actual movement payments from that selected automatic payload. -/
private def movement := AlignedOuterRadius.movement aligned

/-- Read the SAME single outer radius paying both seed halves and actual movement widths. -/
private def payment := AlignedOuterRadius.radius aligned

/-- The saved width list retains every component in its original order. -/
private theorem widths_order : (PowerPayments.widths movement).val =
    List.ofFn (fun component => (PowerPayments.values movement component).width.val) :=
  (PowerPayments.widths movement).property

/-- The common paid half-width is bounded by every actual saved moving width. -/
private theorem width_paid (component : Fin products.components.components.length) :
    (OuterRadius.inner payment).val ≤ (PowerPayments.values movement component).width.val :=
  OuterRadius.inner_le_extra payment (combinedWidths_movement (PowerPayments.width_member movement component))

/-- The origin remains in the actual common square without any parameter-apartness assumption. -/
private theorem zero_inside : (OuterRadius.box payment).Contains (0 : Canonical) :=
  OuterRadius.zero_inside payment

/-- The moving-output Search retains its requested floor independently of the parameter-root request. -/
private theorem movement_floor (component : Fin products.components.components.length) :
    7 ≤ (PowerPayments.outputRequest movement component).stage :=
  (PowerPayments.outputRequest movement component).lower

/-- Use the same actual positive outer radius as one fixed rational affine point. -/
private def point : Canonical := ⟨(OuterRadius.radius payment).val, 0⟩

/-- The fixed point meets the exact original squared outer-radius payment. -/
private theorem outside : (OuterRadius.radius payment).val ^ 2 ≤ normSq point :=
  radius_point (OuterRadius.radius payment).val

/-- The actual retained divided base power has degree at least two in this mixed case. -/
private theorem power_two : 2 ≤ (OuterRadius.power payment).val :=
  Eq.mpr (congrArg (fun value : Nat => 2 ≤ value)
    ((OuterRadius.power payment).property.1.trans base)) (by decide)

/-- Prepare the actual complete parameter-root Family at a third independent request. -/
private def roots : OuterRadius.ParameterRoots payment point outside 11 :=
  prepareParameterRoots (mixed64) products charts rows retained payment point outside power_two 11

/-- Prepare all original component/native-position unit outputs from those SAME saved parameter roots. -/
private def inputs : ParameterRoots.Inputs roots :=
  ParameterRoots.prepareInputs products charts rows retained payment point outside 11 roots

/-- Every actual resampled parameter stays in the same saved common paid square at an explicit finite stage. -/
private theorem parameter_inside (index : Fin (ParameterRoots.degree roots).val.value) :
    (OuterRadius.box payment).Contains ((ParameterRoots.parameter roots index).sample 5) :=
  ParameterRoots.sample_box roots index 5

/-- The actual saved unit power stays in its selected leading-power box at a later paid observation.

The parameter-root and moving-output requests remain distinct. This reads
one same materialized component/native output and its original source box.
-/
private theorem powered_inside (component : Fin products.components.components.length)
    (position : Fin (products.components.component component).2.labels.length) :
    ((LeadingPowers.frame powers).track (LeadingPowers.owner powers component)).val.initial.box.Contains
      ((ParameterRoots.Inputs.get inputs component position).geometric.sample
        ((PowerPayments.outputRequest movement component).stage + 2) ^
          (OuterRadius.power payment).val) := by
  have original := PowerPayments.sample_inside movement component (OuterRadius.inner payment).val
    (OuterRadius.inner payment).property.2.le (width_paid component)
    (ParameterRoots.parameter roots (ParameterRoots.nativeIndex roots component position))
    (ParameterRoots.Inputs.get inputs component position)
    (fun stage => ParameterRoots.sample_box roots (ParameterRoots.nativeIndex roots component position) stage)
    (Nat.le_add_right _ 2)
  exact Eq.mpr (congrArg (fun exponent : Nat =>
    ((LeadingPowers.frame powers).track (LeadingPowers.owner powers component)).val.initial.box.Contains
      ((ParameterRoots.Inputs.get inputs component position).geometric.sample
        ((PowerPayments.outputRequest movement component).stage + 2) ^ exponent))
      (OuterRadius.power payment).property.1) original

end SixFour

namespace SixThree

/-- Read the original fixed polynomial degree before the scalar Euclidean calculation. -/
private theorem degree : (mixed63).polynomial.natDegree = 3 :=
  Power.Gaussian.rootPolynomial_degree 1 ⟨3, by decide⟩

/-- The fixed original curve has its actual computed ramification divisor. -/
private theorem divisor : (mixed63).ramificationDivisor = 3 := by
  change (Nat.GCD.Extended.compute 6 (mixed63).polynomial.natDegree).gcd = 3
  rewrite [degree]
  decide

/-- The divided base power is read through the same original divisor. -/
private theorem base : (mixed63).infinityBasePower = 2 := by
  change 6 / (mixed63).ramificationDivisor = 2
  rewrite [divisor]
  decide

/-- Prepare the actual original saved loop, leading-root products and complete matching once. -/
private def products : RootProducts (mixed63) := RootProducts.ofCurve (mixed63)

/-- Retain the original component inverse-coordinate family over those same saved products. -/
private def charts : RootProducts.ComponentCoordinates products :=
  RootProducts.ComponentCoordinates.ofProducts products

/-- Retain the complete original coefficient vector, including an empty degree-one family. -/
private def coefficients : GaussianVector (mixed63).differentialDimension := vectorOfFn (fun _ => 1)

/-- Materialize the original full ordered polynomial rows from that same coefficient vector. -/
private def rows : (mixed63).RowPolynomials coefficients :=
  (mixed63).prepareRowPolynomials coefficients

/-- Retain the original actual unit Models, floors, slopes and component seed domains. -/
private def retained : ReciprocalPreparation charts rows 3 := prepareReciprocals charts rows 3

/-- Prepare the automatic radius at its independent moving-output request. -/
private def automatic : ParameterRadius retained 7 :=
  prepareParameterRadius (mixed63) products charts rows 3 retained 7

/-- The actual component list has the original gcd count without reducing its numerical construction. -/
private theorem count : products.components.components.length = 3 :=
  products.components.components_length.trans divisor

/-- The mixed arithmetic case retains the SAME aligned payload of the automatic result. -/
private def aligned : AlignedOuterRadius retained 7 :=
  match automatic with
  | PSum.inl original => False.elim (original.property.elim
      (fun one => (by decide : (3 : Nat) ≠ 1) (divisor.symm.trans one))
      (fun one => (by decide : (2 : Nat) ≠ 1) (base.symm.trans one)))
  | PSum.inr saved => saved

/-- Read the SAME saved leading-power Family from that actual selected payload. -/
private def powers := AlignedOuterRadius.powers aligned

/-- Read the actual movement payments from that selected automatic payload. -/
private def movement := AlignedOuterRadius.movement aligned

/-- Read the SAME single outer radius paying both seed halves and actual movement widths. -/
private def payment := AlignedOuterRadius.radius aligned

/-- The saved width list retains every component in its original order. -/
private theorem widths_order : (PowerPayments.widths movement).val =
    List.ofFn (fun component => (PowerPayments.values movement component).width.val) :=
  (PowerPayments.widths movement).property

/-- The common paid half-width is bounded by every actual saved moving width. -/
private theorem width_paid (component : Fin products.components.components.length) :
    (OuterRadius.inner payment).val ≤ (PowerPayments.values movement component).width.val :=
  OuterRadius.inner_le_extra payment (combinedWidths_movement (PowerPayments.width_member movement component))

/-- The origin remains in the actual common square without any parameter-apartness assumption. -/
private theorem zero_inside : (OuterRadius.box payment).Contains (0 : Canonical) :=
  OuterRadius.zero_inside payment

/-- The moving-output Search retains its requested floor independently of the parameter-root request. -/
private theorem movement_floor (component : Fin products.components.components.length) :
    7 ≤ (PowerPayments.outputRequest movement component).stage :=
  (PowerPayments.outputRequest movement component).lower

/-- Use the same actual positive outer radius as one fixed rational affine point. -/
private def point : Canonical := ⟨(OuterRadius.radius payment).val, 0⟩

/-- The fixed point meets the exact original squared outer-radius payment. -/
private theorem outside : (OuterRadius.radius payment).val ^ 2 ≤ normSq point :=
  radius_point (OuterRadius.radius payment).val

/-- The actual retained divided base power has degree at least two in this mixed case. -/
private theorem power_two : 2 ≤ (OuterRadius.power payment).val :=
  Eq.mpr (congrArg (fun value : Nat => 2 ≤ value)
    ((OuterRadius.power payment).property.1.trans base)) (by decide)

/-- Prepare the actual complete parameter-root Family at a third independent request. -/
private def roots : OuterRadius.ParameterRoots payment point outside 11 :=
  prepareParameterRoots (mixed63) products charts rows retained payment point outside power_two 11

/-- Prepare all original component/native-position unit outputs from those SAME saved parameter roots. -/
private def inputs : ParameterRoots.Inputs roots :=
  ParameterRoots.prepareInputs products charts rows retained payment point outside 11 roots

/-- Every actual resampled parameter stays in the same saved common paid square at an explicit finite stage. -/
private theorem parameter_inside (index : Fin (ParameterRoots.degree roots).val.value) :
    (OuterRadius.box payment).Contains ((ParameterRoots.parameter roots index).sample 5) :=
  ParameterRoots.sample_box roots index 5

/-- The actual saved unit power stays in its selected leading-power box at a later paid observation.

The parameter-root and moving-output requests remain distinct. This reads
one same materialized component/native output and its original source box.
-/
private theorem powered_inside (component : Fin products.components.components.length)
    (position : Fin (products.components.component component).2.labels.length) :
    ((LeadingPowers.frame powers).track (LeadingPowers.owner powers component)).val.initial.box.Contains
      ((ParameterRoots.Inputs.get inputs component position).geometric.sample
        ((PowerPayments.outputRequest movement component).stage + 2) ^
          (OuterRadius.power payment).val) := by
  have original := PowerPayments.sample_inside movement component (OuterRadius.inner payment).val
    (OuterRadius.inner payment).property.2.le (width_paid component)
    (ParameterRoots.parameter roots (ParameterRoots.nativeIndex roots component position))
    (ParameterRoots.Inputs.get inputs component position)
    (fun stage => ParameterRoots.sample_box roots (ParameterRoots.nativeIndex roots component position) stage)
    (Nat.le_add_right _ 2)
  exact Eq.mpr (congrArg (fun exponent : Nat =>
    ((LeadingPowers.frame powers).track (LeadingPowers.owner powers component)).val.initial.box.Contains
      ((ParameterRoots.Inputs.get inputs component position).geometric.sample
        ((PowerPayments.outputRequest movement component).stage + 2) ^ exponent))
      (OuterRadius.power payment).property.1) original

end SixThree

end TestPurelib.Curves.Superelliptic.Infinity.Parameters.SixSheet
