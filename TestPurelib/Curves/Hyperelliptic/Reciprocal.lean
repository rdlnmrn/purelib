module

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Coordinates
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRootOwners
import Purelib.Examples.Curves.Legendre.Prepared.RealMinusOne
import Purelib.Curves.Hyperelliptic.Periods.PeriodCurves

namespace TestPurelib.Curves.Hyperelliptic.Reciprocal

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Examples.Curves.Legendre.Prepared
open Purelib.Curves.Hyperelliptic.Periods
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Algebra.Quadratic.Pair.Polynomial (Expression)

/-- The exact nonzero affine coordinate used by both degree shapes. -/
private def affine : Canonical := 2

/-- The same inverse coordinate, represented by its exact rational components. -/
private def inverse : Canonical := ⟨Cast.fromInt 1 / Cast.fromInt 2, 0⟩

/-- The genus-one standard differential has exponent zero. -/
private def differential : Differential 1 := ⟨⟨0, by decide⟩⟩

/-- The inverse coordinate is obtained from the original affine coordinate. -/
private theorem affine_inverse : affine⁻¹ = inverse := by decide +kernel

open Purelib.Geometry.Projective

/-- A complex rescaling of the finite source sixteen, strictly outside the original outer square. -/
private def exterior : Line.GaussianLine := ⟨⟨0, 32⟩, ⟨0, 2⟩⟩

/-- The scaled source satisfies the odd curve’s actual coefficient radius. -/
private theorem oddExterior : ReciprocalExteriorCollar.Exterior RealMinusOne.curve exterior := by
  unfold ReciprocalExteriorCollar.Exterior
  decide +kernel

/-- A non-unit rescaling of the point at infinity. -/
private def pole : Line.GaussianLine := ⟨⟨0, 2⟩, 0⟩

/-- The even curve admits the rescaled pole at its own coefficient radius. -/
private theorem evenPole : ReciprocalExteriorCollar.Exterior PeriodCurves.quarticCurve pole := by
  unfold ReciprocalExteriorCollar.Exterior
  decide +kernel

/-- Either original odd-degree winding sheet can be handed through the same rescaled reading.
The reciprocal overlap uses the exact regular channel cached at the homogeneous quotient. -/
example {collar : ReciprocalExteriorCollar.Data RealMinusOne.curve}
    (cap : ReciprocalInnerInverse.Data RealMinusOne.curve collar) (sheet : Fin 2) :
    let reading := Disk.Owners.ExteriorReading.build (x := exterior) RealMinusOne.curve (Or.inl (by decide)) oddExterior
    let original : Owner (RealMinusOne.curve.polynomial.eval 16) := Owner.independent (by decide +kernel) sheet
    let regular := reading.atCap cap
    let owned := Disk.Coordinates.SourcePoint.ofReading cap reading
      (by decide : exterior.Equivalent (Line.Proj.affine 16)) original regular
    owned.coordinates.regular = (by decide +kernel : exterior.q / exterior.p = (16 : Canonical)⁻¹) ▸ regular :=
  rfl

/-- A rescaled point at infinity reads the regular even-degree cap at the origin. -/
example {collar : ReciprocalExteriorCollar.Data PeriodCurves.quarticCurve}
    (cap : ReciprocalInnerInverse.Data PeriodCurves.quarticCurve collar) :
    let reading := Disk.Owners.ExteriorReading.build (x := pole) PeriodCurves.quarticCurve (Or.inl (by decide)) evenPole
    (reading.atCap cap).channel.samples.parameter = cap.polynomial.eval 0 := by
  dsimp only
  let reading := Disk.Owners.ExteriorReading.build (x := pole) PeriodCurves.quarticCurve (Or.inl (by decide)) evenPole
  exact (reading.atCap cap).channel.samples.parameter_eq.trans (congrArg cap.polynomial.eval
    (by decide +kernel : pole.q / pole.p = 0))

/-- Both original winding sheets are retained at the odd-degree curve's nonzero affine radicand. -/
private def oddOwner (sheet : Fin 2) : Owner (RealMinusOne.curve.polynomial.eval affine) :=
  Owner.independent (by change (⟨6, 0⟩ : Canonical) ≠ 0; decide +kernel) sheet

/-- Both original winding sheets are retained at the even-degree curve's nonzero affine radicand. -/
private def evenOwner (sheet : Fin 2) : Owner (PeriodCurves.quarticCurve.polynomial.eval affine) :=
  Owner.independent (by change (⟨15, 0⟩ : Canonical) ≠ 0; decide +kernel) sheet

/-- The odd-degree reciprocal root is scaled from its original affine occurrence. -/
private def oddRoot (sheet : Fin 2) :=
  ReciprocalRootNames.ofOwner RealMinusOne.curve affine (by decide +kernel) (oddOwner sheet)

/-- The even-degree reciprocal root is scaled from its original affine occurrence. -/
private def evenRoot (sheet : Fin 2) :=
  ReciprocalRootNames.ofOwner PeriodCurves.quarticCurve affine (by decide +kernel) (evenOwner sheet)

/-- The odd-degree coefficient retains the original inverse-coordinate denominator guard. -/
private def oddCoefficient (sheet : Fin 2) :=
  ReciprocalRootNames.ScaledRoot.Coefficients.build (oddRoot sheet) differential (by decide +kernel)

/-- The even-degree coefficient retains the original inverse-coordinate denominator guard. -/
private def evenCoefficient (sheet : Fin 2) :=
  ReciprocalRootNames.ScaledRoot.Coefficients.build (evenRoot sheet) differential (by decide +kernel)

/-- The odd-degree pullback check is derived from the actual constructor for either original sheet. -/
private theorem odd_checked (sheet : Fin 2) :
    (oddCoefficient sheet).pullback.Equal (oddCoefficient sheet).scaling.target.source :=
  (oddCoefficient sheet).equal

/-- The even-degree pullback check is derived from the actual constructor for either original sheet. -/
private theorem even_checked (sheet : Fin 2) :
    (evenCoefficient sheet).pullback.Equal (evenCoefficient sheet).scaling.target.source :=
  (evenCoefficient sheet).equal

/-- Odd-degree attachment transports the same cached pair to the actual winding owner. -/
private def oddOwned (sheet : Fin 2) :=
  ReciprocalRootOwners.Coefficient.build (oddCoefficient sheet) (ReciprocalRootOwners.attach (oddRoot sheet))

/-- Even-degree attachment transports the same cached pair to the actual winding owner. -/
private def evenOwned (sheet : Fin 2) :=
  ReciprocalRootOwners.Coefficient.build (evenCoefficient sheet) (ReciprocalRootOwners.attach (evenRoot sheet))

/-- The actual odd-degree construction derives the Jacobian law on either original sheet. -/
private def odd_transport (sheet : Fin 2) :=
  ReciprocalRootOwners.coefficient_transport differential affine (oddOwned sheet)

/-- The actual even-degree construction derives the Jacobian law on either original sheet. -/
private def even_transport (sheet : Fin 2) :=
  ReciprocalRootOwners.coefficient_transport differential affine (evenOwned sheet)

/-- The odd-degree guarded pullback reads the exact coefficient minus eight thirds for either original sheet. -/
private theorem odd_coefficient_readback (sheet : Fin 2) :
    (oddCoefficient sheet).denotation.value.im = (⟨Cast.fromInt (-8) / Cast.fromInt 3, 0⟩ : Canonical) := by
  have readback := congrArg (fun value => value.im) (oddCoefficient sheet).denotation.value_eq
  have evaluated : ((oddCoefficient sheet).pullback.evaluate affine⁻¹).im =
      (⟨Cast.fromInt (-8) / Cast.fromInt 3, 0⟩ : Canonical) := by
    rewrite [(oddCoefficient sheet).pullback_eq, affine_inverse]
    decide +kernel
  exact readback.trans evaluated

/-- The even-degree guarded pullback reads the exact coefficient minus sixteen fifteenths for either original sheet. -/
private theorem even_coefficient_readback (sheet : Fin 2) :
    (evenCoefficient sheet).denotation.value.im = (⟨Cast.fromInt (-16) / Cast.fromInt 15, 0⟩ : Canonical) := by
  have readback := congrArg (fun value => value.im) (evenCoefficient sheet).denotation.value_eq
  have evaluated : ((evenCoefficient sheet).pullback.evaluate affine⁻¹).im =
      (⟨Cast.fromInt (-16) / Cast.fromInt 15, 0⟩ : Canonical) := by
    rewrite [(evenCoefficient sheet).pullback_eq, affine_inverse]
    decide +kernel
  exact readback.trans evaluated

/-- Odd-degree reversal retains the zero affine constant term and the ramified chart origin. -/
private theorem odd_origin :
    RealMinusOne.curve.polynomial.eval 0 = 0 ∧
    HyperellipticReciprocal.originOrder RealMinusOne.curve = 1 ∧
    (HyperellipticReciprocal.polynomial RealMinusOne.curve).eval 0 = 0 := by decide +kernel

/-- The even-degree reciprocal radicand is regular at the chart origin. -/
private theorem even_origin :
    HyperellipticReciprocal.originOrder PeriodCurves.quarticCurve = 0 ∧
    (HyperellipticReciprocal.polynomial PeriodCurves.quarticCurve).eval 0 = 1 := by decide +kernel

/-- At the even-degree origin the reduced expression is admitted while the original affine pullback guard fails. -/
private theorem even_origin_domain :
    (HyperellipticReciprocal.coefficientExpression
      (HyperellipticReciprocal.polynomial PeriodCurves.quarticCurve) differential).Defined 0 ∧
    ¬ (HyperellipticReciprocal.pullbackExpression
      (HyperellipticReciprocal.polynomial PeriodCurves.quarticCurve) differential).Defined 0 := by decide +kernel

/-- A deliberately inexact affine root candidate retains its nonzero residual under reciprocal transport. -/
private theorem odd_inexact_residual :
    HyperellipticReciprocal.rootCoordinate 1 inverse 1 ^ 2 -
      (HyperellipticReciprocal.polynomial RealMinusOne.curve).eval inverse =
      inverse ^ 4 * (1 ^ 2 - RealMinusOne.curve.polynomial.eval inverse⁻¹) :=
  HyperellipticReciprocal.residual_identity RealMinusOne.curve inverse 1 (by decide +kernel)

/-- The deliberately inexact odd-degree candidate is not silently treated as an exact root. -/
private theorem odd_inexact_nonzero :
    HyperellipticReciprocal.rootCoordinate 1 inverse 1 ^ 2 -
      (HyperellipticReciprocal.polynomial RealMinusOne.curve).eval inverse ≠ 0 := by decide +kernel

end TestPurelib.Curves.Hyperelliptic.Reciprocal
