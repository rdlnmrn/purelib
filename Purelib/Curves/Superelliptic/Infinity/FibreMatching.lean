module

public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.HigherPower
public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Reciprocal
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Superelliptic.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Curves.Superelliptic.Sheets.Construction
import Purelib.Polynomial.Dense.Gaussian.Bounds.LeadingDominance
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius

open Purelib.RootIsolation.Residual

/-!
# Ordinary fibre acquisition for infinity images

The paid outer radius supplies the ordinary fibre used by the higher-power and reciprocal matching constructions.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.RootIsolation
open Purelib.RootIsolation.Progressive.Power.Frame
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {extra : Option (List Fraction.Rational)}

namespace OuterRadius

section FibreAcquisition

open Purelib.Polynomial.Dense.Gaussian.Bounds

/-- The paid outer radius excludes zeros of the same original defining polynomial.

Only positive degree, the retained coefficient-radius comparison and the
actual point's quadrance are used. The polynomial may have degree one.
-/
theorem eval_ne_zero (payment : OuterRadius retained extra) {point : Canonical}
    (outside : payment.radius.val ^ 2 ≤ normSq point) : curve.polynomial.eval point ≠ 0 :=
  LeadingDominance.exterior_eval_ne_zero curve.degreePositive
    ((Arithmetic.pow_le_pow_direct
      (RootRadius.denseLargeSquareRadius_pos curve.polynomial).le
      payment.radius.property.2.1 2).trans outside)

/-- Acquire the complete original ordinary fibre at one point paid by the retained outer radius.

The original polynomial is evaluated once and its nonzero proof is derived
from the same paid exterior bound. The original curve fibre preparation
retains the actual frame, Family and output vector; no external fibre bank
or nonvanishing certificate is requested.
-/
def prepareOrdinaryFibre (payment : OuterRadius retained extra)
    (point : Canonical) (outside : payment.radius.val ^ 2 ≤ normSq point) : Curve.FibrePreparation curve point :=
  let value := curve.polynomial.eval point
  let radicand : Curve.FibrePreparation.Radicand curve point := ⟨value, rfl, payment.eval_ne_zero outside⟩
  curve.prepareFibre point radicand

namespace ParameterRoots

variable {payment : OuterRadius retained extra} {point : Canonical}
  {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}

/-- The automatically acquired ordinary fibre and matching of the same original higher-power inputs. -/
@[expose] def FibreMatchingAt (roots : payment.ParameterRoots point outside requested) (inputs : roots.Inputs) :=
  (fibre : Curve.FibrePreparation curve point) ×
    FibreMatching roots inputs fibre.radicand.val fibre.radicand.property.2 fibre.frame fibre.family fibre.outputs

/-- Acquire the ordinary fibre once and match every actual higher-power input to its original saved outputs.

The original component/position cache, selections and bijection are produced
by the supplied-bank matcher. The exact ordinary bank used by that matcher
remains part of the returned value; no external nonvanishing or fibre bank
certificate is requested.
-/
def prepareFibreMatchingAt (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (retained : ReciprocalPreparation charts rows start) {movementStart : Nat}
    (radius : ParameterRadius retained movementStart)
    (payment : OuterRadius retained radius.extraWidths) (payment_eq : payment = radius.payment)
    (point : Canonical) (outside : payment.radius.val ^ 2 ≤ normSq point) (requested : Nat)
    (roots : payment.ParameterRoots point outside requested) (inputs : roots.Inputs) :
    FibreMatchingAt roots inputs := by
  let fibre := payment.prepareOrdinaryFibre point outside
  let matching := prepareFibreMatching curve prepared charts rows retained radius payment payment_eq
    point outside requested roots inputs fibre.radicand.val fibre.radicand.property.1
      fibre.radicand.property.2 fibre.frame fibre.family fibre.outputs
  exact ⟨fibre, matching⟩

namespace FibreMatchingAt

variable {roots : payment.ParameterRoots point outside requested} {inputs : roots.Inputs}

/-- Read the same automatically acquired ordinary fibre, including its actual frame and output vector. -/
def fibre (matched : FibreMatchingAt roots inputs) : Curve.FibrePreparation curve point := matched.1

/-- Read the same original paired-image matching into that retained ordinary bank. -/
def matching (matched : FibreMatchingAt roots inputs) :
    FibreMatching roots inputs matched.fibre.radicand.val matched.fibre.radicand.property.2
      matched.fibre.frame matched.fibre.family matched.fibre.outputs := matched.2

end FibreMatchingAt

end ParameterRoots

namespace ReciprocalInputs

variable {payment : OuterRadius retained extra} {point : Canonical}
  {outside : payment.radius.val ^ 2 ≤ normSq point} {one : curve.infinityBasePower = 1}

/-- The automatically acquired ordinary fibre and matching of the same genuine reciprocal inputs. -/
@[expose] def FibreMatchingAt (inputs : payment.ReciprocalInputs point outside one) :=
  (fibre : Curve.FibrePreparation curve point) ×
    FibreMatching inputs fibre.radicand.val fibre.radicand.property.2 fibre.frame fibre.family fibre.outputs

/-- Acquire the ordinary fibre once and match the same reciprocal component images to its retained outputs.

The genuine reciprocal branch keeps its one saved parameter and component
outputs. Its existing shared-division matcher receives this same acquired
bank, with original quotient comparison and source separation before the
finite count equality is used.
-/
def prepareFibreMatchingAt (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (retained : ReciprocalPreparation charts rows start) (payment : OuterRadius retained extra)
    (point : Canonical) (outside : payment.radius.val ^ 2 ≤ normSq point) (one : curve.infinityBasePower = 1)
    (inputs : payment.ReciprocalInputs point outside one) : FibreMatchingAt inputs := by
  let fibre := payment.prepareOrdinaryFibre point outside
  let matching := prepareFibreMatching curve prepared charts rows retained payment point outside one inputs
    fibre.radicand.val fibre.radicand.property.1 fibre.radicand.property.2 fibre.frame fibre.family fibre.outputs
  exact ⟨fibre, matching⟩

namespace FibreMatchingAt

variable {inputs : payment.ReciprocalInputs point outside one}

/-- Read the same automatically acquired original ordinary fibre. -/
def fibre (matched : FibreMatchingAt inputs) : Curve.FibrePreparation curve point := matched.1

/-- Read the same original reciprocal-image matching into that retained bank. -/
def matching (matched : FibreMatchingAt inputs) :
    FibreMatching inputs matched.fibre.radicand.val matched.fibre.radicand.property.2
      matched.fibre.frame matched.fibre.family matched.fibre.outputs := matched.2

end FibreMatchingAt

end ReciprocalInputs

end FibreAcquisition

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end
