module

public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Domain
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Preparation
import Purelib.Data.Rat.List.Minimum
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius
import Purelib.RootIsolation.Power.Track.Value
import Purelib.Data.Gaussian.NormSq.Bounds
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.InverseModel
import Purelib.Approximation.Rational.Geometric.Search

/-! Reciprocal parameters, residual containment and track requests for retained outer-radius payments. -/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive (ValuePreparation InversePreparation)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Riemann.Normalization
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension}

namespace ReciprocalPreparation

variable {charts : ComponentCoordinates prepared} {rows : curve.RowPolynomials coefficients} {start : Nat}

namespace OuterRadius

variable {retained : ReciprocalPreparation charts rows start}
  {extra : Option (List Fraction.Rational)}

/-- The same outer affine radius makes each original reciprocal target small enough for all component domains. -/
theorem reciprocal_bound (payment : OuterRadius retained extra) {point : Canonical}
    (outside : payment.radius.val ^ 2 ≤ normSq point) :
    point ≠ 0 ∧ normSq point⁻¹ ≤ payment.target.val :=
  Gaussian.NormSq.reciprocal_le_of_outer_payment
    payment.radius.property.2.2.1 payment.target.property.2 payment.radius.property.2.2.2 outside

/-- The actual outer payment and power residual put the same parameter in the retained common square.

The displayed exponent, positive target and actual reciprocal bound are
those retained before the source grid. This statement retains the common
box needed by every additional spatial payment as well as seed containment.
-/
theorem parameter_box (payment : OuterRadius retained extra) {point parameter : Canonical}
    (outside : payment.radius.val ^ 2 ≤ normSq point)
    (residual : normSq (parameter ^ curve.infinityBasePower - point⁻¹) ≤ payment.target.val) :
    payment.box.Contains parameter := by
  have targetBound : normSq point⁻¹ ≤ (payment.inner.val ^ 2) ^ payment.power.val / 4 :=
    (payment.reciprocal_bound outside).2.trans_eq payment.target.property.1
  have powerResidual : normSq (parameter ^ payment.power.val - point⁻¹) ≤
      (payment.inner.val ^ 2) ^ payment.power.val / 4 :=
    ((congrArg (fun power : Nat => normSq (parameter ^ power - point⁻¹))
      payment.power.property.1).trans_le residual).trans_eq payment.target.property.1
  exact Box.Square.Centered.centeredBox_contains_of_power_residual_le
    payment.power.property.2 payment.inner.property.2.le targetBound powerResidual

/-- An actual paid power residual puts its parameter in every saved component Model domain.

The original positive divided power is used, including one. The residual
is the actual reading at this parameter, not endpoint membership or an
assumed uniform approximation remainder.
-/
theorem parameter_inside (payment : OuterRadius retained extra) {point parameter : Canonical}
    (outside : payment.radius.val ^ 2 ≤ normSq point)
    (residual : normSq (parameter ^ curve.infinityBasePower - point⁻¹) ≤ payment.target.val)
    (component : Fin prepared.components.components.length) :
    point ≠ 0 ∧ (retained.seed component).domain.StrictContains parameter := by
  exact ⟨(payment.reciprocal_bound outside).1,
    payment.inside_seed component (payment.parameter_box outside residual)⟩

/-- The genuine reciprocal parameter enters every saved component domain when the divided power is one. -/
theorem reciprocal_inside (payment : OuterRadius retained extra)
    (reciprocal : curve.infinityBasePower = 1) {point : Canonical}
    (outside : payment.radius.val ^ 2 ≤ normSq point)
    (component : Fin prepared.components.components.length) :
    (retained.seed component).domain.StrictContains point⁻¹ := by
  have zeroResidual : normSq ((point⁻¹) ^ curve.infinityBasePower - point⁻¹) = 0 :=
    (congrArg (fun power : Nat => normSq ((point⁻¹) ^ power - point⁻¹)) reciprocal).trans (by
      rewrite [pow_one, Gaussian.Basic.sub_self, Gaussian.Norm.Basic.normSq_zero]
      rfl)
  exact (payment.parameter_inside outside
    (zeroResidual.trans_le payment.target.property.2.le) component).2

/-- Pay the actual residual scale of one supplied original power-root track once. -/
def prepareTrackRequest (payment : OuterRadius retained extra)
    {parameter : Canonical} {degree : Nat.Positive.RootDegree} {ambient : Box}
    (track : Power.Track parameter degree ambient) (start : Nat) :
    Approximation.Rational.Geometric.Search.Selection track.residualScale start payment.target.val :=
  Approximation.Rational.Geometric.Search.Selection.build track.residualScale track.residualScale_nonneg
    start payment.target.val payment.target.property.2

/-- A later actual original track sample satisfies the paid parameter-domain condition.

The request uses the supplied track's original residual scale and starting
index. The finite index is independent of component lookup and every unit
bank remains the same saved component preparation.
-/
theorem track_sample_inside (payment : OuterRadius retained extra) {point : Canonical}
    (outside : payment.radius.val ^ 2 ≤ normSq point)
    {degree : Nat.Positive.RootDegree} {ambient : Box}
    (track : Power.Track point⁻¹ degree ambient) (samePower : degree.value = curve.infinityBasePower)
    {requested : Nat}
    (request : Approximation.Rational.Geometric.Search.Selection track.residualScale requested payment.target.val)
    (index : Nat) (later : request.stage ≤ index)
    (component : Fin prepared.components.components.length) :
    (retained.seed component).domain.StrictContains (track.approximation.sample index) := by
  have actual := track.sample_residual_le index
  have residual : normSq (track.approximation.sample index ^ curve.infinityBasePower - point⁻¹) ≤
      payment.target.val :=
    (congrArg (fun power : Nat => normSq (track.approximation.sample index ^ power - point⁻¹))
      samePower.symm).trans_le (actual.trans (request.later_accurate later).le)
  exact (payment.parameter_inside outside residual component).2

end OuterRadius

end ReciprocalPreparation

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates
