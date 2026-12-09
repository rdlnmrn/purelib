module

public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Preparation
import Purelib.Data.List.Membership
import Purelib.Data.Rat.List.Minimum
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius
import Purelib.RootIsolation.Power.Track.Value
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.InverseModel

/-! Common boxes and original seed-domain containment for retained outer-radius payments. -/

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

/-- The same outer-radius condition on the supplied affine point. -/
@[expose] def Outside (payment : OuterRadius retained extra) (point : Canonical) : Prop :=
  payment.radius.val ^ 2 ≤ normSq point

/-- The common parameter half-width lies strictly below each same retained seed radius. -/
theorem inner_lt_seed (payment : OuterRadius retained extra)
    (component : Fin prepared.components.components.length) :
    payment.inner.val < (retained.seed component).radiusData.val := by
  exact payment.inner.property.1.trans_lt (payment.radii.minimum_lt_seed component)

/-- The same common positive minimum pays every occurrence of the actual retained extra-width list. -/
theorem inner_le_extra {widths : List Fraction.Rational} (payment : OuterRadius retained (some widths))
    {width : Fraction.Rational} (member : width ∈ widths) : payment.inner.val ≤ width := by
  have included : width ∈ payment.radii.val :=
    Eq.mpr (congrArg (fun values : List Fraction.Rational => width ∈ values) payment.radii.property)
      (Data.List.Membership.mem_append.mpr (Or.inr member))
  exact payment.inner.property.1.trans_le (Rat.List.Minimum.positiveMinimum_le_of_mem included)

/-- The common closed parameter square retains the original zero center. -/
@[expose] def box (payment : OuterRadius retained extra) : Box :=
  Box.Square.Centered.BoxTransport.centeredBox 0 payment.inner.val payment.inner.property.2.le

/-- The common parameter box contains zero without any parameter-apartness premise. -/
theorem zero_inside (payment : OuterRadius retained extra) : payment.box.Contains 0 :=
  (Box.Square.Centered.centeredBox_strict_center 0 payment.inner.property.2).contains

/-- The common closed parameter square is strictly inside every saved original Model domain. -/
theorem strict_seed (payment : OuterRadius retained extra)
    (component : Fin prepared.components.components.length) :
    payment.box.StrictInterior (retained.seed component).domain := by
  exact (retained.seed component).centeredBox_strict_domain
    0 (congrArg ObservationNeighborhood.center charts.site.property).symm
    payment.inner.property.2.le (payment.inner_lt_seed component)

/-- Every common-box point lies strictly inside the same saved component domain. -/
theorem inside_seed (payment : OuterRadius retained extra)
    (component : Fin prepared.components.components.length)
    {point : Canonical} (inside : payment.box.Contains point) :
    (retained.seed component).domain.StrictContains point :=
  let strict := payment.strict_seed component
  ⟨strict.left.trans_le inside.1, inside.2.1.trans_lt strict.right,
    strict.bottom.trans_le inside.2.2.1, inside.2.2.2.trans_lt strict.top⟩

end OuterRadius

end ReciprocalPreparation

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates
