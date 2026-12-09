module

public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Domain
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Preparation
import Purelib.Data.Rat.List.Minimum
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius
import Purelib.RootIsolation.Power.Track.Value
public import Purelib.Geometry.Projective.Chordal.Enclosure.Infinity
import Purelib.Geometry.Projective.Chordal.Equivalence
import Purelib.Geometry.Projective.Chordal.Reciprocal
import Purelib.Geometry.Projective.Chordal.Affine
import Purelib.Data.Gaussian.Field
import Purelib.Geometry.Projective.Line.Power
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

open Geometry.Projective

/-- The closed chordal neighborhood of infinity paid for by the original common outer radius. -/
@[expose] def Exterior (payment : OuterRadius retained extra) (x : Line.GaussianLine) : Prop :=
  Chordal.Basic.chordalSq x Line.Proj.omega ≤ 1 / (1 + payment.radius.val ^ 2)

/-- Test a saved parameter enclosure against the common outer radius after the original ramified map. -/
def inspectParameters (payment : OuterRadius retained extra) {Candidate : Line.GaussianLine → Sort u}
    (enclosure : Chordal.Enclosure Candidate) :
    Chordal.Enclosure.InfinityResult Candidate (projectiveBase curve) (projectiveBase curve enclosure.center)
      (Chordal.powerFactor curve.infinityBasePower * enclosure.radiusSq) (1 / (1 + payment.radius.val ^ 2)) :=
  enclosure.inspectReciprocalPower curve.infinityBasePower _

/-- On an affine representative the projective neighborhood is the original closed exterior disk. -/
theorem exterior_affine (payment : OuterRadius retained extra) (point : Canonical) :
    payment.Exterior (Line.Proj.affine point) ↔ payment.Outside point :=
  Chordal.Affine.chordalSq_omega_le_iff (Arithmetic.sq_nonneg_direct _)

/-- Every admitted homogeneous representative has a finite reciprocal in the original paid disk.
The numerator stays nonzero even when the original denominator vanishes at infinity. -/
theorem reciprocal_reading (payment : OuterRadius retained extra) {x : Line.GaussianLine}
    (valid : Line.Gaussian.Proj.HasNonzeroCoordinate x) (outside : payment.Exterior x) :
    x.p ≠ 0 ∧ normSq (x.q / x.p) ≤ payment.target.val := by
  have oneLe := payment.radius.property.2.2.1
  have positive := (by decide : (0 : Fraction.Rational) < 1).trans_le oneLe
  have square : payment.radius.val ≤ payment.radius.val ^ 2 := by
    apply (show payment.radius.val = 1 * payment.radius.val from (_root_.one_mul _).symm).trans_le
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct oneLe positive.le).trans_eq (pow_two _).symm
  apply Chordal.Reciprocal.reading_of_exterior valid (Arithmetic.exact_rational_sq_pos positive.ne')
    _ outside
  exact (payment.radius.property.2.2.2.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct square
    payment.target.property.2.le)).trans_eq (_root_.mul_comm _ _)

/-- The same outer affine radius makes each original reciprocal target small enough for all component domains. -/
theorem reciprocal_bound (payment : OuterRadius retained extra) {point : Canonical}
    (outside : payment.radius.val ^ 2 ≤ normSq point) :
    point ≠ 0 ∧ normSq point⁻¹ ≤ payment.target.val := by
  have read := payment.reciprocal_reading (Line.Gaussian.Proj.affine_hasNonzeroCoordinate point)
    ((payment.exterior_affine point).mpr outside)
  exact ⟨read.1, (congrArg normSq (Gaussian.Basic.one_mul point⁻¹)).symm.trans_le read.2⟩

/-- The actual outer payment and power residual put the same parameter in the retained common square.

The displayed exponent, positive target and actual reciprocal bound are
those retained before the source grid. This statement retains the common
box needed by every additional spatial payment as well as seed containment.
-/
theorem projective_parameter_box (payment : OuterRadius retained extra) {x : Line.GaussianLine}
    (valid : Line.Gaussian.Proj.HasNonzeroCoordinate x) (outside : payment.Exterior x) {parameter : Canonical}
    (residual : normSq (parameter ^ curve.infinityBasePower - x.q / x.p) ≤ payment.target.val) :
    payment.box.Contains parameter := by
  have targetBound := (payment.reciprocal_reading valid outside).2.trans_eq payment.target.property.1
  have powerResidual := ((congrArg (fun power : Nat => normSq (parameter ^ power - x.q / x.p))
    payment.power.property.1).trans_le residual).trans_eq payment.target.property.1
  exact Box.Square.Centered.centeredBox_contains_of_power_residual_le
    payment.power.property.2 payment.inner.property.2.le targetBound powerResidual

/-- An exact ramified parameter whose homogeneous base lies in the exterior enters every original component seed.
The argument uses the primitive exponent also at parameter zero, where the base equals infinity. -/
theorem parameter_inside_of_projectiveBase (payment : OuterRadius retained extra) {p : Line.GaussianLine}
    (valid : Line.Gaussian.Proj.HasNonzeroCoordinate p) (outside : payment.Exterior (projectiveBase curve p)) :
    p.q ≠ 0 ∧ ∀ component : Fin prepared.components.components.length,
      (retained.seed component).domain.StrictContains (Line.Gaussian.Proj.affineReading p) := by
  have imageValid := Line.Proj.reciprocalPower_valid valid curve.infinityBasePower
  have image := payment.reciprocal_reading imageValid outside
  have den : p.q ≠ 0 := by
    intro zero
    apply image.1
    change p.q ^ curve.infinityBasePower = 0
    rw [zero, zero_pow curve.infinityBasePower_pos.ne']
  let parameter := Line.Gaussian.Proj.affineReading p
  have same := Line.Proj.reciprocalPower_equivalent
    (Line.Gaussian.Proj.equivalent_affineReading p den) curve.infinityBasePower
  have transport := Chordal.Equivalence.chordalSq_eq_of_equivalent_left imageValid
    (Line.Proj.reciprocalPower_valid (Line.Gaussian.Proj.affine_hasNonzeroCoordinate parameter) _) same Line.Proj.omega
  have affineOutside : payment.Exterior ((Line.Proj.affine parameter).reciprocalPower curve.infinityBasePower) :=
    transport.symm.trans_le outside
  refine ⟨den, fun component => ?_⟩
  rw [Line.Proj.reciprocalPower_affine] at affineOutside
  apply payment.inside_seed component
  apply payment.projective_parameter_box (Or.inl (by decide : (1 : Canonical) ≠ 0)) affineOutside
  change normSq (parameter ^ curve.infinityBasePower - parameter ^ curve.infinityBasePower / 1) ≤ _
  rw [show parameter ^ curve.infinityBasePower / 1 = parameter ^ curve.infinityBasePower from
    (Gaussian.Basic.mul_one _ : parameter ^ curve.infinityBasePower * 1 = _), Gaussian.Basic.sub_self,
    Gaussian.Norm.Basic.normSq_zero]
  exact payment.target.property.2.le

/-- A paid parameter enclosure puts the finite reading of each candidate in every original component seed.
An unresolved margin or an excluded ramified image is returned with its original evidence. -/
def inspectParameterSeeds (payment : OuterRadius retained extra) {Candidate : Line.GaussianLine → Sort u}
    (enclosure : Chordal.Enclosure Candidate) :
    Chordal.Enclosure.InfinityDecision Candidate (projectiveBase curve) (projectiveBase curve enclosure.center)
      (Chordal.powerFactor curve.infinityBasePower * enclosure.radiusSq) (1 / (1 + payment.radius.val ^ 2))
      (∀ {p}, Candidate p → p.q ≠ 0 ∧ ∀ component : Fin prepared.components.components.length,
        (retained.seed component).domain.StrictContains (Line.Gaussian.Proj.affineReading p)) :=
  (payment.inspectParameters enclosure).mapWithin fun admitted {_} candidate =>
    payment.parameter_inside_of_projectiveBase (enclosure.valid candidate) (admitted candidate)

/-- At a finite exterior reading the same residual test uses the inverse of the original affine point. -/
theorem parameter_box (payment : OuterRadius retained extra) {point parameter : Canonical}
    (outside : payment.radius.val ^ 2 ≤ normSq point)
    (residual : normSq (parameter ^ curve.infinityBasePower - point⁻¹) ≤ payment.target.val) :
    payment.box.Contains parameter := by
  apply payment.projective_parameter_box (Line.Gaussian.Proj.affine_hasNonzeroCoordinate point)
    ((payment.exterior_affine point).mpr outside)
  exact (congrArg (fun z => normSq (parameter ^ curve.infinityBasePower - z))
    (Gaussian.Basic.one_mul point⁻¹)).trans_le residual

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
