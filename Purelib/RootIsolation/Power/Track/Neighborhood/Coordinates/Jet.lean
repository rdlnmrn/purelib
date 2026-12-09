module

public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates
public import Purelib.RootIsolation.Track.Inverse.Target
public import Purelib.Polynomial.Dense.Gaussian.Jet
public import Purelib.Calculus.Jet.Progressive.Automatic.Arithmetic.Bound
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
public import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Exact
public import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Factor

open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction
open Purelib.Polynomial.Dense.Gaussian

/-!
# Progressive jets of original polynomial power-sheet coordinates

The original polynomial's exact displaced-value jet composes with the same
retained inverse target jet. Its original parameter-box diagonal supplies
the increment bound. Both original coordinate caches and the polynomial
Taylor coefficient remain in the stored composition data.
-/

public section

namespace Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Calculus.Jet.Progressive.Quadratic
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {degree : Nat.Positive.RootDegree} {count : Nat} {site : ObservationNeighborhood polynomial count}
  {ambient : Box} {track : Power.Track (polynomial.eval site.center) degree ambient}
  {neighborhood : Neighborhood polynomial degree site track}

/-- A point-independent slope-quadrance bound for the original inverse-polynomial coordinate map. -/
@[expose] def slopeBound (_coordinates : Coordinates neighborhood) : Fraction.Rational :=
  Bounds.Box.denseEvalNormMajorant (Dense.Gaussian.GCD.derivative polynomial) site.ambient *
    neighborhood.sourceSeparation.margin⁻¹

/-- A point-independent quadratic factor for the original inverse-polynomial map on its retained parameter box.

The original observation-ambient Taylor and derivative bounds control the
inner polynomial. The retained source margin and inverse factor control
the outer jet, with the actual parameter-box diagonal supplying its bound.
-/
@[expose] def quadraticFactor (coordinates : Coordinates neighborhood) : Fraction.Rational :=
  let coefficient := Bounds.Box.Taylor.denseTaylorRemainderBound polynomial site.ambient
  let slope := Bounds.Box.denseEvalNormMajorant (Dense.Gaussian.GCD.derivative polynomial) site.ambient
  2 * (neighborhood.sourceSeparation.margin⁻¹ * coefficient +
    coordinates.inverse.targetFactor * (2 * (slope + coefficient * coordinates.box.diagonalSq)) ^ 2)

/-- A retained polynomial power-sheet jet belonging to two exact original inverse coordinate programs.

The original parameter region and both cached coordinates remain indices.
The pair retains the Taylor coefficient with its exact specification and
an original target jet consuming those same inverse sample caches.
-/
@[expose] def Jet (coordinates : Coordinates neighborhood) (firstPoint secondPoint : Basic.Canonical)
    (firstInside : coordinates.box.Contains firstPoint) (secondInside : coordinates.box.Contains secondPoint)
    (first : coordinates.Coordinate firstPoint firstInside)
    (second : coordinates.Coordinate secondPoint secondInside) : Type :=
  { coefficient : Fraction.Rational //
    coefficient = Bounds.Box.Taylor.denseTaylorRemainderBound polynomial site.ambient } ×
    RootIsolation.Track.Inverse.Neighborhood.TargetJet (neighborhood := coordinates.inverse)
      (firstInside := coordinates.target_inside firstInside) (secondInside := coordinates.target_inside secondInside)
      first second

namespace Jet

/-- Construct the retained polynomial power-sheet jet from a supplied original Taylor coefficient cache. -/
@[expose] def ofBound (coordinates : Coordinates neighborhood) (firstPoint secondPoint : Basic.Canonical)
    (firstInside : coordinates.box.Contains firstPoint) (secondInside : coordinates.box.Contains secondPoint)
    (first : coordinates.Coordinate firstPoint firstInside) (second : coordinates.Coordinate secondPoint secondInside)
    (coefficient : Fraction.Rational)
    (coefficient_eq : coefficient =
      Bounds.Box.Taylor.denseTaylorRemainderBound polynomial site.ambient) :
    Jet coordinates firstPoint secondPoint firstInside secondInside first second :=
  ⟨⟨coefficient, coefficient_eq⟩,
    RootIsolation.Track.Inverse.Neighborhood.TargetJet.ofCoordinates
      (neighborhood := coordinates.inverse) (firstInside := coordinates.target_inside firstInside)
      (secondInside := coordinates.target_inside secondInside) first second⟩

/-- Prepare one polynomial power-sheet jet while retaining both original input caches and one Taylor coefficient. -/
@[expose] def ofCoordinates (coordinates : Coordinates neighborhood)
    (firstPoint secondPoint : Basic.Canonical)
    (firstInside : coordinates.box.Contains firstPoint) (secondInside : coordinates.box.Contains secondPoint)
    (first : coordinates.Coordinate firstPoint firstInside) (second : coordinates.Coordinate secondPoint secondInside) :
    Jet coordinates firstPoint secondPoint firstInside secondInside first second :=
  let coefficient := Bounds.Box.Taylor.denseTaylorRemainderBound polynomial site.ambient
  ofBound coordinates firstPoint secondPoint firstInside secondInside first second coefficient rfl

variable {coordinates : Coordinates neighborhood} {firstPoint secondPoint : Basic.Canonical}
  {firstInside : coordinates.box.Contains firstPoint} {secondInside : coordinates.box.Contains secondPoint}
  {first : coordinates.Coordinate firstPoint firstInside} {second : coordinates.Coordinate secondPoint secondInside}

/-- Construct the original inverse-polynomial jet at the exact displayed parameter increment.

The retained polynomial coefficient and original observation containment
give an exact inner jet. Its displaced output and base are literally the
outer target increment; the original parameter-box diagonal controls bounded
composition without shrinking that box or changing its coordinate programs.
-/
@[expose] def trace (jet : Jet coordinates firstPoint secondPoint firstInside secondInside first second) :
    Trace (fun _ => firstPoint - secondPoint) :=
  let inner := Dense.Gaussian.quadraticJet polynomial site.ambient (polynomial.eval site.center)
    jet.1.val jet.1.property firstPoint secondPoint
    (coordinates.box_refines.contains firstInside) (coordinates.box_refines.contains secondInside)
  Trace.Automatic.Arithmetic.composeAutomaticOnBound (Trace.exact inner) jet.2.trace coordinates.box.diagonalSq (by
    intro index
    rw [← Gaussian.Norm.Basic.normSq_eq_canonical (firstPoint - secondPoint)]
    exact coordinates.box.normSq_sub_le_diagonalSq firstInside secondInside)

/-- The composed polynomial power-sheet output agrees with the same original first inverse coordinate. -/
@[expose] def trace_output_equivalent
    (jet : Jet coordinates firstPoint secondPoint firstInside secondInside first second) :
    NamedEquivalent jet.trace.outputApproximation.toNamed first.value.name :=
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq jet.trace.outputApproximation
      jet.2.trace.outputApproximation (by intro index; rfl))).trans jet.2.trace_output_equivalent

/-- The composed polynomial power-sheet base agrees with the same original second inverse coordinate. -/
@[expose] def trace_base_equivalent
    (jet : Jet coordinates firstPoint secondPoint firstInside secondInside first second) :
    NamedEquivalent jet.trace.baseApproximation.toNamed second.value.name :=
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq jet.trace.baseApproximation
      jet.2.trace.baseApproximation (by intro index; rfl))).trans jet.2.trace_base_equivalent

/-- The composed slope is the actual original polynomial derivative times the same prepared inverse derivative. -/
@[expose] def trace_slope_equivalent
    (jet : Jet coordinates firstPoint secondPoint firstInside secondInside first second) :
    NamedEquivalent jet.trace.slopeApproximation.toNamed
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((Dense.Gaussian.GCD.derivative polynomial).eval secondPoint))
        second.inverseDerivative).name := by
  let scalar := (Dense.Gaussian.GCD.derivative polynomial).eval secondPoint
  let constant := Sequence.Constant.constantApproximation scalar
  let sampledScalar := CoherentNamed.ofApproximation constant
  let exactScalar := CoherentNamed.Coherence.exact scalar
  let sampledSlope := CoherentNamed.ofApproximation jet.2.trace.slopeApproximation
  have pointwise : NamedEquivalent (CoherentNamed.mul sampledScalar sampledSlope).name
      jet.trace.slopeApproximation.toNamed :=
    Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
      constant jet.2.trace.slopeApproximation
      jet.trace.slopeApproximation (by intro index; rfl)
  exact pointwise.symm.trans
    (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects sampledScalar exactScalar
      sampledSlope second.inverseDerivative (Sequence.Name.Exact.exact_toConstantNamed scalar).symm
        jet.2.trace_slope_equivalent)

/-- Every original inverse-polynomial slope has the same observation-ambient quadrance bound. -/
theorem slope_bound (jet : Jet coordinates firstPoint secondPoint firstInside secondInside first second) (index : Nat) :
    Basic.Canonical.normSq (jet.trace.certificate index).slope ≤ coordinates.slopeBound := by
  let derivative := Dense.Gaussian.GCD.derivative polynomial
  let bound := Bounds.Box.denseEvalNormMajorant derivative site.ambient
  have inner : Basic.Canonical.normSq (derivative.eval secondPoint) ≤ bound :=
    (Gaussian.Norm.Basic.normSq_eq_canonical (derivative.eval secondPoint)).symm.trans_le
      (Bounds.Box.normSq_eval_le_denseEvalNormMajorant derivative
        (coordinates.box_refines.contains secondInside))
  change Basic.Canonical.normSq
    (derivative.eval secondPoint * (jet.2.trace.certificate index).slope) ≤
      bound * neighborhood.sourceSeparation.margin⁻¹
  rw [Basic.Canonical.normSq_mul]
  exact (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct inner
    (Basic.Canonical.normSq_nonneg (jet.2.trace.certificate index).slope)).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (jet.2.slope_bound index)
      (Bounds.Box.denseEvalNormMajorant_pos derivative site.ambient).le)

/-- The retained polynomial and inverse coefficients compute one uniform quadratic factor for all samples. -/
@[expose] def uniformFactor (jet : Jet coordinates firstPoint secondPoint firstInside secondInside first second) :
    Fraction.Rational :=
  let slope := Bounds.Box.denseEvalNormMajorant (Dense.Gaussian.GCD.derivative polynomial) site.ambient
  2 * (neighborhood.sourceSeparation.margin⁻¹ * jet.1.val +
    jet.2.factor * (2 * (slope + jet.1.val * coordinates.box.diagonalSq)) ^ 2)

/-- The retained uniform factor equals the original map's point-independent parameter-box factor. -/
theorem uniformFactor_eq (jet : Jet coordinates firstPoint secondPoint firstInside secondInside first second) :
    jet.uniformFactor = coordinates.quadraticFactor := by
  unfold uniformFactor quadraticFactor
  rw [jet.1.property, jet.2.factor_eq]

/-- Every original composed sample factor is bounded by the same retained map factor. -/
theorem trace_factor_le_uniformFactor
    (jet : Jet coordinates firstPoint secondPoint firstInside secondInside first second) (index : Nat) :
    (jet.trace.certificate index).factor ≤ jet.uniformFactor := by
  let inner := Dense.Gaussian.quadraticJet polynomial site.ambient (polynomial.eval site.center)
    jet.1.val jet.1.property firstPoint secondPoint
    (coordinates.box_refines.contains firstInside) (coordinates.box_refines.contains secondInside)
  let slope := Bounds.Box.denseEvalNormMajorant (Dense.Gaussian.GCD.derivative polynomial) site.ambient
  have innerSlope : Basic.Canonical.normSq inner.slope ≤ slope :=
    (Gaussian.Norm.Basic.normSq_eq_canonical inner.slope).symm.trans_le
      (Bounds.Box.normSq_eval_le_denseEvalNormMajorant (Dense.Gaussian.GCD.derivative polynomial)
        (coordinates.box_refines.contains secondInside))
  have sensitivity : inner.sensitivityAt coordinates.box.diagonalSq ≤
      2 * (slope + jet.1.val * coordinates.box.diagonalSq) :=
    Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct innerSlope (Fraction.Order.Basic.le_refl _)) (by decide)
  have squared := Order.Arithmetic.pow_le_pow_direct
    (inner.sensitivityAt_nonnegative coordinates.box.diagonalSq_nonneg) sensitivity 2
  have firstBound := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    (jet.2.slope_bound index) inner.factor_nonneg
  have secondBound := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct squared jet.2.factor_nonnegative
  change 2 * (Basic.Canonical.normSq (jet.2.certificate index).slope * jet.1.val +
    (jet.2.certificate index).factor * (inner.sensitivityAt coordinates.box.diagonalSq) ^ 2) ≤
    2 * (neighborhood.sourceSeparation.margin⁻¹ * jet.1.val +
      jet.2.factor * (2 * (slope + jet.1.val * coordinates.box.diagonalSq)) ^ 2)
  rw [jet.2.factor_used index]
  exact Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Order.Arithmetic.add_le_add_direct firstBound secondBound) (by decide)

/-- Retain all original inverse-polynomial channels while consuming one cached uniform quadratic factor. -/
@[expose] def uniformTrace (jet : Jet coordinates firstPoint secondPoint firstInside secondInside first second) :
    Trace (fun _ => firstPoint - secondPoint) :=
  let factor := jet.uniformFactor
  jet.trace.withFactor factor jet.trace_factor_le_uniformFactor

/-- Every uniform inverse-polynomial certificate consumes the same original parameter-box factor. -/
theorem uniformTrace_factor (jet : Jet coordinates firstPoint secondPoint firstInside secondInside first second)
    (index : Nat) : (jet.uniformTrace.certificate index).factor = coordinates.quadraticFactor := jet.uniformFactor_eq

/-- The uniform inverse-polynomial output retains agreement with the same first cached coordinate. -/
@[expose] def uniformTrace_output_equivalent
    (jet : Jet coordinates firstPoint secondPoint firstInside secondInside first second) :
    NamedEquivalent jet.uniformTrace.outputApproximation.toNamed first.value.name :=
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq jet.uniformTrace.outputApproximation
      jet.trace.outputApproximation (by intro index; rfl))).trans jet.trace_output_equivalent

/-- The uniform inverse-polynomial base retains agreement with the same second cached coordinate. -/
@[expose] def uniformTrace_base_equivalent
    (jet : Jet coordinates firstPoint secondPoint firstInside secondInside first second) :
    NamedEquivalent jet.uniformTrace.baseApproximation.toNamed second.value.name :=
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq jet.uniformTrace.baseApproximation
      jet.trace.baseApproximation (by intro index; rfl))).trans jet.trace_base_equivalent

/-- The uniform inverse-polynomial slope retains the original derivative and prepared inverse-derivative product. -/
@[expose] def uniformTrace_slope_equivalent
    (jet : Jet coordinates firstPoint secondPoint firstInside secondInside first second) :
    NamedEquivalent jet.uniformTrace.slopeApproximation.toNamed
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((Dense.Gaussian.GCD.derivative polynomial).eval secondPoint))
        second.inverseDerivative).name :=
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq jet.uniformTrace.slopeApproximation
      jet.trace.slopeApproximation (by intro index; rfl))).trans jet.trace_slope_equivalent

end Jet

end Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates
