module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Ceiling
public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Infinity
public import Purelib.Polynomial.Dense.Gaussian.PowerSum.Envelope
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients.Envelope.Antiderivative
public import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Vector.Basic

/-! # The direction-independent primitive ceiling on the retained infinity models -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_nonnegative le_maximum maximum_le)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients (Envelope)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Polynomial.Dense.Gaussian.Antiderivative (denseAntiderivative)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Riemann.Normalization

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates prepared}

/-- The original reciprocal Model refinement's value at one common primitive stage. -/
@[expose] public def modelStageValue (retained : ReciprocalPreparation charts rows start)
    (chart : Fin prepared.components.components.length) (modelStage : Nat) : CoefficientPolynomial :=
  let seed := retained.seed chart
  (seed.model.refinePower retained.constants.inverse retained.constants.inverse_eq modelStage).value

/-- The original fixed Model boxes and polynomial values determine a normalized primitive ceiling.

One finite bank of the legal weighted row envelopes is retained before
the component maximum. The coefficient vector is absent from all row
envelopes, and the refined inverse comes from the original seed.
-/
@[expose] public def uniformStagePrimitiveCeiling (retained : ReciprocalPreparation charts rows start)
    (modelStage : Nat) : Rational :=
  let rowBounds := vectorOfFn curve.infinityRowEnvelope
  maximum fun chart =>
    ((PowerSum.coefficientEnvelope rowBounds (retained.modelStageValue chart modelStage)).antiderivative).lipschitzBound
      (retained.seed chart).domain

/-- The uniform ceiling is nonnegative, including an empty component family. -/
public theorem uniformStagePrimitiveCeiling_nonnegative
    (retained : ReciprocalPreparation charts rows start) (modelStage : Nat) :
    0 ≤ retained.uniformStagePrimitiveCeiling modelStage :=
  maximum_nonnegative _

set_option cleanup.letToHave false in
/-- The saved primitive multiplier of every normalized direction fits the same fixed-model ceiling.

The proof uses the literal antiderivative of the original full weighted
sum, and the same saved seed box and finite refinement as the disk row.
-/
public theorem stagePrimitiveCeiling_le_uniform (retained : ReciprocalPreparation charts rows start)
    (bounded : ∀ index, normSq (coefficients index) ≤ 2) (modelStage : Nat) :
    retained.stagePrimitiveCeiling modelStage ≤ retained.uniformStagePrimitiveCeiling modelStage := by
  let rowBounds := vectorOfFn curve.infinityRowEnvelope
  let native (chart : Fin prepared.components.components.length) :=
    denseLipschitzBound (retained.prepareMixed chart modelStage).primitive.value (retained.seed chart).domain
  let uniform (chart : Fin prepared.components.components.length) :=
    ((PowerSum.coefficientEnvelope rowBounds (retained.modelStageValue chart modelStage)).antiderivative).lipschitzBound
      (retained.seed chart).domain
  have pointwise (chart : Fin prepared.components.components.length) : native chart ≤ uniform chart := by
    let mixed := retained.prepareMixed chart modelStage
    let inverse := retained.modelStageValue chart modelStage
    let box := (retained.seed chart).domain
    have rowFit (row : Fin (sheets - 1)) : (rowBounds row).Fits (retained.weighted.val row) := by
      rw [show rowBounds row = curve.infinityRowEnvelope row from vectorOfFn_apply _ row]
      exact retained.weighted.envelope_fits bounded row
    have modelRead : mixed.model.value = inverse :=
      congrArg InverseRootPolynomial.Model.value mixed.1.property
    have polynomialRead : mixed.polynomial = PowerSum.polynomial retained.weighted.val inverse :=
      mixed.polynomial_eq.trans (congrArg (PowerSum.polynomial retained.weighted.val) modelRead)
    have valueRead : mixed.primitive.value = denseAntiderivative (PowerSum.polynomial retained.weighted.val inverse) :=
      (retained.prepareMixed_value_eq chart modelStage).trans (congrArg denseAntiderivative polynomialRead)
    have paid := (PowerSum.coefficientEnvelope_fits retained.weighted.val rowBounds inverse rowFit).antiderivative
    exact (congrArg (fun p => denseLipschitzBound p box) valueRead).trans_le (paid.lipschitzBound_le box)
  exact retained.stagePrimitiveCeiling_le modelStage (maximum_nonnegative _)
    (fun chart => (pointwise chart).trans (le_maximum _ chart))

set_option cleanup.letToHave false in
/-- The uniform ceiling is unchanged by switching the coefficient vector on the prepared component family.

The two row banks use the same input charts, original start and finite
model stage. The comparison uses their retained seed boxes and original
reciprocal Model values.
-/
public theorem prepareReciprocals_uniformStagePrimitiveCeiling_eq
    {otherCoefficients : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials coefficients) (lastRows : curve.RowPolynomials otherCoefficients)
    (charts : ComponentCoordinates prepared) (start modelStage : Nat) :
    let first := prepareReciprocals charts firstRows start
    let last := prepareReciprocals charts lastRows start
    first.uniformStagePrimitiveCeiling modelStage = last.uniformStagePrimitiveCeiling modelStage := by
  intro first last
  let bounds := vectorOfFn curve.infinityRowEnvelope
  let firstAt (chart : Fin prepared.components.components.length) :=
    ((PowerSum.coefficientEnvelope bounds (first.modelStageValue chart modelStage)).antiderivative).lipschitzBound
      (first.seed chart).domain
  let lastAt (chart : Fin prepared.components.components.length) :=
    ((PowerSum.coefficientEnvelope bounds (last.modelStageValue chart modelStage)).antiderivative).lipschitzBound
      (last.seed chart).domain
  have pointwise (chart : Fin prepared.components.components.length) : firstAt chart = lastAt chart := by
    have held := prepareReciprocals_model_geometry_eq firstRows lastRows charts start modelStage chart
    have value : first.modelStageValue chart modelStage = last.modelStageValue chart modelStage := held.2
    exact congrArg₂ (fun inverse box =>
      ((PowerSum.coefficientEnvelope bounds inverse).antiderivative).lipschitzBound box) value held.1
  change maximum firstAt = maximum lastAt
  exact Basic.le_antisymm _ _
    (maximum_le _ (maximum_nonnegative _) (fun chart => (pointwise chart).trans_le (le_maximum _ chart)))
    (maximum_le _ (maximum_nonnegative _) (fun chart => (pointwise chart).symm.trans_le (le_maximum _ chart)))

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
