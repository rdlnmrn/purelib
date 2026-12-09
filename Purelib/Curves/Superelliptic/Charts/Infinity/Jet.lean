module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Map
public import Purelib.Polynomial.Power.Gaussian.Jet
public import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Automatic.Arithmetic
public import Purelib.Approximation.Gaussian.Sequence.Name.Exact
public import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.RootIsolation.Power.Track.Neighborhood

open Purelib.Data.Gaussian
open Purelib.RootIsolation.Power.Track

/-!
# Affine-map jets from original infinity coordinate caches

The computed primitive powers provide two exact reciprocal-power traces.
Their retained polynomial Taylor coefficients and the original cached
unit-root jet construct the actual affine coordinate channels. Nonzero
parameters are required only for the punctured affine readback.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Calculus.Jet.Progressive.Quadratic

/-- The original curve's positive primitive infinity base power as an executable root-degree index. -/
abbrev baseDegree {sheets : Nat} (curve : Curve sheets) : Nat.Positive.RootDegree :=
  ⟨curve.infinityBasePower, curve.infinityBasePower_pos⟩

/-- The original curve's positive primitive infinity root power as an executable root-degree index. -/
abbrev scalingDegree {sheets : Nat} (curve : Curve sheets) : Nat.Positive.RootDegree :=
  ⟨curve.infinityRootPower, curve.infinityRootPower_pos⟩

/-- The actual reciprocal base-map slope is nonzero at every nonzero parameter for the original positive base power. -/
theorem baseSlope_nonzero {sheets : Nat} (curve : Curve sheets)
    (point : Basic.Canonical) (nonzero : point ≠ 0) :
    -(curve.infinityBasePower : Basic.Canonical) * (point ^ (curve.infinityBasePower + 1))⁻¹ ≠ 0 := by
  have exponentNonzero : (curve.infinityBasePower : Basic.Canonical) ≠ 0 := by
    intro zero
    have realZero := congrArg (fun value : Basic.Canonical => value.re) zero
    rw [Gaussian.Cast.natCast_re, Gaussian.Basic.zero_re] at realZero
    exact (Fraction.Cast.Order.natCast_pos_direct
      (n := curve.infinityBasePower) curve.infinityBasePower_pos).ne' realZero
  exact Gaussian.Field.mul_ne_zero_direct (Gaussian.Field.neg_ne_zero_direct exponentNonzero)
    (Basic.Canonical.inv_ne_zero
      (Gaussian.Power.pow_ne_zero_direct point nonzero (curve.infinityBasePower + 1)))

/-- An original infinity affine-map jet retaining both power Taylor caches and the same unit-root inverse jet.

The original curve, unit owner, parameter box and both inverse coordinates
remain indices. Each retained coefficient is certified against the same
original box; the third entry consumes those exact original inverse caches.
-/
@[expose] def Jet {sheets : Nat} (curve : Curve sheets) (sheet : Fin sheets)
    (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (curve.infinityInverseCoordinates sheet).box.Contains firstPoint)
    (secondInside : (curve.infinityInverseCoordinates sheet).box.Contains secondPoint)
    (first : (curve.infinityInverseCoordinates sheet).Coordinate firstPoint firstInside)
    (second : (curve.infinityInverseCoordinates sheet).Coordinate secondPoint secondInside) : Type :=
  { coefficient : Fraction.Rational // coefficient = Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
      (Power.Gaussian.rootPolynomial 0 (baseDegree curve)) (curve.infinityInverseCoordinates sheet).box } ×
    { coefficient : Fraction.Rational // coefficient = Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
      (Power.Gaussian.rootPolynomial 0 (scalingDegree curve)) (curve.infinityInverseCoordinates sheet).box } ×
    Coordinates.Jet (curve.infinityInverseCoordinates sheet)
      firstPoint secondPoint firstInside secondInside first second

namespace Jet

/-- Construct an original infinity affine-map jet from its retained inverse coordinates and two cached power bounds. -/
@[expose] def ofCoordinates {sheets : Nat} (curve : Curve sheets) (sheet : Fin sheets)
    (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (curve.infinityInverseCoordinates sheet).box.Contains firstPoint)
    (secondInside : (curve.infinityInverseCoordinates sheet).box.Contains secondPoint)
    (first : (curve.infinityInverseCoordinates sheet).Coordinate firstPoint firstInside)
    (second : (curve.infinityInverseCoordinates sheet).Coordinate secondPoint secondInside) :
    Jet curve sheet firstPoint secondPoint firstInside secondInside first second :=
  let box := (curve.infinityInverseCoordinates sheet).box
  let baseCoefficient := Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
    (Power.Gaussian.rootPolynomial 0 (baseDegree curve)) box
  let rootCoefficient := Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
    (Power.Gaussian.rootPolynomial 0 (scalingDegree curve)) box
  ⟨⟨baseCoefficient, rfl⟩, ⟨rootCoefficient, rfl⟩,
    Coordinates.Jet.ofCoordinates
      (curve.infinityInverseCoordinates sheet) firstPoint secondPoint firstInside secondInside first second⟩

variable {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets}
  {firstPoint secondPoint : Basic.Canonical}
  {firstInside : (curve.infinityInverseCoordinates sheet).box.Contains firstPoint}
  {secondInside : (curve.infinityInverseCoordinates sheet).box.Contains secondPoint}
  {first : (curve.infinityInverseCoordinates sheet).Coordinate firstPoint firstInside}
  {second : (curve.infinityInverseCoordinates sheet).Coordinate secondPoint secondInside}

/-- The actual affine x trace consumes the stored primitive-base Taylor coefficient and original parameter box. -/
@[expose] def baseTrace (jet : Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) : Trace (fun _ => firstPoint - secondPoint) :=
  Power.Gaussian.reciprocalTrace (baseDegree curve) (curve.infinityInverseCoordinates sheet).box
    jet.1.val jet.1.property
    firstPoint secondPoint firstInside secondInside firstNonzero secondNonzero

/-- The affine y scaling trace consumes the stored primitive-root Taylor coefficient on the same original box. -/
@[expose] def scaleTrace (jet : Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) : Trace (fun _ => firstPoint - secondPoint) :=
  Power.Gaussian.reciprocalTrace (scalingDegree curve) (curve.infinityInverseCoordinates sheet).box
    jet.2.1.val jet.2.1.property firstPoint secondPoint firstInside secondInside firstNonzero secondNonzero

/-- The affine y trace multiplies the original reciprocal scaling and retained uniform unit-root trace. -/
@[expose] def valueTrace (jet : Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) : Trace (fun _ => firstPoint - secondPoint) :=
  Trace.Automatic.Arithmetic.mulAutomatic (jet.scaleTrace firstNonzero secondNonzero)
    (Coordinates.Jet.uniformTrace jet.2.2)

/-- The affine x trace's slope is the computed signed primitive base-coordinate factor at every retained stage. -/
theorem baseTrace_slope (jet : Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) (index : Nat) :
    ((jet.baseTrace firstNonzero secondNonzero).certificate index).slope =
      -(curve.infinityBasePower : Basic.Canonical) * (secondPoint ^ (curve.infinityBasePower + 1))⁻¹ :=
  Power.Gaussian.reciprocalJet_slope (baseDegree curve) (curve.infinityInverseCoordinates sheet).box jet.1.val
    jet.1.property firstPoint secondPoint firstInside secondInside firstNonzero secondNonzero

/-- The affine y scaling trace's slope uses the same computed primitive root power at every retained stage. -/
theorem scaleTrace_slope (jet : Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) (index : Nat) :
    ((jet.scaleTrace firstNonzero secondNonzero).certificate index).slope =
      -(curve.infinityRootPower : Basic.Canonical) * (secondPoint ^ (curve.infinityRootPower + 1))⁻¹ :=
  Power.Gaussian.reciprocalJet_slope (scalingDegree curve) (curve.infinityInverseCoordinates sheet).box
    jet.2.1.val jet.2.1.property firstPoint secondPoint firstInside secondInside firstNonzero secondNonzero

/-- The affine y trace's sampled derivative is the product rule on its retained scaling and unit channels. -/
theorem valueTrace_slope (jet : Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) (index : Nat) :
    ((jet.valueTrace firstNonzero secondNonzero).certificate index).slope =
      (-(curve.infinityRootPower : Basic.Canonical) * (secondPoint ^ (curve.infinityRootPower + 1))⁻¹) *
        ((Coordinates.Jet.uniformTrace jet.2.2).certificate index).base +
      (secondPoint ^ curve.infinityRootPower)⁻¹ *
        ((Coordinates.Jet.uniformTrace jet.2.2).certificate index).slope := by
  change ((jet.scaleTrace firstNonzero secondNonzero).certificate index).slope *
      ((Coordinates.Jet.uniformTrace jet.2.2).certificate index).base +
    (secondPoint ^ curve.infinityRootPower)⁻¹ *
      ((Coordinates.Jet.uniformTrace jet.2.2).certificate index).slope = _
  rw [jet.scaleTrace_slope firstNonzero secondNonzero index]

/-- The original affine x derivative is nonzero at every nonzero retained infinity parameter. -/
theorem baseTrace_slope_nonzero (jet : Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) (index : Nat) :
    ((jet.baseTrace firstNonzero secondNonzero).certificate index).slope ≠ 0 := by
  rw [jet.baseTrace_slope firstNonzero secondNonzero index]
  exact baseSlope_nonzero curve secondPoint secondNonzero

/-- The paired actual affine infinity-map derivative has strictly positive quadrance at every retained stage. -/
theorem paired_regular (jet : Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) (index : Nat) :
    0 < Basic.Canonical.normSq ((jet.baseTrace firstNonzero secondNonzero).certificate index).slope +
      Basic.Canonical.normSq ((jet.valueTrace firstNonzero secondNonzero).certificate index).slope := by
  have positive := (Gaussian.Norm.Basic.normSq_pos
    (jet.baseTrace_slope_nonzero firstNonzero secondNonzero index)).trans_eq
      (Gaussian.Norm.Basic.normSq_eq_canonical ((jet.baseTrace firstNonzero secondNonzero).certificate index).slope)
  exact positive.trans_le
    ((show Basic.Canonical.normSq ((jet.baseTrace firstNonzero secondNonzero).certificate index).slope =
        Basic.Canonical.normSq ((jet.baseTrace firstNonzero secondNonzero).certificate index).slope + 0 by
      ring1).trans_le (Fraction.Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _)
        (Basic.Canonical.normSq_nonneg ((jet.valueTrace firstNonzero secondNonzero).certificate index).slope)))

/-- The affine x trace's output name agrees with its original exact affine coordinate. -/
@[expose] def baseTrace_output_equivalent
    (jet : Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) :
    NamedEquivalent (jet.baseTrace firstNonzero secondNonzero).outputApproximation.toNamed
      (base curve firstPoint).name :=
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (jet.baseTrace firstNonzero secondNonzero).outputApproximation
      (Sequence.Constant.constantApproximation (firstPoint ^ curve.infinityBasePower)⁻¹) (by intro index; rfl))).trans
        (Sequence.Name.Exact.exact_toConstantNamed (firstPoint ^ curve.infinityBasePower)⁻¹).symm

/-- The affine x trace's base name agrees with its original exact affine coordinate. -/
@[expose] def baseTrace_base_equivalent
    (jet : Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) :
    NamedEquivalent (jet.baseTrace firstNonzero secondNonzero).baseApproximation.toNamed
      (base curve secondPoint).name :=
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (jet.baseTrace firstNonzero secondNonzero).baseApproximation
      (Sequence.Constant.constantApproximation (secondPoint ^ curve.infinityBasePower)⁻¹) (by intro index; rfl))).trans
        (Sequence.Name.Exact.exact_toConstantNamed (secondPoint ^ curve.infinityBasePower)⁻¹).symm

/-- The affine x slope name agrees with its exact computed primitive base-coordinate factor. -/
@[expose] def baseTrace_slope_equivalent
    (jet : Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) :
    NamedEquivalent (jet.baseTrace firstNonzero secondNonzero).slopeApproximation.toNamed
      (CoherentNamed.Coherence.exact (-(curve.infinityBasePower : Basic.Canonical) *
        (secondPoint ^ (curve.infinityBasePower + 1))⁻¹)).name :=
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (jet.baseTrace firstNonzero secondNonzero).slopeApproximation
      (Sequence.Constant.constantApproximation (-(curve.infinityBasePower : Basic.Canonical) *
        (secondPoint ^ (curve.infinityBasePower + 1))⁻¹))
        (fun index => jet.baseTrace_slope firstNonzero secondNonzero index))).trans
          (Sequence.Name.Exact.exact_toConstantNamed (-(curve.infinityBasePower : Basic.Canonical) *
            (secondPoint ^ (curve.infinityBasePower + 1))⁻¹)).symm

/-- The affine y trace's output agrees with the original infinity map at its same first cached inverse coordinate. -/
@[expose] def valueTrace_output_equivalent
    (jet : Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) :
    NamedEquivalent (jet.valueTrace firstNonzero secondNonzero).outputApproximation.toNamed
      (value curve sheet firstPoint firstInside first).name := by
  let scaling := (jet.scaleTrace firstNonzero secondNonzero).outputApproximation
  let exactScaling := CoherentNamed.Coherence.exact (firstPoint ^ curve.infinityRootPower)⁻¹
  let unitTrace := Coordinates.Jet.uniformTrace jet.2.2
  let unit := CoherentNamed.ofApproximation unitTrace.outputApproximation
  have scalingEquivalent : NamedEquivalent scaling.toNamed exactScaling.name :=
    (Sequence.Name.Equivalence.approximationEquivalent_toNamed
      (Sequence.Equivalence.approximationEquivalentOfSamplesEq scaling
        (Sequence.Constant.constantApproximation (firstPoint ^ curve.infinityRootPower)⁻¹)
        (by intro index; rfl))).trans
          (Sequence.Name.Exact.exact_toConstantNamed (firstPoint ^ curve.infinityRootPower)⁻¹).symm
  have product : NamedEquivalent (CoherentNamed.mul (CoherentNamed.ofApproximation scaling) unit).name
      (jet.valueTrace firstNonzero secondNonzero).outputApproximation.toNamed :=
    Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
      scaling unitTrace.outputApproximation (jet.valueTrace firstNonzero secondNonzero).outputApproximation
    (by intro index; rfl)
  exact product.symm.trans
    (Congruence.coherentMul_respects (CoherentNamed.ofApproximation scaling) exactScaling unit first.value
      scalingEquivalent (Coordinates.Jet.uniformTrace_output_equivalent jet.2.2))

/-- The affine y trace's base agrees with the original infinity map at its same second cached inverse coordinate. -/
@[expose] def valueTrace_base_equivalent
    (jet : Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) :
    NamedEquivalent (jet.valueTrace firstNonzero secondNonzero).baseApproximation.toNamed
      (value curve sheet secondPoint secondInside second).name := by
  let scaling := (jet.scaleTrace firstNonzero secondNonzero).baseApproximation
  let exactScaling := CoherentNamed.Coherence.exact (secondPoint ^ curve.infinityRootPower)⁻¹
  let unitTrace := Coordinates.Jet.uniformTrace jet.2.2
  let unit := CoherentNamed.ofApproximation unitTrace.baseApproximation
  have scalingEquivalent : NamedEquivalent scaling.toNamed exactScaling.name :=
    (Sequence.Name.Equivalence.approximationEquivalent_toNamed
      (Sequence.Equivalence.approximationEquivalentOfSamplesEq scaling
        (Sequence.Constant.constantApproximation (secondPoint ^ curve.infinityRootPower)⁻¹)
        (by intro index; rfl))).trans
          (Sequence.Name.Exact.exact_toConstantNamed (secondPoint ^ curve.infinityRootPower)⁻¹).symm
  have product : NamedEquivalent (CoherentNamed.mul (CoherentNamed.ofApproximation scaling) unit).name
      (jet.valueTrace firstNonzero secondNonzero).baseApproximation.toNamed :=
    Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
      scaling unitTrace.baseApproximation (jet.valueTrace firstNonzero secondNonzero).baseApproximation
    (by intro index; rfl)
  exact product.symm.trans
    (Congruence.coherentMul_respects (CoherentNamed.ofApproximation scaling) exactScaling unit second.value
      scalingEquivalent (Coordinates.Jet.uniformTrace_base_equivalent jet.2.2))

end Jet

end Purelib.Curves.Superelliptic.Charts.Infinity
