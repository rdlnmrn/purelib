module

public import Purelib.Curves.Superelliptic.Differentials.Charts.Infinity.NamedPullback
import Purelib.Approximation.Gaussian.Geometric.Reciprocal
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Geometric.Power
import Purelib.Approximation.Gaussian.Geometric.Tail
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Tactic.Ring

/-! # The synchronized affine tangent of the original reciprocal parameter -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Approximation.Gaussian
open Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Power (namedPower namedPower_respects)
open Name.Coherent.CoherentNamed
open Sequence.Name.Equivalence (approximationEquivalent_toNamed)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}

/-- Read the actual signed base derivative at the same saved parameter clock.

The reciprocal power uses the original geometric parameter and its
apartness. The saved floor clamps the resulting tangent at exactly
the same sample index as the parameter and unit of the reciprocal chart.
-/
public def prepareBaseDerivativeReading (curve : Curve sheets DegreeShape)
    (parameter : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation parameter.toApproximation).name.process)
    (floor : Nat) :
    (tangent : {value : GeometricApproximation // ∀ stage,
      value.sample stage = -(curve.infinityBasePower : Canonical) *
        (parameter.sample (max floor stage))⁻¹ ^ (curve.infinityBasePower + 1)}) ×
    NamedEquivalent tangent.val.toApproximation.toNamed
      (baseDerivativeOfParameter curve (parameter.prepared apart) (parameter.preparedApart apart)).name := by
  let reciprocal := parameter.reciprocal apart
  let exponent := curve.infinityBasePower + 1
  let sign := -(curve.infinityBasePower : Canonical)
  let prepared := parameter.prepared apart
  let safe := parameter.preparedApart apart
  let inverse := div (Coherence.exact 1) prepared safe
  let power := reciprocal.power exponent
  let exactSign := GeometricApproximation.exact sign
  let product := power.mul exactSign
  let tangent := product.tail floor
  have inverseRead := parameter.reciprocal_equivalent apart
  have powerRead := (reciprocal.power_equivalent_namedPower exponent).trans
    (namedPower_respects (CoherentNamed.ofApproximation reciprocal.toApproximation) inverse
      inverseRead exponent)
  have signRead := Geometric.Coherent.Comparison.exact_agreesWith sign exactSign (fun _ => rfl)
  have productRead := Geometric.Coherent.Comparison.mul_agreesWith (namedPower inverse exponent)
    (Coherence.exact sign) power exactSign product powerRead.symm signRead (power.mul_sample exactSign)
  have sample (stage : Nat) : tangent.sample stage = sign *
      (parameter.sample (max floor stage))⁻¹ ^ exponent := by
    let selected := max floor stage
    have scaled := product.tail_sample floor stage
    have ordered : product.sample selected = sign * (parameter.sample selected)⁻¹ ^ exponent := by
      change (power.mul exactSign).sample selected = _
      rw [power.mul_sample, reciprocal.power_sample, parameter.reciprocal_sample_inv apart]
      change _ * sign = _
      ring1
    exact scaled.trans ordered
  exact ⟨⟨tangent, sample⟩, (approximationEquivalent_toNamed (product.tail_equivalent floor)).symm.trans
    (productRead.symm.trans (divPower.by_reciprocal_power (Coherence.exact sign) prepared safe exponent).symm)⟩

end Purelib.Curves.Superelliptic.Charts.Infinity
