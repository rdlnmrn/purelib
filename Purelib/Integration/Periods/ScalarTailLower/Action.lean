module
import Purelib.LinearAlgebra.Gaussian.CoefficientNorm

public import Purelib.Integration.Periods.ScalarTailLower
public import Purelib.Integration.Periods.NamedMatrixActionBound
import Purelib.Approximation.Matrix.PivotedScaledInverse
import Purelib.LinearAlgebra.Matrix.Inverse.InverseScalarLower
import Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse
import Purelib.Integration.Periods.RawActionLower
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Canonical inverse clearance from exact finite A/B action -/

namespace Purelib.Curves.Hyperelliptic.Integration.ScalarTailLower.ScalarTailLowerCertificate

open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (pow_pos_direct)
open Purelib.Data.Rat.Fraction.Order.Field (div_pos_direct)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector periodCombination unnormalizedEnergyForm)
open Purelib.LinearAlgebra.Matrix.Inverse
open Purelib.Curves.Hyperelliptic.Integration.RawActionLower (a_action_lower)
open Purelib.Approximation.Matrix.Operational.Named
open Purelib.Curves.Hyperelliptic.Readings.NamedMatrixActionBound (UniformActionBound)
open Purelib.Curves.Hyperelliptic.Readings.PreparedObservationCoercivity (coefficientNormSq)

/-- An exact uniform sampled action lower bound supplies clearance for the original canonical inverse scalar.

Only samples above the supplied stage are used. The inverse receives
the same named matrix and every original finite coefficient vector.
-/
public def ofAction {size : Nat} (matrix : NamedMatrix size) (stage : Nat) (lower : Rational)
    (positive : 0 < lower)
    (bounded : ∀ index, stage ≤ index → ∀ coefficients : GaussianVector size,
      lower * coefficientNormSq coefficients ≤
        coefficientNormSq (periodCombination coefficients (sampledMatrix matrix index))) :
    ScalarTailLowerCertificate matrix where
  threshold := stage
  lowerSq := InverseScalarLower.scalarNormLower size lower
  positive := InverseScalarLower.scalarNormLower_positive size lower positive
  sample_lower := by
    intro index later
    have read := Purelib.Approximation.Matrix.PivotedScaledInverse.completeApproximation_sample
      (geometricMatrixOfNamed matrix) index
    rw [sample_geometricMatrixOfNamed] at read
    have scalar :
        (canonicalScaledInverse matrix).scalar.sample index =
          (PivotedScaledInverse.completeScaledInverse (sampledMatrix matrix index)).scalar :=
      read.1
    exact (congrArg normSq scalar).symm ▸
      InverseScalarLower.completeScaledInverse_norm_lower _ lower positive (bounded index later)

/-- The canonical inverse clearance built from an action bound retains the supplied stage threshold. -/
public theorem ofAction_threshold {size : Nat} (matrix : NamedMatrix size) (stage : Nat) (lower : Rational)
    (positive : 0 < lower)
    (bounded : ∀ index, stage ≤ index → ∀ coefficients : GaussianVector size,
      lower * coefficientNormSq coefficients ≤
        coefficientNormSq (periodCombination coefficients (sampledMatrix matrix index))) :
    (ofAction matrix stage lower positive bounded).threshold = stage := by
  rfl

/-- Homogeneous strict raw energy and the saved B-action bound supply the canonical inverse scalar clearance.

The lower estimate concerns the original synchronized A/B samples. The
retained B-action bound is used as supplied, so the matrix and its bound
are shared with any subsequent normalization.
-/
public def ofRawEnergy {size : Nat} (a b : NamedMatrix size)
    (bBound : UniformActionBound b) (stage : Nat) (lower : Rational) (positive : 0 < lower)
    (coercive : ∀ index, stage ≤ index → ∀ coefficients : GaussianVector size,
      lower * coefficientNormSq coefficients ≤
        unnormalizedEnergyForm coefficients (sampledMatrix a index) (sampledMatrix b index)) :
    ScalarTailLowerCertificate a :=
  ofAction a stage (lower ^ 2 / bBound.scale)
    (div_pos_direct (pow_pos_direct positive 2) bBound.scale_positive)
    (fun index later coefficients => a_action_lower coefficients _ _ lower bBound.scale
      positive bBound.scale_positive (coercive index later coefficients) (bBound.action_bound index coefficients))

end Purelib.Curves.Hyperelliptic.Integration.ScalarTailLower.ScalarTailLowerCertificate
