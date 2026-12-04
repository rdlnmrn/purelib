module

public import Purelib.Curves.Hyperelliptic.Differentials.Basis
public import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative.Parameter
import Purelib.Polynomial.Dense.Gaussian.Basic

/-! # Retained parameter derivative reductions in the original finite basis

The original coefficient derivative feeds the existing denominator and
numerator algorithms. The same reduced numerator is supplied to the odd
or even infinity decomposition, keeping its actual coordinate certificate
or its actual nonzero infinity coefficient.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Differentials.OddPower
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction (Preparation Chain)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)

variable {genus : Nat} (curve : HyperellipticCurve genus) (jet : InfinityCoefficients.Jet curve)
variable (preparation : Preparation curve.polynomial curve.squarefree)
variable (input : OddPowerDifferential curve.polynomial)

/-- The original exact primitives and finite infinity decomposition of one derivative differential.

The denominator chain retains its original squarefree curve and input.
The degree reduction consumes the chain's own zero-pair remainder.
The last component is indexed by that same reduced and scaled numerator.
-/
abbrev Reduced :=
  (chain : Chain curve.polynomial input input.denominatorPairs) ×
  (degree : {value : Reduction.Numerator.Reduced preparation chain.remainder //
    value = Reduction.Numerator.ofChain preparation chain}) ×
  Decomposition curve jet (degree.val.remainder.numerator.scale degree.val.remainder.scale)

/-- A retained reduction with the successful coordinates of its own finite decomposition. -/
abbrev CoordinateReduction :=
  (reduced : Reduced curve jet preparation input) ×
    {coordinates : {value // combination curve jet value =
      (reduced.2.1.val.remainder.numerator.scale reduced.2.1.val.remainder.scale).normalize} //
      reduced.2.2 = .inl coordinates}

/-- Reduce the given original odd-power differential with the shared curve preparation and infinity table. -/
@[expose] def reduce : Reduced curve jet preparation input :=
  let chain := Chain.build preparation input.denominatorPairs input rfl
  let degree := Reduction.Numerator.ofChain preparation chain
  ⟨chain, ⟨degree, rfl⟩, decomposeReduced curve jet preparation chain.remainder degree⟩

/-- Compare the original coefficient with its retained basis and exact primitive terms.

The same stored pair reduction and degree reduction supply the cleared
primitive terms. The basis coordinates belong to the actual scaled
numerator of that retained degree reduction.
-/
theorem coefficient_eq (reduced : Reduced curve jet preparation input)
    (coordinates : {value // combination curve jet value =
      (reduced.2.1.val.remainder.numerator.scale reduced.2.1.val.remainder.scale).normalize})
    (point : Canonical) :
    (input.scale * input.numerator.eval point) * curve.polynomial.eval point =
      (combination curve jet coordinates.val).eval point * curve.polynomial.eval point ^ (input.denominatorPairs + 1) +
        (reduced.2.1.val.specification.differential.scale *
          reduced.2.1.val.specification.differential.numerator.eval point) *
          curve.polynomial.eval point ^ input.denominatorPairs +
        reduced.1.exactCoefficient point * curve.polynomial.eval point := by
  let chain := reduced.1
  let degree := reduced.2.1
  have identity := Reduction.Numerator.ofChain_coefficient_eq preparation chain point
  rewrite [← degree.property] at identity
  have evaluated := congrArg (fun candidate => candidate.eval point) coordinates.property
  rewrite [eval_normalize, eval_scale] at evaluated
  exact identity.trans (congrArg (fun coefficient : Canonical =>
    coefficient * curve.polynomial.eval point ^ (input.denominatorPairs + 1) +
      (degree.val.specification.differential.scale * degree.val.specification.differential.numerator.eval point) *
        curve.polynomial.eval point ^ input.denominatorPairs +
      chain.exactCoefficient point * curve.polynomial.eval point) evaluated.symm)

/-- Construct the finite basis reduction of the derivative of an original bivariate odd-power differential.

The fibre supplies the exact original coefficient specialization and
squarefree witness. Both the numerator and defining polynomial are
differentiated on their original bivariate tables before the computed
differential is passed to the shared preparation.
-/
@[expose] def ofFamily (family numerator : GaussianBivariate) (parameter : Canonical)
    (fibre : Derivative.Parameter.Fibre (genus := genus) family parameter)
    (jet : InfinityCoefficients.Jet fibre.val)
    (preparation : Preparation fibre.val.polynomial fibre.val.squarefree) (pairs : Nat) (scale : Canonical) :
    Reduced fibre.val jet preparation
      (Derivative.Parameter.differential family parameter fibre numerator pairs scale) :=
  reduce fibre.val jet preparation (Derivative.Parameter.differential family parameter fibre numerator pairs scale)

end Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter

end
