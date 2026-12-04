module

public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.Laurent
public import Purelib.Curves.Hyperelliptic.Differentials.Basis
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Tactic.QuotientFreeOmega

/-! # The actual parameter pivot for the parity-corrected differential basis -/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Differentials.Basis
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian

variable {genus : Nat} {curve : HyperellipticCurve genus} {jet : InfinityCoefficients.Jet curve}
  {coordinates : Data.Vector Canonical (2 * genus)} {scale : Canonical}
  {polynomial : { value : DensePolynomial Canonical //
    value = Reciprocal.padded (differential curve jet coordinates scale).numerator (2 * genus) }}
  {retained : jet.Principal polynomial.val (differential curve jet coordinates scale).scale}

/-- The actual substituted Laurent table of a scaled basis combination has zero logarithmic pivot.

In odd degree the original cap parameter is ramified, so the substituted
polynomial contains only even exponents. In even degree the same retained
principal product reads the zero infinity functional of the original
corrected basis numerator.
-/
public theorem basis_parameterPivot_zero
    (table : { value : CoefficientPolynomial // value = parameterPolynomial retained }) :
    Coefficient.coefficient table.val (parameterOrder curve) = 0 := by
  cases shape : curve.degreeShape with
  | odd _ =>
      have ramified : HyperellipticReciprocal.originOrder curve = 1 := by
        rewrite [HyperellipticReciprocal.originOrder, shape]
        rfl
      exact parameterPolynomial_odd_pivot retained ramified table
  | even _ =>
      have unramified : HyperellipticReciprocal.originOrder curve = 0 := by
        rewrite [HyperellipticReciprocal.originOrder, shape]
        rfl
      have naturalDegree := differential_numerator_degree_le curve jet coordinates scale
      have count : (differential curve jet coordinates scale).numerator.degreeCount ≤ 2 * genus + 1 := by
        change (differential curve jet coordinates scale).numerator.degreeCount - 1 ≤ 2 * genus at naturalDegree
        omega0
      have zero := infinityCoefficient_combination curve jet coordinates
      rewrite [infinityCoefficient, shape] at zero
      change InfinityCoefficients.evenFunctional curve jet (Dense.Evaluation.toVector (2 * genus + 1)
        (Dense.Evaluation.fromDense (combination curve jet coordinates).normalize)) = 0 at zero
      have evenPivot := InfinityCoefficients.Jet.Principal.even_coefficient curve jet _ _ count polynomial retained
      rewrite [parameterPolynomial_even_pivot retained unramified table, evenPivot,
        (differential_data curve jet coordinates scale).1, zero, mul_zero]
      rfl

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
