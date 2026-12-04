module

public import Purelib.Polynomial.Dense.Map.Ring
public import Purelib.Polynomial.Dense.Gaussian.Derivative
public import Purelib.Data.Gaussian.Conjugate.Arithmetic
public import Purelib.Polynomial.Dense.ZeroMultiplicity
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Data.Gaussian.Power

/-!
# Coefficient conjugation of original Gaussian polynomials

The original coefficient map conjugates the same descending table. Its
Horner evaluation, exact normalized degree and original zero-root count
are retained without a second polynomial representation or evaluator.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.Conjugate

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- Conjugate the same original descending coefficient table with the original coefficient mapper. -/
abbrev polynomial (source : DensePolynomial Canonical) := Map.map Canonical.conj source

/-- Coefficient conjugation evaluates as the conjugate original value at the conjugated point. -/
theorem eval (source : DensePolynomial Canonical) (point : Canonical) :
    (polynomial source).eval point = Canonical.conj (source.eval (Canonical.conj point)) := by
  have mapped := Map.map_eval Canonical.conj rfl Canonical.conj_add Canonical.conj_mul source (Canonical.conj point)
  rewrite [Canonical.conj_conj] at mapped
  exact mapped.symm

/-- Coefficient conjugation transports the same original scalar value-and-derivative Horner state. -/
private theorem derivativeFold (coefficients : List Canonical) (point : Canonical)
    (state : Canonical × Canonical) :
    (coefficients.map Canonical.conj).foldl (Derivative.evalDerivativeStep point)
      (Canonical.conj state.1, Canonical.conj state.2) =
    let actual := coefficients.foldl (Derivative.evalDerivativeStep (Canonical.conj point)) state
    (Canonical.conj actual.1, Canonical.conj actual.2) := by
  induction coefficients generalizing state with
  | nil => rfl
  | cons coefficient remaining retained =>
    dsimp only [List.map_cons, List.foldl_cons]
    have step : Derivative.evalDerivativeStep point (Canonical.conj state.1, Canonical.conj state.2)
        (Canonical.conj coefficient) =
        (Canonical.conj (Derivative.evalDerivativeStep (Canonical.conj point) state coefficient).1,
          Canonical.conj (Derivative.evalDerivativeStep (Canonical.conj point) state coefficient).2) := by
      apply Prod.ext
      · change Canonical.conj state.1 * point + Canonical.conj coefficient =
          Canonical.conj (state.1 * Canonical.conj point + coefficient)
        rewrite [Canonical.conj_add, Canonical.conj_mul, Canonical.conj_conj]
        rfl
      · change Canonical.conj state.2 * point + Canonical.conj state.1 =
          Canonical.conj (state.2 * Canonical.conj point + state.1)
        rewrite [Canonical.conj_add, Canonical.conj_mul, Canonical.conj_conj]
        rfl
    change (remaining.map Canonical.conj).foldl (Derivative.evalDerivativeStep point)
      (Derivative.evalDerivativeStep point (state.1.conj, state.2.conj) coefficient.conj) = _
    rewrite [step]
    exact retained _

/-- The actual formal derivative of a conjugated coefficient table evaluates as the conjugate original derivative.

The same original finite Horner derivative fold supplies both sides. No
pointwise differential identity or replacement derivative table is assumed.
-/
theorem derivative_eval (source : DensePolynomial Canonical) (point : Canonical) :
    (Gaussian.Derivative.derivative (polynomial source)).eval point =
      Canonical.conj ((Gaussian.Derivative.derivative source).eval (Canonical.conj point)) := by
  have retained := congrArg Prod.snd (derivativeFold source.coeffs point (0, 0))
  exact (Gaussian.Derivative.eval_derivative (polynomial source) point).trans
    (retained.trans (congrArg Canonical.conj
      (Gaussian.Derivative.eval_derivative source (Canonical.conj point))).symm)

/-- Conjugating an original normalized table retains that same normalization. -/
theorem normalized (source : DensePolynomial Canonical) (retained : source.normalize = source) :
    (polynomial source).normalize = polynomial source :=
  (Map.map_normalize Canonical.conj rfl Canonical.conj_injective source).symm.trans
    (congrArg (Map.map Canonical.conj) retained)

/-- The original exact nonzero test is preserved by coefficient conjugation. -/
theorem nonzero (source : DensePolynomial Canonical) (retained : source.isZero = false) :
    (polynomial source).isZero = false :=
  (Map.map_isZero Canonical.conj rfl Canonical.conj_injective source).trans retained

/-- Coefficient conjugation retains the original normalized natural degree. -/
theorem natDegree (source : DensePolynomial Canonical) : (polynomial source).natDegree = source.natDegree :=
  Map.map_natDegree Canonical.conj rfl Canonical.conj_injective source

/-- The original zero-root multiplicity is preserved by coefficient conjugation. -/
theorem zeroMultiplicity (source : DensePolynomial Canonical) (retained : source.normalize = source)
    (notZero : source.isZero = false) : (polynomial source).zeroMultiplicity = source.zeroMultiplicity := by
  have identity : polynomial source = DensePolynomial.shift source.zeroMultiplicity (polynomial source.zeroCore) := by
    apply Extensionality.gaussian_normalized_eq_of_eval_eq (normalized source retained)
      (DensePolynomial.normalize_shift _ _)
    intro point
    rewrite [eval, DensePolynomial.eval_zeroCore_mul_power, Canonical.conj_mul]
    have power := Power.conj_pow (Canonical.conj point) source.zeroMultiplicity
    change Canonical.conj ((Canonical.conj point) ^ source.zeroMultiplicity) =
      (Canonical.conj (Canonical.conj point)) ^ source.zeroMultiplicity at power
    rewrite [Canonical.conj_conj] at power
    rewrite [power, DensePolynomial.eval_shift, eval]
    rfl
  have originalCore := DensePolynomial.zeroCore_eval_zero_nonzero notZero
  have coreAtZero : (polynomial source.zeroCore).eval 0 ≠ 0 := by
    rewrite [eval]
    exact Canonical.conj_ne_zero originalCore
  rewrite [identity, DensePolynomial.zeroMultiplicity_shift _
    (nonzero source.zeroCore (DensePolynomial.zeroCore_nonzero notZero)),
    DensePolynomial.zeroMultiplicity_eq_zero_of_eval_zero_nonzero _ coreAtZero]
  exact Nat.zero_add _

end Purelib.Polynomial.Dense.Gaussian.Conjugate

end
