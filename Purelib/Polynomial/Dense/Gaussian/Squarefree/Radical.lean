module

public import Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic
public import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
public import Purelib.Polynomial.Dense.Gaussian.Power
import Purelib.Data.Gaussian.Power
import Purelib.Polynomial.Dense.Evaluation
meta import Purelib.Elab.ConstructiveInjectivity

/-! Squarefree representatives of Gaussian polynomial zero sets, certified by two exact divisibilities. -/

public section

namespace Purelib.Polynomial.Dense.Gaussian.Squarefree

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Factorization.Identity
open Power (polynomialPower)

set_option genInjectivity false in
/-- A squarefree factor of the source whose finite power is divisible by the source.

The two coefficient identities preserve exactly the same zeros after any field extension.
Their explicit cofactors also transport quantitative boundary clearances. -/
structure Radical (source : CoefficientPolynomial) where
  /-- A squarefree representative of the distinct roots. -/
  polynomial : CoefficientPolynomial
  /-- Bézout certificate against the derivative of this representative. -/
  squarefree : Basic.SquarefreeCertificate polynomial
  /-- The remaining factor of the original polynomial. -/
  cofactor : CoefficientPolynomial
  /-- The representative divides the original polynomial. -/
  divides : ProductIdentity source polynomial cofactor
  /-- A finite exponent sufficient to include every original multiplicity. -/
  exponent : Nat
  /-- The complementary factor of the indicated power. -/
  complement : CoefficientPolynomial
  /-- The original polynomial divides this power of the representative. -/
  dividesPower : ProductIdentity (polynomialPower polynomial exponent) source complement

constructive_injectivity Radical

namespace Radical

/-- A squarefree polynomial represents its own distinct roots. -/
@[expose] def ofSquarefree (p : CoefficientPolynomial) (cert : Basic.SquarefreeCertificate p) : Radical p where
  polynomial := p
  squarefree := cert
  cofactor := DensePolynomial.constant 1
  divides := factorizationOfCandidateEvals _ _ _ fun z _ => by rw [DensePolynomial.eval_constant, mul_one]
  exponent := 1
  complement := DensePolynomial.constant 1
  dividesPower := factorizationOfCandidateEvals _ _ _ fun z _ => by
    rw [Power.eval_polynomialPower, pow_one, DensePolynomial.eval_constant, mul_one]

/-- Every positive power of a squarefree polynomial has the original polynomial as a radical. -/
@[expose] def ofPower (p : CoefficientPolynomial) (cert : Basic.SquarefreeCertificate p) (n : Nat) :
    Radical (polynomialPower p (n + 1)) where
  polynomial := p
  squarefree := cert
  cofactor := polynomialPower p n
  divides := factorizationOfCandidateEvals _ _ _ fun z _ => DensePolynomial.eval_mul _ _ z
  exponent := n + 1
  complement := DensePolynomial.constant 1
  dividesPower := factorizationOfCandidateEvals _ _ _ fun z _ => by rw [DensePolynomial.eval_constant, mul_one]

/-- The representative vanishes at a Gaussian rational precisely when the source does. -/
theorem eval_eq_zero_iff {p : CoefficientPolynomial} (r : Radical p) (z : Purelib.Data.Gaussian.Basic.Canonical) :
    r.polynomial.eval z = 0 ↔ p.eval z = 0 := by
  constructor
  · intro h
    rw [eval_factorization r.divides z, h, zero_mul]
  · intro h
    by_cases hz : r.polynomial.eval z = 0
    · exact hz
    · have vanishes := eval_factorization r.dividesPower z
      rw [Power.eval_polynomialPower, h, zero_mul] at vanishes
      exact (Purelib.Data.Gaussian.Power.pow_ne_zero_direct _ hz _ vanishes).elim

end Radical

end Purelib.Polynomial.Dense.Gaussian.Squarefree

end
