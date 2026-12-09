module

public import Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Dense.Arithmetic
public import Purelib.Polynomial.Dense.Power

/-! # Finite length and quadrance ceilings for dense coefficient programs -/

namespace Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.List.NormBounds (CoefficientsNormLe coefficientNormMaximum)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_one normSq_nonneg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Dense.Basic
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

set_option genInjectivity false in
/-- Independent numeric ceilings for the coefficient count and all coefficient quadrances. -/
public structure Envelope where
  /-- The maximum number of retained coefficients. -/
  count : Nat
  /-- The common nonnegative coefficient quadrance bound. -/
  quadrance : Rational

namespace Envelope

/-- Adding two nonnegative rational bounds preserves nonnegativity. -/
private theorem add_nonneg {first last : Rational} (left : 0 ≤ first) (right : 0 ≤ last) : 0 ≤ first + last :=
  (Rat.Fraction.Field.zero_add 0).symm.trans_le (Arithmetic.add_le_add_direct left right)

/-- The literal saved coefficient array satisfies both numerical ceilings. -/
@[expose] public def Fits (envelope : Envelope) (polynomial : CoefficientPolynomial) : Prop :=
  polynomial.coeffs.length ≤ envelope.count ∧ 0 ≤ envelope.quadrance ∧
    CoefficientsNormLe polynomial.coeffs envelope.quadrance

/-- The exact coefficient-count and finite quadrance-maximum readings. -/
@[expose] public def ofPolynomial (polynomial : CoefficientPolynomial) : Envelope :=
  ⟨polynomial.coeffs.length, coefficientNormMaximum polynomial.coeffs⟩

/-- The measured envelope bounds the same original polynomial. -/
public theorem ofPolynomial_fits (polynomial : CoefficientPolynomial) : (ofPolynomial polynomial).Fits polynomial :=
  ⟨Nat.le_refl _, (Gaussian.List.NormBounds.coefficientNormMaximum_pos _).le,
    Gaussian.List.NormBounds.coefficientsNormLe_maximum _⟩

/-- The common length and quadrance ceilings of the original dense sum. -/
@[expose] public def add (left right : Envelope) : Envelope :=
  ⟨max left.count right.count, 2 * (left.quadrance + right.quadrance)⟩

/-- The common length and quadrance ceilings of the original dense Horner product. -/
@[expose] public def mul (left right : Envelope) : Envelope :=
  ⟨left.count + right.count, (4 : Rational) ^ left.count * (1 + left.quadrance * right.quadrance)⟩

/-- The dense addition bounds retain its computed polynomial. -/
public theorem Fits.add {left right : Envelope} {p q : CoefficientPolynomial}
    (first : left.Fits p) (last : right.Fits q) : (left.add right).Fits (p + q) :=
  ⟨(DensePolynomial.coeffs_length_add_le _ _).trans (Nat.Order.max_le
      (first.1.trans (Nat.Order.le_max_left _ _)) (last.1.trans (Nat.Order.le_max_right _ _))),
    Arithmetic.mul_nonneg_direct (by decide) (add_nonneg first.2.1 last.2.1),
    Coefficients.add_le first.2.1 last.2.1 first.2.2 last.2.2⟩

/-- The dense multiplication bounds retain its computed polynomial. -/
public theorem Fits.mul {left right : Envelope} {p q : CoefficientPolynomial}
    (first : left.Fits p) (last : right.Fits q) : (left.mul right).Fits (p * q) :=
  ⟨(mul_length_le _ _).trans (Nat.add_le_add first.1 last.1),
    Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct (by decide) _)
      (add_nonneg (by decide) (Arithmetic.mul_nonneg_direct first.2.1 last.2.1)),
    Coefficients.mul_le first.1 first.2.1 last.2.1 first.2.2 last.2.2⟩

/-- Bound the literal dense scaling by a uniform ceiling for the scalar quadrance.

The scaled polynomial retains its original coefficient array, with leading
zeros removed by the original scaling operation.
-/
public theorem Fits.scale_le {base : Envelope} {p : CoefficientPolynomial}
    (paid : base.Fits p) (scalar : Canonical) {quadrance : Rational}
    (bounded : normSq scalar ≤ quadrance) :
    (⟨base.count, quadrance * base.quadrance⟩ : Envelope).Fits (p.scale scalar) := by
  have nonnegative : 0 ≤ quadrance := (normSq_nonneg scalar).trans bounded
  apply And.intro ((DensePolynomial.coeffs_length_scale_le scalar p).trans
    ((DensePolynomial.degreeCount_le_coeffs_length p).trans paid.1))
  refine ⟨Arithmetic.mul_nonneg_direct nonnegative paid.2.1, ?_⟩
  apply Coefficients.of_members
  intro entry member
  exact (Coefficients.norm_le_of_mem (Coefficients.scale_le scalar paid.2.2) member).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct bounded paid.2.1)

/-- The envelopes of the finite original positive-power chain, including its constant-one base. -/
@[expose] public def power (base : Envelope) : Nat → Envelope
  | 0 => ⟨1, 1⟩
  | count + 1 => (base.power count).mul base

/-- At every finite exponent the original dense power lies within its computed envelope. -/
public theorem Fits.power {base : Envelope} {polynomial : CoefficientPolynomial}
    (paid : base.Fits polynomial) : ∀ exponent, (base.power exponent).Fits (Dense.Power.power polynomial exponent)
  | 0 => by
      refine ⟨Nat.le_refl 1, (show (0 : Rational) ≤ 1 by decide), ?_⟩
      change normSq (1 : Canonical) ≤ 1 ∧ True
      exact ⟨normSq_one.trans_le (Rat.Fraction.Order.Basic.le_refl _), True.intro⟩
  | count + 1 => (paid.power count).mul paid

/-- The original additive fold obeys the fold of its aligned coefficient envelopes. -/
public theorem fits_foldl_add :
    ∀ (entries : List (CoefficientPolynomial × Envelope)) {accumulator : CoefficientPolynomial} {initial : Envelope},
      (∀ row ∈ entries, row.2.Fits row.1) → initial.Fits accumulator →
      ((entries.map Prod.snd).foldl add initial).Fits ((entries.map Prod.fst).foldl (· + ·) accumulator)
  | [], _, _, _, initial => initial
  | row :: tail, _, _, fits, initial =>
      fits_foldl_add tail (fun following member => fits following (.tail row member))
        (initial.add (fits row (.head tail)))

end Envelope
end Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients
