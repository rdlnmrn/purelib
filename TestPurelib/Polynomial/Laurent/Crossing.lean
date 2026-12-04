module

public import Purelib.Polynomial.Laurent.Crossing

/-!
# Scalar Laurent boundary-crossing index-jump regressions

Exact rational Laurent parameter-family fixtures covering inward/outward and
higher-multiplicity crossings, tangential-touch obstructions, pole-shifted
families, and compile-time checks of the global Toeplitz index-jump theorem.
-/

public section

namespace TestPurelib.Polynomial.Laurent.Crossing

open Purelib.Data
open Rat.Fraction (Rational)
open Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.Crossing

/-- Linear parameter-coefficient polynomial `a * u + b`. -/
@[expose] def paramLinear (a b : Canonical) : CoefficientPolynomial :=
  ⟨[a, b]⟩

/-- Constant parameter-coefficient polynomial `c`. -/
@[expose] def paramConst (c : Canonical) : CoefficientPolynomial :=
  ⟨[c]⟩

/-- Quadratic parameter-coefficient polynomial `a * u^2 + b * u + c`. -/
@[expose] def paramQuad (a b c : Canonical) : CoefficientPolynomial :=
  ⟨[a, b, c]⟩

/-- Cubic parameter-coefficient polynomial `a * u^3 + b * u^2 + c * u + d`. -/
@[expose] def paramCubic (a b c d : Canonical) : CoefficientPolynomial :=
  ⟨[a, b, c, d]⟩

/-- Inside-to-outside crossing `z - (1/2 + u)` on `u ∈ [0, 1]` (equivalently `z - t` on `t ∈ [1/2, 3/2]`). -/
@[expose] def outwardCrossingPath : Path :=
  ⟨[⟨paramConst 1, .nonnegative 1⟩,
    ⟨paramLinear (-1) (-(⟨(1 : Rational) / 2, 0⟩ : Canonical)), .nonnegative 0⟩]⟩

/-- Outside-to-inside crossing `z - (3/2 - u)` on `u ∈ [0, 1]` (equivalently `z - (2 - t)` on `t ∈ [1/2, 3/2]`). -/
@[expose] def inwardCrossingPath : Path :=
  ⟨[⟨paramConst 1, .nonnegative 1⟩,
    ⟨paramLinear 1 (-(⟨(3 : Rational) / 2, 0⟩ : Canonical)), .nonnegative 0⟩]⟩

/-- Multiplicity-2 inside-to-outside crossing `(z - (1/2 + u))^2` on `u ∈ [0, 1]`
(equivalently `(z - t)^2` on `t ∈ [1/2, 3/2]`). -/
@[expose] def doubleOutwardCrossingPath : Path :=
  ⟨[⟨paramConst 1, .nonnegative 2⟩,
    ⟨paramLinear (-2) (-1), .nonnegative 1⟩,
    ⟨paramQuad 1 1 ⟨(1 : Rational) / 4, 0⟩, .nonnegative 0⟩]⟩

/-- Tangential unit-circle touch `z - (1 + i(u - 1/2))` on `u ∈ [0, 1]`
(equivalently `z - (1 + i t)` on `t ∈ [-1/2, 1/2]`, tangent at `t = 0, z = 1`). -/
@[expose] def tangentTouchPath : Path :=
  ⟨[⟨paramConst 1, .nonnegative 1⟩,
    ⟨paramLinear ⟨0, -1⟩ ⟨-1, (1 : Rational) / 2⟩, .nonnegative 0⟩]⟩

/-- Pole-shifted inside-to-outside crossing `1 - (1/2 + u) z⁻¹` on `u ∈ [0, 1]`
(genuine negative exponent `z⁻¹`, `poleOrder = 1`, index jump `+1`). -/
@[expose] def poleShiftedOutwardPath : Path :=
  ⟨[⟨paramConst 1, .nonnegative 0⟩,
    ⟨paramLinear (-1) (-(⟨(1 : Rational) / 2, 0⟩ : Canonical)), .negative 0⟩]⟩

/-- Compile-time check: exact radial velocity of `outwardCrossingPath` at `(u = 1/2, z = 1)` is `+1`. -/
theorem m12_outward_radialVelocity :
    radialVelocity outwardCrossingPath outwardCrossingPath.shape.rawShift ((1 : Rational) / 2) 1 1 = 1 := by
  decide

/-- Compile-time check: exact radial velocity of `inwardCrossingPath` at `(u = 1/2, z = 1)` is `-1`. -/
theorem m12_inward_radialVelocity :
    radialVelocity inwardCrossingPath inwardCrossingPath.shape.rawShift ((1 : Rational) / 2) 1 1 = -1 := by
  decide

/-- Compile-time check: radial velocity of `doubleOutwardCrossingPath` at `(1/2, 1)` (mult `2`) is `+1`. -/
theorem m12_double_radialVelocity :
    radialVelocity doubleOutwardCrossingPath doubleOutwardCrossingPath.shape.rawShift
      ((1 : Rational) / 2) 1 2 = 1 := by
  decide

/-- Compile-time check: exact radial velocity of `tangentTouchPath` at `(u = 1/2, z = 1)` is `0`. -/
theorem m12_tangent_radialVelocity :
    radialVelocity tangentTouchPath tangentTouchPath.shape.rawShift ((1 : Rational) / 2) 1 1 = 0 := by
  decide

/-- Compile-time check: `index_jump_eq_signedCrossings` links actual endpoint ledgers to `signedCrossings`. -/
theorem m12_index_jump_contract {path : Path} {lo hi : Rational}
    (inv : CrossingInventory path lo hi)
    (left : EndpointLedger path lo) (right : EndpointLedger path hi) :
    right.ledger.index - left.ledger.index = inv.signedCrossings ∧
      inv.signedCrossings = (inv.totalOutward : Int) - (inv.totalInward : Int) :=
  ⟨inv.index_jump_eq_signedCrossings left right, inv.signedCrossings_eq_outward_sub_inward⟩

/-- Order-2 outer tangency `z - (1 + (u - 1/2)^2)` on `u ∈ [0, 1]` (index jump `0`). -/
@[expose] def outerTangencyPath : Path :=
  ⟨[⟨paramConst 1, .nonnegative 1⟩,
    ⟨paramQuad (-1) 1 (-(⟨(5 : Rational) / 4, 0⟩ : Canonical)), .nonnegative 0⟩]⟩

/-- Order-2 inner tangency `z - (1 - (u - 1/2)^2)` on `u ∈ [0, 1]` (index jump `0`). -/
@[expose] def innerTangencyPath : Path :=
  ⟨[⟨paramConst 1, .nonnegative 1⟩,
    ⟨paramQuad 1 (-1) (-(⟨(3 : Rational) / 4, 0⟩ : Canonical)), .nonnegative 0⟩]⟩

/-- Order-3 outward radial inflection `z - (1 + (u - 1/2)^3)` on `u ∈ [0, 1]` (index jump `+1`). -/
@[expose] def outwardInflectionPath : Path :=
  ⟨[⟨paramConst 1, .nonnegative 1⟩,
    ⟨paramCubic (-1) ⟨(3 : Rational) / 2, 0⟩ (-(⟨(3 : Rational) / 4, 0⟩ : Canonical))
      (-(⟨(7 : Rational) / 8, 0⟩ : Canonical)), .nonnegative 0⟩]⟩

/-- Order-3 inward radial inflection `z - (1 - (u - 1/2)^3)` on `u ∈ [0, 1]` (index jump `-1`). -/
@[expose] def inwardInflectionPath : Path :=
  ⟨[⟨paramConst 1, .nonnegative 1⟩,
    ⟨paramCubic 1 (-(⟨(3 : Rational) / 2, 0⟩ : Canonical)) ⟨(3 : Rational) / 4, 0⟩
      (-(⟨(9 : Rational) / 8, 0⟩ : Canonical)), .nonnegative 0⟩]⟩

/-- Mixed transverse outward crossing at `u = 1/4` and order-2 outer tangency at `u = 3/4`:
`z - (1 + 2 (u - 1/4) (u - 3/4)^2)` on `u ∈ [0, 1]` (index jump `+1`, 2 events, 1 tangency). -/
@[expose] def mixedHigherOrderPath : Path :=
  ⟨[⟨paramConst 1, .nonnegative 1⟩,
    ⟨paramCubic (-2) ⟨(7 : Rational) / 2, 0⟩ (-(⟨(15 : Rational) / 8, 0⟩ : Canonical))
      (-(⟨(23 : Rational) / 32, 0⟩ : Canonical)), .nonnegative 0⟩]⟩

/-- Compile-time check: isolated higher-order Laurent index-jump theorem links actual endpoint ledgers. -/
theorem a1_isolated_index_jump_contract {path : Path} {lo hi : Rational}
    (inv : IsolatedCrossingInventory path lo hi)
    (left : EndpointLedger path lo) (right : EndpointLedger path hi) :
    right.ledger.index - left.ledger.index = inv.signedCrossings ∧
      inv.signedCrossings = (inv.totalOutward : Int) - (inv.totalInward : Int) :=
  ⟨inv.index_jump_eq_signedCrossings left right, inv.signedCrossings_eq_outward_sub_inward⟩

end TestPurelib.Polynomial.Laurent.Crossing
