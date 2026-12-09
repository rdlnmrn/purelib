module

import Purelib.Polynomial.Piecewise
import Purelib.System.IO

/-! Regression tests for the purely algebraic piecewise-polynomial 1D toolkit:
nonnegativity, L^∞ bounds, 1D Morse critical counts, total variation, exact L^1 integrals,
algebraic 1D Brouwer degree, and closed planar ray-crossing winding. -/

namespace TestPurelib.Polynomial.Piecewise

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Derivative (derivative)
open Purelib.Polynomial.Piecewise

local instance (priority := high) : BEq Int := ⟨fun a b => @decide _ (Int.decEq a b)⟩

private def assertCheck (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [Piecewise/{label}]")

/-- Helper constructing a rational polynomial from descending coefficients `[c_d, ..., c_0]`. -/
private def mkPoly (cs : List Rational) : CoordinatePolynomial := ⟨cs⟩

/-- Positive quadratic `x^2 - 2x + 2` on `[-3, 3]`. -/
private def posQuadPiece : Piece :=
  ⟨-3, 3, by decide, mkPoly [1, -2, 2]⟩

/-- Indefinite quadratic `x^2 - 2` on `[-2, 2]`. -/
private def indefQuadPiece : Piece :=
  ⟨-2, 2, by decide, mkPoly [1, 0, -2]⟩

/-- Morse test cubic `x^3 - 3x` on `[-2, 2]` with one interior local max (`-1`) and one local min (`1`). -/
private def morseCubicPiece : Piece :=
  ⟨-2, 2, by decide, mkPoly [1, 0, -3, 0]⟩

/-- Quadratic `x^2` on `[-1, 2]` with total variation `1 + 4 = 5`. -/
private def sqPiece : Piece :=
  ⟨-1, 2, by decide, mkPoly [1, 0, 0]⟩

/-- Linear `x` on `[-1, 2]` with signed integral `3/2` and L^1 integral `5/2`. -/
private def linPiece : Piece :=
  ⟨-1, 2, by decide, mkPoly [1, 0]⟩

/-- Cubic `x^3 - 2x` on `[-2, 2]` with Brouwer degree `1` at `0`. -/
private def degreeCubicPiece : Piece :=
  ⟨-2, 2, by decide, mkPoly [1, 0, -2, 0]⟩

/-- Four-piece CCW diamond `(1, 0) → (0, 1) → (-1, 0) → (0, -1) → (1, 0)` parametrized on `[0, 1]` per edge. -/
private def ccwDiamond : List PlanarPiece :=
  [ ⟨0, 1, by decide, mkPoly [-1, 1], mkPoly [1, 0]⟩,
    ⟨0, 1, by decide, mkPoly [-1, 0], mkPoly [-1, 1]⟩,
    ⟨0, 1, by decide, mkPoly [1, -1], mkPoly [-1, 0]⟩,
    ⟨0, 1, by decide, mkPoly [1, 0], mkPoly [1, -1]⟩ ]

/-- Same CCW closed loop with mismatched per-piece parameter intervals (`[0, 1]`, `[-1, 0]`, `[2, 3]`, `[10, 11]`)
and curved edge `0` (`y(t) = 2t - t^2`), whose derivative flips sign between `start = 0` and `last.stop = 11`. -/
private def ccwMismatchedDiamond : List PlanarPiece :=
  [ ⟨0, 1, by decide, mkPoly [-1, 1], mkPoly [-1, 2, 0]⟩,
    ⟨-1, 0, by decide, mkPoly [-1, -1], mkPoly [-1, 0]⟩,
    ⟨2, 3, by decide, mkPoly [1, -3], mkPoly [-1, 2]⟩,
    ⟨10, 11, by decide, mkPoly [1, -10], mkPoly [1, -11]⟩ ]

/-- Compile-time theorem anchor verifying Morse–Euler balance, Brouwer existence, and clear-ray winding. -/
private theorem compile_time_anchors : True := by
  have _ := @orderedField_map_rat_pos.{0}
  have _ := @morse_euler_piece morseCubicPiece (by decide +kernel)
  have _ := @deriv_zero_of_local_min morseCubicPiece.poly
  have _ := @deriv_zero_of_local_max morseCubicPiece.poly
  have _ := @PiecewisePoly.supBoundedBy_iff_rational (PiecewisePoly.single indefQuadPiece) 2
  have _ := @PiecewisePoly.exists_root_of_brouwerDegree_ne_zero (PiecewisePoly.single degreeCubicPiece) 0
  have _ := @PiecewisePoly.exists_root_of_opposite_endpoints (PiecewisePoly.single degreeCubicPiece) 0
  have _ := @exact_totalVariation_monotone linPiece
  have _ := @abs_sub_le_partitionVariation sqPiece.poly
  have _ := @abs_polyIntegral_le_partitionL1Integral linPiece.poly
  have _ := @rayCrossingWinding_zero_of_clear ccwDiamond 5 0
  have _ := @closedRayCrossingWinding_zero_of_clear ccwDiamond
  trivial

/-- Executable regression suite exercising all `Purelib.Polynomial.Piecewise` decision and counting APIs. -/
public def check : IO Unit := do
  -- 1. Spline / polynomial nonnegativity
  let fPos := PiecewisePoly.single posQuadPiece
  let fIndef := PiecewisePoly.single indefQuadPiece
  assertCheck "x^2 - 2x + 2 nonneg on [-3, 3]" (@decide _ fPos.decideNonneg)
  assertCheck "x^2 - 2 not nonneg on [-2, 2]" (!@decide _ fIndef.decideNonneg)
  -- 2. L^∞ sup-norm bounds: on [-2, 2], max |x^2 - 2| = 2, so bound 2 holds and 3/2 fails
  assertCheck "|x^2 - 2| <= 2 on [-2, 2]" (@decide _ (fIndef.decideSupBound 2))
  assertCheck "|x^2 - 2| not <= 3/2 on [-2, 2]" (!@decide _ (fIndef.decideSupBound (3 / 2)))
  -- 3. 1D Morse critical counts on x^3 - 3x on [-2, 2]
  have hDerivNz : (derivative morseCubicPiece.poly).isZero = false := by decide +kernel
  let mins := pieceLocalMinCount morseCubicPiece hDerivNz
  let maxs := pieceLocalMaxCount morseCubicPiece hDerivNz
  let crits := pieceCriticalPoints morseCubicPiece hDerivNz
  assertCheck "x^3 - 3x has 2 interior critical points" (crits.length == 2)
  assertCheck "x^3 - 3x has 1 local min" (mins == 1)
  assertCheck "x^3 - 3x has 1 local max" (maxs == 1)
  -- 4. Total variation of x^2 on [-1, 2]: exact partition [-1, 0, 2] gives 5; sampled TV is in [49/10, 5]
  assertCheck "partitionVariation(x^2, [-1, 0, 2]) = 5"
    (decide (partitionVariation sqPiece.poly [-1, 0, 2] = 5))
  let tv := (PiecewisePoly.single sqPiece).totalVariationSampled (1 / 16) (by decide)
  assertCheck "TV(x^2, [-1, 2]) in [49/10, 5]" (decide ((49 : Rational) / 10 ≤ tv ∧ tv ≤ 5))
  -- 5. Exact signed integral and L^1 integral of x on [-1, 2]: ∫x = 3/2, exact partition L^1 = 5/2
  let fLin := PiecewisePoly.single linPiece
  assertCheck "∫_{-1}^2 x dx = 3/2" (decide (fLin.integral = 3 / 2))
  assertCheck "partitionL1Integral(x, [-1, 0, 2]) = 5/2"
    (decide (partitionL1Integral linPiece.poly [-1, 0, 2] = 5 / 2))
  let l1 := fLin.l1IntegralSampled (1 / 16) (by decide)
  assertCheck "∫_{-1}^2 |x| dx in [24/10, 5/2]" (decide ((24 : Rational) / 10 ≤ l1 ∧ l1 ≤ 5 / 2))
  -- 6. Algebraic 1D Brouwer degree of x^3 - 2x on [-2, 2] at y = 0
  let fDeg := PiecewisePoly.single degreeCubicPiece
  have hDegNz : ∀ p ∈ fDeg.pieces, (p.shift 0).poly.isZero = false := by
    intro p hp
    cases hp with
    | head => decide +kernel
    | tail _ h => cases h
  let deg := fDeg.brouwerDegree 0 hDegNz
  assertCheck "Brouwer degree of x^3 - 2x on [-2, 2] at 0 is 1" (deg == 1)
  -- 7. Closed planar ray-crossing winding on CCW diamond
  have hDiamNe : ccwDiamond ≠ [] := by intro h; cases h
  have hDiamY : ∀ p ∈ ccwDiamond, (p.yPoly - DensePolynomial.constant 0).isZero = false := by
    intro p hp
    rcases hp with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, h⟩⟩⟩⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · cases h
  have hDiamOutY : ∀ p ∈ ccwDiamond, (p.yPoly - DensePolynomial.constant 0).isZero = false := hDiamY
  let wIn := closedRayCrossingWinding ccwDiamond hDiamNe 0 0 hDiamY
  let wOut := closedRayCrossingWinding ccwDiamond hDiamNe 5 0 hDiamOutY
  assertCheck "CCW diamond winding around (0, 0) is 1" (wIn == 1)
  assertCheck "CCW diamond winding around (5, 0) is 0" (wOut == 0)
  have hMisNe : ccwMismatchedDiamond ≠ [] := by intro h; cases h
  have hMisY : ∀ p ∈ ccwMismatchedDiamond, (p.yPoly - DensePolynomial.constant 0).isZero = false := by
    intro p hp
    rcases hp with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, h⟩⟩⟩⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · cases h
  let wMisIn := closedRayCrossingWinding ccwMismatchedDiamond hMisNe 0 0 hMisY
  let wMisOut := closedRayCrossingWinding ccwMismatchedDiamond hMisNe 5 0 hMisY
  assertCheck "mismatched-domain CCW diamond winding around (0, 0) is 1" (wMisIn == 1)
  assertCheck "mismatched-domain CCW diamond winding around (5, 0) is 0" (wMisOut == 0)
  Purelib.System.IO.println "PASS [Piecewise]: nonneg, sup-bound, Morse, TV, L1, Brouwer degree, ray winding"

end TestPurelib.Polynomial.Piecewise
