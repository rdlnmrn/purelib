module

import Purelib.Geometry.Rational.Box.Polynomial.Green
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Tactic.Ring

/-!
# Original polynomial Green clients

The polynomial one-form `-y³ dx+x² dy` retains its original canonical sparse
tables and original rational box. Exact side restrictions keep the descending
top-side sign. Translated and degenerate boxes check the original endpoint
dependence independently of any triangle-sum assumption.
-/

namespace TestPurelib.Geometry.Rational.PolynomialGreen

open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Polynomial.Multivariate
open Purelib.Polynomial.Ascending.Rational
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data

/-- The original horizontal component is canonicalized from its actual cancelling finite input coefficients. -/
private def horizontal : Sparse Rational 2 := Sparse.ofTerms
  [⟨.cons 2 (.cons 1 .nil), 5⟩, ⟨.cons 0 (.cons 3 .nil), -1⟩, ⟨.cons 2 (.cons 1 .nil), -5⟩]

/-- The original vertical component is the actual coordinate-square coefficient table. -/
private def vertical : Sparse Rational 2 := Sparse.ofTerms [⟨.cons 2 (.cons 0 .nil), 1⟩]

/-- The original ordered rational rectangle has width two and height three. -/
private def box : Box := ⟨0, 2, 0, 3, by decide, by decide⟩

/-- Retain all four actual original side polynomial restrictions once. -/
private def boundary := PolynomialBoundary.ofPolynomials box horizontal vertical

/-- The actual original cancelling sparse input produces the retained cubic horizontal component. -/
theorem original_cancellation : horizontal.terms = [⟨.cons 0 (.cons 3 .nil), -1⟩] := by decide

/-- Every actual retained side reads its same original fixed-coordinate polynomial table. -/
theorem original_side_tables : boundary.bottom.coefficients = [0] ∧ boundary.right.coefficients = [4] ∧
    boundary.top.coefficients = [-27] ∧ boundary.left.coefficients = [0] := by decide

/-- The original top side descends from two to zero, giving positive contribution fifty-four. -/
theorem original_top_sign : Integral.definiteIntegral boundary.top ⟨2, 0⟩ ⟨0, 0⟩ = (⟨54, 0⟩ : Canonical) := by
  change Integral.definiteIntegral ⟨boundary.top.coefficients⟩ _ _ = _
  rewrite [original_side_tables.2.2.1]
  change Integral.definiteIntegral (Monomial.monomial 0 (-27)) _ _ = _
  rewrite [Integral.definiteIntegral_monomial]
  apply Gaussian.Basic.ext
  · change (-27 : Rational) * Integral.moment 0 2 0 = 54
    decide
  · rfl

/-- The actual original curl is computed from the two same retained coefficient tables. -/
private def curl := Sparse.sub (Sparse.derivative 0 vertical) (Sparse.derivative 1 horizontal)

/-- The actual original partial derivatives give independently retained coefficients `3y²+2x`. -/
theorem original_curl_tables : curl.terms = [⟨.cons 0 (.cons 2 .nil), 3⟩, ⟨.cons 1 (.cons 0 .nil), 2⟩] := by decide

/-- The original degree-zero first-coordinate moment reads two. -/
private theorem x_constant : Integral.moment 0 0 2 = 2 := by
  dsimp only [Integral.moment]
  rewrite [Rat.Fraction.Cast.natCast_eq_fromInt 1]
  decide

/-- The original degree-one first-coordinate moment reads two. -/
private theorem x_linear : Integral.moment 1 0 2 = 2 := by
  dsimp only [Integral.moment]
  rewrite [Rat.Fraction.Cast.natCast_eq_fromInt 2]
  decide

/-- The original degree-zero second-coordinate moment reads three. -/
private theorem y_constant : Integral.moment 0 0 3 = 3 := by
  dsimp only [Integral.moment]
  rewrite [Rat.Fraction.Cast.natCast_eq_fromInt 1]
  decide

/-- The original degree-two second-coordinate moment reads nine. -/
private theorem y_square : Integral.moment 2 0 3 = 9 := by
  dsimp only [Integral.moment]
  rewrite [Rat.Fraction.Cast.natCast_eq_fromInt 3]
  decide

/-- The exact original area moment is independently computed as sixty-six. -/
theorem original_area_value : Sparse.rectangleIntegral box curl = 66 := by
  change Terms.weightedSum _ curl.terms = _
  rewrite [original_curl_tables]
  change (3 : Rational) * (Integral.moment 0 0 2 * Integral.moment 2 0 3) +
    (2 * (Integral.moment 1 0 2 * Integral.moment 0 0 3) + 0) = 66
  rewrite [x_constant, y_square, x_linear, y_constant]
  ring1

/-- The original four side occurrences obey the proved general polynomial Green identity. -/
theorem original_green : boundary.integral = (⟨Sparse.rectangleIntegral box curl, 0⟩ : Canonical) := boundary.green

/-- The actual same retained four side integral contributions independently sum to sixty-six. -/
theorem original_boundary_value : boundary.integral = (⟨66, 0⟩ : Canonical) := by
  dsimp only [PolynomialBoundary.integral]
  change Integral.definiteIntegral ⟨boundary.bottom.coefficients⟩ ⟨0, 0⟩ ⟨2, 0⟩ +
    Integral.definiteIntegral ⟨boundary.right.coefficients⟩ ⟨0, 0⟩ ⟨3, 0⟩ +
      Integral.definiteIntegral ⟨boundary.top.coefficients⟩ ⟨2, 0⟩ ⟨0, 0⟩ +
        Integral.definiteIntegral ⟨boundary.left.coefficients⟩ ⟨3, 0⟩ ⟨0, 0⟩ = _
  rewrite [original_side_tables.1, original_side_tables.2.1,
    original_side_tables.2.2.1, original_side_tables.2.2.2]
  change Integral.definiteIntegral (Monomial.monomial 0 0) _ _ +
    Integral.definiteIntegral (Monomial.monomial 0 4) _ _ +
      Integral.definiteIntegral (Monomial.monomial 0 (-27)) _ _ +
        Integral.definiteIntegral (Monomial.monomial 0 0) _ _ = _
  rewrite [Integral.definiteIntegral_monomial, Integral.definiteIntegral_monomial,
    Integral.definiteIntegral_monomial, Integral.definiteIntegral_monomial]
  apply Gaussian.Basic.ext
  · change (0 : Rational) * Integral.moment 0 0 2 + 4 * Integral.moment 0 0 3 +
      (-27) * Integral.moment 0 2 0 + 0 * Integral.moment 0 3 0 = 66
    rewrite [x_constant, y_constant, Integral.moment_reverse 0 0 2, Integral.moment_reverse 0 0 3,
      x_constant, y_constant]
    ring1
  · decide

/-- An original translated rational box retains its actual ordered endpoints. -/
private def translated : Box := ⟨-1, 2, 1, 3, by decide, by decide⟩

/-- Retain the same original one-form's actual side restrictions on this distinct original translated box. -/
private def translatedBoundary := PolynomialBoundary.ofPolynomials translated horizontal vertical

/-- The translated original first-coordinate constant moment reads three. -/
private theorem translated_x_constant : Integral.moment 0 (-1) 2 = 3 := by
  dsimp only [Integral.moment]
  rewrite [Rat.Fraction.Cast.natCast_eq_fromInt 1]
  decide

/-- The translated original first-coordinate linear moment reads three halves. -/
private theorem translated_x_linear : Integral.moment 1 (-1) 2 = 3 / 2 := by
  dsimp only [Integral.moment]
  rewrite [Rat.Fraction.Cast.natCast_eq_fromInt 2]
  decide

/-- The translated original second-coordinate constant moment reads two. -/
private theorem translated_y_constant : Integral.moment 0 1 3 = 2 := by
  dsimp only [Integral.moment]
  rewrite [Rat.Fraction.Cast.natCast_eq_fromInt 1]
  decide

/-- The translated original second-coordinate square moment reads twenty-six thirds. -/
private theorem translated_y_square : Integral.moment 2 1 3 = 26 / 3 := by
  dsimp only [Integral.moment]
  rewrite [Rat.Fraction.Cast.natCast_eq_fromInt 3]
  decide

/-- The original translated box has the independently computed exact curl moment eighty-four. -/
theorem original_translated_area : Sparse.rectangleIntegral translated curl = 84 := by
  change Terms.weightedSum _ curl.terms = _
  rewrite [original_curl_tables]
  change (3 : Rational) * (Integral.moment 0 (-1) 2 * Integral.moment 2 1 3) +
    (2 * (Integral.moment 1 (-1) 2 * Integral.moment 0 1 3) + 0) = 84
  rewrite [translated_x_constant, translated_y_square, translated_x_linear, translated_y_constant]
  calc
    _ = (3 : Rational) * ((26 / 3) * 3) + ((3 / 2) * 2) * 2 := by ring1
    _ = 3 * 26 + 3 * 2 := by
      rewrite [Rat.Fraction.Field.div_mul_cancel_of_ne 26 3 (by decide),
        Rat.Fraction.Field.div_mul_cancel_of_ne 3 2 (by decide)]
      rfl
    _ = _ := by ring1

/-- The actual same translated boundary integral reads eighty-four through the proved original Green identity. -/
theorem original_translated_boundary : translatedBoundary.integral = (⟨84, 0⟩ : Canonical) := by
  rewrite [translatedBoundary.green]
  change (⟨Sparse.rectangleIntegral translated curl, 0⟩ : Canonical) = _
  rewrite [original_translated_area]
  rfl

/-- A degenerate original box keeps its equal first-coordinate endpoints and actual second-coordinate interval. -/
private def degenerate : Box := ⟨2, 2, 0, 3, by decide, by decide⟩

/-- Retain the actual four original side occurrences of the same one-form on this degenerate box. -/
private def degenerateBoundary := PolynomialBoundary.ofPolynomials degenerate horizontal vertical

/-- Exact moments give zero original area for the degenerate box. -/
theorem original_degenerate_area : Sparse.rectangleIntegral degenerate curl = 0 := by decide

/-- The actual coincident original right and left sides cancel, giving exact zero boundary integral. -/
theorem original_degenerate_boundary : degenerateBoundary.integral = (0 : Canonical) := by
  rewrite [degenerateBoundary.green]
  change (⟨Sparse.rectangleIntegral degenerate curl, 0⟩ : Canonical) = _
  rewrite [original_degenerate_area]
  rfl

end TestPurelib.Geometry.Rational.PolynomialGreen
