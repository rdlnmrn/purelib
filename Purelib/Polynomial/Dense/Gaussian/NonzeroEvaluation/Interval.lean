module

public import Purelib.Polynomial.Dense.Gaussian.Components.Selection
public import Purelib.Polynomial.Dense.Rational.Nonzero.Search.Interval
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Data.Rat.Grid.Interior
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Evaluation

/-!
# Nonzero Gaussian polynomial values inside rational intervals

The original leading-coordinate selector supplies a nonzero rational
polynomial. Its existing bounded interior-grid scan computes a parameter at
which the original Gaussian polynomial is nonzero.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation.Interval

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Components
open Purelib.Polynomial.Dense.Rational.Nonzero

/-- Compute a nonzero evaluation parameter strictly inside the supplied proper rational interval.

The original selected coordinate table is computed once and passed to the
existing finite scan with its own natural degree as the search bound.
-/
@[expose] def parameter (p : CoefficientPolynomial) {a b : Rational}
    (nonzero : p.isZero = false) (less : a < b) : Rational :=
  let selected := Selection.selectedCoordinate p
  Search.Interval.interiorSearchValue selected selected.natDegree less
    (Selection.selectedCoordinate_nonzero p nonzero) (Nat.le_refl _)

/-- The computed parameter has nonzero original Gaussian value and lies strictly inside its supplied interval. -/
theorem parameter_spec (p : CoefficientPolynomial) {a b : Rational}
    (nonzero : p.isZero = false) (less : a < b) :
    p.eval (Gaussian.Cast.Path.ofCoordinate (parameter p nonzero less)) ≠ 0 ∧
      a < parameter p nonzero less ∧ parameter p nonzero less < b := by
  let selected := Selection.selectedCoordinate p
  have selectedNonzero := Selection.selectedCoordinate_nonzero p nonzero
  have found := Search.Interval.interiorSearchValue_spec selected selected.natDegree less
    selectedNonzero (Nat.le_refl _)
  exact ⟨Selection.eval_ne_zero_of_selectedCoordinate p _ found.1, found.2⟩

/-- The computed parameter retains membership in the original selected-coordinate interior candidate list. -/
theorem parameter_mem (p : CoefficientPolynomial) {a b : Rational}
    (nonzero : p.isZero = false) (less : a < b) :
    parameter p nonzero less ∈
      Purelib.Data.Rat.Grid.Interior.interiorCandidates a b
        (Selection.selectedCoordinate p).natDegree :=
  Search.Interval.interiorSearchValue_mem (Selection.selectedCoordinate p) _ less
    (Selection.selectedCoordinate_nonzero p nonzero) (Nat.le_refl _)

end Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation.Interval
