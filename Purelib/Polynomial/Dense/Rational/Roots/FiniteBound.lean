module
import Purelib.Data.Rat.Fraction
import Purelib.Algebra.Group.Negation
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Polynomial.Dense.Rational.Basic
import Purelib.Polynomial.Dense.RootBound

import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Tactic.Ring

/-!
# Finite root bounds for descending rational polynomials

Synthetic division removes one displayed root while retaining the original
quotient and remainder. The quotient's strictly shorter normalized coefficient
list bounds every remaining distinct root by induction on the retained points.
-/

open Purelib
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Polynomial

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

namespace Purelib.Polynomial.Dense.Rational.Roots.FiniteBound

/-- A nonzero rational polynomial has fewer distinct displayed roots than normalized coefficient slots.

The original duplicate-free root list and its pointwise zero evaluations
are retained. Synthetic division at its head keeps the same quotient,
remainder and factor identity while strictly decreasing coefficient count. -/
public theorem nodup_zeros_length_lt_degreeCount (p : Basic.CoordinatePolynomial)
    (nonzero : p.isZero = false) (points : List Fraction.Rational)
    (nodup : points.Nodup)
    (zeros : ∀ x ∈ points, p.eval x = 0) :
    points.length < p.degreeCount := by
  let : Algebra.Field.ExplicitField Fraction.Rational := Fraction.instExplicitField
  exact Dense.RootBound.Extensionality.nodup_zeros_length_lt_degreeCount
    p nonzero points nodup zeros

/-- Enough distinct rational zeros force the original dense polynomial to pass its zero test. -/
public theorem isZero_of_nodup_zeros (p : Basic.CoordinatePolynomial) (points : List Fraction.Rational)
    (distinct : points.Nodup) (enough : p.degreeCount ≤ points.length)
    (zeros : ∀ x ∈ points, p.eval x = 0) :
    p.isZero = true := by
  cases status : p.isZero
  · exact (Nat.not_lt_of_ge enough (nodup_zeros_length_lt_degreeCount p status points distinct zeros)).elim
  · rfl

end Purelib.Polynomial.Dense.Rational.Roots.FiniteBound
