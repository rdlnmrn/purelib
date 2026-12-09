module
import Purelib.Data.Int.Arithmetic
import Purelib.Polynomial.Dense.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Interval.Basic
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Comparison.Dominance
public import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Winding.Polygon.Comparison
import Purelib.Polynomial.Winding.Polygon.Coordinate

import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Tactic.Ring

open Purelib.Polynomial.Dense.Gaussian.Path

open Purelib.Data

open Purelib.Polynomial

@[expose] public section

/-!
# Removing stationary vertices from nonvanishing polynomial walks

A repeated base coordinate has constant polynomial value.  Compare it with
that constant coordinate walk using zero Rouché error; the two endpoint
corrections agree.  This proof uses the existing finite winding formulas,
without polynomial extensionality or a change to the Cauchy-index program.
-/

namespace Purelib.Polynomial.Winding.Polygon.Stationary

open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Path

/-- A stationary polynomial edge has no index when its displayed value is
nonzero.  This includes values on either coordinate axis. -/
theorem segment_self_doubledWinding (polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (point : Gaussian.Basic.Canonical) (nonzero : polynomial.eval point ≠ 0) :
    (Segment.segment polynomial point point).doubledWinding = 0 := open Purelib in open
      Purelib.Geometry.Rational in by
  let value := polynomial.eval point
  let coordinate := Dense.Gaussian.Monomial.Coordinate.coordinatePolynomial
  let A := Components.pathReal coordinate value (value - value)
  let B := Components.pathImag coordinate value (value - value)
  let U := Components.pathReal polynomial point (point - point)
  let V := Components.pathImag polynomial point (point - point)
  let interval : Data.Rat.Interval.Bounds := ⟨0, 1, by decide⟩
  let clearance : Clearance.Pair.Basic.Certificate A B interval :=
    { bound := Gaussian.Norm.Basic.normSq value
      positive := Gaussian.Norm.Basic.normSq_pos nonzero
      lower := by
        intro time _inside
        simp only [A, B, Components.eval_pathReal, Components.eval_pathImag,
          Affine.Segment.line_self,
          coordinate, Dense.Gaussian.Monomial.Coordinate.coordinatePolynomial_eval, Gaussian.Norm.Basic.normSq]
        exact le_rfl }
  have formula : Comparison.SegmentHomotopyFormula coordinate polynomial value value point point := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [coordinate, Dense.Gaussian.Monomial.Coordinate.coordinatePolynomial_eval] using nonzero
    · simpa only [coordinate, Dense.Gaussian.Monomial.Coordinate.coordinatePolynomial_eval] using nonzero
    apply Dense.Rational.CauchyIndex.Comparison.Dominance.lineData_of_normDominance
      (C := U - A) (D := V - B) (root := interval)
      (by decide) clearance (Gaussian.Norm.Basic.normSq value) (Gaussian.Norm.Basic.normSq_pos nonzero)
    · intro time _inside
      simp only [U, V, A, B, Dense.Basic.DensePolynomial.eval_sub, Components.eval_pathReal,
        Components.eval_pathImag,
        Affine.Segment.line_self, coordinate, Dense.Gaussian.Monomial.Coordinate.coordinatePolynomial_eval, value,
          Gaussian.Norm.Basic.normSq]
      apply le_of_eq
      ring1
    · intro time
      rw [Dense.Basic.DensePolynomial.eval_sub]
      ring1
    · intro time
      rw [Dense.Basic.DensePolynomial.eval_sub]
      ring1
  have equality := Comparison.segmentRaw_eq_of_homotopy formula
  rw [Coordinate.coordinate_segment_self_doubledWinding] at equality
  exact equality.trans (by ring1)

/-- Removing a repeated initial vertex preserves the chain winding when the polynomial value there is nonzero.

The repeated point contributes the original stationary edge with zero doubled winding. Its removal preserves the same
ordered tail vertices and polynomial values. -/
theorem chainRaw_cons_self (polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial) (point :
  Gaussian.Basic.Canonical)
    (nonzero : polynomial.eval point ≠ 0) (remaining : List Gaussian.Basic.Canonical) :
    Basic.chainRaw polynomial point (point :: remaining) = Basic.chainRaw polynomial
      point remaining := by
  rw [Basic.chainRaw, segment_self_doubledWinding polynomial point nonzero,
    Data.Int.Arithmetic.zero_add]

/-- Closing a chain already at its nonvanishing base preserves its original raw winding. -/
theorem closedRaw_eq_chainRaw (polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (base : Gaussian.Basic.Canonical) (vertices : List Gaussian.Basic.Canonical)
    (closed : Purelib.Geometry.Rational.Polygon.Chain.terminal base vertices = base)
    (nonzero : polynomial.eval base ≠ 0) :
    Basic.closedRaw polynomial base vertices = Basic.chainRaw polynomial base vertices := by
  rewrite [Basic.closedRaw, Basic.chainRaw_append, closed, Basic.chainRaw,
    segment_self_doubledWinding polynomial base nonzero, Basic.chainRaw, Data.Int.Arithmetic.zero_add]
  exact Int.add_zero _

end Purelib.Polynomial.Winding.Polygon.Stationary
