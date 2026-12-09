module
public import Purelib.Polynomial.Clearance.Box.Dominance.Leading
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Polynomial.Clearance.Box.Line.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Evaluation

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

open Purelib.Data.Rat

open Purelib.Geometry.Rational

open Purelib.Polynomial

section
@[expose] public section

/-!
# Quantitative clearance on constructive box boundaries

Path certificates on horizontal and vertical lines are converted to geometric
side certificates.  Four finite positive bounds combine by minimum into one
box-boundary certificate.
-/

namespace Purelib.Polynomial.Clearance.Box.Line.Basic

/-- Retain the same vertical polynomial line with a supplied smaller positive quadrance bound. -/
def VerticalLineClearance.withBound {p : CoefficientPolynomial} {ambient : Box} {x : Fraction.Rational}
    (clearance : VerticalLineClearance p ambient x) (bound : Fraction.Rational) (positive : 0 < bound)
    (smaller : bound ≤ clearance.bound) : VerticalLineClearance p ambient x :=
  ⟨bound, positive, fun y lower upper => smaller.trans (clearance.lower y lower upper)⟩

/-- Retain the same horizontal polynomial line with a supplied smaller positive quadrance bound. -/
def HorizontalLineClearance.withBound {p : CoefficientPolynomial} {ambient : Box} {y : Fraction.Rational}
    (clearance : HorizontalLineClearance p ambient y) (bound : Fraction.Rational) (positive : 0 < bound)
    (smaller : bound ≤ clearance.bound) : HorizontalLineClearance p ambient y :=
  ⟨bound, positive, fun x lower upper => smaller.trans (clearance.lower x lower upper)⟩

/-- Restrict the retained line-clearance certificate to a refined box without recomputing its bound. -/
def VerticalLineClearance.restrict
    {p : CoefficientPolynomial} {ambient small : Box} {x : Fraction.Rational}
    (clearance : VerticalLineClearance p ambient x)
    (refines : small.Refines ambient) : VerticalLineClearance p small x where
  bound := clearance.bound
  positive := clearance.positive
  lower := fun y lower upper => clearance.lower y
    (refines.2.2.1.trans lower) (upper.trans refines.2.2.2)

/-- Restriction retains the original line-clearance bound exactly. -/
@[simp] theorem VerticalLineClearance.restrict_bound
    {p : CoefficientPolynomial} {ambient small : Box} {x : Fraction.Rational}
    (clearance : VerticalLineClearance p ambient x)
    (refines : small.Refines ambient) :
    (clearance.restrict refines).bound = clearance.bound := rfl

/-- Restrict the retained line-clearance certificate to a refined box without recomputing its bound. -/
def HorizontalLineClearance.restrict
    {p : CoefficientPolynomial} {ambient small : Box} {y : Fraction.Rational}
    (clearance : HorizontalLineClearance p ambient y)
    (refines : small.Refines ambient) : HorizontalLineClearance p small y where
  bound := clearance.bound
  positive := clearance.positive
  lower := fun x lower upper => clearance.lower x
    (refines.1.trans lower) (upper.trans refines.2.1)

/-- Restriction retains the original line-clearance bound exactly. -/
@[simp] theorem HorizontalLineClearance.restrict_bound
    {p : CoefficientPolynomial} {ambient small : Box} {y : Fraction.Rational}
    (clearance : HorizontalLineClearance p ambient y)
    (refines : small.Refines ambient) :
    (clearance.restrict refines).bound = clearance.bound := rfl

section Extension

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)

/-- Extend a retained vertical-line clearance using one positive bound on the added interval portions.

The original certificate handles every parameter in its original interval.
The supplied exterior bound handles parameters below or above that interval;
the retained minimum is positive in all three cases.
-/
public def VerticalLineClearance.extend
    {p : CoefficientPolynomial} {source : Box} {x : Fraction.Rational}
    (clearance : VerticalLineClearance p source x) (ambient : Box)
    (bound : Fraction.Rational) (positive : 0 < bound)
    (outside : ∀ y : Fraction.Rational, ambient.yLower ≤ y → y ≤ ambient.yUpper →
      (y < source.yLower ∨ source.yUpper < y) →
      bound ≤ Canonical.normSq (p.eval (Gaussian.Components.Basic.point x y))) :
    VerticalLineClearance p ambient x where
  bound := min clearance.bound bound
  positive := Fraction.Order.Basic.lt_min clearance.positive positive
  lower := by
    intro y lower upper
    by_cases sourceLower : source.yLower ≤ y
    · by_cases sourceUpper : y ≤ source.yUpper
      · exact (Fraction.Order.Basic.min_le_left _ _).trans
          (clearance.lower y sourceLower sourceUpper)
      · exact (Fraction.Order.Basic.min_le_right _ _).trans
          (outside y lower upper (Or.inr (Fraction.Order.Arithmetic.lt_of_not_ge_direct sourceUpper)))
    · exact (Fraction.Order.Basic.min_le_right _ _).trans
        (outside y lower upper (Or.inl (Fraction.Order.Arithmetic.lt_of_not_ge_direct sourceLower)))

/-- Extend a retained horizontal-line clearance using one positive bound on the added interval portions.

The original certificate handles every parameter in its original interval.
The supplied exterior bound handles parameters below or above that interval;
the retained minimum is positive in all three cases.
-/
public def HorizontalLineClearance.extend
    {p : CoefficientPolynomial} {source : Box} {y : Fraction.Rational}
    (clearance : HorizontalLineClearance p source y) (ambient : Box)
    (bound : Fraction.Rational) (positive : 0 < bound)
    (outside : ∀ x : Fraction.Rational, ambient.xLower ≤ x → x ≤ ambient.xUpper →
      (x < source.xLower ∨ source.xUpper < x) →
      bound ≤ Canonical.normSq (p.eval (Gaussian.Components.Basic.point x y))) :
    HorizontalLineClearance p ambient y where
  bound := min clearance.bound bound
  positive := Fraction.Order.Basic.lt_min clearance.positive positive
  lower := by
    intro x lower upper
    by_cases sourceLower : source.xLower ≤ x
    · by_cases sourceUpper : x ≤ source.xUpper
      · exact (Fraction.Order.Basic.min_le_left _ _).trans
          (clearance.lower x sourceLower sourceUpper)
      · exact (Fraction.Order.Basic.min_le_right _ _).trans
          (outside x lower upper (Or.inr (Fraction.Order.Arithmetic.lt_of_not_ge_direct sourceUpper)))
    · exact (Fraction.Order.Basic.min_le_right _ _).trans
        (outside x lower upper (Or.inl (Fraction.Order.Arithmetic.lt_of_not_ge_direct sourceLower)))

end Extension

section RootSquare

open Purelib.Data
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Polynomial.Dense.Gaussian.Bounds
open Purelib.Polynomial.Clearance.Box.Dominance

/-- Enclose one original vertical clearance while deriving every added portion's bound from the original root radius.

The source contains the coefficient root square and the target contains the
source. The same supplied actual exterior allowance is used below and above
the source interval, so no root isolation or line search is performed.
-/
def VerticalLineClearance.enclose
    {p : CoefficientPolynomial} {source : Box} {x : Fraction.Rational}
    (clearance : VerticalLineClearance p source x) (degreePositive : 0 < p.natDegree)
    (ambient : Box) (rootIncluded : (RootRadius.Box.largeSquareBox p).Refines source)
    (included : source.Refines ambient) (coordinateInside : source.xLower ≤ x ∧ x ≤ source.xUpper)
    (bound : Fraction.Rational) (positive : 0 < bound)
    (bound_eq : bound = Leading.exteriorClearanceBound p ambient) : VerticalLineClearance p ambient x :=
  clearance.extend ambient bound positive fun y lower upper outside => by
    have beyond : y < -RootRadius.denseLargeSquareRadius p ∨ RootRadius.denseLargeSquareRadius p < y := by
      rcases outside with below | above
      · exact Or.inl (below.trans_le rootIncluded.2.2.1)
      · exact Or.inr (rootIncluded.2.2.2.trans_lt above)
    have radial := Rat.Bounds.Square.radius_sq_lt_normSq_of_outside
      (y := x) (RootRadius.denseLargeSquareRadius_pos p) beyond
    have outsideNorm : RootRadius.denseLargeSquareRadius p ^ 2 ≤ Gaussian.Norm.Basic.normSq (point x y) := by
      change RootRadius.denseLargeSquareRadius p ^ 2 ≤ x ^ 2 + y ^ 2
      exact radial.le.trans_eq (by ring1)
    have inside : ambient.Contains (point x y) :=
      ⟨included.1.trans coordinateInside.1, coordinateInside.2.trans included.2.1, lower, upper⟩
    have lowerBound := Leading.exterior_lower degreePositive inside outsideNorm
    exact bound_eq.trans_le (by simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using lowerBound)

/-- Enclose one original horizontal clearance using the same original root-radius exterior estimate. -/
def HorizontalLineClearance.enclose
    {p : CoefficientPolynomial} {source : Box} {y : Fraction.Rational}
    (clearance : HorizontalLineClearance p source y) (degreePositive : 0 < p.natDegree)
    (ambient : Box) (rootIncluded : (RootRadius.Box.largeSquareBox p).Refines source)
    (included : source.Refines ambient) (coordinateInside : source.yLower ≤ y ∧ y ≤ source.yUpper)
    (bound : Fraction.Rational) (positive : 0 < bound)
    (bound_eq : bound = Leading.exteriorClearanceBound p ambient) : HorizontalLineClearance p ambient y :=
  clearance.extend ambient bound positive fun x lower upper outside => by
    have beyond : x < -RootRadius.denseLargeSquareRadius p ∨ RootRadius.denseLargeSquareRadius p < x := by
      rcases outside with below | above
      · exact Or.inl (below.trans_le rootIncluded.1)
      · exact Or.inr (rootIncluded.2.1.trans_lt above)
    have outsideNorm : RootRadius.denseLargeSquareRadius p ^ 2 ≤ Gaussian.Norm.Basic.normSq (point x y) := by
      change RootRadius.denseLargeSquareRadius p ^ 2 ≤ x ^ 2 + y ^ 2
      exact (Rat.Bounds.Square.radius_sq_lt_normSq_of_outside
        (y := y) (RootRadius.denseLargeSquareRadius_pos p) beyond).le
    have inside : ambient.Contains (point x y) :=
      ⟨lower, upper, included.2.2.1.trans coordinateInside.1, coordinateInside.2.trans included.2.2.2⟩
    have lowerBound := Leading.exterior_lower degreePositive inside outsideNorm
    exact bound_eq.trans_le (by simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using lowerBound)

end RootSquare

end Purelib.Polynomial.Clearance.Box.Line.Basic

end
