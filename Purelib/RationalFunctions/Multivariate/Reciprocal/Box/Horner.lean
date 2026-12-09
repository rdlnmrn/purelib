module

public import Purelib.RationalFunctions.Multivariate.Reciprocal.Box
public import Purelib.Polynomial.Multivariate.Rational.Bounds
public import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Bounds
import Purelib.Tactic.Ring
import Purelib.Data.Vector.Basic

/-!
# Original reciprocal bounds from retained polynomial Horner caches

Six original coefficient folds bound a rational numerator, denominator and
both coordinate partials on one actual box. A genuine squared denominator
floor completes the five-entry reciprocal certificate in either direction.
-/

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction.Reciprocal.CoefficientBounds

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data renaming Vector → VectorData

set_option genInjectivity false in
/-- Exact coefficient-fold equalities for retained multivariate reciprocal Horner bounds. -/
structure HornersLaws (input : RationalFunction 2) (box : Box)
    (numerator denominator : Horner)
    (numeratorPartials denominatorPartials : VectorData Horner 2) : Prop where
  /-- The retained numerator bound equals the original sparse Horner fold. -/
  numerator_eq : numerator = Sparse.Bounds.bounds input.numerator box.coordinateSqBound
  /-- The retained denominator bound equals the original sparse Horner fold. -/
  denominator_eq : denominator = Sparse.Bounds.bounds input.denominator box.coordinateSqBound
  /-- Each retained numerator partial equals the original sparse derivative Horner fold. -/
  numeratorPartials_eq : ∀ direction, numeratorPartials.get direction =
    Sparse.Bounds.bounds (input.numerator.derivative direction) box.coordinateSqBound
  /-- Each retained denominator partial equals the original sparse derivative Horner fold. -/
  denominatorPartials_eq : ∀ direction, denominatorPartials.get direction =
    Sparse.Bounds.bounds (input.denominator.derivative direction) box.coordinateSqBound

set_option genInjectivity false in
/-- Six retained original Horner folds and their exact coefficient/box provenance.

The numerator, denominator and two pairs of partials remain the supplied
rational function's original sparse tables. This record adds no
replacement coefficient, box or checking outcome.
-/
structure Horners (input : RationalFunction 2) (box : Box) : Type where
  /-- The retained numerator Horner bound on the box coordinate-square ceiling. -/
  numerator : Horner
  /-- The retained denominator Horner bound on the box coordinate-square ceiling. -/
  denominator : Horner
  /-- The retained pair of numerator coordinate-partial Horner bounds. -/
  numeratorPartials : VectorData Horner 2
  /-- The retained pair of denominator coordinate-partial Horner bounds. -/
  denominatorPartials : VectorData Horner 2
  /-- Exact sparse Horner fold equalities for all six retained bounds. -/
  laws : HornersLaws input box numerator denominator numeratorPartials denominatorPartials

namespace Horners

variable {input : RationalFunction 2} {box : Box}

/-- The retained numerator bound equals the original sparse Horner fold. -/
theorem numerator_eq (saved : Horners input box) :
    saved.numerator = Sparse.Bounds.bounds input.numerator box.coordinateSqBound :=
  saved.laws.numerator_eq

/-- The retained denominator bound equals the original sparse Horner fold. -/
theorem denominator_eq (saved : Horners input box) :
    saved.denominator = Sparse.Bounds.bounds input.denominator box.coordinateSqBound :=
  saved.laws.denominator_eq

/-- Each retained numerator partial equals the original sparse derivative Horner fold. -/
theorem numeratorPartials_eq (saved : Horners input box) (direction : Fin 2) :
    saved.numeratorPartials.get direction =
      Sparse.Bounds.bounds (input.numerator.derivative direction) box.coordinateSqBound :=
  saved.laws.numeratorPartials_eq direction

/-- Each retained denominator partial equals the original sparse derivative Horner fold. -/
theorem denominatorPartials_eq (saved : Horners input box) (direction : Fin 2) :
    saved.denominatorPartials.get direction =
      Sparse.Bounds.bounds (input.denominator.derivative direction) box.coordinateSqBound :=
  saved.laws.denominatorPartials_eq direction

/-- Compute each original numerator, denominator and partial fold once for the supplied box. -/
def ofInput (input : RationalFunction 2) (box : Box) : Horners input box :=
  let numerator := Sparse.Bounds.bounds input.numerator box.coordinateSqBound
  let denominator := Sparse.Bounds.bounds input.denominator box.coordinateSqBound
  let numeratorPartials := vectorOfFn (fun direction : Fin 2 =>
    Sparse.Bounds.bounds (input.numerator.derivative direction) box.coordinateSqBound)
  let denominatorPartials := vectorOfFn (fun direction : Fin 2 =>
    Sparse.Bounds.bounds (input.denominator.derivative direction) box.coordinateSqBound)
  { numerator, denominator, numeratorPartials, denominatorPartials
    laws :=
      { numerator_eq := rfl
        denominator_eq := rfl
        numeratorPartials_eq := vectorOfFn_apply _
        denominatorPartials_eq := vectorOfFn_apply _ } }

/-- Read the shared original five-entry bank, with both partial ceilings added in fixed coordinate order. -/
@[expose] def data (saved : Horners input box) (lower : Rational) : VectorData Rational 5 :=
  .cons lower (.cons saved.denominator.value (.cons saved.numerator.value
    (.cons ((saved.numeratorPartials.get 0).value + (saved.numeratorPartials.get 1).value)
      (.cons ((saved.denominatorPartials.get 0).value + (saved.denominatorPartials.get 1).value) .nil))))

/-- Every actual box point supplies both coordinate-square bounds for its original environment. -/
private theorem coordinates {point : Canonical} (inside : box.Contains point) :
    ∀ index : Fin 2, (if index.val = 0 then point.re else point.im) ^ 2 ≤ box.coordinateSqBound := by
  intro index
  rewrite [box.coordinateSqBound_eq_original]
  by_cases first : index.val = 0
  · rewrite [ite_eq_left first]
    exact (Box.sq_le_endpoint_max inside.1 inside.2.1).trans (Basic.le_max_left _ _)
  · rewrite [ite_eq_right first]
    exact (Box.sq_le_endpoint_max inside.2.2.1 inside.2.2.2).trans (Basic.le_max_right _ _)

/-- Either retained nonnegative coordinate ceiling lies below their ordered sum. -/
private theorem entry_le_sum (values : VectorData Horner 2)
    (nonnegative : ∀ index, 0 ≤ (values.get index).value) (index : Fin 2) :
    (values.get index).value ≤ (values.get 0).value + (values.get 1).value := by
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases positions index with rfl | rfl
  · exact (show (values.get 0).value = (values.get 0).value + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (nonnegative 1))
  · exact (show (values.get 1).value = 0 + (values.get 1).value by ring1).trans_le
      (Arithmetic.add_le_add_direct (nonnegative 0) (Basic.le_refl _))

/-- A genuine raw denominator floor completes both coordinate certificates from the same six caches.

All four upper bounds and their nonnegativity are derived from the actual
original finite coefficient folds. The lower-to-upper comparison uses the
original lower-left box point; no desired reciprocal bound is an input.
-/
theorem coefficient_bounds (saved : Horners input box) (lower : Rational) (positive : 0 < lower)
    (floor : ∀ point : Canonical, box.Contains point → lower ≤ input.denominator.eval
      (fun component => if component.val = 0 then point.re else point.im) ^ 2)
    (direction : Fin 2) : CoefficientBounds box input direction (saved.data lower) := by
  have numeratorNonnegative : 0 ≤ saved.numerator.value := by
    rewrite [saved.numerator_eq]
    exact (Sparse.Bounds.nonnegative _ _ box.coordinateSqBound_nonneg).1
  have numeratorPartialNonnegative (index : Fin 2) : 0 ≤ (saved.numeratorPartials.get index).value := by
    rewrite [saved.numeratorPartials_eq index]
    exact (Sparse.Bounds.nonnegative _ _ box.coordinateSqBound_nonneg).1
  have denominatorPartialNonnegative (index : Fin 2) : 0 ≤ (saved.denominatorPartials.get index).value := by
    rewrite [saved.denominatorPartials_eq index]
    exact (Sparse.Bounds.nonnegative _ _ box.coordinateSqBound_nonneg).1
  have denominatorBound (point : Canonical) (inside : box.Contains point) :
      input.denominator.eval (fun component => if component.val = 0 then point.re else point.im) ^ 2 ≤
        saved.denominator.value := by
    rewrite [saved.denominator_eq]
    exact Sparse.Bounds.value_sq_le _ _ box.coordinateSqBound_nonneg _ (coordinates inside)
  have cornerInside : box.Contains (⟨box.xLower, box.yLower⟩ : Canonical) :=
    ⟨Basic.le_refl _, box.x_valid, Basic.le_refl _, box.y_valid⟩
  refine ⟨positive, (floor _ cornerInside).trans (denominatorBound _ cornerInside), numeratorNonnegative,
    Arithmetic.add_le_add_direct (numeratorPartialNonnegative 0) (numeratorPartialNonnegative 1),
    Arithmetic.add_le_add_direct (denominatorPartialNonnegative 0) (denominatorPartialNonnegative 1), ?_⟩
  intro point inside
  refine ⟨floor point inside, denominatorBound point inside, ?_, ?_, ?_⟩
  · change _ ≤ saved.numerator.value
    rewrite [saved.numerator_eq]
    exact Sparse.Bounds.value_sq_le _ _ box.coordinateSqBound_nonneg _ (coordinates inside)
  · have bound := Sparse.Bounds.value_sq_le (input.numerator.derivative direction) _
      box.coordinateSqBound_nonneg _ (coordinates inside)
    rewrite [← saved.numeratorPartials_eq direction] at bound
    exact bound.trans (entry_le_sum _ numeratorPartialNonnegative direction)
  · have bound := Sparse.Bounds.value_sq_le (input.denominator.derivative direction) _
      box.coordinateSqBound_nonneg _ (coordinates inside)
    rewrite [← saved.denominatorPartials_eq direction] at bound
    exact bound.trans (entry_le_sum _ denominatorPartialNonnegative direction)

end Horners

end Purelib.RationalFunctions.Multivariate.RationalFunction.Reciprocal.CoefficientBounds
