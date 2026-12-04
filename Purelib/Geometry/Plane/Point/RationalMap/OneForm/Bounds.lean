module

public import Purelib.Geometry.Plane.Point.RationalMap.OneForm
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.RationalFunctions.Multivariate.Composition.Denominator
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Exact denominator floors for a rational chart's pulled one-form -/

public section

namespace Purelib.Geometry.Plane.Point.RationalMap

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Positive floors on the original squared quotient denominators over an exact native box. -/
abbrev DenominatorFloors (source : Box) (forms : VectorData (RationalFunction 2) 2)
    (lower : VectorData Rational 2) : Prop :=
  ∀ coordinate, 0 < lower.get coordinate ∧ ∀ tag : Canonical, source.Contains tag →
    lower.get coordinate ≤ (forms.get coordinate).denominator.eval
      (environment (⟨tag.re, tag.im⟩ : Point Rational)) ^ 2

/-- Positive literal coefficient-denominator margins are transported through the original chart and form contraction.

Each composition uses its original numerator and denominator substitution
products. The pullback keeps both chart partials with their original
squared-coordinate denominator factors. -/
def pullbackFormFloors (source : Box) {map : RationalMap}
    (expressions : Expressions map) (forms : VectorData (RationalFunction 2) 2)
    (coordinateFloor : VectorData Rational 2)
    (coordinates : DenominatorFloors source (vectorOfFn (environment map)) coordinateFloor)
    (defined : ∀ tag : Canonical, source.Contains tag → map.Defined ⟨tag.re, tag.im⟩)
    (formFloor : VectorData Rational 2)
    (formPositive : ∀ index, 0 < formFloor.get index)
    (formBound : ∀ (tag : Canonical), source.Contains tag → ∀ index,
      formFloor.get index ≤ (forms.get index).denominator.eval
        (environment (map.eval ⟨tag.re, tag.im⟩)) ^ 2) :
    {floors : VectorData Rational 2 //
      DenominatorFloors source (pullbackForm expressions (composeForm map forms)) floors} := by
  let composed := RationalMap.composeForm map forms
  let compositionLower := fun (index : Fin 2) =>
    (forms.get index).compositionDenominatorFloor (fun i => coordinateFloor.get i) (formFloor.get index)
  have compositionPositive (index : Fin 2) : 0 < compositionLower index :=
    (forms.get index).compositionDenominatorFloor_pos _ _ (fun i => (coordinates i).1) (formPositive index)
  let first := compositionLower 0 * coordinateFloor.get 0 ^ 2
  let last := compositionLower 1 * coordinateFloor.get 1 ^ 2
  let lower : VectorData Rational 2 := vectorOfFn fun _ => first * last
  refine ⟨lower, ?_⟩
  intro direction
  have firstPositive : 0 < first := Arithmetic.mul_pos_direct (compositionPositive 0)
    (Arithmetic.exact_rational_sq_pos (coordinates 0).1.ne')
  have lastPositive : 0 < last := Arithmetic.mul_pos_direct (compositionPositive 1)
    (Arithmetic.exact_rational_sq_pos (coordinates 1).1.ne')
  constructor
  · dsimp only [lower]
    rw [vectorOfFn_apply]
    exact Arithmetic.mul_pos_direct firstPositive lastPositive
  · intro tag inside
    let point : Point Rational := ⟨tag.re, tag.im⟩
    have mapDefined := defined tag inside
    have environmentBound (index : Fin 2) :
        coordinateFloor.get index ≤ (environment map index).denominator.eval (environment point) ^ 2 := by
      have covered := (coordinates index).2 tag inside
      rewrite [vectorOfFn_apply] at covered
      exact covered
    have composedBound (index : Fin 2) : compositionLower index ≤
        (composed.get index).denominator.eval (environment point) ^ 2 := by
      change _ ≤ ((RationalMap.composeForm map forms).get index).denominator.eval (environment point) ^ 2
      rw [RationalMap.composeForm_original _ _ index]
      apply (forms.get index).compositionDenominatorFloor_le (environment map) (environment point)
        _ _ (map.coordinate_defined point mapDefined) (fun i => (coordinates i).1)
        environmentBound (formPositive index)
      have exactEnv := map.coordinate_eval point
      exact (formBound tag inside index).trans_eq (congrArg (fun value : Rational => value ^ 2)
        (Sparse.eval_congr _ _ _ exactEnv))
    have partialBound (index : Fin 2) : coordinateFloor.get index ^ 2 ≤
        ((expressions.first.get direction).get index).denominator.eval (environment point) ^ 2 := by
      rw [expressions.first_eq]
      let table := (environment map index).denominator
      change _ ≤ (Sparse.mul table table).eval (environment point) ^ 2
      rw [Sparse.eval_mul]
      exact (Arithmetic.pow_le_pow_direct (coordinates index).1.le (environmentBound index) 2).trans_eq (by ring1)
    have firstBound := Arithmetic.mul_le_mul_direct (composedBound 0) (partialBound 0)
      (Arithmetic.sq_nonneg_direct (coordinateFloor.get 0)) (Arithmetic.sq_nonneg_direct _)
    have lastBound := Arithmetic.mul_le_mul_direct (composedBound 1) (partialBound 1)
      (Arithmetic.sq_nonneg_direct (coordinateFloor.get 1)) (Arithmetic.sq_nonneg_direct _)
    have product := Arithmetic.mul_le_mul_direct firstBound lastBound lastPositive.le
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
    dsimp only [lower, RationalMap.pullbackForm]
    rw [vectorOfFn_apply, vectorOfFn_apply]
    change _ ≤ (Sparse.mul (Sparse.mul (composed.get 0).denominator
      ((expressions.first.get direction).get 0).denominator)
      (Sparse.mul (composed.get 1).denominator
        ((expressions.first.get direction).get 1).denominator)).eval (environment point) ^ 2
    rw [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul]
    exact product.trans_eq (by ring1)

end Purelib.Geometry.Plane.Point.RationalMap

end
