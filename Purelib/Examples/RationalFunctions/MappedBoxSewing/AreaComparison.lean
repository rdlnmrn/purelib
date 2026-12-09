module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing
public import Purelib.Geometry.Plane.Metric.Field.Pullback
public import Purelib.Geometry.Plane.Metric.Curvature.Area.Bank.Process
public import Purelib.Polynomial.Bounds.Horner
public import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.Fin.Two
public import Purelib.Geometry.Plane.Metric.Curvature.Area.Bank.Bounds
import Purelib.Geometry.Plane.Metric.Curvature.Area.Bank.Polynomial
import Purelib.Geometry.Plane.Metric.Curvature.Area.Bank.Pullback
import Purelib.Geometry.Plane.Metric.Curvature.Pullback
import Purelib.RationalFunctions.Multivariate.Reciprocal.Box.Horner
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Rational.Geometric.Search
public import Purelib.Approximation.Rational.Budget.Weighted
public import Purelib.Approximation.Rational.Request.Square
import Purelib.Geometry.Plane.Point.RationalMap.ThirdDerivatives
public import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

/-!
# Original mapped-box source curvature samples

Each source metric is the genuine pullback of the retained varying target
metric by the corresponding original map. The initial physical bank retains
its admitted lower-corner sample; variation and source-comparison payments
remain separate obligations.
-/

public section

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.AreaComparison

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Rational
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Gaussian
open Purelib.Approximation.Gaussian
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Integration
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Plane.Metric.Curvature.Values
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Geometry.Rectangle.Partition

/-- Retain each indexed producer in a separately forced thunk. -/
private def deferred {family : Fin 2 → Type} (entries : (cell : Fin 2) → family cell) :
    DependentVector (fun cell => Thunk (family cell)) :=
  .ofFn fun cell => Thunk.mk fun _ => entries cell

/-- Force the same saved indexed thunk without rebuilding its producer. -/
def force {family : Fin 2 → Type} (rows : DependentVector (fun cell => Thunk (family cell)))
    (cell : Fin 2) : family cell := (rows.get cell).get

/-- An indexed saved thunk has the exact original producer value. -/
private theorem force_deferred {family : Fin 2 → Type} (entries : (cell : Fin 2) → family cell) (cell : Fin 2) :
    force (deferred entries) cell = entries cell := by
  change ((DependentVector.ofFn fun index => Thunk.mk fun _ => entries index).get cell).get = _
  rewrite [DependentVector.ofFn_get]
  rfl

/-- Keep both original pullbacks separately delayed at their actual map indices. -/
def pulledRows := deferred fun cell => Field.Pullback.ofMap metric (expressions.get cell)

/-- The actual source metric pulls back the original target metric through the retained map cache. -/
@[expose] def pulled (cell : Fin 2) := force pulledRows cell

/-- The source metric is admitted at every original box point by the actual map and target admissions. -/
theorem source_admitted (cell : Fin 2) (point : Point Rational)
    (inside : box.Contains ⟨point.x, point.y⟩) : (pulled cell).source.Admitted point :=
  (pulled cell).source_admitted
    (RationalMap.Differential.ofPoint (expressions.get cell) point (map_admitted cell point inside))
    (curvatureAdmitted cell ⟨point.x, point.y⟩ inside)

/-- The original mapped metric has a genuine positive determinant floor over each source box.

The map's actual Jacobian and the original target metric determinant
supply both factors. No inferred global minimum or sampled bound is used.
-/
theorem source_metric_floor (cell : Fin 2) (point : Point Rational)
    (inside : box.Contains ⟨point.x, point.y⟩) :
    (1 / 4 : Rational) ^ 2 ≤ ((pulled cell).source.formAt point).determinant := by
  let factor := (expressions.get cell).determinant.eval (Point.environment point)
  let image := (maps.get cell).eval point
  have bounds := map_denominator_bounds point inside
  have denominatorPositive := Arithmetic.pow_pos_direct
    ((by decide : (0 : Rational) < 1).trans_le bounds.1) 2
  have denominatorUpper := Arithmetic.pow_le_pow_direct
    ((by decide : (0 : Rational) ≤ 1).trans bounds.1) bounds.2 2
  have quotient := Field.div_le_div_of_nonneg_left_direct (by decide : (0 : Rational) ≤ 1)
    denominatorPositive denominatorUpper
  have factorFloor : (1 / 4 : Rational) ≤ factor :=
    (show (1 / 4 : Rational) = 1 / 2 ^ 2 by decide).trans_le
      (quotient.trans_eq (map_determinant cell point inside).symm)
  have imageFloor : (1 : Rational) ≤ 1 + image.x :=
    (show (1 : Rational) = 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (map_image_nonnegative cell point inside))
  have targetFloor : (1 : Rational) ≤ (metric.formAt image).determinant := by
    rewrite [metric_determinant image (curvatureAdmitted cell ⟨point.x, point.y⟩ inside)]
    exact (show (1 : Rational) = 1 ^ 4 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) imageFloor 4)
  have factorSquare := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 / 4) factorFloor 2
  have product := Arithmetic.mul_le_mul_of_nonneg_left_direct targetFloor (Arithmetic.sq_nonneg_direct factor)
  have actual := (pulled cell).source_determinant point (map_admitted cell point inside).1
    (curvatureAdmitted cell ⟨point.x, point.y⟩ inside).1
  exact factorSquare.trans ((show factor ^ 2 = factor ^ 2 * 1 by ring1).trans_le
    (product.trans_eq ((show factor ^ 2 * (metric.formAt image).determinant =
      factor * factor * (metric.formAt image).determinant by ring1).trans actual.symm)))

/-- Retain the original source partial producer once at each pullback index. -/
def sourcePartialRows := deferred fun cell => Field.Expressions.ofMetric (pulled cell).source

/-- The source partials are read from the same original pullback metric cache. -/
@[expose] def sourcePartials (cell : Fin 2) := force sourcePartialRows cell

/-- Retain each source connection with its original metric and partial indices. -/
def sourceConnectionRows := deferred fun cell => Connection.Expressions.ofPartials (sourcePartials cell)

/-- The source connection keeps the same source metric and its retained partial bank. -/
@[expose] def sourceConnection (cell : Fin 2) := force sourceConnectionRows cell

/-- The original map's abscissa denominator is shared by all source scalar views. -/
def coordinateDenominatorRows := deferred fun cell => ((maps.get cell).x.denominator : Sparse Rational 2)

/-- Read the saved original coordinateDenominator at its actual cell index. -/
@[expose] def coordinateDenominator (cell : Fin 2) : Sparse Rational 2 := force coordinateDenominatorRows cell

/-- The saved coordinateDenominator is the actual original indexed construction. -/
private theorem coordinateDenominator_original (cell :
    Fin 2) : coordinateDenominator cell = (maps.get cell).x.denominator :=
  force_deferred (fun cell => ((maps.get cell).x.denominator : Sparse Rational 2)) cell

/-- The numerator of the actual target affine factor uses the original map coordinate polynomials. -/
def affineNumeratorRows := deferred fun cell =>
  (Sparse.add (coordinateDenominator cell) (maps.get cell).x.numerator : Sparse Rational 2)

/-- Read the saved original affineNumerator at its actual cell index. -/
@[expose] def affineNumerator (cell : Fin 2) : Sparse Rational 2 := force affineNumeratorRows cell

/-- The saved affineNumerator is the actual original indexed construction. -/
private theorem affineNumerator_original (cell :
    Fin 2) : affineNumerator cell = Sparse.add (coordinateDenominator cell) (maps.get cell).x.numerator :=
  force_deferred (fun cell =>
    (Sparse.add (coordinateDenominator cell) (maps.get cell).x.numerator : Sparse Rational 2)) cell

/-- Cache the original denominator square for the source density and curvature views. -/
def denominatorSquareRows := deferred fun cell =>
  (Sparse.mul (coordinateDenominator cell) (coordinateDenominator cell) : Sparse Rational 2)

/-- Read the saved original denominatorSquare at its actual cell index. -/
@[expose] def denominatorSquare (cell : Fin 2) : Sparse Rational 2 := force denominatorSquareRows cell

/-- The saved denominatorSquare is the actual original indexed construction. -/
private theorem denominatorSquare_original (cell :
    Fin 2) : denominatorSquare cell = Sparse.mul (coordinateDenominator cell) (coordinateDenominator cell) :=
  force_deferred (fun cell =>
    (Sparse.mul (coordinateDenominator cell) (coordinateDenominator cell) : Sparse Rational 2)) cell

/-- Cache the original denominator fourth power once. -/
def denominatorFourthRows := deferred fun cell =>
  (Sparse.mul (denominatorSquare cell) (denominatorSquare cell) : Sparse Rational 2)

/-- Read the saved original denominatorFourth at its actual cell index. -/
@[expose] def denominatorFourth (cell : Fin 2) : Sparse Rational 2 := force denominatorFourthRows cell

/-- The saved denominatorFourth is the actual original indexed construction. -/
private theorem denominatorFourth_original (cell :
    Fin 2) : denominatorFourth cell = Sparse.mul (denominatorSquare cell) (denominatorSquare cell) :=
  force_deferred (fun cell => (Sparse.mul (denominatorSquare cell) (denominatorSquare cell) : Sparse Rational 2)) cell

/-- Cache the actual target affine numerator square once. -/
def affineSquareRows := deferred fun cell =>
  (Sparse.mul (affineNumerator cell) (affineNumerator cell) : Sparse Rational 2)

/-- Read the saved original affineSquare at its actual cell index. -/
@[expose] def affineSquare (cell : Fin 2) : Sparse Rational 2 := force affineSquareRows cell

/-- The saved affineSquare is the actual original indexed construction. -/
private theorem affineSquare_original (cell :
    Fin 2) : affineSquare cell = Sparse.mul (affineNumerator cell) (affineNumerator cell) :=
  force_deferred (fun cell => (Sparse.mul (affineNumerator cell) (affineNumerator cell) : Sparse Rational 2)) cell

/-- Cache the actual target affine numerator fourth power once. -/
def affineFourthRows := deferred fun cell =>
  (Sparse.mul (affineSquare cell) (affineSquare cell) : Sparse Rational 2)

/-- Read the saved original affineFourth at its actual cell index. -/
@[expose] def affineFourth (cell : Fin 2) : Sparse Rational 2 := force affineFourthRows cell

/-- The saved affineFourth is the actual original indexed construction. -/
private theorem affineFourth_original (cell :
    Fin 2) : affineFourth cell = Sparse.mul (affineSquare cell) (affineSquare cell) :=
  force_deferred (fun cell => (Sparse.mul (affineSquare cell) (affineSquare cell) : Sparse Rational 2)) cell

/-- The source determinant view uses the same original numerator and denominator factors. -/
def determinantRows := deferred fun cell =>
  (⟨affineFourth cell, Sparse.mul (denominatorFourth cell) (denominatorFourth cell)⟩ : RationalFunction 2)

/-- Read the saved original determinant at its actual cell index. -/
@[expose] def determinant (cell : Fin 2) : RationalFunction 2 := force determinantRows cell

/-- The saved determinant is the actual original indexed construction. -/
private theorem determinant_original (cell :
    Fin 2) : determinant cell = ⟨affineFourth cell, Sparse.mul (denominatorFourth cell) (denominatorFourth cell)⟩ :=
  force_deferred (fun cell =>
    (⟨affineFourth cell, Sparse.mul (denominatorFourth cell) (denominatorFourth cell)⟩ : RationalFunction 2)) cell

/-- The source Gaussian view retains the same original factors in the opposite quotient. -/
def gaussianRows := deferred fun cell => (⟨denominatorFourth cell, affineFourth cell⟩ : RationalFunction 2)

/-- Read the saved original gaussian at its actual cell index. -/
@[expose] def gaussian (cell : Fin 2) : RationalFunction 2 := force gaussianRows cell

/-- The saved gaussian is the actual original indexed construction. -/
private theorem gaussian_original (cell : Fin 2) : gaussian cell = ⟨denominatorFourth cell, affineFourth cell⟩ :=
  force_deferred (fun cell => (⟨denominatorFourth cell, affineFourth cell⟩ : RationalFunction 2)) cell

/-- The positive source density view keeps the same two squared factor caches. -/
def densityRows := deferred fun cell => (⟨affineSquare cell, denominatorFourth cell⟩ : RationalFunction 2)

/-- Read the saved original density at its actual cell index. -/
@[expose] def density (cell : Fin 2) : RationalFunction 2 := force densityRows cell

/-- The saved density is the actual original indexed construction. -/
private theorem density_original (cell : Fin 2) : density cell = ⟨affineSquare cell, denominatorFourth cell⟩ :=
  force_deferred (fun cell => (⟨affineSquare cell, denominatorFourth cell⟩ : RationalFunction 2)) cell

/-- The original map denominator is bounded between one and two on its source box. -/
theorem coordinate_denominator_bounds (cell : Fin 2) (point : Point Rational)
    (inside : box.Contains ⟨point.x, point.y⟩) :
    1 ≤ (coordinateDenominator cell).eval (Point.environment point) ∧
      (coordinateDenominator cell).eval (Point.environment point) ≤ 2 := by
  rewrite [coordinateDenominator_original, map_denominator_value]
  exact map_denominator_bounds point inside

/-- The actual affine numerator is the original map denominator times the target affine factor. -/
theorem affine_numerator_value (cell : Fin 2) (point : Point Rational)
    (inside : box.Contains ⟨point.x, point.y⟩) :
    (affineNumerator cell).eval (Point.environment point) =
      (1 + ((maps.get cell).eval point).x) * (coordinateDenominator cell).eval (Point.environment point) := by
  have nonzero := (map_admitted cell point inside).1.1
  rewrite [affineNumerator_original, coordinateDenominator_original, Sparse.eval_add]
  change (maps.get cell).x.denominator.eval (Point.environment point) +
      (maps.get cell).x.numerator.eval (Point.environment point) =
    (1 + (maps.get cell).x.numerator.eval (Point.environment point) /
      (maps.get cell).x.denominator.eval (Point.environment point)) *
        (maps.get cell).x.denominator.eval (Point.environment point)
  calc
    _ = (maps.get cell).x.denominator.eval (Point.environment point) +
        ((maps.get cell).x.numerator.eval (Point.environment point) /
          (maps.get cell).x.denominator.eval (Point.environment point)) *
            (maps.get cell).x.denominator.eval (Point.environment point) :=
      congrArg (fun last : Rational => (maps.get cell).x.denominator.eval (Point.environment point) + last)
        (Fraction.Field.div_mul_cancel_of_ne _ _ nonzero).symm
    _ = _ := by ring1

/-- Both actual factors of the retained source scalar views are bounded away from zero. -/
theorem scalar_floors (cell : Fin 2) (point : Point Rational)
    (inside : box.Contains ⟨point.x, point.y⟩) :
    1 ≤ (coordinateDenominator cell).eval (Point.environment point) ∧
      1 ≤ (affineNumerator cell).eval (Point.environment point) := by
  have denominator := (coordinate_denominator_bounds cell point inside).1
  have target : (1 : Rational) ≤ 1 + ((maps.get cell).eval point).x :=
    (show (1 : Rational) = 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (map_image_nonnegative cell point inside))
  constructor
  · exact denominator
  · rewrite [affine_numerator_value cell point inside]
    exact (show (1 : Rational) = 1 * 1 by decide).trans_le
      (Arithmetic.mul_le_mul_direct target denominator (by decide : (0 : Rational) ≤ 1)
        ((by decide : (0 : Rational) ≤ 1).trans target))

/-- The retained polynomial factors read their actual source determinant and Gaussian quotients. -/
theorem scalar_raw (cell : Fin 2) (point : Point Rational) :
    (determinant cell).numerator.eval (Point.environment point) =
        (affineNumerator cell).eval (Point.environment point) ^ 4 ∧
      (determinant cell).denominator.eval (Point.environment point) =
        (coordinateDenominator cell).eval (Point.environment point) ^ 8 ∧
      (gaussian cell).numerator.eval (Point.environment point) =
        (coordinateDenominator cell).eval (Point.environment point) ^ 4 ∧
      (gaussian cell).denominator.eval (Point.environment point) =
        (affineNumerator cell).eval (Point.environment point) ^ 4 := by
  constructor
  · rewrite [determinant_original, affineFourth_original, affineSquare_original]
    rewrite [Sparse.eval_mul, Sparse.eval_mul]
    ring1
  constructor
  · rewrite [determinant_original, denominatorFourth_original, denominatorSquare_original]
    rewrite [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul]
    ring1
  constructor
  · rewrite [gaussian_original, denominatorFourth_original, denominatorSquare_original]
    rewrite [Sparse.eval_mul, Sparse.eval_mul]
    ring1
  · rewrite [gaussian_original, affineFourth_original, affineSquare_original]
    rewrite [Sparse.eval_mul, Sparse.eval_mul]
    ring1

/-- The same two original map factors supply both genuine whole-box denominator-square floors. -/
theorem denominator_floors (cell : Fin 2) (point : Point Rational)
    (inside : box.Contains ⟨point.x, point.y⟩) :
    (1 : Rational) ≤ (determinant cell).denominator.eval (Point.environment point) ^ 2 ∧
      (1 : Rational) ≤ (gaussian cell).denominator.eval (Point.environment point) ^ 2 := by
  have floors := scalar_floors cell point inside
  have first := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) floors.1 8
  have last := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) floors.2 4
  constructor
  · rewrite [(scalar_raw cell point).2.1]
    exact (show (1 : Rational) = (1 ^ 8) ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 ^ 8) first 2)
  · rewrite [(scalar_raw cell point).2.2.2]
    exact (show (1 : Rational) = (1 ^ 4) ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 ^ 4) last 2)

/-- The actual target affine factor is the ratio of the two retained source polynomials. -/
theorem affine_ratio (cell : Fin 2) (point : Point Rational)
    (inside : box.Contains ⟨point.x, point.y⟩) :
    1 + ((maps.get cell).eval point).x =
      (affineNumerator cell).eval (Point.environment point) /
        (coordinateDenominator cell).eval (Point.environment point) := by
  have nonzero : (coordinateDenominator cell).eval (Point.environment point) ≠ 0 := by
    rewrite [coordinateDenominator_original]
    exact (map_admitted cell point inside).1.1
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  exact (affine_numerator_value cell point inside).symm.trans
    (Fraction.Field.div_mul_cancel_of_ne _ _ nonzero).symm

/-- Retain the actual third derivatives of each original map expression bank. -/
def thirdRows := deferred fun cell => RationalMap.ThirdDerivatives.ofExpressions (expressions.get cell)

/-- The same retained original map expression bank supplies its saved third derivatives. -/
@[expose] def third (cell : Fin 2) := force thirdRows cell

/-- The finite Jacobian and affine-factor quotient produce the compact source determinant reading. -/
private theorem determinant_identity (denominator numerator : Rational) :
    (1 / denominator ^ 2) ^ 2 * (numerator / denominator) ^ 4 =
      numerator ^ 4 / denominator ^ 8 := by
  simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_pow_direct]
  ring1

/-- The actual positive affine quotient gives the compact source Gaussian reading. -/
private theorem gaussian_identity (denominator numerator : Rational)
    (denominatorPositive : 0 < denominator) (numeratorPositive : 0 < numerator) :
    1 / (numerator / denominator) ^ 4 = denominator ^ 4 / numerator ^ 4 := by
  have quotientPositive := Field.div_pos_direct numeratorPositive denominatorPositive
  apply Fraction.Field.div_eq_div_of_cross_mul (Arithmetic.pow_pos_direct quotientPositive 4).ne'
    (Arithmetic.pow_pos_direct numeratorPositive 4).ne'
  have cancel := Fraction.Field.div_mul_cancel_of_ne numerator denominator denominatorPositive.ne'
  calc
    _ = ((numerator / denominator) * denominator) ^ 4 := by rewrite [cancel]; ring1
    _ = _ := by ring1

/-- The original pullback metric and curvature chains read the same retained compact scalar views.

Both equalities use the actual map, target metric and source Values at the
same admitted point. Gaussian invariance consumes the original third-jet
cache; neither a physical sample nor a comparison is assumed.
-/
theorem readings (cell : Fin 2) (point : Point Rational) (admitted : (pulled cell).source.Admitted point)
    (values : Curvature.Values (sourceConnection cell) point admitted)
    (inside : box.Contains ⟨point.x, point.y⟩) :
    (determinant cell).eval (Point.environment point) = values.data.form.determinant ∧
      (gaussian cell).eval (Point.environment point) = values.curvature.gaussian := by
  let mapData := RationalMap.Differential.ofPoint (expressions.get cell) point (map_admitted cell point inside)
  let targetAdmitted := curvatureAdmitted cell ⟨point.x, point.y⟩ inside
  let target := Curvature.Values.ofExpressions connectionExpressions mapData.image targetAdmitted
  let denominator := (coordinateDenominator cell).eval (Point.environment point)
  let numerator := (affineNumerator cell).eval (Point.environment point)
  have floors := scalar_floors cell point inside
  have denominatorPositive : 0 < denominator := (by decide : (0 : Rational) < 1).trans_le floors.1
  have numeratorPositive : 0 < numerator := (by decide : (0 : Rational) < 1).trans_le floors.2
  have targetPositive : 0 < 1 + mapData.image.x :=
    (by decide : (0 : Rational) < 1).trans_le
      ((show (1 : Rational) = 1 + 0 by decide).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) (map_image_nonnegative cell point inside)))
  have ratio : 1 + mapData.image.x = numerator / denominator := affine_ratio cell point inside
  have factor : (expressions.get cell).determinant.eval (Point.environment point) = 1 / denominator ^ 2 :=
    (map_determinant cell point inside).trans
      (congrArg (fun value : Rational => 1 / value ^ 2)
        ((map_denominator_value cell point).symm.trans
          (congrArg (fun input => input.eval (Point.environment point))
            (coordinateDenominator_original cell).symm)))
  have originalDet := (pulled cell).source_determinant point (map_admitted cell point inside).1 targetAdmitted.1
  have targetDet := (metric_determinant mapData.image targetAdmitted).trans
    (congrArg (fun value : Rational => value ^ 4) ratio)
  have sourceDet := (congrArg (fun form => form.determinant) values.data.form_eq).trans originalDet
  have gaussianPullback := Curvature.gaussian_pullback mapData (pulled cell) (third cell)
    (RationalMap.ThirdDerivatives.Values.ofPoint (third cell) mapData) target.differential
      values.differential values.curvature target.curvature
  have targetGaussian := (metric_gaussian mapData.image targetAdmitted target targetPositive).trans
    (congrArg (fun value : Rational => 1 / value ^ 4) ratio)
  constructor
  · change (determinant cell).numerator.eval _ / (determinant cell).denominator.eval _ = _
    rewrite [(scalar_raw cell point).1, (scalar_raw cell point).2.1]
    exact (determinant_identity denominator numerator).symm.trans
      ((show (1 / denominator ^ 2) ^ 2 * (numerator / denominator) ^ 4 =
          (1 / denominator ^ 2) * (1 / denominator ^ 2) * (numerator / denominator) ^ 4 by ring1).trans
        ((congrArg₂ (fun factor det : Rational => factor * factor * det) factor.symm targetDet.symm).trans
        sourceDet.symm))
  · change (gaussian cell).numerator.eval _ / (gaussian cell).denominator.eval _ = _
    rewrite [(scalar_raw cell point).2.2.1, (scalar_raw cell point).2.2.2]
    exact (gaussian_identity denominator numerator denominatorPositive numeratorPositive).symm.trans
      (targetGaussian.symm.trans gaussianPullback.symm)

/-- The exact positive source density reads the same retained squared map factors. -/
theorem density_value (cell : Fin 2) (point : Point Rational) :
    (density cell).eval (Point.environment point) =
      (affineNumerator cell).eval (Point.environment point) ^ 2 /
        (coordinateDenominator cell).eval (Point.environment point) ^ 4 := by
  have numerator : (affineSquare cell).eval (Point.environment point) =
      (affineNumerator cell).eval (Point.environment point) ^ 2 := by
    rewrite [affineSquare_original, Sparse.eval_mul]
    ring1
  have denominator : (denominatorFourth cell).eval (Point.environment point) =
      (coordinateDenominator cell).eval (Point.environment point) ^ 4 := by
    have actual := (scalar_raw cell point).2.2.1
    rewrite [gaussian_original] at actual
    exact actual
  rewrite [density_original]
  change (affineSquare cell).eval (Point.environment point) /
    (denominatorFourth cell).eval (Point.environment point) = _
  rewrite [numerator, denominator]
  rfl

/-- The same exact source density is strictly positive throughout the original box. -/
theorem density_positive (cell : Fin 2) (point : Point Rational)
    (inside : box.Contains ⟨point.x, point.y⟩) : 0 < (density cell).eval (Point.environment point) := by
  have floors := scalar_floors cell point inside
  rewrite [density_value]
  exact Field.div_pos_direct
    (Arithmetic.pow_pos_direct ((by decide : (0 : Rational) < 1).trans_le floors.2) 2)
    (Arithmetic.pow_pos_direct ((by decide : (0 : Rational) < 1).trans_le floors.1) 4)

/-- The exact density square is the actual original source metric determinant at the same admitted point. -/
theorem density_square (cell : Fin 2) (point : Point Rational)
    (admitted : (pulled cell).source.Admitted point)
    (values : Curvature.Values (sourceConnection cell) point admitted)
    (inside : box.Contains ⟨point.x, point.y⟩) :
    (density cell).eval (Point.environment point) ^ 2 = values.data.form.determinant := by
  rewrite [density_value, ← (readings cell point admitted values inside).1]
  change (_ / _) ^ 2 = (determinant cell).numerator.eval _ / (determinant cell).denominator.eval _
  rewrite [(scalar_raw cell point).1, (scalar_raw cell point).2.1]
  simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_pow_direct]
  ring1

/-- The exact Gaussian and density views multiply to the reciprocal square of the same affine numerator. -/
private theorem density_gaussian (cell : Fin 2) (point : Point Rational)
    (inside : box.Contains ⟨point.x, point.y⟩) :
    (gaussian cell).eval (Point.environment point) * (density cell).eval (Point.environment point) =
      1 / (affineNumerator cell).eval (Point.environment point) ^ 2 := by
  let denominator := (coordinateDenominator cell).eval (Point.environment point)
  let numerator := (affineNumerator cell).eval (Point.environment point)
  have floors := scalar_floors cell point inside
  have denominatorPositive : 0 < denominator := (by decide : (0 : Rational) < 1).trans_le floors.1
  have numeratorPositive : 0 < numerator := (by decide : (0 : Rational) < 1).trans_le floors.2
  have denominatorCancel := Fraction.Field.mul_inv_cancel (denominator ^ 4)
    (Arithmetic.pow_pos_direct denominatorPositive 4).ne'
  have numeratorCancel := Fraction.Field.mul_inv_cancel (numerator ^ 2)
    (Arithmetic.pow_pos_direct numeratorPositive 2).ne'
  change (gaussian cell).numerator.eval _ / (gaussian cell).denominator.eval _ * _ = _
  rewrite [(scalar_raw cell point).2.2.1, (scalar_raw cell point).2.2.2, density_value]
  change (denominator ^ 4 / numerator ^ 4) * (numerator ^ 2 / denominator ^ 4) = 1 / numerator ^ 2
  rewrite [show numerator ^ 4 = numerator ^ 2 * numerator ^ 2 by ring1]
  simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  calc
    _ = (denominator ^ 4 * (denominator ^ 4)⁻¹) *
        (numerator ^ 2 * (numerator ^ 2)⁻¹) * (numerator ^ 2)⁻¹ := by ring1
    _ = _ := by rewrite [denominatorCancel, numeratorCancel]; ring1

/-- The target curvature and signed Jacobian give the exact negative reciprocal-square source integrand. -/
private theorem integrand_scalar (cell : Fin 2) (point : Point Rational)
    (inside : box.Contains ⟨point.x, point.y⟩) :
    curvatureIntegrand cell ⟨point.x, point.y⟩ =
      -(1 / (affineNumerator cell).eval (Point.environment point) ^ 2) := by
  let denominator := (coordinateDenominator cell).eval (Point.environment point)
  let numerator := (affineNumerator cell).eval (Point.environment point)
  let imageFactor := 1 + ((maps.get cell).eval point).x
  have factorEq : imageFactor * denominator = numerator := (affine_numerator_value cell point inside).symm
  have squared : imageFactor ^ 2 * denominator ^ 2 = numerator ^ 2 := by
    calc
      _ = (imageFactor * denominator) ^ 2 := by ring1
      _ = _ := congrArg (fun value : Rational => value ^ 2) factorEq
  have inverse := (Fraction.Field.inv_mul_direct (imageFactor ^ 2) (denominator ^ 2)).symm.trans
    (congrArg (fun value : Rational => value⁻¹) squared)
  have denominatorEq : 1 + point.x = denominator :=
    (map_denominator_value cell point).symm.trans
      (congrArg (fun input => input.eval (Point.environment point)) (coordinateDenominator_original cell).symm)
  have original := (curvature_integrand_value cell ⟨point.x, point.y⟩ inside).trans
    (congrArg (fun factor : Rational => -(1 / imageFactor ^ 2) * factor)
      ((map_determinant cell point inside).trans (congrArg (fun value : Rational => 1 / value ^ 2) denominatorEq)))
  exact original.trans (by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = -((imageFactor ^ 2)⁻¹ * (denominator ^ 2)⁻¹) := by ring1
      _ = _ := by rewrite [inverse]; ring1)

/-- The original integrand is the negative actual source Gaussian times its exact positive density. -/
theorem physical_integrand (cell : Fin 2) (point : Point Rational)
    (admitted : (pulled cell).source.Admitted point)
    (values : Curvature.Values (sourceConnection cell) point admitted)
    (inside : box.Contains ⟨point.x, point.y⟩) :
    curvatureIntegrand cell ⟨point.x, point.y⟩ +
      values.curvature.gaussian * (density cell).eval (Point.environment point) = 0 := by
  rewrite [integrand_scalar cell point inside, ← (readings cell point admitted values inside).2,
    density_gaussian cell point inside]
  ring1

/-- The same source determinant numerator owns its finite whole-box Horner bound. -/
def determinantNumeratorRows := deferred fun cell =>
  Sparse.Bounds.bounds (determinant cell).numerator box.coordinateSqBound

/-- Read the saved original determinantNumerator bound at its actual cell index. -/
@[expose] def determinantNumerator (cell : Fin 2) := force determinantNumeratorRows cell

/-- The saved determinantNumerator is the actual original whole-box Horner construction. -/
private theorem determinantNumerator_original (cell : Fin 2) :
    determinantNumerator cell = Sparse.Bounds.bounds (determinant cell).numerator box.coordinateSqBound :=
  force_deferred (fun cell => Sparse.Bounds.bounds (determinant cell).numerator box.coordinateSqBound) cell

/-- The same source determinant denominator owns its finite whole-box Horner bound. -/
def determinantDenominatorRows := deferred fun cell =>
  Sparse.Bounds.bounds (determinant cell).denominator box.coordinateSqBound

/-- Read the saved original determinantDenominator bound at its actual cell index. -/
@[expose] def determinantDenominator (cell : Fin 2) := force determinantDenominatorRows cell

/-- The saved determinantDenominator is the actual original whole-box Horner construction. -/
private theorem determinantDenominator_original (cell : Fin 2) :
    determinantDenominator cell = Sparse.Bounds.bounds (determinant cell).denominator box.coordinateSqBound :=
  force_deferred (fun cell => Sparse.Bounds.bounds (determinant cell).denominator box.coordinateSqBound) cell

/-- The same source Gaussian numerator owns its finite whole-box Horner bound. -/
def gaussianNumeratorRows := deferred fun cell =>
  Sparse.Bounds.bounds (gaussian cell).numerator box.coordinateSqBound

/-- Read the saved original gaussianNumerator bound at its actual cell index. -/
@[expose] def gaussianNumerator (cell : Fin 2) := force gaussianNumeratorRows cell

/-- The saved gaussianNumerator is the actual original whole-box Horner construction. -/
private theorem gaussianNumerator_original (cell : Fin 2) :
    gaussianNumerator cell = Sparse.Bounds.bounds (gaussian cell).numerator box.coordinateSqBound :=
  force_deferred (fun cell => Sparse.Bounds.bounds (gaussian cell).numerator box.coordinateSqBound) cell

/-- The same source Gaussian denominator owns its finite whole-box Horner bound. -/
def gaussianDenominatorRows := deferred fun cell =>
  Sparse.Bounds.bounds (gaussian cell).denominator box.coordinateSqBound

/-- Read the saved original gaussianDenominator bound at its actual cell index. -/
@[expose] def gaussianDenominator (cell : Fin 2) := force gaussianDenominatorRows cell

/-- The saved gaussianDenominator is the actual original whole-box Horner construction. -/
private theorem gaussianDenominator_original (cell : Fin 2) :
    gaussianDenominator cell = Sparse.Bounds.bounds (gaussian cell).denominator box.coordinateSqBound :=
  force_deferred (fun cell => Sparse.Bounds.bounds (gaussian cell).denominator box.coordinateSqBound) cell

/-- The actual determinant bound computes the original sample's finite bracket allowance. -/
@[expose] def allowance (cell : Fin 2) := Area.Bank.On.rationalAllowance (determinantNumerator cell) 1

/-- The original determinant, Gaussian and floor bounds compute the physical variation factor. -/
@[expose] def factor (cell : Fin 2) := Area.Bank.On.rationalFactor box (determinantNumerator cell)
  (determinantDenominator cell) (gaussianNumerator cell) (gaussianDenominator cell) 1 1 (1 / 4)

/-- The actual metric, curvature and denominator readbacks derive local physical-bank bounds. -/
theorem local_bounds (cell : Fin 2) : 0 ≤ factor cell ∧
    Area.Bank.On.LocalBounds (expressions := sourceConnection cell) box (allowance cell) (factor cell) :=
  Area.Bank.On.localBounds box (determinant cell) (gaussian cell) (determinantNumerator cell)
    (determinantDenominator cell) (gaussianNumerator cell) (gaussianDenominator cell)
    (determinantNumerator_original cell) (determinantDenominator_original cell)
    (gaussianNumerator_original cell) (gaussianDenominator_original cell)
    1 1 (1 / 4) (by decide) (by decide) (by decide) (readings cell) (denominator_floors cell) (by
      intro point admitted values inside
      exact (source_metric_floor cell point inside).trans_eq
        (congrArg (fun form => form.determinant) values.data.form_eq).symm)

/-- The actual determinant Horner bound gives a nonnegative bracket allowance. -/
theorem allowance_nonnegative (cell : Fin 2) : 0 ≤ allowance cell := by
  apply Area.Bank.On.rationalAllowance_nonnegative (determinantNumerator cell) 1
  · rewrite [determinantNumerator_original]
    exact (Sparse.Bounds.nonnegative (determinant cell).numerator box.coordinateSqBound
      box.coordinateSqBound_nonneg).1
  · decide

/-- The common source-box lower corner is retained as the actual physical sample point. -/
@[expose] def rootPoint : Point Rational := ⟨box.xLower, box.yLower⟩

/-- The actual lower corner belongs to the original source box. -/
theorem root_inside : box.Contains ⟨rootPoint.x, rootPoint.y⟩ :=
  ⟨le_rfl, box.x_valid, le_rfl, box.y_valid⟩

/-- Retain each actual numeric pullback curvature chain at the original lower corner. -/
def rootValueRows := deferred fun cell => Curvature.Values.ofExpressions (sourceConnection cell)
  rootPoint (source_admitted cell rootPoint root_inside)

/-- Read the saved original numeric pullback curvature chain. -/
@[expose] def rootValues (cell : Fin 2) := force rootValueRows cell

/-- Retain the genuine finite bracket at each original determinant index. -/
def rootBracketRows := deferred fun cell =>
  SquareRootBracket.KernelApproximation.sqrtBracket
    (Area.target (rootValues cell)) 0

/-- Read the saved finite bracket for the same numeric determinant. -/
@[expose] def rootBracket (cell : Fin 2) := force rootBracketRows cell

/-- Retain each actual source sample and its original numeric chain once. -/
def rootSampleRows := deferred fun cell =>
  Area.Sample.ofValues box rootPoint ⟨rfl, rfl⟩ (source_admitted cell rootPoint root_inside)
    (rootValues cell) 0 (rootBracket cell)

/-- Each physical sample adopts its original pullback values and finite determinant bracket. -/
@[expose] def rootSample (cell : Fin 2) : Area.Sample (sourceConnection cell) := force rootSampleRows cell

/-- The saved original sample uses the same indexed metric values and bracket. -/
private theorem rootSample_original (cell : Fin 2) : rootSample cell =
    Area.Sample.ofValues box rootPoint ⟨rfl, rfl⟩ (source_admitted cell rootPoint root_inside)
      (rootValues cell) 0 (rootBracket cell) :=
  force_deferred (fun cell => Area.Sample.ofValues box rootPoint ⟨rfl, rfl⟩
    (source_admitted cell rootPoint root_inside) (rootValues cell) 0 (rootBracket cell)) cell

/-- The retained original sample owns the actual source box. -/
private theorem root_box (cell : Fin 2) : (rootSample cell).box = box := by
  rewrite [rootSample_original]
  rfl

/-- The retained original sample belongs to the same source-box refinement. -/
private theorem root_refines (cell : Fin 2) : (rootSample cell).box.Refines box := by
  rewrite [root_box]
  exact refines_refl box

/-- The original nondegenerate source box makes each retained sample span positive. -/
theorem root_positive (cell : Fin 2) : 0 < (rootSample cell).span := by
  rewrite [rootSample_original, Area.Sample.span_original]
  exact box_span_positive

/-- Prepare the existing original area program at the supplied positive finite request. -/
@[expose] def prepared (cell : Fin 2) (request : CertifiedProgram.Request) :=
  CertifiedProgram.Program.prepare (areaPrograms.get cell) request

/-- The actual prepared original source sample is its own selected polynomial curl moment. -/
theorem prepared_sample (cell : Fin 2) (request : CertifiedProgram.Request) :
    (prepared cell request).cache.sample =
      (⟨Sparse.rectangleIntegral box
        (Sparse.sub (Sparse.derivative 0 (vertical cell (prepared cell request).index))
          (Sparse.derivative 1 (horizontal cell (prepared cell request).index))), 0⟩ : Canonical) :=
  (curvature_integrates cell).prepared_sample_moment (prepared cell request)

/-- Each original cell has a one-box physical bank holding its own pullback sample.

The variation factor and bracket allowance come from the retained source
metric and Gaussian bounds. The original lower-corner metric chain stays
fixed when the constructor pays a missing bracket stage.
-/
def physicalRows := deferred fun cell =>
  Area.Bank.On.ofSample (factor := factor cell) (nonnegative := (local_bounds cell).1)
    box (allowance cell) (allowance_nonnegative cell) (rootSample cell) (root_positive cell) (root_refines cell)

/-- Read the same saved original one-box physical bank at its cell index. -/
@[expose] def physical (cell : Fin 2) := force physicalRows cell

/-- The saved bank is constructed from the original source sample and its actual finite bounds. -/
private theorem physical_original (cell : Fin 2) : physical cell =
    Area.Bank.On.ofSample (factor := factor cell) (nonnegative := (local_bounds cell).1)
      box (allowance cell) (allowance_nonnegative cell) (rootSample cell) (root_positive cell) (root_refines cell) :=
  force_deferred (fun cell => Area.Bank.On.ofSample (factor := factor cell) (nonnegative := (local_bounds cell).1)
    box (allowance cell) (allowance_nonnegative cell) (rootSample cell) (root_positive cell) (root_refines cell)) cell

/-- The initial bank retains the original source box, independently for each cell. -/
theorem physical_boxes (cell : Fin 2) :
    (physical cell).bank.samples.map Area.Sample.box = [box] := by
  rewrite [physical_original]
  have actual := Area.Bank.On.ofSample_boxes (factor := factor cell) (nonnegative := (local_bounds cell).1)
    box (allowance cell) (allowance_nonnegative cell) (rootSample cell) (root_positive cell) (root_refines cell)
  rewrite [root_box] at actual
  exact actual

/-- The original source bank has the uniform span of its retained initial sample. -/
theorem physical_uniform (cell : Fin 2) :
    ∀ sample ∈ (physical cell).bank.samples, sample.span = (rootSample cell).span := by
  rewrite [physical_original]
  exact Area.Bank.On.ofSample_span box (allowance cell) (allowance_nonnegative cell)
    (rootSample cell) (root_positive cell) (root_refines cell)

/-- The original finite source variation factor is strictly positive. -/
theorem factor_positive (cell : Fin 2) : 0 < factor cell :=
  (by decide : (0 : Rational) < 2).trans_le
    (Area.Bank.On.rationalFactor_lower box (determinant cell) (gaussian cell)
      (determinantNumerator cell) (determinantDenominator cell) (gaussianNumerator cell)
      (gaussianDenominator cell) (determinantNumerator_original cell) (gaussianNumerator_original cell)
      (gaussianDenominator_original cell) 1 1 (1 / 4) (by decide) (by decide))

/-- The original source bank's whole physical width is strictly positive. -/
theorem physical_width_positive (cell : Fin 2) : 0 < (physical cell).bank.bound.width := by
  rewrite [physical_original, Area.Bank.On.ofSample_width]
  have weight : 0 < (rootSample cell).weight := by
    rewrite [(rootSample cell).weight_original, root_box]
    have roots := imageBox_map_endpoints 0
    have coordinates := imageBox_coordinates
    have distinct : box.xLower ≠ box.xUpper := by
      intro equal
      have mapped := congrArg (mapAbscissa 0) equal
      have same := roots.1.trans (mapped.trans roots.2.1.symm)
      rewrite [coordinates.1, coordinates.2.1] at same
      exact (by decide : (0 : Rational) ≠ 1 / 2) same
    have horizontal : box.xLower < box.xUpper := lt_of_le_of_ne box.x_valid distinct
    have vertical : box.yLower < box.yUpper := by
      have actual : (imageBox 0).yLower < (imageBox 0).yUpper := by
        rewrite [coordinates.2.2.1, coordinates.2.2.2.1]
        decide
      rewrite [roots.2.2.1, roots.2.2.2] at actual
      exact actual
    exact Content.boxContent_pos_of_proper ⟨horizontal, vertical⟩
  exact Arithmetic.mul_pos_direct weight (Arithmetic.mul_pos_direct (by decide)
    (Arithmetic.mul_pos_direct (factor_positive cell) (root_positive cell)))

/-- The retained source sample's positive span selects an actual finite program request. -/
@[expose] def sourceRequest (cell : Fin 2) : CertifiedProgram.Request :=
  ⟨1, ((rootSample cell).span / 4) ^ 2,
    Arithmetic.pow_pos_direct (Field.div_pos_direct (root_positive cell) (by decide)) 2⟩

/-- The original physical-span request begins after the program's saved initial stage. -/
private theorem sourceRequest_later (cell : Fin 2) : 0 < (sourceRequest cell).current := by
  change 0 < 1
  decide

/-- Retain each selected original table together with the preparation built from that same table. -/
def sourceSelectionRows := deferred fun cell =>
  selectedSource cell (sourceRequest cell) (sourceRequest_later cell)

/-- Read the actual selected original table and preparation without invoking either producer again. -/
@[expose]
def sourceSelection (cell : Fin 2) : SelectedSource cell (sourceRequest cell) := force sourceSelectionRows cell

/-- Read the original indexed area program's saved physical-span preparation. -/
@[expose] def sourcePrepared (cell : Fin 2) := (sourceSelection cell).2.2.val

/-- Read the same original two-component table used by that saved program preparation. -/
@[expose] def sourceTable (cell : Fin 2) : VectorData (Sparse Rational 2) 2 := (sourceSelection cell).2.1.val

/-- The same table is the actual original family at the prepared program's retained stage. -/
theorem sourceTable_original (cell : Fin 2) :
    sourceTable cell = tables cell (sourcePrepared cell).index :=
  (sourceSelection cell).2.1.property.trans
    (congrArg (tables cell) (sourceSelection cell).2.2.property.symm)

/-- The selected original curl-model residual is paid by every sample in the same initial bank. -/
theorem model_payment (cell : Fin 2) (sample : Area.Sample (sourceConnection cell))
    (member : sample ∈ (physical cell).bank.samples) :
    quarterRadius (Family.reciprocalCurlScale data)
      (sourcePrepared cell).index ≤ (sample.span / 4) ^ 2 := by
  have originalMember := member
  rewrite [physical_original] at originalMember
  have span := Area.Bank.On.ofSample_span (factor := factor cell) (nonnegative := (local_bounds cell).1)
    box (allowance cell) (allowance_nonnegative cell) (rootSample cell) (root_positive cell)
    (root_refines cell) sample originalMember
  have paid := quarterRadius_scale_mono (curvature_integrates cell).scale_le (sourcePrepared cell).index
  rewrite [← (sourcePrepared cell).radiusSq_eq] at paid
  have accurate := (sourcePrepared cell).radiusSq_accurate
  change (sourcePrepared cell).radiusSq < ((rootSample cell).span / 4) ^ 2 at accurate
  rewrite [span]
  exact (paid.trans_lt accurate).le

/-- Read the same physical Gaussian and exact positive density at a point of an original source cell. -/
@[expose] def physicalReading (cell : Fin 2) (_sample : Area.Sample (sourceConnection cell)) (point : Point Rational) :
    Rational := (gaussian cell).eval (Point.environment point) * (density cell).eval (Point.environment point)

/-- Actual source transport and the original bank's finite bracket pay both physical moment errors. -/
theorem physical_payment (cell : Fin 2) (sample : Area.Sample (sourceConnection cell))
    (member : sample ∈ (physical cell).bank.samples) (point : Point Rational)
    (inside : sample.box.Contains ⟨point.x, point.y⟩) :
    (curvatureIntegrand cell ⟨point.x, point.y⟩ + physicalReading cell sample point) ^ 2 ≤
        (sample.span / 4) ^ 2 ∧
      (sample.signed - physicalReading cell sample point) ^ 2 ≤
        (factor cell / 2 - 1) * sample.span ^ 2 := by
  have within := ((physical cell).conditions sample member).1.contains inside
  let admitted := source_admitted cell point within
  let values := Curvature.Values.ofExpressions (sourceConnection cell) point admitted
  have read : physicalReading cell sample point =
      values.curvature.gaussian * (density cell).eval (Point.environment point) := by
    change (gaussian cell).eval (Point.environment point) * _ = _
    rewrite [(readings cell point admitted values within).2]
    rfl
  have exactDensity := density_square cell point admitted values within
  have residual : (density cell).eval (Point.environment point) ^ 2 - values.data.form.determinant ≤
      sample.span := by
    rewrite [exactDensity]
    exact (show values.data.form.determinant - values.data.form.determinant = 0 by ring1).trans_le
      sample.span_nonnegative
  have paid := Area.Bank.On.density_reading_sq_le_of_rational box (determinant cell) (gaussian cell)
    (determinantNumerator cell) (determinantDenominator cell) (gaussianNumerator cell)
    (gaussianDenominator cell) (determinantNumerator_original cell) (determinantDenominator_original cell)
    (gaussianNumerator_original cell) (gaussianDenominator_original cell)
    1 1 (1 / 4) (by decide) (by decide) (by decide) (readings cell) (denominator_floors cell) (by
      intro target evidence actual targetInside
      exact (source_metric_floor cell target targetInside).trans_eq
        (congrArg (fun form => form.determinant) actual.data.form_eq).symm)
    (physical cell) sample member point admitted values inside ((density cell).eval (Point.environment point))
    (density_positive cell point within) exactDensity.symm.le residual
  constructor
  · rewrite [read, physical_integrand cell point admitted values within]
    exact Arithmetic.sq_nonneg_direct (sample.span / 4)
  · rewrite [read]
    exact (show (sample.signed - values.curvature.gaussian * (density cell).eval (Point.environment point)) ^ 2 =
      (values.curvature.gaussian * (density cell).eval (Point.environment point) - sample.signed) ^ 2 by ring1).trans_le
        paid

/-- Retain the selected curl of each original cell's two coefficient families once. -/
def sourcePolynomialRows := deferred fun cell =>
  let table := sourceTable cell
  Sparse.sub (Sparse.derivative 0 (table.get 1)) (Sparse.derivative 1 (table.get 0))

/-- The selected original source polynomial is the retained curl of its two coefficient families. -/
@[expose] def sourcePolynomial (cell : Fin 2) : Sparse Rational 2 := force sourcePolynomialRows cell

/-- The same saved polynomial reads the original two coefficient families at the selected index. -/
private theorem sourcePolynomial_original (cell : Fin 2) : sourcePolynomial cell =
    Sparse.sub (Sparse.derivative 0 (vertical cell (sourcePrepared cell).index))
      (Sparse.derivative 1 (horizontal cell (sourcePrepared cell).index)) := by
  have original := force_deferred (fun cell =>
    let table := sourceTable cell
    Sparse.sub (Sparse.derivative 0 (table.get 1)) (Sparse.derivative 1 (table.get 0))) cell
  change sourcePolynomial cell = _ at original
  rewrite [original, sourceTable_original]
  dsimp only
  rewrite [vertical_table, horizontal_table]
  rfl

/-- The three actual finite payments certify the selected original polynomial on the same physical bank. -/
theorem moment_residuals (cell : Fin 2) :
    Area.Bank.MomentResiduals (physical cell).bank (sourcePolynomial cell) := by
  rewrite [sourcePolynomial_original]
  exact Area.Bank.On.momentResiduals_of_integrates (physical cell) (boundaries cell) (curvatureIntegrand cell)
    (Family.reciprocalCurlScale data) (areaPrograms.get cell) (curvature_integrates cell)
    (sourcePrepared cell).index (model_payment cell) (physicalReading cell) (physical_payment cell)

/-- Retain the ordered selected polynomial moments of each original physical bank. -/
def momentRows := deferred fun cell => Area.Bank.Moments.build (physical cell).bank (sourcePolynomial cell)

/-- The actual original physical samples read their saved ordered selected polynomial moments. -/
@[expose] def moments (cell : Fin 2) := force momentRows cell

/-- The selected original program cache contains the same retained physical bank's whole polynomial moment. -/
theorem prepared_sample_moments (cell : Fin 2) :
    (sourcePrepared cell).cache.sample = (⟨(moments cell).whole, 0⟩ : Canonical) := by
  let retained : Area.Bank.On.Reachable (source_admitted cell) (local_bounds cell).2 (physical cell) :=
    ⟨physical cell, ⟨0, rfl⟩⟩
  exact Area.Bank.On.Reachable.prepared_sample_moment (source_admitted cell) (local_bounds cell).2
    (physical cell) (physical_boxes cell) retained (curvature_integrates cell) (sourcePrepared cell)
    (sourcePolynomial cell) (sourcePolynomial_original cell) (moments cell)

/-- The actual original output ball is quantitatively compared with the same source bank's signed whole.

The source request, prepared program cache, polynomial moments, physical
sample readings and output ball are the retained original objects. This is a
finite same-box observation bound; no mapped-area or Stokes equality is used.
-/
theorem output_signed_error (cell : Fin 2) (state : (areaOutputs.get cell).name.process.State)
    (ball : Enclosure.Ball) (ball_eq : ball = (areaOutputs.get cell).name.process.ball state) :
    Norm.Basic.normSq (ball.center - ⟨-(physical cell).bank.signed, 0⟩) ≤
      8 * ((sourcePrepared cell).radiusSq + ball.radiusSq) + 2 * (physical cell).bank.bound.width ^ 2 :=
  (moments cell).output_signed_error_sq_le (moment_residuals cell) (sourcePrepared cell)
    (prepared_sample_moments cell) (areaOutputs.get cell) (area_output_original cell) state ball ball_eq

/-- Retain each ball at the actual original area-output state. -/
def outputObservationRows := deferred fun cell =>
  (areaOutputs.get cell).name.process.ball (areaOutputs.get cell).name.state

/-- Read the saved ball at the actual retained original area-output state. -/
@[expose] def outputObservation (cell : Fin 2) : Enclosure.Ball := force outputObservationRows cell

/-- The saved ball is the actual original output's observation. -/
private theorem outputObservation_original (cell : Fin 2) : outputObservation cell =
    (areaOutputs.get cell).name.process.ball (areaOutputs.get cell).name.state :=
  force_deferred (fun cell => (areaOutputs.get cell).name.process.ball (areaOutputs.get cell).name.state) cell

/-- The saved original output observation satisfies the same-bank signed-whole error bound. -/
theorem output_observation_signed_error (cell : Fin 2) :
    Norm.Basic.normSq ((outputObservation cell).center - ⟨-(physical cell).bank.signed, 0⟩) ≤
      8 * ((sourcePrepared cell).radiusSq + (outputObservation cell).radiusSq) +
        2 * (physical cell).bank.bound.width ^ 2 :=
  output_signed_error cell (areaOutputs.get cell).name.state (outputObservation cell)
    (outputObservation_original cell)

namespace Refined

open Purelib.Approximation.Rational.Request.Common

/-- A physical state retains its finite construction from the original one-box source bank. -/
@[expose] def State (cell : Fin 2) :=
  Area.Bank.On.Reachable (source_admitted cell) (local_bounds cell).2 (physical cell)

/-- The initial state is the original source bank itself. -/
@[expose] def initial (cell : Fin 2) : State cell := ⟨physical cell, 0, rfl⟩

/-- An actual finite source-bank request begins at the supplied reachable state. -/
@[expose] def request (cell : Fin 2) (saved : State cell) (width : Rational) (positive : 0 < width) :=
  Area.Bank.On.Request.build (source_admitted cell) (local_bounds cell).2 (physical cell) saved width positive

/-- The source determinant bound makes the common bracket allowance positive. -/
theorem allowance_positive (cell : Fin 2) : 0 < allowance cell := by
  apply Area.Bank.On.rationalAllowance_positive (determinantNumerator cell) 1
  · rewrite [determinantNumerator_original]
    exact (Sparse.Bounds.nonnegative (determinant cell).numerator box.coordinateSqBound
      box.coordinateSqBound_nonneg).1
  · decide

/-- The source request simultaneously pays the returned sample spans and an independent accuracy target. -/
@[expose] def programRequest (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy) :
    CertifiedProgram.Request :=
  ⟨1, commonTarget saved.val.momentTarget accuracy,
    commonTarget_pos (saved.val.momentTarget_positive (allowance_positive cell)) positive⟩

/-- Select the original source table and area preparation together at the same actual index. -/
@[expose] def selection (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy) :=
  selectedSource cell (programRequest cell saved accuracy positive) (by
    change 0 < 1
    decide)

/-- The selected original area preparation for this reachable bank. -/
@[expose] def preparation (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy) :=
  (selection cell saved accuracy positive).2.2.val

/-- The same selected source table used by the retained preparation. -/
@[expose] def table (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy) :=
  (selection cell saved accuracy positive).2.1.val

/-- The selected table is the original coefficient family at the prepared stage. -/
theorem table_original (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy) :
    table cell saved accuracy positive = tables cell (preparation cell saved accuracy positive).index :=
  (selection cell saved accuracy positive).2.1.property.trans
    (congrArg (tables cell) (selection cell saved accuracy positive).2.2.property.symm)

/-- The prepared source error is below the independently supplied accuracy target. -/
theorem preparation_accurate (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy) :
    (preparation cell saved accuracy positive).radiusSq < accuracy :=
  (preparation cell saved accuracy positive).radiusSq_accurate.trans
    (commonTarget_lt_right (saved.val.momentTarget_positive (allowance_positive cell)) positive)

/-- The selected actual source model pays every sample span in the same reachable bank. -/
theorem model_payment (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy)
    (sample : Area.Sample (sourceConnection cell)) (member : sample ∈ saved.val.bank.samples) :
    quarterRadius (Family.reciprocalCurlScale data) (preparation cell saved accuracy positive).index ≤
      (sample.span / 4) ^ 2 := by
  have scaled := quarterRadius_scale_mono (curvature_integrates cell).scale_le
    (preparation cell saved accuracy positive).index
  rewrite [← (preparation cell saved accuracy positive).radiusSq_eq] at scaled
  have accurate := (preparation cell saved accuracy positive).radiusSq_accurate
  have common := commonTarget_lt_left (saved.val.momentTarget_positive (allowance_positive cell)) positive
  exact (scaled.trans_lt (accurate.trans (common.trans (saved.val.momentTarget_paid
    (allowance_positive cell) sample member).1))).le

/-- The original physical density pays both moment errors on any reachable source bank. -/
theorem physical_payment (cell : Fin 2) (saved : State cell) (sample : Area.Sample (sourceConnection cell))
    (member : sample ∈ saved.val.bank.samples) (point : Point Rational)
    (inside : sample.box.Contains ⟨point.x, point.y⟩) :
    (curvatureIntegrand cell ⟨point.x, point.y⟩ + physicalReading cell sample point) ^ 2 ≤
        (sample.span / 4) ^ 2 ∧
      (sample.signed - physicalReading cell sample point) ^ 2 ≤
        (factor cell / 2 - 1) * sample.span ^ 2 := by
  have within := (saved.val.conditions sample member).1.contains inside
  let admitted := source_admitted cell point within
  let values := Curvature.Values.ofExpressions (sourceConnection cell) point admitted
  have read : physicalReading cell sample point =
      values.curvature.gaussian * (density cell).eval (Point.environment point) := by
    change (gaussian cell).eval (Point.environment point) * _ = _
    rewrite [(readings cell point admitted values within).2]
    rfl
  have exactDensity := density_square cell point admitted values within
  have residual : (density cell).eval (Point.environment point) ^ 2 - values.data.form.determinant ≤
      sample.span := by
    rewrite [exactDensity]
    exact (show values.data.form.determinant - values.data.form.determinant = 0 by ring1).trans_le
      sample.span_nonnegative
  have paid := Area.Bank.On.density_reading_sq_le_of_rational box (determinant cell) (gaussian cell)
    (determinantNumerator cell) (determinantDenominator cell) (gaussianNumerator cell)
    (gaussianDenominator cell) (determinantNumerator_original cell) (determinantDenominator_original cell)
    (gaussianNumerator_original cell) (gaussianDenominator_original cell)
    1 1 (1 / 4) (by decide) (by decide) (by decide) (readings cell) (denominator_floors cell) (by
      intro target evidence actual targetInside
      exact (source_metric_floor cell target targetInside).trans_eq
        (congrArg (fun form => form.determinant) actual.data.form_eq).symm)
    saved.val sample member point admitted values inside ((density cell).eval (Point.environment point))
    (density_positive cell point within) exactDensity.symm.le residual
  constructor
  · rewrite [read, physical_integrand cell point admitted values within]
    exact Arithmetic.sq_nonneg_direct (sample.span / 4)
  · rewrite [read]
    exact (show (sample.signed - values.curvature.gaussian * (density cell).eval (Point.environment point)) ^ 2 =
      (values.curvature.gaussian * (density cell).eval (Point.environment point) - sample.signed) ^ 2 by ring1).trans_le
        paid

/-- The selected table's actual curl, retained for the same source preparation. -/
@[expose] def polynomial (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy) :=
  let coefficients := table cell saved accuracy positive
  Sparse.sub (Sparse.derivative 0 (coefficients.get 1)) (Sparse.derivative 1 (coefficients.get 0))

/-- The retained curl is the original family curl at the actual prepared index. -/
theorem polynomial_original (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy) :
    polynomial cell saved accuracy positive =
      Sparse.sub (Sparse.derivative 0 (vertical cell (preparation cell saved accuracy positive).index))
        (Sparse.derivative 1 (horizontal cell (preparation cell saved accuracy positive).index)) := by
  unfold polynomial
  rewrite [table_original]
  dsimp only
  rewrite [vertical_table, horizontal_table]
  rfl

/-- The actual source model and physical density certify the same bank's moment residuals. -/
theorem moment_residuals (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy) :
    Area.Bank.MomentResiduals saved.val.bank (polynomial cell saved accuracy positive) := by
  rewrite [polynomial_original]
  exact Area.Bank.On.momentResiduals_of_integrates saved.val (boundaries cell) (curvatureIntegrand cell)
    (Family.reciprocalCurlScale data) (areaPrograms.get cell) (curvature_integrates cell)
    (preparation cell saved accuracy positive).index (model_payment cell saved accuracy positive)
    (physicalReading cell) (physical_payment cell saved)

/-- Save the ordered moments of the selected curl on the original reachable bank. -/
@[expose] def moments (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy) :=
  Area.Bank.Moments.build saved.val.bank (polynomial cell saved accuracy positive)

/-- The selected area-program sample is the saved whole moment on this same reachable bank. -/
theorem prepared_sample_moments (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy) :
    (preparation cell saved accuracy positive).cache.sample =
      (⟨(moments cell saved accuracy positive).whole, 0⟩ : Canonical) :=
  Area.Bank.On.Reachable.prepared_sample_moment (source_admitted cell) (local_bounds cell).2
    (physical cell) (physical_boxes cell) saved (curvature_integrates cell)
    (preparation cell saved accuracy positive) (polynomial cell saved accuracy positive)
    (polynomial_original cell saved accuracy positive) (moments cell saved accuracy positive)

/-- Refine the actual original output state by its own independent positive request. -/
@[expose] def outputState (cell : Fin 2) (accuracy : Rational) (positive : 0 < accuracy) :=
  (areaOutputs.get cell).name.process.refine (areaOutputs.get cell).name.state accuracy positive

/-- Save the ball at that actual independently requested output state. -/
@[expose] def outputBall (cell : Fin 2) (accuracy : Rational) (positive : 0 < accuracy) : Enclosure.Ball :=
  (areaOutputs.get cell).name.process.ball (outputState cell accuracy positive)

/-- The saved output ball pays its own request. -/
theorem outputBall_accurate (cell : Fin 2) (accuracy : Rational) (positive : 0 < accuracy) :
    (outputBall cell accuracy positive).radiusSq < accuracy :=
  (areaOutputs.get cell).name.process.accurate (areaOutputs.get cell).name.state accuracy positive

/-- The same saved ball bounds the negative signed total of the supplied reachable source bank.

The actual model and physical residuals and the retained whole moment pay the
comparison. The bank width, source preparation and independent output ball
remain the actual finite values produced by their respective requests.
-/
theorem output_signed_error (cell : Fin 2) (saved : State cell)
    (sourceAccuracy outputAccuracy : Rational) (sourcePositive : 0 < sourceAccuracy)
    (outputPositive : 0 < outputAccuracy) :
    Norm.Basic.normSq ((outputBall cell outputAccuracy outputPositive).center - ⟨-saved.val.bank.signed, 0⟩) ≤
      8 * ((preparation cell saved sourceAccuracy sourcePositive).radiusSq +
        (outputBall cell outputAccuracy outputPositive).radiusSq) + 2 * saved.val.bank.bound.width ^ 2 :=
  (moments cell saved sourceAccuracy sourcePositive).output_signed_error_sq_le
    (moment_residuals cell saved sourceAccuracy sourcePositive) (preparation cell saved sourceAccuracy sourcePositive)
    (prepared_sample_moments cell saved sourceAccuracy sourcePositive) (areaOutputs.get cell)
    (area_output_original cell) (outputState cell outputAccuracy outputPositive)
    (outputBall cell outputAccuracy outputPositive) rfl

set_option genInjectivity false in
/-- A single reading retains the selected table, its curl and moments, and the actual output state and ball. -/
structure Reading (cell : Fin 2) (saved : State cell) (sourceAccuracy outputAccuracy : Rational)
    (sourcePositive : 0 < sourceAccuracy) (_outputPositive : 0 < outputAccuracy) where
  /-- The retained selected source table and area-program preparation. -/
  selected : SelectedSource cell (programRequest cell saved sourceAccuracy sourcePositive)
  /-- The retained polynomial curl of the selected coefficient table. -/
  curl : Sparse Rational 2
  /-- The retained ordered moments of the curl on the reachable source bank. -/
  moments : Area.Bank.Moments saved.val.bank curl
  /-- The retained independently refined output process state. -/
  state : (areaOutputs.get cell).name.process.State
  /-- The retained enclosure ball at that output process state. -/
  ball : Enclosure.Ball

/-- Construct the reading once from the same selected coefficient table and output state. -/
@[expose] def reading (cell : Fin 2) (saved : State cell) (sourceAccuracy outputAccuracy : Rational)
    (sourcePositive : 0 < sourceAccuracy) (outputPositive : 0 < outputAccuracy) :
    Reading cell saved sourceAccuracy outputAccuracy sourcePositive outputPositive :=
  let selected := selection cell saved sourceAccuracy sourcePositive
  let coefficients := selected.2.1.val
  let curl := Sparse.sub (Sparse.derivative 0 (coefficients.get 1)) (Sparse.derivative 1 (coefficients.get 0))
  let cache := Area.Bank.Moments.build saved.val.bank curl
  let state := outputState cell outputAccuracy outputPositive
  let ball := (areaOutputs.get cell).name.process.ball state
  ⟨selected, curl, cache, state, ball⟩

/-- The saved source preparation reads the whole moment in the same composite reading. -/
theorem reading_sample_moments (cell : Fin 2) (saved : State cell)
    (sourceAccuracy outputAccuracy : Rational) (sourcePositive : 0 < sourceAccuracy)
    (outputPositive : 0 < outputAccuracy) :
    let actual := reading cell saved sourceAccuracy outputAccuracy sourcePositive outputPositive
    actual.selected.2.2.val.cache.sample = (⟨actual.moments.whole, 0⟩ : Canonical) :=
  prepared_sample_moments cell saved sourceAccuracy sourcePositive

/-- The retained curl's residuals are paid on the same bank in the composite reading. -/
theorem reading_residuals (cell : Fin 2) (saved : State cell)
    (sourceAccuracy outputAccuracy : Rational) (sourcePositive : 0 < sourceAccuracy)
    (outputPositive : 0 < outputAccuracy) :
    Area.Bank.MomentResiduals saved.val.bank
      (reading cell saved sourceAccuracy outputAccuracy sourcePositive outputPositive).curl :=
  moment_residuals cell saved sourceAccuracy sourcePositive

/-- The single reading's retained ball satisfies the negative signed source-bank error bound. -/
theorem reading_signed_error (cell : Fin 2) (saved : State cell)
    (sourceAccuracy outputAccuracy : Rational) (sourcePositive : 0 < sourceAccuracy)
    (outputPositive : 0 < outputAccuracy) :
    let actual := reading cell saved sourceAccuracy outputAccuracy sourcePositive outputPositive
    Norm.Basic.normSq (actual.ball.center - ⟨-saved.val.bank.signed, 0⟩) ≤
      8 * (actual.selected.2.2.val.radiusSq + actual.ball.radiusSq) + 2 * saved.val.bank.bound.width ^ 2 :=
  output_signed_error cell saved sourceAccuracy outputAccuracy sourcePositive outputPositive

/-- A requested source observation retains the actual physical request and its returned bank's composite reading. -/
@[expose] def Requested (cell : Fin 2) (saved : State cell) (width sourceAccuracy outputAccuracy : Rational)
    (sourcePositive : 0 < sourceAccuracy) (outputPositive : 0 < outputAccuracy) : Type :=
  (actual : Area.Bank.On.Request (source_admitted cell) (local_bounds cell).2 (physical cell) saved width) ×
    Reading cell actual.last sourceAccuracy outputAccuracy sourcePositive outputPositive

/-- Run a physical request from the supplied original reachable state and retain its paid source observation.

The width request and the two independently positive source and output
requests remain distinct. One selected table feeds both the preparation and
curl, whose moments are built on the returned physical bank once.
-/
@[expose] def requested (cell : Fin 2) (saved : State cell) (width sourceAccuracy outputAccuracy : Rational)
    (widthPositive : 0 < width) (sourcePositive : 0 < sourceAccuracy) (outputPositive : 0 < outputAccuracy) :
    Requested cell saved width sourceAccuracy outputAccuracy sourcePositive outputPositive :=
  let physicalRequest := request cell saved width widthPositive
  ⟨physicalRequest, reading cell physicalRequest.last sourceAccuracy outputAccuracy sourcePositive outputPositive⟩

/-- The retained physical request pays its own width on the exact bank used by the reading. -/
theorem requested_width (cell : Fin 2) (saved : State cell) (width sourceAccuracy outputAccuracy : Rational)
    (widthPositive : 0 < width) (sourcePositive : 0 < sourceAccuracy) (outputPositive : 0 < outputAccuracy) :
    let actual := requested cell saved width sourceAccuracy outputAccuracy widthPositive sourcePositive outputPositive
    actual.1.last.val.bank.bound.width < width :=
  (requested cell saved width sourceAccuracy outputAccuracy widthPositive sourcePositive outputPositive).1.accurate

/-- The requested saved ball compares with the negative signed total of that same returned physical bank. -/
theorem requested_signed_error (cell : Fin 2) (saved : State cell)
    (width sourceAccuracy outputAccuracy : Rational) (widthPositive : 0 < width)
    (sourcePositive : 0 < sourceAccuracy) (outputPositive : 0 < outputAccuracy) :
    let actual := requested cell saved width sourceAccuracy outputAccuracy widthPositive sourcePositive outputPositive
    Norm.Basic.normSq (actual.2.ball.center - ⟨-actual.1.last.val.bank.signed, 0⟩) ≤
      8 * (actual.2.selected.2.2.val.radiusSq + actual.2.ball.radiusSq) +
        2 * actual.1.last.val.bank.bound.width ^ 2 :=
  reading_signed_error cell (request cell saved width widthPositive).last sourceAccuracy outputAccuracy
    sourcePositive outputPositive

end Refined

namespace Target

open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.Data.Rat.Geometric

/-- The affine factor of the original target metric, as a polynomial. -/
@[expose] def linear : Sparse Rational 2 := Sparse.add (Sparse.constant 1) (Sparse.atom 0)

/-- Retain the fourth power of the target affine factor once. -/
@[expose] def fourth : Sparse Rational 2 := Sparse.mul (Sparse.mul linear linear) (Sparse.mul linear linear)

/-- The determinant of the original target metric as a rational function. -/
@[expose] def determinant : RationalFunction 2 := ⟨fourth, Sparse.constant 1⟩

/-- The Gaussian curvature of the original target metric as a rational function. -/
@[expose] def gaussian : RationalFunction 2 := ⟨Sparse.constant 1, fourth⟩

/-- Each original image box lies in the positive affine-factor domain. -/
theorem affine_lower (cell : Fin 2) (point : Point Rational)
    (inside : (imageBox cell).Contains ⟨point.x, point.y⟩) : 1 ≤ 1 + point.x :=
  (show (1 : Rational) = 1 + 0 by decide).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl 1) ((imageBox_geometry cell).1.trans inside.1))

/-- The original target metric is admitted throughout each original image box. -/
theorem admitted (cell : Fin 2) (point : Point Rational)
    (inside : (imageBox cell).Contains ⟨point.x, point.y⟩) : metric.Admitted point := by
  exact metric_admitted point
    ((by decide : (0 : Rational) < 1).trans_le (affine_lower cell point inside))

/-- The retained polynomial reads the fourth power of the genuine target affine factor. -/
theorem fourth_value (point : Point Rational) :
    fourth.eval (Point.environment point) = (1 + point.x) ^ 4 := by
  dsimp only [fourth, linear]
  rewrite [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_add]
  simp only [Sparse.eval_constant, Sparse.eval_atom]
  rewrite [Point.environment_zero]
  ring1

/-- Both target rational views have genuine denominator-square floors on the whole image box. -/
theorem denominator_floors (cell : Fin 2) (point : Point Rational)
    (inside : (imageBox cell).Contains ⟨point.x, point.y⟩) :
    (1 : Rational) ≤ determinant.denominator.eval (Point.environment point) ^ 2 ∧
      (1 : Rational) ≤ gaussian.denominator.eval (Point.environment point) ^ 2 := by
  constructor
  · change (1 : Rational) ≤ (Sparse.constant 1 : Sparse Rational 2).eval (Point.environment point) ^ 2
    rewrite [Sparse.eval_constant]
    decide
  · change (1 : Rational) ≤ fourth.eval (Point.environment point) ^ 2
    rewrite [fourth_value]
    have floor := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1)
      (affine_lower cell point inside) 4
    exact (show (1 : Rational) = (1 ^ 4) ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 ^ 4) floor 2)

/-- The target rational views read the determinant and Gaussian curvature of the same numeric values. -/
theorem readings (cell : Fin 2) (point : Point Rational) (admission : metric.Admitted point)
    (values : Curvature.Values connectionExpressions point admission)
    (inside : (imageBox cell).Contains ⟨point.x, point.y⟩) :
    determinant.eval (Point.environment point) = values.data.form.determinant ∧
      gaussian.eval (Point.environment point) = values.curvature.gaussian := by
  have positive : 0 < 1 + point.x := (by decide : (0 : Rational) < 1).trans_le
    (affine_lower cell point inside)
  constructor
  · change fourth.eval (Point.environment point) /
      (Sparse.constant 1 : Sparse Rational 2).eval (Point.environment point) = _
    rewrite [fourth_value, Sparse.eval_constant]
    exact ((Fraction.Field.mul_one_direct ((1 + point.x) ^ 4 / 1)).symm.trans
      (Fraction.Field.div_mul_cancel_of_ne ((1 + point.x) ^ 4) 1 (by decide))) |>.trans
      ((metric_determinant point admission).symm.trans
        (congrArg (fun form => form.determinant) values.data.form_eq).symm)
  · change (Sparse.constant 1 : Sparse Rational 2).eval (Point.environment point) /
      fourth.eval (Point.environment point) = _
    rewrite [Sparse.eval_constant, fourth_value]
    exact (metric_gaussian point admission values positive).symm

/-- The genuine target determinant has a positive whole-image-box floor. -/
theorem metric_floor (cell : Fin 2) (point : Point Rational) (admission : metric.Admitted point)
    (values : Curvature.Values connectionExpressions point admission)
    (inside : (imageBox cell).Contains ⟨point.x, point.y⟩) :
    (1 : Rational) ^ 2 ≤ values.data.form.determinant := by
  have floor : (1 : Rational) ≤ (1 + point.x) ^ 4 :=
    (show (1 : Rational) = 1 ^ 4 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) (affine_lower cell point inside) 4)
  exact (show (1 : Rational) ^ 2 = 1 by decide).trans_le
    (floor.trans_eq ((metric_determinant point admission).symm.trans
      (congrArg (fun form => form.determinant) values.data.form_eq).symm))

/-- Retain the target determinant numerator's original whole-box bound at each image index. -/
def determinantNumeratorRows := deferred fun cell =>
  Sparse.Bounds.bounds determinant.numerator (imageBox cell).coordinateSqBound

/-- The target determinant numerator bound for the original image box. -/
@[expose] def determinantNumerator (cell : Fin 2) := force determinantNumeratorRows cell

/-- The retained determinant numerator bound is the original Horner computation. -/
private theorem determinantNumerator_original (cell : Fin 2) : determinantNumerator cell =
    Sparse.Bounds.bounds determinant.numerator (imageBox cell).coordinateSqBound :=
  force_deferred (fun cell => Sparse.Bounds.bounds determinant.numerator (imageBox cell).coordinateSqBound) cell

/-- Retain the target determinant denominator's original whole-box bound at each image index. -/
def determinantDenominatorRows := deferred fun cell =>
  Sparse.Bounds.bounds determinant.denominator (imageBox cell).coordinateSqBound

/-- The target determinant denominator bound for the original image box. -/
@[expose] def determinantDenominator (cell : Fin 2) := force determinantDenominatorRows cell

/-- The retained determinant denominator bound is the original Horner computation. -/
private theorem determinantDenominator_original (cell : Fin 2) : determinantDenominator cell =
    Sparse.Bounds.bounds determinant.denominator (imageBox cell).coordinateSqBound :=
  force_deferred (fun cell => Sparse.Bounds.bounds determinant.denominator (imageBox cell).coordinateSqBound) cell

/-- Retain the target Gaussian numerator's original whole-box bound at each image index. -/
def gaussianNumeratorRows := deferred fun cell =>
  Sparse.Bounds.bounds gaussian.numerator (imageBox cell).coordinateSqBound

/-- The target Gaussian numerator bound for the original image box. -/
@[expose] def gaussianNumerator (cell : Fin 2) := force gaussianNumeratorRows cell

/-- The retained Gaussian numerator bound is the original Horner computation. -/
private theorem gaussianNumerator_original (cell : Fin 2) : gaussianNumerator cell =
    Sparse.Bounds.bounds gaussian.numerator (imageBox cell).coordinateSqBound :=
  force_deferred (fun cell => Sparse.Bounds.bounds gaussian.numerator (imageBox cell).coordinateSqBound) cell

/-- Retain the target Gaussian denominator's original whole-box bound at each image index. -/
def gaussianDenominatorRows := deferred fun cell =>
  Sparse.Bounds.bounds gaussian.denominator (imageBox cell).coordinateSqBound

/-- The target Gaussian denominator bound for the original image box. -/
@[expose] def gaussianDenominator (cell : Fin 2) := force gaussianDenominatorRows cell

/-- The retained Gaussian denominator bound is the original Horner computation. -/
private theorem gaussianDenominator_original (cell : Fin 2) : gaussianDenominator cell =
    Sparse.Bounds.bounds gaussian.denominator (imageBox cell).coordinateSqBound :=
  force_deferred (fun cell => Sparse.Bounds.bounds gaussian.denominator (imageBox cell).coordinateSqBound) cell

/-- The target determinant bound supplies its own finite bracket allowance. -/
@[expose] def allowance (cell : Fin 2) := Area.Bank.On.rationalAllowance (determinantNumerator cell) 1

/-- The target rational bounds supply their own physical variation factor. -/
@[expose] def factor (cell : Fin 2) := Area.Bank.On.rationalFactor (imageBox cell) (determinantNumerator cell)
  (determinantDenominator cell) (gaussianNumerator cell) (gaussianDenominator cell) 1 1 1

/-- The original target metric and curvature derive local bounds on each image box. -/
theorem local_bounds (cell : Fin 2) : 0 ≤ factor cell ∧
    Area.Bank.On.LocalBounds (expressions := connectionExpressions) (imageBox cell) (allowance cell) (factor cell) :=
  Area.Bank.On.localBounds (imageBox cell) determinant gaussian (determinantNumerator cell)
    (determinantDenominator cell) (gaussianNumerator cell) (gaussianDenominator cell)
    (determinantNumerator_original cell) (determinantDenominator_original cell)
    (gaussianNumerator_original cell) (gaussianDenominator_original cell)
    1 1 1 (by decide) (by decide) (by decide) (readings cell) (denominator_floors cell) (metric_floor cell)

/-- The target determinant Horner bound gives a nonnegative allowance. -/
theorem allowance_nonnegative (cell : Fin 2) : 0 ≤ allowance cell := by
  apply Area.Bank.On.rationalAllowance_nonnegative (determinantNumerator cell) 1
  · rewrite [determinantNumerator_original]
    exact (Sparse.Bounds.nonnegative determinant.numerator (imageBox cell).coordinateSqBound
      (imageBox cell).coordinateSqBound_nonneg).1
  · decide

/-- The lower corner of each original target image box. -/
@[expose] def rootPoint (cell : Fin 2) : Point Rational :=
  ⟨(imageBox cell).xLower, (imageBox cell).yLower⟩

/-- The target lower corner lies in its own original image box. -/
theorem root_inside (cell : Fin 2) : (imageBox cell).Contains ⟨(rootPoint cell).x, (rootPoint cell).y⟩ :=
  ⟨le_rfl, (imageBox cell).x_valid, le_rfl, (imageBox cell).y_valid⟩

/-- Retain the actual target curvature chain at each original image-box corner. -/
def rootValueRows := deferred fun cell => Curvature.Values.ofExpressions connectionExpressions
  (rootPoint cell) (admitted cell (rootPoint cell) (root_inside cell))

/-- The target curvature values at the original image-box corner. -/
@[expose] def rootValues (cell : Fin 2) := force rootValueRows cell

/-- The retained corner values are the original numeric curvature construction. -/
theorem rootValues_original (cell : Fin 2) : rootValues cell =
    Curvature.Values.ofExpressions connectionExpressions
      (rootPoint cell) (admitted cell (rootPoint cell) (root_inside cell)) :=
  force_deferred (fun cell => Curvature.Values.ofExpressions connectionExpressions
    (rootPoint cell) (admitted cell (rootPoint cell) (root_inside cell))) cell

/-- Retain the target determinant's finite initial square-root bracket at each corner. -/
def rootBracketRows := deferred fun cell =>
  SquareRootBracket.KernelApproximation.sqrtBracket
    (Area.target (rootValues cell)) 0

/-- The target corner's retained initial determinant bracket. -/
@[expose] def rootBracket (cell : Fin 2) := force rootBracketRows cell

/-- Retain each target sample from its own image box, numeric values and initial bracket. -/
def rootSampleRows := deferred fun cell =>
  Area.Sample.ofValues (imageBox cell) (rootPoint cell) ⟨rfl, rfl⟩
    (admitted cell (rootPoint cell) (root_inside cell)) (rootValues cell) 0 (rootBracket cell)

/-- The target physical sample at the lower corner of the original image box. -/
@[expose] def rootSample (cell : Fin 2) : Area.Sample connectionExpressions := force rootSampleRows cell

/-- The retained target sample is constructed from its original values and bracket. -/
theorem rootSample_original (cell : Fin 2) : rootSample cell =
    Area.Sample.ofValues (imageBox cell) (rootPoint cell) ⟨rfl, rfl⟩
      (admitted cell (rootPoint cell) (root_inside cell)) (rootValues cell) 0 (rootBracket cell) :=
  force_deferred (fun cell => Area.Sample.ofValues (imageBox cell) (rootPoint cell) ⟨rfl, rfl⟩
    (admitted cell (rootPoint cell) (root_inside cell)) (rootValues cell) 0 (rootBracket cell)) cell

/-- Each retained target sample owns its original image box. -/
theorem root_box (cell : Fin 2) : (rootSample cell).box = imageBox cell := by
  rewrite [rootSample_original]
  rfl

/-- The target sample belongs to the original image-box refinement. -/
theorem root_refines (cell : Fin 2) : (rootSample cell).box.Refines (imageBox cell) := by
  rewrite [root_box]
  exact refines_refl (imageBox cell)

/-- Each target sample has the positive span of its original image box. -/
theorem root_positive (cell : Fin 2) : 0 < (rootSample cell).span := by
  rewrite [Area.Sample.span_original, root_box, (imageBox_geometry cell).2]
  decide

/-- Retain one independently seeded physical bank per original target image box. -/
def physicalRows := deferred fun cell =>
  Area.Bank.On.ofSample (factor := factor cell) (nonnegative := (local_bounds cell).1)
    (imageBox cell) (allowance cell) (allowance_nonnegative cell)
    (rootSample cell) (root_positive cell) (root_refines cell)

/-- The original image box's saved target physical bank. -/
@[expose] def physical (cell : Fin 2) := force physicalRows cell

/-- The target bank is the original `ofSample` computation on the independently built sample. -/
theorem physical_original (cell : Fin 2) : physical cell =
    Area.Bank.On.ofSample (factor := factor cell) (nonnegative := (local_bounds cell).1)
      (imageBox cell) (allowance cell) (allowance_nonnegative cell)
      (rootSample cell) (root_positive cell) (root_refines cell) :=
  force_deferred (fun cell => Area.Bank.On.ofSample (factor := factor cell) (nonnegative := (local_bounds cell).1)
    (imageBox cell) (allowance cell) (allowance_nonnegative cell)
    (rootSample cell) (root_positive cell) (root_refines cell)) cell

/-- Each target bank retains the corresponding original image box. -/
theorem physical_boxes (cell : Fin 2) :
    (physical cell).bank.samples.map Area.Sample.box = [imageBox cell] := by
  rewrite [physical_original]
  have original := Area.Bank.On.ofSample_boxes (factor := factor cell) (nonnegative := (local_bounds cell).1)
    (imageBox cell) (allowance cell) (allowance_nonnegative cell)
    (rootSample cell) (root_positive cell) (root_refines cell)
  rewrite [root_box] at original
  exact original

/-- The original target bank has the uniform span of its retained initial sample. -/
theorem physical_uniform (cell : Fin 2) :
    ∀ sample ∈ (physical cell).bank.samples, sample.span = (rootSample cell).span := by
  rewrite [physical_original]
  exact Area.Bank.On.ofSample_span (imageBox cell) (allowance cell) (allowance_nonnegative cell)
    (rootSample cell) (root_positive cell) (root_refines cell)

/-- The original finite target variation factor is strictly positive. -/
theorem factor_positive (cell : Fin 2) : 0 < factor cell :=
  (by decide : (0 : Rational) < 2).trans_le
    (Area.Bank.On.rationalFactor_lower (imageBox cell) determinant gaussian
      (determinantNumerator cell) (determinantDenominator cell) (gaussianNumerator cell)
      (gaussianDenominator cell) (determinantNumerator_original cell) (gaussianNumerator_original cell)
      (gaussianDenominator_original cell) 1 1 1 (by decide) (by decide))

/-- The original target bank's whole physical width is strictly positive. -/
theorem physical_width_positive (cell : Fin 2) : 0 < (physical cell).bank.bound.width := by
  rewrite [physical_original, Area.Bank.On.ofSample_width]
  have weight : 0 < (rootSample cell).weight := by
    rewrite [(rootSample cell).weight_original, root_box]
    have coordinates := imageBox_coordinates
    rcases Purelib.Data.Fin.Two.finTwo_cases cell with rfl | rfl
    · change 0 < ((imageBox 0).xUpper - (imageBox 0).xLower) *
        ((imageBox 0).yUpper - (imageBox 0).yLower)
      rewrite [coordinates.1, coordinates.2.1, coordinates.2.2.1, coordinates.2.2.2.1]
      decide
    · change 0 < ((imageBox 1).xUpper - (imageBox 1).xLower) *
        ((imageBox 1).yUpper - (imageBox 1).yLower)
      rewrite [coordinates.2.2.2.2.1, coordinates.2.2.2.2.2.1,
        coordinates.2.2.2.2.2.2.1, coordinates.2.2.2.2.2.2.2]
      decide
  exact Arithmetic.mul_pos_direct weight (Arithmetic.mul_pos_direct (by decide)
    (Arithmetic.mul_pos_direct (factor_positive cell) (root_positive cell)))

/-- The exact positive target area density is the square of its affine factor. -/
@[expose] def density (point : Point Rational) : Rational := (1 + point.x) ^ 2

/-- The target density is positive throughout each original image box. -/
theorem density_positive (cell : Fin 2) (point : Point Rational)
    (inside : (imageBox cell).Contains ⟨point.x, point.y⟩) : 0 < density point :=
  Arithmetic.pow_pos_direct ((by decide : (0 : Rational) < 1).trans_le (affine_lower cell point inside)) 2

/-- The square of the exact target density is the same numeric metric determinant. -/
theorem density_square (point : Point Rational) (admission : metric.Admitted point)
    (values : Curvature.Values connectionExpressions point admission) :
    density point ^ 2 = values.data.form.determinant := by
  exact (by dsimp only [density]; ring1 : density point ^ 2 = (1 + point.x) ^ 4) |>.trans
    ((metric_determinant point admission).symm.trans
      (congrArg (fun form => form.determinant) values.data.form_eq).symm)

/-- The independently seeded target bank's original integration process. -/
@[expose] def process (cell : Fin 2) := Area.Bank.On.process (admitted cell) (local_bounds cell).2 (physical cell)

/-- Retain the first actual target width request from the independently seeded bank. -/
def firstRequestRows := deferred fun cell =>
  Area.Bank.On.Request.build (admitted cell) (local_bounds cell).2 (physical cell)
    (process cell).initial 1 (by decide)

/-- The saved first target request and its actual result. -/
@[expose] def firstRequest (cell : Fin 2) := force firstRequestRows cell

/-- The first saved request is the original finite request from the target initial state. -/
theorem firstRequest_original (cell : Fin 2) : firstRequest cell =
    Area.Bank.On.Request.build (admitted cell) (local_bounds cell).2 (physical cell)
      (process cell).initial 1 (by decide) :=
  force_deferred (fun cell => Area.Bank.On.Request.build (admitted cell) (local_bounds cell).2 (physical cell)
    (process cell).initial 1 (by decide)) cell

/-- Retain a later independent positive target request from the first request's actual result. -/
def laterRequestRows := deferred fun cell =>
  Area.Bank.On.Request.build (admitted cell) (local_bounds cell).2 (physical cell)
    (firstRequest cell).last (1 / 2) (by decide)

/-- The saved later target request and its actual result. -/
@[expose] def laterRequest (cell : Fin 2) := force laterRequestRows cell

/-- The later saved request is independently built from the actual first result. -/
theorem laterRequest_original (cell : Fin 2) : laterRequest cell =
    Area.Bank.On.Request.build (admitted cell) (local_bounds cell).2 (physical cell)
      (firstRequest cell).last (1 / 2) (by decide) :=
  force_deferred (fun cell => Area.Bank.On.Request.build (admitted cell) (local_bounds cell).2 (physical cell)
    (firstRequest cell).last (1 / 2) (by decide)) cell

/-- The later target request retains the actual first request result as its input. -/
theorem later_first (cell : Fin 2) : (laterRequest cell).first = (firstRequest cell).last :=
  (laterRequest cell).first_original

/-- The later target result is the original finite refinement of its retained input. -/
theorem later_last (cell : Fin 2) : (laterRequest cell).last.val =
    Area.Bank.On.refine (admitted cell) (local_bounds cell).2 (laterRequest cell).steps
      (firstRequest cell).last.val :=
  (laterRequest cell).last_original

/-- A target state retains its finite trajectory from the original independently seeded target bank. -/
@[expose] def State (cell : Fin 2) :=
  Area.Bank.On.Reachable (admitted cell) (local_bounds cell).2 (physical cell)

/-- Continue the retained later target history with the supplied positive width request. -/
@[expose] def requested (cell : Fin 2) (width : Rational) (positive : 0 < width) :=
  Area.Bank.On.Request.build (admitted cell) (local_bounds cell).2 (physical cell)
    (laterRequest cell).last width positive

/-- The further target request starts at the already retained later target result. -/
theorem requested_first (cell : Fin 2) (width : Rational) (positive : 0 < width) :
    (requested cell width positive).first = (laterRequest cell).last :=
  (requested cell width positive).first_original

/-- The further target result pays its own requested width. -/
theorem requested_width (cell : Fin 2) (width : Rational) (positive : 0 < width) :
    (requested cell width positive).last.val.bank.bound.width < width :=
  (requested cell width positive).accurate

/-- The target curvature integrand on the original image box. -/
@[expose] def integrand (point : Canonical) : Rational := -(1 / (1 + point.re) ^ 2)

/-- Read the target Gaussian and positive density at the same point. -/
@[expose] def physicalReading (point : Point Rational) : Rational :=
  gaussian.eval (Point.environment point) * density point

/-- The target integrand is the negative of its actual Gaussian-density reading. -/
theorem physical_integrand (cell : Fin 2) (point : Point Rational)
    (inside : (imageBox cell).Contains ⟨point.x, point.y⟩) :
    integrand ⟨point.x, point.y⟩ + physicalReading point = 0 := by
  have positive : 0 < 1 + point.x := (by decide : (0 : Rational) < 1).trans_le
    (affine_lower cell point inside)
  have cancel := Fraction.Field.mul_inv_cancel ((1 + point.x) ^ 2)
    (Arithmetic.pow_pos_direct positive 2).ne'
  change -(1 / (1 + point.x) ^ 2) +
    ((Sparse.constant 1 : Sparse Rational 2).eval (Point.environment point) /
      fourth.eval (Point.environment point)) * (1 + point.x) ^ 2 = 0
  rewrite [Sparse.eval_constant, fourth_value,
    show (1 + point.x) ^ 4 = (1 + point.x) ^ 2 * (1 + point.x) ^ 2 by ring1]
  simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  calc
    _ = ((1 + point.x) ^ 2 * ((1 + point.x) ^ 2)⁻¹) *
        ((1 + point.x) ^ 2)⁻¹ - ((1 + point.x) ^ 2)⁻¹ := by ring1
    _ = 0 := by rewrite [cancel]; ring1

/-- The original target density pays both physical moment errors on a reachable image-box bank.

The sample and its bracket belong to the supplied reachable target bank. The
exact density square and the original target rational bounds supply the
physical residual without identifying it with a source-bank observation.
-/
theorem physical_payment (cell : Fin 2) (saved : State cell)
    (sample : Area.Sample connectionExpressions) (member : sample ∈ saved.val.bank.samples)
    (point : Point Rational) (inside : sample.box.Contains ⟨point.x, point.y⟩) :
    (integrand ⟨point.x, point.y⟩ + physicalReading point) ^ 2 ≤ (sample.span / 4) ^ 2 ∧
      (sample.signed - physicalReading point) ^ 2 ≤ (factor cell / 2 - 1) * sample.span ^ 2 := by
  have within := (saved.val.conditions sample member).1.contains inside
  let admission := admitted cell point within
  let values := Curvature.Values.ofExpressions connectionExpressions point admission
  have read : physicalReading point = values.curvature.gaussian * density point := by
    change gaussian.eval (Point.environment point) * _ = _
    rewrite [(readings cell point admission values within).2]
    rfl
  have square := density_square point admission values
  have residual : density point ^ 2 - values.data.form.determinant ≤ sample.span := by
    rewrite [square]
    exact (show values.data.form.determinant - values.data.form.determinant = 0 by ring1).trans_le
      sample.span_nonnegative
  have paid := Area.Bank.On.density_reading_sq_le_of_rational (imageBox cell) determinant gaussian
    (determinantNumerator cell) (determinantDenominator cell) (gaussianNumerator cell)
    (gaussianDenominator cell) (determinantNumerator_original cell) (determinantDenominator_original cell)
    (gaussianNumerator_original cell) (gaussianDenominator_original cell)
    1 1 1 (by decide) (by decide) (by decide) (readings cell) (denominator_floors cell) (metric_floor cell)
    saved.val sample member point admission values inside (density point) (density_positive cell point within)
    square.symm.le residual
  constructor
  · rewrite [physical_integrand cell point within]
    exact Arithmetic.sq_nonneg_direct (sample.span / 4)
  · rewrite [read]
    exact (show (sample.signed - values.curvature.gaussian * density point) ^ 2 =
      (values.curvature.gaussian * density point - sample.signed) ^ 2 by ring1).trans_le paid

/-- The independent target one-form has zero horizontal coefficient and reciprocal affine vertical coefficient. -/
private def forms : VectorData (RationalFunction 2) 2 :=
  .cons (RationalFunction.constant 0) (.cons ⟨Sparse.constant 1, linear⟩ .nil)

/-- The target form retains the two cross partials in Green orientation. -/
private def partials : VectorData (RationalFunction 2) 2 :=
  .cons ((forms.get 0).derivative 1) (.cons ((forms.get 1).derivative 0) .nil)

/-- The target curl is formed from the actual two cross partials. -/
private def curl : RationalFunction 2 := RationalFunction.sub (partials.get 1) (partials.get 0)

/-- The denominator of either target coefficient is bounded away from zero on the image box. -/
private theorem form_floor (cell direction : Fin 2) (point : Canonical)
    (inside : (imageBox cell).Contains point) :
    (1 : Rational) ≤ (forms.get direction).denominator.eval
      (fun component => if component.val = 0 then point.re else point.im) ^ 2 := by
  rcases Purelib.Data.Fin.Two.finTwo_cases direction with rfl | rfl
  · change (1 : Rational) ≤ (Sparse.constant 1 : Sparse Rational 2).eval _ ^ 2
    rewrite [Sparse.eval_constant]
    decide
  · change (1 : Rational) ≤ linear.eval _ ^ 2
    dsimp only [linear]
    rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
    have lower := affine_lower cell ⟨point.re, point.im⟩ inside
    exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) lower 2)

/-- Build the original coefficient Horner bounds once for each target image box. -/
private def budgetRows : DependentVector (fun cell => Thunk (DependentVector (fun direction =>
    Reciprocal.CoefficientBounds.Horners (forms.get direction) (imageBox cell)))) :=
  .ofFn fun cell => Thunk.mk fun _ => DependentVector.ofFn fun direction =>
    Reciprocal.CoefficientBounds.Horners.ofInput (forms.get direction) (imageBox cell)

/-- Retain each coefficient's original Horner bounds on its own image box. -/
private def budgets (cell : Fin 2) : DependentVector (fun direction =>
    Reciprocal.CoefficientBounds.Horners (forms.get direction) (imageBox cell)) := (budgetRows.get cell).get

/-- Construct the finite reciprocal data once from each retained target Horner bank. -/
private def modelDataRows := deferred fun cell =>
  vectorOfFn fun direction => ((budgets cell).get direction).data 1

/-- The original target bounds provide the two finite reciprocal data rows. -/
def modelData (cell : Fin 2) : VectorData (VectorData Rational 5) 2 := force modelDataRows cell

/-- Each target data row reads its own retained original Horner bank. -/
private theorem modelData_original (cell direction : Fin 2) : (modelData cell).get direction =
    ((budgets cell).get direction).data 1 := by
  change (force (deferred fun cell => vectorOfFn fun direction => ((budgets cell).get direction).data 1) cell).get
    direction = _
  rewrite [force_deferred (fun cell => vectorOfFn fun direction => ((budgets cell).get direction).data 1) cell]
  exact vectorOfFn_apply _ _

/-- Both independent target coefficients have genuine finite bounds on the original image box. -/
private theorem model_bounds (cell : Fin 2) : Family.ReciprocalBounds (imageBox cell) forms (modelData cell) := by
  constructor
  · rewrite [modelData_original]
    exact ((budgets cell).get 0).coefficient_bounds 1 (by decide) (form_floor cell 0) 1
  · rewrite [modelData_original]
    exact ((budgets cell).get 1).coefficient_bounds 1 (by decide) (form_floor cell 1) 0

/-- Construct the target reciprocal complements once before the stage callbacks. -/
private def parameterRows := deferred fun cell => vectorOfFn fun direction =>
  Reciprocal.parameter (forms.get direction) (((modelData cell).get direction).get 1)

/-- The target reciprocal complements are retained outside the model-stage callbacks. -/
private def parameters (cell : Fin 2) : VectorData (Sparse Rational 2) 2 := force parameterRows cell

/-- Each complement uses its original target coefficient and bound. -/
private theorem parameter_original (cell direction : Fin 2) : (parameters cell).get direction =
    Reciprocal.parameter (forms.get direction) (((modelData cell).get direction).get 1) := by
  change (force (deferred fun cell => vectorOfFn fun direction =>
    Reciprocal.parameter (forms.get direction) (((modelData cell).get direction).get 1)) cell).get direction = _
  rewrite [force_deferred (fun cell => vectorOfFn fun direction =>
    Reciprocal.parameter (forms.get direction) (((modelData cell).get direction).get 1)) cell]
  exact vectorOfFn_apply _ _

/-- Construct the scaled target numerators once before the stage callbacks. -/
private def numeratorRows := deferred fun cell => vectorOfFn fun direction =>
  Reciprocal.scaledNumerator (forms.get direction) (((modelData cell).get direction).get 1)

/-- Retain the scaled target numerators independently of every stage. -/
private def numerators (cell : Fin 2) : VectorData (Sparse Rational 2) 2 := force numeratorRows cell

/-- Each scaled numerator uses its original target coefficient and bound. -/
private theorem numerator_original (cell direction : Fin 2) : (numerators cell).get direction =
    Reciprocal.scaledNumerator (forms.get direction) (((modelData cell).get direction).get 1) := by
  change (force (deferred fun cell => vectorOfFn fun direction =>
    Reciprocal.scaledNumerator (forms.get direction) (((modelData cell).get direction).get 1)) cell).get direction = _
  rewrite [force_deferred (fun cell => vectorOfFn fun direction =>
    Reciprocal.scaledNumerator (forms.get direction) (((modelData cell).get direction).get 1)) cell]
  exact vectorOfFn_apply _ _

/-- Construct the finite contraction schedules once from each original target bound. -/
private def blockRows := deferred fun cell => vectorOfFn fun direction =>
  Contraction.block (((modelData cell).get direction).get 0) (((modelData cell).get direction).get 1)

/-- Each target coefficient retains its own finite contraction schedule. -/
private def blocks (cell : Fin 2) : VectorData Nat 2 := force blockRows cell

/-- The contraction schedule reads the original target coefficient bounds. -/
private theorem block_original (cell direction : Fin 2) : (blocks cell).get direction =
    Contraction.block (((modelData cell).get direction).get 0) (((modelData cell).get direction).get 1) := by
  change (force (deferred fun cell => vectorOfFn fun direction =>
    Contraction.block (((modelData cell).get direction).get 0) (((modelData cell).get direction).get 1)) cell).get
      direction = _
  rewrite [force_deferred (fun cell => vectorOfFn fun direction =>
    Contraction.block (((modelData cell).get direction).get 0) (((modelData cell).get direction).get 1)) cell]
  exact vectorOfFn_apply _ _

/-- One target model consumes the saved complement, numerator and schedule at its actual direction. -/
def model (cell direction : Fin 2) (stage : Nat) :=
  Reciprocal.model (forms.get direction) (((modelData cell).get direction).get 1)
    ((parameters cell).get direction) (parameter_original cell direction)
    ((numerators cell).get direction) (numerator_original cell direction)
    ((blocks cell).get direction * (2 * stage + 2))

/-- The target model retains the exact original reciprocal schedule. -/
private theorem model_original (cell direction : Fin 2) : Reciprocal.ModelReadback (forms.get direction)
    ((modelData cell).get direction) ((parameters cell).get direction) (parameter_original cell direction)
    ((numerators cell).get direction) (numerator_original cell direction) (model cell direction) := by
  intro stage
  dsimp only [model]
  rewrite [block_original]
  rfl

/-- Both target models retain their actual indexed finite reciprocal constructions. -/
private theorem models (cell : Fin 2) : Family.ReciprocalModels forms (modelData cell)
    (parameters cell) (numerators cell) (parameter_original cell) (numerator_original cell)
    (model cell 0) (model cell 1) := ⟨model_original cell 0, model_original cell 1⟩

/-- The independent target horizontal coefficient model at its actual finite stage. -/
@[expose] def horizontal (cell : Fin 2) (stage : Nat) : Sparse Rational 2 := model cell 0 stage

/-- The independent target vertical coefficient model at its actual finite stage. -/
@[expose] def vertical (cell : Fin 2) (stage : Nat) : Sparse Rational 2 := model cell 1 stage

/-- The original target image box supplies its own polynomial boundary family. -/
@[expose] def boundaries (cell : Fin 2) (stage : Nat) :
    PolynomialBoundary (imageBox cell) (horizontal cell stage) (vertical cell stage) :=
  PolynomialBoundary.ofPolynomials (imageBox cell) (horizontal cell stage) (vertical cell stage)

/-- The target curl residual uses its actual finite coefficient bounds. -/
@[expose] def scale (cell : Fin 2) : Rational := Family.reciprocalCurlScale (modelData cell)

/-- The target partials are the same two derivatives used by the boundary family. -/
private theorem partials_original : Family.CurlPartials forms partials := ⟨rfl, rfl⟩

/-- The genuine target residuals give the independent image-box family coherence. -/
private theorem coherent (cell : Fin 2) :
    Family.Coherent (boundaries cell) (Family.reciprocalProgramScale (imageBox cell) (modelData cell)) :=
  Family.reciprocal_coherent (boundaries cell) (model_bounds cell) (models cell) partials_original curl rfl

/-- Retain each independently constructed target program once. -/
def programRows := deferred fun cell => Family.program (boundaries cell)
  (Family.reciprocalProgramScale (imageBox cell) (modelData cell))
  (Family.reciprocalProgramScale_nonnegative (model_bounds cell)) (coherent cell)

/-- The independent target image-box program uses its own polynomial boundary family and finite bounds. -/
@[expose] def program (cell : Fin 2) := force programRows cell

/-- The retained program is the original target family construction. -/
private theorem program_original (cell : Fin 2) : program cell = Family.program (boundaries cell)
    (Family.reciprocalProgramScale (imageBox cell) (modelData cell))
    (Family.reciprocalProgramScale_nonnegative (model_bounds cell)) (coherent cell) :=
  force_deferred (fun cell => Family.program (boundaries cell)
    (Family.reciprocalProgramScale (imageBox cell) (modelData cell))
    (Family.reciprocalProgramScale_nonnegative (model_bounds cell)) (coherent cell)) cell

/-- The target one-form's actual rational curl is the negative reciprocal-square integrand. -/
private theorem curl_value (point : Canonical) :
    curl.eval (fun component => if component.val = 0 then point.re else point.im) = integrand point := by
  have top : curl.numerator.terms = (Sparse.constant (-1) : Sparse Rational 2).terms := by decide
  have bottom : curl.denominator.terms = (Sparse.mul linear linear).terms := by decide
  change curl.numerator.eval _ / curl.denominator.eval _ = _
  rewrite [Sparse.eval_eq_of_terms_eq _ top, Sparse.eval_constant,
    Sparse.eval_eq_of_terms_eq _ bottom, Sparse.eval_mul]
  dsimp only [linear, integrand]
  rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
  change (-1 : Rational) / ((1 + point.re) * (1 + point.re)) = -(1 / (1 + point.re) ^ 2)
  rewrite [show (1 + point.re) * (1 + point.re) = (1 + point.re) ^ 2 by ring1]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The independently built target program genuinely integrates the original target density.

The residual comes from the two retained target reciprocal models on this
same image box. The integration certificate makes no identification with the
pulled-back source program or its observations.
-/
theorem integrates (cell : Fin 2) : Family.Integrates (boundaries cell) integrand (scale cell) (program cell) := by
  have original := Family.Integrates.ofProgram (boundaries cell)
    (fun point => curl.eval (fun component => if component.val = 0 then point.re else point.im))
    (Family.reciprocalCurlScale (modelData cell)) (Family.reciprocalCurlScale_nonnegative (model_bounds cell))
    (Family.reciprocalProgramScale (imageBox cell) (modelData cell))
    (Family.reciprocalProgramScale_nonnegative (model_bounds cell)) (coherent cell)
    (Family.reciprocalCurlScale_le_programScale (model_bounds cell)) (program cell) (program_original cell)
    (Family.reciprocal_curl_error_le (model_bounds cell) (models cell) partials_original curl rfl)
  refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
  intro stage point inside
  have residual := original.residual stage point inside
  rewrite [curl_value] at residual
  exact residual

open Purelib.Approximation.Rational.Request.Common

/-- The target determinant bound gives a strictly positive stage allowance. -/
theorem allowance_positive (cell : Fin 2) : 0 < allowance cell := by
  apply Area.Bank.On.rationalAllowance_positive (determinantNumerator cell) 1
  · rewrite [determinantNumerator_original]
    exact (Sparse.Bounds.nonnegative determinant.numerator (imageBox cell).coordinateSqBound
      (imageBox cell).coordinateSqBound_nonneg).1
  · decide

/-- The target preparation pays the saved bank's moment target and its independent accuracy request. -/
@[expose] def programRequest (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy) :
    CertifiedProgram.Request :=
  ⟨1, commonTarget saved.val.momentTarget accuracy,
    commonTarget_pos (saved.val.momentTarget_positive (allowance_positive cell)) positive⟩

/-- Prepare the independent target program against the supplied target bank and accuracy. -/
@[expose] def preparation (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy) :=
  CertifiedProgram.Program.prepare (program cell) (programRequest cell saved accuracy positive)

/-- The target program preparation pays its separately supplied accuracy. -/
theorem preparation_accurate (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy) :
    (preparation cell saved accuracy positive).radiusSq < accuracy :=
  (preparation cell saved accuracy positive).radiusSq_accurate.trans
    (commonTarget_lt_right (saved.val.momentTarget_positive (allowance_positive cell)) positive)

/-- The prepared target model pays every actual span in the same target bank. -/
theorem model_payment (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy)
    (sample : Area.Sample connectionExpressions) (member : sample ∈ saved.val.bank.samples) :
    quarterRadius (scale cell) (preparation cell saved accuracy positive).index ≤ (sample.span / 4) ^ 2 := by
  have scaled := quarterRadius_scale_mono (integrates cell).scale_le (preparation cell saved accuracy positive).index
  rewrite [← (preparation cell saved accuracy positive).radiusSq_eq] at scaled
  have accurate := (preparation cell saved accuracy positive).radiusSq_accurate
  have common := commonTarget_lt_left (saved.val.momentTarget_positive (allowance_positive cell)) positive
  exact (scaled.trans_lt (accurate.trans (common.trans (saved.val.momentTarget_paid
    (allowance_positive cell) sample member).1))).le

/-- The selected target polynomial is the actual curl at the prepared program stage. -/
@[expose] def polynomial (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy) :=
  let index := (preparation cell saved accuracy positive).index
  Sparse.sub (Sparse.derivative 0 (vertical cell index)) (Sparse.derivative 1 (horizontal cell index))

/-- The target model and physical readings pay the same reachable bank's moment residuals. -/
theorem moment_residuals (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy) :
    Area.Bank.MomentResiduals saved.val.bank (polynomial cell saved accuracy positive) := by
  exact Area.Bank.On.momentResiduals_of_integrates saved.val (boundaries cell) integrand
    (scale cell) (program cell) (integrates cell) (preparation cell saved accuracy positive).index
    (model_payment cell saved accuracy positive) (fun _ point => physicalReading point) (physical_payment cell saved)

/-- Retain the ordered target moments for the selected polynomial and actual reachable bank. -/
@[expose] def moments (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy) :=
  Area.Bank.Moments.build saved.val.bank (polynomial cell saved accuracy positive)

/-- The prepared target sample is the whole moment of that same retained target bank. -/
theorem prepared_sample_moments (cell : Fin 2) (saved : State cell) (accuracy : Rational) (positive : 0 < accuracy) :
    (preparation cell saved accuracy positive).cache.sample =
      (⟨(moments cell saved accuracy positive).whole, 0⟩ : Canonical) :=
  Area.Bank.On.Reachable.prepared_sample_moment (admitted cell) (local_bounds cell).2
    (physical cell) (physical_boxes cell) saved (integrates cell)
    (preparation cell saved accuracy positive) (polynomial cell saved accuracy positive) rfl
    (moments cell saved accuracy positive)

/-- Retain each output once from the same indexed independent target program. -/
@[expose] def outputs : VectorData Name.Coherent.CoherentNamed 2 := vectorOfFn fun cell => (program cell).output

/-- The target output is constructed independently from its own image-box program. -/
@[expose] def output (cell : Fin 2) := outputs.get cell

/-- The retained output is the output of its original target program. -/
theorem output_original (cell : Fin 2) : output cell = (program cell).output :=
  vectorOfFn_apply _ cell

/-- Refine the target output by a separately supplied accuracy request. -/
@[expose] def outputState (cell : Fin 2) (accuracy : Rational) (positive : 0 < accuracy) :=
  (output cell).name.process.refine (output cell).name.state accuracy positive

/-- Retain the ball at the independently requested target output state. -/
@[expose] def outputBall (cell : Fin 2) (accuracy : Rational) (positive : 0 < accuracy) : Enclosure.Ball :=
  (output cell).name.process.ball (outputState cell accuracy positive)

/-- The target output ball pays its own independent accuracy request. -/
theorem outputBall_accurate (cell : Fin 2) (accuracy : Rational) (positive : 0 < accuracy) :
    (outputBall cell accuracy positive).radiusSq < accuracy :=
  (output cell).name.process.accurate (output cell).name.state accuracy positive

/-- The independent target output compares with the negative signed reading of the same target bank. -/
theorem output_signed_error (cell : Fin 2) (saved : State cell)
    (sourceAccuracy outputAccuracy : Rational) (sourcePositive : 0 < sourceAccuracy)
    (outputPositive : 0 < outputAccuracy) :
    Norm.Basic.normSq ((outputBall cell outputAccuracy outputPositive).center - ⟨-saved.val.bank.signed, 0⟩) ≤
      8 * ((preparation cell saved sourceAccuracy sourcePositive).radiusSq +
        (outputBall cell outputAccuracy outputPositive).radiusSq) + 2 * saved.val.bank.bound.width ^ 2 :=
  (moments cell saved sourceAccuracy sourcePositive).output_signed_error_sq_le
    (moment_residuals cell saved sourceAccuracy sourcePositive) (preparation cell saved sourceAccuracy sourcePositive)
    (prepared_sample_moments cell saved sourceAccuracy sourcePositive) (output cell) (output_original cell)
    (outputState cell outputAccuracy outputPositive) (outputBall cell outputAccuracy outputPositive) rfl

set_option genInjectivity false in
/-- A target reading retains one preparation, its curl and moments, and the requested output state and ball. -/
structure Reading (cell : Fin 2) (saved : State cell) (modelAccuracy outputAccuracy : Rational)
    (modelPositive : 0 < modelAccuracy) (_outputPositive : 0 < outputAccuracy) where
  /-- The retained target program preparation at the combined moment and model accuracy request. -/
  prepared : CertifiedProgram.Program.Prepared (program cell)
    (programRequest cell saved modelAccuracy modelPositive)
  /-- The retained polynomial curl at the prepared target program stage. -/
  curl : Sparse Rational 2
  /-- The retained ordered moments of the curl on the reachable target bank. -/
  moments : Area.Bank.Moments saved.val.bank curl
  /-- The retained independently refined target output process state. -/
  state : (output cell).name.process.State
  /-- The retained enclosure ball at that target output process state. -/
  ball : Enclosure.Ball

/-- Construct one target reading using the actual preparation and the same target bank. -/
@[expose] def reading (cell : Fin 2) (saved : State cell) (modelAccuracy outputAccuracy : Rational)
    (modelPositive : 0 < modelAccuracy) (outputPositive : 0 < outputAccuracy) :
    Reading cell saved modelAccuracy outputAccuracy modelPositive outputPositive :=
  let prepared := preparation cell saved modelAccuracy modelPositive
  let index := prepared.index
  let curl := Sparse.sub (Sparse.derivative 0 (vertical cell index)) (Sparse.derivative 1 (horizontal cell index))
  let cache := Area.Bank.Moments.build saved.val.bank curl
  let state := outputState cell outputAccuracy outputPositive
  let ball := (output cell).name.process.ball state
  ⟨prepared, curl, cache, state, ball⟩

/-- The retained target reading uses the prepared program's actual whole moment. -/
theorem reading_sample_moments (cell : Fin 2) (saved : State cell)
    (modelAccuracy outputAccuracy : Rational) (modelPositive : 0 < modelAccuracy)
    (outputPositive : 0 < outputAccuracy) :
    let actual := reading cell saved modelAccuracy outputAccuracy modelPositive outputPositive
    actual.prepared.cache.sample = (⟨actual.moments.whole, 0⟩ : Canonical) :=
  prepared_sample_moments cell saved modelAccuracy modelPositive

/-- The retained target curl's moment residuals use the same physical bank. -/
theorem reading_residuals (cell : Fin 2) (saved : State cell)
    (modelAccuracy outputAccuracy : Rational) (modelPositive : 0 < modelAccuracy)
    (outputPositive : 0 < outputAccuracy) :
    Area.Bank.MomentResiduals saved.val.bank
      (reading cell saved modelAccuracy outputAccuracy modelPositive outputPositive).curl :=
  moment_residuals cell saved modelAccuracy modelPositive

/-- The retained target ball is paid against the negative signed total of the same target bank. -/
theorem reading_signed_error (cell : Fin 2) (saved : State cell)
    (modelAccuracy outputAccuracy : Rational) (modelPositive : 0 < modelAccuracy)
    (outputPositive : 0 < outputAccuracy) :
    let actual := reading cell saved modelAccuracy outputAccuracy modelPositive outputPositive
    Norm.Basic.normSq (actual.ball.center - ⟨-saved.val.bank.signed, 0⟩) ≤
      8 * (actual.prepared.radiusSq + actual.ball.radiusSq) + 2 * saved.val.bank.bound.width ^ 2 :=
  output_signed_error cell saved modelAccuracy outputAccuracy modelPositive outputPositive

/-- A target request retains its independent physical request and the reading on its returned bank. -/
@[expose] def Requested (cell : Fin 2) (width modelAccuracy outputAccuracy : Rational)
    (modelPositive : 0 < modelAccuracy) (outputPositive : 0 < outputAccuracy) : Type :=
  (actual : Area.Bank.On.Request (admitted cell) (local_bounds cell).2 (physical cell) (laterRequest cell).last width) ×
    Reading cell actual.last modelAccuracy outputAccuracy modelPositive outputPositive

/-- Run the original target physical request and retain its independent preparation and output observation. -/
@[expose] def requestedReading (cell : Fin 2) (width modelAccuracy outputAccuracy : Rational)
    (widthPositive : 0 < width) (modelPositive : 0 < modelAccuracy) (outputPositive : 0 < outputAccuracy) :
    Requested cell width modelAccuracy outputAccuracy modelPositive outputPositive :=
  let physicalRequest := requested cell width widthPositive
  ⟨physicalRequest, reading cell physicalRequest.last modelAccuracy outputAccuracy modelPositive outputPositive⟩

end Target

namespace MappedOccurrences

open Purelib.Geometry.Rational (Box)
open Purelib.Data.List

/-- Each reachable source bank keeps a finite original ordered refinement word. -/
private theorem source_boxes (cell : Fin 2) (saved : Refined.State cell) :
    ∃ depth, saved.val.bank.samples.map Area.Sample.box = PreparedBoxPartitions.cells depth box := by
  rcases saved.property with ⟨depth, original⟩
  refine ⟨depth, ?_⟩
  rewrite [original]
  have actual := Area.Bank.On.refine_boxes (source_admitted cell) (local_bounds cell).2 depth (physical cell)
  rewrite [physical_boxes cell] at actual
  change _ = PreparedBoxPartitions.cells depth box ++ [] at actual
  exact actual.trans (Append.append_nil _)

/-- The first target request keeps its own original ordered refinement word. -/
private theorem target_first_boxes (cell : Fin 2) :
    (Target.firstRequest cell).last.val.bank.samples.map Area.Sample.box =
      PreparedBoxPartitions.cells (Target.firstRequest cell).steps (imageBox cell) := by
  have actual := (Target.firstRequest cell).boxes
  change (Target.firstRequest cell).last.val.bank.samples.map Area.Sample.box =
    ((Target.physical cell).bank.samples.map Area.Sample.box).flatMap
      (PreparedBoxPartitions.cells (Target.firstRequest cell).steps) at actual
  rewrite [Target.physical_boxes cell] at actual
  change _ = PreparedBoxPartitions.cells (Target.firstRequest cell).steps (imageBox cell) ++ [] at actual
  exact actual.trans (Append.append_nil _)

/-- A further target request keeps its own chronology and accumulated refinement depth. -/
private theorem target_requested_boxes (cell : Fin 2) (width : Rational) (positive : 0 < width) :
    (Target.requested cell width positive).last.val.bank.samples.map Area.Sample.box =
      PreparedBoxPartitions.cells
        ((Target.firstRequest cell).steps + (Target.laterRequest cell).steps +
          (Target.requested cell width positive).steps) (imageBox cell) := by
  have later := (Target.laterRequest cell).boxes_of_cells (Target.firstRequest cell).steps
    (target_first_boxes cell)
  exact (Target.requested cell width positive).boxes_of_cells
    ((Target.firstRequest cell).steps + (Target.laterRequest cell).steps) later

/-- An indexed occurrence is the original sample retained by the reachable source bank. -/
@[expose] def sample (cell : Fin 2) (saved : Refined.State cell)
    (index : Fin saved.val.bank.samples.length) : Area.Sample (sourceConnection cell) :=
  saved.val.bank.samples[index.val]'index.isLt

/-- Each retained occurrence's original box refines the source whole box. -/
theorem sample_refines (cell : Fin 2) (saved : Refined.State cell)
    (index : Fin saved.val.bank.samples.length) : (sample cell saved index).box.Refines box :=
  (saved.val.conditions (sample cell saved index) (List.getElem_mem index.isLt)).1

/-- Pair every retained source occurrence with its original endpoint image, preserving order. -/
@[expose] def pairs (cell : Fin 2) (saved : Refined.State cell) :=
  List.ofFn fun index : Fin saved.val.bank.samples.length =>
    (sample cell saved index, imageSubbox cell (sample cell saved index).box (sample_refines cell saved index))

/-- The first projections are the actual source word, including repeated occurrences. -/
theorem pair_sources (cell : Fin 2) (saved : Refined.State cell) :
    (pairs cell saved).map Prod.fst = saved.val.bank.samples := by
  change (List.ofFn (fun index : Fin saved.val.bank.samples.length =>
    (sample cell saved index, imageSubbox cell (sample cell saved index).box
      (sample_refines cell saved index)))).map Prod.fst = _
  rewrite [OfFn.Basic.map_ofFn]
  exact OfFn.Basic.ofFn_getElem _

/-- The paired word has exactly the same number of occurrences as the retained source bank. -/
private theorem pairs_length (cell : Fin 2) (saved : Refined.State cell) :
    (pairs cell saved).length = saved.val.bank.samples.length := OfFn.Basic.length_ofFn

/-- A pair position selects the corresponding position in the original source word. -/
private def sourceIndex (cell : Fin 2) (saved : Refined.State cell)
    (index : Fin (pairs cell saved).length) : Fin saved.val.bank.samples.length :=
  ⟨index.val, (pairs_length cell saved) ▸ index.isLt⟩

/-- Reading a pair at its actual position returns that source and its original mapped box. -/
private theorem pair_at (cell : Fin 2) (saved : Refined.State cell)
    (index : Fin (pairs cell saved).length) :
    (pairs cell saved)[index.val]'index.isLt =
      (sample cell saved (sourceIndex cell saved index),
        imageSubbox cell (sample cell saved (sourceIndex cell saved index)).box
          (sample_refines cell saved (sourceIndex cell saved index))) := by
  exact OfFn.Basic.getElem_ofFn _ (sourceIndex cell saved index) index.isLt

/-- Pointwise endpoint equations preserve the order of a finite indexed word. -/
private theorem aligned_ofFn {size : Nat} (cell : Fin 2) (sources images : Fin size → Box)
    (aligned : ∀ index, (images index).xLower = mapAbscissa cell (sources index).xLower ∧
      (images index).xUpper = mapAbscissa cell (sources index).xUpper ∧
      (images index).yLower = (sources index).yLower ∧ (images index).yUpper = (sources index).yUpper) :
    List.Forall₂ (fun first last : Box => last.xLower = mapAbscissa cell first.xLower ∧
      last.xUpper = mapAbscissa cell first.xUpper ∧ last.yLower = first.yLower ∧ last.yUpper = first.yUpper)
      (List.ofFn sources) (List.ofFn images) := by
  induction size with
  | zero => exact .nil
  | succ size inductionHypothesis =>
      rewrite [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ]
      exact .cons (aligned 0) (inductionHypothesis _ _ (fun index => aligned index.succ))

/-- The paired occurrence words have the original increasing endpoint alignment. -/
theorem aligned (cell : Fin 2) (saved : Refined.State cell) :
    List.Forall₂ (fun first last : Box => last.xLower = mapAbscissa cell first.xLower ∧
      last.xUpper = mapAbscissa cell first.xUpper ∧ last.yLower = first.yLower ∧ last.yUpper = first.yUpper)
      ((pairs cell saved).map (fun pair => pair.1.box)) ((pairs cell saved).map Prod.snd) := by
  change List.Forall₂ _
    ((List.ofFn (fun index : Fin saved.val.bank.samples.length =>
      (sample cell saved index, imageSubbox cell (sample cell saved index).box
        (sample_refines cell saved index)))).map (fun pair => pair.1.box))
    ((List.ofFn (fun index : Fin saved.val.bank.samples.length =>
      (sample cell saved index, imageSubbox cell (sample cell saved index).box
        (sample_refines cell saved index)))).map Prod.snd)
  rewrite [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn]
  exact aligned_ofFn cell _ _ (fun index => imageSubbox_coordinates cell _ (sample_refines cell saved index))

/-- The actual endpoint secant is computed from each retained source sample's box. -/
private def secant (cell : Fin 2) (sample : Area.Sample (sourceConnection cell)) : Rational :=
  1 / ((1 + sample.box.xLower) * (1 + sample.box.xUpper))

/-- Each mapped occurrence belongs to the original target image box. -/
private theorem images_refine (cell : Fin 2) (saved : Refined.State cell)
    (piece : Box) (member : piece ∈ (pairs cell saved).map Prod.snd) : piece.Refines (imageBox cell) := by
  obtain ⟨pair, pairMember, original⟩ := Map.mem_map.mp member
  obtain ⟨index, equal⟩ := OfFn.Basic.mem_ofFn.mp pairMember
  rewrite [← original, ← equal]
  exact imageSubbox_refines cell _ (sample_refines cell saved index)

/-- The actual source box word and the ordered image word retain their endpoint alignment. -/
private theorem aligned_sources (cell : Fin 2) (saved : Refined.State cell) :
    List.Forall₂ (fun first last : Box => last.xLower = mapAbscissa cell first.xLower ∧
      last.xUpper = mapAbscissa cell first.xUpper ∧ last.yLower = first.yLower ∧ last.yUpper = first.yUpper)
      (saved.val.bank.samples.map Area.Sample.box) ((pairs cell saved).map Prod.snd) := by
  have actual := aligned cell saved
  have original : (pairs cell saved).map (fun pair => pair.1.box) =
      saved.val.bank.samples.map Area.Sample.box :=
    (Map.map_map Area.Sample.box Prod.fst (pairs cell saved)).symm.trans
      (congrArg (List.map Area.Sample.box) (pair_sources cell saved))
  rewrite [original] at actual
  exact actual

/-- The original endpoint secant at each retained occurrence is positive. -/
theorem secant_positive (cell : Fin 2) (saved : Refined.State cell)
    (index : Fin saved.val.bank.samples.length) :
    0 < (1 : Rational) / ((1 + (sample cell saved index).box.xLower) *
      (1 + (sample cell saved index).box.xUpper)) :=
  imageSubbox_secant_positive _ (sample_refines cell saved index)

/-- The original endpoint secant has reciprocal square at most sixteen.

Both endpoint denominator bounds are evaluated on the same retained source
occurrence. The ceiling is independent of the target request and its depth.
-/
theorem secant_inverse_sq_le (cell : Fin 2) (saved : Refined.State cell)
    (index : Fin saved.val.bank.samples.length) :
    ((1 : Rational) / ((1 + (sample cell saved index).box.xLower) *
      (1 + (sample cell saved index).box.xUpper)))⁻¹ ^ 2 ≤ 16 := by
  let small := (sample cell saved index).box
  have within := sample_refines cell saved index
  have lowerInside : box.Contains ⟨small.xLower, small.yLower⟩ :=
    within.contains ⟨le_rfl, small.x_valid, le_rfl, small.y_valid⟩
  have upperInside : box.Contains ⟨small.xUpper, small.yLower⟩ :=
    within.contains ⟨small.x_valid, le_rfl, le_rfl, small.y_valid⟩
  have lower := map_denominator_bounds ⟨small.xLower, small.yLower⟩ lowerInside
  have upper := map_denominator_bounds ⟨small.xUpper, small.yLower⟩ upperInside
  have firstNonnegative : 0 ≤ 1 + small.xLower := (by decide : (0 : Rational) ≤ 1).trans lower.1
  have lastNonnegative : 0 ≤ 1 + small.xUpper := (by decide : (0 : Rational) ≤ 1).trans upper.1
  have productNonnegative := Arithmetic.mul_nonneg_direct firstNonnegative lastNonnegative
  have productUpper : (1 + small.xLower) * (1 + small.xUpper) ≤ 4 :=
    (Arithmetic.mul_le_mul_direct lower.2 upper.2 lastNonnegative (by decide)).trans_eq (by decide)
  have secantPositive := secant_positive cell saved index
  have productPositive := Arithmetic.mul_pos_direct
    ((by decide : (0 : Rational) < 1).trans_le lower.1)
    ((by decide : (0 : Rational) < 1).trans_le upper.1)
  have inverse : ((1 : Rational) / ((1 + small.xLower) * (1 + small.xUpper)))⁻¹ =
      (1 + small.xLower) * (1 + small.xUpper) := by
    apply Fraction.Field.mul_right_cancel_of_ne secantPositive.ne'
    have cancel := Fraction.Field.div_mul_cancel_of_ne 1
      ((1 + small.xLower) * (1 + small.xUpper)) productPositive.ne'
    exact (Fraction.Field.inv_mul_cancel _ secantPositive.ne').trans
      (cancel.symm.trans (by ring1))
  change ((1 : Rational) / ((1 + small.xLower) * (1 + small.xUpper)))⁻¹ ^ 2 ≤ 16
  rewrite [inverse]
  exact (Arithmetic.pow_le_pow_direct productNonnegative productUpper 2).trans_eq (by decide)

/-- The genuine Jacobian at a point of a retained source occurrence has square at most one. -/
theorem jacobian_sq_le_one (cell : Fin 2) (saved : Refined.State cell)
    (index : Fin saved.val.bank.samples.length) (point : Point Rational)
    (inside : (sample cell saved index).box.Contains ⟨point.x, point.y⟩) :
    (expressions.get cell).determinant.eval (Point.environment point) ^ 2 ≤ 1 := by
  have whole := (sample_refines cell saved index).contains inside
  have denominator := (map_denominator_bounds point whole).1
  have positive : 0 < 1 + point.x := (by decide : (0 : Rational) < 1).trans_le denominator
  have floor : (1 : Rational) ≤ (1 + point.x) ^ 2 :=
    (show (1 : Rational) = 1 ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) denominator 2)
  have upper : (expressions.get cell).determinant.eval (Point.environment point) ≤ 1 := by
    rewrite [map_determinant cell point whole]
    exact (Field.div_le_div_of_nonneg_left_direct (by decide : (0 : Rational) ≤ 1)
      (by decide : (0 : Rational) < 1) floor).trans_eq (by decide)
  have nonnegative := (determinant_positive cell ⟨point.x, point.y⟩ whole).le
  exact (Arithmetic.pow_le_pow_direct nonnegative upper 2).trans_eq (by decide)

/-- The original Jacobian and secant defect is paid by twice the retained source span. -/
theorem secant_defect_sq_le (cell : Fin 2) (saved : Refined.State cell)
    (index : Fin saved.val.bank.samples.length) (point : Point Rational)
    (inside : (sample cell saved index).box.Contains ⟨point.x, point.y⟩) :
    ((expressions.get cell).determinant.eval (Point.environment point) -
      1 / ((1 + (sample cell saved index).box.xLower) *
        (1 + (sample cell saved index).box.xUpper))) ^ 2 ≤
      2 ^ 2 * (sample cell saved index).span ^ 2 := by
  let sample := sample cell saved index
  have actual := imageSubbox_secant_error_sq cell sample.box (sample_refines cell saved index)
    ⟨point.x, point.y⟩ inside
  have span : sample.box.widthX ≤ sample.span := by
    rewrite [Area.Sample.span_original]
    exact (show sample.box.widthX = sample.box.widthX + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) sample.box.widthY_nonneg)
  have bound := Arithmetic.pow_le_pow_direct sample.box.widthX_nonneg span 2
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct bound (by decide : (0 : Rational) ≤ 2 ^ 2)
  exact (show _ = (1 / ((1 + sample.box.xLower) * (1 + sample.box.xUpper)) -
      (expressions.get cell).determinant.eval (Point.environment point)) ^ 2 by ring1).trans_le
    (actual.trans ((show (2 * sample.box.widthX) ^ 2 = 2 ^ 2 * sample.box.widthX ^ 2 by ring1).trans_le paid))

/-- The image occurrence retains the original sample's cached content weight. -/
theorem image_weight (cell : Fin 2) (saved : Refined.State cell)
    (index : Fin saved.val.bank.samples.length) :
    Content.boxContent (imageSubbox cell (sample cell saved index).box (sample_refines cell saved index)) =
      (1 / ((1 + (sample cell saved index).box.xLower) * (1 + (sample cell saved index).box.xUpper))) *
        (sample cell saved index).weight := by
  rewrite [(sample cell saved index).weight_original]
  exact (imageSubbox_content cell _ (sample_refines cell saved index)).trans (by ring1)

/-- Each actual paired endpoint secant is nonzero and preserves its own cached weight. -/
private theorem pair_secant_and_weight (cell : Fin 2) (saved : Refined.State cell)
    (pair : Area.Sample (sourceConnection cell) × Box) (member : pair ∈ pairs cell saved) :
    secant cell pair.1 ≠ 0 ∧ Content.boxContent pair.2 = secant cell pair.1 * pair.1.weight := by
  obtain ⟨index, original⟩ := OfFn.Basic.mem_ofFn.mp member
  rewrite [← original]
  exact ⟨(secant_positive cell saved index).ne', image_weight cell saved index⟩

/-- Every actual pair has the explicit inverse-secant ceiling. -/
private theorem pair_inverse_paid (cell : Fin 2) (saved : Refined.State cell)
    (pair : Area.Sample (sourceConnection cell) × Box) (member : pair ∈ pairs cell saved) :
    (secant cell pair.1)⁻¹ ^ 2 ≤ 16 := by
  obtain ⟨index, original⟩ := OfFn.Basic.mem_ofFn.mp member
  rewrite [← original]
  exact secant_inverse_sq_le cell saved index

/-- A positive overlap with the independently retained target occurrence has an actual map preimage. -/
theorem overlap (cell : Fin 2) (saved : Refined.State cell) (targetSaved : Target.State cell)
    (index : Fin saved.val.bank.samples.length)
    (targetIndex : Fin targetSaved.val.bank.samples.length)
    (positive : 0 < PreparedRectangleOverlap.content
      (imageSubbox cell (sample cell saved index).box (sample_refines cell saved index))
      (targetSaved.val.bank.samples[targetIndex.val]'targetIndex.isLt).box) :
    let target := (targetSaved.val.bank.samples[targetIndex.val]'targetIndex.isLt).box
    let point := overlapPoint (imageSubbox cell (sample cell saved index).box (sample_refines cell saved index)) target
    (sample cell saved index).box.Contains (inversePoint cell point) ∧ target.Contains point ∧
      (maps.get cell).eval ⟨(inversePoint cell point).re, (inversePoint cell point).im⟩ = ⟨point.re, point.im⟩ :=
  overlap_preimage cell (sample cell saved index).box
    (targetSaved.val.bank.samples[targetIndex.val]'targetIndex.isLt).box
    (sample_refines cell saved index) positive

/-- The independently requested target occurrence is read at its actual list index. -/
private def targetSample (cell : Fin 2) (targetSaved : Target.State cell)
    (index : Fin targetSaved.val.bank.samples.length) :=
  targetSaved.val.bank.samples[index.val]'index.isLt

/-- The actual overlap's source point is the original rational inverse of the common image point. -/
private def overlapSource (cell : Fin 2) (saved : Refined.State cell) (targetSaved : Target.State cell)
    (index : Fin saved.val.bank.samples.length)
    (targetIndex : Fin targetSaved.val.bank.samples.length) : Point Rational :=
  let image := imageSubbox cell (sample cell saved index).box (sample_refines cell saved index)
  let point := inversePoint cell (overlapPoint image (targetSample cell targetSaved targetIndex).box)
  ⟨point.re, point.im⟩

/-- Positive overlap places that original inverse point in the same retained source occurrence. -/
private theorem overlap_source_inside (cell : Fin 2) (saved : Refined.State cell) (targetSaved : Target.State cell)
    (index : Fin saved.val.bank.samples.length)
    (targetIndex : Fin targetSaved.val.bank.samples.length)
    (positive : 0 < PreparedRectangleOverlap.content
      (imageSubbox cell (sample cell saved index).box (sample_refines cell saved index))
      (targetSample cell targetSaved targetIndex).box) :
    (sample cell saved index).box.Contains
      ⟨(overlapSource cell saved targetSaved index targetIndex).x,
        (overlapSource cell saved targetSaved index targetIndex).y⟩ :=
  (overlap cell saved targetSaved index targetIndex positive).1

/-- The original map is admitted at the actual source preimage of a positive overlap. -/
private theorem overlapMapAdmission (cell : Fin 2) (saved : Refined.State cell) (targetSaved : Target.State cell)
    (index : Fin saved.val.bank.samples.length)
    (targetIndex : Fin targetSaved.val.bank.samples.length)
    (positive : 0 < PreparedRectangleOverlap.content
      (imageSubbox cell (sample cell saved index).box (sample_refines cell saved index))
      (targetSample cell targetSaved targetIndex).box) :
    (expressions.get cell).Admitted (overlapSource cell saved targetSaved index targetIndex) :=
  map_admitted cell (overlapSource cell saved targetSaved index targetIndex)
    ((sample_refines cell saved index).contains
      (overlap_source_inside cell saved targetSaved index targetIndex positive))

/-- The overlap retains the original map's numeric differential and inverse at that same source point. -/
private def overlapDifferential (cell : Fin 2) (saved : Refined.State cell) (targetSaved : Target.State cell)
    (index : Fin saved.val.bank.samples.length)
    (targetIndex : Fin targetSaved.val.bank.samples.length)
    (positive : 0 < PreparedRectangleOverlap.content
      (imageSubbox cell (sample cell saved index).box (sample_refines cell saved index))
      (targetSample cell targetSaved targetIndex).box) :=
  RationalMap.Differential.ofPoint (expressions.get cell) (overlapSource cell saved targetSaved index targetIndex)
    (overlapMapAdmission cell saved targetSaved index targetIndex positive)

/-- The mapped overlap point lies in the actual independently requested target occurrence. -/
private theorem overlap_target_inside (cell : Fin 2) (saved : Refined.State cell) (targetSaved : Target.State cell)
    (index : Fin saved.val.bank.samples.length)
    (targetIndex : Fin targetSaved.val.bank.samples.length)
    (positive : 0 < PreparedRectangleOverlap.content
      (imageSubbox cell (sample cell saved index).box (sample_refines cell saved index))
      (targetSample cell targetSaved targetIndex).box) :
    (targetSample cell targetSaved targetIndex).box.Contains
      ⟨(overlapDifferential cell saved targetSaved index targetIndex positive).image.x,
        (overlapDifferential cell saved targetSaved index targetIndex positive).image.y⟩ := by
  have actual := overlap cell saved targetSaved index targetIndex positive
  have image := (overlapDifferential cell saved targetSaved index targetIndex positive).image_eq
  rewrite [image]
  dsimp only [overlapSource, targetSample]
  rewrite [actual.2.2]
  exact actual.2.1

/-- The original target metric is admitted at the same mapped overlap point. -/
private theorem overlapTargetAdmission (cell : Fin 2) (saved : Refined.State cell) (targetSaved : Target.State cell)
    (index : Fin saved.val.bank.samples.length)
    (targetIndex : Fin targetSaved.val.bank.samples.length)
    (positive : 0 < PreparedRectangleOverlap.content
      (imageSubbox cell (sample cell saved index).box (sample_refines cell saved index))
      (targetSample cell targetSaved targetIndex).box) :
    metric.Admitted (overlapDifferential cell saved targetSaved index targetIndex positive).image :=
  Target.admitted cell (overlapDifferential cell saved targetSaved index targetIndex positive).image
    ((targetSaved.val.conditions (targetSample cell targetSaved targetIndex)
      (List.getElem_mem targetIndex.isLt)).1.contains
        (overlap_target_inside cell saved targetSaved index targetIndex positive))

/-- The target curvature chain is constructed at the actual independently admitted overlap image. -/
private def overlapTargetValues (cell : Fin 2) (saved : Refined.State cell) (targetSaved : Target.State cell)
    (index : Fin saved.val.bank.samples.length)
    (targetIndex : Fin targetSaved.val.bank.samples.length)
    (positive : 0 < PreparedRectangleOverlap.content
      (imageSubbox cell (sample cell saved index).box (sample_refines cell saved index))
      (targetSample cell targetSaved targetIndex).box) :=
  Curvature.Values.ofExpressions connectionExpressions
    (overlapDifferential cell saved targetSaved index targetIndex positive).image
    (overlapTargetAdmission cell saved targetSaved index targetIndex positive)

/-- The original pullback metric is admitted at the same source overlap point. -/
private theorem overlapSourceAdmission (cell : Fin 2) (saved : Refined.State cell) (targetSaved : Target.State cell)
    (index : Fin saved.val.bank.samples.length)
    (targetIndex : Fin targetSaved.val.bank.samples.length)
    (positive : 0 < PreparedRectangleOverlap.content
      (imageSubbox cell (sample cell saved index).box (sample_refines cell saved index))
      (targetSample cell targetSaved targetIndex).box) :
    (pulled cell).source.Admitted (overlapSource cell saved targetSaved index targetIndex) :=
  source_admitted cell (overlapSource cell saved targetSaved index targetIndex)
    ((sample_refines cell saved index).contains
      (overlap_source_inside cell saved targetSaved index targetIndex positive))

/-- The source curvature chain belongs to the original pullback at the same overlap preimage. -/
private def overlapSourceValues (cell : Fin 2) (saved : Refined.State cell) (targetSaved : Target.State cell)
    (index : Fin saved.val.bank.samples.length)
    (targetIndex : Fin targetSaved.val.bank.samples.length)
    (positive : 0 < PreparedRectangleOverlap.content
      (imageSubbox cell (sample cell saved index).box (sample_refines cell saved index))
      (targetSample cell targetSaved targetIndex).box) :=
  Curvature.Values.ofExpressions (sourceConnection cell) (overlapSource cell saved targetSaved index targetIndex)
    (overlapSourceAdmission cell saved targetSaved index targetIndex positive)

/-- The same saved third-derivative bank is read at the overlap differential. -/
private def overlapThirdValues (cell : Fin 2) (saved : Refined.State cell) (targetSaved : Target.State cell)
    (index : Fin saved.val.bank.samples.length)
    (targetIndex : Fin targetSaved.val.bank.samples.length)
    (positive : 0 < PreparedRectangleOverlap.content
      (imageSubbox cell (sample cell saved index).box (sample_refines cell saved index))
      (targetSample cell targetSaved targetIndex).box) :=
  RationalMap.ThirdDerivatives.Values.ofPoint (third cell)
    (overlapDifferential cell saved targetSaved index targetIndex positive)

/-- A source occurrence has positive span from its retained stage payment. -/
private theorem source_span_positive (cell : Fin 2) (saved : Refined.State cell)
    (index : Fin saved.val.bank.samples.length) : 0 < (sample cell saved index).span :=
  (saved.val.stageAllowance_positive (Refined.allowance_positive cell)).trans_le
    (saved.val.stageAllowance_le_span (sample cell saved index) (List.getElem_mem index.isLt))

/-- The original target determinant bound gives a positive stage allowance. -/
private theorem target_allowance_positive (cell : Fin 2) : 0 < Target.allowance cell := by
  apply Area.Bank.On.rationalAllowance_positive (Target.determinantNumerator cell) 1
  · rewrite [Target.determinantNumerator_original]
    exact (Sparse.Bounds.nonnegative Target.determinant.numerator (imageBox cell).coordinateSqBound
      (imageBox cell).coordinateSqBound_nonneg).1
  · decide

/-- An independently requested target occurrence has positive span from its own stage payment. -/
private theorem target_span_positive (cell : Fin 2) (targetSaved : Target.State cell)
    (index : Fin targetSaved.val.bank.samples.length) :
    0 < (targetSample cell targetSaved index).span :=
  (targetSaved.val.stageAllowance_positive (target_allowance_positive cell)).trans_le
    (targetSaved.val.stageAllowance_le_span (targetSample cell targetSaved index)
      (List.getElem_mem index.isLt))

/-- The overlap bracket starts at a stage no earlier than either independent sample stage. -/
private def overlapCandidateStage (cell : Fin 2) (saved : Refined.State cell) (targetSaved : Target.State cell)
    (index : Fin saved.val.bank.samples.length)
    (targetIndex : Fin targetSaved.val.bank.samples.length) : Nat :=
  Nat.max (sample cell saved index).stage (targetSample cell targetSaved targetIndex).stage

/-- Construct the candidate for the overlap values at the two original stage floors. -/
private def overlapCandidate (cell : Fin 2) (saved : Refined.State cell) (targetSaved : Target.State cell)
    (index : Fin saved.val.bank.samples.length)
    (targetIndex : Fin targetSaved.val.bank.samples.length)
    (positive : 0 < PreparedRectangleOverlap.content
      (imageSubbox cell (sample cell saved index).box (sample_refines cell saved index))
      (targetSample cell targetSaved targetIndex).box) :=
  SquareRootBracket.KernelApproximation.sqrtBracket
    (Area.target (overlapTargetValues cell saved targetSaved index targetIndex positive))
    (overlapCandidateStage cell saved targetSaved index targetIndex)

/-- A positive overlap at a paired position uses that same source occurrence and image. -/
private theorem pair_overlap_positive (cell : Fin 2) (saved : Refined.State cell) (targetSaved : Target.State cell)
    (index : Fin (pairs cell saved).length) (targetIndex : Fin targetSaved.val.bank.samples.length)
    (positive : 0 < PreparedRectangleOverlap.content ((pairs cell saved)[index.val]'index.isLt).2
      (targetSample cell targetSaved targetIndex).box) :
    0 < PreparedRectangleOverlap.content
      (imageSubbox cell (sample cell saved (sourceIndex cell saved index)).box
        (sample_refines cell saved (sourceIndex cell saved index)))
      (targetSample cell targetSaved targetIndex).box := by
  rewrite [pair_at cell saved index] at positive
  exact positive

/-- The finite two-width rate uses the original whole-box factors and initial-bank widths. -/
@[expose] def rateBound (cell : Fin 2) (source : Refined.State cell) (target : Target.State cell) : Rational :=
  3 * (Content.boxContent (imageBox cell)) ^ 2 * 16 *
    (((factor cell / 2 - 1) + 2 ^ 2 *
      ((Target.gaussianNumerator cell).value / 1 *
        ((Target.determinantNumerator cell).value / 1 + 1 + PreparedBoxPartitions.span (imageBox cell)))) *
      ((rootSample cell).span / (physical cell).bank.bound.width) ^ 2 * source.val.bank.bound.width ^ 2 +
    1 * (Target.factor cell / 2 - 1) *
      ((Target.rootSample cell).span / (Target.physical cell).bank.bound.width) ^ 2 * target.val.bank.bound.width ^ 2)

/-- The actual whole-box coefficient multiplying the source bank's squared width. -/
@[expose] def sourceRateCoefficient (cell : Fin 2) : Rational :=
  3 * (Content.boxContent (imageBox cell)) ^ 2 * 16 *
    ((factor cell / 2 - 1) + 2 ^ 2 *
      ((Target.gaussianNumerator cell).value / 1 *
        ((Target.determinantNumerator cell).value / 1 + 1 + PreparedBoxPartitions.span (imageBox cell)))) *
    ((rootSample cell).span / (physical cell).bank.bound.width) ^ 2

/-- The actual whole-box coefficient multiplying the target bank's squared width. -/
@[expose] def targetRateCoefficient (cell : Fin 2) : Rational :=
  3 * (Content.boxContent (imageBox cell)) ^ 2 * 16 * (Target.factor cell / 2 - 1) *
    ((Target.rootSample cell).span / (Target.physical cell).bank.bound.width) ^ 2

/-- The two-width rate has the original source and target coefficients in their respective positions. -/
theorem rateBound_coefficients (cell : Fin 2) (source : Refined.State cell) (target : Target.State cell) :
    rateBound cell source target = sourceRateCoefficient cell * source.val.bank.bound.width ^ 2 +
      targetRateCoefficient cell * target.val.bank.bound.width ^ 2 := by
  unfold rateBound sourceRateCoefficient targetRateCoefficient
  ring1

/-- A nonnegative finite weight dominates both actual rate coefficients and all four radius payments. -/
@[expose] def selectionWeight (cell : Fin 2) : Rational :=
  2 * (54 + 2 * (max (sourceRateCoefficient cell) 0 + max (targetRateCoefficient cell) 0))

/-- The comparison weight is nonnegative for each original cell. -/
theorem selectionWeight_nonnegative (cell : Fin 2) : 0 ≤ selectionWeight cell := by
  unfold selectionWeight
  have first : (0 : Rational) ≤ max (sourceRateCoefficient cell) 0 := Basic.le_max_right _ _
  have second : (0 : Rational) ≤ max (targetRateCoefficient cell) 0 := Basic.le_max_right _ _
  have sum : (0 : Rational) ≤ max (sourceRateCoefficient cell) 0 + max (targetRateCoefficient cell) 0 :=
    (show (0 : Rational) = 0 + 0 by decide).trans_le (Arithmetic.add_le_add_direct first second)
  have product := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) sum
  have total : (0 : Rational) ≤ 54 + 2 *
      (max (sourceRateCoefficient cell) 0 + max (targetRateCoefficient cell) 0) :=
    (show (0 : Rational) = 0 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Fraction.Cast.Order.natCast_pos_direct (n := 54) (by decide)).le product)
  exact Arithmetic.mul_nonneg_direct (by decide) total

/-- Choose a positive squared-error allowance from the actual finite comparison weight. -/
@[expose] def selectionAllowance (cell : Fin 2) (tolerance : Rational) : Rational :=
  Budget.Weighted.allowance tolerance (selectionWeight cell)

/-- A positive tolerance gives a positive allowance for every independent request. -/
theorem selectionAllowance_positive (cell : Fin 2) (tolerance : Rational) (positive : 0 < tolerance) :
    0 < selectionAllowance cell tolerance :=
  Budget.Weighted.allowance_positive positive (selectionWeight_nonnegative cell)

/-- The actual finite comparison weight pays strictly less than the requested tolerance. -/
theorem selectionAllowance_paid (cell : Fin 2) (tolerance : Rational) (positive : 0 < tolerance) :
    selectionWeight cell * selectionAllowance cell tolerance < tolerance :=
  Budget.Weighted.mul_allowance_lt positive (selectionWeight_nonnegative cell)

/-- Six actual nonnegative error payments bounded by one allowance obey the finite comparison weight. -/
private theorem selection_weight_bound (cell : Fin 2) (allowance sourceWidth targetWidth
    sourceModel sourceOutput targetModel targetOutput : Rational)
    (sourceWidthNonnegative : 0 ≤ sourceWidth) (targetWidthNonnegative : 0 ≤ targetWidth)
    (sourceWidthPaid : sourceWidth ≤ allowance) (targetWidthPaid : targetWidth ≤ allowance)
    (sourceModelPaid : sourceModel ≤ allowance) (sourceOutputPaid : sourceOutput ≤ allowance)
    (targetModelPaid : targetModel ≤ allowance) (targetOutputPaid : targetOutput ≤ allowance) :
    2 * (16 * (sourceModel + sourceOutput) + 4 * sourceWidth +
      2 * (sourceRateCoefficient cell * sourceWidth + targetRateCoefficient cell * targetWidth) +
      (8 * (targetModel + targetOutput) + 2 * targetWidth)) ≤ selectionWeight cell * allowance := by
  let first := max (sourceRateCoefficient cell) 0
  let second := max (targetRateCoefficient cell) 0
  have firstNonnegative : 0 ≤ first := Basic.le_max_right _ _
  have secondNonnegative : 0 ≤ second := Basic.le_max_right _ _
  have firstPaid : sourceRateCoefficient cell * sourceWidth ≤ first * allowance :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_left _ _) sourceWidthNonnegative).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct sourceWidthPaid firstNonnegative)
  have secondPaid : targetRateCoefficient cell * targetWidth ≤ second * allowance :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_left _ _) targetWidthNonnegative).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct targetWidthPaid secondNonnegative)
  have sourceRadii := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct sourceModelPaid sourceOutputPaid) (by decide : (0 : Rational) ≤ 16)
  have targetRadii := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct targetModelPaid targetOutputPaid) (by decide : (0 : Rational) ≤ 8)
  have sourceBank := Arithmetic.mul_le_mul_of_nonneg_left_direct sourceWidthPaid (by decide : (0 : Rational) ≤ 4)
  have targetBank := Arithmetic.mul_le_mul_of_nonneg_left_direct targetWidthPaid (by decide : (0 : Rational) ≤ 2)
  have rates := Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct firstPaid secondPaid)
    (by decide : (0 : Rational) ≤ 2)
  have combined := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct sourceRadii sourceBank) rates)
      (Arithmetic.add_le_add_direct targetRadii targetBank)) (by decide : (0 : Rational) ≤ 2)
  exact combined.trans_eq (by change _ = (2 * (54 + 2 * (first + second))) * allowance; ring1)

/-- The original source bank and further independent target request obey their explicit two-width rate.

The two states retain their separate source and target requests and their
ordered occurrences. The finite rate is computed from the original whole-box
coefficient caches and the actual two initial widths.
-/
theorem requested_rate (cell : Fin 2) (source : Refined.State cell) (targetWidth : Rational)
    (targetPositive : 0 < targetWidth) :
    let target := (Target.requested cell targetWidth targetPositive).last
    (source.val.bank.signed - target.val.bank.signed) ^ 2 ≤ rateBound cell source target := by
  let target := (Target.requested cell targetWidth targetPositive).last
  obtain ⟨sourceDepth, sourceOriginal⟩ := source_boxes cell source
  let targetDepth := (Target.firstRequest cell).steps + (Target.laterRequest cell).steps +
    (Target.requested cell targetWidth targetPositive).steps
  let point := fun (i : Fin (pairs cell source).length) (j : Fin target.val.bank.samples.length) =>
    overlapSource cell source target (sourceIndex cell source i) j
  have pointPositive (i : Fin (pairs cell source).length) (j : Fin target.val.bank.samples.length)
      (positive : 0 < PreparedRectangleOverlap.content ((pairs cell source)[i.val]'i.isLt).2
        (targetSample cell target j).box) := pair_overlap_positive cell source target i j positive
  let admission := fun i j positive => overlapMapAdmission cell source target (sourceIndex cell source i) j
    (pointPositive i j positive)
  let data := fun i j positive => overlapDifferential cell source target (sourceIndex cell source i) j
    (pointPositive i j positive)
  let sourceAdmission := fun i j positive => overlapSourceAdmission cell source target (sourceIndex cell source i) j
    (pointPositive i j positive)
  let targetAdmission := fun i j positive =>
    overlapTargetAdmission cell source target (sourceIndex cell source i) j
    (pointPositive i j positive)
  let sourceValues := fun i j positive => overlapSourceValues cell source target (sourceIndex cell source i) j
    (pointPositive i j positive)
  let targetValues := fun i j positive => overlapTargetValues cell source target (sourceIndex cell source i) j
    (pointPositive i j positive)
  change (source.val.bank.signed - target.val.bank.signed) ^ 2 ≤ rateBound cell source target
  unfold rateBound
  refine Area.Bank.On.Reachable.mapped_increasing_density_rate_sq_le_of_rational
    (pulled cell) box (imageBox cell) (determinant cell) (gaussian cell) Target.determinant Target.gaussian
    (determinantNumerator cell) (determinantDenominator cell) (gaussianNumerator cell) (gaussianDenominator cell)
    (Target.determinantNumerator cell) (Target.determinantDenominator cell)
    (Target.gaussianNumerator cell) (Target.gaussianDenominator cell)
    (determinantNumerator_original cell) (determinantDenominator_original cell)
    (gaussianNumerator_original cell) (gaussianDenominator_original cell)
    (Target.determinantNumerator_original cell) (Target.determinantDenominator_original cell)
    (Target.gaussianNumerator_original cell) (Target.gaussianDenominator_original cell)
    1 1 (1 / 4) 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (readings cell) (Target.readings cell) (denominator_floors cell) (Target.denominator_floors cell)
    (fun point admitted values inside => (source_metric_floor cell point inside).trans_eq
      (congrArg (fun form => form.determinant) values.data.form_eq).symm)
    (Target.metric_floor cell) (source_admitted cell) (Target.admitted cell)
    (local_bounds cell).2 (Target.local_bounds cell).2 (physical cell) (Target.physical cell) source target
    (rootSample cell).span (Target.rootSample cell).span (physical_uniform cell) (Target.physical_uniform cell)
    (physical_width_positive cell) (Target.physical_width_positive cell)
    sourceDepth targetDepth (mapAbscissa cell) id ((pairs cell source).map Prod.snd) (pairs cell source)
    (pair_sources cell source) rfl sourceOriginal (target_requested_boxes cell targetWidth targetPositive)
    (aligned_sources cell source) (imageBox_map_endpoints cell) (images_refine cell source) (secant cell)
    (fun pair member => (pair_secant_and_weight cell source pair member).1)
    (fun pair member => (pair_secant_and_weight cell source pair member).2)
    (fun i j _ => point i j) admission data sourceAdmission targetAdmission sourceValues targetValues
    (third cell)
    (fun i j positive => overlapThirdValues cell source target (sourceIndex cell source i) j
      (pointPositive i j positive))
    (fun i j positive => by
      rewrite [pair_at cell source i]
      exact overlap_source_inside cell source target (sourceIndex cell source i) j (pointPositive i j positive))
    (fun i j positive => overlap_target_inside cell source target (sourceIndex cell source i) j
      (pointPositive i j positive))
    (fun i => by
      rewrite [pair_at cell source i]
      exact source_span_positive cell source (sourceIndex cell source i))
    (fun j => target_span_positive cell target j)
    (fun i j _ => overlapCandidateStage cell source target (sourceIndex cell source i) j)
    (fun i j positive => overlapCandidate cell source target (sourceIndex cell source i) j
      (pointPositive i j positive))
    (fun i j _ => by
      rewrite [pair_at cell source i]
      exact Purelib.Data.Nat.Order.le_max_left _ _)
    (fun i j _ => Purelib.Data.Nat.Order.le_max_right _ _)
    (fun i j positive => Area.Sample.pullbackBracket (data i j positive) (pulled cell) (targetValues i j positive)
      ((pairs cell source)[i.val]'i.isLt).1 (targetSample cell target j)
      (by rewrite [pair_at cell source i]; exact source_span_positive cell source (sourceIndex cell source i))
      (target_span_positive cell target j) (overlapCandidateStage cell source target (sourceIndex cell source i) j)
      (overlapCandidate cell source target (sourceIndex cell source i) j (pointPositive i j positive)))
    (fun _ _ _ => rfl)
    (fun i j positive => by
      rewrite [(data i j positive).factor_original]
      have inside := (sample_refines cell source (sourceIndex cell source i)).contains
        (overlap_source_inside cell source target (sourceIndex cell source i) j (pointPositive i j positive))
      exact Arithmetic.mul_pos_direct (by decide) (determinant_positive cell
        ⟨(point i j).x, (point i j).y⟩ inside))
    (fun _ _ => 1) (fun i _ => 2 * ((pairs cell source)[i.val]'i.isLt).1.span)
    (fun i j positive => by
      rewrite [(data i j positive).factor_original]
      exact jacobian_sq_le_one cell source (sourceIndex cell source i) (point i j)
        (overlap_source_inside cell source target (sourceIndex cell source i) j (pointPositive i j positive)))
    (fun i j positive => by
      rewrite [pair_at cell source i, (data i j positive).factor_original]
      have actual := secant_defect_sq_le cell source (sourceIndex cell source i) (point i j)
        (overlap_source_inside cell source target (sourceIndex cell source i) j (pointPositive i j positive))
      exact (show _ = ((expressions.get cell).determinant.eval (Point.environment (point i j)) -
        secant cell (sample cell source (sourceIndex cell source i))) ^ 2 by ring1).trans_le
        (actual.trans_eq (by ring1)))
    16 1 2 (by decide) (by decide) (pair_inverse_paid cell source)
    (fun _ _ => Basic.le_refl 1) (fun _ _ => (Basic.le_refl _).trans_eq (by ring1))

/-- The paid source output compares with the negative signed total of the independently requested target bank.

Both requests and the source output ball are the original returned objects.
The retained finite rate pays their physical-bank discrepancy; the source
program and ball radii and source-bank width remain separate error terms.
-/
theorem requested_output_rate (cell : Fin 2) (saved : Refined.State cell)
    (width sourceAccuracy outputAccuracy targetWidth : Rational)
    (widthPositive : 0 < width) (sourcePositive : 0 < sourceAccuracy)
    (outputPositive : 0 < outputAccuracy) (targetPositive : 0 < targetWidth) :
    let source := Refined.requested cell saved width sourceAccuracy outputAccuracy
      widthPositive sourcePositive outputPositive
    let target := (Target.requested cell targetWidth targetPositive).last
    Norm.Basic.normSq (source.2.ball.center - ⟨-target.val.bank.signed, 0⟩) ≤
      16 * (source.2.selected.2.2.val.radiusSq + source.2.ball.radiusSq) +
        4 * source.1.last.val.bank.bound.width ^ 2 + 2 * rateBound cell source.1.last target := by
  let source := Refined.requested cell saved width sourceAccuracy outputAccuracy
    widthPositive sourcePositive outputPositive
  let target := (Target.requested cell targetWidth targetPositive).last
  have sourceError := Refined.requested_signed_error cell saved width sourceAccuracy outputAccuracy
    widthPositive sourcePositive outputPositive
  have physical : Norm.Basic.normSq
      ((⟨-source.1.last.val.bank.signed, 0⟩ : Canonical) - ⟨-target.val.bank.signed, 0⟩) ≤
        rateBound cell source.1.last target := by
    change (-source.1.last.val.bank.signed - -target.val.bank.signed) ^ 2 + (0 - 0 : Rational) ^ 2 ≤ _
    exact (show _ = (source.1.last.val.bank.signed - target.val.bank.signed) ^ 2 by ring1).trans_le
      (requested_rate cell source.1.last targetWidth targetPositive)
  have triangle := Norm.Bounds.normSq_sub_le_via source.2.ball.center
    (⟨-source.1.last.val.bank.signed, 0⟩ : Canonical) (⟨-target.val.bank.signed, 0⟩ : Canonical)
  exact triangle.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct sourceError physical) (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1))

/-- The original source output and independently constructed target output obey their actual finite comparison.

The intermediate point is the negative signed total of the same independently
requested target bank. Both output balls, preparations, physical requests and
the mapped bank rate remain the values returned by their respective producers.
-/
theorem requested_outputs_rate (cell : Fin 2) (saved : Refined.State cell)
    (width sourceAccuracy outputAccuracy targetWidth targetModelAccuracy targetOutputAccuracy : Rational)
    (widthPositive : 0 < width) (sourcePositive : 0 < sourceAccuracy) (outputPositive : 0 < outputAccuracy)
    (targetPositive : 0 < targetWidth) (targetModelPositive : 0 < targetModelAccuracy)
    (targetOutputPositive : 0 < targetOutputAccuracy) :
    let source := Refined.requested cell saved width sourceAccuracy outputAccuracy
      widthPositive sourcePositive outputPositive
    let target := Target.requestedReading cell targetWidth targetModelAccuracy targetOutputAccuracy
      targetPositive targetModelPositive targetOutputPositive
    Norm.Basic.normSq (source.2.ball.center - target.2.ball.center) ≤
      2 * (16 * (source.2.selected.2.2.val.radiusSq + source.2.ball.radiusSq) +
        4 * source.1.last.val.bank.bound.width ^ 2 + 2 * rateBound cell source.1.last target.1.last +
        (8 * (target.2.prepared.radiusSq + target.2.ball.radiusSq) +
          2 * target.1.last.val.bank.bound.width ^ 2)) := by
  let source := Refined.requested cell saved width sourceAccuracy outputAccuracy
    widthPositive sourcePositive outputPositive
  let target := Target.requestedReading cell targetWidth targetModelAccuracy targetOutputAccuracy
    targetPositive targetModelPositive targetOutputPositive
  let middle : Canonical := ⟨-target.1.last.val.bank.signed, 0⟩
  have sourceError := requested_output_rate cell saved width sourceAccuracy outputAccuracy targetWidth
    widthPositive sourcePositive outputPositive targetPositive
  have targetError := Target.reading_signed_error cell target.1.last targetModelAccuracy targetOutputAccuracy
    targetModelPositive targetOutputPositive
  have reversed := (Norm.Bounds.normSq_sub_symm middle target.2.ball.center).trans_le targetError
  have triangle := Norm.Bounds.normSq_sub_le_via source.2.ball.center middle target.2.ball.center
  exact triangle.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct sourceError reversed) (by decide : (0 : Rational) ≤ 2))

/-- A positive finite width request whose square is below the selected squared-error allowance. -/
@[expose] def selectionWidth (cell : Fin 2) (tolerance : Rational) : Rational :=
  Request.Square.gapTarget (selectionAllowance cell tolerance)

/-- Each selected bank width is requested at a strictly positive finite target. -/
theorem selectionWidth_positive (cell : Fin 2) (tolerance : Rational) (positive : 0 < tolerance) :
    0 < selectionWidth cell tolerance :=
  Request.Square.gapTarget_pos (selectionAllowance_positive cell tolerance positive)

/-- The selected source observation retains the original source request and output at the chosen finite budgets. -/
@[expose]
def selectedSource (cell : Fin 2) (saved : Refined.State cell) (tolerance : Rational) (positive : 0 < tolerance) :=
  Refined.requested cell saved (selectionWidth cell tolerance) (selectionAllowance cell tolerance)
    (selectionAllowance cell tolerance) (selectionWidth_positive cell tolerance positive)
    (selectionAllowance_positive cell tolerance positive) (selectionAllowance_positive cell tolerance positive)

/-- The selected independent target observation retains its original target request and output. -/
@[expose] def selectedTarget (cell : Fin 2) (tolerance : Rational) (positive : 0 < tolerance) :=
  Target.requestedReading cell (selectionWidth cell tolerance) (selectionAllowance cell tolerance)
    (selectionAllowance cell tolerance) (selectionWidth_positive cell tolerance positive)
    (selectionAllowance_positive cell tolerance positive) (selectionAllowance_positive cell tolerance positive)

/-- Every positive tolerance selects actual independent source and target observations within that squared error.

The width requests use a rational gap target, and the four preparation and
output requests use the allowance computed from the original two finite rate
coefficients. All bounds are paid by the observations and banks returned by
those requests; no global integral identity is assumed.
-/
theorem selected_outputs_close (cell : Fin 2) (saved : Refined.State cell)
    (tolerance : Rational) (positive : 0 < tolerance) :
    let source := selectedSource cell saved tolerance positive
    let target := selectedTarget cell tolerance positive
    Norm.Basic.normSq (source.2.ball.center - target.2.ball.center) < tolerance := by
  let allowance := selectionAllowance cell tolerance
  let width := selectionWidth cell tolerance
  have allowancePositive : 0 < allowance := selectionAllowance_positive cell tolerance positive
  have widthPositive : 0 < width := selectionWidth_positive cell tolerance positive
  let source := selectedSource cell saved tolerance positive
  let target := selectedTarget cell tolerance positive
  have sourceWidth : source.1.last.val.bank.bound.width < width :=
    Refined.requested_width cell saved width allowance allowance widthPositive allowancePositive allowancePositive
  have targetWidth : target.1.last.val.bank.bound.width < width :=
    Target.requested_width cell width widthPositive
  have sourceSquare : source.1.last.val.bank.bound.width ^ 2 ≤ allowance :=
    (Request.Square.square_lt_target_of_gap_lt
      source.1.last.val.bank.bound.width_nonneg allowancePositive sourceWidth).le
  have targetSquare : target.1.last.val.bank.bound.width ^ 2 ≤ allowance :=
    (Request.Square.square_lt_target_of_gap_lt
      target.1.last.val.bank.bound.width_nonneg allowancePositive targetWidth).le
  have sourceModel : source.2.selected.2.2.val.radiusSq ≤ allowance :=
    (Refined.preparation_accurate cell source.1.last allowance allowancePositive).le
  have sourceOutput : source.2.ball.radiusSq ≤ allowance :=
    (Refined.outputBall_accurate cell allowance allowancePositive).le
  have targetModel : target.2.prepared.radiusSq ≤ allowance :=
    (Target.preparation_accurate cell target.1.last allowance allowancePositive).le
  have targetOutput : target.2.ball.radiusSq ≤ allowance :=
    (Target.outputBall_accurate cell allowance allowancePositive).le
  have comparison := requested_outputs_rate cell saved width allowance allowance width allowance allowance
    widthPositive allowancePositive allowancePositive widthPositive allowancePositive allowancePositive
  change Norm.Basic.normSq (source.2.ball.center - target.2.ball.center) ≤ _ at comparison
  rewrite (config := {transparency := .default}) [rateBound_coefficients] at comparison
  have payment := selection_weight_bound cell allowance
    (source.1.last.val.bank.bound.width ^ 2) (target.1.last.val.bank.bound.width ^ 2)
    source.2.selected.2.2.val.radiusSq source.2.ball.radiusSq target.2.prepared.radiusSq target.2.ball.radiusSq
    (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _) sourceSquare targetSquare
    sourceModel sourceOutput targetModel targetOutput
  exact (comparison.trans payment).trans_lt (selectionAllowance_paid cell tolerance positive)

/-- A selected allowance never exceeds its original positive tolerance. -/
private theorem selectionAllowance_le (cell : Fin 2) (tolerance : Rational) (positive : 0 < tolerance) :
    selectionAllowance cell tolerance ≤ tolerance := by
  let weight := selectionWeight cell
  have denominatorPositive : 0 < weight + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (selectionWeight_nonnegative cell) (by decide)
  apply (Field.div_le_iff_pos denominatorPositive).mpr
  have product := Arithmetic.mul_nonneg_direct positive.le (selectionWeight_nonnegative cell)
  have added := Arithmetic.add_le_add_direct (Basic.le_refl tolerance) product
  have identity : tolerance + 0 = tolerance := by ring1
  have expansion : tolerance + tolerance * weight = tolerance * (weight + 1) := by ring1
  exact identity.symm.trans_le (added.trans_eq expansion)

/-- A sampled witness compares with an independently requested ball of the same coherent output.

The two states remain independent. Their actual radii and refinements pay
for the change of branch, while the displayed witness stays at its original
sample index. -/
private theorem sample_center_bound (original : Name.Coherent.CoherentNamed)
    (state : original.name.process.State) (target : Rational) (positive : 0 < target)
    (paid : (original.name.process.ball state).radiusSq ≤ target)
    (index : Nat) (small : Process.Sampling.refinementTarget index ≤ target) :
    Norm.Basic.normSq ((Name.Sampling.approximation original.name).sample index -
      (original.name.process.ball state).center) ≤ 78 * target := by
  let sampled := Process.Sampling.stateAt original.name.process original.name.state index
  let ball := original.name.process.ball sampled
  let payment := Coherent.Additive.Sum.centerPayment original sampled state ball
    (original.name.process.ball state) rfl rfl target positive
  have centers := payment.paid
  rewrite [payment.residual_eq, payment.bound_eq] at centers
  have sampleRadius : ball.radiusSq ≤ target :=
    (Process.Sampling.stateAt_accurate original.name.process original.name.state index).le.trans small
  have close : Norm.Basic.normSq (ball.center - (original.name.process.ball state).center) ≤ 38 * target := by
    calc
      _ ≤ 2 * (ball.radiusSq + 2 * (8 * target + (original.name.process.ball state).radiusSq)) := centers
      _ ≤ 2 * (target + 2 * (8 * target + target)) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct sampleRadius
            (Arithmetic.mul_le_mul_of_nonneg_left_direct
              (Arithmetic.add_le_add_direct (Basic.le_refl _) paid) (by decide))) (by decide)
      _ = 38 * target := by ring1
  have inside := original.name.process.possible_inside
    (Process.Sampling.witnessAt_possible original.name.process original.name.state index)
  change Norm.Basic.normSq ((Name.Sampling.approximation original.name).sample index - ball.center) ≤
    ball.radiusSq at inside
  have combined := (Norm.Bounds.normSq_sub_le_via
    ((Name.Sampling.approximation original.name).sample index) ball.center
    (original.name.process.ball state).center).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (inside.trans sampleRadius) close) (by decide))
  exact combined.trans_eq (by ring1)

/-- The original source programme and independent image-box programme have the same finite operational value.

The comparison selects the existing physical requests and their paid output
balls. Coherent refinements connect those actual balls to the original sampled
names; the two programmes and their cached owners remain unchanged. -/
def outputs_equivalent (cell : Fin 2) (saved : Refined.State cell) :
    Equivalence.NamedEquivalent (areaOutputs.get cell).name (Target.output cell).name where
  compare := by
    intro leftStart rightStart target positive
    let weight : Rational := 472
    have weightNonnegative : 0 ≤ weight :=
      (Fraction.Cast.Order.natCast_pos_direct (n := 472) (by decide)).le
    let small : Rational := Budget.Weighted.allowance target weight
    have smallPositive : 0 < small := Budget.Weighted.allowance_positive positive weightNonnegative
    let source := selectedSource cell saved small smallPositive
    let targetReading := selectedTarget cell small smallPositive
    let leftIndex := Search.firstQuarterBelow 1 leftStart small
    let rightIndex := Search.firstQuarterBelow 1 rightStart small
    refine ⟨leftIndex, rightIndex, Search.firstQuarterBelow_ge 1 leftStart small,
      Search.firstQuarterBelow_ge 1 rightStart small, ?_⟩
    intro leftLater rightLater leftOrder rightOrder
    have leftSmall : Process.Sampling.refinementTarget leftLater ≤ small :=
      (quarterRadius_antitone (by decide) leftOrder).trans
        (Search.firstQuarterBelow_accurate 1 (by decide) leftStart small smallPositive).le
    have rightSmall : Process.Sampling.refinementTarget rightLater ≤ small :=
      (quarterRadius_antitone (by decide) rightOrder).trans
        (Search.firstQuarterBelow_accurate 1 (by decide) rightStart small smallPositive).le
    have allowance := selectionAllowance_le cell small smallPositive
    have sourceRadius : source.2.ball.radiusSq ≤ small :=
      (Refined.outputBall_accurate cell (selectionAllowance cell small)
        (selectionAllowance_positive cell small smallPositive)).le.trans allowance
    have targetRadius : targetReading.2.ball.radiusSq ≤ small :=
      (Target.outputBall_accurate cell (selectionAllowance cell small)
        (selectionAllowance_positive cell small smallPositive)).le.trans allowance
    have leftClose := sample_center_bound (areaOutputs.get cell) source.2.state small smallPositive
      sourceRadius leftLater leftSmall
    have rightClose := sample_center_bound (Target.output cell) targetReading.2.state small smallPositive
      targetRadius rightLater rightSmall
    have centers := selected_outputs_close cell saved small smallPositive
    change Norm.Basic.normSq (source.2.ball.center - targetReading.2.ball.center) < small at centers
    have rightReversed := (Norm.Bounds.normSq_sub_symm _ _).trans_le rightClose
    have inner := (Norm.Bounds.normSq_sub_le_via source.2.ball.center
      targetReading.2.ball.center ((Name.Sampling.approximation (Target.output cell).name).sample rightLater)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct centers.le rightReversed) (by decide))
    have outer := (Norm.Bounds.normSq_sub_le_via
      ((Name.Sampling.approximation (areaOutputs.get cell).name).sample leftLater)
      source.2.ball.center ((Name.Sampling.approximation (Target.output cell).name).sample rightLater)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct leftClose inner) (by decide))
    have bound : (2 : Rational) * (78 * small + 2 * (small + 78 * small)) < target := by
      have expanded : (2 : Rational) * (78 * small + 2 * (small + 78 * small)) = weight * small := by
        dsimp only [weight]
        ring1
      exact expanded.trans_lt (Budget.Weighted.mul_allowance_lt positive weightNonnegative)
    exact outer.trans_lt bound

/-- The comparison has the original source programme output as its left endpoint. -/
def program_outputs_equivalent (cell : Fin 2) :
    Equivalence.NamedEquivalent (areaPrograms.get cell).output.name (Target.program cell).output.name := by
  have compared := outputs_equivalent cell (Refined.initial cell)
  rewrite [area_output_original, Target.output_original] at compared
  exact compared

end MappedOccurrences

end Purelib.Examples.RationalFunctions.MappedBoxSewing.AreaComparison
