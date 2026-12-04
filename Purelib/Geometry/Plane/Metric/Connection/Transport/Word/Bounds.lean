module

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word
import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Refinement
import Purelib.Data.Gaussian.Norm.Product
import Purelib.Algebra.Quadratic.Pair.Norm.Product
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Curve.Differential

/-!
# Paid refinement of actual finite connection-step words

The original quotient and secant bounds derive each retained occurrence's
rotation error. Original unit-factor product stability then pays the same
ordered word, using its actual count and separately cached products.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat hiding Interval
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric renaming Gram → GramForm
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Integration.Partition (Interval)
open Purelib.Data.List
open Conformal

/-- The actual local fourth/sixth-order squared rotation error paid by original quotient and secant certificates. -/
@[expose] def refinementBound (width floor secantBound valueBound : Rational) : Rational :=
  8 * ((width / 4) ^ 2 * (width / 2) ^ 2 * (secantBound / (floor * floor)) +
    (width / 2) ^ 2 * (width / 4) ^ 4 * (valueBound / floor) ^ 3)

/-- Positive original quotient bounds make the actual fourth/sixth-order refinement allowance nonnegative. -/
theorem refinementBound_nonnegative (width floor secantBound valueBound : Rational)
    (floorPositive : 0 < floor) (secantNonnegative : 0 ≤ secantBound) (valueNonnegative : 0 ≤ valueBound) :
    0 ≤ refinementBound width floor secantBound valueBound := by
  have fourth : 0 ≤ (width / 4) ^ 4 :=
    (Arithmetic.pow_nonneg_direct (Arithmetic.sq_nonneg_direct (width / 4)) 2).trans_eq (by ring1)
  exact Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.add_le_add_direct
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct (width / 4))
        (Arithmetic.sq_nonneg_direct (width / 2)))
      (Field.div_nonneg_direct secantNonnegative
        (Arithmetic.mul_nonneg_direct floorPositive.le floorPositive.le)))
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct (width / 2)) fourth)
      (Arithmetic.pow_nonneg_direct (Field.div_nonneg_direct valueNonnegative floorPositive.le) 3)))

/-- An actual occurrence's coarse/two-child rotation error follows from its genuine physical metric comparison.

The initial scale is the original positive metric reading. Cancelling its
positive square in the original physical quadrance comparison derives this
unit-factor error from the actual supplied quotient/secant certificates.
-/
theorem Entry.refinement_le {scale : RationalFunction 2} {map : RationalMap}
    {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
    (entry : Entry scale path source)
    (startDomain : Step.Domain scale map entry.interval.start)
    (middleDomain : Step.Domain scale map (Interval.midpoint entry.interval))
    (finishDomain : Step.Domain scale map entry.interval.finish)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational)
    (secant : expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate (Interval.midpoint entry.interval))
      (Gaussian.Cast.Path.ofCoordinate entry.interval.start) floor secantBound)
    (startValue : expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate entry.interval.start) floor valueBound)
    (middleValue : expression.ValueBounds
      (Gaussian.Cast.Path.ofCoordinate (Interval.midpoint entry.interval)) floor valueBound) :
    (entry.rotation - entry.refine.1.rotation * entry.refine.2.rotation).normSq ≤
      refinementBound (entry.interval.finish - entry.interval.start) floor secantBound valueBound := by
  have finish_eq : entry.interval.start + (entry.interval.finish - entry.interval.start) = entry.interval.finish := by
    ring1
  have midpoint_eq : Interval.midpoint entry.interval =
      entry.interval.start + (entry.interval.finish - entry.interval.start) / 2 := by
    calc
      _ = entry.interval.start + (Interval.midpoint entry.interval - entry.interval.start) := by ring1
      _ = _ := congrArg (entry.interval.start + ·) (Interval.midpoint_widths entry.interval).1
  have finishDomain' : Step.Domain scale map (entry.interval.start +
      (entry.interval.finish - entry.interval.start)) := finish_eq.symm ▸ finishDomain
  have paid := entry.values.refinement_uniform_le
    (span := entry.interval.finish - entry.interval.start) entry.values entry.refine.2.values path source
    startDomain middleDomain finishDomain' midpoint_eq rfl rfl rfl expression original
    floor secantBound valueBound secant startValue middleValue
  dsimp only at paid
  rewrite [entry.values.composition_quadrance entry.values entry.refine.2.values _
    middleDomain finishDomain' rfl, finish_eq] at paid
  have position : (entry.rotation - entry.refine.1.rotation * entry.refine.2.rotation).normSq =
      ((Step.rotation (Square.curveAngular scale source entry.interval.start) entry.interval.start).point
          entry.interval.finish -
        (Step.rotation (Square.curveAngular scale source entry.interval.start) entry.interval.start).point
          (Interval.midpoint entry.interval) *
        (Step.rotation (Square.curveAngular scale source (Interval.midpoint entry.interval))
          (Interval.midpoint entry.interval)).point entry.interval.finish).normSq := by
    dsimp only [Entry.rotation]
    rewrite [entry.values.rotation_eq, entry.refine.1.values.rotation_eq, entry.refine.2.values.rotation_eq]
    rfl
  rewrite [position]
  apply Arithmetic.le_of_mul_le_mul_right_direct
    (c := (scale.eval (Point.environment (map.eval ⟨entry.interval.start, 0⟩))) ^ 2) _
    (Arithmetic.pow_pos_direct startDomain.2.2 2)
  calc
    _ = (scale.eval (Point.environment (map.eval ⟨entry.interval.start, 0⟩))) ^ 2 * _ :=
      Fraction.Field.mul_comm _ _
    _ ≤ _ := paid
    _ = _ := by dsimp only [refinementBound]; ring1

/-- The genuine refinement allowance is monotone in nonnegative original interval width. -/
theorem refinementBound_mono {width larger floor secantBound valueBound : Rational}
    (widthNonnegative : 0 ≤ width) (widthLe : width ≤ larger) (floorPositive : 0 < floor)
    (secantNonnegative : 0 ≤ secantBound) (valueNonnegative : 0 ≤ valueBound) :
    refinementBound width floor secantBound valueBound ≤ refinementBound larger floor secantBound valueBound := by
  have halfNonnegative := Field.div_nonneg_direct widthNonnegative (show (0 : Rational) ≤ 2 by decide)
  have quarterNonnegative := Field.div_nonneg_direct widthNonnegative (show (0 : Rational) ≤ 4 by decide)
  have halves := Arithmetic.pow_le_pow_direct halfNonnegative
    (Field.divide_mono widthLe (show (0 : Rational) < 2 by decide)) 2
  have quarters := Arithmetic.pow_le_pow_direct quarterNonnegative
    (Field.divide_mono widthLe (show (0 : Rational) < 4 by decide)) 2
  have fourths := Arithmetic.pow_le_pow_direct quarterNonnegative
    (Field.divide_mono widthLe (show (0 : Rational) < 4 by decide)) 4
  have secantScale := Field.div_nonneg_direct secantNonnegative
    (Arithmetic.mul_nonneg_direct floorPositive.le floorPositive.le)
  have valueScale := Arithmetic.pow_nonneg_direct
    (Field.div_nonneg_direct valueNonnegative floorPositive.le) 3
  have first := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_direct quarters halves (Arithmetic.sq_nonneg_direct _)
      (Arithmetic.sq_nonneg_direct _)) secantScale
  have second := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_direct halves fourths
      (Arithmetic.pow_nonneg_direct quarterNonnegative 4) (Arithmetic.sq_nonneg_direct _)) valueScale
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct first second) (show (0 : Rational) ≤ 8 by decide)

/-- Actual coarse and refined word products have a count-squared paid error from original cell certificates.

The fine inventory equation is the actual parent-to-child construction law.
Original whole-interval domains and finite polynomial bounds derive every
local comparison, and the original ordered unit-product theorem assembles
them. The conclusion is never a field or an input hypothesis.
-/
theorem Bank.refinement_rotation_le {scale : RationalFunction 2} {map : RationalMap}
    {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
    (coarse fine : Bank scale path source) (originalFine : fine.entries = Bank.refineEntries coarse.entries)
    (lower upper width : Rational)
    (within : ∀ entry ∈ coarse.entries, entry.interval.Within lower upper)
    (widths : ∀ entry ∈ coarse.entries, entry.interval.finish - entry.interval.start ≤ width)
    (domain : ∀ time, lower ≤ time → time ≤ upper → Step.Domain scale map time)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (floorPositive : 0 < floor)
    (secantNonnegative : 0 ≤ secantBound) (valueNonnegative : 0 ≤ valueBound)
    (secants : ∀ first second, lower ≤ first → first ≤ upper → lower ≤ second → second ≤ upper →
      expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate first) (Gaussian.Cast.Path.ofCoordinate second)
        floor secantBound)
    (values : ∀ time, lower ≤ time → time ≤ upper →
      expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate time) floor valueBound) :
    (coarse.cached.rotationProduct - fine.cached.rotationProduct).normSq ≤
      (coarse.entries.length : Rational) * ((coarse.entries.length : Rational) *
        refinementBound width floor secantBound valueBound) := by
  rewrite [coarse.cached.rotationProduct_eq, coarse.cached.rotationFactors_eq,
    Bank.refined_rotationProduct_eq coarse fine originalFine]
  apply Gaussian.Norm.Product.normSq_prod_map_sub_le coarse.entries Entry.rotation
    (fun entry => entry.refine.1.rotation * entry.refine.2.rotation) _
    (fun entry _ => entry.rotation_normSq)
    (fun entry _ => by rewrite [Canonical.normSq_mul, entry.refine.1.rotation_normSq,
      entry.refine.2.rotation_normSq]; rfl)
  intro entry member
  have parent := within entry member
  have middle := parent.midpoint
  have localBound := entry.refinement_le
    (domain entry.interval.start parent.1 (parent.2.1.trans parent.2.2))
    (domain (Interval.midpoint entry.interval) middle.1 middle.2)
    (domain entry.interval.finish (parent.1.trans parent.2.1) parent.2.2)
    expression original floor secantBound valueBound
    (secants _ _ middle.1 middle.2 parent.1 (parent.2.1.trans parent.2.2))
    (values _ parent.1 (parent.2.1.trans parent.2.2)) (values _ middle.1 middle.2)
  exact localBound.trans (refinementBound_mono (Arithmetic.sub_nonneg_direct parent.2.1)
    (widths entry member) floorPositive secantNonnegative valueNonnegative)

/-- The endpoint metric measures actual physical words by their same retained normalized product difference.

Both supplied original interval inventories chain the same original
endpoints. Their physical factor products telescope by those actual chains;
the original positive endpoint scale gives the exact metric cancellation.
-/
theorem Bank.difference_quadrance {scale : RationalFunction 2} {map : RationalMap}
    {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
    (coarse fine : Bank scale path source) (start finish : Rational)
    (coarseIntervals fineIntervals : List Interval)
    (coarseOriginal : coarseIntervals = coarse.entries.map Entry.interval)
    (fineOriginal : fineIntervals = fine.entries.map Entry.interval)
    (coarseChain : Interval.Chain start finish coarseIntervals)
    (fineChain : Interval.Chain start finish fineIntervals)
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (coarseDomains : ∀ entry ∈ coarse.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish)
    (fineDomains : ∀ entry ∈ fine.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    let difference := coarse.cached.physicalProduct - fine.cached.physicalProduct
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨finish, 0⟩)).quadrance
      ⟨difference.re, difference.im⟩ =
        (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 *
          (coarse.cached.rotationProduct - fine.cached.rotationProduct).normSq := by
  have coarseReading := coarse.physicalProduct_chain start finish coarseIntervals coarseOriginal coarseChain
    startDomain finishDomain coarseDomains
  have fineReading := fine.physicalProduct_chain start finish fineIntervals fineOriginal fineChain
    startDomain finishDomain fineDomains
  have difference : coarse.cached.physicalProduct - fine.cached.physicalProduct =
      (⟨scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨finish, 0⟩)), 0⟩ : Canonical) *
        (coarse.cached.rotationProduct - fine.cached.rotationProduct) := by
    rewrite [coarseReading, fineReading]
    ring1
  dsimp only
  rewrite [difference, Gram.quadrance, Field.Conformal.formAt, RationalFunction.eval_mul]
  dsimp only [Gram.pairing, Gram.ofCoefficients, Gram.ofMatrix]
  have nonzero := finishDomain.2.2.ne'
  generalize factor_eq : scale.eval (Point.environment (map.eval ⟨finish, 0⟩)) = factor at nonzero ⊢
  have cancel := Fraction.Field.mul_inv_cancel factor nonzero
  generalize position_eq : coarse.cached.rotationProduct - fine.cached.rotationProduct = position
  simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 * position.normSq *
        ((factor * factor⁻¹) * (factor * factor⁻¹)) := by
      dsimp only [Canonical.normSq]
      ring1
    _ = _ := by rewrite [cancel]; ring1

namespace Quadratic

/-- The genuine parameter-valued fourth/sixth-order payment for the same original interval and quotient bounds. -/
@[expose] def refinementBound (determinant width floor secantBound valueBound : Rational) : Rational :=
  8 * determinant * ((width / 4) ^ 2 * (width / 2) ^ 2 * (secantBound / (floor * floor)) +
    determinant ^ 2 * ((width / 2) ^ 2 * (width / 4) ^ 4 * (valueBound / floor) ^ 3))

/-- Parameter one gives the complete original scalar refinement allowance. -/
theorem refinementBound_one (width floor secantBound valueBound : Rational) :
    refinementBound 1 width floor secantBound valueBound =
      Word.refinementBound width floor secantBound valueBound := by
  dsimp only [refinementBound, Word.refinementBound]
  ring1

/-- Increasing a nonnegative original width increases the positive-parameter refinement payment. -/
theorem refinementBound_mono {determinant width larger floor secantBound valueBound : Rational}
    (positive : 0 < determinant) (widthNonnegative : 0 ≤ width) (widthLe : width ≤ larger)
    (floorPositive : 0 < floor) (secantNonnegative : 0 ≤ secantBound) (valueNonnegative : 0 ≤ valueBound) :
    refinementBound determinant width floor secantBound valueBound ≤
      refinementBound determinant larger floor secantBound valueBound := by
  have halfNonnegative := Field.div_nonneg_direct widthNonnegative (show (0 : Rational) ≤ 2 by decide)
  have quarterNonnegative := Field.div_nonneg_direct widthNonnegative (show (0 : Rational) ≤ 4 by decide)
  have halves := Arithmetic.pow_le_pow_direct halfNonnegative
    (Field.divide_mono widthLe (show (0 : Rational) < 2 by decide)) 2
  have quarters := Arithmetic.pow_le_pow_direct quarterNonnegative
    (Field.divide_mono widthLe (show (0 : Rational) < 4 by decide)) 2
  have fourths := Arithmetic.pow_le_pow_direct quarterNonnegative
    (Field.divide_mono widthLe (show (0 : Rational) < 4 by decide)) 4
  have secantScale := Field.div_nonneg_direct secantNonnegative
    (Arithmetic.mul_nonneg_direct floorPositive.le floorPositive.le)
  have valueScale := Arithmetic.pow_nonneg_direct
    (Field.div_nonneg_direct valueNonnegative floorPositive.le) 3
  have first := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_direct quarters halves (Arithmetic.sq_nonneg_direct _)
      (Arithmetic.sq_nonneg_direct _)) secantScale
  have second := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_direct halves fourths
      (Arithmetic.pow_nonneg_direct quarterNonnegative 4) (Arithmetic.sq_nonneg_direct _)) valueScale
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct first (Arithmetic.mul_le_mul_of_nonneg_left_direct second
      (Arithmetic.sq_nonneg_direct determinant)))
    (Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 8 by decide) positive.le)

end Quadratic

/-- A retained fixed-Gram occurrence pays its actual coarse/two-child error from the original connection quotient.

The coefficient equation identifies the genuine supplied physical source,
not an error estimate. Original map/scale domains and the saved polynomial
secant and value certificates derive both frozen values and their variation.
The same retained rotation factory determines every factor in the conclusion.
-/
theorem Entry.quadratic_refinement_le {scale : RationalFunction 2} {map : RationalMap}
    {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
    {form : GramForm Rational} (positive : form.Positive) {coefficient : Rational → Rational}
    {normalizerFamily : Rational → RationalMap}
    (coefficientOriginal : coefficient = fun time => Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    (entry : Entry scale path source coefficient (Step.Gram.rotation form.determinant) normalizerFamily)
    (startDomain : Step.Domain scale map entry.interval.start)
    (middleDomain : Step.Domain scale map (Interval.midpoint entry.interval))
    (expression : RationalPolynomial) (original : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational)
    (secant : expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate (Interval.midpoint entry.interval))
      (Gaussian.Cast.Path.ofCoordinate entry.interval.start) floor secantBound)
    (startValue : expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate entry.interval.start) floor valueBound)
    (middleValue : expression.ValueBounds
      (Gaussian.Cast.Path.ofCoordinate (Interval.midpoint entry.interval)) floor valueBound) :
    ((⟨entry.rotation.re, entry.rotation.im⟩ : Pair Rational form.determinant) -
      (⟨entry.refine.1.rotation.re, entry.refine.1.rotation.im⟩ : Pair Rational form.determinant) *
        ⟨entry.refine.2.rotation.re, entry.refine.2.rotation.im⟩).norm ≤
      Quadratic.refinementBound form.determinant (entry.interval.finish - entry.interval.start)
        floor secantBound valueBound := by
  have midpoint : Interval.midpoint entry.interval =
      entry.interval.start + (entry.interval.finish - entry.interval.start) / 2 := by
    calc
      _ = entry.interval.start + (Interval.midpoint entry.interval - entry.interval.start) := by ring1
      _ = _ := congrArg (entry.interval.start + ·) (Interval.midpoint_widths entry.interval).1
  have startDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate entry.interval.start) :=
    original.symm ▸ Step.Gram.angularExpression_defined positive scale map _
      startDomain.1 startDomain.2.1 startDomain.2.2.ne'
  have middleDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate (Interval.midpoint entry.interval)) :=
    original.symm ▸ Step.Gram.angularExpression_defined positive scale map _
      middleDomain.1 middleDomain.2.1 middleDomain.2.2.ne'
  have startOriginal : expression.eval (Gaussian.Cast.Path.ofCoordinate entry.interval.start) =
      (⟨coefficient entry.interval.start, 0⟩ : Canonical) := by
    rewrite [original]
    exact (Step.Gram.angularExpression_eval positive scale path source _
      startDomain.1 startDomain.2.1 startDomain.2.2.ne').trans
        (congrArg (fun value => (⟨value, 0⟩ : Canonical))
          (congrFun coefficientOriginal entry.interval.start).symm)
  have middleOriginal : expression.eval (Gaussian.Cast.Path.ofCoordinate (Interval.midpoint entry.interval)) =
      (⟨coefficient (Interval.midpoint entry.interval), 0⟩ : Canonical) := by
    rewrite [original]
    exact (Step.Gram.angularExpression_eval positive scale path source _
      middleDomain.1 middleDomain.2.1 middleDomain.2.2.ne').trans
        (congrArg (fun value => (⟨value, 0⟩ : Canonical))
          (congrFun coefficientOriginal (Interval.midpoint entry.interval)).symm)
  have paid := Step.Gram.rotation_halves_uniform_le positive.2
    (coefficient entry.interval.start) (coefficient (Interval.midpoint entry.interval))
    entry.interval.start (entry.interval.finish - entry.interval.start) expression floor secantBound valueBound
    startDefined (midpoint ▸ middleDefined) startOriginal (midpoint ▸ middleOriginal)
    (midpoint ▸ secant) startValue (midpoint ▸ middleValue)
  have finish : entry.interval.start + (entry.interval.finish - entry.interval.start) = entry.interval.finish :=
    by ring1
  rewrite [finish, ← midpoint] at paid
  dsimp only [Entry.rotation]
  rewrite [entry.values.rotation_eq, entry.refine.1.values.rotation_eq, entry.refine.2.values.rotation_eq]
  exact paid

/-- The same actual quadratic rotation-product cache reads the ordered pair product of its retained occurrences. -/
theorem Bank.quadratic_rotationProduct_pair {scale : RationalFunction 2} {map : RationalMap}
    {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
    {coefficient : Rational → Rational} {normalizerFamily : Rational → RationalMap} {determinant : Rational}
    (bank : Bank scale path source coefficient (Step.Gram.rotation determinant) (Quadratic.multiply determinant)
      normalizerFamily) :
    (⟨bank.cached.rotationProduct.re, bank.cached.rotationProduct.im⟩ : Pair Rational determinant) =
      (bank.entries.map (fun entry => (⟨entry.rotation.re, entry.rotation.im⟩ : Pair Rational determinant))).prod := by
  rewrite [bank.cached.rotationProduct_eq, bank.cached.rotationFactors_eq]
  change (⟨(Quadratic.product determinant (bank.entries.map Entry.rotation)).re,
    (Quadratic.product determinant (bank.entries.map Entry.rotation)).im⟩ : Pair Rational determinant) = _
  rewrite [Quadratic.product_pair, Map.map_map]
  rfl

/-- Bisection groups each original adjacent pair without reordering its quadratic factors. -/
theorem quadratic_refined_product {scale : RationalFunction 2} {map : RationalMap}
    {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
    {coefficient : Rational → Rational} {normalizerFamily : Rational → RationalMap} {determinant : Rational} :
    ∀ entries : List (Entry scale path source coefficient (Step.Gram.rotation determinant) normalizerFamily),
      ((Bank.refineEntries entries).map
        (fun entry => (⟨entry.rotation.re, entry.rotation.im⟩ : Pair Rational determinant))).prod =
      (entries.map (fun entry =>
        (⟨entry.refine.1.rotation.re, entry.refine.1.rotation.im⟩ : Pair Rational determinant) *
          ⟨entry.refine.2.rotation.re, entry.refine.2.rotation.im⟩)).prod
  | [] => rfl
  | entry :: tail => by
      dsimp only [Bank.refineEntries, List.map]
      rewrite [List.prod_cons, List.prod_cons, List.prod_cons, quadratic_refined_product tail]
      exact (mul_assoc _ _ _).symm

/-- Genuine unit factors and original local payments control the same two retained quadratic word products.

The original fine-inventory equation groups only adjacent children of each
retained occurrence. It identifies no transport or scan order with another
word. Both product values are the supplied original cache operands; the
pair products below are erased algebraic readbacks of those same operands.
-/
private theorem Bank.quadratic_product_difference_le {scale : RationalFunction 2} {map : RationalMap}
    {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
    {coefficient : Rational → Rational}
    {normalizerFamily : Rational → RationalMap} {determinant : Rational} (positive : 0 < determinant)
    (coarse fine : Bank scale path source coefficient (Step.Gram.rotation determinant)
      (Quadratic.multiply determinant) normalizerFamily)
    (originalFine : fine.entries = Bank.refineEntries coarse.entries) (bound : Rational)
    (localBound : ∀ entry ∈ coarse.entries,
      ((⟨entry.rotation.re, entry.rotation.im⟩ : Pair Rational determinant) -
        (⟨entry.refine.1.rotation.re, entry.refine.1.rotation.im⟩ : Pair Rational determinant) *
          ⟨entry.refine.2.rotation.re, entry.refine.2.rotation.im⟩).norm ≤ bound) :
    ((⟨coarse.cached.rotationProduct.re, coarse.cached.rotationProduct.im⟩ : Pair Rational determinant) -
      ⟨fine.cached.rotationProduct.re, fine.cached.rotationProduct.im⟩).norm ≤
      (coarse.entries.length : Rational) * ((coarse.entries.length : Rational) * bound) := by
  rewrite [coarse.quadratic_rotationProduct_pair, fine.quadratic_rotationProduct_pair,
    originalFine, quadratic_refined_product]
  apply Pair.Norm.Product.norm_prod_map_sub_le positive coarse.entries
    (fun entry => (⟨entry.rotation.re, entry.rotation.im⟩ : Pair Rational determinant))
    (fun entry => (⟨entry.refine.1.rotation.re, entry.refine.1.rotation.im⟩ : Pair Rational determinant) *
      ⟨entry.refine.2.rotation.re, entry.refine.2.rotation.im⟩) bound
    (fun entry _ => entry.quadratic_rotation_norm positive)
    (fun entry _ => by
      rewrite [Pair.norm_mul, entry.refine.1.quadratic_rotation_norm positive,
        entry.refine.2.quadratic_rotation_norm positive]
      rfl)
  exact localBound

/-- Actual fixed-Gram coarse and refined caches have the count-squared payment derived from their physical source.

The ordered original inventory, positive Gram determinant and genuine
map/scale domains derive all unit factors. The same retained parameter
expression and finite coefficient/secant certificates derive each local
error internally. No local or global desired transport bound is supplied.
-/
theorem Bank.quadratic_refinement_rotation_le {scale : RationalFunction 2} {map : RationalMap}
    {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
    {form : GramForm Rational} (positive : form.Positive) {coefficient : Rational → Rational}
    {normalizerFamily : Rational → RationalMap}
    (coefficientOriginal : coefficient = fun time => Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    (coarse fine : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Quadratic.multiply form.determinant) normalizerFamily)
    (originalFine : fine.entries = Bank.refineEntries coarse.entries) (lower upper width : Rational)
    (within : ∀ entry ∈ coarse.entries, entry.interval.Within lower upper)
    (widths : ∀ entry ∈ coarse.entries, entry.interval.finish - entry.interval.start ≤ width)
    (domain : ∀ time, lower ≤ time → time ≤ upper → Step.Domain scale map time)
    (expression : RationalPolynomial) (original : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (floorPositive : 0 < floor)
    (secantNonnegative : 0 ≤ secantBound) (valueNonnegative : 0 ≤ valueBound)
    (secants : ∀ first second, lower ≤ first → first ≤ upper → lower ≤ second → second ≤ upper →
      expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate first) (Gaussian.Cast.Path.ofCoordinate second)
        floor secantBound)
    (values : ∀ time, lower ≤ time → time ≤ upper →
      expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate time) floor valueBound) :
    ((⟨coarse.cached.rotationProduct.re, coarse.cached.rotationProduct.im⟩ : Pair Rational form.determinant) -
      ⟨fine.cached.rotationProduct.re, fine.cached.rotationProduct.im⟩).norm ≤
      (coarse.entries.length : Rational) * ((coarse.entries.length : Rational) *
        Quadratic.refinementBound form.determinant width floor secantBound valueBound) := by
  apply coarse.quadratic_product_difference_le positive.2 fine originalFine
  intro entry member
  have parent := within entry member
  have middle := parent.midpoint
  have paid := entry.quadratic_refinement_le positive coefficientOriginal
    (domain entry.interval.start parent.1 (parent.2.1.trans parent.2.2))
    (domain (Interval.midpoint entry.interval) middle.1 middle.2)
    expression original floor secantBound valueBound
    (secants _ _ middle.1 middle.2 parent.1 (parent.2.1.trans parent.2.2))
    (values _ parent.1 (parent.2.1.trans parent.2.2)) (values _ middle.1 middle.2)
  exact paid.trans (Quadratic.refinementBound_mono positive.2 (Arithmetic.sub_nonneg_direct parent.2.1)
    (widths entry member) floorPositive secantNonnegative valueNonnegative)

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Quadratic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order

/-- Actual positive determinant and quotient-bound data make the original quadratic refinement allowance nonnegative. -/
theorem refinementBound_nonnegative {determinant width floor secantBound valueBound : Rational}
    (positive : 0 < determinant) (floorPositive : 0 < floor)
    (secantNonnegative : 0 ≤ secantBound) (valueNonnegative : 0 ≤ valueBound) :
    0 ≤ refinementBound determinant width floor secantBound valueBound :=
  Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide) positive.le)
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct
          (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
        (Fraction.Order.Field.div_nonneg_direct secantNonnegative
          (Arithmetic.mul_nonneg_direct floorPositive.le floorPositive.le)))
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _)
        (Arithmetic.mul_nonneg_direct
          (Arithmetic.mul_nonneg_direct
            (Arithmetic.sq_nonneg_direct _)
            ((Arithmetic.sq_nonneg_direct ((width / 4) ^ 2)).trans_eq (by ring1)))
          (Arithmetic.pow_nonneg_direct
            (Fraction.Order.Field.div_nonneg_direct valueNonnegative floorPositive.le) 3))))

/-- The original expression floors and finite bounds give the squared-width angular residual scale. -/
@[expose] def angularScale (parameter floor secantBound valueBound : Rational) : Rational :=
  2 * parameter * (secantBound / (floor * floor) + parameter ^ 2 * (valueBound / floor) ^ 3 / 16)

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Quadratic

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat hiding Interval
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Integration.Partition (Interval)

/-- Actual coefficient-expression certificates pay the same retained quadratic step's two-child refinement.

The independent expression reads the supplied frozen coefficient at the
original start and midpoint. Its actual denominator, secant and value
certificates derive the rotation error without a fixed metric-shape equation.
-/
theorem Entry.quadratic_refinement_of_expression_le
    {scale : RationalFunction 2} {map : RationalMap}
    {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
    {coefficient : Rational → Rational}
    {normalizerFamily : Rational → RationalMap} {parameter : Rational} (positive : 0 < parameter)
    (entry : Entry scale path source coefficient (Step.Gram.rotation parameter) normalizerFamily)
    (expression : RationalPolynomial) (floor secantBound valueBound : Rational)
    (startDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate entry.interval.start))
    (middleDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate (Interval.midpoint entry.interval)))
    (startOriginal : expression.eval (Gaussian.Cast.Path.ofCoordinate entry.interval.start) =
      (⟨coefficient entry.interval.start, 0⟩ : Canonical))
    (middleOriginal : expression.eval (Gaussian.Cast.Path.ofCoordinate (Interval.midpoint entry.interval)) =
      (⟨coefficient (Interval.midpoint entry.interval), 0⟩ : Canonical))
    (secant : expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate (Interval.midpoint entry.interval))
      (Gaussian.Cast.Path.ofCoordinate entry.interval.start) floor secantBound)
    (startValue : expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate entry.interval.start) floor valueBound)
    (middleValue : expression.ValueBounds
      (Gaussian.Cast.Path.ofCoordinate (Interval.midpoint entry.interval)) floor valueBound) :
    ((⟨entry.rotation.re, entry.rotation.im⟩ : Pair Rational parameter) -
      (⟨entry.refine.1.rotation.re, entry.refine.1.rotation.im⟩ : Pair Rational parameter) *
        ⟨entry.refine.2.rotation.re, entry.refine.2.rotation.im⟩).norm ≤
      Quadratic.refinementBound parameter (entry.interval.finish - entry.interval.start)
        floor secantBound valueBound := by
  have midpoint : Interval.midpoint entry.interval =
      entry.interval.start + (entry.interval.finish - entry.interval.start) / 2 := by
    calc
      _ = entry.interval.start + (Interval.midpoint entry.interval - entry.interval.start) := by ring1
      _ = _ := congrArg (entry.interval.start + ·) (Interval.midpoint_widths entry.interval).1
  have paid := Step.Gram.rotation_halves_uniform_le positive
    (coefficient entry.interval.start) (coefficient (Interval.midpoint entry.interval))
    entry.interval.start (entry.interval.finish - entry.interval.start) expression floor secantBound valueBound
    startDefined (midpoint ▸ middleDefined) startOriginal (midpoint ▸ middleOriginal)
    (midpoint ▸ secant) startValue (midpoint ▸ middleValue)
  have finish : entry.interval.start + (entry.interval.finish - entry.interval.start) = entry.interval.finish :=
    by ring1
  rewrite [finish, ← midpoint] at paid
  dsimp only [Entry.rotation]
  rewrite [entry.values.rotation_eq, entry.refine.1.values.rotation_eq, entry.refine.2.values.rotation_eq]
  exact paid

/-- Actual coefficient tables pay the same ordered quadratic word and its retained adjacent-child refinement.

The original coarse and fine cache operands remain distinct. Their actual
inventory equation and unit quadratic factors assemble local expression
certificates before the count-squared payment; no desired word error is an input.
-/
theorem Bank.quadratic_refinement_of_expression_le
    {scale : RationalFunction 2} {map : RationalMap}
    {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
    {coefficient : Rational → Rational}
    {normalizerFamily : Rational → RationalMap} {parameter : Rational} (positive : 0 < parameter)
    (coarse fine : Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Quadratic.multiply parameter) normalizerFamily)
    (originalFine : fine.entries = Bank.refineEntries coarse.entries) (lower upper width : Rational)
    (within : ∀ entry ∈ coarse.entries, entry.interval.Within lower upper)
    (widths : ∀ entry ∈ coarse.entries, entry.interval.finish - entry.interval.start ≤ width)
    (expression : RationalPolynomial) (floor secantBound valueBound : Rational)
    (floorPositive : 0 < floor) (secantNonnegative : 0 ≤ secantBound) (valueNonnegative : 0 ≤ valueBound)
    (defined : ∀ time, lower ≤ time → time ≤ upper →
      expression.Defined (Gaussian.Cast.Path.ofCoordinate time))
    (coefficientOriginal : ∀ time, lower ≤ time → time ≤ upper →
      expression.eval (Gaussian.Cast.Path.ofCoordinate time) = (⟨coefficient time, 0⟩ : Canonical))
    (secants : ∀ first second, lower ≤ first → first ≤ upper → lower ≤ second → second ≤ upper →
      expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate first) (Gaussian.Cast.Path.ofCoordinate second)
        floor secantBound)
    (values : ∀ time, lower ≤ time → time ≤ upper →
      expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate time) floor valueBound) :
    ((⟨coarse.cached.rotationProduct.re, coarse.cached.rotationProduct.im⟩ : Pair Rational parameter) -
      ⟨fine.cached.rotationProduct.re, fine.cached.rotationProduct.im⟩).norm ≤
      (coarse.entries.length : Rational) * ((coarse.entries.length : Rational) *
        Quadratic.refinementBound parameter width floor secantBound valueBound) := by
  apply coarse.quadratic_product_difference_le positive fine originalFine
  intro entry member
  have parent := within entry member
  have middle := parent.midpoint
  have startUpper := parent.2.1.trans parent.2.2
  have paid := entry.quadratic_refinement_of_expression_le positive expression floor secantBound valueBound
    (defined _ parent.1 startUpper) (defined _ middle.1 middle.2)
    (coefficientOriginal _ parent.1 startUpper) (coefficientOriginal _ middle.1 middle.2)
    (secants _ _ middle.1 middle.2 parent.1 startUpper)
    (values _ parent.1 startUpper) (values _ middle.1 middle.2)
  exact paid.trans (Quadratic.refinementBound_mono positive (Arithmetic.sub_nonneg_direct parent.2.1)
    (widths entry member) floorPositive secantNonnegative valueNonnegative)

section AngularDefects

open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)

/-- The saved Cayley occurrence has its true angular defect bounded by its original coefficient expression.

The expression's actual two-point denominator and secant certificates
supply coefficient variation. The original rotation Differential and its
factory equation supply the formal angular jet; no residual is assumed.
-/
theorem Entry.quadratic_angular_defect_of_expression_le
    {scale : RationalFunction 2} {map : RationalMap} {path : RationalMap.Horizontal map 0}
    {source : path.curve.Differential} {coefficient : Rational → Rational}
    {normalizerFamily : Rational → RationalMap} {parameter : Rational}
    (positive : 0 < parameter) (entry : Entry scale path source coefficient (Step.Gram.rotation parameter)
      normalizerFamily)
    (circle : (Circle.quadratic parameter).Differential) (expression : RationalPolynomial)
    (floor secantBound : Rational) (time : Rational)
    (startDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate entry.interval.start))
    (timeDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate time))
    (startOriginal : expression.eval (Gaussian.Cast.Path.ofCoordinate entry.interval.start) =
      (⟨coefficient entry.interval.start, 0⟩ : Canonical))
    (timeOriginal : expression.eval (Gaussian.Cast.Path.ofCoordinate time) = (⟨coefficient time, 0⟩ : Canonical))
    (secant : expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate time)
      (Gaussian.Cast.Path.ofCoordinate entry.interval.start) floor secantBound) :
    ((⟨(entry.values.rotationDifferential.tangent time).re,
        (entry.values.rotationDifferential.tangent time).im⟩ : Pair Rational parameter) +
      (⟨0, coefficient time⟩ : Pair Rational parameter) *
        ⟨(entry.values.rotation.point time).re, (entry.values.rotation.point time).im⟩).norm ≤
      2 * parameter * ((time - entry.interval.start) ^ 2 * (secantBound / (floor * floor)) +
        parameter ^ 2 * coefficient entry.interval.start ^ 2 *
          (-coefficient entry.interval.start * (time - entry.interval.start) / 2) ^ 4) := by
  have kernel := expression.kernel_normSq_le _ _ timeDefined startDefined floor secantBound
    secant.1 secant.2.1 secant.2.2.1 secant.2.2.2
  have difference := expression.difference_normSq_le _ _ timeDefined startDefined _ kernel
  rewrite [timeOriginal, startOriginal] at difference
  have variation : (coefficient time - coefficient entry.interval.start) ^ 2 ≤
      (time - entry.interval.start) ^ 2 * (secantBound / (floor * floor)) := by
    change (coefficient time - coefficient entry.interval.start) *
      (coefficient time - coefficient entry.interval.start) + (0 - 0) * (0 - 0) ≤
      ((time - entry.interval.start) * (time - entry.interval.start) + (0 - 0) * (0 - 0)) * _ at difference
    exact (show _ = (coefficient time - coefficient entry.interval.start) *
      (coefficient time - coefficient entry.interval.start) + (0 - 0) * (0 - 0) by ring1).trans_le
        (difference.trans_eq (by ring1))
  have actual := Step.Gram.rotation_defect_le positive circle
    (coefficient entry.interval.start) entry.interval.start
    (entry.values.rotationDifferential.cast entry.values.rotation_eq) time (coefficient time) _ variation
  rewrite [Differential.cast_tangent] at actual
  rewrite [← congrArg (fun curve => curve.point time) entry.values.rotation_eq] at actual
  exact actual

/-- Genuine unit-bounded occurrence width pays both coefficient variation and finite Cayley error.

The saved expression certificates first bound the actual frozen value and
its variation. The retained quotient Differential then yields a residual
bounded by a computed scale times the square of the true occurrence width.
-/
theorem Entry.quadratic_angular_defect_unit_le
    {scale : RationalFunction 2} {map : RationalMap} {path : RationalMap.Horizontal map 0}
    {source : path.curve.Differential} {coefficient : Rational → Rational}
    {normalizerFamily : Rational → RationalMap} {parameter : Rational}
    (positive : 0 < parameter) (entry : Entry scale path source coefficient (Step.Gram.rotation parameter)
      normalizerFamily)
    (circle : (Circle.quadratic parameter).Differential) (expression : RationalPolynomial)
    (floor secantBound valueBound : Rational) (secantNonnegative : 0 ≤ secantBound)
    (valueNonnegative : 0 ≤ valueBound) (time : Rational)
    (lower : entry.interval.start ≤ time) (upper : time ≤ entry.interval.finish)
    (widthLe : entry.interval.finish - entry.interval.start ≤ 1)
    (startDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate entry.interval.start))
    (timeDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate time))
    (startOriginal : expression.eval (Gaussian.Cast.Path.ofCoordinate entry.interval.start) =
      (⟨coefficient entry.interval.start, 0⟩ : Canonical))
    (timeOriginal : expression.eval (Gaussian.Cast.Path.ofCoordinate time) = (⟨coefficient time, 0⟩ : Canonical))
    (secant : expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate time)
      (Gaussian.Cast.Path.ofCoordinate entry.interval.start) floor secantBound)
    (value : expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate entry.interval.start) floor valueBound) :
    ((⟨(entry.values.rotationDifferential.tangent time).re,
        (entry.values.rotationDifferential.tangent time).im⟩ : Pair Rational parameter) +
      (⟨0, coefficient time⟩ : Pair Rational parameter) *
        ⟨(entry.values.rotation.point time).re, (entry.values.rotation.point time).im⟩).norm ≤
      Quadratic.angularScale parameter floor secantBound valueBound *
        (entry.interval.finish - entry.interval.start) ^ 2 := by
  have initial := expression.eval_normSq_le _ startDefined floor valueBound value.1 value.2.1 value.2.2
  rewrite [startOriginal] at initial
  change coefficient entry.interval.start * coefficient entry.interval.start + 0 * 0 ≤ valueBound / floor at initial
  have frozenBound : coefficient entry.interval.start ^ 2 ≤ valueBound / floor :=
    (show _ = coefficient entry.interval.start * coefficient entry.interval.start + 0 * 0 by ring1).trans_le initial
  have sixth := Arithmetic.pow_le_pow_direct (Arithmetic.sq_nonneg_direct (coefficient entry.interval.start))
    frozenBound 3
  have stepNonnegative := Arithmetic.sub_nonneg_direct lower
  have widthNonnegative := Arithmetic.sub_nonneg_direct (lower.trans upper)
  have stepLe : time - entry.interval.start ≤ entry.interval.finish - entry.interval.start :=
    Arithmetic.add_le_add_right_direct upper (-entry.interval.start)
  have square := Arithmetic.pow_le_pow_direct stepNonnegative stepLe 2
  have fourth := Arithmetic.pow_le_pow_direct stepNonnegative stepLe 4
  have widthSquare : (entry.interval.finish - entry.interval.start) ^ 2 ≤ 1 :=
    (Arithmetic.pow_le_pow_direct widthNonnegative widthLe 2).trans_eq
      (show (1 : Rational) ^ 2 = 1 by decide)
  have fourthSquare : (entry.interval.finish - entry.interval.start) ^ 4 ≤
      (entry.interval.finish - entry.interval.start) ^ 2 := by
    have actual := Arithmetic.mul_le_mul_of_nonneg_left_direct widthSquare
      (Arithmetic.sq_nonneg_direct (entry.interval.finish - entry.interval.start))
    exact (show _ = (entry.interval.finish - entry.interval.start) ^ 2 *
      (entry.interval.finish - entry.interval.start) ^ 2 by ring1).trans_le (actual.trans_eq (by ring1))
  have floorSquare := Arithmetic.mul_pos_direct secant.1 secant.1
  have secantScale := Field.div_nonneg_direct secantNonnegative floorSquare.le
  have valueScale := Field.div_nonneg_direct valueNonnegative secant.1.le
  have tailNonnegative := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct parameter)
      (Arithmetic.pow_nonneg_direct valueScale 3)) (show (0 : Rational) ≤ 16 by decide)
  have first := Arithmetic.mul_le_mul_of_nonneg_right_direct square secantScale
  have tail := Arithmetic.mul_le_mul_of_nonneg_left_direct (fourth.trans fourthSquare) tailNonnegative
  have frozen := Arithmetic.mul_le_mul_of_nonneg_right_direct sixth
    (Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct parameter)
      (Arithmetic.pow_nonneg_direct stepNonnegative 4)) (show (0 : Rational) ≤ 16 by decide))
  have actual := entry.quadratic_angular_defect_of_expression_le positive circle expression floor secantBound
    time startDefined timeDefined startOriginal timeOriginal secant
  apply actual.trans
  have frozenTail := frozen.trans ((show (valueBound / floor) ^ 3 *
      (parameter ^ 2 * (time - entry.interval.start) ^ 4 / 16) =
      (parameter ^ 2 * (valueBound / floor) ^ 3 / 16) * (time - entry.interval.start) ^ 4 by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1).trans_le tail)
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct first frozenTail)
    (Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 2 by decide) positive.le)
  apply (show _ = 2 * parameter * ((time - entry.interval.start) ^ 2 * (secantBound / (floor * floor)) +
    ((coefficient entry.interval.start ^ 2) ^ 3) *
      (parameter ^ 2 * (time - entry.interval.start) ^ 4 / 16)) by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      rewrite [show (16 : Rational)⁻¹ = ((2 : Rational)⁻¹) ^ 4 by decide]
      ring1).trans_le
  exact paid.trans_eq (by
    dsimp only [Quadratic.angularScale]
    ring1)

end AngularDefects

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word
