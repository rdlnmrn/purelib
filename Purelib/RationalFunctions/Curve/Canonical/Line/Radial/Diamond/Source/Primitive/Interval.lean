module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Interval
import Purelib.RationalFunctions.Curve.Canonical.Line.Weights.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Period
import Purelib.Integration.CertifiedProgram
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

/-!
# Actual canonical interval samples from the retained quarter primitive

Genuine original interval coefficients pull back the same supplied source
cell polynomial by its actual affine parameter. The original finite
primitive and the independently admitted interval program therefore pay
their sample discrepancy, including equal and descending endpoints.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Quadrant)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Data.Rat.Geometric.QuarterRadius

/-- A true original canonical interval admission pays its discrepancy from the same cached quarter primitive.

The actual supplied period preparation, source cell, primitive and interval
program remain unchanged. The original affine coefficient chain and genuine
cell admissions derive the estimate; no endpoint source or period equality
is supplied, and the actual endpoints may coincide or descend.
-/
theorem interval_sample_le {parameter : Rational} (canonical : Source parameter)
    (period : CertifiedProgram.Program periodOperations) (period_original : period = canonical.periodProgram)
    {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (cells : Cells)
    (cells_original : ∀ entry, cells entry = canonical.preparedCell period period_original prepared entry)
    (bank : Bank cells) (bank_original : ∀ entry, bank.get entry =
      DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)
    (entry : Quadrant) (first last : Rational)
    (initial : 0 ≤ first ∧ first ≤ 1) (terminal : 0 ≤ last ∧ last ≤ 1)
    (interval : Prepared (canonical.curves entry) first last)
    (program : RefinementProgram) (admitted : program.Admits (interval.turningCoefficient parameter)) :
    Norm.Basic.normSq ((bank.get entry).value.eval (⟨last, 0⟩ : Canonical) -
      (bank.get entry).value.eval (⟨first, 0⟩ : Canonical) - (program.model prepared.index).integralSample) ≤
      quarterRadius (4 * ((last - first) ^ 2 * (canonical.programs entry).errorScale + program.errorScale))
        prepared.index := by
  let map := fun time : Rational => first + (last - first) * time
  have inside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : 0 ≤ map time ∧ map time ≤ 1 := by
    have original := Purelib.Geometry.Rational.Box.coordinate_between initial terminal ⟨lower, upper⟩
    have argument : first + time * (last - first) = map time := by dsimp only [map]; ring1
    rewrite [argument] at original
    exact original
  have chain (time : Rational) (_ : 0 ≤ time) (_ : time ≤ 1) :
      interval.turningCoefficient parameter time =
        (canonical.preparations.get entry).turningCoefficient parameter (map time) *
          (⟨last - first, 0⟩ : Canonical) := by
    have original := (canonical.preparations.get entry).turningCoefficient_restrict first last parameter time
    rewrite [show (0 : Rational) + (1 - 0) * first = first by ring1,
      show (0 : Rational) + (1 - 0) * last = last by ring1] at original
    exact (interval.turningCoefficient_congr ((canonical.preparations.get entry).restrict first last)
      rfl rfl rfl parameter time).trans original
  have singleton : ((canonical.programs entry).model prepared.index).cells = [cells entry] :=
    (congrArg Path.Basic.PathModel.cells (canonical.prepared_model period period_original prepared entry).symm).trans
      ((canonical.preparedCell_original period period_original prepared entry).trans
        (congrArg (fun actual : Cell.Basic.CellModel => [actual]) (cells_original entry).symm))
  have paid (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      Norm.Basic.normSq ((cells entry).displacement *
        Purelib.Polynomial.Ascending.Gaussian.Evaluation.eval (cells entry).polynomial ⟨time, 0⟩ -
          (canonical.preparations.get entry).turningCoefficient parameter time) ≤ (cells entry).weightedAllowance := by
    have original := canonical.preparedCell_paid period period_original prepared entry time lower upper
    rewrite [← cells_original entry] at original
    exact original
  have actual := RefinementProgram.Admits.reparameterization_cell_sample_le admitted map
    (fun _ => last - first) inside ((last - first) ^ 2) ((last - first) ^ 2) 0
    (Arithmetic.sq_nonneg_direct _) (Basic.le_refl _)
    (fun _ _ _ => Basic.le_refl _) (by
      intro x y _ _ _ _
      apply (show (map x - map y) ^ 2 = (last - first) ^ 2 * (x - y) ^ 2 by dsimp only [map]; ring1).trans_le
      exact Basic.le_refl _) (by
      intro x y _ _ _ _
      apply (show (map x - map y - (last - first) * (x - y)) ^ 2 = 0 * (x - y) ^ 4 by
        dsimp only [map]; ring1).trans_le
      exact Basic.le_refl _) chain prepared.index (cells entry) singleton paid
  dsimp only at actual
  rewrite [show map 1 = last by dsimp only [map]; ring1,
    show map 0 = first by dsimp only [map]; ring1] at actual
  rewrite [bank_original entry]
  exact actual

open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Curve.Canonical.Line
open Purelib.Algebra.Quadratic (Pair)

/-- An original affine quotient curve reads the same retained weighted canonical quarter primitive.

The actual preparation may have a signed original span and a nontrivial
quotient representation. Its normalized point and true formal tangent
identify the weighted affine path. The supplied original period cells,
primitive bank and admitted programme retain their owners; no replacement
curve, preparation, source head or scanner is constructed.
-/
theorem weighted_interval_sample_le_of_geometry {parameter : Rational} (canonical : Source parameter)
    (period : CertifiedProgram.Program periodOperations)
    {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (cells : Cells) (bank : Bank cells) (entry : Quadrant) (first last initial terminal : Rational)
    (weightedFirst weightedLast : Canonical)
    {curve : RationalCurve} {start stop : Rational} (part : Prepared curve start stop)
    (matrix : Matrix2 Rational) (floor tangentBound remainderBound : Rational) (program : RefinementProgram) :
    (period_original : period = canonical.periodProgram) →
    (∀ entry, cells entry = canonical.preparedCell period period_original prepared entry) →
    (∀ entry, bank.get entry =
      DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox) →
    (0 ≤ first ∧ first ≤ 1) → (0 ≤ last ∧ last ≤ 1) →
    weightedFirst = ⟨initial * ((canonical.curves entry).point first).re,
      initial * ((canonical.curves entry).point first).im⟩ →
    weightedLast = ⟨terminal * ((canonical.curves entry).point last).re,
      terminal * ((canonical.curves entry).point last).im⟩ →
    matrix = Parameter.endpointWeights initial terminal → 0 < initial → 0 < terminal →
    floor = min initial terminal → tangentBound = matrix.determinant ^ 2 / floor ^ 4 →
    remainderBound = (matrix.determinant * matrix.c) ^ 2 / floor ^ 6 →
    program.Admits (part.turningCoefficient parameter) →
    (∀ time, 0 ≤ time → time ≤ 1 →
      part.position parameter (start + (stop - start) * time) =
        ⟨weightedFirst.re + time * (weightedLast.re - weightedFirst.re),
          weightedFirst.im + time * (weightedLast.im - weightedFirst.im)⟩) →
    (∀ time, 0 ≤ time → time ≤ 1 →
      Pair.scale (stop - start) (part.tangent parameter (start + (stop - start) * time)) =
        ⟨weightedLast.re - weightedFirst.re, weightedLast.im - weightedFirst.im⟩) →
    Norm.Basic.normSq ((bank.get entry).value.eval (⟨last, 0⟩ : Canonical) -
      (bank.get entry).value.eval (⟨first, 0⟩ : Canonical) - (program.model prepared.index).integralSample) ≤
      quarterRadius (4 * ((last - first) ^ 2 * tangentBound *
        (canonical.programs entry).errorScale + program.errorScale)) prepared.index := by
  intro period_original cells_original bank_original firstInside lastInside first_eq last_eq
    matrix_original initialPositive terminalPositive floor_original tangent_original remainder_original
    admitted pointOriginal velocityOriginal
  let whole := (canonical.preparations.get entry).cast (canonical.curves_eq entry)
  have coefficient (time : Rational) : whole.turningCoefficient parameter time =
      (canonical.preparations.get entry).turningCoefficient parameter time := by
    dsimp only [whole, Prepared.turningCoefficient]
    rewrite [Prepared.cast_position, Prepared.cast_tangent]
    rfl
  have singleton : ((canonical.programs entry).model prepared.index).cells = [cells entry] :=
    (congrArg Path.Basic.PathModel.cells (canonical.prepared_model period period_original prepared entry).symm).trans
      ((canonical.preparedCell_original period period_original prepared entry).trans
        (congrArg (fun cell : Cell.Basic.CellModel => [cell]) (cells_original entry).symm))
  have paid (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      Norm.Basic.normSq ((cells entry).displacement *
        Evaluation.eval (cells entry).polynomial ⟨time, 0⟩ -
          whole.turningCoefficient parameter time) ≤ (cells entry).weightedAllowance := by
    have actual := canonical.preparedCell_paid period period_original prepared entry time lower upper
    rewrite [← cells_original entry, ← coefficient time] at actual
    exact actual
  have nonzero (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      whole.position parameter time ≠ 0 := by
    have bound := side_norm_bounds parameter canonical.positive entry time lower upper
    have positive := (lower_pos parameter canonical.positive).trans_le bound.1
    intro zero
    have vanished := congrArg (fun point : Pair Rational parameter => point.norm) zero
    change (⟨((diamondSide entry).point time).re,
      ((diamondSide entry).point time).im⟩ : Pair Rational parameter).norm = (0 : Pair Rational
        parameter).norm at vanished
    have zeroNorm : (0 : Pair Rational parameter).norm = 0 := by
      change (0 : Rational) * 0 + parameter * 0 * 0 = 0
      ring1
    exact positive.ne' (vanished.trans zeroNorm)
  have firstEndpoint : weightedFirst =
      ⟨initial * ((diamondSide entry).point first).re, initial * ((diamondSide entry).point first).im⟩ := by
    rewrite [canonical.curves_eq entry] at first_eq
    exact first_eq
  have lastEndpoint : weightedLast =
      ⟨terminal * ((diamondSide entry).point last).re, terminal * ((diamondSide entry).point last).im⟩ := by
    rewrite [canonical.curves_eq entry] at last_eq
    exact last_eq
  exact Line.weighted_subsegment_cell_sample_le_of_geometry
    ⟨(Quadrant.axis entry).x, (Quadrant.axis entry).y⟩
    ⟨(Quadrant.axis (Quadrant.next entry)).x, (Quadrant.axis (Quadrant.next entry)).y⟩
    weightedFirst weightedLast first last initial terminal whole part matrix floor tangentBound remainderBound
    (canonical.programs entry) program prepared.index (cells entry) (bank.get entry)
    firstEndpoint lastEndpoint firstInside lastInside matrix_original canonical.positive initialPositive
    terminalPositive floor_original tangent_original remainder_original admitted pointOriginal velocityOriginal
    nonzero singleton paid (bank_original entry)

/-- A genuinely weighted original quarter interval compares with its same supplied cell primitive.

The canonical source, period preparation, cell bank and completed primitive
bank remain the supplied owners. Actual weighted endpoint equations and
positive homography bounds derive the signed subinterval estimate against
an independently admitted programme. Endpoints may descend or agree; no
interval programme, source observer or winding equality is a premise.
-/
theorem weighted_interval_sample_le {parameter : Rational} (canonical : Source parameter)
    (period : CertifiedProgram.Program periodOperations)
    {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (cells : Cells) (bank : Bank cells) (entry : Quadrant) (first last initial terminal : Rational)
    (weightedFirst weightedLast : Canonical) (part : Prepared (segment weightedFirst weightedLast) 0 1)
    (matrix : Matrix2 Rational) (floor tangentBound remainderBound : Rational) (program : RefinementProgram) :
    (period_original : period = canonical.periodProgram) →
    (∀ entry, cells entry = canonical.preparedCell period period_original prepared entry) →
    (∀ entry, bank.get entry =
      DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox) →
    (0 ≤ first ∧ first ≤ 1) → (0 ≤ last ∧ last ≤ 1) →
    weightedFirst = ⟨initial * ((canonical.curves entry).point first).re,
      initial * ((canonical.curves entry).point first).im⟩ →
    weightedLast = ⟨terminal * ((canonical.curves entry).point last).re,
      terminal * ((canonical.curves entry).point last).im⟩ →
    matrix = Parameter.endpointWeights initial terminal → 0 < initial → 0 < terminal →
    floor = min initial terminal → tangentBound = matrix.determinant ^ 2 / floor ^ 4 →
    remainderBound = (matrix.determinant * matrix.c) ^ 2 / floor ^ 6 →
    program.Admits (part.turningCoefficient parameter) →
    Norm.Basic.normSq ((bank.get entry).value.eval (⟨last, 0⟩ : Canonical) -
      (bank.get entry).value.eval (⟨first, 0⟩ : Canonical) - (program.model prepared.index).integralSample) ≤
      quarterRadius (4 * ((last - first) ^ 2 * tangentBound *
        (canonical.programs entry).errorScale + program.errorScale)) prepared.index := by
  intro period_original cells_original bank_original firstInside lastInside first_eq last_eq
    matrix_original initialPositive terminalPositive floor_original tangent_original remainder_original admitted
  apply weighted_interval_sample_le_of_geometry canonical period prepared cells bank entry first last initial terminal
    weightedFirst weightedLast part matrix floor tangentBound remainderBound program
    period_original cells_original bank_original firstInside lastInside first_eq last_eq
    matrix_original initialPositive terminalPositive floor_original tangent_original remainder_original admitted
  · intro time _ _
    dsimp only [Prepared.position]
    rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1, segment_point]
    rfl
  · intro time _ _
    dsimp only [Prepared.tangent, Pair.scale]
    rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1, segment_tangent]
    apply Pair.ext <;> dsimp only [Basic.sub_re, Basic.sub_im] <;> ring1

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive
