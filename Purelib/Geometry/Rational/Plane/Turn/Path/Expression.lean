module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
public import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Polynomial.Bounds.Horner
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Polynomial.Ascending.Rational.Dense
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Rational sources of retained polynomial-path turning

The original edge and supplied coordinate partials determine its angular
quotient. Saved polynomial bounds and strict cover floors construct the
existing affine source without a curve preparation or another scan.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat (Interval)
open Purelib.Integration.Partition renaming Interval → SourceInterval
open Purelib.Data.Rat.Bounds
open Purelib.Polynomial
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Ascending
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

variable {start stop : Rational}

/-- Construct the actual rational turning form from the original cleared edge and retained coordinate partials.

Both finite dense products are computed once and translated to ascending
order without normalization. The derivative bank is supplied; construction
never differentiates the curve or its cleared edge again.
-/
@[expose] def turningExpression (edge : PolynomialEdge)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter : Rational) : RationalPolynomial :=
  let numerator := edge.realPart * partials.get 1 - edge.imagPart * partials.get 0
  let denominator := edge.realPart * edge.realPart +
    (DensePolynomial.constant parameter * edge.imagPart) * edge.imagPart
  ⟨Rational.Dense.fromDense numerator, Rational.Dense.fromDense denominator⟩

/-- The complete quotient factory retains the two actual dense determinant and norm computations. -/
theorem turningExpression_original (edge : PolynomialEdge)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter : Rational) :
    turningExpression edge partials parameter =
      (⟨Rational.Dense.fromDense (edge.realPart * partials.get 1 - edge.imagPart * partials.get 0),
        Rational.Dense.fromDense (edge.realPart * edge.realPart +
          (DensePolynomial.constant parameter * edge.imagPart) * edge.imagPart)⟩ : RationalPolynomial) := by rfl

/-- The original quotient keeps every actual numerator coefficient in its retained dense-to-ascending conversion. -/
theorem turningExpression_numerator_coefficients (edge : PolynomialEdge)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter : Rational) :
    (turningExpression edge partials parameter).numerator.coefficients =
      (edge.realPart * partials.get 1 - edge.imagPart * partials.get 0).coeffs.reverse := by
  dsimp only [turningExpression]
  exact Rational.Dense.fromDense_coefficients _

/-- The original quotient keeps every actual norm-denominator coefficient. -/
theorem turningExpression_denominator_coefficients (edge : PolynomialEdge)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter : Rational) :
    (turningExpression edge partials parameter).denominator.coefficients =
      (edge.realPart * edge.realPart +
        (DensePolynomial.constant parameter * edge.imagPart) * edge.imagPart).coeffs.reverse := by
  dsimp only [turningExpression]
  exact Rational.Dense.fromDense_coefficients _

/-- The actual expression numerator reads the determinant of the same retained edge and partial tables. -/
theorem turningExpression_numerator (edge : PolynomialEdge)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter time : Rational) :
    Ascending.Rational.Evaluation.scalarEval time (turningExpression edge partials parameter).numerator =
      edge.realPart.eval time * (partials.get 1).eval time -
        edge.imagPart.eval time * (partials.get 0).eval time := by
  dsimp only [turningExpression]
  rewrite [Rational.Dense.fromDense_eval, DensePolynomial.eval_sub,
    DensePolynomial.eval_mul, DensePolynomial.eval_mul]
  rfl

/-- The actual expression denominator is the norm of the same original cleared path value. -/
theorem turningExpression_denominator (edge : PolynomialEdge)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter time : Rational) :
    Ascending.Rational.Evaluation.scalarEval time (turningExpression edge partials parameter).denominator =
      (value edge parameter time).norm := by
  dsimp only [turningExpression]
  rewrite [Rational.Dense.fromDense_eval, DensePolynomial.eval_add,
    DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_constant]
  rfl

/-- The same actual scalar tables evaluate to the turning form on the supplied original partials. -/
theorem turningExpression_eval (edge : PolynomialEdge)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter time : Rational)
    (defined : Ascending.Rational.Evaluation.scalarEval time
      (turningExpression edge partials parameter).denominator ≠ 0) :
    (turningExpression edge partials parameter).eval ⟨time, 0⟩ =
      (⟨turning edge partials parameter time, 0⟩ : Canonical) := by
  rewrite [RationalPolynomial.eval_scalar _ time defined, turningExpression_numerator,
    turningExpression_denominator]
  rfl

/-- The original affine pullback denominator retains the same cleared norm at its actual physical parameter. -/
theorem turningExpression_pullback_denominator (edge : PolynomialEdge)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter : Rational)
    (raw expression : RationalPolynomial) (rawOriginal : raw = turningExpression edge partials parameter)
    (expressionOriginal : expression = raw.pullback (RationalPolynomial.affine start (stop - start)))
    (time : Rational) :
    Ascending.Rational.Evaluation.scalarEval time expression.denominator =
      (value edge parameter (start + (stop - start) * time)).norm := by
  rewrite [expressionOriginal, RationalPolynomial.pullback_affine_denominator_eval, rawOriginal,
    turningExpression_denominator]
  rfl

/-- Genuine cleared norm and determinant bounds certify the same original affine pullback tables.

The inequalities concern the actual retained path values and supplied
partials throughout the complete unit cell. Positivity is supplied as a
uniform floor, independently of any pointwise domain proof.
-/
theorem turningExpression_bounds (edge : PolynomialEdge)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter : Rational)
    (raw expression : RationalPolynomial) (rawOriginal : raw = turningExpression edge partials parameter)
    (expressionOriginal : expression = raw.pullback (RationalPolynomial.affine start (stop - start)))
    (lower upper numeratorBound : Rational) (positive : 0 < lower) (numeratorNonnegative : 0 ≤ numeratorBound)
    (normBounds : ∀ time, 0 ≤ time → time ≤ 1 →
      lower ≤ (value edge parameter (start + (stop - start) * time)).norm ∧
        (value edge parameter (start + (stop - start) * time)).norm ≤ upper)
    (numeratorBounds : ∀ time, 0 ≤ time → time ≤ 1 →
      ((stop - start) * (edge.realPart.eval (start + (stop - start) * time) *
        (partials.get 1).eval (start + (stop - start) * time) -
          edge.imagPart.eval (start + (stop - start) * time) *
            (partials.get 0).eval (start + (stop - start) * time))) ^ 2 ≤ numeratorBound) :
    RefinementProgram.RationalBounds expression lower upper numeratorBound := by
  refine ⟨positive, numeratorNonnegative, ?_⟩
  intro time first last
  rewrite [turningExpression_pullback_denominator edge partials parameter raw expression rawOriginal
    expressionOriginal time]
  refine ⟨(normBounds time first last).1, (normBounds time first last).2, ?_⟩
  rewrite [expressionOriginal, RationalPolynomial.pullback_affine_numerator_eval, rawOriginal,
    turningExpression_numerator edge]
  exact numeratorBounds time first last

section BoundedSources

variable (edge : PolynomialEdge) (interval : Interval.Bounds)
variable (partials : VectorData (DensePolynomial Rational) 2)
variable (realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds : Horner)
variable (realOriginal : realBounds = Lipschitz.denseHornerSqBounds edge.realPart interval)
variable (imaginaryOriginal : imaginaryBounds = Lipschitz.denseHornerSqBounds edge.imagPart interval)
variable (realDerivativeOriginal : realDerivativeBounds = Lipschitz.denseHornerSqBounds (partials.get 0) interval)
variable (imaginaryDerivativeOriginal :
  imaginaryDerivativeBounds = Lipschitz.denseHornerSqBounds (partials.get 1) interval)
variable (initial : interval.Contains start) (terminal : interval.Contains stop)

include realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal initial terminal

/-- The same genuine norm floor and four original Horner caches bound the actual affine angular source tables.

The supplied genuine floor bounds the full cleared norm, while the
two coordinate caches bound it above. The original scalar determinant law
bounds the actual supplied partials. Both physical endpoints may occur in
either order or coincide inside the retained certificate interval.
-/
theorem turningExpression_horner_bounds (floor : Rational) (positive : 0 < floor)
    (normLower : ∀ time, interval.Contains time → floor ≤ (value edge 1 time).norm)
    (raw expression : RationalPolynomial)
    (rawOriginal : raw = turningExpression edge partials 1)
    (expressionOriginal : expression = raw.pullback (RationalPolynomial.affine start (stop - start))) :
    RefinementProgram.RationalBounds expression floor
      (realBounds.value + imaginaryBounds.value)
      ((stop - start) ^ 2 *
        ((realBounds.value + imaginaryBounds.value) *
          (realDerivativeBounds.value + imaginaryDerivativeBounds.value))) := by
  have realNonnegative : 0 ≤ realBounds.value := by
    rewrite [realOriginal]
    exact (Lipschitz.denseHornerSqBounds_nonneg _ _).1
  have imaginaryNonnegative : 0 ≤ imaginaryBounds.value := by
    rewrite [imaginaryOriginal]
    exact (Lipschitz.denseHornerSqBounds_nonneg _ _).1
  have realDerivativeNonnegative : 0 ≤ realDerivativeBounds.value := by
    rewrite [realDerivativeOriginal]
    exact (Lipschitz.denseHornerSqBounds_nonneg _ _).1
  have imaginaryDerivativeNonnegative : 0 ≤ imaginaryDerivativeBounds.value := by
    rewrite [imaginaryDerivativeOriginal]
    exact (Lipschitz.denseHornerSqBounds_nonneg _ _).1
  have inside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      interval.Contains (start + (stop - start) * time) := by
    have contained := Box.coordinate_between initial terminal ⟨lower, upper⟩
    exact (show start + time * (stop - start) = start + (stop - start) * time by ring1) ▸ contained
  have coordinateBounds (time : Rational) (contained : interval.Contains time) :
      edge.realPart.eval time ^ 2 ≤ realBounds.value ∧
        edge.imagPart.eval time ^ 2 ≤ imaginaryBounds.value := by
    constructor
    · rewrite [realOriginal]
      exact Lipschitz.eval_sq_le _ _ contained
    · rewrite [imaginaryOriginal]
      exact Lipschitz.eval_sq_le _ _ contained
  have derivativeBounds (time : Rational) (contained : interval.Contains time) :
      (partials.get 0).eval time ^ 2 ≤ realDerivativeBounds.value ∧
        (partials.get 1).eval time ^ 2 ≤ imaginaryDerivativeBounds.value := by
    constructor
    · rewrite [realDerivativeOriginal]
      exact Lipschitz.eval_sq_le _ _ contained
    · rewrite [imaginaryDerivativeOriginal]
      exact Lipschitz.eval_sq_le _ _ contained
  apply turningExpression_bounds edge partials 1 raw expression rawOriginal expressionOriginal
  · exact positive
  · exact Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _)
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.add_le_add_direct realNonnegative imaginaryNonnegative)
        (Arithmetic.add_le_add_direct realDerivativeNonnegative imaginaryDerivativeNonnegative))
  · intro time lower upper
    have contained := inside time lower upper
    refine ⟨normLower _ contained, ?_⟩
    have original : (value edge 1 (start + (stop - start) * time)).norm =
        edge.realPart.eval (start + (stop - start) * time) ^ 2 +
          edge.imagPart.eval (start + (stop - start) * time) ^ 2 := by
      change edge.realPart.eval (start + (stop - start) * time) *
        edge.realPart.eval (start + (stop - start) * time) +
        1 * edge.imagPart.eval (start + (stop - start) * time) *
          edge.imagPart.eval (start + (stop - start) * time) = _
      ring1
    rewrite [original]
    exact Arithmetic.add_le_add_direct (coordinateBounds _ contained).1 (coordinateBounds _ contained).2
  · intro time lower upper
    let point := start + (stop - start) * time
    have contained := inside time lower upper
    have coordinates := coordinateBounds point contained
    have derivatives := derivativeBounds point contained
    have actual := Square.cross_sq_le_product_sums (edge.realPart.eval point)
      (edge.imagPart.eval point) ((partials.get 0).eval point) ((partials.get 1).eval point)
    have productBound := Arithmetic.mul_le_mul_direct
      (Arithmetic.add_le_add_direct coordinates.1 coordinates.2)
      (Arithmetic.add_le_add_direct derivatives.1 derivatives.2)
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
      (Arithmetic.add_le_add_direct realNonnegative imaginaryNonnegative)
    have determinant := actual.trans productBound
    exact (show ((stop - start) * (edge.realPart.eval point * (partials.get 1).eval point -
      edge.imagPart.eval point * (partials.get 0).eval point)) ^ 2 =
        (stop - start) ^ 2 * (edge.realPart.eval point * (partials.get 1).eval point -
          edge.imagPart.eval point * (partials.get 0).eval point) ^ 2 by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct determinant (Arithmetic.sq_nonneg_direct _))

/-- Construct the same physical angular source from its retained genuine norm floor and polynomial-bound caches.

The supplied original floor and four Horner readings determine the actual
whole-cell bounds. The existing affine source operation computes the
parameter, pullback and reciprocal program once. No curve preparation,
partial bank, bound cache, output or geometric scanner is constructed.
-/
def horner_source (floor : Rational) (positive : 0 < floor)
    (normLower : ∀ time, interval.Contains time → floor ≤ (value edge 1 time).norm)
    (raw : RationalPolynomial) (rawOriginal : raw = turningExpression edge partials 1) :
    RefinementProgram.AffineSource raw ⟨start, stop⟩ floor (realBounds.value + imaginaryBounds.value)
      ((stop - start) ^ 2 *
        ((realBounds.value + imaginaryBounds.value) *
          (realDerivativeBounds.value + imaginaryDerivativeBounds.value))) :=
  RefinementProgram.AffineSource.ofInterval raw ⟨start, stop⟩ floor
    (realBounds.value + imaginaryBounds.value)
    ((stop - start) ^ 2 *
      ((realBounds.value + imaginaryBounds.value) * (realDerivativeBounds.value + imaginaryDerivativeBounds.value)))
    (turningExpression_horner_bounds edge interval partials
      realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
      realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal initial terminal
      floor positive normLower raw (raw.pullback (RationalPolynomial.affine start (stop - start))) rawOriginal rfl)

/-- The full source factory preserves the original interval, raw expression, bounds and numerical payments. -/
theorem horner_source_original (floor : Rational) (positive : 0 < floor)
    (normLower : ∀ time, interval.Contains time → floor ≤ (value edge 1 time).norm)
    (raw : RationalPolynomial) (rawOriginal : raw = turningExpression edge partials 1) :
    horner_source edge interval partials realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
      realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal initial terminal
      floor positive normLower raw rawOriginal =
    RefinementProgram.AffineSource.ofInterval raw ⟨start, stop⟩ floor
      (realBounds.value + imaginaryBounds.value)
      ((stop - start) ^ 2 *
        ((realBounds.value + imaginaryBounds.value) * (realDerivativeBounds.value + imaginaryDerivativeBounds.value)))
      (turningExpression_horner_bounds edge interval partials
        realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
        realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal initial terminal
        floor positive normLower raw (raw.pullback (RationalPolynomial.affine start (stop - start))) rawOriginal rfl) :=
    by rfl

/-- The same strict cell and four actual Horner caches certify its original affine angular source tables.

The retained original pivot certificate supplies the genuine norm floor;
the shared whole-interval bound proof retains all actual polynomial tables.
-/
theorem turningExpression_halfPlane_bounds (cell : HalfPlane edge interval)
    (raw expression : RationalPolynomial) (rawOriginal : raw = turningExpression edge partials 1)
    (expressionOriginal : expression = raw.pullback (RationalPolynomial.affine start (stop - start))) :
    RefinementProgram.RationalBounds expression cell.pivotCertificate.squaredFloor
      (realBounds.value + imaginaryBounds.value)
      ((stop - start) ^ 2 *
        ((realBounds.value + imaginaryBounds.value) *
          (realDerivativeBounds.value + imaginaryDerivativeBounds.value))) :=
  turningExpression_horner_bounds edge interval partials
    realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal initial terminal
    cell.pivotCertificate.squaredFloor cell.pivotCertificate.squaredFloor_pos
    (fun _ inside => cell.norm_one_lower inside) raw expression rawOriginal expressionOriginal

/-- Adopt the retained strict-cell floor when constructing the actual physical angular source.

The floor is the supplied original certificate reading, not a new lower
bound premise. Original Horner caches derive the whole-cell bounds, and
the existing affine-source operation computes its actual parameter,
pullback and reciprocal program once. The certificate is never read again
at runtime merely to recover an already materialized floor.
-/
def halfPlane_source_of_floor (cell : HalfPlane edge interval)
    (floor : Rational) (floorOriginal : floor = cell.pivotCertificate.squaredFloor)
    (raw : RationalPolynomial) (rawOriginal : raw = turningExpression edge partials 1) :
    RefinementProgram.AffineSource raw ⟨start, stop⟩ floor (realBounds.value + imaginaryBounds.value)
      ((stop - start) ^ 2 *
        ((realBounds.value + imaginaryBounds.value) *
          (realDerivativeBounds.value + imaginaryDerivativeBounds.value))) :=
  horner_source edge interval partials
    realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal initial terminal
    floor (floorOriginal.symm ▸ cell.pivotCertificate.squaredFloor_pos)
    (fun _ inside => floorOriginal.symm ▸ cell.norm_one_lower inside) raw rawOriginal

/-- Construct one genuine physical angular source from the actual strict cell and original polynomial-bound caches.

The original raw table is supplied once. The strict certificate floor is
materialized once before delegation to the same retained-floor constructor.
No preparation, derivative bank, scanner or output observer is constructed.
-/
def halfPlane_source (cell : HalfPlane edge interval)
    (raw : RationalPolynomial) (rawOriginal : raw = turningExpression edge partials 1) :
    RefinementProgram.AffineSource raw ⟨start, stop⟩ cell.pivotCertificate.squaredFloor
      (realBounds.value + imaginaryBounds.value)
      ((stop - start) ^ 2 *
        ((realBounds.value + imaginaryBounds.value) *
          (realDerivativeBounds.value + imaginaryDerivativeBounds.value))) :=
  let floor := cell.pivotCertificate.squaredFloor
  halfPlane_source_of_floor edge interval partials
    realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal initial terminal
    cell floor rfl raw rawOriginal

/-- Construct a genuine whole-cover angular source from the same retained leaf floors and their cached minimum.

The exact displayed floor list belongs to the original cover's strict
leaves. Its retained minimum is positive and bounds the whole cleared
norm. The same supplied polynomial/Horner caches construct one actual
affine source without rereading any leaf certificate at runtime.
-/
def cover_source (cover : Cover edge interval) (floors : List Rational)
    (floorsOriginal : floors = cover.leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor))
    (floor : Rational) (floorOriginal : floor = Data.Rat.List.Minimum.positiveMinimum floors)
    (raw : RationalPolynomial) (rawOriginal : raw = turningExpression edge partials 1) :
    RefinementProgram.AffineSource raw ⟨start, stop⟩ floor (realBounds.value + imaginaryBounds.value)
      ((stop - start) ^ 2 *
        ((realBounds.value + imaginaryBounds.value) *
          (realDerivativeBounds.value + imaginaryDerivativeBounds.value))) :=
  horner_source edge interval partials
    realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal initial terminal
    floor (floorOriginal.symm ▸ cover.leaves_floor_positive floors floorsOriginal)
    (fun _ inside => floorOriginal.symm ▸ cover.norm_one_lower floors floorsOriginal inside) raw rawOriginal

end BoundedSources

/-- The same affine source admits the original edge's actual signed turning coefficient.

Positive bounds belong to the retained raw pullback tables and exclude
zero at every sampled parameter. The source's original parameter,
expression, programme and numerical allowances remain unchanged.
-/
theorem turningExpression_affineSource_admitted (edge : PolynomialEdge)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter : Rational)
    (raw : RationalPolynomial) (rawOriginal : raw = turningExpression edge partials parameter)
    (lower upper numeratorBound : Rational)
    (source : RefinementProgram.AffineSource raw ⟨start, stop⟩ lower upper numeratorBound) :
    source.program.Admits (fun time => (⟨stop - start, 0⟩ : Canonical) *
      ⟨turning edge partials parameter (start + (stop - start) * time), 0⟩) := by
  have expressionOriginal : source.expression =
      raw.pullback (RationalPolynomial.affine start (stop - start)) :=
    source.expression_eq.trans (congrArg (fun map => raw.pullback map) source.parameter_eq)
  have denominatorNonzero (time : Rational) (first : 0 ≤ time) (last : time ≤ 1) :
      Ascending.Rational.Evaluation.scalarEval (start + (stop - start) * time) raw.denominator ≠ 0 := by
    have bounded := (source.bounds.2.2 time first last).1
    rewrite [expressionOriginal, RationalPolynomial.pullback_affine_denominator_eval] at bounded
    exact (source.bounds.1.trans_le bounded).ne'
  have actual := source.admits (fun time first last => raw.defined_scalar _
    (denominatorNonzero time first last))
  apply actual.congr
  intro time first last
  change (⟨stop - start, 0⟩ : Canonical) * raw.eval ⟨start + (stop - start) * time, 0⟩ = _
  rewrite [rawOriginal, turningExpression_eval edge partials parameter _
    (rawOriginal ▸ denominatorNonzero time first last)]
  rfl

set_option genInjectivity false in
/-- The specification equalities retained by `HornerBounds`. -/
structure HornerBoundsLaws (edge : PolynomialEdge) (interval : Interval.Bounds)
    (partials : VectorData (DensePolynomial Rational) 2)
    (real imaginary realDerivative imaginaryDerivative : Horner) : Prop where
  /-- The real Horner bound equals the dense Horner squared bound. -/
  real_eq : real = Lipschitz.denseHornerSqBounds edge.realPart interval
  /-- The imaginary Horner bound equals the dense Horner squared bound. -/
  imaginary_eq : imaginary = Lipschitz.denseHornerSqBounds edge.imagPart interval
  /-- The real-derivative Horner bound equals the dense Horner squared bound. -/
  realDerivative_eq : realDerivative = Lipschitz.denseHornerSqBounds (partials.get 0) interval
  /-- The imaginary-derivative Horner bound equals the dense Horner squared bound. -/
  imaginaryDerivative_eq : imaginaryDerivative = Lipschitz.denseHornerSqBounds (partials.get 1) interval

set_option genInjectivity false in
/-- The four cached Horner squared-evaluation bounds for an edge and its coordinate derivatives. -/
structure HornerBounds (edge : PolynomialEdge) (interval : Interval.Bounds)
    (partials : VectorData (DensePolynomial Rational) 2) where
  /-- The retained Horner squared-evaluation bound for the real part. -/
  real : Horner
  /-- The retained Horner squared-evaluation bound for the imaginary part. -/
  imaginary : Horner
  /-- The retained Horner squared-evaluation bound for the real derivative. -/
  realDerivative : Horner
  /-- The retained Horner squared-evaluation bound for the imaginary derivative. -/
  imaginaryDerivative : Horner
  /-- The retained specification equalities for the four Horner bounds. -/
  laws : HornerBoundsLaws edge interval partials real imaginary realDerivative imaginaryDerivative

namespace HornerBounds

/-- The real Horner bound equals the dense Horner squared bound. -/
theorem real_eq {edge : PolynomialEdge} {interval : Interval.Bounds}
    {partials : VectorData (DensePolynomial Rational) 2} (s : HornerBounds edge interval partials) :
    s.real = Lipschitz.denseHornerSqBounds edge.realPart interval :=
  s.laws.real_eq

/-- The imaginary Horner bound equals the dense Horner squared bound. -/
theorem imaginary_eq {edge : PolynomialEdge} {interval : Interval.Bounds}
    {partials : VectorData (DensePolynomial Rational) 2} (s : HornerBounds edge interval partials) :
    s.imaginary = Lipschitz.denseHornerSqBounds edge.imagPart interval :=
  s.laws.imaginary_eq

/-- The real-derivative Horner bound equals the dense Horner squared bound. -/
theorem realDerivative_eq {edge : PolynomialEdge} {interval : Interval.Bounds}
    {partials : VectorData (DensePolynomial Rational) 2} (s : HornerBounds edge interval partials) :
    s.realDerivative = Lipschitz.denseHornerSqBounds (partials.get 0) interval :=
  s.laws.realDerivative_eq

/-- The imaginary-derivative Horner bound equals the dense Horner squared bound. -/
theorem imaginaryDerivative_eq {edge : PolynomialEdge} {interval : Interval.Bounds}
    {partials : VectorData (DensePolynomial Rational) 2} (s : HornerBounds edge interval partials) :
    s.imaginaryDerivative = Lipschitz.denseHornerSqBounds (partials.get 1) interval :=
  s.laws.imaginaryDerivative_eq

end HornerBounds

set_option genInjectivity false in
/-- Retain the actual polynomial bounds, affine angular source and scaled programme observation.

The structure is indexed by the original edge, physical and bound intervals,
positive cleared-norm floor and signed scalar. Every polynomial cache retains
its factory equation. Its existing affine source and complete observation
remain supplied objects; no second programme or observer is introduced.
-/
structure HornerSource (edge : PolynomialEdge) (physical : SourceInterval) (interval : Interval.Bounds)
    (floor : Rational) (factor : Canonical) where
  /-- The retained coordinate derivative pair of the original edge. -/
  partials : VectorData (DensePolynomial Rational) 2
  /-- The retained derivatives equal the original edge derivatives. -/
  partials_eq : partials = edge.derivatives
  /-- The four retained Horner squared-evaluation bounds for the edge and its derivatives. -/
  bounds : HornerBounds edge interval partials
  /-- The retained raw turning rational polynomial expression. -/
  raw : RationalPolynomial
  /-- The raw expression equals the turning expression of the edge and retained derivatives. -/
  raw_eq : raw = turningExpression edge partials 1
  /-- Read the existing affine source without constructing any reciprocal programme. -/
  source : RefinementProgram.AffineSource raw physical floor
    (bounds.real.value + bounds.imaginary.value)
    ((physical.finish - physical.start) ^ 2 * ((bounds.real.value + bounds.imaginary.value) *
      (bounds.realDerivative.value + bounds.imaginaryDerivative.value)))
  /-- Read the retained scaled programme without a scale factory. -/
  program : RefinementProgram
  /-- The stored programme retains the exact original scalar operation. -/
  program_original : program = source.program.scale factor
  /-- Read the same complete observation and its original programme index. -/
  observation : program.Observation

namespace HornerSource

variable {interval : Interval.Bounds} {floor : Rational} {factor : Canonical}
variable {edge : PolynomialEdge} {physical : SourceInterval}

/-- Adopt all original angular-source caches and the complete scaled observation verbatim. -/
def ofCaches
    (partials : VectorData (DensePolynomial Rational) 2) (partialsOriginal : partials = edge.derivatives)
    (real imaginary realDerivative imaginaryDerivative : Horner)
    (realOriginal : real = Lipschitz.denseHornerSqBounds edge.realPart interval)
    (imaginaryOriginal : imaginary = Lipschitz.denseHornerSqBounds edge.imagPart interval)
    (realDerivativeOriginal : realDerivative = Lipschitz.denseHornerSqBounds (partials.get 0) interval)
    (imaginaryDerivativeOriginal : imaginaryDerivative = Lipschitz.denseHornerSqBounds (partials.get 1) interval)
    (raw : RationalPolynomial) (rawOriginal : raw = turningExpression edge partials 1)
    (source : RefinementProgram.AffineSource raw physical floor (real.value + imaginary.value)
      ((physical.finish - physical.start) ^ 2 *
        ((real.value + imaginary.value) * (realDerivative.value + imaginaryDerivative.value))))
    (scaled : RefinementProgram) (scaledOriginal : scaled = source.program.scale factor)
    (observation : scaled.Observation) : HornerSource edge physical interval floor factor :=
  ⟨partials, partialsOriginal,
    ⟨real, imaginary, realDerivative, imaginaryDerivative,
      ⟨realOriginal, imaginaryOriginal, realDerivativeOriginal, imaginaryDerivativeOriginal⟩⟩,
    raw, rawOriginal, source, scaled, scaledOriginal, observation⟩

/-- The cache adopter retains every supplied field and its original ownership equation. -/
theorem ofCaches_original
    (partials : VectorData (DensePolynomial Rational) 2) (partialsOriginal : partials = edge.derivatives)
    (real imaginary realDerivative imaginaryDerivative : Horner)
    (realOriginal : real = Lipschitz.denseHornerSqBounds edge.realPart interval)
    (imaginaryOriginal : imaginary = Lipschitz.denseHornerSqBounds edge.imagPart interval)
    (realDerivativeOriginal : realDerivative = Lipschitz.denseHornerSqBounds (partials.get 0) interval)
    (imaginaryDerivativeOriginal : imaginaryDerivative = Lipschitz.denseHornerSqBounds (partials.get 1) interval)
    (raw : RationalPolynomial) (rawOriginal : raw = turningExpression edge partials 1)
    (source : RefinementProgram.AffineSource raw physical floor (real.value + imaginary.value)
      ((physical.finish - physical.start) ^ 2 *
        ((real.value + imaginary.value) * (realDerivative.value + imaginaryDerivative.value))))
    (scaled : RefinementProgram) (scaledOriginal : scaled = source.program.scale factor)
    (observation : scaled.Observation) :
    ofCaches partials partialsOriginal real imaginary realDerivative imaginaryDerivative
      realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal raw rawOriginal
      source scaled scaledOriginal observation =
  ⟨partials, partialsOriginal,
    ⟨real, imaginary, realDerivative, imaginaryDerivative,
      ⟨realOriginal, imaginaryOriginal, realDerivativeOriginal, imaginaryDerivativeOriginal⟩⟩,
    raw, rawOriginal, source, scaled, scaledOriginal, observation⟩ := by rfl

/-- Adopt a complete cache before constructing any genuinely missing source data.

The empty branch computes the original derivative bank, four Horner bounds,
raw expression, affine source, scaled programme and observation once in
that order. Both signed and zero widths remain the supplied endpoints.
-/
def prepare (edge : PolynomialEdge) (physical : SourceInterval) (interval : Interval.Bounds)
    (floor : Rational) (factor : Canonical)
    (initial : interval.Contains physical.start) (terminal : interval.Contains physical.finish)
    (positive : 0 < floor)
    (normLower : ∀ time, interval.Contains time → floor ≤ (value edge 1 time).norm)
    (cached : Option (HornerSource edge physical interval floor factor) := none) :
    HornerSource edge physical interval floor factor :=
  match cached with
  | some actual => actual
  | none =>
    let partials := edge.derivatives
    let real := Lipschitz.denseHornerSqBounds edge.realPart interval
    let imaginary := Lipschitz.denseHornerSqBounds edge.imagPart interval
    let realDerivative := Lipschitz.denseHornerSqBounds (partials.get 0) interval
    let imaginaryDerivative := Lipschitz.denseHornerSqBounds (partials.get 1) interval
    let raw := turningExpression edge partials 1
    let source := horner_source (start := physical.start) (stop := physical.finish) edge interval partials
      real imaginary realDerivative imaginaryDerivative
      rfl rfl rfl rfl initial terminal floor positive normLower raw rfl
    let scaled := source.program.scale factor
    let observation := RefinementProgram.Observation.prepare scaled
    ⟨partials, rfl, ⟨real, imaginary, realDerivative, imaginaryDerivative, ⟨rfl, rfl, rfl, rfl⟩⟩,
      raw, rfl, source, scaled, rfl, observation⟩

/-- The complete factory preserves the cache-first branch and every original construction. -/
theorem prepare_original (edge : PolynomialEdge) (physical : SourceInterval) (interval : Interval.Bounds)
    (floor : Rational) (factor : Canonical)
    (initial : interval.Contains physical.start) (terminal : interval.Contains physical.finish)
    (positive : 0 < floor)
    (normLower : ∀ time, interval.Contains time → floor ≤ (value edge 1 time).norm)
    (cached : Option (HornerSource edge physical interval floor factor) := none) :
    prepare edge physical interval floor factor initial terminal positive normLower cached =
  match cached with
  | some actual => actual
  | none =>
    let partials := edge.derivatives
    let real := Lipschitz.denseHornerSqBounds edge.realPart interval
    let imaginary := Lipschitz.denseHornerSqBounds edge.imagPart interval
    let realDerivative := Lipschitz.denseHornerSqBounds (partials.get 0) interval
    let imaginaryDerivative := Lipschitz.denseHornerSqBounds (partials.get 1) interval
    let raw := turningExpression edge partials 1
    let source := horner_source (start := physical.start) (stop := physical.finish) edge interval partials
      real imaginary realDerivative imaginaryDerivative
      rfl rfl rfl rfl initial terminal floor positive normLower raw rfl
    let scaled := source.program.scale factor
    let observation := RefinementProgram.Observation.prepare scaled
    ⟨partials, rfl, ⟨real, imaginary, realDerivative, imaginaryDerivative, ⟨rfl, rfl, rfl, rfl⟩⟩,
      raw, rfl, source, scaled, rfl, observation⟩ := by rfl

/-- A supplied complete cache is returned before any source or observation operation. -/
theorem prepare_some (edge : PolynomialEdge) (physical : SourceInterval) (interval : Interval.Bounds)
    (floor : Rational) (factor : Canonical)
    (initial : interval.Contains physical.start) (terminal : interval.Contains physical.finish)
    (positive : 0 < floor)
    (normLower : ∀ time, interval.Contains time → floor ≤ (value edge 1 time).norm)
    (actual : HornerSource edge physical interval floor factor) :
    prepare edge physical interval floor factor initial terminal positive normLower (some actual) = actual := by rfl

/-- Actual original affine-source admission gives the stored programme its same scaled edge turning coefficient. -/
theorem admitted (actual : HornerSource edge physical interval floor factor) :
    actual.program.Admits (fun time => factor * ((⟨physical.finish - physical.start, 0⟩ : Canonical) *
      ⟨turning edge actual.partials 1 (physical.start + (physical.finish - physical.start) * time), 0⟩)) := by
  have original := turningExpression_affineSource_admitted edge actual.partials 1
    actual.raw actual.raw_eq floor
    (actual.bounds.real.value + actual.bounds.imaginary.value)
    ((physical.finish - physical.start) ^ 2 * ((actual.bounds.real.value + actual.bounds.imaginary.value) *
      (actual.bounds.realDerivative.value + actual.bounds.imaginaryDerivative.value))) actual.source
  have scaled := original.scale factor
  rewrite [← actual.program_original] at scaled
  exact scaled

end HornerSource

end Purelib.Geometry.Rational.Plane.Turn.Path

end
