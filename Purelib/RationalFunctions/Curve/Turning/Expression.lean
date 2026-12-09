module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Expression

public import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Integration.Program.Comparison
public import Purelib.Data.Vector.Dependent
public import Purelib.RationalFunctions.Ascending.Rational.Affine
import Purelib.Integration.Program.Gaussian.Rational
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Geometry.Rational.Plane.Turn.Path.HalfPlane
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Polynomial.Bounds.Horner
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Actual turning expressions of original prepared curves

The original cleared edge and supplied genuine coordinate derivatives
construct finite numerator and norm-denominator tables. Actual affine
pullback retains signed and zero interval widths. Genuine bounds and
original curve denominator evidence certify the original rational program;
no desired admission, scanner reading or source identity is assumed.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational
open Purelib.Data.Rat (Interval)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Data.Rat.Bounds
open Purelib.Polynomial
open Purelib.Polynomial.Ascending
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Partition renaming Interval → SourceInterval

variable {curve : RationalCurve} {start stop : Rational}

/-- Construct the actual rational turning form from the original cleared edge and retained coordinate partials.

Both finite dense products are computed once and translated to ascending
order without normalization. The derivative bank is supplied; construction
never differentiates the curve or its cleared edge again.
-/
@[expose] def turningExpression (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter : Rational) : RationalPolynomial :=
  Turn.Path.turningExpression prepared.edge partials parameter

/-- Endpoint restriction preserves both original cleared coordinate tables in the same expression. -/
private theorem turningExpression_restrict_proof (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter first last : Rational) :
    (prepared.restrict first last).turningExpression partials parameter =
      prepared.turningExpression partials parameter := rfl

/-- Restricting the original prepared interval retains the exact same raw turning expression. -/
theorem turningExpression_restrict (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter first last : Rational) :
    (prepared.restrict first last).turningExpression partials parameter =
      prepared.turningExpression partials parameter :=
  turningExpression_restrict_proof prepared partials parameter first last

/-- The raw numerator retains the reverse spine of its actual dense determinant table. -/
private theorem turningExpression_numerator_coefficients_proof (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter : Rational) :
    (prepared.turningExpression partials parameter).numerator.coefficients =
      (prepared.edge.realPart * partials.get 1 - prepared.edge.imagPart * partials.get 0).coeffs.reverse :=
  Turn.Path.turningExpression_numerator_coefficients prepared.edge partials parameter

/-- Read every actual raw numerator coefficient without reopening the expression constructor. -/
theorem turningExpression_numerator_coefficients (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter : Rational) :
    (prepared.turningExpression partials parameter).numerator.coefficients =
      (prepared.edge.realPart * partials.get 1 - prepared.edge.imagPart * partials.get 0).coeffs.reverse :=
  turningExpression_numerator_coefficients_proof prepared partials parameter

/-- The raw denominator retains the reverse spine of its actual dense parameter-weighted norm table. -/
private theorem turningExpression_denominator_coefficients_proof (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter : Rational) :
    (prepared.turningExpression partials parameter).denominator.coefficients =
      (prepared.edge.realPart * prepared.edge.realPart +
        (DensePolynomial.constant parameter * prepared.edge.imagPart) * prepared.edge.imagPart).coeffs.reverse :=
  Turn.Path.turningExpression_denominator_coefficients prepared.edge partials parameter

/-- Read every actual raw denominator coefficient while retaining its original dense norm computation. -/
theorem turningExpression_denominator_coefficients (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter : Rational) :
    (prepared.turningExpression partials parameter).denominator.coefficients =
      (prepared.edge.realPart * prepared.edge.realPart +
        (DensePolynomial.constant parameter * prepared.edge.imagPart) * prepared.edge.imagPart).coeffs.reverse :=
  turningExpression_denominator_coefficients_proof prepared partials parameter

/-- The actual expression numerator reads the determinant of the same retained edge and partial tables. -/
theorem turningExpression_numerator (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter time : Rational) :
    Ascending.Rational.Evaluation.scalarEval time (prepared.turningExpression partials parameter).numerator =
      prepared.edge.realPart.eval time * (partials.get 1).eval time -
        prepared.edge.imagPart.eval time * (partials.get 0).eval time :=
  Turn.Path.turningExpression_numerator prepared.edge partials parameter time

/-- The actual expression denominator is the norm of the same original cleared path value. -/
theorem turningExpression_denominator (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter time : Rational) :
    Ascending.Rational.Evaluation.scalarEval time (prepared.turningExpression partials parameter).denominator =
      (Turn.Path.value prepared.edge parameter time).norm :=
  Turn.Path.turningExpression_denominator prepared.edge partials parameter time

/-- The same actual scalar tables evaluate to the turning form on the supplied original partials. -/
theorem turningExpression_eval (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter time : Rational)
    (defined : Ascending.Rational.Evaluation.scalarEval time
      (prepared.turningExpression partials parameter).denominator ≠ 0) :
    (prepared.turningExpression partials parameter).eval ⟨time, 0⟩ =
      (⟨Turn.Path.turning prepared.edge partials parameter time, 0⟩ : Canonical) :=
  Turn.Path.turningExpression_eval prepared.edge partials parameter time defined

/-- The same actual raw expression is defined on the original nonzero physical point and curve domain.

Positive denominator clearing preserves the actual nonzero position.
Its positive quadratic norm supplies the original expression's real-axis
domain; no whole-interval clearance is inferred from this pointwise fact.
-/
theorem turningExpression_defined (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter : Rational) (positive : 0 < parameter)
    (raw : RationalPolynomial) (original : raw = prepared.turningExpression partials parameter) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) (nonzero : prepared.position parameter time ≠ 0) :
    raw.Defined ⟨time, 0⟩ := by
  have actual : Turn.Path.value prepared.edge parameter time ≠ 0 := by
    rewrite [prepared.value_eq parameter time defined]
    exact Turn.Direction.scale_nonzero _ (prepared.scale_positive time defined) _ nonzero
  apply raw.defined_scalar
  rewrite [original, prepared.turningExpression_denominator]
  exact (Pair.norm_pos positive _ actual).ne'

/-- The same supplied genuine partial bank identifies the actual raw expression with physical turning.

Every derivative comes from the retained formal coefficient equations.
Both the original curve denominator and actual point nonzero witness are
consumed at the same parameter; no pointwise identity is differentiated.
-/
theorem turningExpression_physical (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2) (partialsOriginal : partials = prepared.edge.derivatives)
    (parameter : Rational) (positive : 0 < parameter) (raw : RationalPolynomial)
    (original : raw = prepared.turningExpression partials parameter) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) (nonzero : prepared.position parameter time ≠ 0) :
    raw.eval ⟨time, 0⟩ =
      (⟨Turn.Differential.eta (prepared.position parameter time)
        (prepared.tangent parameter time), 0⟩ : Canonical) := by
  have actual : Turn.Path.value prepared.edge parameter time ≠ 0 := by
    rewrite [prepared.value_eq parameter time defined]
    exact Turn.Direction.scale_nonzero _ (prepared.scale_positive time defined) _ nonzero
  rewrite [original, prepared.turningExpression_eval partials parameter time
    (by rewrite [prepared.turningExpression_denominator]; exact (Pair.norm_pos positive _ actual).ne'),
      prepared.edge_turning_parameter positive partials partialsOriginal time defined nonzero]
  rfl

/-- The actual retained affine source program admits the same original preparation's signed turning coefficient.

The original interval, raw expression and actual parameter/pullback/program
caches remain indexed by their existing owners. Genuine domain and zero
exclusion identify the formal angular coefficient; no admission or output
meaning is supplied for the target coefficient.
-/
theorem turningExpression_affineSource_admitted (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2) (partialsOriginal : partials = prepared.edge.derivatives)
    (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1)
    (lower upper numeratorBound : Rational)
    (source : RefinementProgram.AffineSource raw ⟨start, stop⟩ lower upper numeratorBound)
    (defined : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      curve.denominatorAt (start + (stop - start) * time) ≠ 0)
    (nonzero : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      prepared.position 1 (start + (stop - start) * time) ≠ 0) :
    source.program.Admits (prepared.turningCoefficient 1) := by
  have actual := source.admits (by
    intro time timeLower timeUpper
    exact prepared.turningExpression_defined partials 1 (by decide) raw rawOriginal _
      (defined time timeLower timeUpper) (nonzero time timeLower timeUpper))
  apply actual.congr
  intro time timeLower timeUpper
  have physical := prepared.turningExpression_physical partials partialsOriginal 1 (by decide) raw rawOriginal _
    (defined time timeLower timeUpper) (nonzero time timeLower timeUpper)
  change (⟨stop - start, 0⟩ : Canonical) * raw.eval ⟨start + (stop - start) * time, 0⟩ = _
  rewrite [physical]
  apply Canonical.ext
  · change (stop - start) * _ - 0 * 0 = (stop - start) * _
    ring1
  · change (stop - start) * 0 + 0 * _ = 0
    ring1

/-- The original affine pullback denominator retains the same cleared norm at its actual physical parameter. -/
theorem turningExpression_pullback_denominator (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter : Rational)
    (raw expression : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials parameter)
    (expressionOriginal : expression = raw.pullback (RationalPolynomial.affine start (stop - start)))
    (time : Rational) :
    Ascending.Rational.Evaluation.scalarEval time expression.denominator =
      (Turn.Path.value prepared.edge parameter (start + (stop - start) * time)).norm :=
  Turn.Path.turningExpression_pullback_denominator (start := start) (stop := stop)
    prepared.edge partials parameter raw expression rawOriginal expressionOriginal time

/-- Genuine cleared norm and determinant bounds certify the same original affine pullback tables.

The inequalities concern the actual retained path values and supplied
partials throughout the complete unit cell. Positivity is supplied as a
uniform floor, independently of any pointwise domain proof.
-/
theorem turningExpression_bounds (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter : Rational)
    (raw expression : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials parameter)
    (expressionOriginal : expression = raw.pullback (RationalPolynomial.affine start (stop - start)))
    (lower upper numeratorBound : Rational) (positive : 0 < lower) (numeratorNonnegative : 0 ≤ numeratorBound)
    (normBounds : ∀ time, 0 ≤ time → time ≤ 1 →
      lower ≤ (Turn.Path.value prepared.edge parameter (start + (stop - start) * time)).norm ∧
        (Turn.Path.value prepared.edge parameter (start + (stop - start) * time)).norm ≤ upper)
    (numeratorBounds : ∀ time, 0 ≤ time → time ≤ 1 →
      ((stop - start) * (prepared.edge.realPart.eval (start + (stop - start) * time) *
        (partials.get 1).eval (start + (stop - start) * time) -
          prepared.edge.imagPart.eval (start + (stop - start) * time) *
            (partials.get 0).eval (start + (stop - start) * time))) ^ 2 ≤ numeratorBound) :
    RefinementProgram.RationalBounds expression lower upper numeratorBound :=
  Turn.Path.turningExpression_bounds (start := start) (stop := stop) prepared.edge partials parameter
    raw expression rawOriginal expressionOriginal lower upper numeratorBound positive numeratorNonnegative
    normBounds numeratorBounds

/-- The actual affine pullback reads the original curve's true signed interval coefficient.

The genuine original derivative equations supply the cleared tangent law.
The positive cleared norm excludes zero at that same physical point;
the original curve denominator remains a separate required domain.
-/
theorem turningExpression_coefficient (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2) (partialsOriginal : partials = prepared.edge.derivatives)
    (parameter : Rational) (positive : 0 < parameter)
    (raw expression : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials parameter)
    (expressionOriginal : expression = raw.pullback (RationalPolynomial.affine start (stop - start)))
    (time : Rational) (defined : curve.denominatorAt (start + (stop - start) * time) ≠ 0)
    (normNonzero : (Turn.Path.value prepared.edge parameter (start + (stop - start) * time)).norm ≠ 0) :
    expression.eval ⟨time, 0⟩ = prepared.turningCoefficient parameter time := by
  let original := start + (stop - start) * time
  have pointNonzero : prepared.position parameter original ≠ 0 := by
    intro zero
    apply normNonzero
    rewrite [prepared.value_eq parameter original defined, zero]
    change ((curve.denominatorAt original).normSq * 0) * ((curve.denominatorAt original).normSq * 0) +
      parameter * ((curve.denominatorAt original).normSq * 0) * ((curve.denominatorAt original).normSq * 0) = 0
    ring1
  have rawDefined : raw.Defined ⟨original, 0⟩ := by
    apply raw.defined_scalar
    rewrite [rawOriginal, prepared.turningExpression_denominator]
    exact normNonzero
  rewrite [expressionOriginal, RationalPolynomial.pullback_eval _ _ _
    (RationalPolynomial.affine_defined start (stop - start) _)
    (by rewrite [RationalPolynomial.affine_eval]; exact rawDefined),
    RationalPolynomial.affine_derivativeEval, RationalPolynomial.affine_eval, rawOriginal,
    prepared.turningExpression_eval partials parameter original
      (by rewrite [prepared.turningExpression_denominator]; exact normNonzero),
    prepared.edge_turning_parameter positive partials partialsOriginal original defined pointNonzero]
  apply Data.Gaussian.Basic.ext
  · change (stop - start) * _ - 0 * 0 = (stop - start) * _
    ring1
  · change (stop - start) * 0 + 0 * _ = 0
    ring1

/-- Positive actual affine-source denominator bounds derive admission on the same original curve domain.

The original source already retains its actual parameter, pullback tables,
program and genuine whole-cell bounds. Their positive denominator floor
excludes a zero original cleared norm. The actual curve domain and retained
formal partials then identify that same program's physical coefficient.
-/
theorem turningExpression_affineSource_admitted_of_domain {parameter : Rational} (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2) (partialsOriginal : partials = prepared.edge.derivatives)
    (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials parameter)
    (lower upper numeratorBound : Rational)
    (source : RefinementProgram.AffineSource raw ⟨start, stop⟩ lower upper numeratorBound)
    (defined : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      curve.denominatorAt (start + (stop - start) * time) ≠ 0)
    (positive : 0 < parameter) :
    source.program.Admits (prepared.turningCoefficient parameter) := by
  have admitted := RefinementProgram.ofRational_admits source.expression lower upper numeratorBound source.bounds
  rewrite [← source.program_eq] at admitted
  apply admitted.congr
  intro time timeLower timeUpper
  have expressionOriginal : source.expression = raw.pullback (RationalPolynomial.affine start (stop - start)) :=
    source.expression_eq.trans (congrArg (fun map => raw.pullback map) source.parameter_eq)
  have normLower := (source.bounds.2.2 time timeLower timeUpper).1
  rewrite [expressionOriginal, RationalPolynomial.pullback_affine_denominator_eval, rawOriginal,
    prepared.turningExpression_denominator] at normLower
  have normNonzero := (source.bounds.1.trans_le normLower).ne'
  have coefficient := prepared.turningExpression_coefficient partials partialsOriginal parameter positive
    raw source.expression rawOriginal expressionOriginal time (defined time timeLower timeUpper) normNonzero
  exact coefficient

/-- Adopt the same genuine finite rational program as the original prepared curve's angular source.

All reciprocal, residual, scaled numerator and schedule caches are actual
supplied original inputs. Their constructor equation retains the program;
uniform bounds and original curve-domain evidence derive admission.
No program, derivative bank, observation or source fold is reconstructed.
-/
theorem turningExpression_admitted (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2) (partialsOriginal : partials = prepared.edge.derivatives)
    (parameter : Rational) (positive : 0 < parameter)
    (raw expression : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials parameter)
    (expressionOriginal : expression = raw.pullback (RationalPolynomial.affine start (stop - start)))
    (lower upper numeratorBound reciprocal : Rational)
    (bounds : RefinementProgram.RationalBounds expression lower upper numeratorBound)
    (reciprocalOriginal : reciprocal = upper⁻¹)
    (scaledNumerator residual : Ascending.Rational.Basic.CoefficientPolynomial)
    (scaledOriginal : scaledNumerator = Ascending.Rational.Basic.scale reciprocal expression.numerator)
    (residualOriginal : residual = Ascending.Rational.Reciprocal.residual expression.denominator reciprocal)
    (block : Nat) (blockOriginal : block = Contraction.block lower upper)
    (program : RefinementProgram)
    (programOriginal : program = RefinementProgram.ofRationalCaches expression lower upper numeratorBound reciprocal
      bounds reciprocalOriginal scaledNumerator residual scaledOriginal residualOriginal block blockOriginal)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt (start + (stop - start) * time) ≠ 0) :
    program.Admits (prepared.turningCoefficient parameter) := by
  have admitted := RefinementProgram.ofRationalCaches_admits expression lower upper numeratorBound reciprocal
    bounds reciprocalOriginal scaledNumerator residual scaledOriginal residualOriginal block blockOriginal
  rewrite [← programOriginal] at admitted
  apply admitted.congr
  intro time first last
  have normPositive : 0 < (Turn.Path.value prepared.edge parameter (start + (stop - start) * time)).norm := by
    have floor := (bounds.2.2 time first last).1
    rewrite [prepared.turningExpression_pullback_denominator partials parameter raw expression rawOriginal
      expressionOriginal time] at floor
    exact bounds.1.trans_le floor
  exact prepared.turningExpression_coefficient partials partialsOriginal parameter positive raw expression rawOriginal
    expressionOriginal time (defined time first last) normPositive.ne'

section BoundedSources

variable (prepared : Prepared curve start stop) (interval : Interval.Bounds)
variable (partials : VectorData (DensePolynomial Rational) 2)
variable (realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds : Horner)
variable (realOriginal : realBounds = Lipschitz.denseHornerSqBounds prepared.edge.realPart interval)
variable (imaginaryOriginal : imaginaryBounds = Lipschitz.denseHornerSqBounds prepared.edge.imagPart interval)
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
    (normLower : ∀ time, interval.Contains time → floor ≤ (Turn.Path.value prepared.edge 1 time).norm)
    (raw expression : RationalPolynomial)
    (rawOriginal : raw = prepared.turningExpression partials 1)
    (expressionOriginal : expression = raw.pullback (RationalPolynomial.affine start (stop - start))) :
    RefinementProgram.RationalBounds expression floor
      (realBounds.value + imaginaryBounds.value)
      ((stop - start) ^ 2 *
        ((realBounds.value + imaginaryBounds.value) *
          (realDerivativeBounds.value + imaginaryDerivativeBounds.value))) :=
  Turn.Path.turningExpression_horner_bounds (start := start) (stop := stop) prepared.edge interval partials
    realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal initial terminal
    floor positive normLower raw expression rawOriginal expressionOriginal

/-- Construct the same physical angular source from its retained genuine norm floor and polynomial-bound caches.

The supplied original floor and four Horner readings determine the actual
whole-cell bounds. The existing affine source operation computes the
parameter, pullback and reciprocal program once. No curve preparation,
partial bank, bound cache, output or geometric scanner is constructed.
-/
def horner_source (floor : Rational) (positive : 0 < floor)
    (normLower : ∀ time, interval.Contains time → floor ≤ (Turn.Path.value prepared.edge 1 time).norm)
    (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1) :
    RefinementProgram.AffineSource raw ⟨start, stop⟩ floor (realBounds.value + imaginaryBounds.value)
      ((stop - start) ^ 2 *
        ((realBounds.value + imaginaryBounds.value) *
          (realDerivativeBounds.value + imaginaryDerivativeBounds.value))) :=
  Turn.Path.horner_source (start := start) (stop := stop) prepared.edge interval partials
    realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal initial terminal
    floor positive normLower raw rawOriginal

/-- The complete original source factory delegates to the same retained edge, partials and bound caches. -/
theorem horner_source_edge (floor : Rational) (positive : 0 < floor)
    (normLower : ∀ time, interval.Contains time → floor ≤ (Turn.Path.value prepared.edge 1 time).norm)
    (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1) :
    prepared.horner_source interval partials realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
      realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal initial terminal
      floor positive normLower raw rawOriginal =
    Turn.Path.horner_source prepared.edge interval partials
      realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
      realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal initial terminal
      floor positive normLower raw rawOriginal := by rfl

/-- The same strict cell and four actual Horner caches certify its original affine angular source tables.

The retained original pivot certificate supplies the genuine norm floor;
the shared whole-interval bound proof retains all actual polynomial tables.
-/
theorem turningExpression_halfPlane_bounds (cell : Turn.Path.HalfPlane prepared.edge interval)
    (raw expression : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1)
    (expressionOriginal : expression = raw.pullback (RationalPolynomial.affine start (stop - start))) :
    RefinementProgram.RationalBounds expression cell.pivotCertificate.squaredFloor
      (realBounds.value + imaginaryBounds.value)
      ((stop - start) ^ 2 *
        ((realBounds.value + imaginaryBounds.value) *
          (realDerivativeBounds.value + imaginaryDerivativeBounds.value))) :=
  prepared.turningExpression_horner_bounds interval partials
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
def halfPlane_source_of_floor (cell : Turn.Path.HalfPlane prepared.edge interval)
    (floor : Rational) (floorOriginal : floor = cell.pivotCertificate.squaredFloor)
    (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1) :
    RefinementProgram.AffineSource raw ⟨start, stop⟩ floor (realBounds.value + imaginaryBounds.value)
      ((stop - start) ^ 2 *
        ((realBounds.value + imaginaryBounds.value) *
          (realDerivativeBounds.value + imaginaryDerivativeBounds.value))) :=
  prepared.horner_source interval partials
    realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal initial terminal
    floor (floorOriginal.symm ▸ cell.pivotCertificate.squaredFloor_pos)
    (fun _ inside => floorOriginal.symm ▸ cell.norm_one_lower inside) raw rawOriginal

/-- Construct one genuine physical angular source from the actual strict cell and original polynomial-bound caches.

The original raw table is supplied once. The strict certificate floor is
materialized once before delegation to the same retained-floor constructor.
No preparation, derivative bank, scanner or output observer is constructed.
-/
def halfPlane_source (cell : Turn.Path.HalfPlane prepared.edge interval)
    (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1) :
    RefinementProgram.AffineSource raw ⟨start, stop⟩ cell.pivotCertificate.squaredFloor
      (realBounds.value + imaginaryBounds.value)
      ((stop - start) ^ 2 *
        ((realBounds.value + imaginaryBounds.value) *
          (realDerivativeBounds.value + imaginaryDerivativeBounds.value))) :=
  let floor := cell.pivotCertificate.squaredFloor
  prepared.halfPlane_source_of_floor interval partials
    realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal initial terminal
    cell floor rfl raw rawOriginal

/-- Construct a genuine whole-cover angular source from the same retained leaf floors and their cached minimum.

The exact displayed floor list belongs to the original cover's strict
leaves. Its retained minimum is positive and bounds the whole cleared
norm. The same supplied polynomial/Horner caches construct one actual
affine source without rereading any leaf certificate at runtime.
-/
def cover_source (cover : Turn.Path.Cover prepared.edge interval) (floors : List Rational)
    (floorsOriginal : floors = cover.leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor))
    (floor : Rational) (floorOriginal : floor = Data.Rat.List.Minimum.positiveMinimum floors)
    (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1) :
    RefinementProgram.AffineSource raw ⟨start, stop⟩ floor (realBounds.value + imaginaryBounds.value)
      ((stop - start) ^ 2 *
        ((realBounds.value + imaginaryBounds.value) *
          (realDerivativeBounds.value + imaginaryDerivativeBounds.value))) :=
  prepared.horner_source interval partials
    realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal initial terminal
    floor (floorOriginal.symm ▸ cover.leaves_floor_positive floors floorsOriginal)
    (fun _ inside => floorOriginal.symm ▸ cover.norm_one_lower floors floorsOriginal inside) raw rawOriginal

omit initial terminal in
/-- Shared original tables bound the true signed affine source on any supplied contained physical interval.

Endpoint restriction preserves the parent's cleared coordinate and formal
partial tables. The two actual endpoints may descend or coincide; their
squared signed Jacobian determines the numerator bound.
-/
theorem turningExpression_interval_horner_bounds
    (physical : SourceInterval)
    (physicalInitial : interval.Contains physical.start) (physicalTerminal : interval.Contains physical.finish)
    (floor : Rational) (positive : 0 < floor)
    (normLower : ∀ time, interval.Contains time → floor ≤ (Turn.Path.value prepared.edge 1 time).norm)
    (raw expression : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1)
    (expressionOriginal : expression = raw.pullback
      (RationalPolynomial.affine physical.start (physical.finish - physical.start))) :
    RefinementProgram.RationalBounds expression floor (realBounds.value + imaginaryBounds.value)
      ((physical.finish - physical.start) ^ 2 *
        ((realBounds.value + imaginaryBounds.value) *
          (realDerivativeBounds.value + imaginaryDerivativeBounds.value))) :=
  (prepared.restrict physical.start physical.finish).turningExpression_horner_bounds interval partials
    realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal physicalInitial physicalTerminal
    floor positive normLower raw expression
    (rawOriginal.trans (prepared.turningExpression_restrict partials 1 physical.start physical.finish).symm)
    expressionOriginal

omit initial terminal in
/-- Construct one actual contained-interval source with the parent's shared reciprocal and contraction schedule.

Only the new interval's affine parameter, pulled quotient, scaled numerator,
residual and program are computed here. The original raw expression, floor,
Horner tables, reciprocal and block remain supplied caches. Genuine whole-cell
bounds derive from those same tables before the original cache adopter runs.
-/
def interval_horner_source (physical : SourceInterval)
    (physicalInitial : interval.Contains physical.start) (physicalTerminal : interval.Contains physical.finish)
    (floor : Rational) (positive : 0 < floor)
    (normLower : ∀ time, interval.Contains time → floor ≤ (Turn.Path.value prepared.edge 1 time).norm)
    (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1)
    (reciprocal : Rational) (reciprocalOriginal : reciprocal = (realBounds.value + imaginaryBounds.value)⁻¹)
    (block : Nat) (blockOriginal : block = Contraction.block floor (realBounds.value + imaginaryBounds.value)) :
    RefinementProgram.AffineSource raw physical floor (realBounds.value + imaginaryBounds.value)
      ((physical.finish - physical.start) ^ 2 *
        ((realBounds.value + imaginaryBounds.value) *
          (realDerivativeBounds.value + imaginaryDerivativeBounds.value))) :=
  let parameter := RationalPolynomial.affine physical.start (physical.finish - physical.start)
  let pulled := raw.pullback parameter
  let scaledNumerator := Rational.Basic.scale reciprocal pulled.numerator
  let residual := Rational.Reciprocal.residual pulled.denominator reciprocal
  have bounds := prepared.turningExpression_interval_horner_bounds interval partials
    realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal
    physical physicalInitial physicalTerminal floor positive normLower raw pulled rawOriginal rfl
  RefinementProgram.AffineSource.ofCaches raw physical floor (realBounds.value + imaginaryBounds.value)
    ((physical.finish - physical.start) ^ 2 *
      ((realBounds.value + imaginaryBounds.value) * (realDerivativeBounds.value + imaginaryDerivativeBounds.value)))
    parameter rfl pulled rfl bounds reciprocal reciprocalOriginal scaledNumerator residual rfl rfl block blockOriginal

section IntervalSources

omit initial terminal

variable {count : Nat} (physical : Fin count → SourceInterval)
variable (physicalInitial : ∀ index, interval.Contains (physical index).start)
variable (physicalTerminal : ∀ index, interval.Contains (physical index).finish)
variable (floor : Rational) (positive : 0 < floor)
variable (normLower : ∀ time, interval.Contains time → floor ≤ (Turn.Path.value prepared.edge 1 time).norm)
variable (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1)
variable (reciprocal : Rational) (reciprocalOriginal : reciprocal = (realBounds.value + imaginaryBounds.value)⁻¹)
variable (block : Nat) (blockOriginal : block = Contraction.block floor (realBounds.value + imaginaryBounds.value))

/-- Materialize actual contained physical-interval sources once from the same original parent bounds and caches.

Each original index retains its own physical endpoints, affine parameter,
pulled expression and program. The original preparation, raw expression,
Horner tables, norm floor, reciprocal and contraction block are shared
outside the entry builder. Endpoints may descend or coincide; the squared
signed interval span determines each genuine numerator bound. No scan,
preparation, output, head observation or source fold is constructed.
-/
def interval_horner_sources : DependentVector (fun index =>
    RefinementProgram.AffineSource raw (physical index) floor (realBounds.value + imaginaryBounds.value)
      (((physical index).finish - (physical index).start) ^ 2 *
        ((realBounds.value + imaginaryBounds.value) *
          (realDerivativeBounds.value + imaginaryDerivativeBounds.value)))) :=
  DependentVector.ofFn (fun index => prepared.interval_horner_source interval partials
    realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal
    (physical index) (physicalInitial index) (physicalTerminal index) floor positive normLower
    raw rawOriginal reciprocal reciprocalOriginal block blockOriginal)

/-- Reading one saved interval source returns its exact original affine-cache construction. -/
theorem interval_horner_sources_get (index : Fin count) :
    (prepared.interval_horner_sources interval partials
      realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
      realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal
      physical physicalInitial physicalTerminal floor positive normLower raw rawOriginal
      reciprocal reciprocalOriginal block blockOriginal).get index =
      prepared.interval_horner_source interval partials
        realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
        realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal
        (physical index) (physicalInitial index) (physicalTerminal index) floor positive normLower
        raw rawOriginal reciprocal reciprocalOriginal block blockOriginal :=
  DependentVector.ofFn_get _ index

end IntervalSources

end BoundedSources

/-- Genuine saved interval sources admit the same supplied original restricted preparations.

The original source tuples retain their exact programs, affine pullbacks
and positive quotient bounds. Actual physical curve-domain evidence and
the parent's formal derivative tables identify each source coefficient.
The supplied preparation cache is adopted through its original restriction
equation; no preparation, source program or derivative bank is rebuilt.
-/
theorem interval_sources_admitted {parameter : Rational} (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2)
    (partialsOriginal : partials = prepared.edge.derivatives)
    (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials parameter)
    {count : Nat} (physical : Fin count → SourceInterval)
    (lower upper : Rational) (numeratorBound : Fin count → Rational)
    (sources : DependentVector (fun index =>
      RefinementProgram.AffineSource raw (physical index) lower upper (numeratorBound index)))
    (pieces : DependentVector (fun index => Prepared curve (physical index).start (physical index).finish))
    (piecesOriginal : ∀ index, pieces.get index =
      prepared.restrict (physical index).start (physical index).finish)
    (defined : ∀ index time, 0 ≤ time → time ≤ 1 → curve.denominatorAt
      ((physical index).start + ((physical index).finish - (physical index).start) * time) ≠ 0)
    (index : Fin count) (positive : 0 < parameter) :
    (sources.get index).program.Admits ((pieces.get index).turningCoefficient parameter) := by
  rewrite [piecesOriginal index]
  exact turningExpression_affineSource_admitted_of_domain
    (prepared.restrict (physical index).start (physical index).finish) partials partialsOriginal raw
      (rawOriginal.trans (prepared.turningExpression_restrict partials parameter
        (physical index).start (physical index).finish).symm)
      lower upper (numeratorBound index) (sources.get index) (defined index) (positive := positive)

/-- The same retained cleared edge and partial tables determine the same original raw turning expression.

The preparation curves and endpoint indices may differ. Their actual
cleared-edge equality identifies the original coefficient construction;
no curve, derivative, expression, program or output is rebuilt by the law.
-/
theorem turningExpression_eq_of_edge {targetCurve : RationalCurve} {targetStart targetStop : Rational}
    (prepared : Prepared curve start stop) (target : Prepared targetCurve targetStart targetStop)
    (same : prepared.edge = target.edge) (partials : VectorData (DensePolynomial Rational) 2)
    (parameter : Rational) :
    prepared.turningExpression partials parameter = target.turningExpression partials parameter := by
  dsimp only [turningExpression]
  rewrite [same]
  rfl

section QuadraticSources

variable (prepared : Prepared curve start stop) (interval : Interval.Bounds)
variable (partials : VectorData (DensePolynomial Rational) 2)
variable (realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds : Horner)
variable (realOriginal : realBounds = Lipschitz.denseHornerSqBounds prepared.edge.realPart interval)
variable (imaginaryOriginal : imaginaryBounds = Lipschitz.denseHornerSqBounds prepared.edge.imagPart interval)
variable (realDerivativeOriginal : realDerivativeBounds = Lipschitz.denseHornerSqBounds (partials.get 0) interval)
variable (imaginaryDerivativeOriginal :
  imaginaryDerivativeBounds = Lipschitz.denseHornerSqBounds (partials.get 1) interval)
variable (initial : interval.Contains start) (terminal : interval.Contains stop)

include realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal initial terminal

/-- The original coordinate bounds control the actual positive-parameter turning tables.

The retained Euclidean floor is scaled by the smaller of one and the
actual parameter. The denominator ceiling weights the same imaginary
Horner reading; the original determinant numerator and signed width are
unchanged, including descending and stationary intervals.
-/
theorem quadratic_horner_bounds (parameter : Rational) (parameterPositive : 0 < parameter)
    (floor : Rational) (positive : 0 < floor)
    (normLower : ∀ time, interval.Contains time → floor ≤ (Turn.Path.value prepared.edge 1 time).norm)
    (raw expression : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials parameter)
    (expressionOriginal : expression = raw.pullback (RationalPolynomial.affine start (stop - start))) :
    RefinementProgram.RationalBounds expression (min 1 parameter * floor)
      (realBounds.value + parameter * imaginaryBounds.value)
      ((stop - start) ^ 2 *
        ((realBounds.value + imaginaryBounds.value) *
          (realDerivativeBounds.value + imaginaryDerivativeBounds.value))) := by
  let euclideanRaw := prepared.turningExpression partials 1
  let euclidean := euclideanRaw.pullback (RationalPolynomial.affine start (stop - start))
  have original := prepared.turningExpression_horner_bounds interval partials
    realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal initial terminal
    floor positive normLower euclideanRaw euclidean rfl rfl
  have weightPositive : 0 < min 1 parameter := Basic.lt_min (by decide) parameterPositive
  refine ⟨Arithmetic.mul_pos_direct weightPositive positive, original.2.1, ?_⟩
  intro time first last
  have inside : interval.Contains (start + (stop - start) * time) := by
    have actual := Box.coordinate_between initial terminal ⟨first, last⟩
    exact (show start + time * (stop - start) = start + (stop - start) * time by ring1) ▸ actual
  rewrite [prepared.turningExpression_pullback_denominator partials parameter raw expression
    rawOriginal expressionOriginal]
  refine ⟨?_, ?_, ?_⟩
  · have floorBound := Arithmetic.mul_le_mul_of_nonneg_left_direct (normLower _ inside) weightPositive.le
    have weighted := Pair.scaled_square_sum_le_norm
      (Turn.Path.value prepared.edge parameter (start + (stop - start) * time))
    have coordinate : (Turn.Path.value prepared.edge 1 (start + (stop - start) * time)).norm =
        (Turn.Path.value prepared.edge parameter (start + (stop - start) * time)).re ^ 2 +
          (Turn.Path.value prepared.edge parameter (start + (stop - start) * time)).im ^ 2 := by
      change prepared.edge.realPart.eval (start + (stop - start) * time) *
          prepared.edge.realPart.eval (start + (stop - start) * time) +
        1 * prepared.edge.imagPart.eval (start + (stop - start) * time) *
          prepared.edge.imagPart.eval (start + (stop - start) * time) =
        prepared.edge.realPart.eval (start + (stop - start) * time) ^ 2 +
          prepared.edge.imagPart.eval (start + (stop - start) * time) ^ 2
      ring1
    rewrite [coordinate] at floorBound
    exact floorBound.trans weighted
  · have real : prepared.edge.realPart.eval (start + (stop - start) * time) ^ 2 ≤ realBounds.value := by
      rewrite [realOriginal]
      exact Lipschitz.eval_sq_le prepared.edge.realPart interval inside
    have imaginary : prepared.edge.imagPart.eval (start + (stop - start) * time) ^ 2 ≤ imaginaryBounds.value := by
      rewrite [imaginaryOriginal]
      exact Lipschitz.eval_sq_le prepared.edge.imagPart interval inside
    have reading : (Turn.Path.value prepared.edge parameter (start + (stop - start) * time)).norm =
        prepared.edge.realPart.eval (start + (stop - start) * time) ^ 2 +
          parameter * prepared.edge.imagPart.eval (start + (stop - start) * time) ^ 2 := by
      change prepared.edge.realPart.eval (start + (stop - start) * time) *
          prepared.edge.realPart.eval (start + (stop - start) * time) +
        parameter * prepared.edge.imagPart.eval (start + (stop - start) * time) *
          prepared.edge.imagPart.eval (start + (stop - start) * time) =
        prepared.edge.realPart.eval (start + (stop - start) * time) ^ 2 +
          parameter * prepared.edge.imagPart.eval (start + (stop - start) * time) ^ 2
      ring1
    exact reading.trans_le (Arithmetic.add_le_add_direct real
      (Arithmetic.mul_le_mul_of_nonneg_left_direct imaginary parameterPositive.le))
  · have numerator := (original.2.2 time first last).2.2
    dsimp only [euclidean, euclideanRaw] at numerator
    rewrite [RationalPolynomial.pullback_affine_numerator_eval,
      prepared.turningExpression_numerator] at numerator
    rewrite [expressionOriginal, RationalPolynomial.pullback_affine_numerator_eval, rawOriginal,
      prepared.turningExpression_numerator]
    exact numerator

omit initial terminal in
/-- The same weighted tables bound every contained signed physical restriction without dividing its width. -/
theorem quadratic_interval_horner_bounds (parameter : Rational) (parameterPositive : 0 < parameter)
    (physical : SourceInterval)
    (physicalInitial : interval.Contains physical.start) (physicalTerminal : interval.Contains physical.finish)
    (floor : Rational) (positive : 0 < floor)
    (normLower : ∀ time, interval.Contains time → floor ≤ (Turn.Path.value prepared.edge 1 time).norm)
    (raw expression : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials parameter)
    (expressionOriginal : expression = raw.pullback
      (RationalPolynomial.affine physical.start (physical.finish - physical.start))) :
    RefinementProgram.RationalBounds expression (min 1 parameter * floor)
      (realBounds.value + parameter * imaginaryBounds.value)
      ((physical.finish - physical.start) ^ 2 *
        ((realBounds.value + imaginaryBounds.value) *
          (realDerivativeBounds.value + imaginaryDerivativeBounds.value))) :=
  (prepared.restrict physical.start physical.finish).quadratic_horner_bounds interval partials
    realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal physicalInitial physicalTerminal
    parameter parameterPositive floor positive normLower raw expression
    (rawOriginal.trans (prepared.turningExpression_restrict partials parameter physical.start physical.finish).symm)
    expressionOriginal

omit initial terminal in
/-- Construct one original positive-parameter interval source with the supplied shared reciprocal and schedule.

Only the actual interval pullback, scaled numerator, residual and programme
are computed. The root preparation, coordinate and derivative Horner
caches, genuine floor, weighted ceiling and shared contraction data retain
their original owners.
-/
def quadratic_interval_horner_source (parameter : Rational) (parameterPositive : 0 < parameter)
    (physical : SourceInterval)
    (physicalInitial : interval.Contains physical.start) (physicalTerminal : interval.Contains physical.finish)
    (floor : Rational) (positive : 0 < floor)
    (normLower : ∀ time, interval.Contains time → floor ≤ (Turn.Path.value prepared.edge 1 time).norm)
    (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials parameter)
    (reciprocal : Rational)
    (reciprocalOriginal : reciprocal = (realBounds.value + parameter * imaginaryBounds.value)⁻¹)
    (block : Nat)
    (blockOriginal : block = Contraction.block (min 1 parameter * floor)
      (realBounds.value + parameter * imaginaryBounds.value)) :
    RefinementProgram.AffineSource raw physical (min 1 parameter * floor)
      (realBounds.value + parameter * imaginaryBounds.value)
      ((physical.finish - physical.start) ^ 2 *
        ((realBounds.value + imaginaryBounds.value) *
          (realDerivativeBounds.value + imaginaryDerivativeBounds.value))) :=
  let affine := RationalPolynomial.affine physical.start (physical.finish - physical.start)
  let pulled := raw.pullback affine
  let scaledNumerator := Rational.Basic.scale reciprocal pulled.numerator
  let residual := Rational.Reciprocal.residual pulled.denominator reciprocal
  have bounds := prepared.quadratic_interval_horner_bounds interval partials
    realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal
    parameter parameterPositive physical physicalInitial physicalTerminal floor positive normLower
    raw pulled rawOriginal rfl
  RefinementProgram.AffineSource.ofCaches raw physical (min 1 parameter * floor)
    (realBounds.value + parameter * imaginaryBounds.value)
    ((physical.finish - physical.start) ^ 2 *
      ((realBounds.value + imaginaryBounds.value) * (realDerivativeBounds.value + imaginaryDerivativeBounds.value)))
    affine rfl pulled rfl bounds reciprocal reciprocalOriginal scaledNumerator residual rfl rfl block blockOriginal

end QuadraticSources

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Pullback

open Purelib
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration
open Purelib.Integration.Partition renaming Interval → SourceInterval

/-- An original differential pullback admits its same supplied affine source on either signed endpoint restriction.

Both endpoints lie in the retained physical domain. Their affine segment
therefore stays in that same domain even when its endpoints descend or
coincide. Genuine original quotient bounds and the actual pullback identity
derive admission of the saved program on the supplied original preparation;
no source factory, angular target or scanner relation is assumed.
-/
theorem affineSource_admitted {curve : RationalCurve} {start stop parameter : Rational}
    {prepared : Prepared curve start stop} {expression : RationalPolynomial} {interval : Interval.Bounds}
    (pullback : Pullback prepared expression parameter interval)
    (physical : SourceInterval)
    (initial : interval.Contains physical.start) (terminal : interval.Contains physical.finish)
    (piece : Prepared curve physical.start physical.finish) (lower upper numeratorBound : Rational)
    (source : RefinementProgram.AffineSource expression physical lower upper numeratorBound) :
    source.program.Admits (piece.turningCoefficient parameter) := by
  have inside (time : Rational) (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
      interval.Contains (Partition.Affine.sourceParameter physical time) := by
    have actual := Geometry.Rational.Box.coordinate_between initial terminal ⟨timeLower, timeUpper⟩
    exact (show Partition.Affine.sourceParameter physical time =
      physical.start + time * (physical.finish - physical.start) by
        dsimp only [Partition.Affine.sourceParameter]
        ring1) ▸ actual
  apply (source.admits (fun time timeLower timeUpper =>
    pullback.expressionDefined _ (inside time timeLower timeUpper))).congr
  intro time timeLower timeUpper
  have identity := pullback.identity _ (inside time timeLower timeUpper)
  change expression.eval (⟨Partition.Affine.sourceParameter physical time, 0⟩ : Canonical) =
    (⟨Turn.Differential.eta
      (prepared.position parameter (Partition.Affine.sourceParameter physical time))
      (prepared.tangent parameter (Partition.Affine.sourceParameter physical time)),
      0⟩ : Canonical) at identity
  have coefficient := (prepared.restrict physical.start physical.finish).turningCoefficient_congr
    piece rfl rfl rfl parameter time
  apply Eq.trans ?_ coefficient
  dsimp only [Partition.Affine.sourceParameter] at identity ⊢
  rewrite [identity]
  dsimp only [Prepared.turningCoefficient]
  rewrite [Prepared.restrict_position, Prepared.restrict_tangent]
  apply Canonical.ext
  · change (physical.finish - physical.start) * _ - 0 * 0 = _
    ring1
  · change (physical.finish - physical.start) * 0 + 0 * _ = 0
    ring1

/-- The same original unit-interval source program admits the retained physical preparation's angular coefficient.

The supplied expression admission belongs to the original source program.
Actual endpoint containment and the original differential identity transport
its coefficient to the same physical preparation. The unit Jacobian is
explicit; no affine source program or duplicate observation is constructed.
-/
theorem unit_program_admitted {curve : RationalCurve} {parameter : Rational}
    {prepared : Prepared curve 0 1} {expression : RationalPolynomial} {interval : Interval.Bounds}
    (pullback : Pullback prepared expression parameter interval)
    (initial : interval.Contains 0) (terminal : interval.Contains 1) (program : RefinementProgram)
    (admitted : program.Admits (fun time => expression.eval (Data.Gaussian.Cast.Path.ofCoordinate time))) :
    program.Admits (prepared.turningCoefficient parameter) := by
  apply admitted.congr
  intro time timeLower timeUpper
  have inside := Geometry.Rational.Box.coordinate_between initial terminal ⟨timeLower, timeUpper⟩
  rewrite [show (0 : Rational) + time * (1 - 0) = time by ring1] at inside
  have identity := pullback.identity time inside
  apply identity.trans
  change (⟨_, 0⟩ : Canonical) =
    (⟨(1 - 0) * Turn.Differential.eta
      (prepared.position parameter (0 + (1 - 0) * time))
      (prepared.tangent parameter (0 + (1 - 0) * time)), 0⟩ : Canonical)
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
  apply Canonical.ext
  · change _ = (1 - 0) * _
    ring1
  · rfl

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Pullback

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational
open Purelib.Data.Rat (Interval)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Data.Rat.Bounds
open Purelib.Polynomial
open Purelib.Polynomial.Ascending
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

variable {curve : RationalCurve} {start stop : Rational}

/-- Retain the actual polynomial bounds, affine angular source and scaled programme observation.

The tuple is indexed by the original preparation, bound interval, positive
cleared-norm floor and signed scalar. Every polynomial cache retains its
factory equation. Its existing affine source and complete observation
remain supplied objects; no second programme or observer is introduced.
-/
abbrev HornerSource (prepared : Prepared curve start stop) (interval : Interval.Bounds)
    (floor : Rational) (factor : Canonical) :=
  Turn.Path.HornerSource prepared.edge ⟨start, stop⟩ interval floor factor

namespace HornerSource

variable {interval : Interval.Bounds} {floor : Rational} {factor : Canonical}
variable {prepared : Prepared curve start stop}

/-- Adopt all original angular-source caches and the complete scaled observation verbatim. -/
def ofCaches
    (partials : VectorData (DensePolynomial Rational) 2) (partialsOriginal : partials = prepared.edge.derivatives)
    (real imaginary realDerivative imaginaryDerivative : Horner)
    (realOriginal : real = Lipschitz.denseHornerSqBounds prepared.edge.realPart interval)
    (imaginaryOriginal : imaginary = Lipschitz.denseHornerSqBounds prepared.edge.imagPart interval)
    (realDerivativeOriginal : realDerivative = Lipschitz.denseHornerSqBounds (partials.get 0) interval)
    (imaginaryDerivativeOriginal : imaginaryDerivative = Lipschitz.denseHornerSqBounds (partials.get 1) interval)
    (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1)
    (source : RefinementProgram.AffineSource raw ⟨start, stop⟩ floor (real.value + imaginary.value)
      ((stop - start) ^ 2 * ((real.value + imaginary.value) * (realDerivative.value + imaginaryDerivative.value))))
    (scaled : RefinementProgram) (scaledOriginal : scaled = source.program.scale factor)
    (observation : scaled.Observation) : HornerSource prepared interval floor factor :=
  Turn.Path.HornerSource.ofCaches partials partialsOriginal real imaginary realDerivative imaginaryDerivative
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal raw rawOriginal
    source scaled scaledOriginal observation

/-- The cache adopter retains every supplied field and its original ownership equation. -/
theorem ofCaches_original
    (partials : VectorData (DensePolynomial Rational) 2) (partialsOriginal : partials = prepared.edge.derivatives)
    (real imaginary realDerivative imaginaryDerivative : Horner)
    (realOriginal : real = Lipschitz.denseHornerSqBounds prepared.edge.realPart interval)
    (imaginaryOriginal : imaginary = Lipschitz.denseHornerSqBounds prepared.edge.imagPart interval)
    (realDerivativeOriginal : realDerivative = Lipschitz.denseHornerSqBounds (partials.get 0) interval)
    (imaginaryDerivativeOriginal : imaginaryDerivative = Lipschitz.denseHornerSqBounds (partials.get 1) interval)
    (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1)
    (source : RefinementProgram.AffineSource raw ⟨start, stop⟩ floor (real.value + imaginary.value)
      ((stop - start) ^ 2 * ((real.value + imaginary.value) * (realDerivative.value + imaginaryDerivative.value))))
    (scaled : RefinementProgram) (scaledOriginal : scaled = source.program.scale factor)
    (observation : scaled.Observation) :
    ofCaches partials partialsOriginal real imaginary realDerivative imaginaryDerivative
      realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal raw rawOriginal
      source scaled scaledOriginal observation =
  ⟨partials, partialsOriginal,
    ⟨real, imaginary, realDerivative, imaginaryDerivative,
      ⟨realOriginal, imaginaryOriginal, realDerivativeOriginal, imaginaryDerivativeOriginal⟩⟩,
    raw, rawOriginal, source, scaled, scaledOriginal, observation⟩ :=
  Turn.Path.HornerSource.ofCaches_original partials partialsOriginal real imaginary realDerivative imaginaryDerivative
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal raw rawOriginal
    source scaled scaledOriginal observation

/-- Read the existing affine source without constructing any reciprocal programme. -/
def source (actual : HornerSource prepared interval floor factor) :=
  Turn.Path.HornerSource.source actual

/-- Read the retained scaled programme without a scale factory. -/
@[expose] def program (actual : HornerSource prepared interval floor factor) : RefinementProgram :=
  Turn.Path.HornerSource.program actual

/-- Read the same complete observation and its original programme index. -/
@[expose] def observation (actual : HornerSource prepared interval floor factor) : actual.program.Observation :=
  Turn.Path.HornerSource.observation actual

/-- The stored programme retains the exact original scalar operation. -/
theorem program_original (actual : HornerSource prepared interval floor factor) :
    actual.program = actual.source.program.scale factor :=
  Turn.Path.HornerSource.program_original actual

/-- Adopt a complete cache before constructing any genuinely missing source data.

The empty branch computes the original derivative bank, four Horner bounds,
raw expression, affine source, scaled programme and observation once in
that order. Both signed and zero widths remain the supplied endpoints.
-/
def prepare (prepared : Prepared curve start stop) (interval : Interval.Bounds)
    (floor : Rational) (factor : Canonical) (initial : interval.Contains start) (terminal : interval.Contains stop)
    (positive : 0 < floor)
    (normLower : ∀ time, interval.Contains time → floor ≤ (Turn.Path.value prepared.edge 1 time).norm)
    (cached : Option (HornerSource prepared interval floor factor) := none) :
    HornerSource prepared interval floor factor :=
  match cached with
  | some actual => actual
  | none => Turn.Path.HornerSource.prepare prepared.edge ⟨start, stop⟩ interval floor factor
      initial terminal positive normLower none

/-- The complete factory preserves the cache-first branch and every original construction. -/
theorem prepare_original (prepared : Prepared curve start stop) (interval : Interval.Bounds)
    (floor : Rational) (factor : Canonical) (initial : interval.Contains start) (terminal : interval.Contains stop)
    (positive : 0 < floor)
    (normLower : ∀ time, interval.Contains time → floor ≤ (Turn.Path.value prepared.edge 1 time).norm)
    (cached : Option (HornerSource prepared interval floor factor) := none) :
    prepare prepared interval floor factor initial terminal positive normLower cached =
  match cached with
  | some actual => actual
  | none =>
    let partials := prepared.edge.derivatives
    let real := Lipschitz.denseHornerSqBounds prepared.edge.realPart interval
    let imaginary := Lipschitz.denseHornerSqBounds prepared.edge.imagPart interval
    let realDerivative := Lipschitz.denseHornerSqBounds (partials.get 0) interval
    let imaginaryDerivative := Lipschitz.denseHornerSqBounds (partials.get 1) interval
    let raw := prepared.turningExpression partials 1
    let source := prepared.horner_source interval partials real imaginary realDerivative imaginaryDerivative
      rfl rfl rfl rfl initial terminal floor positive normLower raw rfl
    let scaled := source.program.scale factor
    let observation := RefinementProgram.Observation.prepare scaled
    ⟨partials, rfl, ⟨real, imaginary, realDerivative, imaginaryDerivative, ⟨rfl, rfl, rfl, rfl⟩⟩,
      raw, rfl, source, scaled, rfl, observation⟩ := by
  cases cached with
  | none =>
    exact Turn.Path.HornerSource.prepare_original prepared.edge ⟨start, stop⟩ interval floor factor
      initial terminal positive normLower none
  | some actual => rfl

/-- A supplied complete cache is returned before any source or observation operation. -/
theorem prepare_some (prepared : Prepared curve start stop) (interval : Interval.Bounds)
    (floor : Rational) (factor : Canonical) (initial : interval.Contains start) (terminal : interval.Contains stop)
    (positive : 0 < floor)
    (normLower : ∀ time, interval.Contains time → floor ≤ (Turn.Path.value prepared.edge 1 time).norm)
    (actual : HornerSource prepared interval floor factor) :
    prepare prepared interval floor factor initial terminal positive normLower (some actual) = actual := by rfl

/-- The genuine original affine-source admission gives the stored programme's scaled turning coefficient.

Only the original curve denominator domain is needed in addition to the
retained source and table equations. The programme and its observation
are unchanged, and no equality of requested outputs is assumed.
-/
theorem admitted (actual : HornerSource prepared interval floor factor)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 →
      curve.denominatorAt (start + (stop - start) * time) ≠ 0) :
    actual.program.Admits (fun time => factor * prepared.turningCoefficient 1 time) := by
  have original := prepared.turningExpression_affineSource_admitted_of_domain actual.partials actual.partials_eq
    actual.raw actual.raw_eq floor
    (actual.bounds.real.value + actual.bounds.imaginary.value)
    ((stop - start) ^ 2 * ((actual.bounds.real.value + actual.bounds.imaginary.value) *
      (actual.bounds.realDerivative.value + actual.bounds.imaginaryDerivative.value)))
    actual.source defined (positive := (by decide : (0 : Rational) < 1))
  have scaled := original.scale factor
  rewrite [← actual.program_original] at scaled
  exact scaled

end HornerSource

/-- The original preparation retains the same exact raw-edge quotient and actual partial caches. -/
theorem turningExpression_edge (prepared : Prepared curve start stop)
    (partials : VectorData (DensePolynomial Rational) 2) (parameter : Rational) :
    prepared.turningExpression partials parameter =
      Turn.Path.turningExpression prepared.edge partials parameter := by rfl

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
