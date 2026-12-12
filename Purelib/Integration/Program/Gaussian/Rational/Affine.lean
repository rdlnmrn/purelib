module

import Purelib.Data.List.Path
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
public import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
import Purelib.Algebra.FiniteSum.Rational.Squares
public import Purelib.RationalFunctions.Ascending.Rational.Bounds.Coordinates
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Interval.ConvexCombination

public import Purelib.Integration.Program.Gaussian.Rational
public import Purelib.RationalFunctions.Ascending.Rational.Affine
import Purelib.Integration.Partition.Affine
public import Purelib.Integration.Partition.Interval.Bisection
public import Purelib.Integration.Program.Gaussian.Admission.Restriction
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
public import Purelib.Approximation.Matrix.Operational.Named

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

/-!
# Retained affine rational source programs

An exact dependent tuple retains the original interval, integrand and true
positive quotient bounds as indices. It stores the actual affine parameter,
differential pullback and original reciprocal program once. These caches
have distinct construction boundaries; they copy no interval or integrand
owner and assume no primitive, integral or output relation.
-/

public section

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram

open Purelib.Data
open Purelib.Data.Rat hiding Interval
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Partition (Interval)
open Purelib.Integration.Partition

/-- Exact original affine parameter, pulled quotient and program caches over the retained integrand and interval.

The erased equations retain original constructor provenance and whole-unit
quotient bounds. Its three runtime entries are the original parameter
expression, actual differential pullback and actual source program.
-/
structure AffineSource (integrand : RationalPolynomial) (interval : Interval)
    (lower upper numeratorBound : Rational) where
  /-- The same retained original affine parameter expression. -/
  parameter : RationalPolynomial
  /-- The actual retained parameter is the original polynomial affine map of the same supplied interval. -/
  parameter_eq : parameter = RationalPolynomial.affine interval.start (interval.finish - interval.start)
  /-- The same retained original differential pullback. -/
  expression : RationalPolynomial
  /-- The retained pulled expression is the original differential pullback through that same parameter cache. -/
  expression_eq : expression = integrand.pullback parameter
  /-- The same retained pulled quotient has its original whole-cell positive-denominator and numerator certificates. -/
  bounds : RationalBounds expression lower upper numeratorBound
  /-- The actual supplied original source program without reconstructing its expression or stages. -/
  program : RefinementProgram
  /-- The retained program has the exact original reciprocal constructor provenance from those same retained tables. -/
  program_eq : program = ofRational expression lower upper numeratorBound bounds

namespace AffineSource

open Purelib.Data.Rat.Fraction.Order

variable {integrand : RationalPolynomial} {interval : Interval} {lower upper numeratorBound : Rational}

/-- Actual affine unit-range evidence transports the original whole quotient bounds. -/
private theorem bounds_ofRange (integrand : RationalPolynomial) (interval : Interval)
    (lower upper numeratorBound : Rational) (bounds : RationalBounds integrand lower upper numeratorBound)
    (range : ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Affine.sourceParameter interval time ∧ Affine.sourceParameter interval time ≤ 1) :
    RationalBounds (integrand.pullback
      (RationalPolynomial.affine interval.start (interval.finish - interval.start))) lower upper
        ((interval.finish - interval.start) ^ 2 * numeratorBound) := by
  refine ⟨bounds.1, Fraction.Order.Arithmetic.mul_nonneg_direct
    (Fraction.Order.Arithmetic.sq_nonneg_direct _) bounds.2.1, ?_⟩
  intro time first last
  have parameter := range time first last
  have actual := bounds.2.2 (Affine.sourceParameter interval time) parameter.1 parameter.2
  rewrite [RationalPolynomial.pullback_affine_denominator_eval, RationalPolynomial.pullback_affine_numerator_eval]
  refine ⟨actual.1, actual.2.1, ?_⟩
  exact (show ((interval.finish - interval.start) *
      Evaluation.scalarEval (interval.start + (interval.finish - interval.start) * time) integrand.numerator) ^ 2 =
      (interval.finish - interval.start) ^ 2 *
        (Evaluation.scalarEval (Affine.sourceParameter interval time) integrand.numerator) ^ 2 by
      dsimp only [Affine.sourceParameter]
      ring1).trans_le
    (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct actual.2.2
      (Fraction.Order.Arithmetic.sq_nonneg_direct _))

/-- Genuine whole-unit quotient bounds restrict to any original ordered subinterval with its squared signed Jacobian.

The actual affine clearing tables read the same numerator and denominator
at the original mapped point. This proves the bounds used to construct the
source program, including the collapsed interval, before any source output
or integral comparison is made.
-/
theorem bounds_ofInterval (integrand : RationalPolynomial) (interval : Interval)
    (lower upper numeratorBound : Rational) (bounds : RationalBounds integrand lower upper numeratorBound)
    (within : interval.Within 0 1) :
    RationalBounds (integrand.pullback
      (RationalPolynomial.affine interval.start (interval.finish - interval.start))) lower upper
        ((interval.finish - interval.start) ^ 2 * numeratorBound) :=
  bounds_ofRange integrand interval lower upper numeratorBound bounds (fun time first last =>
    let actual := within.sourceParameter_bounds time first last
    ⟨within.1.trans actual.1, actual.2.trans within.2.2⟩)

/-- Both actual endpoint certificates place every signed affine source point inside the unit interval. -/
private theorem endpoint_range (interval : Interval)
    (firstInside : 0 ≤ interval.start ∧ interval.start ≤ 1)
    (lastInside : 0 ≤ interval.finish ∧ interval.finish ≤ 1)
    (time : Rational) (first : 0 ≤ time) (last : time ≤ 1) :
    0 ≤ Affine.sourceParameter interval time ∧ Affine.sourceParameter interval time ≤ 1 := by
  have actual := Purelib.Geometry.Rational.Box.coordinate_between firstInside lastInside ⟨first, last⟩
  change 0 ≤ interval.start + (interval.finish - interval.start) * time ∧
    interval.start + (interval.finish - interval.start) * time ≤ 1
  rewrite [show interval.start + (interval.finish - interval.start) * time =
    interval.start + time * (interval.finish - interval.start) by ring1]
  exact actual

/-- Genuine whole quotient bounds restrict to either orientation of an interval with both endpoints inside.

Only the original affine Jacobian changes sign. The same positive
denominator bounds and squared numerator payment remain valid for
ascending, descending and stationary occurrences.
-/
theorem bounds_ofEndpoints (integrand : RationalPolynomial) (interval : Interval)
    (lower upper numeratorBound : Rational) (bounds : RationalBounds integrand lower upper numeratorBound)
    (firstInside : 0 ≤ interval.start ∧ interval.start ≤ 1)
    (lastInside : 0 ≤ interval.finish ∧ interval.finish ≤ 1) :
    RationalBounds (integrand.pullback
      (RationalPolynomial.affine interval.start (interval.finish - interval.start))) lower upper
        ((interval.finish - interval.start) ^ 2 * numeratorBound) :=
  bounds_ofRange integrand interval lower upper numeratorBound bounds
    (endpoint_range interval firstInside lastInside)

/-- The same original pullback bounds hold on the opposite physical interval, including coincident endpoints.

The retained parameter and expression equations read the actual numerator
and denominator at the complementary unit parameter. Reversal preserves
the denominator bounds and the squared numerator budget while negating its
true affine Jacobian. No new expression or source program is constructed.
-/
theorem reverse_bounds (source : AffineSource integrand interval lower upper numeratorBound) :
    RationalBounds (integrand.pullback
      (RationalPolynomial.affine interval.finish (interval.start - interval.finish))) lower upper numeratorBound := by
  refine ⟨source.bounds.1, source.bounds.2.1, ?_⟩
  intro time timeLower timeUpper
  have complementLower := Arithmetic.sub_nonneg_direct timeUpper
  have complementUpper : 1 - time ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct timeLower 1).trans_eq (by decide)
  have actual := source.bounds.2.2 (1 - time) complementLower complementUpper
  rewrite [source.expression_eq, source.parameter_eq,
    RationalPolynomial.pullback_affine_denominator_eval, RationalPolynomial.pullback_affine_numerator_eval] at actual
  rewrite [RationalPolynomial.pullback_affine_denominator_eval, RationalPolynomial.pullback_affine_numerator_eval]
  have point : interval.start + (interval.finish - interval.start) * (1 - time) =
      interval.finish + (interval.start - interval.finish) * time := by ring1
  rewrite [point] at actual
  refine ⟨actual.1, actual.2.1, ?_⟩
  exact (show ((interval.start - interval.finish) * Evaluation.scalarEval
      (interval.finish + (interval.start - interval.finish) * time) integrand.numerator) ^ 2 =
    ((interval.finish - interval.start) * Evaluation.scalarEval
      (interval.finish + (interval.start - interval.finish) * time) integrand.numerator) ^ 2 by ring1).trans_le
      actual.2.2

/-- Adopt all three supplied original caches with their exact constructor equations and genuine quotient bounds. -/
def ofProgram (integrand : RationalPolynomial) (interval : Interval) (lower upper numeratorBound : Rational)
    (parameter : RationalPolynomial)
    (parameter_eq : parameter = RationalPolynomial.affine interval.start (interval.finish - interval.start))
    (pulled : RationalPolynomial) (pulled_eq : pulled = integrand.pullback parameter)
    (bounds : RationalBounds pulled lower upper numeratorBound) (program : RefinementProgram)
    (program_eq : program = ofRational pulled lower upper numeratorBound bounds) :
    AffineSource integrand interval lower upper numeratorBound :=
  ⟨parameter, parameter_eq, pulled, pulled_eq, bounds, program, program_eq⟩

/-- The cache adopter returns exactly the supplied original source program. -/
theorem program_ofProgram (integrand : RationalPolynomial) (interval : Interval) (lower upper numeratorBound : Rational)
    (parameter : RationalPolynomial)
    (parameter_eq : parameter = RationalPolynomial.affine interval.start (interval.finish - interval.start))
    (pulled : RationalPolynomial) (pulled_eq : pulled = integrand.pullback parameter)
    (bounds : RationalBounds pulled lower upper numeratorBound) (program : RefinementProgram)
    (program_eq : program = ofRational pulled lower upper numeratorBound bounds) :
    (ofProgram integrand interval lower upper numeratorBound parameter parameter_eq pulled pulled_eq
      bounds program program_eq).program = program :=
  Eq.trans (show _ = program from rfl) (Eq.refl program)

/-- Adopt the actual affine parameter, differential pullback and original quotient caches once.

The reciprocal and contraction block can be shared by multiple intervals.
Each supplied numerator and residual retains its original pulled-expression
owner and true whole-cell bounds; the original source tuple is unchanged.
-/
def ofCaches (integrand : RationalPolynomial) (interval : Interval) (lower upper numeratorBound : Rational)
    (parameter : RationalPolynomial)
    (parameter_eq : parameter = RationalPolynomial.affine interval.start (interval.finish - interval.start))
    (pulled : RationalPolynomial) (pulled_eq : pulled = integrand.pullback parameter)
    (bounds : RationalBounds pulled lower upper numeratorBound)
    (reciprocal : Rational) (reciprocal_eq : reciprocal = upper⁻¹)
    (scaledNumerator residual : CoefficientPolynomial)
    (scaled_eq : scaledNumerator = Rational.Basic.scale reciprocal pulled.numerator)
    (residual_eq : residual = Reciprocal.residual pulled.denominator reciprocal)
    (block : Nat) (block_eq : block = Geometric.Contraction.block lower upper) :
    AffineSource integrand interval lower upper numeratorBound :=
  let program := ofRationalCaches pulled lower upper numeratorBound reciprocal bounds reciprocal_eq
      scaledNumerator residual scaled_eq residual_eq block block_eq
  ofProgram integrand interval lower upper numeratorBound parameter parameter_eq pulled pulled_eq
    bounds program
    (ofRationalCaches_eq pulled lower upper numeratorBound reciprocal bounds reciprocal_eq
      scaledNumerator residual scaled_eq residual_eq block block_eq)

/-- The cache adopter retains all three actual source entries without executing another constructor. -/
private theorem ofCaches_original_proof (integrand : RationalPolynomial) (interval : Interval)
    (lower upper numeratorBound : Rational)
    (parameter : RationalPolynomial)
    (parameter_eq : parameter = RationalPolynomial.affine interval.start (interval.finish - interval.start))
    (pulled : RationalPolynomial) (pulled_eq : pulled = integrand.pullback parameter)
    (bounds : RationalBounds pulled lower upper numeratorBound)
    (reciprocal : Rational) (reciprocal_eq : reciprocal = upper⁻¹)
    (scaledNumerator residual : CoefficientPolynomial)
    (scaled_eq : scaledNumerator = Rational.Basic.scale reciprocal pulled.numerator)
    (residual_eq : residual = Reciprocal.residual pulled.denominator reciprocal)
    (block : Nat) (block_eq : block = Geometric.Contraction.block lower upper) :
    (ofCaches integrand interval lower upper numeratorBound parameter parameter_eq pulled pulled_eq
      bounds reciprocal reciprocal_eq scaledNumerator residual
      scaled_eq residual_eq block block_eq).parameter = parameter ∧
      (ofCaches integrand interval lower upper numeratorBound parameter parameter_eq pulled pulled_eq
      bounds reciprocal reciprocal_eq scaledNumerator residual
      scaled_eq residual_eq block block_eq).expression = pulled ∧
      (ofCaches integrand interval lower upper numeratorBound parameter parameter_eq pulled pulled_eq
      bounds reciprocal reciprocal_eq scaledNumerator residual
      scaled_eq residual_eq block block_eq).program =
        ofRationalCaches pulled lower upper numeratorBound reciprocal bounds reciprocal_eq
      scaledNumerator residual scaled_eq residual_eq block block_eq := ⟨rfl, rfl, rfl⟩

/-- Read the original parameter, pulled expression and cache-adopting program of the same source.

These equations describe the actual returned tuple entries. They do not
request a second pullback, quotient program or finite cell bank.
-/
theorem ofCaches_original (integrand : RationalPolynomial) (interval : Interval) (lower upper numeratorBound : Rational)
    (parameter : RationalPolynomial)
    (parameter_eq : parameter = RationalPolynomial.affine interval.start (interval.finish - interval.start))
    (pulled : RationalPolynomial) (pulled_eq : pulled = integrand.pullback parameter)
    (bounds : RationalBounds pulled lower upper numeratorBound)
    (reciprocal : Rational) (reciprocal_eq : reciprocal = upper⁻¹)
    (scaledNumerator residual : CoefficientPolynomial)
    (scaled_eq : scaledNumerator = Rational.Basic.scale reciprocal pulled.numerator)
    (residual_eq : residual = Reciprocal.residual pulled.denominator reciprocal)
    (block : Nat) (block_eq : block = Geometric.Contraction.block lower upper) :
    (ofCaches integrand interval lower upper numeratorBound parameter parameter_eq pulled pulled_eq
      bounds reciprocal reciprocal_eq scaledNumerator residual
      scaled_eq residual_eq block block_eq).parameter = parameter ∧
      (ofCaches integrand interval lower upper numeratorBound parameter parameter_eq pulled pulled_eq
      bounds reciprocal reciprocal_eq scaledNumerator residual
      scaled_eq residual_eq block block_eq).expression = pulled ∧
      (ofCaches integrand interval lower upper numeratorBound parameter parameter_eq pulled pulled_eq
      bounds reciprocal reciprocal_eq scaledNumerator residual
      scaled_eq residual_eq block block_eq).program =
        ofRationalCaches pulled lower upper numeratorBound reciprocal bounds reciprocal_eq
      scaledNumerator residual scaled_eq residual_eq block block_eq :=
  ofCaches_original_proof integrand interval lower upper numeratorBound parameter parameter_eq pulled pulled_eq
    bounds reciprocal reciprocal_eq scaledNumerator residual scaled_eq residual_eq block block_eq

/-- Construct only the source program over the supplied original parameter and actual pulled-expression caches. -/
def ofExpression (integrand : RationalPolynomial) (interval : Interval) (lower upper numeratorBound : Rational)
    (parameter : RationalPolynomial)
    (parameter_eq : parameter = RationalPolynomial.affine interval.start (interval.finish - interval.start))
    (pulled : RationalPolynomial) (pulled_eq : pulled = integrand.pullback parameter)
    (bounds : RationalBounds pulled lower upper numeratorBound) :
    AffineSource integrand interval lower upper numeratorBound :=
  let program := ofRational pulled lower upper numeratorBound bounds
  ofProgram integrand interval lower upper numeratorBound parameter parameter_eq pulled pulled_eq bounds program rfl

/-- Construct each actual affine parameter, pulled quotient and reciprocal source program exactly once. -/
def ofInterval (integrand : RationalPolynomial) (interval : Interval) (lower upper numeratorBound : Rational)
    (bounds : RationalBounds (integrand.pullback
      (RationalPolynomial.affine interval.start (interval.finish - interval.start))) lower upper numeratorBound) :
    AffineSource integrand interval lower upper numeratorBound :=
  let parameter := RationalPolynomial.affine interval.start (interval.finish - interval.start)
  let pulled := integrand.pullback parameter
  ofExpression integrand interval lower upper numeratorBound parameter rfl pulled rfl bounds

/-- The retained parameter reads the actual original affine interval operation on the whole real axis. -/
theorem parameter_eval (source : AffineSource integrand interval lower upper numeratorBound) (time : Rational) :
    source.parameter.eval ⟨time, 0⟩ = (⟨Affine.sourceParameter interval time, 0⟩ : Canonical) := by
  rewrite [source.parameter_eq]
  exact RationalPolynomial.affine_eval _ _ _

/-- The same retained original affine parameter has the genuine signed interval span as its quotient tangent. -/
theorem parameter_derivativeEval (source : AffineSource integrand interval lower upper numeratorBound)
    (time : Rational) :
    source.parameter.derivativeEval ⟨time, 0⟩ = (⟨interval.finish - interval.start, 0⟩ : Canonical) := by
  rewrite [source.parameter_eq]
  exact RationalPolynomial.affine_derivativeEval _ _ _

/-- The actual source program retains its original squared-numerator and positive denominator-floor payment scale. -/
theorem program_errorScale (source : AffineSource integrand interval lower upper numeratorBound) :
    source.program.errorScale = 4 * (numeratorBound * (lower⁻¹) ^ 2) := by
  rewrite [source.program_eq]
  exact ofRational_errorScale source.expression lower upper numeratorBound source.bounds

/-- Genuine original reciprocal cells admit the actual signed affine pullback of the same original integrand.

The mapped denominator domain is evidence about the original integrand at
every actual affine source point. The original quotient derivative and
pullback evaluation derive the physical coefficient; no integral or desired
source-output equality is assumed.
-/
theorem admits (source : AffineSource integrand interval lower upper numeratorBound)
    (domain : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      integrand.Defined ⟨Affine.sourceParameter interval time, 0⟩) :
    source.program.Admits (fun time =>
      (⟨interval.finish - interval.start, 0⟩ : Canonical) *
        integrand.eval ⟨Affine.sourceParameter interval time, 0⟩) := by
  have admitted := ofRational_admits source.expression lower upper numeratorBound source.bounds
  rewrite [← source.program_eq] at admitted
  apply admitted.congr
  intro time timeLower timeUpper
  have parameterDefined : source.parameter.Defined ⟨time, 0⟩ := by
    rewrite [source.parameter_eq]
    exact RationalPolynomial.affine_defined _ _ _
  have mappedDefined : integrand.Defined (source.parameter.eval ⟨time, 0⟩) := by
    rewrite [source.parameter_eval]
    exact domain time timeLower timeUpper
  rewrite [source.expression_eq, RationalPolynomial.pullback_eval integrand source.parameter ⟨time, 0⟩
    parameterDefined mappedDefined, source.parameter_derivativeEval, source.parameter_eval]
  rfl

/-- Genuine whole-integrand bounds admit the same source at either orientation of its contained endpoints.

Positive original denominator bounds prove the actual mapped domain before
the retained source programme's admission is used. Both endpoint
certificates are preserved, including the stationary interval; no target
admission or source-output relation is supplied.
-/
theorem admits_ofEndpoints (source : AffineSource integrand interval lower upper numeratorBound)
    (referenceLower referenceUpper referenceNumeratorBound : Rational)
    (referenceBounds : RationalBounds integrand referenceLower referenceUpper referenceNumeratorBound)
    (firstInside : 0 ≤ interval.start ∧ interval.start ≤ 1)
    (lastInside : 0 ≤ interval.finish ∧ interval.finish ≤ 1) :
    source.program.Admits (fun time =>
      (⟨interval.finish - interval.start, 0⟩ : Canonical) *
        integrand.eval ⟨Affine.sourceParameter interval time, 0⟩) := by
  apply source.admits
  intro time first last
  have inside := endpoint_range interval firstInside lastInside time first last
  have actual := referenceBounds.2.2 (Affine.sourceParameter interval time) inside.1 inside.2
  exact integrand.defined_scalar _ (referenceBounds.1.trans_le actual.1).ne'

/-- Adopt the same complete affine source under equal original integrand and interval indices.

The original parameter, pulled expression, reciprocal program and every
bound/provenance certificate remain the same tuple. All three numerical
budgets are unchanged. Equality transport runs no parameter, expression,
program, output or observation constructor.
-/
def cast {target : RationalPolynomial} {targetInterval : Interval}
    (source : AffineSource integrand interval lower upper numeratorBound)
    (integrandOriginal : integrand = target) (intervalOriginal : interval = targetInterval) :
    AffineSource target targetInterval lower upper numeratorBound := by
  cases integrandOriginal
  cases intervalOriginal
  exact source

/-- Equality-index adoption retains the complete original source tuple and all its certificates. -/
theorem cast_heq {target : RationalPolynomial} {targetInterval : Interval}
    (source : AffineSource integrand interval lower upper numeratorBound)
    (integrandOriginal : integrand = target) (intervalOriginal : interval = targetInterval) :
    HEq (source.cast integrandOriginal intervalOriginal) source := by
  cases integrandOriginal
  cases intervalOriginal
  rfl

/-- Equality-index adoption reads the same original program without reconstructing its caches or controller. -/
theorem cast_program {target : RationalPolynomial} {targetInterval : Interval}
    (source : AffineSource integrand interval lower upper numeratorBound)
    (integrandOriginal : integrand = target) (intervalOriginal : interval = targetInterval) :
    (source.cast integrandOriginal intervalOriginal).program = source.program := by
  cases integrandOriginal
  cases intervalOriginal
  rfl

/-- Construct one original affine pullback programme from genuine range evidence and retained whole caches. -/
private def ofWholeRange (integrand : RationalPolynomial) (interval : Interval)
    (lower upper wholeNumeratorBound : Rational)
    (bounds : RationalBounds integrand lower upper wholeNumeratorBound) (range : ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Affine.sourceParameter interval time ∧ Affine.sourceParameter interval time ≤ 1)
    (reciprocal : Rational) (reciprocalOriginal : reciprocal = upper⁻¹)
    (block : Nat) (blockOriginal : block = Geometric.Contraction.block lower upper) :
    AffineSource integrand interval lower upper
      (((interval.finish - interval.start) * (interval.finish - interval.start)) * wholeNumeratorBound) :=
  let span := interval.finish - interval.start
  let parameter := RationalPolynomial.affine interval.start span
  let pulled := integrand.pullback parameter
  let numeratorBound := (span * span) * wholeNumeratorBound
  let scaledNumerator := Rational.Basic.scale reciprocal pulled.numerator
  let residual := Reciprocal.residual pulled.denominator reciprocal
  have squared : span ^ 2 * wholeNumeratorBound = numeratorBound :=
    congrArg (fun value : Rational => value * wholeNumeratorBound) (pow_two span)
  have actualBounds : RationalBounds pulled lower upper numeratorBound :=
    Eq.mp (congrArg (RationalBounds pulled lower upper) squared)
      (bounds_ofRange integrand interval lower upper wholeNumeratorBound bounds range)
  ofCaches integrand interval lower upper numeratorBound parameter rfl pulled rfl actualBounds
    reciprocal reciprocalOriginal scaledNumerator residual rfl rfl block blockOriginal

/-- Restrict genuine whole-unit quotient bounds while sharing the original reciprocal and contraction schedule.

The interval remains an actual contained original interval, including a
stationary interval. Its affine parameter, differential pullback, scaled
numerator, residual and program are constructed once. The supplied whole
bounds derive the new numerator payment before the original cache adopter
runs; no source output, preparation or scanner is constructed.
-/
def ofWholeBounds (integrand : RationalPolynomial) (interval : Interval)
    (lower upper wholeNumeratorBound : Rational)
    (bounds : RationalBounds integrand lower upper wholeNumeratorBound) (within : interval.Within 0 1)
    (reciprocal : Rational) (reciprocalOriginal : reciprocal = upper⁻¹)
    (block : Nat) (blockOriginal : block = Geometric.Contraction.block lower upper) :
    AffineSource integrand interval lower upper
      (((interval.finish - interval.start) * (interval.finish - interval.start)) * wholeNumeratorBound) :=
  ofWholeRange integrand interval lower upper wholeNumeratorBound bounds (fun time first last =>
    let actual := within.sourceParameter_bounds time first last
    ⟨within.1.trans actual.1, actual.2.trans within.2.2⟩) reciprocal reciprocalOriginal block blockOriginal

/-- Construct a signed affine source from endpoint certificates and retained whole-source caches.

The original integrand, interval and quotient budgets remain the indices.
The same branch as the ordered restriction retains its parameter, pulled
expression, scaled numerator, residual and programme. The supplied
reciprocal and contraction block are reused for either orientation and
stationary endpoints; no programme admission or output relation is an input.
-/
def ofWholeEndpoints (integrand : RationalPolynomial) (interval : Interval)
    (lower upper wholeNumeratorBound : Rational)
    (bounds : RationalBounds integrand lower upper wholeNumeratorBound)
    (firstInside : 0 ≤ interval.start ∧ interval.start ≤ 1)
    (lastInside : 0 ≤ interval.finish ∧ interval.finish ≤ 1)
    (reciprocal : Rational) (reciprocalOriginal : reciprocal = upper⁻¹)
    (block : Nat) (blockOriginal : block = Geometric.Contraction.block lower upper) :
    AffineSource integrand interval lower upper
      (((interval.finish - interval.start) * (interval.finish - interval.start)) * wholeNumeratorBound) :=
  ofWholeRange integrand interval lower upper wholeNumeratorBound bounds
    (endpoint_range interval firstInside lastInside) reciprocal reciprocalOriginal block blockOriginal

/-- The shared-cache restriction retains the genuine affine parameter of the same original interval. -/
private theorem ofWholeBounds_parameter_proof (integrand : RationalPolynomial) (interval : Interval)
    (lower upper wholeNumeratorBound : Rational)
    (bounds : RationalBounds integrand lower upper wholeNumeratorBound) (within : interval.Within 0 1)
    (reciprocal : Rational) (reciprocalOriginal : reciprocal = upper⁻¹)
    (block : Nat) (blockOriginal : block = Geometric.Contraction.block lower upper) :
    (ofWholeBounds integrand interval lower upper wholeNumeratorBound bounds within
      reciprocal reciprocalOriginal block blockOriginal).parameter =
        RationalPolynomial.affine interval.start (interval.finish - interval.start) := rfl

/-- The shared-cache restriction retains the genuine affine parameter of the same original interval. -/
theorem ofWholeBounds_parameter (integrand : RationalPolynomial) (interval : Interval)
    (lower upper wholeNumeratorBound : Rational)
    (bounds : RationalBounds integrand lower upper wholeNumeratorBound) (within : interval.Within 0 1)
    (reciprocal : Rational) (reciprocalOriginal : reciprocal = upper⁻¹)
    (block : Nat) (blockOriginal : block = Geometric.Contraction.block lower upper) :
    (ofWholeBounds integrand interval lower upper wholeNumeratorBound bounds within
      reciprocal reciprocalOriginal block blockOriginal).parameter =
        RationalPolynomial.affine interval.start (interval.finish - interval.start) :=
  ofWholeBounds_parameter_proof integrand interval lower upper wholeNumeratorBound bounds within
    reciprocal reciprocalOriginal block blockOriginal

/-- The shared-cache restriction retains the actual differential pullback of its same original integrand. -/
private theorem ofWholeBounds_expression_proof (integrand : RationalPolynomial) (interval : Interval)
    (lower upper wholeNumeratorBound : Rational)
    (bounds : RationalBounds integrand lower upper wholeNumeratorBound) (within : interval.Within 0 1)
    (reciprocal : Rational) (reciprocalOriginal : reciprocal = upper⁻¹)
    (block : Nat) (blockOriginal : block = Geometric.Contraction.block lower upper) :
    (ofWholeBounds integrand interval lower upper wholeNumeratorBound bounds within
      reciprocal reciprocalOriginal block blockOriginal).expression = integrand.pullback
        (RationalPolynomial.affine interval.start (interval.finish - interval.start)) := rfl

/-- The shared-cache restriction retains the actual differential pullback of its same original integrand. -/
theorem ofWholeBounds_expression (integrand : RationalPolynomial) (interval : Interval)
    (lower upper wholeNumeratorBound : Rational)
    (bounds : RationalBounds integrand lower upper wholeNumeratorBound) (within : interval.Within 0 1)
    (reciprocal : Rational) (reciprocalOriginal : reciprocal = upper⁻¹)
    (block : Nat) (blockOriginal : block = Geometric.Contraction.block lower upper) :
    (ofWholeBounds integrand interval lower upper wholeNumeratorBound bounds within
      reciprocal reciprocalOriginal block blockOriginal).expression = integrand.pullback
        (RationalPolynomial.affine interval.start (interval.finish - interval.start)) :=
  ofWholeBounds_expression_proof integrand interval lower upper wholeNumeratorBound bounds within
    reciprocal reciprocalOriginal block blockOriginal

end AffineSource

section

open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Data.Gaussian.Norm.Basic (normSq)

/-- The same programme model, singleton cell and completed primitive at one retained depth.

The structure retains the original programme and depth as indices. Its
three runtime entries preserve their original order and model, cell and
primitive equations; no rational source or replacement programme is added.
-/
structure PrimitiveStage (program : RefinementProgram) (stage : Nat) where
  /-- The same model retained at the original programme and depth. -/
  model : PathModel
  /-- The retained model has its exact original programme and depth. -/
  model_original : model = program.model stage
  /-- The saved singleton cell without running its selector again. -/
  cell : CellModel
  /-- The retained model contains this same original singleton cell. -/
  cell_at_model : model.cells = [cell]
  /-- The completed primitive at its same original cell polynomial and box. -/
  primitive : DensePrimitive (Primitive.displacedPolynomial cell) Primitive.unitBox
  /-- The completed primitive retains its exact original coefficient factory and indices. -/
  primitive_original : primitive =
    DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox

namespace PrimitiveStage

variable {program : RefinementProgram} {stage : Nat}

/-- The original programme model contains this same retained singleton cell. -/
theorem cell_original (actual : PrimitiveStage program stage) :
    (program.model stage).cells = [actual.cell] :=
  (congrArg PathModel.cells actual.model_original.symm).trans actual.cell_at_model

/-- Genuine programme admission pays the saved cell without selecting or rebuilding it.

The admission concerns the same original programme and coefficient. Its
cell-payment law is transported through the saved singleton equation.
-/
theorem paid {coefficient : Rational → Canonical} (admitted : program.Admits coefficient)
    (actual : PrimitiveStage program stage) (time : Rational) (first : 0 ≤ time) (last : time ≤ 1) :
    normSq (actual.cell.displacement * Evaluation.eval actual.cell.polynomial ⟨time, 0⟩ -
      coefficient time) ≤ actual.cell.weightedAllowance := by
  have result := admitted.cellOfModel_paid stage actual.model actual.model_original time first last
  rewrite [admitted.cellOfModel_eq stage actual.model actual.model_original actual.cell actual.cell_at_model]
    at result
  exact result

/-- Adopt the supplied original model, singleton cell and completed primitive through their exact equations.

The constructor stores the same three runtime entries in their original
order. It evaluates no model, cell selector, integration or observation.
-/
def ofCaches (program : RefinementProgram) (stage : Nat)
    (model : PathModel) (modelOriginal : model = program.model stage)
    (cell : CellModel) (cellOriginal : model.cells = [cell])
    (primitive : DensePrimitive (Primitive.displacedPolynomial cell) Primitive.unitBox)
    (primitiveOriginal : primitive =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox) :
    PrimitiveStage program stage :=
  ⟨model, modelOriginal, cell, cellOriginal, primitive, primitiveOriginal⟩

/-- The all-input adopter returns the complete original three-entry record. -/
theorem ofCaches_original (program : RefinementProgram) (stage : Nat)
    (model : PathModel) (modelOriginal : model = program.model stage)
    (cell : CellModel) (cellOriginal : model.cells = [cell])
    (primitive : DensePrimitive (Primitive.displacedPolynomial cell) Primitive.unitBox)
    (primitiveOriginal : primitive =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox) :
    ofCaches program stage model modelOriginal cell cellOriginal primitive primitiveOriginal =
      ⟨model, modelOriginal, cell, cellOriginal, primitive, primitiveOriginal⟩ := by
  exact Eq.trans rfl rfl

/-- Prepare one original model, admitted singleton and finite primitive once at the supplied depth.

The same record adopter serves preparation and already-completed caches.
The admission derives the singleton from the retained model; every later
reader consumes that saved model, cell and primitive directly.
-/
def prepare (program : RefinementProgram) {coefficient : Rational → Canonical}
    (admitted : program.Admits coefficient) (stage : Nat) : PrimitiveStage program stage :=
  let model := program.model stage
  let cell := admitted.cellOfModel stage model rfl
  let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox
  ofCaches program stage model rfl cell (admitted.cellOfModel_original stage model rfl) primitive rfl

/-- The prepared cache equals the complete original factory expression for every programme and depth. -/
theorem prepare_original (program : RefinementProgram) {coefficient : Rational → Canonical}
    (admitted : program.Admits coefficient) (stage : Nat) :
    prepare program admitted stage =
      (let model := program.model stage
       let cell := admitted.cellOfModel stage model rfl
       let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox
       ⟨model, rfl, cell, admitted.cellOfModel_original stage model rfl, primitive, rfl⟩) := by
  exact Eq.trans rfl rfl

section

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Rat.Fraction.Order

variable {source interval target : RefinementProgram} {first second third : Rational → Canonical}
variable (sourceAdmitted : source.Admits first) (intervalAdmitted : interval.Admits second)
variable (targetAdmitted : target.Admits third) (map tangent : Rational → Rational)
variable (initial terminal : Rational) (initial_eq : map 0 = initial) (terminal_eq : map 1 = terminal)
variable (inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1)
variable (tangentBound displacementBound remainderBound : Rational)
variable (tangentNonnegative : 0 ≤ tangentBound) (remainderNonnegative : 0 ≤ remainderBound)
variable (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound)
variable (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
variable (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4)
variable (intervalChain : ∀ time, 0 ≤ time → time ≤ 1 →
  second time = first (initial + (terminal - initial) * time) * (⟨terminal - initial, 0⟩ : Canonical))
variable (mappedChain : ∀ time, 0 ≤ time → time ≤ 1 →
  third time = first (map time) * (⟨tangent time, 0⟩ : Canonical))

include sourceAdmitted intervalAdmitted targetAdmitted initial_eq terminal_eq inside
include tangentNonnegative remainderNonnegative tangent_le displacement remainder intervalChain mappedChain

/-- Genuine interval and mapped programmes compare through the same supplied completed reference stages.

Actual admissions, coefficient chains and C1 bounds derive the finite
sample estimate. Each depth consumes its supplied three-cache stage once.
The original payment, heads, geometric observations and completed
controllers remain operands; no model, primitive, output or controller is
prepared again behind an equal readback.
-/
def interval_output_equivalent_ofObservations
    (stages : ∀ depth, PrimitiveStage source depth)
    (payment : Rational) (paymentOriginal : payment =
      8 * ((tangentBound + (terminal - initial) ^ 2) * source.errorScale +
        interval.errorScale + target.errorScale))
    (intervalOutput targetOutput : CoherentNamed) (intervalGeometric targetGeometric : GeometricApproximation)
    (intervalOutputOriginal : intervalOutput = interval.output)
    (targetOutputOriginal : targetOutput = target.output)
    (intervalGeometricOriginal : intervalGeometric = interval.geometric)
    (targetGeometricOriginal : targetGeometric = target.geometric)
    (intervalComparison : NamedEquivalent intervalOutput.name intervalGeometric.toApproximation.toNamed)
    (_intervalComparisonOriginal : intervalComparison = Comparison.output_equivalent_geometric_ofObservations
      interval intervalOutput intervalGeometric intervalOutputOriginal intervalGeometricOriginal)
    (targetComparison : NamedEquivalent targetOutput.name targetGeometric.toApproximation.toNamed)
    (_targetComparisonOriginal : targetComparison = Comparison.output_equivalent_geometric_ofObservations
      target targetOutput targetGeometric targetOutputOriginal targetGeometricOriginal) :
    NamedEquivalent intervalOutput.name targetOutput.name := by
  have nonnegative : 0 ≤ payment := by
    rewrite [paymentOriginal]
    exact Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct
          (Arithmetic.mul_nonneg_direct
            (Arithmetic.add_le_add_direct tangentNonnegative (Arithmetic.sq_nonneg_direct _)) source.errorScale_nonneg)
          interval.errorScale_nonneg) target.errorScale_nonneg)
  have finite (depth : Nat) (actual : PrimitiveStage source depth) :
      normSq ((interval.model depth).integralSample - (target.model depth).integralSample) ≤
        quarterRadius payment depth := by
    have estimate := Admits.interval_reparameterization_cell_sample_le intervalAdmitted targetAdmitted map tangent
      initial terminal initial_eq terminal_eq inside tangentBound displacementBound remainderBound
      tangentNonnegative remainderNonnegative tangent_le displacement remainder intervalChain mappedChain
      depth actual.cell actual.cell_original (actual.paid sourceAdmitted) actual.primitive actual.primitive_original
    exact estimate.trans_eq (congrArg (fun value : Rational => quarterRadius value depth) paymentOriginal.symm)
  have samples (depth : Nat) : normSq (intervalGeometric.sample depth - targetGeometric.sample depth) ≤
      quarterRadius payment depth := by
    rewrite [intervalGeometricOriginal, targetGeometricOriginal, RefinementProgram.geometric_sample,
      RefinementProgram.geometric_sample]
    exact finite depth (stages depth)
  exact intervalComparison.trans
    ((Comparison.geometricNamed_equivalent_of_samples_close intervalGeometric targetGeometric
      payment nonnegative samples).trans targetComparison.symm)

/-- The all-input comparison keeps the complete original supplied-observation composition.

The programme admissions and retained reference stages derive its sample
law internally. Proof irrelevance identifies any proofs of that same paid
sample law in the readback, preserving the whole operational controller.
-/
theorem interval_output_equivalent_ofObservations_original
    (stages : ∀ depth, PrimitiveStage source depth)
    (payment : Rational) (paymentOriginal : payment =
      8 * ((tangentBound + (terminal - initial) ^ 2) * source.errorScale +
        interval.errorScale + target.errorScale))
    (intervalOutput targetOutput : CoherentNamed) (intervalGeometric targetGeometric : GeometricApproximation)
    (intervalOutputOriginal : intervalOutput = interval.output)
    (targetOutputOriginal : targetOutput = target.output)
    (intervalGeometricOriginal : intervalGeometric = interval.geometric)
    (targetGeometricOriginal : targetGeometric = target.geometric)
    (intervalComparison : NamedEquivalent intervalOutput.name intervalGeometric.toApproximation.toNamed)
    (_intervalComparisonOriginal : intervalComparison = Comparison.output_equivalent_geometric_ofObservations
      interval intervalOutput intervalGeometric intervalOutputOriginal intervalGeometricOriginal)
    (targetComparison : NamedEquivalent targetOutput.name targetGeometric.toApproximation.toNamed)
    (_targetComparisonOriginal : targetComparison = Comparison.output_equivalent_geometric_ofObservations
      target targetOutput targetGeometric targetOutputOriginal targetGeometricOriginal)
    (nonnegative : 0 ≤ payment)
    (samples : ∀ depth, normSq (intervalGeometric.sample depth - targetGeometric.sample depth) ≤
      quarterRadius payment depth) :
    interval_output_equivalent_ofObservations
      (source := source)
      (interval := interval)
      (target := target)
      (first := first)
      (second := second)
      (third := third)
      (sourceAdmitted := sourceAdmitted)
      (intervalAdmitted := intervalAdmitted)
      (targetAdmitted := targetAdmitted)
      (map := map)
      (tangent := tangent)
      (initial := initial)
      (terminal := terminal)
      (initial_eq := initial_eq)
      (terminal_eq := terminal_eq)
      (inside := inside)
      (tangentBound := tangentBound)
      (displacementBound := displacementBound)
      (remainderBound := remainderBound)
      (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative)
      (tangent_le := tangent_le)
      (displacement := displacement)
      (remainder := remainder)
      (intervalChain := intervalChain)
      (mappedChain := mappedChain)
      (stages := stages)
      (payment := payment)
      (paymentOriginal := paymentOriginal)
      (intervalOutput := intervalOutput)
      (targetOutput := targetOutput)
      (intervalGeometric := intervalGeometric)
      (targetGeometric := targetGeometric)
      (intervalOutputOriginal := intervalOutputOriginal)
      (targetOutputOriginal := targetOutputOriginal)
      (intervalGeometricOriginal := intervalGeometricOriginal)
      (targetGeometricOriginal := targetGeometricOriginal)
      (intervalComparison := intervalComparison)
      (_intervalComparisonOriginal := _intervalComparisonOriginal)
      (targetComparison := targetComparison)
      (_targetComparisonOriginal := _targetComparisonOriginal)
      = intervalComparison.trans
        ((Comparison.geometricNamed_equivalent_of_samples_close intervalGeometric targetGeometric
          payment nonnegative samples).trans targetComparison.symm) := by
  exact Eq.trans rfl rfl

end

end PrimitiveStage

end

namespace RationalSource

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)

variable {integrand : RationalPolynomial} {lower upper numeratorBound : Rational}
    {bounds : RationalBounds integrand lower upper numeratorBound}

/-- Materialize genuine contained-interval sources with the retained whole source's shared reciprocal and schedule.

The complete whole source remains the original operand. Its reciprocal and
contraction block are read once before the finite entry builder. Each saved
interval constructs only its missing affine parameter, pulled quotient and
source program; no whole program, output observation or scan is replayed.
-/
def intervalSources (source : RationalSource integrand lower upper numeratorBound bounds)
    {count : Nat} (physical : Fin count → Interval) (within : ∀ index, (physical index).Within 0 1) :
    DependentVector (fun index => AffineSource integrand (physical index) lower upper
      ((((physical index).finish - (physical index).start) *
        ((physical index).finish - (physical index).start)) * numeratorBound)) :=
  let reciprocal := source.reciprocal
  let block := source.block
  DependentVector.ofFn (fun index => AffineSource.ofWholeBounds integrand (physical index)
    lower upper numeratorBound bounds (within index) reciprocal source.reciprocal_original block source.block_original)

/-- Reading a stored interval source recovers the genuine shared-cache construction at that same original index. -/
private theorem intervalSources_get_proof (source : RationalSource integrand lower upper numeratorBound bounds)
    {count : Nat} (physical : Fin count → Interval) (within : ∀ index, (physical index).Within 0 1)
    (index : Fin count) :
    (source.intervalSources physical within).get index = AffineSource.ofWholeBounds integrand (physical index)
      lower upper numeratorBound bounds (within index) source.reciprocal source.reciprocal_original
        source.block source.block_original := by
  dsimp only [intervalSources]
  exact DependentVector.ofFn_get _ index

/-- The indexed bank retains each interval's exact original constructor, integrand, bounds and shared caches. -/
theorem intervalSources_get (source : RationalSource integrand lower upper numeratorBound bounds)
    {count : Nat} (physical : Fin count → Interval) (within : ∀ index, (physical index).Within 0 1)
    (index : Fin count) :
    (source.intervalSources physical within).get index = AffineSource.ofWholeBounds integrand (physical index)
      lower upper numeratorBound bounds (within index) source.reciprocal source.reciprocal_original
        source.block source.block_original :=
  intervalSources_get_proof source physical within index

/-- Genuine whole quotient bounds admit every stored interval's actual signed pullback coefficient.

The same contained physical interval places every affine source point in
the original whole domain. Its genuine positive denominator bound proves
zero exclusion before the original affine-source admission is used; no
coefficient equality or source-output reading is supplied.
-/
theorem intervalSources_admitted (source : RationalSource integrand lower upper numeratorBound bounds)
    {count : Nat} (physical : Fin count → Interval) (within : ∀ index, (physical index).Within 0 1)
    (index : Fin count) :
    ((source.intervalSources physical within).get index).program.Admits (fun time =>
      (⟨(physical index).finish - (physical index).start, 0⟩ : Canonical) *
        integrand.eval ⟨Affine.sourceParameter (physical index) time, 0⟩) := by
  apply AffineSource.admits
  intro time first last
  have contained := (within index).sourceParameter_bounds time first last
  have actual := bounds.2.2 (Affine.sourceParameter (physical index) time)
    ((within index).1.trans contained.1) (contained.2.trans (within index).2.2)
  exact integrand.defined_scalar _ (bounds.1.trans_le actual.1).ne'

/-- The same genuine source and interval caches pay their complete ordered finite restriction discrepancy.

The original whole quotient bounds give the domain of every contained
source point. Actual affine-source admissions and the true interval chain
feed the original finite primitive telescope, including stationary entries.
Only finite index equations are transported; no program, sample, geometric
view, observation, scanner or desired source relation is constructed.
-/
theorem interval_sample_le (source : RationalSource integrand lower upper numeratorBound bounds)
    {count : Nat} (physical : Fin count → Interval) (within : ∀ index, (physical index).Within 0 1)
    (chain : Interval.Chain 0 1 (List.ofFn physical))
    (actual : DependentVector (fun index => AffineSource integrand (physical index) lower upper
      ((((physical index).finish - (physical index).start) *
        ((physical index).finish - (physical index).start)) * numeratorBound))) (stage : Nat) :
    Norm.Basic.normSq ((source.program.model stage).integralSample -
      (geometricSum (List.ofFn (fun index => (actual.get index).program))).sample stage) ≤
        quarterRadius
          (Admits.restrictionScale source.program.errorScale (List.ofFn (fun index => (actual.get index).program)))
          stage := by
  let retained := List.ofFn physical
  have countOriginal : retained.length = count := OfFn.Basic.length_ofFn
  let programs := fun index : Fin count => (actual.get index).program
  let indexed := fun index : Fin retained.length => programs (Fin.cast countOriginal index)
  have bounded : ∀ interval ∈ retained, interval.Within 0 1 := by
    intro interval member
    obtain ⟨index, original⟩ := OfFn.Basic.mem_ofFn.mp member
    exact Eq.mp (congrArg (fun value : Interval => value.Within 0 1) original) (within index)
  have admitted (index : Fin retained.length) : (indexed index).Admits (fun time =>
      let interval := retained[index.val]'index.isLt
      integrand.eval ⟨interval.start + (interval.finish - interval.start) * time, 0⟩ *
        (⟨interval.finish - interval.start, 0⟩ : Canonical)) := by
    have original : retained[index.val]'index.isLt = physical (Fin.cast countOriginal index) :=
      OfFn.Basic.getElem_ofFn physical (Fin.cast countOriginal index) index.isLt
    have domain (time : Rational) (first : 0 ≤ time) (last : time ≤ 1) :
        integrand.Defined ⟨Affine.sourceParameter (physical (Fin.cast countOriginal index)) time, 0⟩ := by
      have contained := (within (Fin.cast countOriginal index)).sourceParameter_bounds time first last
      have actualBounds := bounds.2.2 (Affine.sourceParameter (physical (Fin.cast countOriginal index)) time)
        ((within (Fin.cast countOriginal index)).1.trans contained.1)
        (contained.2.trans (within (Fin.cast countOriginal index)).2.2)
      exact integrand.defined_scalar _ (bounds.1.trans_le actualBounds.1).ne'
    have meaning := (actual.get (Fin.cast countOriginal index)).admits domain
    rewrite [original]
    exact meaning.congr (fun _ _ _ => Gaussian.Basic.mul_comm _ _)
  have result := Admits.chain_sample_le chain bounded source.admitted indexed admitted stage
  have table : List.ofFn indexed = List.ofFn programs := OfFn.Basic.ofFn_cast countOriginal programs
  rewrite [table] at result
  exact result

section

universe u v

open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Ascending.Gaussian

/-- Genuine retained affine-source caches telescope an arbitrary signed path on the same original reference primitive.

Every row and the whole interval retain their own programmes and quotient
bounds. Actual endpoint certificates derive all admissions from the
original reference bounds. The supplied original cell and completed
primitive are used directly, including descending, stationary and empty
paths; no source-output relation or repeated primitive construction occurs.
-/
theorem path_interval_sample_le (source : RationalSource integrand lower upper numeratorBound bounds)
    {Point : Type u} {Step : Point → Point → Type v} {Included : Point → Prop}
    {start : Point} {vertices : List Point} (path : Data.List.Path Step Included start vertices)
    (coordinate : Point → Rational)
    (physical : ∀ {first last}, Step first last → Interval)
    (program : ∀ {first last}, Step first last → RefinementProgram)
    (rowLower rowUpper rowNumeratorBound : Fin vertices.length → Rational)
    (rows : ∀ index, AffineSource integrand (physical (path.step index))
      (rowLower index) (rowUpper index) (rowNumeratorBound index))
    (programOriginal : ∀ index, program (path.step index) = (rows index).program)
    (initial : ∀ index, (physical (path.step index)).start = coordinate (path.sourceIndex index))
    (finish : ∀ index, (physical (path.step index)).finish = coordinate (path.targetIndex index))
    (contained : ∀ index, (0 ≤ (physical (path.step index)).start ∧
      (physical (path.step index)).start ≤ 1) ∧
      (0 ≤ (physical (path.step index)).finish ∧ (physical (path.step index)).finish ≤ 1))
    {wholeInterval : Interval} {wholeLower wholeUpper wholeNumeratorBound : Rational}
    (whole : AffineSource integrand wholeInterval wholeLower wholeUpper wholeNumeratorBound)
    (wholeInitial : wholeInterval.start = coordinate start)
    (wholeTerminal : wholeInterval.finish = coordinate path.terminal)
    (firstInside : 0 ≤ wholeInterval.start ∧ wholeInterval.start ≤ 1)
    (lastInside : 0 ≤ wholeInterval.finish ∧ wholeInterval.finish ≤ 1)
    (stage : Nat) (cell : CellModel) (cellOriginal : (source.program.model stage).cells = [cell])
    (paid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (cell.displacement * Evaluation.eval cell.polynomial ⟨time, 0⟩ - integrand.eval ⟨time, 0⟩) ≤
        cell.weightedAllowance)
    (primitive : DensePrimitive (Primitive.displacedPolynomial cell) Primitive.unitBox)
    (primitiveOriginal : primitive =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox) :
    Norm.Basic.normSq ((whole.program.model stage).integralSample -
      Norm.Sum.Basic.gaussianSum (path.readSteps (fun actual => ((program actual).model stage).integralSample))) ≤
      quarterRadius (2 * (4 * ((wholeInterval.finish - wholeInterval.start) ^ 2 * source.program.errorScale +
        whole.program.errorScale) + (path.positions.length : Rational) *
          Algebra.FiniteSum.Rational.Squares.coordinateSum (path.positions.map (fun index =>
            4 * (((physical (path.step index)).finish - (physical (path.step index)).start) ^ 2 *
              source.program.errorScale + (program (path.step index)).errorScale))))) stage := by
  let coefficient := fun {first last} (actual : Step first last) (time : Rational) =>
    (⟨(physical actual).finish - (physical actual).start, 0⟩ : Canonical) *
      integrand.eval ⟨Affine.sourceParameter (physical actual) time, 0⟩
  let map := fun index time => Affine.sourceParameter (physical (path.step index)) time
  let tangent := fun index : Fin vertices.length =>
    (physical (path.step index)).finish - (physical (path.step index)).start
  have admitted (index : Fin vertices.length) :
      (program (path.step index)).Admits (coefficient (path.step index)) := by
    have actual := (rows index).admits_ofEndpoints lower upper numeratorBound bounds
      (contained index).1 (contained index).2
    rewrite [← programOriginal index] at actual
    exact actual
  have mapFirst (index : Fin vertices.length) : map index 0 = coordinate (path.sourceIndex index) := by
    exact (show Affine.sourceParameter (physical (path.step index)) 0 =
      (physical (path.step index)).start by dsimp only [Affine.sourceParameter]; ring1).trans (initial index)
  have mapLast (index : Fin vertices.length) : map index 1 = coordinate (path.targetIndex index) := by
    exact (show Affine.sourceParameter (physical (path.step index)) 1 =
      (physical (path.step index)).finish by dsimp only [Affine.sourceParameter]; ring1).trans (finish index)
  have inside (index : Fin vertices.length) (time : Rational) (first : 0 ≤ time) (last : time ≤ 1) :
      0 ≤ map index time ∧ map index time ≤ 1 := by
    have actual := Purelib.Geometry.Rational.Box.coordinate_between
      (contained index).1 (contained index).2 ⟨first, last⟩
    exact (show (physical (path.step index)).start + time *
        ((physical (path.step index)).finish - (physical (path.step index)).start) = map index time by
      dsimp only [map, Affine.sourceParameter]; ring1) ▸ actual
  have movement (index : Fin vertices.length) (x y : Rational)
      (_ : 0 ≤ x) (_ : x ≤ 1) (_ : 0 ≤ y) (_ : y ≤ 1) :
      (map index x - map index y) ^ 2 ≤ tangent index ^ 2 * (x - y) ^ 2 := by
    exact (show (map index x - map index y) ^ 2 = tangent index ^ 2 * (x - y) ^ 2 by
      dsimp only [map, tangent, Affine.sourceParameter]; ring1).le
  have remainder (index : Fin vertices.length) (x y : Rational)
      (_ : 0 ≤ x) (_ : x ≤ 1) (_ : 0 ≤ y) (_ : y ≤ 1) :
      (map index x - map index y - tangent index * (x - y)) ^ 2 ≤ 0 * (x - y) ^ 4 := by
    exact (show (map index x - map index y - tangent index * (x - y)) ^ 2 = 0 * (x - y) ^ 4 by
      dsimp only [map, tangent, Affine.sourceParameter]; ring1).le
  have wholeAdmitted := whole.admits_ofEndpoints lower upper numeratorBound bounds firstInside lastInside
  have wholeChain (time : Rational) (_ : 0 ≤ time) (_ : time ≤ 1) :
      (⟨wholeInterval.finish - wholeInterval.start, 0⟩ : Canonical) *
        integrand.eval ⟨Affine.sourceParameter wholeInterval time, 0⟩ =
      integrand.eval ⟨coordinate start + (coordinate path.terminal - coordinate start) * time, 0⟩ *
        (⟨coordinate path.terminal - coordinate start, 0⟩ : Canonical) := by
    dsimp only [Affine.sourceParameter]
    rewrite [wholeInitial, wholeTerminal]
    exact Gaussian.Basic.mul_comm _ _
  have startInside := firstInside
  have terminalInside := lastInside
  rewrite [wholeInitial] at startInside
  rewrite [wholeTerminal] at terminalInside
  have estimate := Admits.reparameterization_path_interval_sample_le path program coefficient admitted
    coordinate map (fun index _time => tangent index) mapFirst mapLast inside
    (fun index => tangent index ^ 2) (fun index => tangent index ^ 2) (fun _index => 0)
    (fun _index _time _first _last => Rat.Fraction.Order.Basic.le_refl _)
    movement remainder source.program (fun time => integrand.eval ⟨time, 0⟩)
    (fun _index _time _first _last => Gaussian.Basic.mul_comm _ _)
    startInside terminalInside whole.program _ wholeAdmitted wholeChain
    stage cell cellOriginal paid primitive primitiveOriginal
  rewrite [← wholeInitial, ← wholeTerminal] at estimate
  exact estimate

open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)

/-- The exact original programme model, singleton cell and completed dense primitive at one retained source depth.

This reducible view preserves the original rational source and depth as
indices, the same three runtime entries in their original order, and all
model/cell/primitive constructor equations. It introduces no programme,
path, chart or alternative primitive owner.
-/
abbrev PrimitiveStage (source : RationalSource integrand lower upper numeratorBound bounds) (stage : Nat) :=
  RefinementProgram.PrimitiveStage source.program stage

namespace PrimitiveStage

variable {source : RationalSource integrand lower upper numeratorBound bounds} {stage : Nat}

/-- Read the same original programme model retained at this source depth. -/
abbrev model (actual : PrimitiveStage source stage) : PathModel :=
  RefinementProgram.PrimitiveStage.model actual

/-- Read the same original singleton cell without running its selector again. -/
abbrev cell (actual : PrimitiveStage source stage) : CellModel :=
  RefinementProgram.PrimitiveStage.cell actual

/-- Read the original completed finite primitive with its same cell polynomial and box indices. -/
abbrev primitive (actual : PrimitiveStage source stage) :
    DensePrimitive (Primitive.displacedPolynomial actual.cell) Primitive.unitBox :=
  RefinementProgram.PrimitiveStage.primitive actual

/-- The retained model has its exact original source/depth identity. -/
theorem model_original (actual : PrimitiveStage source stage) : actual.model = source.program.model stage :=
  RefinementProgram.PrimitiveStage.model_original actual

/-- The original model retains this same cell as its actual singleton word. -/
theorem cell_at_model (actual : PrimitiveStage source stage) : actual.model.cells = [actual.cell] :=
  RefinementProgram.PrimitiveStage.cell_at_model actual

/-- The retained source programme's actual model reads this same original singleton. -/
theorem cell_original (actual : PrimitiveStage source stage) :
    (source.program.model stage).cells = [actual.cell] :=
  (congrArg PathModel.cells actual.model_original.symm).trans actual.cell_at_model

/-- The completed primitive retains its exact original coefficient factory and cell indices. -/
theorem primitive_original (actual : PrimitiveStage source stage) : actual.primitive =
    DensePrimitive.ofPolynomial (Primitive.displacedPolynomial actual.cell) Primitive.unitBox :=
  RefinementProgram.PrimitiveStage.primitive_original actual

/-- The original source admission pays the same saved cell without selecting or constructing it again. -/
theorem paid (actual : PrimitiveStage source stage) (time : Rational) (first : 0 ≤ time) (last : time ≤ 1) :
    Norm.Basic.normSq (actual.cell.displacement * Evaluation.eval actual.cell.polynomial ⟨time, 0⟩ -
      integrand.eval ⟨time, 0⟩) ≤ actual.cell.weightedAllowance := by
  have result := source.admitted.cellOfModel_paid stage actual.model actual.model_original time first last
  rewrite [source.admitted.cellOfModel_eq stage actual.model actual.model_original actual.cell actual.cell_at_model]
    at result
  exact result

/-- Adopt the exact already completed source model, singleton and primitive through their original equations.

The constructor retains the same tuple layout and supplied runtime
pointers. It performs no model evaluation, singleton selection, polynomial
integration, source construction or observation request.
-/
def ofCaches (source : RationalSource integrand lower upper numeratorBound bounds) (stage : Nat)
    (model : PathModel) (modelOriginal : model = source.program.model stage)
    (cell : CellModel) (cellOriginal : model.cells = [cell])
    (primitive : DensePrimitive (Primitive.displacedPolynomial cell) Primitive.unitBox)
    (primitiveOriginal : primitive =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox) :
    PrimitiveStage source stage :=
  RefinementProgram.PrimitiveStage.ofCaches source.program stage model modelOriginal cell cellOriginal
    primitive primitiveOriginal

/-- The specialized adopter preserves the complete previous source-indexed tuple for every supplied cache. -/
private theorem ofCaches_previous (source : RationalSource integrand lower upper numeratorBound bounds)
    (stage : Nat) (model : PathModel) (modelOriginal : model = source.program.model stage)
    (cell : CellModel) (cellOriginal : model.cells = [cell])
    (primitive : DensePrimitive (Primitive.displacedPolynomial cell) Primitive.unitBox)
    (primitiveOriginal : primitive =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox) :
    ofCaches source stage model modelOriginal cell cellOriginal primitive primitiveOriginal =
      ⟨model, modelOriginal, cell, cellOriginal, primitive, primitiveOriginal⟩ :=
  RefinementProgram.PrimitiveStage.ofCaches_original source.program stage model modelOriginal cell cellOriginal
    primitive primitiveOriginal

/-- The cache adopter reads the exact supplied original model pointer. -/
private theorem ofCaches_model_proof (source : RationalSource integrand lower upper numeratorBound bounds) (stage : Nat)
    (model : PathModel) (modelOriginal : model = source.program.model stage)
    (cell : CellModel) (cellOriginal : model.cells = [cell])
    (primitive : DensePrimitive (Primitive.displacedPolynomial cell) Primitive.unitBox)
    (primitiveOriginal : primitive =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox) :
    (ofCaches source stage model modelOriginal cell cellOriginal primitive primitiveOriginal).model = model := rfl

/-- The opaque cache adopter reads the exact supplied original model. -/
theorem ofCaches_model (source : RationalSource integrand lower upper numeratorBound bounds) (stage : Nat)
    (model : PathModel) (modelOriginal : model = source.program.model stage)
    (cell : CellModel) (cellOriginal : model.cells = [cell])
    (primitive : DensePrimitive (Primitive.displacedPolynomial cell) Primitive.unitBox)
    (primitiveOriginal : primitive =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox) :
    (ofCaches source stage model modelOriginal cell cellOriginal primitive primitiveOriginal).model = model :=
  ofCaches_model_proof source stage model modelOriginal cell cellOriginal primitive primitiveOriginal

/-- The cache adopter reads the same supplied singleton rather than selecting another cell. -/
private theorem ofCaches_cell_proof (source : RationalSource integrand lower upper numeratorBound bounds) (stage : Nat)
    (model : PathModel) (modelOriginal : model = source.program.model stage)
    (cell : CellModel) (cellOriginal : model.cells = [cell])
    (primitive : DensePrimitive (Primitive.displacedPolynomial cell) Primitive.unitBox)
    (primitiveOriginal : primitive =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox) :
    (ofCaches source stage model modelOriginal cell cellOriginal primitive primitiveOriginal).cell = cell := rfl

/-- The opaque cache adopter reads the exact supplied singleton cell. -/
theorem ofCaches_cell (source : RationalSource integrand lower upper numeratorBound bounds) (stage : Nat)
    (model : PathModel) (modelOriginal : model = source.program.model stage)
    (cell : CellModel) (cellOriginal : model.cells = [cell])
    (primitive : DensePrimitive (Primitive.displacedPolynomial cell) Primitive.unitBox)
    (primitiveOriginal : primitive =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox) :
    (ofCaches source stage model modelOriginal cell cellOriginal primitive primitiveOriginal).cell = cell :=
  ofCaches_cell_proof source stage model modelOriginal cell cellOriginal primitive primitiveOriginal

/-- The adopter retains the whole completed primitive at its original dependent cell index. -/
private theorem ofCaches_primitive_proof (source : RationalSource integrand lower upper numeratorBound bounds)
    (stage : Nat)
    (model : PathModel) (modelOriginal : model = source.program.model stage)
    (cell : CellModel) (cellOriginal : model.cells = [cell])
    (primitive : DensePrimitive (Primitive.displacedPolynomial cell) Primitive.unitBox)
    (primitiveOriginal : primitive =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox) :
    HEq (ofCaches source stage model modelOriginal cell cellOriginal primitive primitiveOriginal).primitive
      primitive := HEq.rfl

/-- The opaque cache adopter retains the whole completed primitive at its original dependent cell index. -/
theorem ofCaches_primitive (source : RationalSource integrand lower upper numeratorBound bounds) (stage : Nat)
    (model : PathModel) (modelOriginal : model = source.program.model stage)
    (cell : CellModel) (cellOriginal : model.cells = [cell])
    (primitive : DensePrimitive (Primitive.displacedPolynomial cell) Primitive.unitBox)
    (primitiveOriginal : primitive =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox) :
    HEq (ofCaches source stage model modelOriginal cell cellOriginal primitive primitiveOriginal).primitive
      primitive :=
  ofCaches_primitive_proof source stage model modelOriginal cell cellOriginal primitive primitiveOriginal

/-- Compute one original model, select its genuine admitted singleton once, and complete its missing primitive once.

The original computation branch supplies the same cache adopter. Both
builders and later comparison readers retain this one tuple at the same
source/depth; no independently recomputed cell or primitive is used behind
equal readbacks.
-/
def prepare (source : RationalSource integrand lower upper numeratorBound bounds) (stage : Nat) :
    PrimitiveStage source stage :=
  RefinementProgram.PrimitiveStage.prepare source.program source.admitted stage

/-- The complete all-input prepared tuple is the exact original whole model/cell/primitive construction expression. -/
private theorem prepare_original_proof (source : RationalSource integrand lower upper numeratorBound bounds)
    (stage : Nat) :
    prepare source stage =
      (let model := source.program.model stage
       let cell := source.admitted.cellOfModel stage model rfl
       let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox
       ⟨model, rfl, cell, source.admitted.cellOfModel_original stage model rfl, primitive, rfl⟩) := rfl

/-- Opaque preparation retains the original complete record for every source and depth. -/
theorem prepare_original (source : RationalSource integrand lower upper numeratorBound bounds) (stage : Nat) :
    prepare source stage =
      (let model := source.program.model stage
       let cell := source.admitted.cellOfModel stage model rfl
       let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox
       ⟨model, rfl, cell, source.admitted.cellOfModel_original stage model rfl, primitive, rfl⟩) :=
  prepare_original_proof source stage

end PrimitiveStage

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_eq_mul_pow)

/-- Derive an original signed-path output comparison from the same saved source stages and observations.

The actual source rows and endpoint equations derive the finite primitive
estimate internally. Each supplied original stage is adopted once at its
depth, and both completed whole folds, every head/geometric controller and
the retained whole-sum controller are consumed directly. Common payment
factors are cached outside occurrence readers; no programme, observation,
primitive or proper-tail comparison is rebuilt behind equal readbacks.
-/
def path_interval_output_equivalent_ofObservations (source : RationalSource integrand lower upper numeratorBound bounds)
    {Point : Type u} {Step : Point → Point → Type v} {Included : Point → Prop}
    {start : Point} {vertices : List Point} (path : Data.List.Path Step Included start vertices)
    (coordinate : Point → Rational)
    (physical : ∀ {first last}, Step first last → Interval)
    (program : ∀ {first last}, Step first last → RefinementProgram)
    (rowLower rowUpper rowNumeratorBound : Fin vertices.length → Rational)
    (rows : ∀ index, AffineSource integrand (physical (path.step index))
      (rowLower index) (rowUpper index) (rowNumeratorBound index))
    (programOriginal : ∀ index, program (path.step index) = (rows index).program)
    (initial : ∀ index, (physical (path.step index)).start = coordinate (path.sourceIndex index))
    (finish : ∀ index, (physical (path.step index)).finish = coordinate (path.targetIndex index))
    (contained : ∀ index, (0 ≤ (physical (path.step index)).start ∧
      (physical (path.step index)).start ≤ 1) ∧
      (0 ≤ (physical (path.step index)).finish ∧ (physical (path.step index)).finish ≤ 1))
    {wholeInterval : Interval} {wholeLower wholeUpper wholeNumeratorBound : Rational}
    (whole : AffineSource integrand wholeInterval wholeLower wholeUpper wholeNumeratorBound)
    (wholeInitial : wholeInterval.start = coordinate start)
    (wholeTerminal : wholeInterval.finish = coordinate path.terminal)
    (firstInside : 0 ≤ wholeInterval.start ∧ wholeInterval.start ≤ 1)
    (lastInside : 0 ≤ wholeInterval.finish ∧ wholeInterval.finish ≤ 1)
    (stages : ∀ depth, PrimitiveStage source depth)
    (pathPositions : List (Fin vertices.length)) (pathPositionsOriginal : pathPositions = path.positions)
    {Index : Type} (sourcePrograms : Index → RefinementProgram) (positions : List Index)
    (wordOriginal : positions.map sourcePrograms = path.readSteps program)
    (wholeProgram : RefinementProgram) (wholeProgramOriginal : wholeProgram = whole.program)
    (heads : Index → CoherentNamed) (geometries : Index → GeometricApproximation)
    (headsOriginal : ∀ index, heads index = (sourcePrograms index).output)
    (geometriesOriginal : ∀ index, geometries index = (sourcePrograms index).geometric)
    (wholeHead summed : CoherentNamed) (wholeGeometric summedGeometric : GeometricApproximation)
    (wholeHeadOriginal : wholeHead = wholeProgram.output)
    (wholeGeometricOriginal : wholeGeometric = wholeProgram.geometric)
    (summedOriginal : summed = Sum.sumList (positions.map heads))
    (summedGeometricOriginal : summedGeometric = Sum.geometricList (positions.map geometries))
    (comparisons : ∀ index, NamedEquivalent (heads index).name (geometries index).toApproximation.toNamed)
    (_comparisonsOriginal : ∀ index, comparisons index = Comparison.output_equivalent_geometric_ofObservations
      (sourcePrograms index) (heads index) (geometries index) (headsOriginal index) (geometriesOriginal index))
    (wholeCompared : NamedEquivalent wholeHead.name wholeGeometric.toApproximation.toNamed)
    (_wholeComparedOriginal : wholeCompared = Comparison.output_equivalent_geometric_ofObservations
      wholeProgram wholeHead wholeGeometric wholeHeadOriginal wholeGeometricOriginal)
    (summedCompared : NamedEquivalent summed.name summedGeometric.toApproximation.toNamed)
    (_summedComparedOriginal : summedCompared = Sum.equivalent_geometric_ofHeadComparisons
      heads geometries comparisons positions summed summedGeometric summedOriginal summedGeometricOriginal) :
    NamedEquivalent wholeHead.name summed.name := by
  let referenceScale := source.program.errorScale
  let wholeScale := whole.program.errorScale
  let outerSpan := wholeInterval.finish - wholeInterval.start
  let count := (pathPositions.length : Rational)
  let rates := pathPositions.map (fun index =>
    4 * (((physical (path.step index)).finish - (physical (path.step index)).start) ^ 2 *
      referenceScale + (program (path.step index)).errorScale))
  let payment := 2 * (4 * (outerSpan ^ 2 * referenceScale + wholeScale) +
    count * Algebra.FiniteSum.Rational.Squares.coordinateSum rates)
  have finite (depth : Nat) (actual : PrimitiveStage source depth) :
      Norm.Basic.normSq ((wholeProgram.model depth).integralSample -
        Norm.Sum.Basic.gaussianSum ((path.readSteps program).map
          fun entry => (entry.model depth).integralSample)) ≤ quarterRadius payment depth := by
    rewrite [wholeProgramOriginal,
      path.map_readSteps program (fun entry : RefinementProgram => (entry.model depth).integralSample)]
    have result := source.path_interval_sample_le path coordinate physical program
      rowLower rowUpper rowNumeratorBound rows programOriginal initial finish contained
      whole wholeInitial wholeTerminal firstInside lastInside depth actual.cell actual.cell_original
      (fun time first last => actual.paid time first last) actual.primitive actual.primitive_original
    rewrite [← pathPositionsOriginal] at result
    exact result
  have paid (depth : Nat) : Norm.Basic.normSq ((wholeProgram.model depth).integralSample -
      Norm.Sum.Basic.gaussianSum ((path.readSteps program).map
        fun entry => (entry.model depth).integralSample)) ≤ quarterRadius payment depth :=
    finite depth (stages depth)
  have nonnegative : 0 ≤ payment :=
    ((Norm.Basic.normSq_nonneg _).trans (paid 0)).trans_eq (by
      rewrite [quarterRadius_eq_mul_pow]
      change payment * 1 = payment
      exact Rat.Fraction.Field.mul_one_direct _)
  exact whole_word_output_equivalent_ofObservations wholeProgram sourcePrograms positions
    (path.readSteps program) wordOriginal heads geometries headsOriginal geometriesOriginal
    wholeHead summed wholeGeometric summedGeometric wholeHeadOriginal wholeGeometricOriginal
    summedOriginal summedGeometricOriginal comparisons _comparisonsOriginal wholeCompared _wholeComparedOriginal
    summedCompared _summedComparedOriginal payment nonnegative paid

/-- Delegation retains the complete previous whole-word factory value for every original supplied cache. -/
private theorem path_interval_output_equivalent_previous (source : RationalSource integrand lower upper numeratorBound
  bounds)
    {Point : Type u} {Step : Point → Point → Type v} {Included : Point → Prop}
    {start : Point} {vertices : List Point} (path : Data.List.Path Step Included start vertices)
    (coordinate : Point → Rational)
    (physical : ∀ {first last}, Step first last → Interval)
    (program : ∀ {first last}, Step first last → RefinementProgram)
    (rowLower rowUpper rowNumeratorBound : Fin vertices.length → Rational)
    (rows : ∀ index, AffineSource integrand (physical (path.step index))
      (rowLower index) (rowUpper index) (rowNumeratorBound index))
    (programOriginal : ∀ index, program (path.step index) = (rows index).program)
    (initial : ∀ index, (physical (path.step index)).start = coordinate (path.sourceIndex index))
    (finish : ∀ index, (physical (path.step index)).finish = coordinate (path.targetIndex index))
    (contained : ∀ index, (0 ≤ (physical (path.step index)).start ∧
      (physical (path.step index)).start ≤ 1) ∧
      (0 ≤ (physical (path.step index)).finish ∧ (physical (path.step index)).finish ≤ 1))
    {wholeInterval : Interval} {wholeLower wholeUpper wholeNumeratorBound : Rational}
    (whole : AffineSource integrand wholeInterval wholeLower wholeUpper wholeNumeratorBound)
    (wholeInitial : wholeInterval.start = coordinate start)
    (wholeTerminal : wholeInterval.finish = coordinate path.terminal)
    (firstInside : 0 ≤ wholeInterval.start ∧ wholeInterval.start ≤ 1)
    (lastInside : 0 ≤ wholeInterval.finish ∧ wholeInterval.finish ≤ 1)
    (stages : ∀ depth, PrimitiveStage source depth)
    (pathPositions : List (Fin vertices.length)) (pathPositionsOriginal : pathPositions = path.positions)
    {Index : Type} (sourcePrograms : Index → RefinementProgram) (positions : List Index)
    (wordOriginal : positions.map sourcePrograms = path.readSteps program)
    (wholeProgram : RefinementProgram) (wholeProgramOriginal : wholeProgram = whole.program)
    (heads : Index → CoherentNamed) (geometries : Index → GeometricApproximation)
    (headsOriginal : ∀ index, heads index = (sourcePrograms index).output)
    (geometriesOriginal : ∀ index, geometries index = (sourcePrograms index).geometric)
    (wholeHead summed : CoherentNamed) (wholeGeometric summedGeometric : GeometricApproximation)
    (wholeHeadOriginal : wholeHead = wholeProgram.output)
    (wholeGeometricOriginal : wholeGeometric = wholeProgram.geometric)
    (summedOriginal : summed = Sum.sumList (positions.map heads))
    (summedGeometricOriginal : summedGeometric = Sum.geometricList (positions.map geometries))
    (comparisons : ∀ index, NamedEquivalent (heads index).name (geometries index).toApproximation.toNamed)
    (_comparisonsOriginal : ∀ index, comparisons index = Comparison.output_equivalent_geometric_ofObservations
      (sourcePrograms index) (heads index) (geometries index) (headsOriginal index) (geometriesOriginal index))
    (wholeCompared : NamedEquivalent wholeHead.name wholeGeometric.toApproximation.toNamed)
    (_wholeComparedOriginal : wholeCompared = Comparison.output_equivalent_geometric_ofObservations
      wholeProgram wholeHead wholeGeometric wholeHeadOriginal wholeGeometricOriginal)
    (summedCompared : NamedEquivalent summed.name summedGeometric.toApproximation.toNamed)
    (_summedComparedOriginal : summedCompared = Sum.equivalent_geometric_ofHeadComparisons
      heads geometries comparisons positions summed summedGeometric summedOriginal summedGeometricOriginal) :
    path_interval_output_equivalent_ofObservations source path coordinate physical program rowLower rowUpper
      rowNumeratorBound rows programOriginal initial finish contained whole wholeInitial wholeTerminal firstInside
      lastInside stages pathPositions pathPositionsOriginal sourcePrograms positions wordOriginal wholeProgram
      wholeProgramOriginal heads geometries headsOriginal geometriesOriginal wholeHead summed wholeGeometric
      summedGeometric wholeHeadOriginal wholeGeometricOriginal summedOriginal summedGeometricOriginal comparisons
      _comparisonsOriginal wholeCompared _wholeComparedOriginal summedCompared _summedComparedOriginal =
      (by
        let referenceScale := source.program.errorScale
        let wholeScale := whole.program.errorScale
        let outerSpan := wholeInterval.finish - wholeInterval.start
        let count := (pathPositions.length : Rational)
        let rates := pathPositions.map (fun index =>
          4 * (((physical (path.step index)).finish - (physical (path.step index)).start) ^ 2 *
            referenceScale + (program (path.step index)).errorScale))
        let payment := 2 * (4 * (outerSpan ^ 2 * referenceScale + wholeScale) +
          count * Algebra.FiniteSum.Rational.Squares.coordinateSum rates)
        have wholeSample (depth : Nat) :
            wholeGeometric.sample depth = (whole.program.model depth).integralSample := by
          have observed := congrArg (fun actual : GeometricApproximation => actual.sample depth) wholeGeometricOriginal
          change wholeGeometric.sample depth = (wholeProgram.model depth).integralSample at observed
          exact observed.trans (congrArg (fun actual : RefinementProgram => (actual.model depth).integralSample)
            wholeProgramOriginal)
        have summedSample (depth : Nat) : summedGeometric.sample depth =
            Norm.Sum.Basic.gaussianSum (path.readSteps (fun actual => ((program actual).model depth).integralSample))
              := by
          have folded := Sum.geometricList_sample (positions.map geometries) depth
          have composed := Data.List.Map.map_map (fun actual : GeometricApproximation => actual.sample depth)
            geometries positions
          have rowSample (index : Index) :
              (geometries index).sample depth = ((sourcePrograms index).model depth).integralSample := by
            exact congrArg (fun actual : GeometricApproximation => actual.sample depth) (geometriesOriginal index)
          have rowsOriginal := Data.List.Map.map_congr_left
            (function := fun index : Index => (geometries index).sample depth)
            (other := fun index => ((sourcePrograms index).model depth).integralSample)
            (values := positions) (fun index _member => rowSample index)
          have composedPrograms := Data.List.Map.map_map
            (fun actual : RefinementProgram => (actual.model depth).integralSample) sourcePrograms positions
          have order := congrArg (fun values : List RefinementProgram =>
            values.map fun actual => (actual.model depth).integralSample) wordOriginal
          have readback := path.map_readSteps program (fun actual : RefinementProgram => (actual.model
            depth).integralSample)
          exact (congrArg (fun actual : GeometricApproximation => actual.sample depth) summedGeometricOriginal).trans
            (folded.trans (congrArg Norm.Sum.Basic.gaussianSum
              (composed.trans (rowsOriginal.trans (composedPrograms.symm.trans (order.trans readback))))))
        have finite (depth : Nat) (actual : PrimitiveStage source depth) :
            Norm.Basic.normSq ((whole.program.model depth).integralSample -
              Norm.Sum.Basic.gaussianSum (path.readSteps (fun entry => ((program entry).model depth).integralSample))) ≤
              quarterRadius payment depth := by
          have result := source.path_interval_sample_le path coordinate physical program
            rowLower rowUpper rowNumeratorBound rows programOriginal initial finish contained
            whole wholeInitial wholeTerminal firstInside lastInside depth actual.cell actual.cell_original
            (fun time first last => actual.paid time first last) actual.primitive actual.primitive_original
          rewrite [← pathPositionsOriginal] at result
          exact result
        have paid (depth : Nat) : Norm.Basic.normSq (wholeGeometric.sample depth - summedGeometric.sample depth) ≤
            quarterRadius payment depth := by
          let actual := stages depth
          rewrite [wholeSample depth, summedSample depth]
          exact finite depth actual
        have nonnegative : 0 ≤ payment :=
          ((Norm.Basic.normSq_nonneg _).trans (paid 0)).trans_eq (by
            rewrite [quarterRadius_eq_mul_pow]
            change payment * 1 = payment
            exact Rat.Fraction.Field.mul_one_direct _)
        let compared := Comparison.geometricNamed_equivalent_of_samples_close
          wholeGeometric summedGeometric payment nonnegative paid
        exact wholeCompared.trans (compared.trans summedCompared.symm)
      ) := by
  dsimp only [path_interval_output_equivalent_ofObservations]
  rewrite [whole_word_output_equivalent_ofObservations_original]
  rfl

end

end RationalSource

namespace AffineSource

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius

/-- Compare a retained positive-reference endpoint source with an actual bounded rational logarithmic pullback.

The original rational expression, its four coefficient/formal derivative
tables and six Horner/Taylor caches derive the normalized map and genuine
C1 budgets. Positive whole-interval values give zero exclusion. Actual
reference bounds derive both reference and endpoint admissions internally;
the other programme supplies its genuine physical coefficient admission.
Both completed heads, geometries and comparison controllers are retained.
No endpoint-output, target-admission or logarithm relation is a premise.
-/
def positive_pullback_output_equivalent_ofObservations
    {integrand : RationalPolynomial} {interval : Interval} {lower upper numeratorBound : Rational}
    (source : AffineSource integrand interval lower upper numeratorBound)
    (referenceLower referenceUpper referenceNumeratorBound : Rational)
    (referenceBounds : RationalBounds integrand referenceLower referenceUpper referenceNumeratorBound)
    (reference : RefinementProgram)
    (referenceOriginal : reference = ofRational integrand
      referenceLower referenceUpper referenceNumeratorBound referenceBounds)
    (firstValue lastValue factor : Rational) (positive : 0 < firstValue) (ordered : firstValue < lastValue)
    (factorOriginal : factor = 1 / (lastValue - firstValue))
    (kernel : ∀ time, 0 ≤ time → time ≤ 1 → integrand.eval ⟨time, 0⟩ =
      coordinate ((lastValue - firstValue) / (firstValue + (lastValue - firstValue) * time)))
    (expression : RationalPolynomial) (numerator denominator numeratorDerivative denominatorDerivative :
      DensePolynomial Rational)
    (numeratorOriginal : numerator = Polynomial.Ascending.Rational.Dense.toDense expression.numerator)
    (denominatorOriginal : denominator = Polynomial.Ascending.Rational.Dense.toDense expression.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Polynomial.Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Polynomial.Dense.Derivative.derivative denominator)
    (physical : Rat.Interval.Bounds)
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative physical)
    (floor : Rational) (floorPositive : 0 < floor)
    (denominatorFloor : ∀ point, physical.Contains point → floor ≤ denominator.eval point ^ 2)
    (domain : ∀ point, physical.Contains point → expression.Defined ⟨point, 0⟩)
    (range : ∀ point, physical.Contains point → firstValue ≤ numerator.eval point / denominator.eval point ∧
      numerator.eval point / denominator.eval point ≤ lastValue)
    (initial : interval.start = Quotient.normalize numerator denominator physical (-firstValue) factor 0)
    (terminal : interval.finish = Quotient.normalize numerator denominator physical (-firstValue) factor 1)
    (program : RefinementProgram)
    (admitted : program.Admits (fun time => coordinate (physical.upper - physical.lower) *
      (expression.derivativeEval ⟨physical.lower + (physical.upper - physical.lower) * time, 0⟩ /
        expression.eval ⟨physical.lower + (physical.upper - physical.lower) * time, 0⟩)))
    (sourceOutput targetOutput : CoherentNamed) (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceOutputOriginal : sourceOutput = source.program.output)
    (targetOutputOriginal : targetOutput = program.output)
    (sourceGeometricOriginal : sourceGeometric = source.program.geometric)
    (targetGeometricOriginal : targetGeometric = program.geometric)
    (sourceComparison : NamedEquivalent sourceOutput.name (geometricNamed sourceGeometric).name)
    (_sourceComparisonOriginal : sourceComparison = Comparison.output_equivalent_geometric_ofObservations
      source.program sourceOutput sourceGeometric sourceOutputOriginal sourceGeometricOriginal)
    (targetComparison : NamedEquivalent targetOutput.name (geometricNamed targetGeometric).name)
    (_targetComparisonOriginal : targetComparison = Comparison.output_equivalent_geometric_ofObservations
      program targetOutput targetGeometric targetOutputOriginal targetGeometricOriginal) :
    NamedEquivalent sourceOutput.name targetOutput.name := by
  let map := Quotient.normalize numerator denominator physical (-firstValue) factor
  have inside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : 0 ≤ map time ∧ map time ≤ 1 :=
    Quotient.normalize_between numerator denominator physical firstValue lastValue factor
      ordered factorOriginal range time lower upper
  have referenceAdmitted : reference.Admits (fun time => integrand.eval ⟨time, 0⟩) := by
    rewrite [referenceOriginal]
    exact ofRational_admits integrand referenceLower referenceUpper referenceNumeratorBound referenceBounds
  have endpointDomain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      integrand.Defined ⟨Affine.sourceParameter interval time, 0⟩ := by
    have first : 0 ≤ interval.start ∧ interval.start ≤ 1 := by
      rewrite [initial]
      exact inside 0 (by decide) (by decide)
    have last : 0 ≤ interval.finish ∧ interval.finish ≤ 1 := by
      rewrite [terminal]
      exact inside 1 (by decide) (by decide)
    have bounded := Geometry.Rational.Box.coordinate_between first last ⟨lower, upper⟩
    have reading : Affine.sourceParameter interval time =
        interval.start + time * (interval.finish - interval.start) := by
      change interval.start + (interval.finish - interval.start) * time = _
      ring1
    rewrite [← reading] at bounded
    exact integrand.defined_scalar _
      (referenceBounds.1.trans_le (referenceBounds.2.2 _ bounded.1 bounded.2).1).ne'
  have endpointAdmitted := source.admits endpointDomain
  have endpointChain (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1) :
      (⟨interval.finish - interval.start, 0⟩ : Canonical) *
          integrand.eval ⟨Affine.sourceParameter interval time, 0⟩ =
        integrand.eval ⟨interval.start + (interval.finish - interval.start) * time, 0⟩ *
          (⟨interval.finish - interval.start, 0⟩ : Canonical) := Gaussian.Basic.mul_comm _ _
  exact Admits.positive_pullback_output_equivalent_ofObservations reference referenceAdmitted interval.start
    interval.finish source.program endpointAdmitted endpointChain firstValue lastValue factor positive ordered
    factorOriginal kernel expression numerator denominator numeratorDerivative denominatorDerivative numeratorOriginal
    denominatorOriginal numeratorDerivativeOriginal denominatorDerivativeOriginal physical values floor floorPositive
    denominatorFloor domain range initial terminal program admitted sourceOutput targetOutput sourceGeometric
    targetGeometric sourceOutputOriginal targetOutputOriginal sourceGeometricOriginal targetGeometricOriginal
    sourceComparison _sourceComparisonOriginal targetComparison _targetComparisonOriginal

end AffineSource

section PathWhole

universe u v

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison (coherentNeg_equivalent_geometricNeg)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)

/-- Compare an admitted reference programme with the same complete forward-mapped path word.

Every path occurrence retains its original programme, coefficient admission,
clock and observation. The independently retained reference observation,
whole observed fold and supplied primitive stage at each depth are consumed
directly. Actual normalized endpoints and first-jet bounds derive the finite
payment; no output comparison or approximate residual is supplied.
-/
def path_whole_output_equivalent_ofObservedFold {Point : Type u} {Step : Point → Point → Type v}
    {Included : Point → Prop} {start : Point} {vertices : List Point}
    (path : Data.List.Path Step Included start vertices)
    (program : ∀ {first last}, Step first last → RefinementProgram)
    (coefficient : ∀ {first last}, Step first last → Rational → Canonical)
    (admitted : ∀ index : Fin vertices.length, (program (path.step index)).Admits (coefficient (path.step index)))
    (coordinate : Point → Rational) (maps tangents : Fin vertices.length → Rational → Rational)
    (initial : ∀ index, maps index 0 = coordinate (path.sourceIndex index))
    (finish : ∀ index, maps index 1 = coordinate (path.targetIndex index))
    (inside : ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ maps index time ∧ maps index time ≤ 1)
    (tangentBounds displacementBounds remainderBounds : Fin vertices.length → Rational)
    (tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 → tangents index time ^ 2 ≤ tangentBounds index)
    (displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (maps index x - maps index y) ^ 2 ≤ displacementBounds index * (x - y) ^ 2)
    (remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (maps index x - maps index y - tangents index y * (x - y)) ^ 2 ≤ remainderBounds index * (x - y) ^ 4)
    (reference : RefinementProgram) (referenceCoefficient : Rational → Canonical)
    (referenceAdmitted : reference.Admits referenceCoefficient)
    (chain : ∀ index time, 0 ≤ time → time ≤ 1 →
      coefficient (path.step index) time =
        referenceCoefficient (maps index time) * (⟨tangents index time, 0⟩ : Canonical))
    (firstEndpoint : coordinate start = 0) (lastEndpoint : coordinate path.terminal = 1)
    (stages : ∀ depth, PrimitiveStage reference depth) (whole : reference.Observation)
    (observations : ∀ index : Fin vertices.length, (program (path.step index)).Observation)
    (fold : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) path.positions) :
    NamedEquivalent whole.output.name fold.value.name := by
  let payment := (path.positions.length : Rational) * Algebra.FiniteSum.Rational.Squares.coordinateSum
    (path.positions.map (fun index =>
      4 * (tangentBounds index * reference.errorScale + (program (path.step index)).errorScale)))
  have paid (depth : Nat) : Norm.Basic.normSq ((reference.model depth).integralSample -
      Norm.Sum.Basic.gaussianSum ((path.readSteps program).map fun actual => (actual.model depth).integralSample)) ≤
      quarterRadius payment depth := by
    let actual := stages depth
    have estimate := Admits.reparameterization_path_whole_sample_le path program coefficient admitted coordinate
      maps tangents initial finish inside tangentBounds displacementBounds remainderBounds tangent_le displacement
      remainder reference referenceCoefficient chain firstEndpoint lastEndpoint depth actual.cell actual.cell_original
      (fun time lower upper => actual.paid referenceAdmitted time lower upper) actual.primitive
      actual.primitive_original
    rewrite [path.map_readSteps program (fun actual : RefinementProgram => (actual.model depth).integralSample)]
    exact estimate
  have nonnegative : 0 ≤ payment :=
    ((Norm.Basic.normSq_nonneg _).trans (paid 0)).trans_eq (by
      rewrite [quarterRadius_eq_mul_pow]
      change payment * 1 = payment
      exact Rat.Fraction.Field.mul_one_direct _)
  exact whole_word_output_equivalent_ofObservedFold reference (fun index => program (path.step index)) path.positions
    (path.readSteps program) (path.map_positions program) whole observations fold payment nonnegative paid

/-- A reversed whole path compares its saved output with the negated original source observation.

Every original source and target observation, path occurrence and completed
fold is used directly. The true descending endpoints and finite clock bounds
pay the comparison without constructing a reversed programme.
-/
def reversed_path_output_equivalent_ofObservedFold {Point : Type u} {Step : Point → Point → Type v}
    {Included : Point → Prop} {start : Point} {vertices : List Point}
    (path : Data.List.Path Step Included start vertices)
    (program : ∀ {first last}, Step first last → RefinementProgram)
    (coefficient : ∀ {first last}, Step first last → Rational → Canonical)
    (admitted : ∀ index : Fin vertices.length, (program (path.step index)).Admits (coefficient (path.step index)))
    (coordinate : Point → Rational) (maps tangents : Fin vertices.length → Rational → Rational)
    (initial : ∀ index, maps index 0 = coordinate (path.sourceIndex index))
    (finish : ∀ index, maps index 1 = coordinate (path.targetIndex index))
    (inside : ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ maps index time ∧ maps index time ≤ 1)
    (tangentBounds displacementBounds remainderBounds : Fin vertices.length → Rational)
    (tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 → tangents index time ^ 2 ≤ tangentBounds index)
    (displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (maps index x - maps index y) ^ 2 ≤ displacementBounds index * (x - y) ^ 2)
    (remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (maps index x - maps index y - tangents index y * (x - y)) ^ 2 ≤ remainderBounds index * (x - y) ^ 4)
    (reference : RefinementProgram) (referenceCoefficient : Rational → Canonical)
    (referenceAdmitted : reference.Admits referenceCoefficient)
    (chain : ∀ index time, 0 ≤ time → time ≤ 1 →
      coefficient (path.step index) time =
        referenceCoefficient (maps index time) * (⟨tangents index time, 0⟩ : Canonical))
    (firstEndpoint : coordinate start = 1) (lastEndpoint : coordinate path.terminal = 0)
    (stages : ∀ depth, PrimitiveStage reference depth) (whole : reference.Observation)
    (observations : ∀ index : Fin vertices.length, (program (path.step index)).Observation)
    (fold : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) path.positions) :
    NamedEquivalent (CoherentNamed.neg whole.output).name fold.value.name := by
  let payment := (path.positions.length : Rational) * Algebra.FiniteSum.Rational.Squares.coordinateSum
    (path.positions.map (fun index =>
      4 * (tangentBounds index * reference.errorScale + (program (path.step index)).errorScale)))
  have paid (depth : Nat) : Norm.Basic.normSq ((reference.model depth).integralSample +
      gaussianSum ((path.readSteps program).map fun actual => (actual.model depth).integralSample)) ≤
      quarterRadius payment depth := by
    let actual := stages depth
    have estimate := Admits.reversed_path_whole_sample_le path program coefficient admitted coordinate
      maps tangents initial finish inside tangentBounds displacementBounds remainderBounds tangent_le displacement
      remainder reference referenceCoefficient chain firstEndpoint lastEndpoint depth actual.cell actual.cell_original
      (fun time lower upper => actual.paid referenceAdmitted time lower upper) actual.primitive
      actual.primitive_original
    rewrite [path.map_readSteps program (fun actual : RefinementProgram => (actual.model depth).integralSample)]
    exact estimate
  have nonnegative : 0 ≤ payment :=
    ((Norm.Basic.normSq_nonneg _).trans (paid 0)).trans_eq (by
      rewrite [quarterRadius_eq_mul_pow]
      change payment * 1 = payment
      exact Rat.Fraction.Field.mul_one_direct _)
  let negative := coherentNeg_equivalent_geometricNeg whole.output whole.geometric whole.comparison
  let compared := Comparison.geometricNamed_equivalent_of_samples_close whole.geometric.neg fold.geometric payment
    nonnegative (by
      intro depth
      rewrite [GeometricApproximation.neg_sample, observedFold_sample (fun index => program (path.step index))
        path.positions (path.readSteps program) (path.map_positions program) observations fold depth,
        congrArg (fun actual : GeometricApproximation => actual.sample depth) whole.geometric_original]
      have same (first last : Canonical) : -first - last = -(first + last) := by ring1
      rewrite [same, Norm.Basic.normSq_neg]
      exact paid depth)
  exact negative.trans (compared.trans fold.relation.symm)

end PathWhole

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram
