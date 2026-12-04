module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm
public import Purelib.Approximation.Gaussian.Logarithm.Local.Primitive
public import Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Local.Name
import Purelib.Integration.Program.Comparison
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
public import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
public import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Approximation.Gaussian.Arithmetic.Mul

open Purelib.Data.Rat.Geometric.QuarterRadius

/-!
# Concrete local source for positive dyadic line calibration

The reduced local primitive and its independently generated logarithm-of-two
name retain their original observations and comparison controllers. The same
primitive admits each positive doubled physical interval.
-/

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Approximation.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Program
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Polynomial
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Integration.Path.Primitive
open Purelib.RationalFunctions.Curve.Canonical

public section

namespace Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.LineCalibration

namespace Reference

/-- Retain the original positive-line kernel for the actual squared-radius range one to four. -/
@[expose] def referenceExpression : RationalPolynomial :=
  ⟨Ascending.Rational.Basic.constant 3, Ascending.Rational.Basic.linear 1 3⟩

/-- Genuine original quotient bounds certify this same positive-line source on its whole unit cell. -/
theorem reference_bounds : RefinementProgram.RationalBounds referenceExpression 1 4 9 := by
  refine ⟨by decide, by decide, ?_⟩
  intro time lower upper
  change 1 ≤ 1 + time * (3 + time * 0) ∧ 1 + time * (3 + time * 0) ≤ 4 ∧ (3 + time * 0) ^ 2 ≤ 9
  have reading : 1 + time * (3 + time * 0) = 1 + 3 * time := by ring1
  rewrite [reading]
  refine ⟨(show (1 : Rational) = 1 + 0 by decide).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl 1)
      (Arithmetic.mul_nonneg_direct (by decide) lower)),
    (Arithmetic.add_le_add_direct (Basic.le_refl 1)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct upper (by decide : (0 : Rational) ≤ 3))).trans_eq
        (by decide), ?_⟩
  exact (show (3 + time * 0) ^ 2 = (9 : Rational) by ring1).le

/-- Compute the original finite positive-line source program once for all original source occurrences and stages. -/
@[expose] def reference := RefinementProgram.ofRational referenceExpression 1 4 9 reference_bounds

/-- The same original reciprocal-series program genuinely admits its whole positive-line coefficient. -/
theorem reference_admitted : reference.Admits (fun time => referenceExpression.eval ⟨time, 0⟩) :=
  RefinementProgram.ofRational_admits referenceExpression 1 4 9 reference_bounds

/-- The actual positive-line coefficient reads the same finite normalized kernel. -/
theorem reference_reading (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    referenceExpression.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨3 / (1 + 3 * time), 0⟩ : Canonical) := by
  have nonzero := (reference_bounds.1.trans_le (reference_bounds.2.2 time lower upper).1).ne'
  change referenceExpression.eval (⟨time, 0⟩ : Canonical) = _
  rewrite [referenceExpression.eval_scalar time nonzero]
  change (⟨(3 + time * 0) / (1 + time * (3 + time * 0)), 0⟩ : Canonical) = _
  rewrite [show (3 + time * 0 : Rational) = 3 by ring1,
    show (1 + time * 3 : Rational) = 1 + 3 * time by ring1]
  rfl

/-- A stage retains the actual original reference model, its supplied singleton cell and one genuine dense primitive.

The reference program and stage remain indices. Every original source
occurrence can consume these same data; this cache constructs no original
source model, observation or completed FTC again.
-/
@[expose] def ReferenceStage (stage : Nat) : Type :=
  RefinementProgram.PrimitiveStage reference stage

/-- Materialize the actual positive-line reference model, original bounded cell and finite primitive exactly once. -/
@[expose] def referenceStage (stage : Nat) : ReferenceStage stage :=
  RefinementProgram.PrimitiveStage.prepare reference reference_admitted stage

/-- The shared programme-stage factory preserves the entire previous reference record at every depth. -/
theorem referenceStage_previous (stage : Nat) :
    referenceStage stage =
      (let model := reference.model stage
       let cell := reference_admitted.cellOfModel stage model rfl
       let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox
       ⟨model, rfl, cell, reference_admitted.cellOfModel_original stage model rfl, primitive, rfl⟩) :=
  RefinementProgram.PrimitiveStage.prepare_original reference reference_admitted stage

/-- The actual retained reference cell has the same original program-model provenance. -/
theorem referenceStage_original (stage : Nat) (cache : ReferenceStage stage) :
    (reference.model stage).cells = [cache.cell] :=
  (congrArg PathModel.cells cache.model_original.symm).trans cache.cell_at_model

/-- Original reference admission pays the same retained singleton cell without rebuilding a model. -/
theorem referenceStage_paid (stage : Nat) (cache : ReferenceStage stage)
    (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    Gaussian.Norm.Basic.normSq (cache.cell.displacement *
      Ascending.Gaussian.Evaluation.eval cache.cell.polynomial (Gaussian.Cast.Path.ofCoordinate time) -
        referenceExpression.eval (Gaussian.Cast.Path.ofCoordinate time)) ≤ cache.cell.weightedAllowance := by
  have original := reference_admitted.cellOfModel_paid stage cache.model cache.model_original time lower upper
  rewrite [reference_admitted.cellOfModel_eq stage cache.model cache.model_original cache.cell cache.cell_at_model]
    at original
  exact original

end Reference

namespace DyadicReference

open Purelib.RationalFunctions.Curve.RationalCurve.Logarithm
open Purelib.Approximation
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Local
open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Riemann.Periods

/-- Retain the original logarithm-of-two source's genuine reduced endpoint. -/
@[expose] def reduced : Canonical := coordinate (1 / 3)

/-- The actual reduced endpoint belongs to the original whole local source disk. -/
theorem bound : Data.Gaussian.Norm.Basic.normSq reduced ≤ 1 / 9 := by decide

/-- Retain one original local source stream for every signed dyadic occurrence. -/
@[expose] def source := Logarithm.Local.Primitive.source reduced bound

/-- Construct only the missing original reduced segment from zero to one third. -/
@[expose] def reducedCoordinate := Spatial.Coordinate.build 0 reduced

/-- Retain the original polynomial, formal derivative and spatial pullback family at each requested depth. -/
@[expose] def stages (depth : Nat) := Logarithm.Local.Primitive.Stage.build reducedCoordinate depth

/-- Construct the genuine finite logarithm-of-two primitive program once. -/
@[expose] def program := Logarithm.Local.Primitive.program stages (by decide) bound

/-- Complete its original output once before any repeated dyadic occurrence. -/
@[expose] def head := program.output

/-- Retain the same original programme's completed geometric observation once. -/
@[expose] def geometric := program.geometric

/-- Complete the output-to-geometric controller on those two saved observations once. -/
@[expose] def comparison := Comparison.output_equivalent_geometric_ofObservations program head geometric rfl rfl

/-- Actual polynomial FTC identifies the supplied program's output with the same retained source. -/
@[expose] def primitiveMeaning := Logarithm.Local.Primitive.output_equivalent_source_ofObservations stages bound
  program rfl source rfl head geometric rfl rfl comparison rfl

/-- Exact-input source naming retains the original independently generated dyadic logarithm-of-two stream. -/
@[expose] def sourceMeaning := Local.Name.source_equivalent_ofExact (Named.exact (coordinate 2))
  (Local.Domain.Chart.exact 2 (by decide) (by decide)) 2
  (fun candidate possible => possible) reduced (by decide) bound source rfl

/-- The saved actual primitive output names the original logarithm-of-two correction stream. -/
@[expose] def meaning : Equivalence.NamedEquivalent head.name Dyadic.Name.logTwo :=
  Dyadic.Name.program_output_equivalent_ofObservations reduced (by decide) bound reducedCoordinate stages
    program rfl source rfl head geometric rfl rfl comparison rfl primitiveMeaning rfl sourceMeaning rfl

/-- The shared exact-input naming adopter preserves the entire original local-programme controller. -/
theorem meaning_previous : meaning = primitiveMeaning.trans sourceMeaning :=
  Dyadic.Name.program_output_equivalent_ofObservations_original reduced (by decide) bound reducedCoordinate stages
    program rfl source rfl head geometric rfl rfl comparison rfl primitiveMeaning rfl sourceMeaning rfl

/-- The same retained local programme admits its genuine reduced coefficient on the whole unit cell. -/
theorem admitted : program.Admits (fun time =>
    reduced * (2 / (1 - (Geometry.Rational.Affine.line 0 reduced time) ^ 2))) := by
  apply (Primitive.program_admitted stages (by decide) bound).congr
  intro time _lower _upper
  rewrite [Gaussian.Basic.sub_zero]
  rfl

/-- Every genuine positive dyadic source step consumes the same retained programme and its formal map Jacobian.

The actual map runs from the supplied positive anchor to twice that anchor.
Its coefficient is identified from the original quotient-rule derivative,
so the admission is derived without a target-source or logarithm premise.
-/
theorem scaled_admitted (anchor : Rational) (positive : 0 < anchor) :
    program.Admits (fun time =>
      (Line.Logarithm.parameterMap anchor (1 / 3)).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) /
        (Line.Logarithm.parameterMap anchor (1 / 3)).eval (Gaussian.Cast.Path.ofCoordinate time)) := by
  apply admitted.congr
  intro time lower upper
  exact (Line.Logarithm.parameterMap_logarithmic anchor (1 / 3) positive (by decide) (by decide)
    bound time lower upper).symm

/-- Each actual positive scaled source step covers its own complete doubled physical interval. -/
theorem scaled_parameterization (anchor : Rational) (positive : 0 < anchor) :
    Parameterization (Line.Logarithm.parameterMap anchor (1 / 3)) anchor (2 * anchor) :=
  Line.Logarithm.parameterization anchor (1 / 3) (2 * anchor) positive (by decide) (by decide)
    (Rat.Fraction.Order.Arithmetic.le_of_sub_nonneg_direct (by
      have nonnegative := positive.le
      have same : 2 * anchor - anchor = anchor := by ring1
      rewrite [same]
      exact nonnegative)) (by
      have factor : (2 : Rational) * (1 - 1 / 3) = 1 + 1 / 3 := by decide
      calc
        _ = anchor * (2 * (1 - 1 / 3)) := by ring1
        _ = anchor * (1 + 1 / 3) := congrArg (fun value => anchor * value) factor
        _ = _ := by ring1)

end DyadicReference

open Reference

namespace DyadicTelescope

open Purelib.Data.Vector.Basic

open Purelib.Polynomial
open Purelib.Polynomial.Ascending
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.RationalFunctions.Curve.RationalCurve.Logarithm (Parameterization)

/-- Keep the two genuine original positive physical scales outside all map callbacks. -/
@[expose] def anchors : Data.Vector Rational 2 := .cons 1 (.cons 2 .nil)

/-- Keep the actual ordered dyadic cut points one, two and four. -/
@[expose] def points : Data.Vector Rational 3 := .cons 1 (.cons 2 (.cons 4 .nil))

/-- Each retained adjacent physical endpoint is twice its actual original source. -/
theorem endpointTable : ∀ index : Fin 2,
    points.get index.castSucc = anchors.get index ∧ points.get index.succ = 2 * anchors.get index := by decide

/-- Both original physical scales stay in the genuine shared positive reference interval. -/
theorem anchorBounds : ∀ index : Fin 2, 1 ≤ anchors.get index ∧ 2 * anchors.get index ≤ 4 := by decide

/-- An actual dyadic step is the original bounded row at its certified physical endpoints. -/
abbrev Step (source target : Rational) :=
  { index : Fin 2 // source = points.get index.castSucc ∧ target = points.get index.succ }

/-- The original dependent path retains both positive source occurrences in physical order. -/
@[expose] def path : Data.List.Path Step (fun _ => True) 1 [2, 4] :=
  .cons ⟨⟨0, by decide⟩, rfl, rfl⟩ (.cons ⟨⟨1, by decide⟩, rfl, rfl⟩ (.nil 4 True.intro))

/-- The same physical endpoint normalizes inside the original one-to-four reference. -/
@[expose] def normalPoint (point : Rational) := (1 / 3 : Rational) * (point + -1)

/-- Construct the two genuinely missing original physical inverse-Cayley expressions once. -/
@[expose] def expressions := vectorOfFn (fun index : Fin 2 =>
  Line.Logarithm.parameterMap (anchors.get index) (1 / 3))

/-- The stored map is the actual original positive-scale parameter expression. -/
theorem expressions_original (index : Fin 2) : expressions index =
    Line.Logarithm.parameterMap (anchors.get index) (1 / 3) := vectorOfFn_apply _ index

/-- Cache the original numerator coefficient conversions outside entry readers. -/
@[expose] def numerators := vectorOfFn (fun index : Fin 2 => Rational.Dense.toDense (expressions index).numerator)

/-- Cache the same original denominator coefficient conversions once. -/
@[expose] def denominators := vectorOfFn (fun index : Fin 2 => Rational.Dense.toDense (expressions index).denominator)

/-- Retain each actual numerator's formal derivative table once. -/
@[expose] def numeratorDerivatives := vectorOfFn (fun index : Fin 2 => Dense.Derivative.derivative (numerators index))

/-- Retain each actual denominator's formal derivative table once. -/
@[expose] def denominatorDerivatives :=
  vectorOfFn (fun index : Fin 2 => Dense.Derivative.derivative (denominators index))

/-- Materialize each original four-Horner/two-Taylor cache tuple exactly once. -/
@[expose] def values := DependentVector.ofFn (fun index : Fin 2 => Quotient.Values.ofPolynomials
  (numerators index) (denominators index) (numeratorDerivatives index) (denominatorDerivatives index)
  Primitive.unitInterval)

/-- Read the actual normalized physical map from the original quotient tables. -/
@[expose] def maps (index : Fin 2) (time : Rational) :=
  Quotient.normalize (numerators index) (denominators index) Primitive.unitInterval (-1) (1 / 3) time

/-- Read the same original normalized formal Jacobian from its retained derivative tables. -/
@[expose] def tangents (index : Fin 2) (time : Rational) := Quotient.normalizeTangent
  (numerators index) (denominators index) (numeratorDerivatives index) (denominatorDerivatives index)
  Primitive.unitInterval (1 / 3) time

/-- Actual positive-scale coverage supplies complete physical endpoint and range evidence. -/
theorem coverage (index : Fin 2) : Parameterization (expressions index)
    (anchors.get index) (2 * anchors.get index) := by
  rewrite [expressions_original]
  exact DyadicReference.scaled_parameterization _ ((show (0 : Rational) < 1 by decide).trans_le
    (anchorBounds index).1)

/-- The original expression is genuinely defined throughout its physical unit cell. -/
theorem defined (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (expressions index).Defined (Gaussian.Cast.Path.ofCoordinate time) :=
  (coverage index).defined time lower upper

/-- The retained numerator table is exactly the original dense conversion. -/
theorem numerator_original (index : Fin 2) : numerators index =
    Rational.Dense.toDense (expressions index).numerator := vectorOfFn_apply _ index

/-- The retained denominator table is exactly the original dense conversion. -/
theorem denominator_original (index : Fin 2) : denominators index =
    Rational.Dense.toDense (expressions index).denominator := vectorOfFn_apply _ index

/-- Every actual physical source value stays in the complete original reference interval one to four. -/
theorem range (index : Fin 2) (time : Rational) (inside : Primitive.unitInterval.Contains time) :
    1 ≤ (numerators index).eval time / (denominators index).eval time ∧
      (numerators index).eval time / (denominators index).eval time ≤ 4 := by
  have actual := (coverage index).range time inside.1 inside.2
  have reading := (expressions index).dense_eval (numerators index) (denominators index)
    (numerator_original index) (denominator_original index) time (defined index time inside.1 inside.2)
  rewrite [reading] at actual
  exact ⟨(anchorBounds index).1.trans actual.1, actual.2.trans (anchorBounds index).2⟩

/-- The same original denominator cache reads its genuine affine coefficient table. -/
theorem denominator_reading (index : Fin 2) (time : Rational) :
    (denominators index).eval time = 1 - (1 / 3 : Rational) * time := by
  rewrite [denominator_original, expressions_original, Rational.Dense.eval]
  change (1 : Rational) + time * (-(1 / 3) + time * 0) = _
  ring1

/-- Both actual mapped cells have a true squared denominator floor over the complete physical interval. -/
theorem denominator_floor (index : Fin 2) (time : Rational) (inside : Primitive.unitInterval.Contains time) :
    (1 / 4 : Rational) ≤ (denominators index).eval time ^ 2 := by
  have timeUpper : time ≤ 1 := inside.2
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct timeUpper (by decide : (0 : Rational) ≤ 1 / 3)
  rewrite [Rat.Fraction.Field.mul_one_direct] at scaled
  have positive : (1 / 2 : Rational) ≤ 1 - (1 / 3 : Rational) * time :=
    (show (1 / 2 : Rational) ≤ 1 - 1 / 3 by decide).trans (Arithmetic.sub_le_sub_left_direct scaled 1)
  have squared := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 / 2) positive 2
  rewrite [denominator_reading]
  exact (show (1 / 4 : Rational) = (1 / 2) ^ 2 by decide).trans_le squared

/-- Retain the actual scalar tangent budgets computed from the original four Horner caches once. -/
@[expose] def tangentAmount (index : Fin 2) : Rational := (1 / 3 : Rational) ^ 2 *
  (Primitive.unitInterval.upper - Primitive.unitInterval.lower) ^ 2 * Quotient.tangentBound
    (values.get index).numeratorBounds (values.get index).denominatorBounds
    (values.get index).numeratorDerivativeBounds (values.get index).denominatorDerivativeBounds (1 / 4)

/-- Materialize the same original scalar budget readings once in occurrence order. -/
@[expose] def tangentBounds := vectorOfFn tangentAmount

/-- Retain the true scalar displacement budgets of those same actual quotient maps. -/
@[expose] def displacementAmount (index : Fin 2) : Rational := (1 / 3 : Rational) ^ 2 *
  Quotient.differenceBound (values.get index).numeratorBounds (values.get index).denominatorBounds (1 / 4) *
    (Primitive.unitInterval.upper - Primitive.unitInterval.lower) ^ 2

/-- Materialize the same original scalar budget readings once in occurrence order. -/
@[expose] def displacementBounds := vectorOfFn displacementAmount

/-- Retain the true scalar Taylor remainder budgets from the same two original Taylor caches. -/
@[expose] def remainderAmount (index : Fin 2) : Rational := (1 / 3 : Rational) ^ 2 *
  Quotient.remainderBound (values.get index).numeratorBounds (values.get index).denominatorBounds
    (values.get index).numeratorDerivativeBounds (values.get index).denominatorDerivativeBounds
    (values.get index).numeratorTaylor (values.get index).denominatorTaylor (1 / 4) *
      (Primitive.unitInterval.upper - Primitive.unitInterval.lower) ^ 4

/-- Materialize the same original scalar budget readings once in occurrence order. -/
@[expose] def remainderBounds := vectorOfFn remainderAmount

/-- Actual physical range evidence puts each retained normalized map inside the reference cell. -/
theorem maps_inside (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ maps index time ∧ maps index time ≤ 1 :=
  Quotient.normalize_between (numerators index) (denominators index) Primitive.unitInterval 1 4 (1 / 3)
    (by decide) (by decide) (range index) time lower upper

/-- The genuine retained derivative tables pay the original map tangent without computing another cache. -/
theorem tangent_bound (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    tangents index time ^ 2 ≤ tangentBounds index := by
  have paid := Quotient.normalizeTangent_sq_le (numerators index) (denominators index)
    (numeratorDerivatives index) (denominatorDerivatives index) Primitive.unitInterval
    (vectorOfFn_apply _ index) (vectorOfFn_apply _ index)
    (values.get index).numeratorBounds (values.get index).denominatorBounds
    (values.get index).numeratorDerivativeBounds (values.get index).denominatorDerivativeBounds
    (values.get index).numeratorBounds_original (values.get index).denominatorBounds_original
    (values.get index).numeratorDerivativeBounds_original (values.get index).denominatorDerivativeBounds_original
    (1 / 4) (by decide) (denominator_floor index) (1 / 3) time lower upper
  dsimp only [tangentBounds]
  exact paid.trans_eq (vectorOfFn_apply tangentAmount index).symm

/-- The same genuine quotient floors and original Horner bounds pay each mapped displacement. -/
theorem displacement_bound (index : Fin 2) (x y : Rational)
    (xLower : 0 ≤ x) (xUpper : x ≤ 1) (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
    (maps index x - maps index y) ^ 2 ≤ displacementBounds index * (x - y) ^ 2 := by
  have paid := Quotient.normalize_sub_sq_le (numerators index) (denominators index) Primitive.unitInterval
    (values.get index).numeratorBounds (values.get index).denominatorBounds
    (values.get index).numeratorBounds_original (values.get index).denominatorBounds_original
    (1 / 4) (by decide) (denominator_floor index) (-1) (1 / 3) x y xLower xUpper yLower yUpper
  dsimp only [displacementBounds]
  exact paid.trans_eq (congrArg (fun amount : Rational => amount * (x - y) ^ 2)
    (vectorOfFn_apply displacementAmount index).symm)

/-- The actual two retained Taylor caches pay the same normalized Jacobian remainder. -/
theorem remainder_bound (index : Fin 2) (x y : Rational)
    (xLower : 0 ≤ x) (xUpper : x ≤ 1) (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
    (maps index x - maps index y - tangents index y * (x - y)) ^ 2 ≤
      remainderBounds index * (x - y) ^ 4 := by
  have paid := Quotient.normalize_remainder_sq_le (numerators index) (denominators index)
    (numeratorDerivatives index) (denominatorDerivatives index) Primitive.unitInterval
    (vectorOfFn_apply _ index) (vectorOfFn_apply _ index)
    (values.get index).numeratorBounds (values.get index).denominatorBounds
    (values.get index).numeratorDerivativeBounds (values.get index).denominatorDerivativeBounds
    (values.get index).numeratorBounds_original (values.get index).denominatorBounds_original
    (values.get index).numeratorDerivativeBounds_original (values.get index).denominatorDerivativeBounds_original
    (values.get index).numeratorTaylor (values.get index).denominatorTaylor
    (values.get index).numeratorTaylor_original (values.get index).denominatorTaylor_original
    (1 / 4) (by decide) (denominator_floor index) (-1) (1 / 3) x y xLower xUpper yLower yUpper
  dsimp only [remainderBounds]
  exact paid.trans_eq (congrArg (fun amount : Rational => amount * (x - y) ^ 4)
    (vectorOfFn_apply remainderAmount index).symm)

/-- The actual dense quotient endpoints come from the original complete physical parameter coverage. -/
theorem quotient_endpoints (index : Fin 2) :
    (numerators index).eval 0 / (denominators index).eval 0 = anchors.get index ∧
      (numerators index).eval 1 / (denominators index).eval 1 = 2 * anchors.get index := by
  have first := congrArg Gaussian.Basic.re (coverage index).first
  have last := congrArg Gaussian.Basic.re (coverage index).last
  rewrite [(expressions index).dense_eval (numerators index) (denominators index)
    (numerator_original index) (denominator_original index) 0 (defined index 0 (by decide) (by decide))] at first
  rewrite [(expressions index).dense_eval (numerators index) (denominators index)
    (numerator_original index) (denominator_original index) 1 (defined index 1 (by decide) (by decide))] at last
  exact ⟨first, last⟩

/-- The first actual normalized map endpoint is its retained physical starting cut. -/
theorem maps_first (index : Fin 2) : maps index 0 = normalPoint (points.get index.castSucc) := by
  rewrite [maps, Quotient.normalize_eq]
  change (1 / 3 : Rational) * ((numerators index).eval 0 / (denominators index).eval 0 + -1) = _
  rewrite [(quotient_endpoints index).1, (endpointTable index).1]
  rfl

/-- The last actual normalized map endpoint is its same retained physical finishing cut. -/
theorem maps_last (index : Fin 2) : maps index 1 = normalPoint (points.get index.succ) := by
  rewrite [maps, Quotient.normalize_eq]
  change (1 / 3 : Rational) * ((numerators index).eval 1 / (denominators index).eval 1 + -1) = _
  rewrite [(quotient_endpoints index).2, (endpointTable index).2]
  rfl

/-- Every physical dyadic occurrence reads the same saved original logarithm-of-two program. -/
@[expose] def programs {first last : Rational} (_actual : Step first last) := DyadicReference.program

/-- Each actual dyadic occurrence keeps the formal quotient coefficient of its own retained physical map. -/
@[expose] def coefficients {first last : Rational} (actual : Step first last) (time : Rational) :=
  (expressions actual.val).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) /
    (expressions actual.val).eval (Gaussian.Cast.Path.ofCoordinate time)

/-- The original retained logarithm-of-two program genuinely admits each physical scaled source. -/
theorem admitted {first last : Rational} (actual : Step first last) :
    (programs actual).Admits (coefficients actual) := by
  have original := DyadicReference.scaled_admitted (anchors.get actual.val)
    ((show (0 : Rational) < 1 by decide).trans_le (anchorBounds actual.val).1)
  apply original.congr
  intro time _ _
  rewrite [coefficients, expressions_original]
  rfl

/-- The original physical unit interval has its same scalar parameter value. -/
theorem unitPoint (time : Rational) : Primitive.unitInterval.lower +
    (Primitive.unitInterval.upper - Primitive.unitInterval.lower) * time = time := by
  change (0 : Rational) + (1 - 0) * time = time
  ring1

/-- The genuine formal quotient rule derives each same-reference coefficient chain. -/
theorem chain {first last : Rational} (actual : Step first last) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : coefficients actual time =
      referenceExpression.eval (Gaussian.Cast.Path.ofCoordinate (maps actual.val time)) *
        (⟨tangents actual.val time, 0⟩ : Canonical) := by
  let index := actual.val
  have nonzero : (expressions index).eval (Gaussian.Cast.Path.ofCoordinate time) ≠ 0 := by
    rewrite [(expressions index).dense_eval (numerators index) (denominators index)
      (numerator_original index) (denominator_original index) time (defined index time lower upper)]
    intro zero
    exact ((show (0 : Rational) < 1 by decide).trans_le (range index time ⟨lower, upper⟩).1).ne'
      (congrArg Gaussian.Basic.re zero)
  have domain := defined index time lower upper
  have normalized := (expressions index).dense_normalize_logarithmic
    (numerators index) (denominators index) (numerator_original index) (denominator_original index)
    (numeratorDerivatives index) (denominatorDerivatives index) (vectorOfFn_apply _ index)
    (vectorOfFn_apply _ index) Primitive.unitInterval 1 4 (1 / 3) time (by decide) (by decide)
    (by rewrite [unitPoint]; exact domain) (by rewrite [unitPoint]; exact nonzero)
  rewrite [unitPoint] at normalized
  change (1 : Canonical) * coefficients actual time =
    coordinate (3 / (1 + 3 * maps index time)) * coordinate (tangents index time) at normalized
  rewrite [Gaussian.Basic.one_mul] at normalized
  have inside := maps_inside index time lower upper
  rewrite [reference_reading _ inside.1 inside.2]
  exact normalized

/-- Both genuine physical source occurrences telescope the same retained positive reference primitive. -/
theorem whole_sample_le (stage : Nat) (cache : ReferenceStage stage) :
    Gaussian.Norm.Basic.normSq
      ((reference.model stage).integralSample -
        Gaussian.Norm.Sum.Basic.gaussianSum
          (path.readSteps (fun actual => ((programs actual).model stage).integralSample))) ≤
      quarterRadius
        ((path.positions.length : Rational) * Algebra.FiniteSum.Rational.Squares.coordinateSum
          (path.positions.map (fun index => 4 * (tangentBounds (path.step index).val * reference.errorScale +
            (programs (path.step index)).errorScale)))) stage := by
  have original := RefinementProgram.Admits.reparameterization_path_whole_sample_le path programs coefficients
    (fun index => admitted (path.step index)) normalPoint
    (fun index => maps (path.step index).val) (fun index => tangents (path.step index).val)
    (fun index => (maps_first (path.step index).val).trans
      (congrArg normalPoint (path.step index).property.1.symm))
    (fun index => (maps_last (path.step index).val).trans
      (congrArg normalPoint (path.step index).property.2.symm))
    (fun index => maps_inside (path.step index).val)
    (fun index => tangentBounds (path.step index).val)
    (fun index => displacementBounds (path.step index).val)
    (fun index => remainderBounds (path.step index).val)
    (fun index => tangent_bound (path.step index).val)
    (fun index => displacement_bound (path.step index).val)
    (fun index => remainder_bound (path.step index).val)
    reference (fun time => referenceExpression.eval (Gaussian.Cast.Path.ofCoordinate time))
    (fun index => chain (path.step index)) (by decide) (by decide) stage cache.cell
    (referenceStage_original stage cache) (referenceStage_paid stage cache) cache.primitive cache.primitive_original
  exact original

open Purelib.Riemann.Periods
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Coherent.Additive

/-- Complete the genuinely missing whole observation of the already-retained original one-to-four reference. -/
@[expose] def wholeOutput := reference.output

/-- Retain its same original whole geometric source observation once. -/
@[expose] def wholeGeometric := reference.geometric

/-- Retain the completed whole-reference output/geometric controller once. -/
@[expose] def wholeComparison := Comparison.output_equivalent_geometric_ofObservations
  reference wholeOutput wholeGeometric rfl rfl

/-- The true empty tail of the two-entry source fold has its original terminating zero output. -/
@[expose] def emptyOutput := CoherentNamed.Coherence.exact 0

/-- The same empty tail has its original exact geometric fold. -/
@[expose] def emptyGeometric := GeometricApproximation.exact 0

/-- Keep the original second log-two occurrence and actual empty tail as one retained output fold. -/
@[expose] def tailOutput := CoherentNamed.add DyadicReference.head emptyOutput

/-- The same original second occurrence shares its already-completed geometric observation. -/
@[expose] def tailGeometric := DyadicReference.geometric.add emptyGeometric

/-- Complete the actual two-occurrence output fold using the same saved head twice. -/
@[expose] def targetOutput := CoherentNamed.add DyadicReference.head tailOutput

/-- Complete its geometric fold from the same saved original geometric observation twice. -/
@[expose] def targetGeometric := DyadicReference.geometric.add tailGeometric

/-- The saved tail controller consumes the same original head and geometric comparison. -/
@[expose] def tailComparison := Coherent.Comparison.coherentAdd_equivalent_geometricAdd
  DyadicReference.head emptyOutput DyadicReference.geometric emptyGeometric DyadicReference.comparison
  (Coherent.Comparison.geometricExact_equivalent_exact 0).symm

/-- The saved whole target controller shares the completed original head and tail controllers. -/
@[expose] def targetComparison := Coherent.Comparison.coherentAdd_equivalent_geometricAdd
  DyadicReference.head tailOutput DyadicReference.geometric tailGeometric DyadicReference.comparison tailComparison

/-- Both geometric occurrences belong to precisely the same retained original source word. -/
theorem targetGeometric_original : targetGeometric = RefinementProgram.geometricSum
    (path.readSteps programs) := rfl

/-- Compute the actual finite payment once from the saved map budgets and original programme allowances. -/
@[expose] def payment : Rational :=
  let positions := path.positions
  let commonScale := reference.errorScale
  let stepScale := DyadicReference.program.errorScale
  (positions.length : Rational) * Algebra.FiniteSum.Rational.Squares.coordinateSum
    (positions.map (fun index => 4 * (tangentBounds (path.step index).val * commonScale + stepScale)))

/-- The same original finite map and program bounds give the computed payment its true nonnegativity. -/
theorem payment_nonnegative : 0 ≤ payment := by
  dsimp only [payment]
  apply Arithmetic.mul_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
  apply Algebra.FiniteSum.Rational.Squares.coordinateSum_map_nonnegative
  intro index _
  have tangentNonnegative := (Arithmetic.sq_nonneg_direct _).trans
    (tangent_bound (path.step index).val 0 (by decide) (by decide))
  exact Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct tangentNonnegative reference.errorScale_nonneg)
      DyadicReference.program.errorScale_nonneg)

/-- The same saved whole geometric folds have the genuine finite source-telescope discrepancy. -/
theorem whole_samples (stage : Nat) : Gaussian.Norm.Basic.normSq
    (wholeGeometric.sample stage - targetGeometric.sample stage) ≤ quarterRadius payment stage := by
  have actual := whole_sample_le stage (referenceStage stage)
  have targetSamples := (congrArg (fun geometric : GeometricApproximation => geometric.sample stage)
    targetGeometric_original).trans ((RefinementProgram.geometricSum_sample_eq_gaussianSum
      (path.readSteps programs) stage).trans (congrArg Gaussian.Norm.Sum.Basic.gaussianSum
        (path.map_readSteps programs (fun program => (program.model stage).integralSample))))
  change Gaussian.Norm.Basic.normSq ((reference.model stage).integralSample - targetGeometric.sample stage) ≤ _
  rewrite [targetSamples]
  exact actual

/-- The original whole one-to-four source output has the two genuine retained log-two occurrences.

The actual finite primitive telescope pays the comparison. Both original
whole observations and all three completed source controllers remain the
saved caches; no output, geometric observer or primitive is rebuilt.
-/
@[expose] def outputMeaning := wholeComparison.trans
  ((Comparison.geometricNamed_equivalent_of_samples_close wholeGeometric targetGeometric
    payment payment_nonnegative whole_samples).trans targetComparison.symm)

/-- Keep the original dyadic log-two stream with its own actual coherence witness. -/
@[expose] def namedLogTwo : CoherentNamed :=
  ⟨Logarithm.Real.Progressive.Dyadic.Name.logTwo, Logarithm.Real.Progressive.Dyadic.Coherent.logTwoCoherent⟩

/-- Both genuine observed occurrences name the same original independently generated logarithm of two. -/
@[expose] def repeatedMeaning : Equivalence.NamedEquivalent targetOutput.name
    (Multiple.natMultiple 2 namedLogTwo).name :=
  Multiple.natMultiple_respects DyadicReference.head namedLogTwo DyadicReference.meaning 2

/-- The genuine whole physical reference names the two retained logarithm-of-two source increments. -/
@[expose] def wholeMeaning := outputMeaning.trans repeatedMeaning

end DyadicTelescope

namespace DyadicIntervals

open Purelib.Data.Rat.Dyadic

/-- Construct a genuine positive-radius source for every finite forward dyadic endpoint, including exponent zero. -/
@[expose] def forward (exponent : Nat) :=
  Line.Logarithm.intervalSource 1 (Basic.power exponent) (by decide) (Basic.power_pos exponent)

/-- Construct its genuine opposite physical source without assuming a negative copy of the forward program. -/
@[expose] def backward (exponent : Nat) :=
  Line.Logarithm.intervalSource (Basic.power exponent) 1 (Basic.power_pos exponent) (by decide)

/-- Each independently constructed forward program admits its actual signed radius coefficient. -/
theorem forward_admitted (exponent : Nat) : (forward exponent).program.Admits
    (fun time => coordinate ((Basic.power exponent - 1) / (1 + (Basic.power exponent - 1) * time))) :=
  Line.Logarithm.intervalSource_admitted 1 (Basic.power exponent) (by decide) (Basic.power_pos exponent)

/-- Each independently constructed backward program admits its genuine opposite physical coefficient. -/
theorem backward_admitted (exponent : Nat) : (backward exponent).program.Admits
    (fun time => coordinate ((1 - Basic.power exponent) /
      (Basic.power exponent + (1 - Basic.power exponent) * time))) :=
  Line.Logarithm.intervalSource_admitted (Basic.power exponent) 1 (Basic.power_pos exponent) (by decide)

/-- Every actual finite positive-power source telescopes the same retained unit doubling program.

The generic theorem derives admissions and all affine physical map bounds
from these original RationalSource construction caches. Its zero-count
branch is the genuine stationary source, not an assumed zero program.
-/
theorem source_samples (count stage : Nat) :
    Gaussian.Norm.Basic.normSq (((forward count).program.model stage).integralSample -
      Gaussian.Norm.Sum.Basic.gaussianSum ((Basic.path 1 (by decide) count).readSteps
        (fun _actual => ((forward 1).program.model stage).integralSample))) ≤
      quarterRadius
        (Line.Logarithm.dyadicBudget count (forward count).program (forward 1).program) stage :=
  Line.Logarithm.dyadic_sample_le count (forward count) (forward 1) stage

/-- The genuine stationary source has zero allowance by its original rational constructor and numerator table. -/
theorem stationary_errorScale : (forward 0).program.errorScale = 0 := by
  have original := Line.Logarithm.intervalSource_original 1 (Basic.power 0) (by decide) (Basic.power_pos 0)
  have scale := RefinementProgram.ofRational_errorScale (Line.Logarithm.intervalCoefficient 1 (Basic.power 0))
    (min 1 (Basic.power 0)) (max 1 (Basic.power 0)) ((Basic.power 0 - 1) ^ 2)
      (Line.Logarithm.interval_bounds 1 (Basic.power 0) (by decide) (Basic.power_pos 0))
  have same := (congrArg RefinementProgram.errorScale original).trans scale
  exact same.trans (by change 4 * ((1 - 1) ^ 2 * ((min 1 1)⁻¹) ^ 2) = (0 : Rational); ring1)

/-- The actual exponent-zero source samples are zero by genuine finite source FTC and the computed zero allowance. -/
theorem stationary_sample (stage : Nat) : ((forward 0).program.model stage).integralSample = 0 := by
  have estimate := source_samples 0 stage
  have length := Basic.path_readSteps_length 1 (by decide) 0
    (fun _actual => ((forward 1).program.model stage).integralSample)
  have empty := List.eq_nil_of_length_eq_zero length
  rewrite [empty, Line.Logarithm.dyadicBudget_zero] at estimate
  change Gaussian.Norm.Basic.normSq (((forward 0).program.model stage).integralSample - 0) ≤
    quarterRadius (4 * (forward 0).program.errorScale) stage at estimate
  rewrite [Gaussian.Basic.sub_zero, stationary_errorScale,
    quarterRadius_eq_mul_pow,
    Rat.Fraction.Field.mul_zero_direct, Rat.Fraction.Field.zero_mul_direct] at estimate
  exact Gaussian.Norm.Basic.normSq_eq_zero.mp
    (Rat.Fraction.Order.Basic.le_antisymm _ _ estimate (Gaussian.Norm.Basic.normSq_nonneg _))

end DyadicIntervals

namespace DyadicIntervals.UnitCalibration

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Data.Rat.Fraction.Order

/-- Retain the actual existing rational source for one positive doubling. -/
@[expose] def source := forward 1

/-- Read the same retained rational source programme once. -/
@[expose] def program := source.program

/-- Complete only the genuinely missing unit-source output. -/
@[expose] def head := program.output

/-- Retain the same unit programme's genuinely missing geometric observation. -/
@[expose] def geometric := program.geometric

/-- Complete its original output-to-geometric controller once. -/
@[expose] def comparison := Comparison.output_equivalent_geometric_ofObservations program head geometric rfl rfl

/-- The actual rational unit source admits its genuine normalized positive coefficient. -/
theorem admitted : program.Admits (fun time => coordinate (1 / (1 + time))) := by
  apply (forward_admitted 1).congr
  intro time _ _
  change coordinate ((2 - 1) / (1 + (2 - 1) * time)) = coordinate (1 / (1 + time))
  rewrite [show (2 - 1 : Rational) = 1 by decide, Rat.Fraction.Field.one_mul]
  rfl

/-- Retain the first original physical dyadic occurrence and all its existing map caches. -/
@[expose] def occurrence := DyadicTelescope.path.step ⟨0, by decide⟩

/-- The original inverse-Cayley map begins at the actual reference parameter zero. -/
theorem initial : DyadicTelescope.maps 0 0 = 0 :=
  (DyadicTelescope.maps_first 0).trans (by decide)

/-- The same original map finishes at the actual reference parameter one third. -/
theorem terminal : DyadicTelescope.maps 0 1 = 1 / 3 :=
  (DyadicTelescope.maps_last 0).trans (by decide)

/-- The original tangent payment is nonnegative by its retained squared bound. -/
theorem tangentNonnegative : 0 ≤ DyadicTelescope.tangentBounds 0 :=
  (Arithmetic.sq_nonneg_direct _).trans (DyadicTelescope.tangent_bound 0 0 (by decide) (by decide))

/-- The original Taylor payment is nonnegative by its retained distinct-endpoint bound. -/
theorem remainderNonnegative : 0 ≤ DyadicTelescope.remainderBounds 0 := by
  have paid := DyadicTelescope.remainder_bound 0 1 0 (by decide) (by decide) (by decide) (by decide)
  rewrite [show (1 - 0 : Rational) ^ 4 = 1 by decide, Rat.Fraction.Field.mul_one_direct] at paid
  exact (Arithmetic.sq_nonneg_direct _).trans paid

/-- The genuine affine subinterval of the original positive reference has the unit source coefficient.

Its physical endpoints are one and two inside the retained one-to-four
reference. The original coefficient and the actual factor one third derive
this identity without replacing any source, programme or formal map table.
-/
theorem intervalChain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    coordinate (1 / (1 + time)) =
      referenceExpression.eval (Gaussian.Cast.Path.ofCoordinate (0 + (1 / 3 - 0) * time)) *
        (⟨1 / 3 - 0, 0⟩ : Canonical) := by
  have smallLower : (0 : Rational) ≤ (1 / 3) * time := Arithmetic.mul_nonneg_direct (by decide) lower
  have smallUpper : (1 / 3 : Rational) * time ≤ 1 :=
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct upper (by decide : (0 : Rational) ≤ 1 / 3)).trans_eq
      (Rat.Fraction.Field.mul_one_direct (1 / 3))).trans (by decide)
  rewrite [show (0 : Rational) + (1 / 3 - 0) * time = (1 / 3) * time by ring1,
    show (1 / 3 - 0 : Rational) = 1 / 3 by decide, reference_reading _ smallLower smallUpper,
    show (3 : Rational) * ((1 / 3) * time) = time by
      calc
        _ = (3 * (1 / 3)) * time := by ring1
        _ = 1 * time := congrArg (fun value : Rational => value * time) (by decide : 3 * (1 / 3) = (1 : Rational))
        _ = time := Rat.Fraction.Field.one_mul time]
  apply Gaussian.Basic.ext
  · change (1 / (1 + time) : Rational) = (3 / (1 + time)) * (1 / 3) - 0 * 0
    change (1 * (1 + time)⁻¹ : Rational) = (3 * (1 + time)⁻¹) * (1 / 3) - 0 * 0
    calc
      _ = (1 + time)⁻¹ := Rat.Fraction.Field.one_mul _
      _ = (3 * (1 / 3)) * (1 + time)⁻¹ :=
        ((congrArg (fun value : Rational => value * (1 + time)⁻¹)
          (by decide : (3 : Rational) * (1 / 3) = 1)).trans (Rat.Fraction.Field.one_mul _)).symm
      _ = _ := by ring1
  · change (0 : Rational) = (3 / (1 + time)) * 0 + 0 * (1 / 3)
    ring1

/-- The saved original log-two programme keeps its actual formal nonlinear coefficient chain. -/
theorem mappedChain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    DyadicTelescope.coefficients occurrence time =
      referenceExpression.eval (Gaussian.Cast.Path.ofCoordinate (DyadicTelescope.maps 0 time)) *
        (⟨DyadicTelescope.tangents 0 time, 0⟩ : Canonical) :=
  DyadicTelescope.chain occurrence time lower upper

/-- Retain the true finite payment from the two actual programmes and original map bounds once. -/
@[expose] def payment : Rational := 8 * ((DyadicTelescope.tangentBounds 0 + (1 / 3 - 0) ^ 2) *
  reference.errorScale + program.errorScale + DyadicReference.program.errorScale)

/-- The actual programme allowances and map bounds pay a nonnegative comparison budget. -/
theorem payment_nonnegative : 0 ≤ payment :=
  Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct
          (Arithmetic.add_le_add_direct tangentNonnegative (Arithmetic.sq_nonneg_direct _))
            reference.errorScale_nonneg) program.errorScale_nonneg) DyadicReference.program.errorScale_nonneg)

/-- The actual two original programme model samples satisfy the retained same-reference payment. -/
@[expose] def SampleEstimate (stage : Nat) : Prop := Gaussian.Norm.Basic.normSq
  ((program.model stage).integralSample - (DyadicReference.program.model stage).integralSample) ≤
    quarterRadius payment stage

/-- The saved unit geometric stream reads its same original programme sample. -/
theorem geometric_sample_original (stage : Nat) : geometric.sample stage =
    (program.model stage).integralSample := rfl

/-- The saved original logarithm-of-two stream reads its same programme sample. -/
theorem reference_sample_original (stage : Nat) : DyadicReference.geometric.sample stage =
    (DyadicReference.program.model stage).integralSample := rfl

/-- Keep the single original first occurrence as its genuine retained path prefix. -/
@[expose] def shortPath : Data.List.Path DyadicTelescope.Step (fun _ => True) 1 [2] :=
  .cons occurrence (.nil 2 True.intro)

/-- The original prefix has its exact terminal point two. -/
theorem shortPath_terminal : shortPath.terminal = (2 : Rational) := rfl

/-- The singleton occurrence preserves its original starting point. -/
theorem shortPath_source : shortPath.sourceIndex 0 = (1 : Rational) := rfl

/-- The singleton occurrence preserves its original finishing point. -/
theorem shortPath_target : shortPath.targetIndex 0 = (2 : Rational) := rfl

/-- The original prefix has one bounded occurrence. -/
theorem shortPath_positions : shortPath.positions = [0] := by
  rewrite [Data.List.Path.positions_eq]
  rfl

/-- The singleton prefix reads the same original saved logarithm-of-two model sample. -/
theorem shortPath_samples (stage : Nat) :
    shortPath.readSteps (fun _actual => (DyadicReference.program.model stage).integralSample) =
      [(DyadicReference.program.model stage).integralSample] := rfl

/-- The actual first physical point normalizes to zero. -/
theorem firstPoint : DyadicTelescope.normalPoint (1 : Rational) = 0 := by decide

/-- The actual last physical point normalizes to one third. -/
theorem lastPoint : DyadicTelescope.normalPoint shortPath.terminal = 1 / 3 := by
  rewrite [shortPath_terminal]
  decide

section

attribute [local irreducible] program reference referenceExpression DyadicReference.program shortPath

/-- The same saved reference-cell primitive derives the genuine partial path sample estimate. -/
theorem samples_ofStage (stage : Nat) (cache : ReferenceStage stage) : SampleEstimate stage := by
  dsimp only [SampleEstimate]
  exact RefinementProgram.Admits.interval_reparameterization_cell_sample_le
    (source := reference) (interval := program) (target := DyadicReference.program)
    (first := fun time => referenceExpression.eval (Gaussian.Cast.Path.ofCoordinate time))
    (second := fun time => coordinate (1 / (1 + time)))
    (third := DyadicTelescope.coefficients occurrence) admitted
    (DyadicTelescope.admitted occurrence) (DyadicTelescope.maps 0) (DyadicTelescope.tangents 0)
    0 (1 / 3) initial terminal (DyadicTelescope.maps_inside 0)
    (DyadicTelescope.tangentBounds 0) (DyadicTelescope.displacementBounds 0) (DyadicTelescope.remainderBounds 0)
    tangentNonnegative remainderNonnegative (DyadicTelescope.tangent_bound 0)
    (DyadicTelescope.displacement_bound 0) (DyadicTelescope.remainder_bound 0) intervalChain mappedChain
    stage cache.cell (referenceStage_original stage cache) (referenceStage_paid stage cache)
    cache.primitive cache.primitive_original

end

/-- The same original saved primitive stage supplies the actual unit and log-two sample comparison. -/
theorem samples (stage : Nat) : Gaussian.Norm.Basic.normSq
    (geometric.sample stage - DyadicReference.geometric.sample stage) ≤ quarterRadius payment stage := by
  rewrite [geometric_sample_original stage, reference_sample_original stage]
  exact samples_ofStage stage (referenceStage stage)

/-- Calibrate the supplied actual unit-source head to the original saved log-two head.

Both programme owners, heads and geometric observations remain unchanged.
The original interval primitive estimate supplies the sample comparison;
the already completed log-two controller is adopted directly.
-/
@[expose] def outputMeaning : Equivalence.NamedEquivalent head.name DyadicReference.head.name :=
  RefinementProgram.PrimitiveStage.interval_output_equivalent_ofObservations
    (source := reference)
    (interval := program)
    (target := DyadicReference.program)
    (first := fun time => referenceExpression.eval (Gaussian.Cast.Path.ofCoordinate time))
    (second := fun time => coordinate (1 / (1 + time)))
    (third := DyadicTelescope.coefficients occurrence)
    (sourceAdmitted := reference_admitted)
    (intervalAdmitted := admitted)
    (targetAdmitted := DyadicTelescope.admitted occurrence)
    (map := DyadicTelescope.maps 0)
    (tangent := DyadicTelescope.tangents 0)
    (initial := 0)
    (terminal := 1 / 3)
    (initial_eq := initial)
    (terminal_eq := terminal)
    (inside := DyadicTelescope.maps_inside 0)
    (tangentBound := DyadicTelescope.tangentBounds 0)
    (displacementBound := DyadicTelescope.displacementBounds 0)
    (remainderBound := DyadicTelescope.remainderBounds 0)
    (tangentNonnegative := tangentNonnegative)
    (remainderNonnegative := remainderNonnegative)
    (tangent_le := DyadicTelescope.tangent_bound 0)
    (displacement := DyadicTelescope.displacement_bound 0)
    (remainder := DyadicTelescope.remainder_bound 0)
    (intervalChain := intervalChain)
    (mappedChain := mappedChain)
    (stages := referenceStage)
    (payment := payment)
    (paymentOriginal := rfl)
    (intervalOutput := head)
    (targetOutput := DyadicReference.head)
    (intervalGeometric := geometric)
    (targetGeometric := DyadicReference.geometric)
    (intervalOutputOriginal := rfl)
    (targetOutputOriginal := rfl)
    (intervalGeometricOriginal := rfl)
    (targetGeometricOriginal := rfl)
    (intervalComparison := comparison)
    (_intervalComparisonOriginal := rfl)
    (targetComparison := DyadicReference.comparison)
    (_targetComparisonOriginal := rfl)

/-- The intrinsic supplied-stage comparison preserves the whole previous unit-calibration controller. -/
theorem outputMeaning_previous : outputMeaning = comparison.trans
    ((Comparison.geometricNamed_equivalent_of_samples_close geometric DyadicReference.geometric
      payment payment_nonnegative samples).trans DyadicReference.comparison.symm) :=
  RefinementProgram.PrimitiveStage.interval_output_equivalent_ofObservations_original
    (source := reference)
    (interval := program)
    (target := DyadicReference.program)
    (first := fun time => referenceExpression.eval (Gaussian.Cast.Path.ofCoordinate time))
    (second := fun time => coordinate (1 / (1 + time)))
    (third := DyadicTelescope.coefficients occurrence)
    (sourceAdmitted := reference_admitted)
    (intervalAdmitted := admitted)
    (targetAdmitted := DyadicTelescope.admitted occurrence)
    (map := DyadicTelescope.maps 0)
    (tangent := DyadicTelescope.tangents 0)
    (initial := 0)
    (terminal := 1 / 3)
    (initial_eq := initial)
    (terminal_eq := terminal)
    (inside := DyadicTelescope.maps_inside 0)
    (tangentBound := DyadicTelescope.tangentBounds 0)
    (displacementBound := DyadicTelescope.displacementBounds 0)
    (remainderBound := DyadicTelescope.remainderBounds 0)
    (tangentNonnegative := tangentNonnegative)
    (remainderNonnegative := remainderNonnegative)
    (tangent_le := DyadicTelescope.tangent_bound 0)
    (displacement := DyadicTelescope.displacement_bound 0)
    (remainder := DyadicTelescope.remainder_bound 0)
    (intervalChain := intervalChain)
    (mappedChain := mappedChain)
    (stages := referenceStage)
    (payment := payment)
    (paymentOriginal := rfl)
    (intervalOutput := head)
    (targetOutput := DyadicReference.head)
    (intervalGeometric := geometric)
    (targetGeometric := DyadicReference.geometric)
    (intervalOutputOriginal := rfl)
    (targetOutputOriginal := rfl)
    (intervalGeometricOriginal := rfl)
    (targetGeometricOriginal := rfl)
    (intervalComparison := comparison)
    (_intervalComparisonOriginal := rfl)
    (targetComparison := DyadicReference.comparison)
    (_targetComparisonOriginal := rfl)
    (nonnegative := payment_nonnegative) (samples := samples)

/-- The original formal quotient coefficient is the same retained primitive differential.

The actual stored parameter-map expression and its quotient-rule identity
give this whole-cell coefficient equality. It is independent of endpoint
agreement and does not infer any derivative from pointwise path equality.
-/
theorem coefficientOriginal (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (DyadicReference.reduced - 0) *
      (2 / (1 - (Affine.line 0 (DyadicReference.reduced - 0) time) ^ 2)) =
        DyadicTelescope.coefficients occurrence time := by
  have formal := (Line.Logarithm.parameterMap_logarithmic (DyadicTelescope.anchors.get occurrence.val) (1 / 3)
    ((show (0 : Rational) < 1 by decide).trans_le (DyadicTelescope.anchorBounds occurrence.val).1)
    (by decide) (by decide) DyadicReference.bound time lower upper).symm
  rewrite [Gaussian.Basic.sub_zero]
  exact formal.trans (by
    dsimp only [DyadicTelescope.coefficients]
    rewrite [DyadicTelescope.expressions_original]
    rfl)

/-- Retain the genuine completed unit calibration with both exact original factory equations.

The original reference stages, admissions, maps/C1 bounds, payment,
programme heads, geometries and controllers are correctness indices.
Only their already existing two-controller composition is computed once.
-/
@[expose] def calibration := Dyadic.Name.Calibration.prepare
    (reference := reference)
    (unit := program)
    (localProgram := DyadicReference.program)
    (first := fun time => referenceExpression.eval (Gaussian.Cast.Path.ofCoordinate time))
    (second := fun time => coordinate (1 / (1 + time)))
    (third := DyadicTelescope.coefficients occurrence)
    (referenceAdmitted := reference_admitted)
    (unitAdmitted := admitted)
    (reduced := DyadicReference.reduced)
    (reducedOriginal := by decide)
    (bound := DyadicReference.bound)
    (sourceCoordinate := DyadicReference.reducedCoordinate)
    (localStages := DyadicReference.stages)
    (localProgramOriginal := rfl)
    (thirdOriginal := coefficientOriginal)
    (referenceStages := referenceStage)
    (map := DyadicTelescope.maps 0)
    (tangent := DyadicTelescope.tangents 0)
    (initial := 0)
    (terminal := 1 / 3)
    (initial_eq := initial)
    (terminal_eq := terminal)
    (inside := DyadicTelescope.maps_inside 0)
    (tangentBound := DyadicTelescope.tangentBounds 0)
    (displacementBound := DyadicTelescope.displacementBounds 0)
    (remainderBound := DyadicTelescope.remainderBounds 0)
    (tangentNonnegative := tangentNonnegative)
    (remainderNonnegative := remainderNonnegative)
    (tangent_le := DyadicTelescope.tangent_bound 0)
    (displacement := DyadicTelescope.displacement_bound 0)
    (remainder := DyadicTelescope.remainder_bound 0)
    (intervalChain := intervalChain)
    (mappedChain := mappedChain)
    (payment := payment)
    (paymentOriginal := rfl)
    (unitHead := head)
    (localHead := DyadicReference.head)
    (unitGeometric := geometric)
    (localGeometric := DyadicReference.geometric)
    (unitHeadOriginal := rfl)
    (localHeadOriginal := rfl)
    (unitGeometricOriginal := rfl)
    (localGeometricOriginal := rfl)
    (unitCompared := comparison)
    (unitComparedOriginal := rfl)
    (localCompared := DyadicReference.comparison)
    (localComparedOriginal := rfl)
    (localSource := DyadicReference.source)
    (localSourceOriginal := rfl)
    (primitiveMeaning := DyadicReference.primitiveMeaning)
    (primitiveMeaningOriginal := rfl)
    (sourceMeaning := DyadicReference.sourceMeaning)
    (sourceMeaningOriginal := rfl)
    (unitMeaning := outputMeaning)
    (unitOriginal := rfl)
    (localMeaning := DyadicReference.meaning)
    (localOriginal := rfl)

/-- The same actual rational unit-doubling output names the original dyadic logarithm-of-two stream. -/
@[expose] def meaning := Dyadic.Name.Calibration.meaning
    (reference := reference)
    (unit := program)
    (localProgram := DyadicReference.program)
    (first := fun time => referenceExpression.eval (Gaussian.Cast.Path.ofCoordinate time))
    (second := fun time => coordinate (1 / (1 + time)))
    (third := DyadicTelescope.coefficients occurrence)
    (referenceAdmitted := reference_admitted)
    (unitAdmitted := admitted)
    (reduced := DyadicReference.reduced)
    (reducedOriginal := by decide)
    (bound := DyadicReference.bound)
    (sourceCoordinate := DyadicReference.reducedCoordinate)
    (localStages := DyadicReference.stages)
    (localProgramOriginal := rfl)
    (thirdOriginal := coefficientOriginal)
    (referenceStages := referenceStage)
    (map := DyadicTelescope.maps 0)
    (tangent := DyadicTelescope.tangents 0)
    (initial := 0)
    (terminal := 1 / 3)
    (initial_eq := initial)
    (terminal_eq := terminal)
    (inside := DyadicTelescope.maps_inside 0)
    (tangentBound := DyadicTelescope.tangentBounds 0)
    (displacementBound := DyadicTelescope.displacementBounds 0)
    (remainderBound := DyadicTelescope.remainderBounds 0)
    (tangentNonnegative := tangentNonnegative)
    (remainderNonnegative := remainderNonnegative)
    (tangent_le := DyadicTelescope.tangent_bound 0)
    (displacement := DyadicTelescope.displacement_bound 0)
    (remainder := DyadicTelescope.remainder_bound 0)
    (intervalChain := intervalChain)
    (mappedChain := mappedChain)
    (payment := payment)
    (paymentOriginal := rfl)
    (unitHead := head)
    (localHead := DyadicReference.head)
    (unitGeometric := geometric)
    (localGeometric := DyadicReference.geometric)
    (unitHeadOriginal := rfl)
    (localHeadOriginal := rfl)
    (unitGeometricOriginal := rfl)
    (localGeometricOriginal := rfl)
    (unitCompared := comparison)
    (unitComparedOriginal := rfl)
    (localCompared := DyadicReference.comparison)
    (localComparedOriginal := rfl)
    (localSource := DyadicReference.source)
    (localSourceOriginal := rfl)
    (primitiveMeaning := DyadicReference.primitiveMeaning)
    (primitiveMeaningOriginal := rfl)
    (sourceMeaning := DyadicReference.sourceMeaning)
    (sourceMeaningOriginal := rfl)
    (unitMeaning := outputMeaning)
    (unitOriginal := rfl)
    (localMeaning := DyadicReference.meaning)
    (localOriginal := rfl)
    calibration

/-- The exact certified calibration preserves the entire original completed controller value. -/
theorem meaning_previous : meaning = outputMeaning.trans DyadicReference.meaning :=
  Dyadic.Name.Calibration.meaning_original
    (reference := reference)
    (unit := program)
    (localProgram := DyadicReference.program)
    (first := fun time => referenceExpression.eval (Gaussian.Cast.Path.ofCoordinate time))
    (second := fun time => coordinate (1 / (1 + time)))
    (third := DyadicTelescope.coefficients occurrence)
    (referenceAdmitted := reference_admitted)
    (unitAdmitted := admitted)
    (reduced := DyadicReference.reduced)
    (reducedOriginal := by decide)
    (bound := DyadicReference.bound)
    (sourceCoordinate := DyadicReference.reducedCoordinate)
    (localStages := DyadicReference.stages)
    (localProgramOriginal := rfl)
    (thirdOriginal := coefficientOriginal)
    (referenceStages := referenceStage)
    (map := DyadicTelescope.maps 0)
    (tangent := DyadicTelescope.tangents 0)
    (initial := 0)
    (terminal := 1 / 3)
    (initial_eq := initial)
    (terminal_eq := terminal)
    (inside := DyadicTelescope.maps_inside 0)
    (tangentBound := DyadicTelescope.tangentBounds 0)
    (displacementBound := DyadicTelescope.displacementBounds 0)
    (remainderBound := DyadicTelescope.remainderBounds 0)
    (tangentNonnegative := tangentNonnegative)
    (remainderNonnegative := remainderNonnegative)
    (tangent_le := DyadicTelescope.tangent_bound 0)
    (displacement := DyadicTelescope.displacement_bound 0)
    (remainder := DyadicTelescope.remainder_bound 0)
    (intervalChain := intervalChain)
    (mappedChain := mappedChain)
    (payment := payment)
    (paymentOriginal := rfl)
    (unitHead := head)
    (localHead := DyadicReference.head)
    (unitGeometric := geometric)
    (localGeometric := DyadicReference.geometric)
    (unitHeadOriginal := rfl)
    (localHeadOriginal := rfl)
    (unitGeometricOriginal := rfl)
    (localGeometricOriginal := rfl)
    (unitCompared := comparison)
    (unitComparedOriginal := rfl)
    (localCompared := DyadicReference.comparison)
    (localComparedOriginal := rfl)
    (localSource := DyadicReference.source)
    (localSourceOriginal := rfl)
    (primitiveMeaning := DyadicReference.primitiveMeaning)
    (primitiveMeaningOriginal := rfl)
    (sourceMeaning := DyadicReference.sourceMeaning)
    (sourceMeaningOriginal := rfl)
    (unitMeaning := outputMeaning)
    (unitOriginal := rfl)
    (localMeaning := DyadicReference.meaning)
    (localOriginal := rfl)
    calibration

/-- Complete the original coefficient-one calibrated row once before any count fold. -/
@[expose] def row := Dyadic.Name.Calibration.unitReading
    (reference := reference)
    (unit := program)
    (localProgram := DyadicReference.program)
    (first := fun time => referenceExpression.eval (Gaussian.Cast.Path.ofCoordinate time))
    (second := fun time => coordinate (1 / (1 + time)))
    (third := DyadicTelescope.coefficients occurrence)
    (referenceAdmitted := reference_admitted)
    (unitAdmitted := admitted)
    (reduced := DyadicReference.reduced)
    (reducedOriginal := by decide)
    (bound := DyadicReference.bound)
    (sourceCoordinate := DyadicReference.reducedCoordinate)
    (localStages := DyadicReference.stages)
    (localProgramOriginal := rfl)
    (thirdOriginal := coefficientOriginal)
    (referenceStages := referenceStage)
    (map := DyadicTelescope.maps 0)
    (tangent := DyadicTelescope.tangents 0)
    (initial := 0)
    (terminal := 1 / 3)
    (initial_eq := initial)
    (terminal_eq := terminal)
    (inside := DyadicTelescope.maps_inside 0)
    (tangentBound := DyadicTelescope.tangentBounds 0)
    (displacementBound := DyadicTelescope.displacementBounds 0)
    (remainderBound := DyadicTelescope.remainderBounds 0)
    (tangentNonnegative := tangentNonnegative)
    (remainderNonnegative := remainderNonnegative)
    (tangent_le := DyadicTelescope.tangent_bound 0)
    (displacement := DyadicTelescope.displacement_bound 0)
    (remainder := DyadicTelescope.remainder_bound 0)
    (intervalChain := intervalChain)
    (mappedChain := mappedChain)
    (payment := payment)
    (paymentOriginal := rfl)
    (unitHead := head)
    (localHead := DyadicReference.head)
    (unitGeometric := geometric)
    (localGeometric := DyadicReference.geometric)
    (unitHeadOriginal := rfl)
    (localHeadOriginal := rfl)
    (unitGeometricOriginal := rfl)
    (localGeometricOriginal := rfl)
    (unitCompared := comparison)
    (unitComparedOriginal := rfl)
    (localCompared := DyadicReference.comparison)
    (localComparedOriginal := rfl)
    (localSource := DyadicReference.source)
    (localSourceOriginal := rfl)
    (primitiveMeaning := DyadicReference.primitiveMeaning)
    (primitiveMeaningOriginal := rfl)
    (sourceMeaning := DyadicReference.sourceMeaning)
    (sourceMeaningOriginal := rfl)
    (unitMeaning := outputMeaning)
    (unitOriginal := rfl)
    (localMeaning := DyadicReference.meaning)
    (localOriginal := rfl)
    calibration DyadicTelescope.namedLogTwo rfl

/-- The saved row is exactly the same original unit-calibration and multiplication-unit composition. -/
theorem row_previous : row =
    meaning.trans (Mul.coherentMul_one_left DyadicTelescope.namedLogTwo).symm :=
  Dyadic.Name.Calibration.unitReading_original
    (reference := reference)
    (unit := program)
    (localProgram := DyadicReference.program)
    (first := fun time => referenceExpression.eval (Gaussian.Cast.Path.ofCoordinate time))
    (second := fun time => coordinate (1 / (1 + time)))
    (third := DyadicTelescope.coefficients occurrence)
    (referenceAdmitted := reference_admitted)
    (unitAdmitted := admitted)
    (reduced := DyadicReference.reduced)
    (reducedOriginal := by decide)
    (bound := DyadicReference.bound)
    (sourceCoordinate := DyadicReference.reducedCoordinate)
    (localStages := DyadicReference.stages)
    (localProgramOriginal := rfl)
    (thirdOriginal := coefficientOriginal)
    (referenceStages := referenceStage)
    (map := DyadicTelescope.maps 0)
    (tangent := DyadicTelescope.tangents 0)
    (initial := 0)
    (terminal := 1 / 3)
    (initial_eq := initial)
    (terminal_eq := terminal)
    (inside := DyadicTelescope.maps_inside 0)
    (tangentBound := DyadicTelescope.tangentBounds 0)
    (displacementBound := DyadicTelescope.displacementBounds 0)
    (remainderBound := DyadicTelescope.remainderBounds 0)
    (tangentNonnegative := tangentNonnegative)
    (remainderNonnegative := remainderNonnegative)
    (tangent_le := DyadicTelescope.tangent_bound 0)
    (displacement := DyadicTelescope.displacement_bound 0)
    (remainder := DyadicTelescope.remainder_bound 0)
    (intervalChain := intervalChain)
    (mappedChain := mappedChain)
    (payment := payment)
    (paymentOriginal := rfl)
    (unitHead := head)
    (localHead := DyadicReference.head)
    (unitGeometric := geometric)
    (localGeometric := DyadicReference.geometric)
    (unitHeadOriginal := rfl)
    (localHeadOriginal := rfl)
    (unitGeometricOriginal := rfl)
    (localGeometricOriginal := rfl)
    (unitCompared := comparison)
    (unitComparedOriginal := rfl)
    (localCompared := DyadicReference.comparison)
    (localComparedOriginal := rfl)
    (localSource := DyadicReference.source)
    (localSourceOriginal := rfl)
    (primitiveMeaning := DyadicReference.primitiveMeaning)
    (primitiveMeaningOriginal := rfl)
    (sourceMeaning := DyadicReference.sourceMeaning)
    (sourceMeaningOriginal := rfl)
    (unitMeaning := outputMeaning)
    (unitOriginal := rfl)
    (localMeaning := DyadicReference.meaning)
    (localOriginal := rfl)
    calibration DyadicTelescope.namedLogTwo rfl

end DyadicIntervals.UnitCalibration

end Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.LineCalibration

end
