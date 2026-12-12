module

import Purelib.RationalFunctions.Curve.Conjugate.Coordinates
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
import Purelib.Integration.Program.Gaussian.Admission.Conjugate
import Purelib.RationalFunctions.Curve.Conjugate
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Polynomial.Dense.Gaussian.Derivative
import Purelib.Polynomial.Dense.Gaussian.Components
import Purelib.Polynomial.Dense.Gaussian.Components.Differential
import Purelib.RationalFunctions.Curve.Product
import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
import Purelib.Integration.Program.Gaussian.Admission.Restriction
import Purelib.Geometry.Rectangle.Partition.Program
import Purelib.Data.Vector.Basic
import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.OfFn.Basic
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.Polynomial.Ascending.Rational.Reciprocal
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Integration.Program.Comparison
import Purelib.Tactic.Ring
import Purelib.Approximation.Matrix.Operational.Named

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

/-!
# Original admitted programs under nonlinear parameter changes

Two actual exact polynomial programs exercise the true square-coordinate
chain, including its zero initial derivative. A genuine varying-denominator
fractional-linear parameter supplies its own original domains and quantitative
bounds to compare an independently admitted original quotient program.
-/

namespace TestPurelib.Integration.Reparameterization

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Gaussian

/-- Retain the original constant-one polynomial program once. -/
private def constantProgram := RefinementProgram.exactPolynomial (0 : Canonical) 1 (Basic.constant 1)

/-- The same original exact program genuinely admits its whole-unit constant coefficient. -/
private theorem constantAdmitted : constantProgram.Admits (fun _ => (1 : Canonical)) := by
  apply (RefinementProgram.Admits.exactPolynomial (0 : Canonical) 1 (Basic.constant 1)).congr
  intro time _ _
  rewrite [Evaluation.eval_constant]
  ring1

/-- Retain the actual linear target coefficient table of the original square-coordinate pullback. -/
private def targetPolynomial : CoefficientPolynomial := ⟨[0, 2]⟩

/-- Retain the original exact target polynomial program once. -/
private def squareProgram := RefinementProgram.exactPolynomial (0 : Canonical) 1 targetPolynomial

/-- The same original target program genuinely admits twice its actual real parameter. -/
private theorem squareAdmitted : squareProgram.Admits (fun time => (⟨2 * time, 0⟩ : Canonical)) := by
  apply (RefinementProgram.Admits.exactPolynomial (0 : Canonical) 1 targetPolynomial).congr
  intro time _ _
  change ((1 : Canonical) - 0) * (0 + (⟨time, 0⟩ : Canonical) * (2 + ⟨time, 0⟩ * 0)) = ⟨2 * time, 0⟩
  rewrite [Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero, Gaussian.Basic.zero_add,
    Gaussian.Basic.sub_zero, Gaussian.Basic.one_mul, show (2 : Canonical) = ⟨2, 0⟩ by decide]
  apply Gaussian.Basic.ext <;>
    dsimp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- The original square map stays in the whole original unit interval. -/
private theorem squareInside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ time ^ 2 ∧ time ^ 2 ≤ 1 :=
  ⟨Arithmetic.sq_nonneg_direct time,
    (Arithmetic.pow_le_pow_direct lower upper 2).trans_eq (by decide)⟩

/-- Its actual derivative has the genuine uniform square bound four. -/
private theorem squareTangent (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (2 * time) ^ 2 ≤ 4 := by
  have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct (squareInside time lower upper).2
    (by decide : (0 : Rational) ≤ 4)
  exact (show (2 * time) ^ 2 = 4 * time ^ 2 by ring1).trans_le (bound.trans_eq (by decide))

/-- Genuine square-coordinate displacements have the same uniform Lipschitz bound. -/
private theorem squareDisplacement (x y : Rational) (xLower : 0 ≤ x) (xUpper : x ≤ 1)
    (yLower : 0 ≤ y) (yUpper : y ≤ 1) : (x ^ 2 - y ^ 2) ^ 2 ≤ 4 * (x - y) ^ 2 := by
  have sumUpper : x + y ≤ 2 := (Arithmetic.add_le_add_direct xUpper yUpper).trans_eq (by decide)
  have square := Arithmetic.pow_le_pow_direct (Arithmetic.add_le_add_direct xLower yLower) sumUpper 2
  have bound : (x + y) ^ 2 ≤ 4 := square.trans_eq (by decide)
  exact (show (x ^ 2 - y ^ 2) ^ 2 = (x + y) ^ 2 * (x - y) ^ 2 by ring1).trans_le
    (Arithmetic.mul_le_mul_of_nonneg_right_direct bound (Arithmetic.sq_nonneg_direct _))

/-- The original square-coordinate first-order remainder is its actual squared displacement. -/
private theorem squareRemainder (x y : Rational) (_ : 0 ≤ x) (_ : x ≤ 1)
    (_ : 0 ≤ y) (_ : y ≤ 1) :
    (x ^ 2 - y ^ 2 - (2 * y) * (x - y)) ^ 2 ≤ 1 * (x - y) ^ 4 := by
  have same : (x ^ 2 - y ^ 2 - (2 * y) * (x - y)) ^ 2 = 1 * (x - y) ^ 4 := by ring1
  exact same.le

/-- Actual before/after admissions give a paid sample comparison without assuming either original sample reading. -/
example (stage : Nat) :
    Norm.Basic.normSq ((constantProgram.model stage).integralSample - (squareProgram.model stage).integralSample) ≤
      quarterRadius (4 * (4 * constantProgram.errorScale + squareProgram.errorScale)) stage :=
  constantAdmitted.reparameterization_sample_le squareAdmitted (fun time => time ^ 2) (fun time => 2 * time)
    (by decide) (by decide) squareInside 4 4 1 (by decide) (by decide)
    squareTangent squareDisplacement squareRemainder (fun _ _ _ => (Gaussian.Basic.one_mul _).symm) stage

/-- Both actual original outputs agree through the derived nonlinear primitive comparison. -/
example : Equivalence.NamedEquivalent
    constantProgram.output.name squareProgram.output.name :=
  constantAdmitted.reparameterization_output_equivalent squareAdmitted (fun time => time ^ 2) (fun time => 2 * time)
    (by decide) (by decide) squareInside 4 4 1 (by decide) (by decide)
    squareTangent squareDisplacement squareRemainder (fun _ _ _ => (Gaussian.Basic.one_mul _).symm)

namespace Cut

/-- The actual original left partial program retains its exact affine displacement and constant source table. -/
private def left (cut : Rational) :=
  RefinementProgram.exactPolynomial (0 : Canonical) ⟨cut, 0⟩ (Basic.constant 1)

/-- The actual right partial program retains the shared cut and original terminal endpoint. -/
private def right (cut : Rational) :=
  RefinementProgram.exactPolynomial (⟨cut, 0⟩ : Canonical) 1 (Basic.constant 1)

/-- Both actual partial cells admit their true normalized displaced constant coefficients. -/
private theorem left_admitted (cut : Rational) : (left cut).Admits (fun _ => (⟨cut, 0⟩ : Canonical)) := by
  apply (RefinementProgram.Admits.exactPolynomial (0 : Canonical) ⟨cut, 0⟩ (Basic.constant 1)).congr
  intro _ _ _
  rewrite [Evaluation.eval_constant]
  ring1

/-- The same retained right cell admits the actual complementary interval width. -/
private theorem right_admitted (cut : Rational) : (right cut).Admits (fun _ => (⟨1 - cut, 0⟩ : Canonical)) := by
  apply (RefinementProgram.Admits.exactPolynomial (⟨cut, 0⟩ : Canonical) 1 (Basic.constant 1)).congr
  intro _ _ _
  rewrite [Evaluation.eval_constant, Gaussian.Basic.mul_one, show (1 : Canonical) = ⟨1, 0⟩ by decide]
  apply Gaussian.Basic.ext
  · rfl
  · change 0 - 0 = (0 : Rational)
    ring1

/-- Every genuine unit cut, including either endpoint, gives the paid discrepancy of the three actual original cells. -/
example (cut : Rational) (lower : 0 ≤ cut) (upper : cut ≤ 1) (stage : Nat) :
    Norm.Basic.normSq ((constantProgram.model stage).integralSample -
      (((left cut).model stage).integralSample + ((right cut).model stage).integralSample)) ≤
        quarterRadius (8 * (2 * constantProgram.errorScale + (left cut).errorScale + (right cut).errorScale)) stage :=
  constantAdmitted.cut_sample_le (left_admitted cut) (right_admitted cut) cut lower upper
    (fun _ _ _ => (Gaussian.Basic.one_mul _).symm) (fun _ _ _ => (Gaussian.Basic.one_mul _).symm) stage

/-- The same independently retained partial programs reassemble the original output without a balance premise. -/
example (cut : Rational) (lower : 0 ≤ cut) (upper : cut ≤ 1) :
    Equivalence.NamedEquivalent constantProgram.output.name
      (Name.Coherent.CoherentNamed.add
        (left cut).output (right cut).output).name :=
  constantAdmitted.cut_output_equivalent (left_admitted cut) (right_admitted cut) cut lower upper
    (fun _ _ _ => (Gaussian.Basic.one_mul _).symm) (fun _ _ _ => (Gaussian.Basic.one_mul _).symm)

end Cut

namespace Partition

open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Retain a real sorted four-piece partition with repeated and out-of-range original requested cuts. -/
private def actual := AxisPartition.build 0 1 (by decide) [3 / 4, 1 / 4, 1 / 2, 1 / 2, -1, 2]

/-- Read the actual original bounded interval occurrences once in their retained order. -/
private def cells := vectorOfFn fun index : Fin actual.count =>
  actual.intervals[(Fin.cast actual.count_eq index).val]'(Fin.cast actual.count_eq index).isLt

/-- Cache the same constant original polynomial outside every target-entry factory. -/
private def polynomial := Basic.constant (1 : Canonical)

/-- Construct each genuine original exact cell program once on its actual retained original interval. -/
private def programs := vectorOfFn fun index : Fin actual.count =>
  RefinementProgram.exactPolynomial (⟨(cells index).lower, 0⟩ : Canonical) ⟨(cells index).upper, 0⟩ polynomial

/-- Every original target program genuinely admits its actual affine source coefficient. -/
private theorem admitted (index : Fin actual.count) : (programs index).Admits (fun _ =>
    (1 : Canonical) * (⟨(cells index).upper - (cells index).lower, 0⟩ : Canonical)) := by
  dsimp only [programs]
  rewrite [vectorOfFn_apply]
  apply (RefinementProgram.Admits.exactPolynomial _ _ polynomial).congr
  intro _ _ _
  dsimp only [polynomial]
  rewrite [Evaluation.eval_constant, Gaussian.Basic.mul_one, Gaussian.Basic.one_mul]
  apply Gaussian.Basic.ext
  · rfl
  · change 0 - 0 = (0 : Rational)
    ring1

/-- Retain the actual ordered target program occurrences and their folded output once. -/
private def word := List.ofFn (fun index : Fin actual.count => programs index)

/-- Retain the original whole source output rather than constructing a replacement parent. -/
private def first := constantProgram.output

/-- Retain each original target output once at its actual bounded occurrence. -/
private def heads := vectorOfFn fun index : Fin actual.count => (programs index).output

/-- Fold the same retained heads once in their actual original order. -/
private def last := Coherent.Additive.Sum.sumList (List.ofFn fun index : Fin actual.count => heads index)

/-- The retained head fold is exactly the original ordered program output fold. -/
private theorem last_eq : last = RefinementProgram.outputSum word :=
  (congrArg Coherent.Additive.Sum.sumList
    ((List.OfFn.Basic.ofFn_congr (vectorOfFn_apply _)).trans List.OfFn.Basic.map_ofFn.symm)).trans
      (RefinementProgram.outputSum_eq_sumList word).symm

/-- Cache the actual original whole source's geometric observation. -/
private def before := constantProgram.geometric

/-- Cache the actual original target word's whole geometric fold. -/
private def after := RefinementProgram.geometricSum word

/-- The original exhaustive walk and actual whole/piece admissions derive the same retained observations' comparison. -/
private def comparison := actual.admitted_output_ofObservations cells (vectorOfFn_apply _) constantProgram
  (fun _ => (1 : Canonical)) constantAdmitted programs admitted word rfl heads (vectorOfFn_apply _)
    first last rfl last_eq before after rfl rfl

/-- The original producer computes four distinct consecutive cells despite duplicate/out-of-range requested cuts. -/
example : actual.count = 4 := by decide

/-- The constructed source comparison retains both original supplied output caches. -/
example : Equivalence.NamedEquivalent first.name last.name := comparison

end Partition

/-- Retain the genuine normalized fractional-linear parameter with nonconstant denominator three minus twice time. -/
private def matrix : Matrix2 Rational := ⟨1, 0, -2, 3⟩

/-- The actual original denominator has uniform floor one throughout the whole unit cell. -/
private theorem denominatorFloor (time : Rational) (_ : 0 ≤ time) (upper : time ≤ 1) :
    1 ≤ Parameter.denominator matrix time := by
  have first := Arithmetic.mul_le_mul_of_nonpositive_left upper (by decide : (-2 : Rational) ≤ 0)
  have bound := Arithmetic.add_le_add_direct first (Basic.le_refl (3 : Rational))
  exact (show (1 : Rational) = -2 * 1 + 3 by decide).trans_le
    (bound.trans_eq (by rfl))

/-- The actual quotient maps the whole original unit cell into that same original unit interval. -/
private theorem quotientInside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ Parameter.value matrix time ∧ Parameter.value matrix time ≤ 1 := by
  have floor := denominatorFloor time lower upper
  have positive := (by decide : (0 : Rational) < 1).trans_le floor
  have numerator : Parameter.numerator matrix time = time := by
    change 1 * time + 0 = time
    ring1
  rewrite [Parameter.value, numerator]
  exact ⟨Field.div_nonneg_direct lower positive.le, (Field.divide_le_self lower floor).trans upper⟩

/-- The same original matrix and domain give the actual quotient derivative's square bound nine. -/
private theorem quotientTangent (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (Parameter.derivative matrix time) ^ 2 ≤ 9 :=
  (Parameter.derivative_square_le matrix time 1 (by decide) (denominatorFloor time lower upper)).trans_eq (by decide)

/-- The same retained matrix gives genuine whole-cell quotient displacement bounds. -/
private theorem quotientDisplacement (x y : Rational) (xLower : 0 ≤ x) (xUpper : x ≤ 1)
    (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
    (Parameter.value matrix x - Parameter.value matrix y) ^ 2 ≤ 9 * (x - y) ^ 2 := by
  have bound := Parameter.displacement_square_le matrix x y 1 (by decide)
    (denominatorFloor x xLower xUpper) (denominatorFloor y yLower yUpper)
  rewrite [show matrix.determinant ^ 2 / (1 : Rational) ^ 4 = 9 by decide] at bound
  exact bound

/-- The original matrix's actual first-order remainder has its genuine fourth-power bound thirty-six. -/
private theorem quotientRemainder (x y : Rational) (xLower : 0 ≤ x) (xUpper : x ≤ 1)
    (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
    (Parameter.value matrix x - Parameter.value matrix y - Parameter.derivative matrix y * (x - y)) ^ 2 ≤
      36 * (x - y) ^ 4 := by
  have bound := Parameter.remainder_square_le matrix x y 1 (by decide)
    (denominatorFloor x xLower xUpper) (denominatorFloor y yLower yUpper)
  have factor : (matrix.determinant * matrix.c) ^ 2 / (1 : Rational) ^ 6 = 36 := by
    change _ = ((36 : Nat) : Rational)
    rewrite [Fraction.Cast.natCast_eq_fromInt 36]
    decide
  rewrite [factor] at bound
  exact bound

/-- A genuinely admitted original quotient program compares operationally with the retained constant source.

The variable-denominator map and all its geometric bounds are constructed
above. The target's actual whole-cell admission remains explicit; no
quotient approximation producer or desired sample/output equality is assumed.
-/
example (target : RefinementProgram)
    (admitted : target.Admits (fun time => (⟨Parameter.derivative matrix time, 0⟩ : Canonical))) :
    Equivalence.NamedEquivalent constantProgram.output.name target.output.name :=
  constantAdmitted.reparameterization_output_equivalent admitted (Parameter.value matrix) (Parameter.derivative matrix)
    (by decide) (by decide) quotientInside 9 9 36 (by decide)
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 36) (by decide))
    quotientTangent quotientDisplacement quotientRemainder (fun _ _ _ => (Gaussian.Basic.one_mul _).symm)

section

open Purelib.Data.Rat.Geometric
open Purelib.Polynomial.Ascending.Rational.Reciprocal
open Purelib.Polynomial.Ascending.Rational.Evaluation (scalarEval scalarEval_linear)

/-- Retain the original parameter expression with both of its actual numerator and denominator tables. -/
private def quotientExpression := Parameter.expression matrix

/-- Adopt the actual denominator table of that same retained original parameter expression. -/
private def denominator := quotientExpression.denominator

/-- Its original ascending scalar evaluation reads the same original parameter denominator. -/
private theorem denominator_readback (time : Rational) :
    scalarEval time denominator = Parameter.denominator matrix time := by
  rewrite [denominator, quotientExpression, Parameter.expression, scalarEval_linear]
  dsimp only [Parameter.denominator]
  ring1

/-- The same original parameter denominator is at most three throughout the original whole unit interval. -/
private theorem denominator_upper (time : Rational) (lower : 0 ≤ time) : Parameter.denominator matrix time ≤ 3 := by
  have scaled := Arithmetic.mul_le_mul_of_nonpositive_left lower (by decide : (-2 : Rational) ≤ 0)
  have bound := Arithmetic.add_le_add_direct scaled (Basic.le_refl (3 : Rational))
  exact bound.trans_eq (by ring1)

/-- Cache the reciprocal of the actual original denominator's genuine uniform upper bound three. -/
private def upperInverse : Rational := 3⁻¹

/-- Cache the actual residual from the same original denominator and retained reciprocal scale. -/
private def residualTable := residual denominator upperInverse

/-- Cache the actual finite contraction block from the same denominator's bounds one and three. -/
private def block := Contraction.block 1 3

/-- Each original finite stage retains both its actual power table and reciprocal prefix in one pass. -/
private def retainedPrefix (stage : Nat) := powerAndSum residualTable (block * (stage + 1))

/-- Adopt the same retained prefix to construct the actual finite inverse coefficient table. -/
private def inversePolynomial (stage : Nat) := inversePrefix (retainedPrefix stage) upperInverse

example : block = 3 := by decide

/-- The actual coefficient-table procedure has its exact inverse residual throughout the original whole unit cell. -/
example (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) (stage : Nat) :
    scalarEval time (inversePolynomial stage) - (Parameter.denominator matrix time)⁻¹ =
      -(Parameter.denominator matrix time)⁻¹ *
        (1 - Parameter.denominator matrix time / 3) ^ (block * (stage + 1)) := by
  have positive := (by decide : (0 : Rational) < 1).trans_le (denominatorFloor time lower upper)
  have defined : scalarEval time denominator ≠ 0 := by
    rewrite [denominator_readback]
    exact positive.ne'
  have actual := inversePrefix_error denominator 3 upperInverse time rfl defined
    (block * (stage + 1)) (retainedPrefix stage) rfl
  rewrite [denominator_readback] at actual
  exact actual

/-- The same actual retained finite block pays the squared geometric residual at every original stage. -/
example (stage : Nat) : ((1 - (1 : Rational) / 3) ^ (block * (stage + 1))) ^ 2 ≤
    (1 / 4 : Rational) ^ (stage + 1) := Contraction.scheduled_square_le 1 3 (by decide) (by decide) stage

/-- The actual original varying-denominator inverse table pays its entire whole-cell squared error at every stage. -/
example (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) (stage : Nat) :
    (scalarEval time (inversePolynomial stage) - (Parameter.denominator matrix time)⁻¹) ^ 2 ≤
      (1 / 4 : Rational) ^ (stage + 1) := by
  have positive := (by decide : (0 : Rational) < 1).trans_le (denominatorFloor time lower upper)
  have defined : scalarEval time denominator ≠ 0 := by
    rewrite [denominator_readback]
    exact positive.ne'
  have actual := inversePrefix_error denominator 3 upperInverse time rfl defined
    (block * (stage + 1)) (retainedPrefix stage) rfl
  rewrite [denominator_readback] at actual
  change (scalarEval time (inversePrefix (retainedPrefix stage) upperInverse) -
    (Parameter.denominator matrix time)⁻¹) ^ 2 ≤ _
  rewrite [actual]
  exact (Contraction.inverse_residual_square_le 1 3 (Parameter.denominator matrix time) (by decide)
    (denominatorFloor time lower upper) (denominator_upper time lower) stage).trans_eq (by
      rewrite [show ((1 : Rational)⁻¹) ^ 2 = 1 by decide]
      ring1)

/-- Cache the actual original numerator scaled by the same retained denominator reciprocal. -/
private def scaledNumerator :=
  Purelib.Polynomial.Ascending.Rational.Basic.scale upperInverse quotientExpression.numerator

/-- The same retained original quotient has genuine numerator and denominator bounds throughout the whole unit cell. -/
private theorem quotientBounds : RefinementProgram.RationalBounds quotientExpression 1 3 1 := by
  refine ⟨by decide, by decide, ?_⟩
  intro time lower upper
  have numerator : scalarEval time quotientExpression.numerator = time := by
    change scalarEval time (Purelib.Polynomial.Ascending.Rational.Basic.linear 0 1) = time
    rewrite [scalarEval_linear]
    ring1
  refine ⟨?_, ?_, ?_⟩
  · change (1 : Rational) ≤ scalarEval time denominator
    rewrite [denominator_readback]
    exact denominatorFloor time lower upper
  · change scalarEval time denominator ≤ 3
    rewrite [denominator_readback]
    exact denominator_upper time lower
  · rewrite [numerator]
    exact (Arithmetic.pow_le_pow_direct lower upper 2).trans_eq (by decide)

/-- Construct the actual rational program from that same original expression and separately retained caches. -/
private def rationalProgram :=
  RefinementProgram.ofRationalCaches quotientExpression 1 3 1 upperInverse quotientBounds rfl
    scaledNumerator residualTable rfl rfl block rfl

/-- The actual constructed original program has whole-cell admission of its genuine varying-denominator quotient. -/
example : rationalProgram.Admits (fun time => quotientExpression.eval ⟨time, 0⟩) :=
  RefinementProgram.ofRationalCaches_admits quotientExpression 1 3 1 upperInverse quotientBounds rfl
    scaledNumerator residualTable rfl rfl block rfl

namespace Restricted

open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)

/-- View each same original sorted cell as the affine source operation's endpoint interval. -/
private def interval (index : Fin Partition.actual.count) : Purelib.Integration.Partition.Interval :=
  ⟨(Partition.cells index).lower, (Partition.cells index).upper⟩

/-- Every original retained partition occurrence stays inside the actual source's whole unit domain. -/
private theorem within (index : Fin Partition.actual.count) : (interval index).Within 0 1 := by
  have original := vectorOfFn_apply
    (fun index : Fin Partition.actual.count => Partition.actual.intervals[
      (Fin.cast Partition.actual.count_eq index).val]'(Fin.cast Partition.actual.count_eq index).isLt) index
  have bounds := Partition.actual.interval_bounds
    (List.getElem_mem (Fin.cast Partition.actual.count_eq index).isLt)
  rewrite [← original] at bounds
  exact ⟨bounds.1, (Partition.cells index).ordered.le, bounds.2⟩

/-- Cache each genuine affine quotient parameter, pullback and independent original reciprocal program once.

The same original varying-denominator integrand and original partition cells
index the source table. Actual whole-cell quotient bounds derive each
source's squared-width numerator budget before any output is compared.
-/
private def sources := DependentVector.ofFn fun index : Fin Partition.actual.count =>
  RefinementProgram.AffineSource.ofInterval quotientExpression (interval index) 1 3
    (((interval index).finish - (interval index).start) ^ 2 * 1)
    (RefinementProgram.AffineSource.bounds_ofInterval quotientExpression (interval index) 1 3 1
      quotientBounds (within index))

/-- Read the same cached independent program of each retained original affine source. -/
private def programs := vectorOfFn fun index : Fin Partition.actual.count => (sources.get index).program

/-- The unchanged original whole quotient program genuinely admits its same original integrand. -/
private theorem source_admitted : rationalProgram.Admits (fun time => quotientExpression.eval ⟨time, 0⟩) :=
  RefinementProgram.ofRationalCaches_admits quotientExpression 1 3 1 upperInverse quotientBounds rfl
    scaledNumerator residualTable rfl rfl block rfl

/-- Each independent restricted program admits the actual affine pullback with its genuine signed derivative. -/
private theorem admitted (index : Fin Partition.actual.count) : (programs index).Admits (fun time =>
    quotientExpression.eval
      ⟨(Partition.cells index).lower + ((Partition.cells index).upper - (Partition.cells index).lower) * time, 0⟩ *
        (⟨(Partition.cells index).upper - (Partition.cells index).lower, 0⟩ : Canonical)) := by
  have actual := (sources.get index).admits (by
    intro time lower upper
    have inside := (within index).sourceParameter_bounds time lower upper
    have bounds := quotientBounds.2.2 _ ((within index).1.trans inside.1)
      (inside.2.trans (within index).2.2)
    exact quotientExpression.defined_scalar _ ((by decide : (0 : Rational) < 1).trans_le bounds.1).ne')
  change (vectorOfFn (fun index : Fin Partition.actual.count => (sources.get index).program) index).Admits _
  rewrite [vectorOfFn_apply]
  apply actual.congr
  intro time _ _
  exact Gaussian.Basic.mul_comm _ _

/-- Preserve the original exhaustive occurrence order of the independent restricted programs. -/
private def word := List.ofFn fun index : Fin Partition.actual.count => programs index

/-- Retain every original per-occurrence output once, outside the comparison. -/
private def heads := vectorOfFn fun index : Fin Partition.actual.count => (programs index).output

/-- Retain the original whole quotient source output once. -/
private def first := rationalProgram.output

/-- Form the original restricted word output from those same retained heads exactly once. -/
private def last := Coherent.Additive.Sum.sumList (List.ofFn fun index : Fin Partition.actual.count => heads index)

/-- The actual retained head fold is exactly the same original ordered program output fold. -/
private theorem last_eq : last = RefinementProgram.outputSum word :=
  (congrArg Coherent.Additive.Sum.sumList
    ((List.OfFn.Basic.ofFn_congr (vectorOfFn_apply _)).trans List.OfFn.Basic.map_ofFn.symm)).trans
      (RefinementProgram.outputSum_eq_sumList word).symm

/-- Retain the independent original whole rational source's geometric observation once. -/
private def before := rationalProgram.geometric

/-- Retain the actual restricted original word's whole geometric fold once. -/
private def after := RefinementProgram.geometricSum word

/-- Genuine affine pullbacks and the actual original endpoint telescope derive rational source refinement.

Both independent program banks and all their actual head/whole observations
remain supplied caches. The coefficient identity is the original quotient
pullback law; no primitive value, Stokes equation or desired output equality
is an input.
-/
private def comparison := Partition.actual.admitted_output_ofObservations Partition.cells (vectorOfFn_apply _)
  rationalProgram (fun time => quotientExpression.eval ⟨time, 0⟩) source_admitted programs admitted word rfl
    heads (vectorOfFn_apply _) first last rfl last_eq before after rfl rfl

/-- The same actual varying-denominator source and its four independent restrictions agree operationally. -/
example : Equivalence.NamedEquivalent first.name last.name := comparison

end Restricted

/-- Its same original retained error scale is the true bound derived from the original numerator and denominator. -/
example : rationalProgram.errorScale = 4 :=
  (RefinementProgram.ofRationalCaches_errorScale quotientExpression 1 3 1 upperInverse quotientBounds rfl
    scaledNumerator residualTable rfl rfl block rfl).trans (by decide)

/-- Every actual stage uses the same retained residual, reciprocal-scaled numerator and finite block caches. -/
example (stage : Nat) : (rationalProgram.model stage).cells =
    [RefinementProgram.rationalCell scaledNumerator residualTable block (1 * ((1 : Rational)⁻¹) ^ 2)
      (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _)) stage] :=
  congrArg (fun model => model.cells)
    (RefinementProgram.ofRationalCaches_model quotientExpression 1 3 1 upperInverse quotientBounds rfl
      scaledNumerator residualTable rfl rfl block rfl stage)

end

namespace Fold

/-- The original nonlinear parameter traverses a proper interval and returns to its original endpoint. -/
private def parameter (time : Rational) : Rational := time * (1 - time)

/-- The original source interval has both retained endpoints zero and keeps its actual constant table. -/
private def interval := RefinementProgram.exactPolynomial (0 : Canonical) 0 (Basic.constant 1)

/-- The actual folded derivative table retains its signed linear coefficient. -/
private def polynomial : CoefficientPolynomial := ⟨[1, -2]⟩

/-- The independent mapped program retains the whole original signed derivative table. -/
private def target := RefinementProgram.exactPolynomial (0 : Canonical) 1 polynomial

/-- The original zero-span cell genuinely admits the same zero displaced coefficient. -/
private theorem interval_admitted : interval.Admits (fun _ => (0 : Canonical)) := by
  apply (RefinementProgram.Admits.exactPolynomial (0 : Canonical) 0 (Basic.constant 1)).congr
  intro _ _ _
  rewrite [Evaluation.eval_constant]
  ring1

/-- The independent original mapped cell admits the true derivative of its nonlinear parameter. -/
private theorem target_admitted : target.Admits (fun time => (⟨1 - 2 * time, 0⟩ : Canonical)) := by
  apply (RefinementProgram.Admits.exactPolynomial (0 : Canonical) 1 polynomial).congr
  intro time _ _
  change ((1 : Canonical) - 0) * (1 + (⟨time, 0⟩ : Canonical) * (-2 + ⟨time, 0⟩ * 0)) =
    ⟨1 - 2 * time, 0⟩
  rewrite [Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero, Gaussian.Basic.sub_zero, Gaussian.Basic.one_mul,
    show (1 : Canonical) = ⟨1, 0⟩ by decide, show (-2 : Canonical) = ⟨-2, 0⟩ by decide]
  apply Gaussian.Basic.ext <;>
    dsimp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- The whole folded image remains inside the original unit source interval. -/
private theorem inside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ parameter time ∧ parameter time ≤ 1 := by
  have complement := Arithmetic.sub_nonneg_direct upper
  refine ⟨Arithmetic.mul_nonneg_direct lower complement, ?_⟩
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct upper complement).trans
    ((show (1 : Rational) * (1 - time) = 1 - time by ring1).trans_le
      ((Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)))

/-- The true folded tangent has square at most one on the entire original unit cell. -/
private theorem tangent_le (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 - 2 * time) ^ 2 ≤ 1 := by
  apply Arithmetic.le_of_sub_nonneg_direct
  exact (Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) lower)
    (Arithmetic.sub_nonneg_direct upper)).trans_eq (by ring1)

/-- The same actual folded coordinate has a genuine whole-unit displacement bound. -/
private theorem displacement (x y : Rational) (xLower : 0 ≤ x) (xUpper : x ≤ 1)
    (yLower : 0 ≤ y) (yUpper : y ≤ 1) : (parameter x - parameter y) ^ 2 ≤ 1 * (x - y) ^ 2 := by
  have sumUpper : x + y ≤ 2 := (Arithmetic.add_le_add_direct xUpper yUpper).trans_eq (by decide)
  have factor : (1 - x - y) ^ 2 ≤ 1 := by
    apply Arithmetic.le_of_sub_nonneg_direct
    exact (Arithmetic.mul_nonneg_direct (Arithmetic.add_le_add_direct xLower yLower)
      (Arithmetic.sub_nonneg_direct sumUpper)).trans_eq (by ring1)
  exact (show (parameter x - parameter y) ^ 2 = (1 - x - y) ^ 2 * (x - y) ^ 2 by
    dsimp only [parameter]
    ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct factor (Arithmetic.sq_nonneg_direct _))

/-- The true folded first-order remainder is the negative square of the original parameter displacement. -/
private theorem remainder (x y : Rational) (_ : 0 ≤ x) (_ : x ≤ 1) (_ : 0 ≤ y) (_ : y ≤ 1) :
    (parameter x - parameter y - (1 - 2 * y) * (x - y)) ^ 2 ≤ 1 * (x - y) ^ 4 := by
  exact (show (parameter x - parameter y - (1 - 2 * y) * (x - y)) ^ 2 = 1 * (x - y) ^ 4 by
    dsimp only [parameter]
    ring1).le

/-- Equal endpoint parameters do not make this original nonlinear path constant. -/
example : parameter 0 = 0 ∧ parameter 1 = 0 ∧ parameter (1 / 2) = 1 / 4 := by decide

/-- The actual zero-span and nonconstant folded outputs agree through the genuine original finite primitive. -/
example : Equivalence.NamedEquivalent interval.output.name target.output.name :=
  constantAdmitted.interval_reparameterization_output_equivalent interval_admitted target_admitted
    parameter (fun time => 1 - 2 * time) 0 0 (by decide) (by decide) inside 1 1 1 (by decide) (by decide)
    tangent_le displacement remainder
    (fun _ _ _ => by
      rewrite [show (⟨(0 : Rational) - 0, 0⟩ : Canonical) = 0 by decide, Gaussian.Basic.mul_zero]
      rfl)
    (fun _ _ _ => (Gaussian.Basic.one_mul _).symm)

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Retain the original nonconstant folded source's completed output observation once. -/
private def output := target.output

/-- Retain the same original folded source's geometric observation once. -/
private def geometric := target.geometric

/-- A genuine closed nonlinear parameter pays the original samples without an auxiliary zero program. -/
example (stage : Nat) : Norm.Basic.normSq (target.model stage).integralSample ≤
    quarterRadius (4 * (constantProgram.errorScale + target.errorScale)) stage := by
  have actual := target_admitted.closed_reparameterization_sample_le
    (source := constantProgram) (first := fun _ => 1) parameter (fun time => 1 - 2 * time)
    (by decide) inside 1 1 1 (by decide) (by decide) tangent_le displacement remainder
    (fun _ _ _ => (Gaussian.Basic.one_mul _).symm) constantAdmitted stage
  rewrite [Fraction.Field.one_mul] at actual
  exact actual

/-- The same actual output and geometric caches compare with zero through the closed-map estimate. -/
private def cancellation : Equivalence.NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name :=
  target_admitted.closed_reparameterization_output_zero_ofObservations
    (source := constantProgram) (first := fun _ => 1) parameter (fun time => 1 - 2 * time)
    (by decide) inside 1 1 1 (by decide) (by decide) tangent_le displacement remainder
    (fun _ _ _ => (Gaussian.Basic.one_mul _).symm) constantAdmitted output geometric rfl rfl

namespace Radius

open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Polynomial.Ascending
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- Retain a nonconstant positive physical curve which rises and returns to the same original point. -/
private def curve : RationalCurve := ⟨⟨[-1, 1, 1]⟩, ⟨[1]⟩⟩

/-- The actual original polynomial denominator is one at every parameter. -/
private theorem denominator (time : Rational) : curve.denominatorAt time = 1 := by
  change (0 : Canonical) * ⟨time, 0⟩ + 1 = 1
  rewrite [Gaussian.Basic.zero_mul, Gaussian.Basic.zero_add]
  rfl

/-- The same actual numerator reads its genuine positive scalar polynomial. -/
private theorem numerator (time : Rational) : curve.numeratorAt time = ⟨1 + parameter time, 0⟩ := by
  change (((0 : Canonical) * ⟨time, 0⟩ + -1) * ⟨time, 0⟩ + 1) * ⟨time, 0⟩ + 1 = _
  rewrite [show (0 : Canonical) = ⟨0, 0⟩ by decide,
    show (1 : Canonical) = ⟨1, 0⟩ by decide]
  apply Gaussian.Basic.ext <;>
    dsimp only [parameter, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im] <;> ring1

/-- Read the same original physical point without replacing the curve owner. -/
private theorem point (time : Rational) : curve.point time = ⟨1 + parameter time, 0⟩ := by
  dsimp only [RationalCurve.point]
  rewrite [denominator, numerator, show (1 : Canonical)⁻¹ = 1 by decide, Gaussian.Basic.mul_one]
  rfl

/-- The original physical curve has a genuine positive real part on the whole retained unit cell. -/
private theorem positive (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 < (curve.point time).re := by
  rewrite [point]
  exact Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) (inside time lower upper).1

/-- Retain the source curve's actual two formal derivative tables once. -/
private def differential := Differential.ofCurve curve

/-- The supplied original derivative bank reads the true signed physical tangent. -/
private theorem tangent (time : Rational) : differential.tangent time = ⟨1 - 2 * time, 0⟩ := by
  have first : differential.numeratorDerivative = ⟨[-2, 1]⟩ :=
    differential.numeratorDerivative_eq.trans (by decide)
  have last : differential.denominatorDerivative = ⟨[]⟩ :=
    differential.denominatorDerivative_eq.trans (by decide)
  dsimp only [Differential.tangent]
  rewrite [first, last, denominator, numerator]
  change ((((0 : Canonical) * ⟨time, 0⟩ + -2) * ⟨time, 0⟩ + 1) * 1 -
    (⟨1 + parameter time, 0⟩ : Canonical) * 0) / (1 * 1) = _
  rewrite [Gaussian.Basic.mul_zero, Gaussian.Basic.sub_zero, Gaussian.Basic.one_mul,
    Gaussian.Basic.mul_one]
  change ((0 * (⟨time, 0⟩ : Canonical) + -2) * ⟨time, 0⟩ + 1) * (1 : Canonical)⁻¹ = _
  rewrite [show (1 : Canonical)⁻¹ = 1 by decide, Gaussian.Basic.mul_one]
  rewrite [show (0 : Canonical) = ⟨0, 0⟩ by decide, show (-2 : Canonical) = ⟨-2, 0⟩ by decide,
    show (1 : Canonical) = ⟨1, 0⟩ by decide]
  apply Gaussian.Basic.ext <;>
    dsimp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im] <;> ring1

/-- Retain the actual original coefficient-conjugate curve once. -/
private def conjugated := curve.conjugate

/-- Retain that conjugate curve's actual differential once. -/
private def conjugateDifferential := Differential.ofCurve conjugated

/-- Form the actual physical squared-radius curve using the supplied conjugate cache once. -/
private def radius := curve.mul conjugated

/-- The retained product has the exact original norm-radius constructor provenance. -/
private theorem radius_original : radius = curve.normSq := curve.normSq_of_conjugate conjugated rfl

/-- Retain the squared-radius curve's genuine formal derivative tables once. -/
private def radiusDifferential := Differential.ofCurve radius

/-- The actual radius is nonconstant, has equal endpoint values, and is positive throughout the original unit cell. -/
private theorem radius_point (time : Rational) : radius.point time = ⟨(1 + parameter time) ^ 2, 0⟩ := by
  rewrite [radius_original, point_normSq curve time (by rewrite [denominator]; decide), point]
  apply Gaussian.Basic.ext
  · change (1 + parameter time) ^ 2 + (0 : Rational) ^ 2 = _
    ring1
  · rfl

/-- The original common positive-line logarithmic coefficient keeps its actual ascending tables. -/
private def commonExpression : RationalPolynomial := ⟨Rational.Basic.constant 2, Rational.Basic.linear 1 1⟩

/-- The actual squared-radius logarithmic coefficient keeps its true signed numerator and positive denominator. -/
private def expression : RationalPolynomial := ⟨Rational.Basic.linear 2 (-4), ⟨[1, 1, -1]⟩⟩

/-- The original common source has denominator between one and two on its whole retained cell. -/
private theorem common_bounds : RefinementProgram.RationalBounds commonExpression 1 2 4 := by
  refine ⟨by decide, by decide, ?_⟩
  intro time lower upper
  change 1 ≤ 1 + time * (1 + time * 0) ∧ 1 + time * (1 + time * 0) ≤ 2 ∧ (2 + time * 0) ^ 2 ≤ 4
  have reading : 1 + time * (1 + time * 0) = 1 + time := by ring1
  rewrite [reading]
  refine ⟨(show (1 : Rational) = 1 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl 1) lower),
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl 1) upper).trans_eq (by decide), ?_⟩
  exact (show (2 + time * 0) ^ 2 = (4 : Rational) by ring1).le

/-- The same true folded parameter supplies genuine whole-cell denominator and numerator bounds. -/
private theorem bounds : RefinementProgram.RationalBounds expression 1 2 4 := by
  refine ⟨by decide, by decide, ?_⟩
  intro time lower upper
  change 1 ≤ 1 + time * (1 + time * (-1 + time * 0)) ∧
    1 + time * (1 + time * (-1 + time * 0)) ≤ 2 ∧ (2 + time * (-4 + time * 0)) ^ 2 ≤ 4
  have reading : 1 + time * (1 + time * (-1 + time * 0)) = 1 + parameter time := by
    dsimp only [parameter]
    ring1
  rewrite [reading]
  have retained := inside time lower upper
  refine ⟨(show (1 : Rational) = 1 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl 1) retained.1),
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl 1) retained.2).trans_eq (by decide), ?_⟩
  exact (show (2 + time * (-4 + time * 0)) ^ 2 = 4 * (1 - 2 * time) ^ 2 by ring1).trans_le
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct (tangent_le time lower upper) (by decide)).trans_eq (by decide))

/-- Construct the original bounded rational common source once. -/
private def common := RefinementProgram.ofRational commonExpression 1 2 4 common_bounds

/-- Construct the actual bounded rational radius source once from the same retained coefficient and bounds. -/
private def program := RefinementProgram.ofRational expression 1 2 4 bounds

/-- The same original finite reciprocal programs genuinely admit both actual whole-cell coefficients. -/
private theorem common_admitted : common.Admits (fun time => commonExpression.eval ⟨time, 0⟩) :=
  RefinementProgram.ofRational_admits commonExpression 1 2 4 common_bounds

/-- The actual original radius program genuinely admits its retained rational coefficient. -/
private theorem admitted : program.Admits (fun time => expression.eval ⟨time, 0⟩) :=
  RefinementProgram.ofRational_admits expression 1 2 4 bounds

/-- Genuine rational coefficient evaluation proves the closed parameter chain without an output premise. -/
private theorem chain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    expression.eval ⟨time, 0⟩ = commonExpression.eval ⟨parameter time, 0⟩ * ⟨1 - 2 * time, 0⟩ := by
  have first := (bounds.1.trans_le (bounds.2.2 time lower upper).1).ne'
  have contained := inside time lower upper
  have second := (common_bounds.1.trans_le (common_bounds.2.2 _ contained.1 contained.2).1).ne'
  rewrite [expression.eval_scalar time first, commonExpression.eval_scalar _ second]
  change ⟨(2 + time * (-4 + time * 0)) / (1 + time * (1 + time * (-1 + time * 0))), 0⟩ =
    (⟨(2 + parameter time * 0) / (1 + parameter time * (1 + parameter time * 0)), 0⟩ : Canonical) *
      ⟨1 - 2 * time, 0⟩
  have denominatorReading : 1 + time * (1 + time * (-1 + time * 0)) = 1 + parameter time := by
    dsimp only [parameter]
    ring1
  have commonReading : 1 + parameter time * (1 + parameter time * 0) = 1 + parameter time := by ring1
  rewrite [denominatorReading, commonReading]
  apply Gaussian.Basic.ext <;>
    dsimp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;>
    simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- The actual supplied squared-radius derivative reads the very same admitted rational source coefficient. -/
private theorem coefficient (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    expression.eval ⟨time, 0⟩ = radiusDifferential.tangent time / radius.point time := by
  have defined : curve.denominatorAt time ≠ 0 := by rewrite [denominator]; decide
  have nonzero : curve.point time ≠ 0 := by
    intro zero
    have impossible := positive time lower upper
    rewrite [zero] at impossible
    exact (by decide : ¬ (0 : Rational) < 0) impossible
  have actual := differential.logarithmic_normSq (conjugateDifferential.cast (by rfl))
    (radiusDifferential.cast radius_original) time defined nonzero
  rewrite [Differential.cast_tangent, ← radius_original] at actual
  rewrite [tangent, point] at actual
  have pivot := positive time lower upper
  rewrite [point] at pivot
  have quotient := (Gaussian.RationalEmbedding.coordinate_div (1 - 2 * time) (1 + parameter time) pivot.ne').symm
  change (⟨1 - 2 * time, 0⟩ : Canonical) / ⟨1 + parameter time, 0⟩ =
    (⟨(1 - 2 * time) / (1 + parameter time), 0⟩ : Canonical) at quotient
  rewrite [quotient] at actual
  refine (chain time lower upper).trans ?_
  have commonDomain := (common_bounds.1.trans_le
    (common_bounds.2.2 _ (inside time lower upper).1 (inside time lower upper).2).1).ne'
  rewrite [commonExpression.eval_scalar _ commonDomain]
  change _ = _
  rewrite [actual]
  change (⟨(2 + parameter time * 0) / (1 + parameter time * (1 + parameter time * 0)), 0⟩ : Canonical) *
    ⟨1 - 2 * time, 0⟩ = ⟨2 * ((1 - 2 * time) / (1 + parameter time)), 0⟩
  have denominatorReading : 1 + parameter time * (1 + parameter time * 0) = 1 + parameter time := by ring1
  rewrite [denominatorReading]
  apply Gaussian.Basic.ext <;>
    dsimp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;>
    simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- The same original program admits the genuine physical norm-radius logarithmic coefficient. -/
private theorem radius_admitted : program.Admits (fun time => radiusDifferential.tangent time / radius.point time) :=
  admitted.congr coefficient

/-- The true physical radius source has the same closed positive-line parameter chain. -/
private theorem physical_chain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    radiusDifferential.tangent time / radius.point time =
      commonExpression.eval ⟨parameter time, 0⟩ * ⟨1 - 2 * time, 0⟩ :=
  (coefficient time lower upper).symm.trans (chain time lower upper)

/-- Retain the actual radius source's completed output observation once. -/
private def output := program.output

/-- Retain the same original source's geometric observation once. -/
private def geometric := program.geometric

/-- Genuine positive-radius source admissions and the same finite primitive derive radial cancellation. -/
private def cancellation : Equivalence.NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name :=
  radius_admitted.closed_reparameterization_output_zero_ofObservations
    (source := common) (first := fun time => commonExpression.eval ⟨time, 0⟩) parameter (fun time => 1 - 2 * time)
    (by decide) inside 1 1 1 (by decide) (by decide) tangent_le displacement remainder physical_chain
    common_admitted output geometric rfl rfl

/-- The original norm-radius path is nonconstant, with both endpoints equal and a strictly different midpoint. -/
example : radius.point 0 = 1 ∧ radius.point 1 = 1 ∧ radius.point (1 / 2) = ⟨25 / 16, 0⟩ := by
  rewrite [radius_point, radius_point, radius_point]
  decide

/-- The same original physical derivative bank has a real logarithmic derivative on the complete retained unit cell. -/
private theorem logarithmic_real (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (differential.tangent time / curve.point time).im = 0 := by
  have positiveValue := positive time lower upper
  rewrite [point] at positiveValue
  have quotient := (Gaussian.RationalEmbedding.coordinate_div (1 - 2 * time)
    (1 + parameter time) positiveValue.ne').symm
  change (⟨1 - 2 * time, 0⟩ : Canonical) / ⟨1 + parameter time, 0⟩ =
    (⟨(1 - 2 * time) / (1 + parameter time), 0⟩ : Canonical) at quotient
  rewrite [tangent, point, quotient]
  rfl

/-- The genuine physical norm-radius coefficient is the conjugate trace of the same original logarithmic derivative. -/
private theorem trace_coefficient (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    radiusDifferential.tangent time / radius.point time =
      differential.tangent time / curve.point time +
        Canonical.conj (differential.tangent time / curve.point time) := by
  have defined : curve.denominatorAt time ≠ 0 := by rewrite [denominator]; decide
  have nonzero : curve.point time ≠ 0 := by
    intro zero
    have impossible := positive time lower upper
    rewrite [zero] at impossible
    exact (by decide : ¬ (0 : Rational) < 0) impossible
  have original := differential.logarithmic_normSq (conjugateDifferential.cast (by rfl))
    (radiusDifferential.cast radius_original) time defined nonzero
  rewrite [Differential.cast_tangent, ← radius_original] at original
  refine original.trans ?_
  apply Gaussian.Basic.ext <;>
    dsimp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im, Canonical.conj] <;> ring1

/-- Retain the actual physical logarithm source as the same original radius program's exact half scaling. -/
private def logarithmProgram := program.scale (⟨1 / 2, 0⟩ : Canonical)

/-- The retained scaled source genuinely admits the original physical curve's logarithmic derivative. -/
private theorem logarithm_admitted :
    logarithmProgram.Admits (fun time => differential.tangent time / curve.point time) := by
  refine (radius_admitted.scale (⟨1 / 2, 0⟩ : Canonical)).congr ?_
  intro time lower upper
  rewrite [trace_coefficient time lower upper]
  have real := logarithmic_real time lower upper
  apply Gaussian.Basic.ext
  · dsimp only [Gaussian.Basic.mul_re, Gaussian.Basic.add_re, Canonical.conj]
    calc
      _ = ((1 / 2 : Rational) * 2) * (differential.tangent time / curve.point time).re := by ring1
      _ = _ := by
        rewrite [show ((1 / 2 : Rational) * 2) = 1 by decide, Fraction.Field.one_mul]
        rfl
  · dsimp only [Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im, Canonical.conj]
    rewrite [real]
    ring1

/-- Retain the physical logarithm source's completed original output observation once. -/
private def logarithmOutput := logarithmProgram.output

/-- Retain the physical logarithm source's actual same-stage geometric observation once. -/
private def logarithmGeometric := logarithmProgram.geometric

/-- Materialize the original equal-stage source and conjugate-source sum once. -/
private def logarithmTrace := logarithmGeometric.add logarithmGeometric.conj

/-- Retain both actual output/source correspondences from the genuine physical norm-radius law once. -/
private def sourceComparisons :=
  logarithm_admitted.trace_outputs_ofObservations radius_admitted trace_coefficient
    logarithmGeometric geometric logarithmTrace logarithmOutput output rfl rfl rfl rfl rfl

/-- The same completed physical logarithm output realizes its retained original source samples. -/
private def logarithm_comparison : Equivalence.NamedEquivalent logarithmOutput.name
    (geometricNamed logarithmGeometric).name := sourceComparisons.1

/-- The same retained real trace compares with the original completed radius output. -/
private def trace_comparison : Equivalence.NamedEquivalent
    (geometricNamed logarithmTrace).name output.name := sourceComparisons.2

/-- The actual nonconstant closed physical logarithm source has zero real trace through genuine radial cancellation. -/
private def trace_cancellation : Equivalence.NamedEquivalent
    (geometricNamed logarithmTrace).name
      (CoherentNamed.Coherence.exact 0).name :=
  trace_comparison.trans cancellation

namespace Positive

open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Integration.Polynomial.Gaussian.Cell

/-- Retain the actual real-coordinate numerator table of the same original norm-radius curve. -/
private def numerator := Components.realPart radius.numerator

/-- Retain the actual real-coordinate denominator table of the same original norm-radius curve. -/
private def denominator := Components.realPart radius.denominator

/-- The retained physical norm-radius denominator is exactly one at every original parameter. -/
private theorem physical_denominator (time : Rational) : radius.denominatorAt time = 1 := by
  change (curve.mul curve.conjugate).denominatorAt time = 1
  rewrite [denominatorAt_mul, denominatorAt_conjugate, Radius.denominator]
  decide

/-- The same original scalar denominator projection reads the physical denominator coordinate. -/
private theorem denominator_reading (time : Rational) : denominator.eval time = 1 := by
  change (Components.realPart radius.denominator).eval time = _
  rewrite [Components.eval_realPart]
  change (radius.denominatorAt time).re = 1
  rewrite [physical_denominator]
  rfl

/-- The original numerator projection reads the actual norm-radius point using its genuine denominator domain. -/
private theorem numerator_reading (time : Rational) : numerator.eval time = (1 + parameter time) ^ 2 := by
  have retained := radius.numeratorAt_eq_point_mul_denominatorAt time
    (by rewrite [physical_denominator]; decide)
  rewrite [physical_denominator, radius_point, Gaussian.Basic.mul_one] at retained
  change (Components.realPart radius.numerator).eval time = _
  rewrite [Components.eval_realPart]
  exact congrArg Gaussian.Basic.re retained

/-- The original scalar quotient is the genuine squared radius at the same original parameter. -/
private theorem quotient_reading (time : Rational) :
    numerator.eval time / denominator.eval time = (1 + parameter time) ^ 2 := by
  rewrite [numerator_reading, denominator_reading, Fraction.Field.div_eq_mul_inv_direct,
    show (1 : Rational)⁻¹ = 1 by decide, Fraction.Field.mul_one_direct]
  rfl

/-- The same whole-cell physical positivity gives a genuine asymmetric interval for the actual norm-radius quotient. -/
private theorem range (time : Rational) (contained : Primitive.unitInterval.Contains time) :
    1 ≤ numerator.eval time / denominator.eval time ∧ numerator.eval time / denominator.eval time ≤ 4 := by
  rewrite [quotient_reading]
  have original := inside time contained.1 contained.2
  have lower : (1 : Rational) ≤ 1 + parameter time :=
    (show (1 : Rational) = 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl 1) original.1)
  have upper : 1 + parameter time ≤ 2 :=
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl 1) original.2).trans_eq (by decide)
  have nonnegative := (positive time contained.1 contained.2).le
  rewrite [point] at nonnegative
  constructor
  · have square := Arithmetic.mul_le_mul_direct lower lower (by decide : (0 : Rational) ≤ 1) nonnegative
    exact (show (1 : Rational) = 1 * 1 by decide).trans_le (square.trans_eq (by ring1))
  · have square := Arithmetic.mul_le_mul_direct upper upper nonnegative (by decide : (0 : Rational) ≤ 2)
    exact (show (1 + parameter time) ^ 2 = (1 + parameter time) * (1 + parameter time) by ring1).trans_le
      (square.trans_eq (by decide))

/-- Retain the genuine finite reciprocal of the same asymmetric physical radius-range width. -/
private def factor : Rational := 1 / (4 - 1)

/-- The original quotient reader supplies the shifted positive coordinate, without a replacement normalization owner. -/
private def normalized := Quotient.normalize numerator denominator Primitive.unitInterval (-1) factor

/-- Genuine physical whole-cell bounds put the retained original normalized coordinate in the unit interval. -/
private theorem normalized_inside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ normalized time ∧ normalized time ≤ 1 :=
  Quotient.normalize_between numerator denominator Primitive.unitInterval 1 4 factor (by decide) rfl range
    time lower upper

/-- The same normalized coordinate restores the original physical squared radius, including both equal endpoints. -/
private theorem restore (time : Rational) :
    1 + (4 - 1) * normalized time = (1 + parameter time) ^ 2 := by
  have original := Quotient.normalize_affine_restore numerator denominator Primitive.unitInterval 1 4 factor time
    (by decide) rfl
  have affine : Primitive.unitInterval.lower +
      (Primitive.unitInterval.upper - Primitive.unitInterval.lower) * time = time := by
    change (0 : Rational) + (1 - 0) * time = time
    ring1
  rewrite [affine, quotient_reading] at original
  exact original

/-- Retain the actual formal derivative table of the original radius numerator projection once. -/
private def numeratorDerivative := Purelib.Polynomial.Dense.Derivative.derivative numerator

/-- Retain the actual formal derivative table of the original radius denominator projection once. -/
private def denominatorDerivative := Purelib.Polynomial.Dense.Derivative.derivative denominator

/-- Retain all six original Horner/Taylor bounds on the same actual radius tables once. -/
private def values := Quotient.Values.ofPolynomials numerator denominator numeratorDerivative denominatorDerivative
  Primitive.unitInterval

/-- The actual original scalar denominator has a genuine whole-cell squared floor. -/
private theorem denominator_floor (time : Rational) (_contained : Primitive.unitInterval.Contains time) :
    1 ≤ denominator.eval time ^ 2 := by
  rewrite [denominator_reading]
  exact Fraction.Order.Basic.le_refl 1

/-- Read the actual normalized tangent from the same retained scalar derivative tables. -/
private def normalizedTangent := Quotient.normalizeTangent numerator denominator numeratorDerivative
  denominatorDerivative Primitive.unitInterval factor

/-- Retain the genuine normalized tangent budget from the same four original Horner objects once. -/
private def tangentBudget := factor ^ 2 * (Primitive.unitInterval.upper - Primitive.unitInterval.lower) ^ 2 *
  Quotient.tangentBound values.numeratorBounds values.denominatorBounds values.numeratorDerivativeBounds
    values.denominatorDerivativeBounds 1

/-- The original derivative tables and Horner objects bound the normalized tangent on the true unit cell. -/
private theorem normalized_tangent (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    normalizedTangent time ^ 2 ≤ tangentBudget :=
  Quotient.normalizeTangent_sq_le numerator denominator numeratorDerivative denominatorDerivative
    Primitive.unitInterval rfl rfl values.numeratorBounds values.denominatorBounds
    values.numeratorDerivativeBounds values.denominatorDerivativeBounds values.numeratorBounds_original
    values.denominatorBounds_original values.numeratorDerivativeBounds_original
    values.denominatorDerivativeBounds_original
    1 (by decide) denominator_floor factor time lower upper

/-- The genuine whole-cell tangent estimate proves the retained original budget is nonnegative. -/
private theorem tangent_nonnegative : 0 ≤ tangentBudget :=
  (Arithmetic.sq_nonneg_direct (normalizedTangent 0)).trans (normalized_tangent 0 (by decide) (by decide))

/-- Retain the genuine normalized secant budget from the same two original Horner objects once. -/
private def displacementBudget := factor ^ 2 * Quotient.differenceBound values.numeratorBounds
  values.denominatorBounds 1 * (Primitive.unitInterval.upper - Primitive.unitInterval.lower) ^ 2

/-- The actual quotient secants give the same retained positive map its true displacement estimate. -/
private theorem normalized_displacement (x y : Rational) (xLower : 0 ≤ x) (xUpper : x ≤ 1)
    (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
    (normalized x - normalized y) ^ 2 ≤ displacementBudget * (x - y) ^ 2 :=
  Quotient.normalize_sub_sq_le numerator denominator Primitive.unitInterval values.numeratorBounds
    values.denominatorBounds values.numeratorBounds_original values.denominatorBounds_original
    1 (by decide) denominator_floor (-1) factor x y xLower xUpper yLower yUpper

/-- Retain the genuine normalized Taylor remainder budget from the same six original finite bounds once. -/
private def remainderBudget := factor ^ 2 * Quotient.remainderBound values.numeratorBounds values.denominatorBounds
  values.numeratorDerivativeBounds values.denominatorDerivativeBounds
  values.numeratorTaylor values.denominatorTaylor 1 *
    (Primitive.unitInterval.upper - Primitive.unitInterval.lower) ^ 4

/-- The same original formal derivatives and Taylor objects bound the actual normalized map's fourth-order remainder. -/
private theorem normalized_remainder (x y : Rational) (xLower : 0 ≤ x) (xUpper : x ≤ 1)
    (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
    (normalized x - normalized y - normalizedTangent y * (x - y)) ^ 2 ≤ remainderBudget * (x - y) ^ 4 :=
  Quotient.normalize_remainder_sq_le numerator denominator numeratorDerivative denominatorDerivative
    Primitive.unitInterval rfl rfl values.numeratorBounds values.denominatorBounds
    values.numeratorDerivativeBounds values.denominatorDerivativeBounds values.numeratorBounds_original
    values.denominatorBounds_original values.numeratorDerivativeBounds_original
    values.denominatorDerivativeBounds_original
    values.numeratorTaylor values.denominatorTaylor values.numeratorTaylor_original values.denominatorTaylor_original
    1 (by decide) denominator_floor (-1) factor x y xLower xUpper yLower yUpper

/-- The genuine remainder estimate proves its same retained original budget is nonnegative. -/
private theorem remainder_nonnegative : 0 ≤ remainderBudget := by
  have original := normalized_remainder 1 0 (by decide) (by decide) (by decide) (by decide)
  change _ ≤ remainderBudget * (1 - 0 : Rational) ^ 4 at original
  rewrite [show (1 - 0 : Rational) ^ 4 = 1 by decide, Fraction.Field.mul_one_direct] at original
  exact (Arithmetic.sq_nonneg_direct _).trans original

/-- The same actual positive-radius map returns to its original coordinate, without a desired source identity. -/
private theorem closed : normalized 1 = normalized 0 := by
  dsimp only [normalized]
  rewrite [Quotient.normalize_eq, Quotient.normalize_eq]
  change factor * (numerator.eval 1 / denominator.eval 1 + -1) =
    factor * (numerator.eval 0 / denominator.eval 0 + -1)
  rewrite [quotient_reading, quotient_reading]
  decide

/-- The scalar radius derivative reads the same retained original product and conjugate differential banks. -/
private theorem numeratorDerivative_reading (time : Rational) :
    numeratorDerivative.eval time = 2 * (1 + parameter time) * (1 - 2 * time) := by
  have component := Components.realPart_derivative_eval radius.numerator time
  change numeratorDerivative.eval time =
    ((Dense.Gaussian.Derivative.derivative radius.numerator).eval (⟨time, 0⟩ : Canonical)).re at component
  rewrite [← radiusDifferential.numeratorDerivative_eq] at component
  have original : differential.numeratorDerivative.eval (⟨time, 0⟩ : Canonical) = ⟨1 - 2 * time, 0⟩ := by
    have table : differential.numeratorDerivative = ⟨[-2, 1]⟩ :=
      differential.numeratorDerivative_eq.trans (by decide)
    rewrite [table]
    change ((0 : Canonical) * ⟨time, 0⟩ + -2) * ⟨time, 0⟩ + 1 = _
    rewrite [Gaussian.Basic.zero_mul, Gaussian.Basic.zero_add,
      show (-2 : Canonical) = ⟨-2, 0⟩ by decide, show (1 : Canonical) = ⟨1, 0⟩ by decide]
    apply Gaussian.Basic.ext <;>
      dsimp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im] <;>
      ring1
  have product := differential.numerator_mul conjugateDifferential radiusDifferential time
  have conjugateDerivative := differential.numerator_conjugate conjugateDifferential time
  have conjugateNumerator : conjugated.numeratorAt time = Canonical.conj (curve.numeratorAt time) :=
    numeratorAt_conjugate curve time
  change differential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) = ⟨1 - 2 * time, 0⟩ at original
  refine component.trans ?_
  change (radiusDifferential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)).re = _
  rewrite [product, conjugateDerivative, original, conjugateNumerator, Radius.numerator]
  dsimp only [Gaussian.Basic.add_re, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Canonical.conj]
  ring1

/-- The original denominator product rule proves the same actual scalar denominator derivative is zero. -/
private theorem denominatorDerivative_reading (time : Rational) : denominatorDerivative.eval time = 0 := by
  have component := Components.realPart_derivative_eval radius.denominator time
  change denominatorDerivative.eval time =
    ((Dense.Gaussian.Derivative.derivative radius.denominator).eval (⟨time, 0⟩ : Canonical)).re at component
  rewrite [← radiusDifferential.denominatorDerivative_eq] at component
  have original : differential.denominatorDerivative.eval (⟨time, 0⟩ : Canonical) = 0 := by
    have table : differential.denominatorDerivative = ⟨[]⟩ :=
      differential.denominatorDerivative_eq.trans (by decide)
    rewrite [table]
    rfl
  have product := differential.denominator_mul conjugateDifferential radiusDifferential time
  have conjugateDerivative := differential.denominator_conjugate conjugateDifferential time
  change differential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) = 0 at original
  refine component.trans ?_
  change (radiusDifferential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)).re = _
  rewrite [product, conjugateDerivative, original,
    show Canonical.conj (0 : Canonical) = 0 from rfl, Gaussian.Basic.zero_mul,
    Gaussian.Basic.mul_zero, Gaussian.Basic.zero_add]
  rfl

/-- The genuine finite scalar quotient derivative reads the same original admitted norm-radius source coefficient. -/
private theorem source_scalar (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((denominator.eval time * numeratorDerivative.eval time -
      numerator.eval time * denominatorDerivative.eval time) / denominator.eval time ^ 2) /
      (numerator.eval time / denominator.eval time) =
      Rational.Evaluation.scalarEval time expression.numerator /
        Rational.Evaluation.scalarEval time expression.denominator := by
  have physicalPositive := positive time lower upper
  rewrite [point] at physicalPositive
  have numeratorReading : Rational.Evaluation.scalarEval time expression.numerator = 2 * (1 - 2 * time) := by
    change 2 + time * (-4 + time * 0) = _
    ring1
  have denominatorReading : Rational.Evaluation.scalarEval time expression.denominator = 1 + parameter time := by
    change 1 + time * (1 + time * (-1 + time * 0)) = _
    dsimp only [parameter]
    ring1
  have unitDivision (value : Rational) : value / 1 = value := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, show (1 : Rational)⁻¹ = 1 by decide]
    exact Fraction.Field.mul_one_direct value
  rewrite [denominator_reading, numerator_reading, numeratorDerivative_reading, denominatorDerivative_reading,
    numeratorReading, denominatorReading]
  have displaced : 1 * (2 * (1 + parameter time) * (1 - 2 * time)) - (1 + parameter time) ^ 2 * 0 =
      2 * (1 + parameter time) * (1 - 2 * time) := by ring1
  rewrite [displaced, show (1 : Rational) ^ 2 = 1 by decide, unitDivision, unitDivision]
  have squareNonzero : (1 + parameter time) ^ 2 ≠ 0 := by
    rewrite [pow_two]
    exact Fraction.Field.mul_ne_zero_direct physicalPositive.ne' physicalPositive.ne'
  apply Fraction.Field.mul_right_cancel_of_ne squareNonzero
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ squareNonzero]
  calc
    _ = (2 * (1 - 2 * time)) * (1 + parameter time) := by ring1
    _ = ((2 * (1 - 2 * time) / (1 + parameter time)) * (1 + parameter time)) *
        (1 + parameter time) := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ physicalPositive.ne']
      rfl
    _ = _ := by ring1

/-- Retain the positive affine reference coefficient for the same physical radius range. -/
private def referenceExpression : RationalPolynomial := ⟨Rational.Basic.constant 3, Rational.Basic.linear 1 3⟩

/-- Genuine whole-cell bounds certify the same positive affine logarithmic reference. -/
private theorem reference_bounds : RefinementProgram.RationalBounds referenceExpression 1 4 9 := by
  refine ⟨by decide, by decide, ?_⟩
  intro time lower upper
  change 1 ≤ 1 + time * (3 + time * 0) ∧ 1 + time * (3 + time * 0) ≤ 4 ∧ (3 + time * 0) ^ 2 ≤ 9
  have reading : 1 + time * (3 + time * 0) = 1 + 3 * time := by ring1
  rewrite [reading]
  refine ⟨(show (1 : Rational) = 1 + 0 by decide).trans_le
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl 1)
      (Arithmetic.mul_nonneg_direct (by decide) lower)),
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl 1)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct upper (by decide : (0 : Rational) ≤ 3))).trans_eq
        (by decide), ?_⟩
  exact (show (3 + time * 0) ^ 2 = (9 : Rational) by ring1).le

/-- Construct the same bounded positive reference program once, outside every stage and parameter callback. -/
private def reference := RefinementProgram.ofRational referenceExpression 1 4 9 reference_bounds

/-- The original finite reciprocal source genuinely admits its whole positive-line coefficient. -/
private theorem reference_admitted : reference.Admits (fun time => referenceExpression.eval ⟨time, 0⟩) :=
  RefinementProgram.ofRational_admits referenceExpression 1 4 9 reference_bounds

/-- The original positive normalized kernel and actual derivative tables derive the genuine source coefficient chain. -/
private theorem chain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    expression.eval ⟨time, 0⟩ = referenceExpression.eval ⟨normalized time, 0⟩ * ⟨normalizedTangent time, 0⟩ := by
  have original := Quotient.normalize_logarithmic numerator denominator numeratorDerivative denominatorDerivative
    Primitive.unitInterval 1 4 factor time (by decide) rfl
  have affine : Primitive.unitInterval.lower +
      (Primitive.unitInterval.upper - Primitive.unitInterval.lower) * time = time := by
    change (0 : Rational) + (1 - 0) * time = time
    ring1
  rewrite [affine] at original
  have width : Primitive.unitInterval.upper - Primitive.unitInterval.lower = (1 : Rational) := by decide
  rewrite [width, Fraction.Field.one_mul] at original
  have physical : (3 / (1 + 3 * normalized time)) * normalizedTangent time =
      Rational.Evaluation.scalarEval time expression.numerator /
        Rational.Evaluation.scalarEval time expression.denominator :=
    original.trans (source_scalar time lower upper)
  have sourceDomain := (bounds.1.trans_le (bounds.2.2 time lower upper).1).ne'
  have contained := normalized_inside time lower upper
  have referenceDomain := (reference_bounds.1.trans_le
    (reference_bounds.2.2 (normalized time) contained.1 contained.2).1).ne'
  rewrite [expression.eval_scalar time sourceDomain, referenceExpression.eval_scalar _ referenceDomain]
  apply Gaussian.Basic.ext
  · change _ = ((3 + normalized time * 0) / (1 + normalized time * (3 + normalized time * 0))) *
      normalizedTangent time - 0 * 0
    have numeratorReading : 3 + normalized time * 0 = (3 : Rational) := by ring1
    have denominatorReading : 1 + normalized time * (3 + normalized time * 0) = 1 + 3 * normalized time := by ring1
    rewrite [denominatorReading, numeratorReading]
    exact physical.symm.trans (by ring1)
  · change (0 : Rational) = _ * 0 + 0 * normalizedTangent time
    ring1

/-- The actual norm-radius source output cancels through the original six-cache positive normalized parameter.

The original physical radius program/output/geometric owners are adopted.
The genuine reference source, actual closed endpoints and retained finite
C1 bounds derive the comparison without a desired source identity.
-/
private def source_cancellation : Equivalence.NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name :=
  admitted.closed_reparameterization_output_zero_ofObservations
    (source := reference) (first := fun time => referenceExpression.eval ⟨time, 0⟩)
    normalized normalizedTangent closed normalized_inside tangentBudget displacementBudget remainderBudget
    tangent_nonnegative remainder_nonnegative normalized_tangent normalized_displacement normalized_remainder
    chain reference_admitted output geometric rfl rfl

/-- The same original physical logarithm trace cancels using the genuine normalized norm-radius primitive source. -/
private def trace_cancellation : Equivalence.NamedEquivalent
    (geometricNamed logarithmTrace).name (CoherentNamed.Coherence.exact 0).name :=
  trace_comparison.trans source_cancellation

/-- All-input scalar norm-radius laws read the same original physical and derivative banks. -/
private theorem scalar_trace (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((numeratorDerivative.eval time * denominator.eval time -
      numerator.eval time * denominatorDerivative.eval time) / denominator.eval time ^ 2) /
      (numerator.eval time / denominator.eval time) =
        2 * (differential.tangent time / curve.point time).re := by
  exact differential.normSq_coordinate_logarithmic (conjugateDifferential.cast (by rfl))
    (radiusDifferential.cast radius_original) numerator denominator numeratorDerivative denominatorDerivative
    (congrArg (fun value : RationalCurve => Components.realPart value.numerator) radius_original)
    (congrArg (fun value : RationalCurve => Components.realPart value.denominator) radius_original)
    rfl rfl time (by rewrite [Radius.denominator]; decide) (by
      intro zero
      exact (positive time lower upper).ne' (congrArg Gaussian.Basic.re zero))

/-- The actual scalar normalization derives the physical complex source's conjugate-trace chain. -/
private theorem trace_chain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    differential.tangent time / curve.point time + Canonical.conj (differential.tangent time / curve.point time) =
      referenceExpression.eval ⟨normalized time, 0⟩ * ⟨normalizedTangent time, 0⟩ := by
  have original := Quotient.normalize_logarithmic numerator denominator numeratorDerivative denominatorDerivative
    Primitive.unitInterval 1 4 factor time (by decide) rfl
  have affine : Primitive.unitInterval.lower +
      (Primitive.unitInterval.upper - Primitive.unitInterval.lower) * time = time := by
    change (0 : Rational) + (1 - 0) * time = time
    ring1
  rewrite [affine] at original
  have width : Primitive.unitInterval.upper - Primitive.unitInterval.lower = (1 : Rational) := by decide
  rewrite [width, Fraction.Field.one_mul] at original
  have order : (denominator.eval time * numeratorDerivative.eval time -
      numerator.eval time * denominatorDerivative.eval time) / denominator.eval time ^ 2 =
      (numeratorDerivative.eval time * denominator.eval time -
        numerator.eval time * denominatorDerivative.eval time) / denominator.eval time ^ 2 := by
    apply congrArg (fun value : Rational => value / denominator.eval time ^ 2)
    ring1
  have physical : (3 / (1 + 3 * normalized time)) * normalizedTangent time =
      2 * (differential.tangent time / curve.point time).re :=
    original.trans ((congrArg (fun value : Rational =>
    value / (numerator.eval time / denominator.eval time)) order).trans (scalar_trace time lower upper))
  have contained := normalized_inside time lower upper
  have referenceDomain := (reference_bounds.1.trans_le
    (reference_bounds.2.2 (normalized time) contained.1 contained.2).1).ne'
  rewrite [referenceExpression.eval_scalar _ referenceDomain]
  apply Gaussian.Basic.ext
  · change (differential.tangent time / curve.point time).re +
      (differential.tangent time / curve.point time).re =
      ((3 + normalized time * 0) / (1 + normalized time * (3 + normalized time * 0))) *
      normalizedTangent time - 0 * 0
    have numeratorReading : 3 + normalized time * 0 = (3 : Rational) := by ring1
    have denominatorReading : 1 + normalized time * (3 + normalized time * 0) = 1 + 3 * normalized time := by ring1
    rewrite [denominatorReading, numeratorReading]
    exact (show _ = 2 * (differential.tangent time / curve.point time).re by ring1).trans
      (physical.symm.trans (by ring1))
  · change (differential.tangent time / curve.point time).im +
      -(differential.tangent time / curve.point time).im = _ * 0 + 0 * normalizedTangent time
    ring1

/-- The same original logarithm output and trace use the radial primitive without another source program. -/
private def directTraceComparisons := logarithm_admitted.trace_closed_reparameterization_outputs_ofObservations
  reference_admitted normalized normalizedTangent closed normalized_inside
  tangentBudget displacementBudget remainderBudget
  tangent_nonnegative remainder_nonnegative normalized_tangent normalized_displacement normalized_remainder trace_chain
  logarithmGeometric logarithmTrace logarithmOutput rfl rfl rfl

/-- The retained logarithm trace cancels by its original complex-source admission and actual normalized radius. -/
private def direct_trace_cancellation : Equivalence.NamedEquivalent
    (geometricNamed logarithmTrace).name (CoherentNamed.Coherence.exact 0).name :=
  directTraceComparisons.2

end Positive

end Radius

end Fold

namespace NegativeDenominator

open Purelib.Data.Rat.Geometric
open Purelib.Polynomial.Ascending
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- Retain a genuine nonzero coefficient with a strictly negative varying original denominator. -/
private def source : RationalPolynomial := ⟨⟨[-1]⟩, ⟨[-2, -1]⟩⟩

/-- The actual original numerator reads minus one at every parameter. -/
private theorem numerator (time : Rational) : Rational.Evaluation.scalarEval time source.numerator = -1 := by
  change -1 + time * 0 = (-1 : Rational)
  ring1

/-- The actual original denominator reads its strictly negative affine formula. -/
private theorem denominator (time : Rational) :
    Rational.Evaluation.scalarEval time source.denominator = -(2 + time) := by
  change -2 + time * (-1 + time * 0) = -(2 + time)
  ring1

/-- The original scalar denominator is genuinely negative on the complete unit cell. -/
private theorem negative (time : Rational) (lower : 0 ≤ time) :
    Rational.Evaluation.scalarEval time source.denominator < 0 := by
  have positive : 0 < 2 + time :=
    ((by decide : (0 : Rational) < 2).trans_eq (show (2 : Rational) = 2 + 0 by ring1)).trans_le
      (Arithmetic.add_le_add_direct (Purelib.Data.Rat.Fraction.Order.Basic.le_refl (2 : Rational)) lower)
  rewrite [denominator]
  exact (Arithmetic.neg_lt_neg_direct positive).trans_eq (by ring1)

/-- Genuine squared bounds retain both original numerator and signed denominator tables. -/
private theorem squared (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    4 ≤ (Rational.Evaluation.scalarEval time source.denominator) ^ 2 ∧
      (Rational.Evaluation.scalarEval time source.denominator) ^ 2 ≤ 9 ∧
      (Rational.Evaluation.scalarEval time source.numerator) ^ 2 ≤ 1 := by
  have first : (2 : Rational) ≤ 2 + time :=
    (show (2 : Rational) = 2 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Purelib.Data.Rat.Fraction.Order.Basic.le_refl _) lower)
  have last : 2 + time ≤ (3 : Rational) :=
    (Arithmetic.add_le_add_direct (Purelib.Data.Rat.Fraction.Order.Basic.le_refl _) upper).trans_eq (by decide)
  rewrite [denominator, numerator, show (-(2 + time)) ^ 2 = (2 + time) ^ 2 by ring1]
  exact ⟨(Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 2) first 2),
    Arithmetic.pow_le_pow_direct ((by decide : (0 : Rational) ≤ 2).trans first) last 2, by decide⟩

/-- Materialize the original numerator-times-denominator and squared-denominator realization once. -/
private def expression := source.squareDenominator

/-- Genuine original squared bounds certify the same retained positive realization. -/
private theorem bounds : RefinementProgram.RationalBounds expression 4 9 9 := by
  have actual := RefinementProgram.RationalBounds.squareDenominator source 4 9 1 (by decide) (by decide) squared
  rewrite [Fraction.Field.one_mul] at actual
  exact actual

/-- Cache the same actual denominator upper inverse once. -/
private def reciprocal : Rational := (9 : Rational)⁻¹

/-- Cache the actual normalized numerator using that original retained inverse. -/
private def scaledNumerator := Rational.Basic.scale reciprocal expression.numerator

/-- Cache the actual squared-denominator residual once. -/
private def residual := Rational.Reciprocal.residual expression.denominator reciprocal

/-- Cache the genuine finite schedule from the same original squared-floor bounds. -/
private def block := Contraction.block 4 9

/-- The original rational factory adopts the same positive expression and every actual retained cache. -/
private def program := RefinementProgram.ofRationalCaches expression 4 9 9 reciprocal bounds rfl
  scaledNumerator residual rfl rfl block rfl

/-- Genuine construction admits the original negative-denominator coefficient without a desired admission premise. -/
private theorem admitted : program.Admits (fun time => source.eval ⟨time, 0⟩) := by
  have actual := RefinementProgram.ofRationalCaches_admits expression 4 9 9 reciprocal bounds rfl
    scaledNumerator residual rfl rfl block rfl
  exact actual.squareDenominator rfl (by
    intro time lower upper
    exact expression.defined_scalar time (bounds.1.trans_le (bounds.2.2 time lower upper).1).ne')

/-- The actual original coefficient is nonzero already at its initial parameter. -/
private theorem nonzero : source.eval (⟨0, 0⟩ : Canonical) ≠ 0 := by
  rewrite [source.eval_scalar 0 ((negative 0 (by decide)).ne), numerator, denominator]
  decide

/-- Retain the original completed output and its independent geometric view once. -/
private def output := program.output

/-- Retain the original same-stage geometric observation once. -/
private def geometric := program.geometric

/-- The genuine nonzero signed source uses both retained observations without an output or program replay. -/
private def meaning := Purelib.Integration.Program.Comparison.output_equivalent_geometric_ofObservations
  program output geometric rfl rfl

end NegativeDenominator

end TestPurelib.Integration.Reparameterization
