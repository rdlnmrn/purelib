module

import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
import Purelib.Integration.Program.Gaussian.Rational
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Tactic.Ring
meta import Purelib.Polynomial.Ascending.Rational.Reciprocal.Integer

/-!
# Actual varying-curl Stokes on a nonunit original box

The original one-form is ((x+y)/(1+x)) dx + (xy/(1+x)) dy on
[0,1]×[0,2]. Its original coordinate partials give a nonconstant curl.
One original finite prefix is shared by both coefficient tables at each
stage. Four independent rational source programs retain their physical
directions and derive the operational boundary comparison.
-/

namespace TestPurelib.RationalFunctions.RationalBoxStokes

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Rational.Evaluation (scalarEval)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Gaussian

/-- Retain the actual nonunit box and its original constructive endpoint order. -/
private def box : Box := ⟨0, 1, 0, 2, by decide, by decide⟩

/-- Both original quotients adopt this same actual varying denominator table. -/
private def denominator : Sparse Rational 2 := Sparse.add (Sparse.constant 1) (Sparse.atom 0)

/-- The actual horizontal coefficient retains its original numerator and shared denominator. -/
private def first : RationalFunction 2 := ⟨Sparse.add (Sparse.atom 0) (Sparse.atom 1), denominator⟩

/-- The actual vertical coefficient retains its different numerator and same original denominator. -/
private def second : RationalFunction 2 := ⟨Sparse.mul (Sparse.atom 0) (Sparse.atom 1), denominator⟩

/-- The actual original ordered coefficient bank retains both original quotient occurrences. -/
private def forms : VectorData (RationalFunction 2) 2 := .cons first (.cons second .nil)

/-- The original point supplies the actual finite coordinate environment. -/
private def environment (point : Canonical) (component : Fin 2) : Rational :=
  if component.val = 0 then point.re else point.im

/-- Both genuine original coordinate partial records are computed once before producing models. -/
private def partials : VectorData (RationalFunction 2) 2 :=
  .cons (first.derivative 1) (.cons (second.derivative 0) .nil)

/-- The retained original partial bank has exactly the coefficient and coordinate owners of the original curl. -/
private theorem partials_eq : Family.CurlPartials forms partials := ⟨rfl, rfl⟩

/-- Retain the actual original rational curl expression made from those same supplied original partials. -/
private def density := RationalFunction.sub (partials.get 1) (partials.get 0)

/-- The original denominator reads one plus the actual first box coordinate. -/
private theorem denominator_value (point : Canonical) : denominator.eval (environment point) = 1 + point.re := by
  dsimp only [denominator]
  rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
  rfl

/-- The first original numerator reads the same sum of the original two box coordinates. -/
private theorem first_numerator (point : Canonical) :
    first.numerator.eval (environment point) = point.re + point.im := by
  change (Sparse.add (Sparse.atom 0) (Sparse.atom 1)).eval (environment point) = _
  rewrite [Sparse.eval_add, Sparse.eval_atom, Sparse.eval_atom]
  rfl

/-- The second original numerator reads the same original coordinate product. -/
private theorem second_numerator (point : Canonical) :
    second.numerator.eval (environment point) = point.re * point.im := by
  change (Sparse.mul (Sparse.atom 0) (Sparse.atom 1)).eval (environment point) = _
  rewrite [Sparse.eval_mul, Sparse.eval_atom, Sparse.eval_atom]
  rfl

/-- Each actual coordinate atom has its genuine original coordinate partial reading. -/
private theorem atom_partial (point : Canonical) (axis direction : Fin 2) :
    ((Sparse.atom axis : Sparse Rational 2).derivative direction).eval (environment point) =
      if axis = direction then 1 else 0 :=
  (RationalFunction.derivative_eval_ofPolynomial direction (environment point) (Sparse.atom axis)).symm.trans
    (RationalFunction.derivative_eval_coordinate (environment point) axis direction)

/-- The actual original horizontal numerator's second partial reads one. -/
private theorem first_partial (point : Canonical) :
    (first.numerator.derivative 1).eval (environment point) = 1 := by
  change ((Sparse.add (Sparse.atom 0) (Sparse.atom 1)).derivative 1).eval (environment point) = _
  rewrite [Sparse.eval_partial_add, atom_partial, atom_partial]
  decide

/-- The actual original vertical numerator's first partial reads the same original ordinate. -/
private theorem second_partial (point : Canonical) :
    (second.numerator.derivative 0).eval (environment point) = point.im := by
  change ((Sparse.mul (Sparse.atom 0) (Sparse.atom 1)).derivative 0).eval (environment point) = _
  rewrite [Sparse.eval_partial_mul, atom_partial, atom_partial, Sparse.eval_atom, Sparse.eval_atom]
  change (1 : Rational) * point.im + point.re * 0 = point.im
  ring1

/-- The genuine original denominator partials retain zero in the second coordinate and one in the first. -/
private theorem denominator_partial (point : Canonical) (direction : Fin 2) :
    (denominator.derivative direction).eval (environment point) = if direction = 0 then 1 else 0 := by
  dsimp only [denominator]
  rewrite [Sparse.eval_partial_add, Sparse.eval_partial_constant, atom_partial]
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases positions direction with rfl | rfl <;> decide

/-- True whole-box coordinate inequalities bound both retained numerator squares and the shared denominator square. -/
private theorem point_bounds (point : Canonical) (inside : box.Contains point) :
    1 ≤ denominator.eval (environment point) ^ 2 ∧ denominator.eval (environment point) ^ 2 ≤ 4 ∧
      (point.re + point.im) ^ 2 ≤ 9 ∧ (point.re * point.im) ^ 2 ≤ 4 ∧ point.im ^ 2 ≤ 4 := by
  have dLower : (1 : Rational) ≤ 1 + point.re := by
    calc
      _ = (1 : Rational) + 0 := by ring1
      _ ≤ _ := Arithmetic.add_le_add_direct (Basic.le_refl _) inside.1
  have dUpper : 1 + point.re ≤ (2 : Rational) :=
    (Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) inside.2.1).trans_eq (by decide)
  have firstLower : (0 : Rational) ≤ point.re + point.im := by
    calc
      _ = (0 : Rational) + 0 := by ring1
      _ ≤ _ := Arithmetic.add_le_add_direct inside.1 inside.2.2.1
  have firstUpper : point.re + point.im ≤ (3 : Rational) :=
    (Arithmetic.add_le_add_direct inside.2.1 inside.2.2.2).trans_eq (by decide)
  have secondLower := Arithmetic.mul_nonneg_direct inside.1 inside.2.2.1
  have secondUpper : point.re * point.im ≤ (2 : Rational) :=
    (Arithmetic.mul_le_mul_direct inside.2.1 inside.2.2.2 inside.2.2.1 (by decide)).trans_eq (by decide)
  rewrite [denominator_value]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide) dLower 2)
  · exact (Arithmetic.pow_le_pow_direct ((by decide : (0 : Rational) ≤ 1).trans dLower) dUpper 2).trans_eq (by decide)
  · exact (Arithmetic.pow_le_pow_direct firstLower firstUpper 2).trans_eq (by decide)
  · exact (Arithmetic.pow_le_pow_direct secondLower secondUpper 2).trans_eq (by decide)
  · exact (Arithmetic.pow_le_pow_direct inside.2.2.1 inside.2.2.2 2).trans_eq (by decide)

/-- Retain the true original horizontal coefficient's five scalar bounds in their original order. -/
private def firstData : VectorData Rational 5 := .cons 1 (.cons 4 (.cons 9 (.cons 1 (.cons 0 .nil))))

/-- Retain the different true original vertical coefficient and first-partial bounds. -/
private def secondData : VectorData Rational 5 := .cons 1 (.cons 4 (.cons 4 (.cons 4 (.cons 1 .nil))))

/-- Both actual original bound banks remain stored as an ordered vector. -/
private def data : VectorData (VectorData Rational 5) 2 := .cons firstData (.cons secondData .nil)

/-- True original whole-box readings establish the five bounds for both retained coefficient owners. -/
private theorem bounds : Family.ReciprocalBounds box forms data := by
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro point inside
    have actual := point_bounds point inside
    change 1 ≤ denominator.eval (environment point) ^ 2 ∧ denominator.eval (environment point) ^ 2 ≤ 4 ∧
      first.numerator.eval (environment point) ^ 2 ≤ 9 ∧
      (first.numerator.derivative 1).eval (environment point) ^ 2 ≤ 1 ∧
      (denominator.derivative 1).eval (environment point) ^ 2 ≤ 0
    rewrite [first_numerator, first_partial, denominator_partial]
    exact ⟨actual.1, actual.2.1, actual.2.2.1, by decide, by decide⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro point inside
    have actual := point_bounds point inside
    change 1 ≤ denominator.eval (environment point) ^ 2 ∧ denominator.eval (environment point) ^ 2 ≤ 4 ∧
      second.numerator.eval (environment point) ^ 2 ≤ 4 ∧
      (second.numerator.derivative 0).eval (environment point) ^ 2 ≤ 4 ∧
      (denominator.derivative 0).eval (environment point) ^ 2 ≤ 1
    rewrite [second_numerator, second_partial, denominator_partial]
    exact ⟨actual.1, actual.2.1, actual.2.2.2.1, actual.2.2.2.2, by decide⟩

/-- Compute the shared original complement once before constructing any model stage. -/
private def parameter := Reciprocal.parameter first 4

/-- Compute the actual first original numerator factor once. -/
private def firstFactor := Reciprocal.scaledNumerator first 4

/-- Compute the actual second original numerator factor once, retaining its different numerator owner. -/
private def secondFactor := Reciprocal.scaledNumerator second 4

/-- Retain both original parameter occurrences as references to the same genuinely shared denominator cache. -/
private def parameters : VectorData (Sparse Rational 2) 2 := .cons parameter (.cons parameter .nil)

/-- Retain both distinct original numerator-factor caches in their actual coefficient order. -/
private def numerators : VectorData (Sparse Rational 2) 2 := .cons firstFactor (.cons secondFactor .nil)

/-- Both parameter occurrences adopt exactly their original coefficient's denominator cache. -/
private theorem parameter_eq (direction : Fin 2) : parameters.get direction =
    Reciprocal.parameter (forms.get direction) ((data.get direction).get 1) := by
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases positions direction with rfl | rfl <;> rfl

/-- Both numerator occurrences adopt their exact original retained factor. -/
private theorem numerator_eq (direction : Fin 2) : numerators.get direction =
    Reciprocal.scaledNumerator (forms.get direction) ((data.get direction).get 1) := by
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases positions direction with rfl | rfl <;> rfl

/-- Compute the true shared original contraction block once. -/
private def block := Geometric.Contraction.block (firstData.get 0) (firstData.get 1)

/-- Compute one genuine finite prefix and both actual original coefficient models at the same retained stage. -/
private def tables (stage : Nat) : VectorData (Sparse Rational 2) 2 :=
  let summation := Sparse.Geometric.sum parameter (block * (2 * stage + 2))
  let horizontal := Sparse.mul firstFactor summation
  let vertical := Sparse.mul secondFactor summation
  .cons horizontal (.cons vertical .nil)

/-- The horizontal model is the first actual retained table at the same original stage. -/
private def horizontal (stage : Nat) := (tables stage).get 0

/-- The vertical model is the second actual retained table at the same original stage. -/
private def vertical (stage : Nat) := (tables stage).get 1

/-- Both stage tables have the exact original cache/schedule provenance required by the reciprocal soundness laws. -/
private theorem models : Family.ReciprocalModels forms data parameters numerators parameter_eq numerator_eq
    horizontal vertical := by
  constructor <;> intro stage <;> rfl

/-- Retain the four actual polynomial side restrictions after computing the original model-table pair once. -/
private def boundaries (stage : Nat) : PolynomialBoundary box (horizontal stage) (vertical stage) :=
  let original := tables stage
  PolynomialBoundary.ofPolynomials box (original.get 0) (original.get 1)

/-- The genuine original rational curl is nonconstant, already on two actual original box points. -/
theorem density_origin : density.eval (environment ⟨0, 0⟩) = -1 := by decide

/-- The original interior density reading differs from the original origin reading. -/
theorem density_middle : density.eval (environment ⟨1 / 2, 1⟩) = -2 / 9 := by decide

/-- The independent original bottom source retains the exact unit-coordinate quotient for the physical lower edge. -/
private def bottomExpression : RationalPolynomial := ⟨⟨[0, 1]⟩, ⟨[1, 1]⟩⟩

/-- The independent original right source retains its true height-two displacement. -/
private def rightExpression : RationalPolynomial := ⟨⟨[0, 2]⟩, ⟨[1]⟩⟩

/-- The independent original top quotient retains its true descending direction. -/
private def topExpression : RationalPolynomial := ⟨⟨[-3, 1]⟩, ⟨[2, -1]⟩⟩

/-- The independent original left source retains the actual zero contraction on its original side. -/
private def leftExpression : RationalPolynomial := ⟨⟨[]⟩, ⟨[1]⟩⟩

/-- The actual bottom source numerator and denominator retain their original scalar readings. -/
private theorem bottom_readings (time : Rational) :
    scalarEval time bottomExpression.numerator = time ∧
      scalarEval time bottomExpression.denominator = 1 + time := by
  constructor
  · change 0 + time * (1 + time * 0) = time
    ring1
  · change 1 + time * (1 + time * 0) = 1 + time
    ring1

/-- The actual height-two source keeps its original displaced linear numerator and unit denominator. -/
private theorem right_readings (time : Rational) :
    scalarEval time rightExpression.numerator = 2 * time ∧
      scalarEval time rightExpression.denominator = 1 := by
  constructor
  · change 0 + time * (2 + time * 0) = 2 * time
    ring1
  · change 1 + time * 0 = 1
    ring1

/-- The actual descending source retains its original signed numerator and positive whole-cell denominator. -/
private theorem top_readings (time : Rational) :
    scalarEval time topExpression.numerator = time - 3 ∧
      scalarEval time topExpression.denominator = 2 - time := by
  constructor
  · change -3 + time * (1 + time * 0) = time - 3
    ring1
  · change 2 + time * (-1 + time * 0) = 2 - time
    ring1

/-- The actual left source retains both its empty original numerator and unit original denominator. -/
private theorem left_readings (time : Rational) :
    scalarEval time leftExpression.numerator = 0 ∧
      scalarEval time leftExpression.denominator = 1 := by
  constructor
  · rfl
  · change 1 + time * 0 = 1
    ring1

/-- Genuine whole-unit scalar inequalities certify the independent original bottom source. -/
private theorem bottom_bounds : RefinementProgram.RationalBounds bottomExpression 1 2 1 := by
  refine ⟨by decide, by decide, ?_⟩
  intro time lower upper
  rewrite [(bottom_readings time).1, (bottom_readings time).2]
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = (1 : Rational) + 0 := by ring1
      _ ≤ _ := Arithmetic.add_le_add_direct (Basic.le_refl _) lower
  · exact (Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) upper).trans_eq (by decide)
  · exact (Arithmetic.pow_le_pow_direct lower upper 2).trans_eq (by decide)

/-- Genuine height-two coefficient inequalities certify the independent original right source. -/
private theorem right_bounds : RefinementProgram.RationalBounds rightExpression 1 1 4 := by
  refine ⟨by decide, by decide, ?_⟩
  intro time lower upper
  rewrite [(right_readings time).1, (right_readings time).2]
  refine ⟨Basic.le_refl _, Basic.le_refl _, ?_⟩
  have positive := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) lower
  have bounded := (Arithmetic.mul_le_mul_of_nonneg_left_direct upper (by decide : (0 : Rational) ≤ 2)).trans_eq
    (show (2 : Rational) * 1 = 2 by decide)
  exact (Arithmetic.pow_le_pow_direct positive bounded 2).trans_eq (by decide)

/-- Genuine whole-unit bounds certify the original descending top quotient without sampling its denominator. -/
private theorem top_bounds : RefinementProgram.RationalBounds topExpression 1 2 9 := by
  refine ⟨by decide, by decide, ?_⟩
  intro time lower upper
  rewrite [(top_readings time).1, (top_readings time).2]
  refine ⟨?_, ?_, ?_⟩
  · exact (show (1 : Rational) = 2 - 1 by decide).trans_le (Arithmetic.sub_le_sub_left_direct upper 2)
  · exact (Arithmetic.sub_le_sub_left_direct lower 2).trans_eq (by ring1)
  · have nonnegative : (0 : Rational) ≤ 3 - time :=
      Arithmetic.sub_nonneg_direct (upper.trans (by decide : (1 : Rational) ≤ 3))
    have bounded : 3 - time ≤ (3 : Rational) :=
      (Arithmetic.sub_le_sub_left_direct lower 3).trans_eq (by ring1)
    calc
      _ = (3 - time) ^ 2 := by ring1
      _ ≤ (3 : Rational) ^ 2 := Arithmetic.pow_le_pow_direct nonnegative bounded 2
      _ = _ := by decide

/-- The independent original left quotient has a genuine unit denominator and exact zero numerator throughout the
cell.
-/
private theorem left_bounds : RefinementProgram.RationalBounds leftExpression 1 1 0 := by
  refine ⟨by decide, by decide, ?_⟩
  intro time _ _
  rewrite [(left_readings time).1, (left_readings time).2]
  exact ⟨Basic.le_refl _, Basic.le_refl _, by decide⟩

/-- The horizontal original quotient has its actual whole-coordinate rational value. -/
private theorem first_value (point : Canonical) :
    first.eval (environment point) = (point.re + point.im) / (1 + point.re) := by
  change first.numerator.eval (environment point) / denominator.eval (environment point) = _
  rewrite [first_numerator, denominator_value]
  rfl

/-- The vertical original quotient has its actual whole-coordinate rational value. -/
private theorem second_value (point : Canonical) :
    second.eval (environment point) = (point.re * point.im) / (1 + point.re) := by
  change second.numerator.eval (environment point) / denominator.eval (environment point) = _
  rewrite [second_numerator, denominator_value]
  rfl

/-- The independent bottom source reads the actual original horizontal contraction on its full original side. -/
private theorem bottom_physical (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    bottomExpression.eval ⟨time, 0⟩ = bottomCoefficient box first time := by
  have positive := (by decide : (0 : Rational) < 1).trans_le (bottom_bounds.2.2 time lower upper).1
  rewrite [bottomExpression.eval_scalar time positive.ne', (bottom_readings time).1, (bottom_readings time).2]
  change (⟨time / (1 + time), 0⟩ : Canonical) =
    ⟨(1 - 0) * first.eval (environment ⟨0 + time * (1 - 0), 0⟩), 0⟩
  have point : (⟨0 + time * (1 - 0), 0⟩ : Canonical) = ⟨time, 0⟩ := by
    apply Canonical.ext
    · change 0 + time * (1 - 0) = time
      ring1
    · rfl
  rewrite [point, first_value]
  apply Canonical.ext
  · change time * (1 + time)⁻¹ = (1 - 0) * ((time + 0) * (1 + time)⁻¹)
    ring1
  · rfl

/-- The independent right source reads the true height-two original vertical contraction. -/
private theorem right_physical (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    rightExpression.eval ⟨time, 0⟩ = rightCoefficient box second time := by
  have positive := (by decide : (0 : Rational) < 1).trans_le (right_bounds.2.2 time lower upper).1
  rewrite [rightExpression.eval_scalar time positive.ne', (right_readings time).1, (right_readings time).2]
  change (⟨(2 * time) / 1, 0⟩ : Canonical) =
    ⟨(2 - 0) * second.eval (environment ⟨1, 0 + time * (2 - 0)⟩), 0⟩
  have point : (⟨1, 0 + time * (2 - 0)⟩ : Canonical) = ⟨1, 2 * time⟩ := by
    apply Canonical.ext
    · rfl
    · change 0 + time * (2 - 0) = 2 * time
      ring1
  rewrite [point, second_value]
  apply Canonical.ext
  · change (2 * time) / 1 = (2 - 0) * ((1 * (2 * time)) / (1 + 1))
    rewrite [show (1 : Rational) + 1 = 2 by decide]
    change (2 * time) * (1 : Rational)⁻¹ = (2 - 0) * ((1 * (2 * time)) * (2 : Rational)⁻¹)
    rewrite [show (1 : Rational)⁻¹ = 1 by decide]
    calc
      _ = (2 * time) * ((2 : Rational) * (2 : Rational)⁻¹) := by
        rewrite [show (2 : Rational) * (2 : Rational)⁻¹ = 1 by decide]
        ring1
      _ = _ := by ring1
  · rfl

/-- The original descending source reads the same original form with its actual negative side displacement. -/
private theorem top_physical (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    topExpression.eval ⟨time, 0⟩ = topCoefficient box first time := by
  have positive := (by decide : (0 : Rational) < 1).trans_le (top_bounds.2.2 time lower upper).1
  rewrite [topExpression.eval_scalar time positive.ne', (top_readings time).1, (top_readings time).2]
  change (⟨(time - 3) / (2 - time), 0⟩ : Canonical) =
    ⟨(0 - 1) * first.eval (environment ⟨1 + time * (0 - 1), 2⟩), 0⟩
  rewrite [first_value]
  apply Canonical.ext
  · change (time - 3) / (2 - time) =
      (0 - 1) * ((1 + time * (0 - 1) + 2) / (1 + (1 + time * (0 - 1))))
    rewrite [show (1 : Rational) + (1 + time * (0 - 1)) = 2 - time by ring1]
    change (time - 3) * (2 - time)⁻¹ = (0 - 1) * ((1 + time * (0 - 1) + 2) * (2 - time)⁻¹)
    ring1
  · rfl

/-- The independent left source reads the actual zero original vertical coefficient on its descending original side. -/
private theorem left_physical (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    leftExpression.eval ⟨time, 0⟩ = leftCoefficient box second time := by
  have positive := (by decide : (0 : Rational) < 1).trans_le (left_bounds.2.2 time lower upper).1
  rewrite [leftExpression.eval_scalar time positive.ne', (left_readings time).1, (left_readings time).2]
  change (⟨0 / 1, 0⟩ : Canonical) =
    ⟨(0 - 2) * second.eval (environment ⟨0, 2 + time * (0 - 2)⟩), 0⟩
  rewrite [second_value]
  apply Canonical.ext
  · change (0 : Rational) * (1 : Rational)⁻¹ =
      (0 - 2) * ((0 * (2 + time * (0 - 2))) * (1 + 0)⁻¹)
    ring1
  · rfl

/-- Construct the bottom source from its same original quotient and genuine whole-cell data. -/
private def bottomProgram := RefinementProgram.ofRational bottomExpression 1 2 1 bottom_bounds

/-- Construct the right source independently from its original height-two quotient and bounds. -/
private def rightProgram := RefinementProgram.ofRational rightExpression 1 1 4 right_bounds

/-- Construct the descending top source independently with its original signed quotient and whole-cell bounds. -/
private def topProgram := RefinementProgram.ofRational topExpression 1 2 9 top_bounds

/-- Construct the fourth actual original source from its own retained zero-numerator quotient and bounds. -/
private def leftProgram := RefinementProgram.ofRational leftExpression 1 1 0 left_bounds

/-- Retain all four actual independent program objects in their original physical boundary order. -/
private def programs : VectorData RefinementProgram 4 :=
  .cons bottomProgram (.cons rightProgram (.cons topProgram (.cons leftProgram .nil)))

/-- Actual original bottom source admission follows from its true coefficient readback. -/
private theorem bottom_admitted : (programs.get 0).Admits (bottomCoefficient box (forms.get 0)) :=
  (RefinementProgram.ofRational_admits bottomExpression 1 2 1 bottom_bounds).congr bottom_physical

/-- Actual original right source admission retains the full height-two displacement. -/
private theorem right_admitted : (programs.get 1).Admits (rightCoefficient box (forms.get 1)) :=
  (RefinementProgram.ofRational_admits rightExpression 1 1 4 right_bounds).congr right_physical

/-- Actual descending top admission follows from its true original numerator and denominator readings. -/
private theorem top_admitted : (programs.get 2).Admits (topCoefficient box (forms.get 0)) :=
  (RefinementProgram.ofRational_admits topExpression 1 2 9 top_bounds).congr top_physical

/-- Actual descending left admission retains its own original program and its exact physical zero reading. -/
private theorem left_admitted : (programs.get 3).Admits (leftCoefficient box (forms.get 1)) :=
  (RefinementProgram.ofRational_admits leftExpression 1 1 0 left_bounds).congr left_physical

/-- The genuine actual model curl derives the same original boundary family's finite sample coherence. -/
private theorem coherent : Family.Coherent boundaries (Family.reciprocalProgramScale box data) :=
  Family.reciprocal_coherent boundaries bounds models partials_eq density rfl

/-- Construct the original integration program from that same retained boundary family and derived coherence. -/
private def areaProgram : CachedProgram := Family.program boundaries (Family.reciprocalProgramScale box data)
  (Family.reciprocalProgramScale_nonnegative bounds) coherent

/-- The original program genuinely integrates the actual original rational curl with its derived pointwise payment. -/
private theorem integrates : Family.Integrates boundaries (fun point => density.eval (environment point))
    (Family.reciprocalCurlScale data) areaProgram :=
  Family.Integrates.ofProgram boundaries _ _ (Family.reciprocalCurlScale_nonnegative bounds)
    (Family.reciprocalProgramScale box data) (Family.reciprocalProgramScale_nonnegative bounds) coherent
    (Family.reciprocalCurlScale_le_programScale bounds) areaProgram rfl
    (Family.reciprocal_curl_error_le bounds models partials_eq density rfl)

/-- Finite coefficient FTC derives the genuine original four-program sample residual at every actual stage. -/
theorem boundary_samples (stage : Nat) :
    Norm.Basic.normSq ((boundaries stage).integral -
      (RefinementProgram.geometricSum (Family.sidePrograms programs)).sample stage) ≤
      quarterRadius (Family.sideComparisonScale box (Reciprocal.valueScale firstData)
        (Reciprocal.valueScale secondData) programs) stage :=
  Family.reciprocal_side_sample_error_le boundaries bounds models programs bottom_admitted right_admitted
    top_admitted left_admitted stage

/-- Cache the actual output of the original retained area program once. -/
private def areaOutput := areaProgram.output

/-- Cache the actual ordered output fold of the same four original side programs once. -/
private def sideOutput := RefinementProgram.outputSum (Family.sidePrograms programs)

/-- Genuine local Stokes adopts the actual area and side caches with their original ownership equations. -/
private def sourceComparison : Family.SourceComparison areaProgram programs :=
  Family.reciprocal_source_comparison boundaries bounds models integrates programs bottom_admitted
    right_admitted top_admitted left_admitted areaOutput sideOutput rfl rfl

/-- Actual local Stokes compares the two retained outputs derived from genuine coefficient admissions. -/
def stokes : Equivalence.NamedEquivalent areaOutput.name sideOutput.name := by
  have area_reading : sourceComparison.area = areaOutput := sourceComparison.area_eq
  have side_reading : sourceComparison.sides = sideOutput := sourceComparison.sides_eq
  exact Eq.ndrec (motive := fun area => Equivalence.NamedEquivalent area.name sideOutput.name)
    (Eq.ndrec (motive := fun sides => Equivalence.NamedEquivalent sourceComparison.area.name sides.name)
      sourceComparison.comparison side_reading) area_reading

/-- The same genuine original curl residual is below a real positive requested target at the selected original cache. -/
theorem requested_residual (point : Canonical) (inside : box.Contains point) :
    let request : CertifiedProgram.Request := ⟨0, 1 / 16, by decide⟩
    let selected := areaProgram.prepare request
    (density.eval (environment point) -
      (Sparse.sub (Sparse.derivative 0 (vertical selected.index))
        (Sparse.derivative 1 (horizontal selected.index))).eval (environment point)) ^ 2 < request.target := by
  exact integrates.prepared_residual (areaProgram.prepare ⟨0, 1 / 16, by decide⟩) point inside

-- A unit residual has one coefficient, with the exact sum of the original 2^32 unit terms.
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial) in
open Purelib.Polynomial.Ascending.Rational.Reciprocal (quotientPrefixInteger) in
/-- info: [(4294967296, 1)] -/
#guard_msgs in
#eval
  let one : CoefficientPolynomial := ⟨[1]⟩
  let coefficients := (quotientPrefixInteger one one 4294967296).coefficients
  coefficients.map fun coefficient => (coefficient.num, coefficient.den)

end TestPurelib.RationalFunctions.RationalBoxStokes
