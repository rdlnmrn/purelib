module

public import Purelib.RationalFunctions.Curve.Logarithm
public import Purelib.RationalFunctions.Curve.Logarithm.Reversal
public import Purelib.Integration.Program.Gaussian.Admission.Stationary
import Purelib.Data.List.OfFn.Basic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Polynomial.Ascending.Rational.Dense
import Purelib.Polynomial.Dense.Rational.Extensionality
import Purelib.RationalFunctions.Ascending.Rational.Evaluation
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Stationary original logarithm parameterizations

A whole-unit parameterization with coincident endpoints has a vanishing
formal quotient-rule derivative on its original domain. Finite interval
extensionality identifies the original numerator with the endpoint-scaled
original denominator, without replacing either table.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Parameterization

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Evaluation (scalarEval)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- Coincident endpoints force the original quotient-rule derivative to vanish on the unit cell.

The actual range and real-coordinate witnesses give constant readings. The
original definedness witness clears the denominator, and finite polynomial
extensionality transports that relation to the actual derivative tables.
-/
theorem derivativeEval_eq_zero {map : RationalPolynomial} {start stop : Rational}
    (parameterization : Parameterization map start stop) (same : start = stop)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    map.derivativeEval (Gaussian.Cast.Path.ofCoordinate time) = 0 := by
  let numerator := Dense.toDense map.numerator
  let denominator := Dense.toDense map.denominator
  have scalarNonzero (point : Rational) (after : 0 ≤ point) (before : point ≤ 1) :
      scalarEval point map.denominator ≠ 0 := by
    intro zero
    apply parameterization.defined point after before
    exact (GaussianEvaluation.eval_scalar point map.denominator).trans
      (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) zero)
  have relation (point : Rational) (after : 0 ≤ point) (before : point ≤ 1) :
      scalarEval point map.numerator = start * scalarEval point map.denominator := by
    have range := parameterization.range point after before
    rw [← same] at range
    have reading : (map.eval (Gaussian.Cast.Path.ofCoordinate point)).re = start :=
      range.2.antisymm range.1
    have value := map.eval_scalar point (scalarNonzero point after before)
    have quotient : scalarEval point map.numerator / scalarEval point map.denominator = start := by
      exact (congrArg Canonical.re value).symm.trans reading
    calc
      scalarEval point map.numerator =
          (scalarEval point map.numerator / scalarEval point map.denominator) *
            scalarEval point map.denominator :=
        (Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (scalarNonzero point after before)).symm
      _ = start * scalarEval point map.denominator := congrArg (fun x => x * _) quotient
  have normalized : numerator.normalize = (DensePolynomial.scale start denominator).normalize := by
    apply Polynomial.Dense.Rational.Extensionality.rational_normalized_eq_of_eval_eq_on_interval
      (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _) (by decide : (0 : Rational) < 1)
    intro point after before
    rewrite [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, DensePolynomial.eval_scale]
    change (Dense.toDense map.numerator).eval point = start * (Dense.toDense map.denominator).eval point
    rewrite [Dense.eval, Dense.eval]
    exact relation point after.le before.le
  have derivative := (Polynomial.Dense.Derivative.derivative_normalize numerator).symm.trans
    ((congrArg Polynomial.Dense.Derivative.derivative normalized).trans
      (Polynomial.Dense.Derivative.derivative_normalize (DensePolynomial.scale start denominator)))
  have derivativeRelation : scalarEval time (Derivative.derivative map.numerator) =
      start * scalarEval time (Derivative.derivative map.denominator) := by
    have result := congrArg (fun p => p.eval time) derivative
    rewrite [Polynomial.Dense.Derivative.eval_derivative_scale] at result
    exact (Dense.derivative_eval map.numerator time).symm.trans
      (result.trans (congrArg (fun x => start * x) (Dense.derivative_eval map.denominator time)))
  have valueRelation := relation time lower upper
  have scalar (polynomial : Basic.CoefficientPolynomial) :
      GaussianEvaluation.eval polynomial (Gaussian.Cast.Path.ofCoordinate time) =
        (⟨scalarEval time polynomial, 0⟩ : Canonical) := GaussianEvaluation.eval_scalar time polynomial
  dsimp only [RationalPolynomial.derivativeEval]
  rewrite [scalar map.numerator, scalar map.denominator, scalar (Derivative.derivative map.numerator),
    scalar (Derivative.derivative map.denominator), valueRelation, derivativeRelation]
  have zeroNumerator :
      (⟨start * scalarEval time (Derivative.derivative map.denominator), 0⟩ : Canonical) *
          ⟨scalarEval time map.denominator, 0⟩ -
        ⟨start * scalarEval time map.denominator, 0⟩ *
          ⟨scalarEval time (Derivative.derivative map.denominator), 0⟩ = 0 := by
    apply Gaussian.Basic.ext <;>
      simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1
  rewrite [zeroNumerator, Purelib.Algebra.Field.ExplicitField.zero_div]
  rfl

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Parameterization

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

namespace Admission

/-- A vanishing original map derivative pays every original model cell against zero.

The same admission supplies each cell's weighted allowance at every stage;
no assumption on the number or order of model cells is required.
-/
theorem admitsZero {curve : RationalCurve} {differential : Differential curve}
    {program : RefinementProgram} {map : RationalPolynomial} (admission : Admission differential program map)
    (stationary : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      map.derivativeEval (Gaussian.Cast.Path.ofCoordinate time) = 0) : program.AdmitsZero := by
  intro stage cell member time lower upper
  have paid := (admission stage time lower upper).2.2 cell member
  rewrite [stationary time lower upper, Gaussian.Basic.mul_zero, Gaussian.Basic.sub_zero,
    Gaussian.Norm.Basic.normSq_eq_canonical] at paid
  exact paid

end Admission

namespace Cell

/-- A stationary original cell pays all cells of its retained program against zero. -/
theorem admitsZero {curve : RationalCurve} {differential : Differential curve} {source target : BranchAt curve}
    (cell : Cell differential source target) (same : source.time = target.time) :
    (primitive cell).program.AdmitsZero :=
  (admission cell).admitsZero ((parameterization cell).derivativeEval_eq_zero same)

namespace Oriented

/-- A stationary signed occurrence pays its selected original program against zero.

For a reversed occurrence the retained reversal law supplies the negative
derivative of the same stationary parent at the complementary parameter.
-/
theorem admitsZero {curve : RationalCurve} {differential : Differential curve} {source target : BranchAt curve}
    (cell : Oriented differential source target) (same : source.time = target.time) :
    (primitive cell).program.AdmitsZero := by
  apply (admission cell).admitsZero
  intro time lower upper
  cases cell with
  | inl cell => exact (Cell.parameterization cell).derivativeEval_eq_zero same time lower upper
  | inr reversed =>
      have complementLower := Rat.Fraction.Order.Arithmetic.sub_nonneg_direct upper
      have complementUpper : 1 - time ≤ 1 :=
        (Rat.Fraction.Order.Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
      change (Reversal.map reversed.2).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) = 0
      rewrite [(Reversal.relation reversed.2 time lower upper).2.2,
        (Cell.parameterization reversed.1).derivativeEval_eq_zero same.symm
          (1 - time) complementLower complementUpper]
      ring1

end Oriented
end Cell

namespace Word.Oriented

/-- Pay one actual stationary occurrence selected by its position in the original signed word. -/
theorem step_admitsZero {curve : RationalCurve} {differential : Differential curve}
    {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets) (index : Fin targets.length)
    (same : (word.sourceIndex index).time = (word.targetIndex index).time) :
    (Cell.Oriented.primitive (word.step index)).program.AdmitsZero :=
  (word.step index).admitsZero same

open Approximation.Gaussian
open Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Integration.Program.Gaussian.Basic (RefinementProgram)

/-- Fold zero payments in the original program order using the supplied head observations. -/
private def outputSum_zero (programs : List RefinementProgram)
    (heads : Fin programs.length → CoherentNamed)
    (original : ∀ index, heads index = (programs[index.val]'index.isLt).output)
    (paid : ∀ index, Equivalence.NamedEquivalent (heads index).name (CoherentNamed.Coherence.exact 0).name) :
    Equivalence.NamedEquivalent (RefinementProgram.outputSum programs).name (CoherentNamed.Coherence.exact 0).name := by
  induction programs with
  | nil => exact Equivalence.NamedEquivalent.refl _
  | cons head tail ih =>
      let first : Fin (head :: tail).length := ⟨0, Nat.succ_pos _⟩
      have firstPaid := paid first
      rw [original first] at firstPaid
      have later := ih (fun index => heads index.succ)
        (fun index => original index.succ) (fun index => paid index.succ)
      exact (Congruence.coherentAdd_respects _ _ _ _ firstPaid later).trans
        (Arithmetic.Add.coherentAdd_zero_left _)

/-- The original integral of a stationary signed word compares to exact zero.

Each supplied geometric observation belongs to the same original positional
occurrence, including repetitions and reversals. The integral supplies its
own ordered heads and saved whole output, and each payment follows from the
actual step admission and coincident physical parameters.
-/
def output_zero {curve : RationalCurve} {differential : Differential curve}
    {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets)
    (same : ∀ index, (word.sourceIndex index).time = (word.targetIndex index).time)
    (actual : Integration.Path.Primitive.PrimitivePath.Integral word.primitive)
    (geometric : Fin targets.length → Geometric.GeometricApproximation)
    (geometricOriginal : ∀ index, geometric index = (Cell.Oriented.primitive (word.step index)).program.geometric) :
    Equivalence.NamedEquivalent actual.output.name (CoherentNamed.Coherence.exact 0).name := by
  let programs := word.primitive.programs
  have ordered : programs = List.ofFn (fun index : Fin targets.length =>
      (Cell.Oriented.primitive (word.step index)).program) :=
    (primitiveTo_programs word word.terminal rfl).trans
      (Data.List.Path.readSteps_eq_ofFn (fun cell => (Cell.Oriented.primitive cell).program) word)
  have lengthEq : programs.length = targets.length := by
    rw [ordered, Data.List.OfFn.Basic.length_ofFn]
  have position (index : Fin programs.length) :
      (programs[index.val]'index.isLt) =
        (Cell.Oriented.primitive (word.step ⟨index.val, lengthEq ▸ index.isLt⟩)).program := by
    have bound : index.val < (List.ofFn (fun index : Fin targets.length =>
        (Cell.Oriented.primitive (word.step index)).program)).length := ordered ▸ index.isLt
    exact (getElem_congr ordered rfl index.isLt).trans
      (Data.List.OfFn.Basic.getElem_ofFn _ ⟨index.val, lengthEq ▸ index.isLt⟩ bound)
  have paid (index : Fin programs.length) :
      Equivalence.NamedEquivalent (actual.head index).name (CoherentNamed.Coherence.exact 0).name := by
    let occurrence : Fin targets.length := ⟨index.val, lengthEq ▸ index.isLt⟩
    have headOriginal : actual.head index = (Cell.Oriented.primitive (word.step occurrence)).program.output :=
      (actual.head_original index).trans (congrArg RefinementProgram.output (position index))
    exact (word.step_admitsZero occurrence (same occurrence)).output_zero_ofObservations
      (actual.head index) (geometric occurrence) headOriginal (geometricOriginal occurrence)
  rw [actual.output_original, word.primitive.integralSum_eq_outputSum]
  exact outputSum_zero programs actual.head actual.head_original paid

/-- The saved whole output of a stationary singleton signed word is equivalent to zero.

The integral supplies its original whole output and its saved head. The
geometric observation belongs to the same selected occurrence; the only
other summand is the original empty tail.
-/
def singleton_output_zero {curve : RationalCurve} {differential : Differential curve}
    {source target : BranchAt curve} (cell : Cell.Oriented differential source target)
    (included : curve.point target.time ≠ 0) (same : source.time = target.time)
    (actual : Integration.Path.Primitive.PrimitivePath.Integral
      (primitive (.cons cell (.nil target included))))
    (geometric : Approximation.Gaussian.Geometric.GeometricApproximation)
    (geometricOriginal : geometric = (Cell.Oriented.primitive cell).program.geometric) :
    Approximation.Gaussian.Equivalence.NamedEquivalent actual.output.name
      (Approximation.Gaussian.Name.Coherent.CoherentNamed.Coherence.exact 0).name := by
  let word : Oriented differential source [target] := .cons cell (.nil target included)
  let head := actual.head ⟨0, by exact Nat.zero_lt_succ 0⟩
  have headOriginal : head = (Cell.Oriented.primitive cell).program.output :=
    actual.head_original ⟨0, by exact Nat.zero_lt_succ 0⟩
  have paid := (word.step_admitsZero ⟨0, by exact Nat.zero_lt_succ 0⟩ same).output_zero_ofObservations
    head geometric headOriginal geometricOriginal
  have whole : actual.output = Approximation.Gaussian.Name.Coherent.CoherentNamed.add head
      (Approximation.Gaussian.Name.Coherent.CoherentNamed.Coherence.exact 0) := by
    exact actual.output_original.trans (congrArg
      (fun value => Approximation.Gaussian.Name.Coherent.CoherentNamed.add value
        (Approximation.Gaussian.Name.Coherent.CoherentNamed.Coherence.exact 0)) headOriginal.symm)
  rw [whole]
  exact (Approximation.Gaussian.Arithmetic.Add.coherentAdd_zero_right head).trans paid

end Word.Oriented
end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm
