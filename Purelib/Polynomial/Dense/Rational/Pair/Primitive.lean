module

public import Purelib.Polynomial.Dense.Rational.Pair.HermiteNormalForm
import Purelib.Polynomial.Dense.Rational.Pair.SquarefreeObstruction
import Purelib.Polynomial.Dense.Rational.Bezout.Factor
import Purelib.Polynomial.Dense.Rational.Pair.Reduction
import Purelib.Polynomial.Ascending.Rational.Antiderivative
import Purelib.Polynomial.Ascending.Rational.Dense
import Purelib.Polynomial.Dense.Power
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! Exact recognition and construction of formal primitives of rational quotients. -/

public section

namespace Purelib.Polynomial.Dense.Rational.Pair

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Dense.Basic.DensePolynomial
open Dense.Derivative (derivative)
open Divisibility (evalDerivative_congr evalEq_cancel_mul_left)
open Dense.GCD (extendedGCD)
open Reduction (reducedDenominator_isZero_false)
open Bezout.Basic (CoprimeCertificate)

/-- The numerator of the formal derivative with the original squared denominator. -/
@[expose] def quotientDerivativeNumerator (top bottom : CoordinatePolynomial) : CoordinatePolynomial :=
  derivative top * bottom - top * derivative bottom

/-- Read both original scalar products of the cleared quotient rule. -/
theorem eval_quotientDerivativeNumerator (top bottom : CoordinatePolynomial) (x : Rational) :
    (quotientDerivativeNumerator top bottom).eval x =
      (derivative top).eval x * bottom.eval x - top.eval x * (derivative bottom).eval x := by
  rw [quotientDerivativeNumerator, eval_sub, eval_mul, eval_mul]

set_option genInjectivity false in
/-- A formal rational primitive retains its original numerator, nonzero denominator, and cleared identity. -/
structure FormalPrimitive (numerator denominator : CoordinatePolynomial) where
  /-- The original numerator chosen for the primitive. -/
  top : CoordinatePolynomial
  /-- The original denominator chosen for the primitive. -/
  bottom : CoordinatePolynomial
  /-- The primitive's displayed denominator is represented as nonzero. -/
  defined : bottom.isZero = false
  /-- The exact polynomial derivative identity at every displayed scalar. -/
  identity : ∀ x : Rational, (denominator * quotientDerivativeNumerator top bottom).eval x =
    (numerator * (bottom * bottom)).eval x

namespace FormalPrimitive

/-- Read the cleared derivative identity at one supplied scalar. -/
theorem read {p q : CoordinatePolynomial} (primitive : FormalPrimitive p q) (x : Rational) :
    q.eval x * (quotientDerivativeNumerator primitive.top primitive.bottom).eval x =
      p.eval x * (primitive.bottom.eval x * primitive.bottom.eval x) := by
  have identity := primitive.identity x
  rwa [eval_mul, eval_mul, eval_mul] at identity

/-- The quotient rule on the original shared-denominator sum separates both derivative numerators. -/
private theorem add_numerator (a b c d : CoordinatePolynomial) (factor x : Rational) :
    (quotientDerivativeNumerator (a * d + scale factor (c * b)) (b * d)).eval x =
      (quotientDerivativeNumerator a b).eval x * (d.eval x * d.eval x) +
        factor * (quotientDerivativeNumerator c d).eval x * (b.eval x * b.eval x) := by
  simp only [eval_quotientDerivativeNumerator, Dense.Derivative.eval_derivative_add,
    Dense.Derivative.eval_derivative_scale, Dense.Derivative.eval_derivative_mul, eval_add, eval_scale, eval_mul]
  ring1

/-- Bring a primitive of the residual back to the original pair by adding the extracted rational term. -/
def fromResidual {p q : CoordinatePolynomial} (step : HermitePeel p q)
    (primitive : FormalPrimitive step.residualNumerator step.residualDenominator) : FormalPrimitive p q := by
  let a := primitive.top
  let b := primitive.bottom
  let c := step.primitiveNumerator
  let d := step.primitiveDenominator
  let top := a * d + scale 1 (c * b)
  let bottom := b * d
  refine ⟨top, bottom, isZero_mul_eq_false primitive.defined step.primitiveDefined,
    evalEq_cancel_mul_left step.residualDefined fun x => ?_⟩
  have peel := step.identity x
  change p.eval x * (d.eval x * d.eval x) * step.residualDenominator.eval x =
    q.eval x *
      (((derivative c).eval x * d.eval x - c.eval x * (derivative d).eval x) *
        step.residualDenominator.eval x + step.residualNumerator.eval x * (d.eval x * d.eval x)) at peel
  rw [← eval_quotientDerivativeNumerator] at peel
  have original := primitive.read x
  change step.residualDenominator.eval x * (quotientDerivativeNumerator a b).eval x =
    step.residualNumerator.eval x * (b.eval x * b.eval x) at original
  rw [eval_mul, eval_mul, eval_mul, show top = a * d + scale 1 (c * b) from rfl,
    show bottom = b * d from rfl, add_numerator, eval_mul]
  calc
    _ = q.eval x *
      ((step.residualDenominator.eval x * (quotientDerivativeNumerator a b).eval x) *
        (d.eval x * d.eval x) +
        (quotientDerivativeNumerator c d).eval x * step.residualDenominator.eval x * (b.eval x * b.eval x)) := by ring1
    _ = (q.eval x *
        ((quotientDerivativeNumerator c d).eval x * step.residualDenominator.eval x +
          step.residualNumerator.eval x * (d.eval x * d.eval x))) * (b.eval x * b.eval x) := by
      rw [original]
      ring1
    _ = _ := by rw [← peel]; ring1

/-- Subtract the extracted term from any primitive of the original pair, preserving a nonzero denominator. -/
def toResidual {p q : CoordinatePolynomial} (nonzero : q.isZero = false) (step : HermitePeel p q)
    (primitive : FormalPrimitive p q) : FormalPrimitive step.residualNumerator step.residualDenominator := by
  let a := primitive.top
  let b := primitive.bottom
  let c := step.primitiveNumerator
  let d := step.primitiveDenominator
  let top := a * d + scale (-1) (c * b)
  let bottom := b * d
  refine ⟨top, bottom, isZero_mul_eq_false primitive.defined step.primitiveDefined,
    evalEq_cancel_mul_left nonzero fun x => ?_⟩
  have peel := step.identity x
  change p.eval x * (d.eval x * d.eval x) * step.residualDenominator.eval x =
    q.eval x *
      (((derivative c).eval x * d.eval x - c.eval x * (derivative d).eval x) *
        step.residualDenominator.eval x + step.residualNumerator.eval x * (d.eval x * d.eval x)) at peel
  rw [← eval_quotientDerivativeNumerator] at peel
  have original := primitive.read x
  change q.eval x * (quotientDerivativeNumerator a b).eval x = p.eval x * (b.eval x * b.eval x) at original
  rw [eval_mul, eval_mul, eval_mul, show top = a * d + scale (-1) (c * b) from rfl,
    show bottom = b * d from rfl, add_numerator, eval_mul]
  calc
    _ = (q.eval x * (quotientDerivativeNumerator a b).eval x) *
        (d.eval x * d.eval x) * step.residualDenominator.eval x -
      (q.eval x * ((quotientDerivativeNumerator c d).eval x * step.residualDenominator.eval x)) *
        (b.eval x * b.eval x) := by ring1
    _ = ((p.eval x * (d.eval x * d.eval x) * step.residualDenominator.eval x) -
      q.eval x * ((quotientDerivativeNumerator c d).eval x * step.residualDenominator.eval x)) *
        (b.eval x * b.eval x) := by rw [original]; ring1
    _ = _ := by rw [peel]; ring1

/-- Cancel the candidate's actual Euclidean gcd from its cleared primitive identity. -/
def reduceCandidate {p q : CoordinatePolynomial} (candidate : FormalPrimitive p q) :
    FormalPrimitive p q := by
  let euclid := extendedGCD candidate.top candidate.bottom
  let a := euclid.pFactor
  let b := euclid.qFactor
  let g := euclid.gcd
  have common : g.isZero = false := euclid.nonzero (.inr candidate.defined)
  have bNonzero : b.isZero = false := reducedDenominator_isZero_false (numerator := candidate.top) candidate.defined
  refine ⟨a, b, bNonzero, evalEq_cancel_mul_left (isZero_mul_eq_false common common) fun x => ?_⟩
  have aDerivative := evalDerivative_congr (last := g * a)
    (fun y => (euclid.pIdentity y).trans (eval_mul _ _ _).symm) x
  have bDerivative := evalDerivative_congr (last := g * b)
    (fun y => (euclid.qIdentity y).trans (eval_mul _ _ _).symm) x
  rw [Dense.Derivative.eval_derivative_mul] at aDerivative bDerivative
  have original := candidate.read x
  rw [eval_quotientDerivativeNumerator, aDerivative, bDerivative,
    euclid.pIdentity x, euclid.qIdentity x] at original
  simp only [eval_mul, eval_quotientDerivativeNumerator]
  calc
    _ = q.eval x * (((derivative g).eval x * a.eval x + g.eval x * (derivative a).eval x) *
        (g.eval x * b.eval x) -
      g.eval x * a.eval x * ((derivative g).eval x * b.eval x + g.eval x * (derivative b).eval x)) := by ring1
    _ = _ := original.trans (by ring1)

/-- A reduced fraction with a nonconstant squarefree denominator has no rational primitive. -/
theorem squarefree_obstruction {p q : CoordinatePolynomial}
    (positive : 0 < q.natDegree)
    (squarefree : CoprimeCertificate q (derivative q)) (coprime : CoprimeCertificate q p)
    (primitive : FormalPrimitive p q) : False := by
  let reduced := primitive.reduceCandidate
  let certificate := Reduction.reducedPairCoprime primitive.top primitive.bottom
  apply no_reduced_primitive_of_squarefree positive reduced.defined
    ⟨squarefree.left, squarefree.right, squarefree.identity⟩
    ⟨coprime.left, coprime.right, coprime.identity⟩
    ⟨certificate.left, certificate.right, certificate.identity⟩
  intro x
  have original := reduced.read x
  rwa [eval_quotientDerivativeNumerator] at original

end FormalPrimitive

open Purelib.Polynomial.Ascending.Rational.Antiderivative (antiderivative derivative_antiderivative)
open Purelib.Polynomial.Ascending.Rational.Dense (toDense fromDense fromDense_eval)
open Purelib.Data.Rat.Fraction.Field (mul_inv_cancel)

private def primitiveOfConstantDenominator (p q : CoordinatePolynomial)
    (nonzero : q.isZero = false) (constantDegree : q.natDegree = 0) : FormalPrimitive p q := by
  let unit := q.leadingCoeff
  let original := scale unit⁻¹ p
  let integrated := antiderivative 0 (fromDense original)
  let top := toDense integrated
  let bottom := constant (1 : Rational)
  have unitNonzero : unit ≠ 0 := leadingCoeff_ne_zero nonzero
  have qConstant := normalize_eq_constant_leadingCoeff_of_degree_zero nonzero constantDegree
  refine ⟨top, bottom, Dense.Power.isZero_constant_of_ne Purelib.Data.Rat.Fraction.Field.zero_ne_one.symm, fun x => ?_⟩
  have qValue : q.eval x = unit :=
    (eval_normalize q x).symm.trans ((congrArg (fun polynomial : CoordinatePolynomial => polynomial.eval x)
      qConstant).trans (eval_constant _ _))
  have topDerivative := Purelib.Polynomial.Ascending.Rational.Dense.derivative_eval integrated x
  change (derivative top).eval x = _ at topDerivative
  unfold integrated at topDerivative
  rw [derivative_antiderivative, fromDense_eval] at topDerivative
  have bottomDerivative : (derivative bottom).eval x = 0 := Dense.Power.eval_derivative_constant 1 x
  have bottomValue : bottom.eval x = 1 := eval_constant _ _
  rw [eval_mul, eval_mul, eval_mul, eval_quotientDerivativeNumerator, qValue, topDerivative, bottomDerivative,
    bottomValue, show original = scale unit⁻¹ p from rfl, eval_scale]
  calc
    _ = (unit * unit⁻¹) * p.eval x := by ring1
    _ = _ := by rw [mul_inv_cancel unit unitNonzero]; ring1

set_option genInjectivity false in
/-- A nonzero-denominator rational quotient either has a formal primitive or rules out every candidate. -/
inductive PrimitiveOutcome (numerator denominator : CoordinatePolynomial) where
  /-- The constructed primitive of the original quotient. -/
  | integrated (primitive : FormalPrimitive numerator denominator)
  /-- No rational polynomial quotient can supply the original derivative. -/
  | obstructed (proof : FormalPrimitive numerator denominator → False)

private def decideSquarefree (p q : CoordinatePolynomial) (nonzero : q.isZero = false)
    (squarefree : CoprimeCertificate q (derivative q)) : PrimitiveOutcome p q := by
  let reduced := extendedGCD p q
  let a := reduced.pFactor
  let b := reduced.qFactor
  let g := reduced.gcd
  have common : g.isZero = false := reduced.nonzero (.inr nonzero)
  have bNonzero : b.isZero = false := reducedDenominator_isZero_false (numerator := p) nonzero
  if degree : b.natDegree = 0 then
    let answer := primitiveOfConstantDenominator a b bNonzero degree
    refine .integrated ⟨answer.top, answer.bottom, answer.defined, fun x => ?_⟩
    have read := answer.read x
    simp only [eval_mul]
    rw [reduced.qIdentity, reduced.pIdentity]
    change g.eval x * b.eval x * (quotientDerivativeNumerator answer.top answer.bottom).eval x =
      g.eval x * a.eval x * (answer.bottom.eval x * answer.bottom.eval x)
    calc
      _ = g.eval x * (b.eval x * (quotientDerivativeNumerator answer.top answer.bottom).eval x) := by ring1
      _ = _ := by rw [read]; ring1
  else
    have factors := Factorization.factorizationOfEvals q b g fun x =>
      (reduced.qIdentity x).trans (mul_comm _ _)
    let certificate := Bezout.leftFactorSquarefree squarefree bNonzero factors
    refine .obstructed fun candidate => ?_
    have read : FormalPrimitive a b := ⟨candidate.top, candidate.bottom, candidate.defined,
      evalEq_cancel_mul_left common fun x => by
        have original := candidate.read x
        rw [reduced.qIdentity, reduced.pIdentity] at original
        simp only [eval_mul]
        calc
          _ = (g.eval x * b.eval x) * (quotientDerivativeNumerator candidate.top candidate.bottom).eval x := by ring1
          _ = _ := original.trans (by ring1)⟩
    exact FormalPrimitive.squarefree_obstruction
      (Nat.pos_of_ne_zero degree) certificate (Reduction.reducedPairCoprime p q) read

/-- Resolve a complete reduction, carrying its actual result back through the extracted derivatives. -/
def HermiteNormalForm.resolve :
    {p q : CoordinatePolynomial} → HermiteNormalForm p q → q.isZero = false → PrimitiveOutcome p q
  | p, q, .squarefree certificate, nonzero => decideSquarefree p q nonzero certificate
  | _, _, .lower step tail, nonzero =>
    match tail.resolve step.residualDefined with
    | .integrated primitive => .integrated (FormalPrimitive.fromResidual step primitive)
    | .obstructed proof => .obstructed fun candidate => proof (FormalPrimitive.toResidual nonzero step candidate)

set_option genInjectivity false in
/-- An exact primitive decision on the original rational quotient, with its finite calculation retained. -/
inductive PrimitiveDecision (numerator denominator : CoordinatePolynomial) where
  /-- The displayed quotient has zero denominator. -/
  | invalid (zero : denominator.isZero = true)
  /-- The original nonzero denominator has a complete reduction and a certified outcome. -/
  | decided (nonzero : denominator.isZero = false) (reduction : HermiteNormalForm numerator denominator)
      (outcome : PrimitiveOutcome numerator denominator)

/-- Construct a rational primitive or certify the squarefree obstruction after complete Hermite reduction. -/
def decidePrimitive (numerator denominator : CoordinatePolynomial) : PrimitiveDecision numerator denominator :=
  match zero : denominator.isZero with
  | true => .invalid zero
  | false =>
    let saved := HermiteNormalForm.reduce numerator denominator zero
    .decided zero saved (saved.resolve zero)

end Purelib.Polynomial.Dense.Rational.Pair

end
