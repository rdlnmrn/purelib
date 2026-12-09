module

public import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery
public import Purelib.Polynomial.Dense.Rational.Bezout.Basic
public import Purelib.Algebra.Galois.PolyNorm
import Purelib.Algebra.Galois.Factorizer
import Purelib.Data.List.Fold
import Purelib.Polynomial.Dense.Rational.Bezout.Evaluation
import Purelib.Polynomial.Dense.Rational.Bezout.GCD
import Purelib.Polynomial.Dense.Derivative.Map
public import Purelib.Polynomial.Dense.LogarithmicResidue
public import Purelib.Polynomial.Dense.Map.Basic
import Purelib.Polynomial.Dense.Map.Ring
import Purelib.Tactic.Ring

/-! Weighted logarithmic residues and denominator squarefreeness of rational reductions in explicit extensions. -/

namespace Purelib.Polynomial.Dense.Rational.CauchyIndex

open Dense.Basic (DensePolynomial)
open Dense.Rational.Basic (CoordinatePolynomial)
open Dense.Derivative (derivative)
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Galois
open Purelib.Data.Rat.Fraction (Rational)

/-- Evaluating `left` in a commutative ring extension factors through `gcd left right` and `leftFactor`. -/
private theorem evalPolyRing_gcd_left {K : Type*} [CommRing K] (embedding : RingMap Rational K)
    (left right : CoordinatePolynomial) (point : K) :
    evalPolyRing embedding left point =
      evalPolyRing embedding (Dense.GCD.gcd left right) point *
        evalPolyRing embedding (Dense.GCD.leftFactor left right) point := by
  have factored := evalPolyRing_eval_congr charZero_rational embedding
    (p := left) (q := Dense.GCD.gcd left right * Dense.GCD.leftFactor left right) point
    (fun x => (Dense.GCD.leftFactor_eval_identity left right x).trans
      (DensePolynomial.eval_mul _ _ _).symm)
  rw [evalPolyRing_mul charZero_rational] at factored
  exact factored

/-- Evaluating `right` in a commutative ring extension factors through `gcd left right` and `rightFactor`. -/
private theorem evalPolyRing_gcd_right {K : Type*} [CommRing K] (embedding : RingMap Rational K)
    (left right : CoordinatePolynomial) (point : K) :
    evalPolyRing embedding right point =
      evalPolyRing embedding (Dense.GCD.gcd left right) point *
        evalPolyRing embedding (Dense.GCD.rightFactor left right) point := by
  have factored := evalPolyRing_eval_congr charZero_rational embedding
    (p := right) (q := Dense.GCD.gcd left right * Dense.GCD.rightFactor left right) point
    (fun x => (Dense.GCD.rightFactor_eval_identity left right x).trans
      (DensePolynomial.eval_mul _ _ _).symm)
  rw [evalPolyRing_mul charZero_rational] at factored
  exact factored

/-- A nonconstant rational polynomial has a root in the explicit monogenic
field of one of its irreducible factors. -/
private theorem exists_polynomial_root (polynomial : CoordinatePolynomial) (nonzero : polynomial.isZero = false)
    (positive : 0 < polynomial.natDegree) :
    ∃ (dim : Nat) (field : FinFieldExt Rational dim) (point : AlgElem field.toFinAlgebra),
      evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) polynomial point = 0 := by
  let factorization := rationalFactorizer.factor polynomial nonzero
  cases factors : factorization.factors with
  | nil =>
    have degree := factorization.deg_sum
    rw [factors] at degree
    exact (Nat.ne_of_gt positive degree.symm).elim
  | cons first rest =>
    have member : first ∈ factorization.factors := by rw [factors]; exact .head rest
    have nz := factorization.factors_nonzero first member
    have deg := factorization.factors_pos_deg first member
    have irreducible := factorization.factors_irred first member
    let field := monogenicFieldExt charZero_rational first nz deg irreducible
    let point := monogenicGen charZero_rational first nz deg irreducible
    let embedding := AlgElem.scalarRingMap field.toFinAlgebra
    have firstRoot : evalPolyRing embedding first point = 0 := by
      have root := evalPolyAlg_monogenicGen charZero_rational first nz deg irreducible
      change (first.coeffs.map embedding.toFun).foldl (fun a c => a * point + c) 0 = 0
      rw [Purelib.Data.List.Fold.foldl_map]
      exact root
    refine ⟨first.natDegree, field, point, ?_⟩
    have result := evalPolyRing_eval_congr charZero_rational embedding
      (p := polynomial) (q := DensePolynomial.scale factorization.scalar (first * factorListProd rest)) point
      (fun x => by
        rw [DensePolynomial.eval_scale, factorization.eval_eq x, factors, factorListProd])
    rw [evalPolyRing_scale charZero_rational, evalPolyRing_mul charZero_rational,
      firstRoot, zero_mul, mul_zero] at result
    exact result

public section

/-- A root of the reduced denominator is a root of the original denominator, also after extension. -/
theorem reducedDenominator_root {K : Type*} [CommRing K] (embedding : RingMap Rational K)
    {numerator denominator : CoordinatePolynomial} {point : K}
    (root : evalPolyRing embedding (Pair.Reduction.reducedDenominator numerator denominator) point = 0) :
    evalPolyRing embedding denominator point = 0 := by
  rw [evalPolyRing_gcd_right embedding numerator denominator point,
    show evalPolyRing embedding (Dense.GCD.rightFactor numerator denominator) point = 0 from root,
    mul_zero]

/-- A reduced weighted logarithmic derivative has a simple pole exactly where
the original queried polynomial has nonzero value at the displayed root.

The numerator divided by the denominator derivative reads the original
positive multiplicity times the queried value in the supplied explicit field.
-/
theorem weightedResidueAtRootFor {K : Type*} [ExplicitField K] [DecidableEq K] (charZero : CharZeroField K)
    (embedding : RingMap Rational K) {defining queried numerator : CoordinatePolynomial}
    (numeratorEval : ∀ x, numerator.eval x = (derivative defining).eval x * queried.eval x)
    (nonzero : defining.isZero = false) {point : K} (root : evalPolyRing embedding defining point = 0) :
    let N := Pair.Reduction.reducedNumerator numerator defining
    let D := Pair.Reduction.reducedDenominator numerator defining
    ∃ multiplicity : Nat, 0 < multiplicity ∧ multiplicity ≤ defining.natDegree ∧
      Dense.HasRootOrder (Dense.Map.map embedding.toFun defining) point multiplicity ∧
      (evalPolyRing embedding D point = 0 ↔ evalPolyRing embedding queried point ≠ 0) ∧
      (evalPolyRing embedding D point = 0 → evalPolyRing embedding (derivative D) point ≠ 0 ∧
        evalPolyRing embedding N point =
          (multiplicity : K) * evalPolyRing embedding queried point * evalPolyRing embedding (derivative D) point) := by
  let top := Pair.Reduction.reducedNumerator numerator defining
  let bottom := Pair.Reduction.reducedDenominator numerator defining
  let mapped (p : CoordinatePolynomial) := Dense.Map.map embedding.toFun p
  have injective : Function.Injective embedding.toFun :=
    fun _ _ same => embedding.injective_of_field (one_ne_zero_of_charZero charZero) same
  have read (p : CoordinatePolynomial) (x : K) : (mapped p).eval x = evalPolyRing embedding p x := rfl
  have mappedDerivative (p : CoordinatePolynomial) (x : K) :
      (derivative (mapped p)).eval x = evalPolyRing embedding (derivative p) x := by
    rw [← read]
    exact congrArg (fun q : DensePolynomial K => q.eval x)
      (Dense.Derivative.Map.map_derivative embedding.toFun embedding.map_zero injective embedding.map_add p).symm
  have cross (x : Rational) : (defining * top).eval x = (derivative defining * queried * bottom).eval x := by
    rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      DensePolynomial.eval_mul (derivative defining) queried x, ← numeratorEval x]
    dsimp only [top, bottom, Pair.Reduction.reducedNumerator, Pair.Reduction.reducedDenominator]
    rw [Dense.GCD.leftFactor_eval_identity numerator defining x,
      Dense.GCD.rightFactor_eval_identity numerator defining x]
    ring1
  have represents (x : K) : (mapped defining).eval x * (mapped top).eval x =
      (derivative (mapped defining)).eval x * (mapped queried).eval x * (mapped bottom).eval x := by
    have equality := evalPolyRing_eval_congr charZero_rational embedding x cross
    rw [evalPolyRing_mul charZero_rational, evalPolyRing_mul charZero_rational,
      evalPolyRing_mul charZero_rational] at equality
    rw [mappedDerivative, read, read, read, read]
    exact equality
  have topClear (zero : (mapped bottom).eval point = 0) : (mapped top).eval point ≠ 0 :=
    (Pair.Reduction.reducedPairCoprime numerator defining).evalPolyRing_ne_zero embedding
      (one_ne_zero_of_charZero charZero) zero
  have result := Dense.weightedResidue charZero
    ((Dense.Map.map_isZero embedding.toFun embedding.map_zero injective defining).trans nonzero)
    represents (show (mapped defining).eval point = 0 from root) topClear
  obtain ⟨m, positive, bound, order, pole, residue⟩ := result
  rw [Dense.Map.map_natDegree embedding.toFun embedding.map_zero injective] at bound
  refine ⟨m, positive, bound, order, pole, fun zero => ?_⟩
  have simple := residue zero
  rw [mappedDerivative, read, read] at simple
  exact simple

/-- The exact residue theorem for the original weighted query numerator. -/
theorem weightedResidueAtRoot {K : Type*} [ExplicitField K] [DecidableEq K] (charZero : CharZeroField K)
    (embedding : RingMap Rational K) {defining queried : CoordinatePolynomial}
    (nonzero : defining.isZero = false) {point : K} (root : evalPolyRing embedding defining point = 0) :
    let N := Pair.Reduction.reducedNumerator (signQueryNumerator defining queried) defining
    let D := Pair.Reduction.reducedDenominator (signQueryNumerator defining queried) defining
    ∃ multiplicity : Nat, 0 < multiplicity ∧
      (evalPolyRing embedding D point = 0 ↔ evalPolyRing embedding queried point ≠ 0) ∧
      (evalPolyRing embedding D point = 0 → evalPolyRing embedding (derivative D) point ≠ 0 ∧
        evalPolyRing embedding N point =
          (multiplicity : K) * evalPolyRing embedding queried point * evalPolyRing embedding (derivative D) point) :=
  by
    obtain ⟨m, pos, _, _, pole, residue⟩ := weightedResidueAtRootFor charZero embedding
      (DensePolynomial.eval_mul _ _) nonzero root
    exact ⟨m, pos, pole, residue⟩

/-- At a root over an explicit characteristic-zero field, the ordinary logarithmic derivative
has a simple pole whose residue is the exact linear-factor multiplicity. -/
theorem reducedDerivative_residue_at {K : Type*} [ExplicitField K] [DecidableEq K] (charZero : CharZeroField K)
    (embedding : RingMap Rational K) {defining : CoordinatePolynomial} (nonzero : defining.isZero = false)
    {point : K} (root : evalPolyRing embedding defining point = 0) :
    let top := Pair.Reduction.reducedNumerator (derivative defining) defining
    let bottom := Pair.Reduction.reducedDenominator (derivative defining) defining
    let slope := evalPolyRing embedding (derivative bottom) point
    ∃ m : Nat, 0 < m ∧ m ≤ defining.natDegree ∧ Dense.HasRootOrder (Dense.Map.map embedding.toFun defining) point m ∧
      evalPolyRing embedding bottom point = 0 ∧ slope ≠ 0 ∧ evalPolyRing embedding top point = (m : K) * slope := by
  obtain ⟨m, positive, bound, order, survives, residue⟩ :=
    weightedResidueAtRootFor charZero embedding (derivative_eval_eq_unit_query defining) nonzero root
  have one : evalPolyRing embedding (DensePolynomial.constant 1) point = 1 :=
    (evalPolyRing_constant ..).trans embedding.map_one
  have pole := survives.mpr (fun zero => one_ne_zero_of_charZero charZero (one.symm.trans zero))
  obtain ⟨simple, value⟩ := residue pole
  rw [one, mul_one] at value
  exact ⟨m, positive, bound, order, pole, simple, value⟩

/-- The ordinary reduced logarithmic derivative has positive integral residue at
a displayed rational root, including a repeated root of the defining polynomial. -/
theorem reducedDerivative_residue {defining : CoordinatePolynomial} {point : Rational}
    (definingNonzero : defining.isZero = false) (root : defining.eval point = 0) :
    let top := Pair.Reduction.reducedNumerator (derivative defining) defining
    let bottom := Pair.Reduction.reducedDenominator (derivative defining) defining
    ∃ multiplicity : Nat, 0 < multiplicity ∧ bottom.eval point = 0 ∧
      (derivative bottom).eval point ≠ 0 ∧
      top.eval point = (multiplicity : Rational) * (derivative bottom).eval point := by
  obtain ⟨m, positive, _, _, pole, simple, value⟩ := reducedDerivative_residue_at charZero_rational
    (RingMap.id Rational) definingNonzero ((evalPolyRing_id defining point).trans root)
  rw [evalPolyRing_id] at pole simple
  rw [evalPolyRing_id, evalPolyRing_id] at value
  exact ⟨m, positive, pole, simple, value⟩

/-- The weighted reduction cancels the pole at a displayed rational root
exactly when the queried polynomial vanishes there. -/
theorem signQuery_pole_cancels_iff {defining queried : CoordinatePolynomial} {point : Rational}
    (definingNonzero : defining.isZero = false) (root : defining.eval point = 0) :
    queried.eval point = 0 ↔
      (Pair.Reduction.reducedDenominator (signQueryNumerator defining queried) defining).eval point ≠ 0 := by
  obtain ⟨_, _, pole, _⟩ := weightedResidueAtRoot charZero_rational (RingMap.id Rational)
    definingNonzero (queried := queried) ((evalPolyRing_id defining point).trans root)
  rw [evalPolyRing_id, evalPolyRing_id] at pole
  exact ⟨fun zero bottomZero => (pole.mp bottomZero) zero, fun clear => by
    by_cases zero : queried.eval point = 0
    · exact zero
    · exact (clear (pole.mpr zero)).elim⟩

/-- Every reduced weighted logarithmic denominator is coprime to its derivative.

A nonconstant gcd would give an exact common root in a finite monogenic
extension, contradicting the simple-pole residue formula.
-/
def weightedDenominatorCoprime {defining queried numerator : CoordinatePolynomial}
    (numeratorEval : ∀ x, numerator.eval x = (derivative defining).eval x * queried.eval x)
    (nonzero : defining.isZero = false) :
    let denominator := Pair.Reduction.reducedDenominator numerator defining
    Bezout.Basic.CoprimeCertificate denominator (derivative denominator) := by
  let denominator := Pair.Reduction.reducedDenominator numerator defining
  let common := Dense.GCD.gcd denominator (derivative denominator)
  have denominatorNonzero : denominator.isZero = false := Pair.Reduction.reducedDenominator_isZero_false nonzero
  have commonNonzero : common.isZero = false := Dense.GCD.gcd_isZero_false (.inl denominatorNonzero)
  apply Bezout.certificateOfConstantGCD denominator (derivative denominator) commonNonzero
  by_cases degreeZero : common.natDegree = 0
  · exact degreeZero
  · obtain ⟨dim, field, point, commonRoot⟩ :=
      exists_polynomial_root common commonNonzero (Nat.pos_of_ne_zero degreeZero)
    let embedding := AlgElem.scalarRingMap field.toFinAlgebra
    have denominatorRoot : evalPolyRing embedding denominator point = 0 := by
      rw [evalPolyRing_gcd_left embedding denominator (derivative denominator) point, commonRoot, zero_mul]
    have derivativeRoot : evalPolyRing embedding (derivative denominator) point = 0 := by
      rw [evalPolyRing_gcd_right embedding denominator (derivative denominator) point, commonRoot, zero_mul]
    have originalRoot := reducedDenominator_root embedding
      (numerator := numerator) (denominator := defining) denominatorRoot
    obtain ⟨_, _, _, _, _, residue⟩ :=
      weightedResidueAtRootFor (charZero_finFieldExt charZero_rational field) embedding numeratorEval
        nonzero originalRoot
    exact ((residue denominatorRoot).1 derivativeRoot).elim

end

end Purelib.Polynomial.Dense.Rational.CauchyIndex
