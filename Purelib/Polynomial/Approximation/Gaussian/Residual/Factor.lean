module

public import Purelib.Polynomial.Approximation.Gaussian.Residual.Coprime
public import Purelib.Polynomial.Dense.Division.Basic
public import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
public import Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic
public import Purelib.Polynomial.Dense.Gaussian.Coprime.Factors
public import Purelib.Polynomial.Dense.Gaussian.Degree
import Purelib.Approximation.Gaussian.Geometric.Coherent.Tail
import Purelib.Data.Gaussian.Norm.Separation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Select a factor on a retained squarefree parameter channel

At one retained parameter sample, a coefficient Bézout identity separates
at least one of the two factor values from zero. Direct geometric evaluation
carries its norm floor to all original later samples. The unchanged product
residual and that floor give the quantitative residual of the other factor.
-/

public section

namespace Purelib.Polynomial.Approximation.Gaussian.Residual

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_mul)
open Purelib.Data.Gaussian.Norm.Bounds
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Coprime.Basic (CoprimeCertificate)
open Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic (SquarefreeCertificate)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {channel : CoherentNamed} {annihilator left right : CoefficientPolynomial}

set_option genInjectivity false in
/-- One certified factor of the original annihilator on the same original parameter channel.

The complementary factor is apart on every retained later original sample.
The selected factor uses the actual corresponding tail of the original root
sample program with its own quantitative residual.
-/
structure FactorResidual (root : Residual annihilator channel) (factor : CoefficientPolynomial) where
  /-- The complementary factor of the original root's annihilator. -/
  other : CoefficientPolynomial
  /-- The original same product factorization. -/
  product : ProductIdentity annihilator factor other
  /-- The actual starting index in the original selected root sample program. -/
  start : Nat
  /-- The positive lower quadrance of the complementary factor at every retained sample. -/
  floor : Rational
  /-- The retained norm floor is positive. -/
  floorPositive : 0 < floor
  /-- Every original sample from the retained starting index satisfies this same norm floor. -/
  otherLower : ∀ index, start ≤ index → floor ≤ normSq (other.eval (root.source.sample index))
  /-- The selected factor's quantitative residual on the unchanged original named channel. -/
  residual : Residual factor channel
  /-- The attained sampler is an actual finite tail of the original root sampler. -/
  source_eq : residual.source = root.source.drop start
  /-- Dividing the original quantitative product residual uses the same retained floor. -/
  scale_eq : residual.scale = root.scale / floor

constructive_injectivity FactorResidual

/-- Retain a factor residual using an all-later complementary norm floor on the same root. -/
def FactorResidual.ofFloor (root : Residual annihilator channel)
    (factor other : CoefficientPolynomial) (product : ProductIdentity annihilator factor other)
    (positive : 0 < factor.natDegree) (start : Nat) (floor : Rational) (floorPositive : 0 < floor)
    (otherLower : ∀ index, start ≤ index → floor ≤ normSq (other.eval (root.source.sample index))) :
    FactorResidual root factor := by
  let tail := root.source.drop start
  have bound (index : Nat) : normSq (factor.eval (tail.sample index)) ≤
      quarterRadius (root.scale / floor) index := by
    let later := start + index
    let point := root.source.sample later
    have factorSmall : normSq (factor.eval point) * floor ≤ quarterRadius root.scale later := by
      calc
        _ ≤ normSq (factor.eval point) * normSq (other.eval point) :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct
            (otherLower later (Nat.le_add_right start index)) (normSq_nonneg _)
        _ = normSq (annihilator.eval point) := by
          rewrite [eval_factorization product point, normSq_mul]
          rfl
        _ ≤ _ := root.bound later
    have division := (Field.le_div_iff_pos floorPositive).mpr
      (factorSmall.trans (quarterRadius_antitone root.scale_nonnegative (Nat.le_add_left index start)))
    change normSq (factor.eval point) ≤ _
    unfold quarterRadius at division ⊢
    rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct] at division
    rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
    exact division.trans_eq (by ring0)
  let residual : Residual factor channel :=
    ⟨positive, tail, root.equivalent.trans ((root.source.drop_equivalent start).toNamed),
      root.scale / floor, Field.div_nonneg_direct root.scale_nonnegative floorPositive.le, bound⟩
  exact ⟨other, product, start, floor, floorPositive, otherLower, residual, rfl, rfl⟩

set_option genInjectivity false in
/-- Direct geometric evaluations of one factor and its Bézout coefficient on the original root program. -/
structure FactorSide (root : Residual annihilator channel) (factor bezout : CoefficientPolynomial) where
  /-- The original Bézout coefficient evaluated on the same parameter sample program. -/
  coefficient : {value : GeometricApproximation // value = Evaluation.evaluate bezout root.source}
  /-- The actual direct evaluation of the original factor. -/
  source : {value : GeometricApproximation // value = Evaluation.evaluate factor root.source}

constructive_injectivity FactorSide

set_option genInjectivity false in
/-- A fixed finite factor observation on the original retained parameter samples.

The same two original coefficient programs and two Bézout coefficients
determine one common observation budget before the actual sample is taken.
-/
structure FactorObservation (root : Residual annihilator channel)
    (factorization : ProductIdentity annihilator left right)
    (squarefree : SquarefreeCertificate annihilator) where
  /-- Both original factors have positive degree. -/
  degrees : 0 < left.natDegree ∧ 0 < right.natDegree
  /-- The original squarefree factorization computes one actual coefficient coprimality certificate. -/
  coprime : {certificate : CoprimeCertificate left right //
    certificate = Coprime.Factors.factorsCoprime squarefree
      (Degree.Linear.isZero_false_of_natDegree_pos degrees.left) factorization}
  /-- Direct evaluations of the left factor and its Bézout coefficient on the original root program. -/
  leftEval : FactorSide root left coprime.val.left
  /-- Direct evaluations of the right factor and its Bézout coefficient on the original root program. -/
  rightEval : FactorSide root right coprime.val.right
  /-- The common lower floor before accounting for movement from the original observed state. -/
  margin : {value : Rational // value = (1 / 4 : Rational) /
    max (positiveCenterBound leftEval.coefficient.val) (positiveCenterBound rightEval.coefficient.val)}
  /-- The common actual parameter index whose movement allowance pays a quarter of the same floor. -/
  anchor : Search.Selection (max leftEval.source.val.errorScale rightEval.source.val.errorScale) 0 (margin.val / 4)
  /-- One exact original sample of the retained parameter program at the selected index. -/
  sample : {value : Canonical // value = root.source.sample anchor.stage}
  /-- The left Bézout contribution measured on the same original sample. -/
  leftNorm : {value : Rational // value = normSq (coprime.val.left.eval sample.val * left.eval sample.val)}

constructive_injectivity FactorObservation

namespace FactorObservation

variable {root : Residual annihilator channel}
variable {factorization : ProductIdentity annihilator left right} {squarefree : SquarefreeCertificate annihilator}

/-- The retained common norm floor is strictly positive. -/
theorem margin_positive (observed : FactorObservation root factorization squarefree) : 0 < observed.margin.val := by
  rewrite [observed.margin.property]
  exact Field.div_pos_direct (by decide +kernel)
    ((positiveCenterBound_positive observed.leftEval.coefficient.val).trans_le (Basic.le_max_left _ _))

/-- Evaluate the original finite factor pair after paying its common coefficient movement budget. -/
def build (root : Residual annihilator channel) (factorization : ProductIdentity annihilator left right)
    (squarefree : SquarefreeCertificate annihilator)
    (leftPositive : 0 < left.natDegree) (rightPositive : 0 < right.natDegree) :
    FactorObservation root factorization squarefree :=
  let coprime := Coprime.Factors.factorsCoprime squarefree
    (Degree.Linear.isZero_false_of_natDegree_pos leftPositive) factorization
  let leftCoefficient := Evaluation.evaluate coprime.left root.source
  let rightCoefficient := Evaluation.evaluate coprime.right root.source
  let leftSource := Evaluation.evaluate left root.source
  let rightSource := Evaluation.evaluate right root.source
  let margin := (1 / 4 : Rational) /
    max (positiveCenterBound leftCoefficient) (positiveCenterBound rightCoefficient)
  let marginPositive : 0 < margin := Field.div_pos_direct (by decide +kernel)
    ((positiveCenterBound_positive leftCoefficient).trans_le (Basic.le_max_left _ _))
  let scale := max leftSource.errorScale rightSource.errorScale
  let anchor := Search.Selection.build scale
    (leftSource.errorScale_nonneg.trans (Basic.le_max_left _ _)) 0 (margin / 4)
    (Field.div_pos_direct marginPositive (by decide +kernel))
  let sample := root.source.sample anchor.stage
  let leftNorm := normSq (coprime.left.eval sample * left.eval sample)
  ⟨⟨leftPositive, rightPositive⟩, ⟨coprime, rfl⟩,
    ⟨⟨leftCoefficient, rfl⟩, ⟨leftSource, rfl⟩⟩,
    ⟨⟨rightCoefficient, rfl⟩, ⟨rightSource, rfl⟩⟩,
    ⟨margin, rfl⟩, anchor, ⟨sample, rfl⟩, ⟨leftNorm, rfl⟩⟩

/-- An exact original division certifies its literal divisor and retained quotient as a factor pair. -/
theorem productOfDivision (divisor : CoefficientPolynomial)
    (division : DensePolynomial.DivResult annihilator divisor)
    (computed : division = annihilator.divMod divisor)
    (zero : division.remainder.isZero = true) :
    ProductIdentity annihilator divisor division.quotient := by
  apply factorizationOfCandidateEvals
  intro point _
  have equation := DensePolynomial.divMod_eval_equation annihilator divisor point
  rewrite [← computed, DensePolynomial.eval_eq_zero_of_isZero zero point, _root_.zero_add] at equation
  exact equation.symm

/-- Use the actual quotient of an exact proper division for the original finite factor observation. -/
def ofDivision (root : Residual annihilator channel) (squarefree : SquarefreeCertificate annihilator)
    (divisor : CoefficientPolynomial) (division : DensePolynomial.DivResult annihilator divisor)
    (computed : division = annihilator.divMod divisor)
    (zero : division.remainder.isZero = true) (divisorPositive : 0 < divisor.natDegree)
    (quotientPositive : 0 < division.quotient.natDegree) :
    FactorObservation root (productOfDivision divisor division computed zero) squarefree :=
  build root (productOfDivision divisor division computed zero) squarefree divisorPositive quotientPositive

/-- The same cofactor upper bound controls its value at the actual retained sample. -/
private theorem coefficientBound (observed : FactorObservation root factorization squarefree)
    (coefficient : CoefficientPolynomial) (actual : GeometricApproximation)
    (computed : actual = Evaluation.evaluate coefficient root.source)
    (upper : positiveCenterBound actual ≤
      max (positiveCenterBound observed.leftEval.coefficient.val)
        (positiveCenterBound observed.rightEval.coefficient.val)) :
    normSq (coefficient.eval observed.sample.val) ≤
      max (positiveCenterBound observed.leftEval.coefficient.val)
        (positiveCenterBound observed.rightEval.coefficient.val) := by
  have bound := normSq_sample_le_positiveCenterBound actual observed.anchor.stage
  have value : actual.sample observed.anchor.stage = coefficient.eval observed.sample.val := by
    rw [computed, observed.sample.property, Evaluation.evaluate_sample]
  exact (value ▸ bound).trans upper

/-- Moving from the actual retained sample preserves a quarter of the shared positive floor. -/
private theorem later_lower (observed : FactorObservation root factorization squarefree)
    (factor : CoefficientPolynomial) (actual : GeometricApproximation)
    (computed : actual = Evaluation.evaluate factor root.source)
    (scaleBound : actual.errorScale ≤
      max observed.leftEval.source.val.errorScale observed.rightEval.source.val.errorScale)
    (sampleBound : observed.margin.val ≤ normSq (factor.eval observed.sample.val))
    (index : Nat) (later : observed.anchor.stage ≤ index) :
    observed.margin.val / 4 ≤ normSq (factor.eval (root.source.sample index)) := by
  have movement := actual.later_close later
  have allowance := (quarterRadius_scale_mono scaleBound observed.anchor.stage).trans_lt
    (observed.anchor.allowance_eq ▸ observed.anchor.accurate)
  have sampleEq : actual.sample observed.anchor.stage = factor.eval observed.sample.val := by
    rw [computed, observed.sample.property, Evaluation.evaluate_sample]
  have laterEq : actual.sample index = factor.eval (root.source.sample index) := by
    rw [computed, Evaluation.evaluate_sample]
  have close := movement.trans allowance.le
  rewrite [sampleEq, laterEq, normSq_sub_symm] at close
  have quarterBound := Arithmetic.mul_le_mul_of_nonneg_right_direct sampleBound
    (by decide +kernel : (0 : Rational) ≤ (4 : Rational)⁻¹)
  rewrite [← div_eq_mul_inv_direct, ← div_eq_mul_inv_direct] at quarterBound
  exact quarterBound.trans (quarter_normSq_le_of_close _ _ (close.trans quarterBound))

/-- A small left Bézout contribution makes the original right factor uniformly apart. -/
def leftResidual (observed : FactorObservation root factorization squarefree)
    (small : observed.leftNorm.val ≤ 1 / 4) : FactorResidual root left := by
  have productLower : (1 / 4 : Rational) ≤
      normSq (observed.coprime.val.right.eval observed.sample.val * right.eval observed.sample.val) := by
    apply other_normSq_lower_of_sum
      (observed.coprime.val.left.eval observed.sample.val * left.eval observed.sample.val) _
    · rewrite [← observed.coprime.val.identity observed.sample.val]
      decide +kernel
    · exact observed.leftNorm.property ▸ small
  have coefficient := observed.coefficientBound observed.coprime.val.right observed.rightEval.coefficient.val
    observed.rightEval.coefficient.property (Basic.le_max_right _ _)
  have upperPositive := (positiveCenterBound_positive observed.rightEval.coefficient.val).trans_le (Basic.le_max_right
    (positiveCenterBound observed.leftEval.coefficient.val) (positiveCenterBound observed.rightEval.coefficient.val))
  have lower : observed.margin.val ≤ normSq (right.eval observed.sample.val) := by
    have swapped := (congrArg normSq (Purelib.Data.Gaussian.Basic.mul_comm
      (observed.coprime.val.right.eval observed.sample.val) (right.eval observed.sample.val))) ▸ productLower
    exact observed.margin.property.le.trans (factor_normSq_lower upperPositive coefficient swapped)
  exact FactorResidual.ofFloor root left right factorization observed.degrees.left observed.anchor.stage
    (observed.margin.val / 4) (Field.div_pos_direct observed.margin_positive (by decide +kernel))
    (observed.later_lower right observed.rightEval.source.val observed.rightEval.source.property
      (Basic.le_max_right _ _) lower)

/-- A large left Bézout contribution makes the original left factor uniformly apart. -/
def rightResidual (observed : FactorObservation root factorization squarefree)
    (large : 1 / 4 < observed.leftNorm.val) : FactorResidual root right := by
  have productLower : (1 / 4 : Rational) ≤
      normSq (left.eval observed.sample.val * observed.coprime.val.left.eval observed.sample.val) := by
    rewrite [Purelib.Data.Gaussian.Basic.mul_comm, ← observed.leftNorm.property]
    exact large.le
  have coefficient := observed.coefficientBound observed.coprime.val.left observed.leftEval.coefficient.val
    observed.leftEval.coefficient.property (Basic.le_max_left _ _)
  have upperPositive := (positiveCenterBound_positive observed.leftEval.coefficient.val).trans_le (Basic.le_max_left
    (positiveCenterBound observed.leftEval.coefficient.val) (positiveCenterBound observed.rightEval.coefficient.val))
  have lower : observed.margin.val ≤ normSq (left.eval observed.sample.val) := by
    exact observed.margin.property.le.trans (factor_normSq_lower upperPositive coefficient productLower)
  exact FactorResidual.ofFloor root right left (factorization_swap factorization)
    observed.degrees.right observed.anchor.stage
    (observed.margin.val / 4) (Field.div_pos_direct observed.margin_positive (by decide +kernel))
    (observed.later_lower left observed.leftEval.source.val observed.leftEval.source.property
      (Basic.le_max_left _ _) lower)

set_option genInjectivity false in
/-- The selected vanishing factor of the original squarefree product. -/
inductive Selection (observed : FactorObservation root factorization squarefree) where
  /-- The right factor is apart on the original tail, leaving the left factor as annihilator. -/
  | left (small : observed.leftNorm.val ≤ 1 / 4)
      (retained : {result : FactorResidual root left // result = observed.leftResidual small})
  /-- The left factor is apart on the original tail, leaving the right factor as annihilator. -/
  | right (large : 1 / 4 < observed.leftNorm.val)
      (retained : {result : FactorResidual root right // result = observed.rightResidual large})

constructive_injectivity Selection

/-- Choose the actual selected factor using only the same retained original observation. -/
def select (observed : FactorObservation root factorization squarefree) : Selection observed :=
  if small : observed.leftNorm.val ≤ 1 / 4 then
    .left small ⟨observed.leftResidual small, rfl⟩
  else
    let large := Arithmetic.lt_of_not_ge_direct small
    .right large ⟨observed.rightResidual large, rfl⟩

end FactorObservation

end Purelib.Polynomial.Approximation.Gaussian.Residual

end
