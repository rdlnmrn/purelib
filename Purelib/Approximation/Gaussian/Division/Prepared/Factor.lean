module

public import Purelib.Approximation.Gaussian.Division.Prepared.FromEvidence
public import Purelib.Approximation.Gaussian.Equivalence.Zero
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Approximation.Gaussian.Name.Apart.Sampling
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Bridge
import Purelib.Data.Gaussian.Norm.Separation
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Refinement.State
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Gaussian.Process.Apart.Possible
import Purelib.Approximation.Gaussian.Process.Based
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Preparing an original factor of an operationally nonzero product

A supplied comparison of the original product with a nonzero exact point
computes a finite product comparison and an additional operand sample index.
The cached second operand witness is bounded, so every candidate at the same
retained first operand state has an explicit positive lower squared norm.
-/

public section

namespace Purelib.Approximation.Gaussian.Division.Prepared.Factor

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Sequence
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction

/-- A uniform positive bound for the original second operand's canonical witnesses. -/
@[expose] def upper (right : CoherentNamed) : Rational := 2 * (1 + right.name.process.centerBound)

/-- The original centre bound makes the canonical-witness upper bound strictly positive. -/
theorem upper_positive (right : CoherentNamed) : 0 < upper right := by
  have shifted := Order.Arithmetic.add_le_add_direct (show (1 : Rational) ≤ 1 from Order.Basic.le_refl _)
    right.name.process.centerBound_nonneg
  rewrite [add_zero] at shifted
  exact Order.Arithmetic.mul_pos_direct (by decide) ((by decide : (0 : Rational) < 1).trans_le shifted)

/-- Retained original operands, nonzero comparison point, and supplied product identity. -/
structure Inputs (left right : CoherentNamed) (point : Basic.Canonical) where
  /-- The entire original first operand retained as executable data. -/
  first : CoherentNamed
  /-- The retained first operand is the original input owner. -/
  first_eq : first = left
  /-- The entire original second operand retained as executable data. -/
  second : CoherentNamed
  /-- The retained second operand is the original input owner. -/
  second_eq : second = right
  /-- The actual exact nonzero comparison point. -/
  value : Basic.Canonical
  /-- The retained point is the original requested point. -/
  value_eq : value = point
  /-- The supplied operational relation between the original product and exact point. -/
  identity : NamedEquivalent (CoherentNamed.mul left right).name (Coherence.exact point).name

/-- Defining equations and positivity laws for cached factor-separation budgets. -/
structure BudgetsLaws (right : CoherentNamed) (point : Basic.Canonical)
    (norm bound target precision : Rational) : Prop where
  /-- The squared norm is computed from the same original point. -/
  norm_eq : norm = Norm.Basic.normSq point
  /-- The cached norm is strictly positive. -/
  norm_positive : 0 < norm
  /-- The bound uses the original second operand's centre bound. -/
  bound_eq : bound = upper right
  /-- The cached witness bound is strictly positive. -/
  bound_positive : 0 < bound
  /-- The comparison tolerance pays one sixteenth of the retained norm. -/
  target_eq : target = norm / 16
  /-- The comparison request is strictly positive. -/
  target_positive : 0 < target
  /-- The operand request pays the same comparison tolerance and second factor bound. -/
  precision_eq : precision = target / (4 * bound)
  /-- The extra operand request is strictly positive. -/
  precision_positive : 0 < precision

/-- Cached positive norm, witness upper bound, comparison tolerance, and operand precision budgets. -/
structure Budgets (right : CoherentNamed) (point : Basic.Canonical) where
  /-- The cached point squared norm. -/
  norm : Rational
  /-- The actual cached second operand witness bound. -/
  bound : Rational
  /-- The product-comparison squared tolerance. -/
  target : Rational
  /-- The extra original first operand squared-radius request. -/
  precision : Rational
  /-- Defining equations and positivity laws for these budgets. -/
  laws : BudgetsLaws right point norm bound target precision

namespace Budgets

variable {right : CoherentNamed} {point : Basic.Canonical}

/-- The squared norm is computed from the same original point. -/
theorem norm_eq (budgets : Budgets right point) : budgets.norm = Norm.Basic.normSq point :=
  budgets.laws.norm_eq

/-- The cached norm is strictly positive. -/
theorem norm_positive (budgets : Budgets right point) : 0 < budgets.norm :=
  budgets.laws.norm_positive

/-- The bound uses the original second operand's centre bound. -/
theorem bound_eq (budgets : Budgets right point) : budgets.bound = upper right :=
  budgets.laws.bound_eq

/-- The cached witness bound is strictly positive. -/
theorem bound_positive (budgets : Budgets right point) : 0 < budgets.bound :=
  budgets.laws.bound_positive

/-- The comparison tolerance pays one sixteenth of the retained norm. -/
theorem target_eq (budgets : Budgets right point) : budgets.target = budgets.norm / 16 :=
  budgets.laws.target_eq

/-- The comparison request is strictly positive. -/
theorem target_positive (budgets : Budgets right point) : 0 < budgets.target :=
  budgets.laws.target_positive

/-- The operand request pays the same comparison tolerance and second factor bound. -/
theorem precision_eq (budgets : Budgets right point) :
    budgets.precision = budgets.target / (4 * budgets.bound) :=
  budgets.laws.precision_eq

/-- The extra operand request is strictly positive. -/
theorem precision_positive (budgets : Budgets right point) : 0 < budgets.precision :=
  budgets.laws.precision_positive

end Budgets

/-- Cached sampled product approximation, finite comparison, and refined common sample stage. -/
structure ComparisonStage (left right : CoherentNamed) (point : Basic.Canonical)
    (target precision : Rational) where
  /-- The actual canonical equal-index product approximation. -/
  product : ApproximationData
  /-- The cached approximation uses these same original operand names. -/
  product_eq : product = Sequence.Arithmetic.Product.sampledProductApproximation left.name right.name
  /-- The finite comparison at the actual cached product and request. -/
  comparison : Comparison product (Name.Sampling.approximation (Coherence.exact point).name) 0 0 target
  /-- The actual common operand sample index. -/
  index : Nat
  /-- The common index is the computed radius refinement after the original product comparison. -/
  index_eq : index = Search.firstQuarterBelow 1 comparison.leftIndex precision
  /-- The common index meets the retained comparison's original product stage. -/
  index_ge : comparison.leftIndex ≤ index

/-- Cached original first-operand sampling state, witness, and enclosure radius at the common stage. -/
structure FirstSample (left : CoherentNamed) (index : Nat) (precision : Rational) where
  /-- The original first operand state and canonical retry position. -/
  source : Refinement.State left
  /-- The retained source is the exact original canonical sampling state. -/
  source_eq : source.source = Process.Sampling.stateAt left.name.process left.name.state index
  /-- The retained canonical retry position follows all performed sampling steps. -/
  next_eq : source.nextIndex = index + 1
  /-- The cached first operand witness. -/
  witness : Basic.Canonical
  /-- The witness is read from the same cached source state. -/
  witness_eq : witness = (left.name.process.witness source.source).val
  /-- The cached witness is possible at the actual retained first operand state. -/
  possible : left.name.process.Possible source.source witness
  /-- The cached first operand enclosure radius. -/
  radius : Rational
  /-- The radius is read from the same original retained first operand state. -/
  radius_eq : radius = (left.name.process.ball source.source).radiusSq
  /-- The actual retained source meets the extra operand precision request. -/
  radius_lt : radius < precision

/-- Cached original second-operand sampling state, witness, and upper norm bound at the common stage. -/
structure SecondSample (right : CoherentNamed) (index : Nat) (bound : Rational) where
  /-- The cached original second operand sampling state. -/
  source : right.name.process.State
  /-- The second operand state uses the same original common sample index. -/
  source_eq : source = Process.Sampling.stateAt right.name.process right.name.state index
  /-- The cached second operand witness. -/
  witness : Basic.Canonical
  /-- The witness is read from the actual cached second operand state. -/
  witness_eq : witness = (right.name.process.witness source).val
  /-- The cached second operand witness meets the retained original bound. -/
  bounded : Norm.Basic.normSq witness ≤ bound

/-- Cached original operand observations and budgets certifying separation of the first product factor. -/
structure Observation (left right : CoherentNamed) (point : Basic.Canonical) where
  /-- Retained original operands, comparison point, and supplied product identity. -/
  inputs : Inputs left right point
  /-- Retained positive norm, witness bound, comparison tolerance, and operand precision budgets. -/
  budgets : Budgets right point
  /-- Retained product approximation, comparison, and common sampling stage. -/
  stage : ComparisonStage left right point budgets.target budgets.precision
  /-- Retained first-operand sampling state, witness, and enclosure radius. -/
  firstSample : FirstSample left stage.index budgets.precision
  /-- Retained second-operand sampling state, witness, and upper bound. -/
  secondSample : SecondSample right stage.index budgets.bound
  /-- The actual cached operand witnesses meet the retained product-comparison tolerance. -/
  product_close : Norm.Basic.normSq (firstSample.witness * secondSample.witness - point) < budgets.target

constructive_injectivity Observation

/-- Compute an original-factor separation observation from a supplied operational nonzero product identity. -/
@[expose] def observe (left right : CoherentNamed) (point : Basic.Canonical)
    (nonzero : point ≠ 0)
    (identity : NamedEquivalent (CoherentNamed.mul left right).name (Coherence.exact point).name) :
    Observation left right point := by
  let norm := Norm.Basic.normSq point
  have normPositive : 0 < norm := Norm.Basic.normSq_pos nonzero
  let bound := upper right
  have boundPositive : 0 < bound := upper_positive right
  let target := norm / 16
  have targetPositive : 0 < target := Order.Field.div_pos_direct normPositive (by decide)
  let precision := target / (4 * bound)
  have denominatorPositive : 0 < 4 * bound := Order.Arithmetic.mul_pos_direct (by decide) boundPositive
  have precisionPositive : 0 < precision := Order.Field.div_pos_direct targetPositive denominatorPositive
  let product := Sequence.Arithmetic.Product.sampledProductApproximation left.name right.name
  let bridge := Name.Coherent.Arithmetic.Product.Bridge.coherentMul_toNamed left right
  let productIdentity := Equivalent.trans (Equivalent.symm (Equivalent.toNamed_sampling product))
    (NamedEquivalent.trans (NamedEquivalent.symm bridge) identity)
  let comparison := productIdentity.compare 0 0 target targetPositive
  let index := Search.firstQuarterBelow 1 comparison.leftIndex precision
  have indexGe : comparison.leftIndex ≤ index := Search.firstQuarterBelow_ge 1 comparison.leftIndex precision
  have indexAccurate : Process.Sampling.refinementTarget index < precision :=
    Search.firstQuarterBelow_accurate 1 (by decide) comparison.leftIndex precision precisionPositive
  let source := Refinement.State.sampled left index
  let sourceState := source.source
  let secondSource := Process.Sampling.stateAt right.name.process right.name.state index
  let firstWitness := (left.name.process.witness sourceState).val
  let secondWitness := (right.name.process.witness secondSource).val
  let radius := (left.name.process.ball sourceState).radiusSq
  have close := comparison.close indexGe (Nat.le_refl comparison.rightIndex)
  change Norm.Basic.normSq (firstWitness * secondWitness - point) < target at close
  exact
    { inputs :=
        { first := left
          first_eq := rfl
          second := right
          second_eq := rfl
          value := point
          value_eq := rfl
          identity := identity }
      budgets :=
        { norm := norm
          bound := bound
          target := target
          precision := precision
          laws :=
            { norm_eq := rfl
              norm_positive := normPositive
              bound_eq := rfl
              bound_positive := boundPositive
              target_eq := rfl
              target_positive := targetPositive
              precision_eq := rfl
              precision_positive := precisionPositive } }
      stage :=
        { product := product
          product_eq := rfl
          comparison := comparison
          index := index
          index_eq := rfl
          index_ge := indexGe }
      firstSample :=
        { source := source
          source_eq := Refinement.State.sampled_source left index
          next_eq := Refinement.State.sampled_nextIndex left index
          witness := firstWitness
          witness_eq := rfl
          possible := (left.name.process.witness sourceState).property
          radius := radius
          radius_eq := rfl
          radius_lt := (Refinement.State.sampled_accurate left index).trans indexAccurate }
      secondSample :=
        { source := secondSource
          source_eq := rfl
          witness := secondWitness
          witness_eq := rfl
          bounded := Process.Sampling.witnessAt_bounded right.name.process right.name.state index }
      product_close := close }

/-- Four retained product tolerances equal one quarter of the same cached point norm. -/
theorem Observation.four_target {left right : CoherentNamed} {point : Basic.Canonical}
    (observation : Observation left right point) : 4 * observation.budgets.target = observation.budgets.norm / 4 := by
  apply Field.mul_right_cancel_of_ne (c := (4 : Rational)) (by decide)
  calc
    (4 * observation.budgets.target) * 4 = observation.budgets.target * 16 := by ring1
    _ = observation.budgets.norm := by
      rewrite [observation.budgets.target_eq]
      exact Field.div_mul_cancel_of_ne _ _ (by decide)
    _ = (observation.budgets.norm / 4) * 4 := (Field.div_mul_cancel_of_ne _ _ (by decide)).symm

/-- Every original candidate at the cached first operand state meets the computed positive factor lower bound. -/
theorem Observation.candidate_lower {left right : CoherentNamed} {point : Basic.Canonical}
    (observation : Observation left right point) {value : Basic.Canonical}
    (possible : left.name.process.Possible observation.firstSample.source.source value) :
    observation.budgets.norm / 4 / observation.budgets.bound ≤ Norm.Basic.normSq value := by
  let budgets := observation.budgets
  let first := observation.firstSample
  let second := observation.secondSample
  let center := (left.name.process.ball first.source.source).center
  have valueInside := left.name.process.possible_inside possible
  have witnessInside := left.name.process.possible_inside first.possible
  change Norm.Basic.normSq (value - center) ≤ _ at valueInside
  change Norm.Basic.normSq (first.witness - center) ≤ _ at witnessInside
  rewrite [← first.radius_eq] at valueInside witnessInside
  have reverseInside : Norm.Basic.normSq (center - first.witness) ≤ first.radius := by
    rewrite [Norm.Bounds.normSq_sub_symm]
    exact witnessInside
  have deviation : Norm.Basic.normSq (value - first.witness) ≤ 4 * first.radius := by
    calc
      Norm.Basic.normSq (value - first.witness) ≤
          2 * (Norm.Basic.normSq (value - center) + Norm.Basic.normSq (center - first.witness)) :=
        Norm.Bounds.normSq_sub_le_via value center first.witness
      _ ≤ 2 * (first.radius + first.radius) :=
        Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Order.Arithmetic.add_le_add_direct valueInside reverseInside) (by decide)
      _ = 4 * first.radius := by ring1
  have radiusNonnegative : 0 ≤ first.radius := by
    rewrite [first.radius_eq]
    exact (left.name.process.ball first.source.source).radiusSq_nonneg
  have denominatorPositive : 0 < 4 * budgets.bound :=
    Order.Arithmetic.mul_pos_direct (by decide) budgets.bound_positive
  have movement : Norm.Basic.normSq ((value - first.witness) * second.witness) < budgets.target := by
    calc
      Norm.Basic.normSq ((value - first.witness) * second.witness) =
          Norm.Basic.normSq (value - first.witness) * Norm.Basic.normSq second.witness :=
        Norm.Basic.normSq_mul _ _
      _ ≤ (4 * first.radius) * budgets.bound :=
        Order.Arithmetic.mul_le_mul_direct deviation second.bounded
          (Norm.Basic.normSq_nonneg second.witness)
          (Order.Arithmetic.mul_nonneg_direct (by decide) radiusNonnegative)
      _ = first.radius * (4 * budgets.bound) := by ring1
      _ < budgets.precision * (4 * budgets.bound) :=
        Order.Arithmetic.mul_lt_mul_of_pos_right_direct first.radius_lt denominatorPositive
      _ = budgets.target := by
        rewrite [budgets.precision_eq]
        exact Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne'
  have movement_eq : value * second.witness - first.witness * second.witness =
      (value - first.witness) * second.witness := by ring1
  have productClose : Norm.Basic.normSq (value * second.witness - point) < 4 * budgets.target := by
    calc
      Norm.Basic.normSq (value * second.witness - point) ≤
          2 * (Norm.Basic.normSq (value * second.witness - first.witness * second.witness) +
            Norm.Basic.normSq (first.witness * second.witness - point)) :=
        Norm.Bounds.normSq_sub_le_via _ _ _
      _ < 2 * (budgets.target + budgets.target) := by
        rewrite [movement_eq]
        exact Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by decide)
          (Order.Arithmetic.add_lt_add_direct movement observation.product_close)
      _ = 4 * budgets.target := by ring1
  rewrite [observation.four_target] at productClose
  have reverseClose : Norm.Basic.normSq (point - value * second.witness) ≤ Norm.Basic.normSq point / 4 := by
    rewrite [Norm.Bounds.normSq_sub_symm, ← budgets.norm_eq]
    exact productClose.le
  have productLower := Norm.Bounds.quarter_normSq_le_of_close point (value * second.witness) reverseClose
  rewrite [← budgets.norm_eq] at productLower
  exact Norm.Bounds.factor_normSq_lower budgets.bound_positive second.bounded productLower

/-- The retained observation gives candidate apartness throughout the future of its original first operand state. -/
def Observation.evidence {left right : CoherentNamed} {point : Basic.Canonical}
    (observation : Observation left right point) :
    Process.Apart.Possible.PossibleApart
      (Process.Based.based left.name.process observation.firstSample.source.source) where
  lowerSq := observation.budgets.norm / 4 / observation.budgets.bound
  positive := Order.Field.div_pos_direct
    (Order.Field.div_pos_direct observation.budgets.norm_positive (by decide)) observation.budgets.bound_positive
  lower := by
    intro state value possible
    exact observation.candidate_lower (state.persists possible)

/-- Prepare the original first operand using the same retained source and computed candidate lower bound. -/
def Observation.prepare {left right : CoherentNamed} {point : Basic.Canonical}
    (observation : Observation left right point) : Prepared left :=
  Prepared.ofEvidence observation.firstSample.source observation.evidence

end Purelib.Approximation.Gaussian.Division.Prepared.Factor

namespace Purelib.Approximation.Gaussian.Division.Prepared

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Equivalence

/-- A prepared original factor of an operationally zero product certifies that its actual other factor is zero. -/
def zero_other_factor {left : CoherentNamed} (prepared : Prepared left) (right : CoherentNamed)
    (identity : Zero.ZeroIdentity (CoherentNamed.mul left right)) : Zero.ZeroIdentity right := by
  have actualProduct := NamedEquivalent.trans
    (Congruence.coherentMul_respects prepared.denominator left right right
      (NamedEquivalent.symm prepared.equivalent) (NamedEquivalent.refl _)) identity
  have sameProducts := NamedEquivalent.trans actualProduct
    (NamedEquivalent.symm (Arithmetic.Mul.coherentMul_zero_right prepared.denominator))
  exact Cancellation.coherentMul_cancel_left prepared.denominator right (Coherence.exact 0)
    prepared.apart sameProducts


open Purelib.Approximation.Gaussian.Geometric

/-- Prepare the right factor of an operationally separated product.

One comparison transfers the prepared product's positive floor to the synchronized product samples.
The left factor's retained upper bound then separates the right samples at that same stage.
-/
def rightFactor {left right : CoherentNamed} (prepared : Prepared (left.mul right)) : Prepared right := by
  let a := GeometricApproximation.ofNamed left.name
  let b := GeometricApproximation.ofNamed right.name
  let product := a.mul b
  let anchor := GeometricApproximation.ofNamed prepared.denominator.name
  have ea := GeometricApproximation.ofNamed_equivalent left.name
  have eb := GeometricApproximation.ofNamed_equivalent right.name
  have same := (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects left
    (CoherentNamed.ofApproximation a.toApproximation) right (CoherentNamed.ofApproximation b.toApproximation)
    ea.symm eb.symm).trans (Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
      a.toApproximation b.toApproximation product.toApproximation (fun _ => rfl))
  let apart := anchor.possibleApart _ prepared.apart.certificate.positive
    (Name.Apart.Sampling.sampled_lower prepared.denominator prepared.apart)
  let tail := GeometricApproximation.ApartTail.ofEquivalent product anchor apart
    (product.equivalent_of_named anchor (same.symm.trans (prepared.equivalent.trans
      (GeometricApproximation.ofNamed_equivalent prepared.denominator.name).symm)))
  let factor := GeometricApproximation.ApartTail.leftFactor b a product
    (fun n => mul_comm (a.sample n) (b.sample n)) tail
  exact ⟨factor.value, factor.apart, eb.symm.trans factor.equivalent⟩

end Purelib.Approximation.Gaussian.Division.Prepared

end
