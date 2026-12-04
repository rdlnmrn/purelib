module

public import Purelib.Polynomial.Approximation.Gaussian.Residual.Origin
import Purelib.Approximation.Gaussian.Sequence.Equivalence.Power
import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Data.Gaussian.Power
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! Checked constant-cofactor zero certificates for original polynomial residuals. -/

public section

namespace Purelib.Polynomial.Approximation.Gaussian.Residual.Origin

open Purelib
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Rational.Geometric

/-- A positive original coordinate power with a constant nonzero cofactor certifies the original channel as zero.

The coefficient identity is checked against the same retained factorization.
The quantitative residual pays every comparison without root localization. -/
def zeroOfConstant {polynomial : CoefficientPolynomial} {channel : CoherentNamed}
    (residual : Residual polynomial channel) (factorization : Factorization.Origin.Decomposition polynomial)
    (positive : 0 < factorization.order)
    (same : factorization.cofactor = DensePolynomial.constant (factorization.cofactor.eval 0)) :
    Equivalence.Zero.ZeroIdentity channel := by
  let coefficient := factorization.cofactor.eval 0
  have lowerPositive : 0 < normSq coefficient := Norm.Basic.normSq_pos factorization.originNonzero
  let scale := residual.scale / normSq coefficient
  have nonnegative : 0 ≤ scale := Field.div_nonneg_direct residual.scale_nonnegative lowerPositive.le
  have powered : ∀ index, normSq (residual.source.sample index) ^ factorization.order ≤
      quarterRadius scale index := by
    intro index
    let point := residual.source.sample index
    have cofactor : factorization.cofactor.eval point = coefficient := by
      rw [same, DensePolynomial.eval_constant]
    have product := congrArg normSq (factorization.eval point)
    rw [cofactor, Norm.Basic.normSq_mul, Data.Gaussian.Power.normSq_pow] at product
    have paid : normSq point ^ factorization.order * normSq coefficient ≤
        quarterRadius residual.scale index := by
      rw [Fraction.Field.mul_comm]
      exact product ▸ residual.bound index
    have divided := (Field.le_div_iff_pos lowerPositive).mpr paid
    have quarters : quarterRadius residual.scale index / normSq coefficient =
        quarterRadius scale index := by
      dsimp only [scale]
      unfold quarterRadius
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring0
    rw [quarters] at divided
    exact divided
  let compared := Sequence.Equivalence.Power.constant_after residual.source.toApproximation 0
    factorization.order positive 0 scale nonnegative (fun index _ => by
      rw [Data.Gaussian.Basic.sub_zero]
      exact powered index)
  exact residual.equivalent.trans
    (compared.toNamed.trans (Sequence.Name.Exact.exact_toConstantNamed 0).symm)

set_option genInjectivity false in
/-- The checked original factorization either yields a constant-cofactor zero certificate or retains its mismatch. -/
inductive MonomialOutcome {polynomial : CoefficientPolynomial} {channel : CoherentNamed}
    (residual : Residual polynomial channel) (factorization : Factorization.Origin.Decomposition polynomial) where
  /-- The same positive power and constant cofactor construct the original-channel zero identity. -/
  | zero (positive : 0 < factorization.order)
      (same : factorization.cofactor = DensePolynomial.constant (factorization.cofactor.eval 0))
      (identity : Equivalence.Zero.ZeroIdentity channel)
      (identity_eq : identity = zeroOfConstant residual factorization positive same)
  /-- No positive coordinate power was found in this original factorization. -/
  | noPower (failed : ¬ 0 < factorization.order)
  /-- A positive coordinate power was found but its retained cofactor is not constant. -/
  | nonconstant (positive : 0 < factorization.order)
      (failed : factorization.cofactor ≠ DensePolynomial.constant (factorization.cofactor.eval 0))

constructive_injectivity MonomialOutcome

/-- Check the retained coordinate factorization without changing the original residual or its channel. -/
def inspectMonomial {polynomial : CoefficientPolynomial} {channel : CoherentNamed}
    (residual : Residual polynomial channel) (factorization : Factorization.Origin.Decomposition polynomial) :
    MonomialOutcome residual factorization :=
  if positive : 0 < factorization.order then
    if same : factorization.cofactor = DensePolynomial.constant (factorization.cofactor.eval 0) then
      .zero positive same (zeroOfConstant residual factorization positive same) rfl
    else .nonconstant positive same
  else .noPower positive

set_option genInjectivity false in
/-- A resolved original residual retains its initial observation and the actual deciding construction. -/
inductive MonomialResolution {polynomial : CoefficientPolynomial} {channel : CoherentNamed}
    (residual : Residual polynomial channel) where
  /-- The original initial ball itself gives an apartness preparation. -/
  | geometric (initial : Initial residual) (separated : Geometric.Preparation.Separated initial.ball)
      (result : Division.Prepared channel)
      (result_eq : result = Geometric.Preparation.fromBall residual.source channel residual.equivalent
        initial.state initial.ball initial.readback separated)
  /-- A checked constant cofactor and positive power give a zero identity. -/
  | monomial (initial : Initial residual) (preparation : Preparation residual)
      (positive : 0 < preparation.origin.order)
      (same : preparation.origin.cofactor = DensePolynomial.constant (preparation.origin.cofactor.eval 0))
      (identity : Equivalence.Zero.ZeroIdentity channel)
      (identity_eq : identity = zeroOfConstant residual preparation.origin positive same)
  /-- A failed monomial test retains its original coefficient inspection and complete fallback. -/
  | coefficient (initial : Initial residual) (preparation : Preparation residual)
      (attempt : MonomialOutcome residual preparation.origin)
      (inspection : Inspection residual)
      (inspection_eq : inspection = ⟨preparation, initial, preparation.inspect initial⟩)
      (completion : Completion inspection)

constructive_injectivity MonomialResolution

set_option genInjectivity false in
/-- A finite inspection retains the original observation and coefficient tests without localization.

The coefficient branch may remain inconclusive; it retains the actual failed
monomial test and the same inspection used by the complete resolver. -/
inductive MonomialInspection {polynomial : CoefficientPolynomial} {channel : CoherentNamed}
    (residual : Residual polynomial channel) where
  /-- The initial ball gives an apartness preparation. -/
  | geometric (initial : Initial residual) (separated : Geometric.Preparation.Separated initial.ball)
      (result : Division.Prepared channel)
      (result_eq : result = Geometric.Preparation.fromBall residual.source channel residual.equivalent
        initial.state initial.ball initial.readback separated)
  /-- The checked monomial gives an original-channel zero certificate. -/
  | monomial (initial : Initial residual) (preparation : Preparation residual)
      (positive : 0 < preparation.origin.order)
      (same : preparation.origin.cofactor = DensePolynomial.constant (preparation.origin.cofactor.eval 0))
      (identity : Equivalence.Zero.ZeroIdentity channel)
      (identity_eq : identity = zeroOfConstant residual preparation.origin positive same)
  /-- The retained coefficient inspection supplies either a decision or its unresolved tests. -/
  | coefficient (initial : Initial residual) (preparation : Preparation residual)
      (attempt : MonomialOutcome residual preparation.origin)
      (inspection : Inspection residual)
      (inspection_eq : inspection = ⟨preparation, initial, preparation.inspect initial⟩)

constructive_injectivity MonomialInspection

set_option genInjectivity false in
/-- Finite geometric retries retain each observation of the same original residual source.

Each advance follows the original refinement state and consumes one retry.
Exhaustion retains the last failed separation test and asserts no zero. -/
inductive ObservationRetry {polynomial : CoefficientPolynomial} {channel : CoherentNamed}
    (residual : Residual polynomial channel) :
    (state : Geometric.Preparation.State residual.source) →
    (observation : Geometric.Preparation.Observation residual.source channel residual.equivalent state) →
    Nat → Type 1 where
  /-- The retained observation already certifies original-channel apartness. -/
  | prepared (state : Geometric.Preparation.State residual.source)
      (observation : Geometric.Preparation.Observation residual.source channel residual.equivalent state)
      (remaining : Nat) (separated : Geometric.Preparation.Separated observation.ball)
      (result : Division.Prepared channel)
      (result_eq : result = Geometric.Preparation.fromBall residual.source channel residual.equivalent
        observation.state observation.ball observation.readback separated)
      (outcome_eq : observation.outcome = .prepared separated result result_eq) :
      ObservationRetry residual state observation remaining
  /-- No retries remain and the actual last ball is not separated. -/
  | exhausted (state : Geometric.Preparation.State residual.source)
      (observation : Geometric.Preparation.Observation residual.source channel residual.equivalent state)
      (failed : ¬ Geometric.Preparation.Separated observation.ball)
      (outcome_eq : observation.outcome = .inconclusive failed) :
      ObservationRetry residual state observation 0
  /-- Advance the same source state once and retain both observations and the remaining search. -/
  | advance (state : Geometric.Preparation.State residual.source)
      (observation : Geometric.Preparation.Observation residual.source channel residual.equivalent state)
      (remaining : Nat) (failed : ¬ Geometric.Preparation.Separated observation.ball)
      (outcome_eq : observation.outcome = .inconclusive failed)
      (next : Geometric.Preparation.Observation residual.source channel residual.equivalent state.advance)
      (next_eq : next = Geometric.Preparation.inspectAt residual.source channel residual.equivalent state.advance)
      (tail : ObservationRetry residual state.advance next remaining) :
      ObservationRetry residual state observation (remaining + 1)

constructive_injectivity ObservationRetry

/-- Search the retained source with at most the requested number of additional geometric observations. -/
def ObservationRetry.run {polynomial : CoefficientPolynomial} {channel : CoherentNamed}
    (residual : Residual polynomial channel) (state : Geometric.Preparation.State residual.source)
    (observation : Geometric.Preparation.Observation residual.source channel residual.equivalent state) :
    (budget : Nat) → ObservationRetry residual state observation budget
  | 0 =>
    match outcome : observation.outcome with
    | .prepared separated result resultEq => .prepared state observation 0 separated result resultEq outcome
    | .inconclusive failed => .exhausted state observation failed outcome
  | remaining + 1 =>
    match outcome : observation.outcome with
    | .prepared separated result resultEq =>
      .prepared state observation (remaining + 1) separated result resultEq outcome
    | .inconclusive failed =>
      let next := Geometric.Preparation.inspectAt residual.source channel residual.equivalent state.advance
      .advance state observation remaining failed outcome next rfl (run residual state.advance next remaining)

/-- Count the actual additional geometric observations made by a retained retry. -/
def ObservationRetry.spent {polynomial : CoefficientPolynomial} {channel : CoherentNamed}
    {residual : Residual polynomial channel} {state : Geometric.Preparation.State residual.source}
    {observation : Geometric.Preparation.Observation residual.source channel residual.equivalent state}
    {budget : Nat} (retry : ObservationRetry residual state observation budget) : Nat :=
  match retry with
  | .prepared .. => 0
  | .exhausted .. => 0
  | .advance _ _ _ _ _ _ _ tail => tail.spent + 1

/-- A retained retry uses no more geometric observations than requested. -/
theorem ObservationRetry.spent_le {polynomial : CoefficientPolynomial} {channel : CoherentNamed}
    {residual : Residual polynomial channel} {state : Geometric.Preparation.State residual.source}
    {observation : Geometric.Preparation.Observation residual.source channel residual.equivalent state}
    {budget : Nat} (retry : ObservationRetry residual state observation budget) : retry.spent ≤ budget := by
  induction retry with
  | prepared => exact Nat.zero_le _
  | exhausted => exact Nat.le_refl 0
  | advance _ _ _ _ _ _ _ _ ih => exact Nat.succ_le_succ ih

/-- Read a prepared original channel only if an actual retained observation certified separation. -/
def ObservationRetry.prepared? {polynomial : CoefficientPolynomial} {channel : CoherentNamed}
    {residual : Residual polynomial channel} {state : Geometric.Preparation.State residual.source}
    {observation : Geometric.Preparation.Observation residual.source channel residual.equivalent state}
    {budget : Nat} (retry : ObservationRetry residual state observation budget) : Option (Division.Prepared channel) :=
  match retry with
  | .prepared _ _ _ _ result _ _ => some result
  | .exhausted .. => none
  | .advance _ _ _ _ _ _ _ tail => tail.prepared?

/-- Retry the same cached coefficient inspection without recomputing its initial observation or coefficient data. -/
def Inspection.retry {polynomial : CoefficientPolynomial} {channel : CoherentNamed}
    {residual : Residual polynomial channel} (inspection : Inspection residual) (budget : Nat) :=
  ObservationRetry.run residual _ inspection.initial budget

/-- Compute the finite tests shared by bounded attempts and complete resolution. -/
def inspectMonomialResidual {polynomial : CoefficientPolynomial} {channel : CoherentNamed}
    (residual : Residual polynomial channel) : MonomialInspection residual :=
  let initial := Geometric.Preparation.inspectInitial residual.source channel residual.equivalent
  match initial.outcome with
  | .prepared separated result resultEq => .geometric initial separated result resultEq
  | .inconclusive _ =>
    let preparation := prepare residual
    let attempt := inspectMonomial residual preparation.origin
    match attempt with
    | .zero positive same identity identityEq => .monomial initial preparation positive same identity identityEq
    | .noPower _ =>
      let inspection : Inspection residual := ⟨preparation, initial, preparation.inspect initial⟩
      .coefficient initial preparation attempt inspection rfl
    | .nonconstant _ _ =>
      let inspection : Inspection residual := ⟨preparation, initial, preparation.inspect initial⟩
      .coefficient initial preparation attempt inspection rfl

/-- Complete the same finite inspection, invoking localization only for its unresolved coefficient case. -/
def MonomialInspection.complete {polynomial : CoefficientPolynomial} {channel : CoherentNamed}
    {residual : Residual polynomial channel} (inspection : MonomialInspection residual) :
    MonomialResolution residual :=
  match inspection with
  | .geometric initial separated result resultEq => .geometric initial separated result resultEq
  | .monomial initial preparation positive same identity identityEq =>
    .monomial initial preparation positive same identity identityEq
  | .coefficient initial preparation attempt observed observedEq =>
    .coefficient initial preparation attempt observed observedEq observed.complete

/-- Read the certified original-channel decision from the retained resolution branch. -/
def MonomialResolution.decision {polynomial : CoefficientPolynomial} {channel : CoherentNamed}
    {residual : Residual polynomial channel} (resolution : MonomialResolution residual) :
    Division.Prepared.Decision channel :=
  match resolution with
  | .geometric _ _ result _ => .prepared result
  | .monomial _ _ _ _ identity _ => .excluded identity
  | .coefficient _ _ _ _ _ completion => completion.decision

/-- Resolve an original residual using its initial ball, a checked monomial, or complete coefficient localization.

The original ball is tested first. Otherwise the retained coefficient caches
are shared by the monomial check and the complete fallback. -/
def resolveMonomial {polynomial : CoefficientPolynomial} {channel : CoherentNamed}
    (residual : Residual polynomial channel) : MonomialResolution residual :=
  (inspectMonomialResidual residual).complete

end Purelib.Polynomial.Approximation.Gaussian.Residual.Origin
