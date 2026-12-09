module

import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.RationalFunctions.Multivariate.Differential
public import Purelib.Polynomial.Multivariate.Rational.Homogeneous
public import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Retained guarded common-denominator composition

Both original coordinate quotients supply one shared denominator and two
cleared numerator caches. Each original outer numerator and denominator is
homogeneously substituted at one computed degree. Retaining an additional
source-denominator factor preserves every original coordinate guard, even
for a constant outer expression. Formal coefficient identities compare the
result with the original unreduced composition without executing that old
construction to produce runtime provenance.
-/

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction.Composition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data
open Purelib.Polynomial.Multivariate (Sparse)

set_option genInjectivity false in
/-- Shared polynomial clearing caches indexed by the same two original rational coordinate owners.

The original coordinate quotients remain the indices. This bank adds their
actual denominator product and two cross-multiplied numerators; it introduces
no replacement map, domain or scalar coefficient owner.
-/
structure Source {arity : Nat} (coordinates : Fin 2 → RationalFunction arity) where
  /-- The shared product retains both original coordinate denominators. -/
  denominator : Sparse Rational arity
  /-- The actual product uses those same original denominator owners. -/
  denominator_eq : denominator = Sparse.mul (coordinates 0).denominator (coordinates 1).denominator
  /-- The first retained numerator is cleared by the second original denominator. -/
  first : Sparse Rational arity
  /-- The first clearing consumes those same original coefficient tables. -/
  first_eq : first = Sparse.mul (coordinates 0).numerator (coordinates 1).denominator
  /-- The second retained numerator is cleared by the first original denominator. -/
  second : Sparse Rational arity
  /-- The second clearing consumes those same original coefficient tables. -/
  second_eq : second = Sparse.mul (coordinates 1).numerator (coordinates 0).denominator

constructive_injectivity Source

namespace Source

/-- Adopt all original shared clearing caches with their exact input-owner construction equations. -/
@[expose] def ofCaches {arity : Nat} (coordinates : Fin 2 → RationalFunction arity)
    (denominator : Sparse Rational arity)
    (denominator_eq : denominator = Sparse.mul (coordinates 0).denominator (coordinates 1).denominator)
    (first : Sparse Rational arity)
    (first_eq : first = Sparse.mul (coordinates 0).numerator (coordinates 1).denominator)
    (second : Sparse Rational arity)
    (second_eq : second = Sparse.mul (coordinates 1).numerator (coordinates 0).denominator) : Source coordinates :=
  ⟨denominator, denominator_eq, first, first_eq, second, second_eq⟩

/-- Compute each shared original denominator and cleared numerator once. -/
@[expose] def ofCoordinates {arity : Nat} (coordinates : Fin 2 → RationalFunction arity) : Source coordinates :=
  let denominator := Sparse.mul (coordinates 0).denominator (coordinates 1).denominator
  let first := Sparse.mul (coordinates 0).numerator (coordinates 1).denominator
  let second := Sparse.mul (coordinates 1).numerator (coordinates 0).denominator
  ofCaches coordinates denominator rfl first rfl second rfl

/-- The actual original two-coordinate domain retains both original denominator witnesses. -/
@[expose] def Defined {arity : Nat} {coordinates : Fin 2 → RationalFunction arity}
    (_source : Source coordinates) (environment : Fin arity → Rational) : Prop :=
  (coordinates 0).Defined environment ∧ (coordinates 1).Defined environment

/-- Decide both original coordinate denominator conditions by their retained finite coefficient readings. -/
instance definedDecidable {arity : Nat} {coordinates : Fin 2 → RationalFunction arity}
    (source : Source coordinates) (environment : Fin arity → Rational) : Decidable (source.Defined environment) :=
  inferInstanceAs (Decidable ((coordinates 0).Defined environment ∧ (coordinates 1).Defined environment))

/-- Both displayed coordinate domain witnesses give every original bounded coordinate domain. -/
theorem coordinate_defined {arity : Nat} {coordinates : Fin 2 → RationalFunction arity}
    (source : Source coordinates) (environment : Fin arity → Rational) (defined : source.Defined environment)
    (axis : Fin 2) : (coordinates axis).Defined environment := by
  rcases axis with ⟨position, bounded⟩
  cases position with
  | zero => exact defined.1
  | succ position =>
      cases position with
      | zero => exact defined.2
      | succ position => omega0

/-- The shared original denominator is nonzero exactly on both original coordinate domains. -/
theorem defined_iff {arity : Nat} {coordinates : Fin 2 → RationalFunction arity}
    (source : Source coordinates) (environment : Fin arity → Rational) :
    source.Defined environment ↔ source.denominator.eval environment ≠ 0 := by
  rewrite [source.denominator_eq, Sparse.eval_mul]
  constructor
  · intro defined
    exact Fraction.Field.mul_ne_zero_direct defined.1 defined.2
  · intro nonzero
    constructor
    · intro zero
      apply nonzero
      rewrite [zero]
      exact Fraction.Field.zero_mul_direct _
    · intro zero
      apply nonzero
      rewrite [zero]
      exact Fraction.Field.mul_zero_direct _

section SquareCoordinates

open Purelib.Data.Rat.Fraction.Order

/-- The retained first cross numerator reads its actual quotient times the shared denominator. -/
theorem first_eval {arity : Nat} {coordinates : Fin 2 → RationalFunction arity}
    (source : Source coordinates) (environment : Fin arity → Rational) (defined : source.Defined environment) :
    source.first.eval environment = (coordinates 0).eval environment * source.denominator.eval environment := by
  rewrite [source.first_eq, source.denominator_eq, Sparse.eval_mul, Sparse.eval_mul,
    RationalFunction.numerator_eval _ _ defined.1]
  ring1

/-- The retained second cross numerator reads its actual quotient times the same shared denominator. -/
theorem second_eval {arity : Nat} {coordinates : Fin 2 → RationalFunction arity}
    (source : Source coordinates) (environment : Fin arity → Rational) (defined : source.Defined environment) :
    source.second.eval environment = (coordinates 1).eval environment * source.denominator.eval environment := by
  rewrite [source.second_eq, source.denominator_eq, Sparse.eval_mul, Sparse.eval_mul,
    RationalFunction.numerator_eval _ _ defined.2]
  ring1

/-- Clear both original quotient coordinates by the square of their same retained common denominator.

The two original cross numerators and shared denominator remain the cache
parents. Multiplying each cross numerator once by that same denominator
produces polynomial coordinates with a positive scaling on every original
domain, without replacing either original quotient.
-/
def squareCoordinates {arity : Nat} {coordinates : Fin 2 → RationalFunction arity}
    (source : Source coordinates) : Data.Vector (Sparse Rational arity) 2 :=
  let denominator := source.denominator
  .cons (Sparse.mul source.first denominator) (.cons (Sparse.mul source.second denominator) .nil)

/-- The first retained polynomial coordinate has its genuine denominator-square scaling. -/
theorem squareCoordinates_zero {arity : Nat} {coordinates : Fin 2 → RationalFunction arity}
    (source : Source coordinates) (environment : Fin arity → Rational) (defined : source.Defined environment) :
    ((source.squareCoordinates).get 0).eval environment =
      source.denominator.eval environment ^ 2 * (coordinates 0).eval environment := by
  change (Sparse.mul source.first source.denominator).eval environment = _
  rewrite [Sparse.eval_mul, source.first_eval environment defined]
  ring1

/-- The second polynomial coordinate retains the same genuine denominator-square scaling. -/
theorem squareCoordinates_one {arity : Nat} {coordinates : Fin 2 → RationalFunction arity}
    (source : Source coordinates) (environment : Fin arity → Rational) (defined : source.Defined environment) :
    ((source.squareCoordinates).get 1).eval environment =
      source.denominator.eval environment ^ 2 * (coordinates 1).eval environment := by
  change (Sparse.mul source.second source.denominator).eval environment = _
  rewrite [Sparse.eval_mul, source.second_eval environment defined]
  ring1

/-- The squared norm of the same polynomial pair has its exact original squared scaling factor. -/
theorem squareCoordinates_normSq {arity : Nat} {coordinates : Fin 2 → RationalFunction arity}
    (source : Source coordinates) (environment : Fin arity → Rational) (defined : source.Defined environment) :
    ((source.squareCoordinates).get 0).eval environment ^ 2 +
      ((source.squareCoordinates).get 1).eval environment ^ 2 =
        (source.denominator.eval environment ^ 2) ^ 2 *
          ((coordinates 0).eval environment ^ 2 + (coordinates 1).eval environment ^ 2) := by
  rewrite [source.squareCoordinates_zero environment defined, source.squareCoordinates_one environment defined]
  ring1

/-- Genuine quotient-norm and denominator-square bounds give a true floor for the same cleared polynomial pair.

Both bounds concern actual supplied original cache readings. The result
retains their multiplicative scaling; it assumes no path, scanner or
source-integral relation.
-/
theorem squareCoordinates_normSq_lower {arity : Nat} {coordinates : Fin 2 → RationalFunction arity}
    (source : Source coordinates) (environment : Fin arity → Rational) (defined : source.Defined environment)
    (denominatorFloor vectorFloor : Rational) (denominatorNonnegative : 0 ≤ denominatorFloor)
    (vectorNonnegative : 0 ≤ vectorFloor)
    (denominatorLower : denominatorFloor ≤ source.denominator.eval environment ^ 2)
    (vectorLower : vectorFloor ≤ (coordinates 0).eval environment ^ 2 + (coordinates 1).eval environment ^ 2) :
    denominatorFloor ^ 2 * vectorFloor ≤ ((source.squareCoordinates).get 0).eval environment ^ 2 +
      ((source.squareCoordinates).get 1).eval environment ^ 2 := by
  have squared := Arithmetic.mul_le_mul_direct denominatorLower denominatorLower
    denominatorNonnegative (Arithmetic.sq_nonneg_direct _)
  have actual : denominatorFloor ^ 2 ≤ (source.denominator.eval environment ^ 2) ^ 2 :=
    (show denominatorFloor ^ 2 = denominatorFloor * denominatorFloor by ring1).trans_le
      (squared.trans_eq (by ring1))
  have paid := Arithmetic.mul_le_mul_direct actual vectorLower vectorNonnegative
    (Arithmetic.sq_nonneg_direct _)
  exact paid.trans_eq (source.squareCoordinates_normSq environment defined).symm

end SquareCoordinates

end Source

set_option genInjectivity false in
/-- Exact construction equalities for a retained guarded homogeneous composition. -/
structure GuardedLaws (input : RationalFunction 2) {arity : Nat}
    {coordinates : Fin 2 → RationalFunction arity} (source : Source coordinates)
    (degree : Nat) (numerator denominator : Sparse Rational arity)
    (result : RationalFunction arity) : Prop where
  /-- The bound retains the actual original maximum computation. -/
  degree_eq : degree = max input.numerator.totalDegree input.denominator.totalDegree
  /-- The numerator clearing uses the same original source and degree caches. -/
  numerator_eq : numerator = input.numerator.homogeneousSubstitute source.first source.second source.denominator degree
  /-- The denominator clearing uses the same original source and degree caches. -/
  denominator_eq : denominator =
    input.denominator.homogeneousSubstitute source.first source.second source.denominator degree
  /-- Both result coordinates retain the actual original shared-denominator guard. -/
  result_eq : result = ⟨Sparse.mul source.denominator numerator, Sparse.mul source.denominator denominator⟩

set_option genInjectivity false in
/-- Actual guarded homogeneous composition retaining its original input and shared source caches.

The degree comes from the original outer coefficient lists. The two original
homogeneous substitution caches and the supplied result retain exact
construction equations. Formal identity, domain and derivative laws are
derived from these original procedures, rather than supplied as record fields.
-/
structure Guarded (input : RationalFunction 2) {arity : Nat}
    {coordinates : Fin 2 → RationalFunction arity} (source : Source coordinates) where
  /-- The common total-degree bound computed from the original two coefficient lists. -/
  degree : Nat
  /-- The original numerator's actual homogeneous substitution. -/
  numerator : Sparse Rational arity
  /-- The original denominator's actual homogeneous substitution. -/
  denominator : Sparse Rational arity
  /-- The actual original rational-expression result, retaining its extra original source guard. -/
  result : RationalFunction arity
  /-- Exact construction equalities for the cached degree, clearings, and guarded result. -/
  laws : GuardedLaws input source degree numerator denominator result

constructive_injectivity Guarded

namespace Guarded

variable {arity : Nat} {coordinates : Fin 2 → RationalFunction arity}
variable {input : RationalFunction 2} {source : Source coordinates}

/-- The bound retains the actual original maximum computation. -/
theorem degree_eq (value : Guarded input source) :
    value.degree = max input.numerator.totalDegree input.denominator.totalDegree :=
  value.laws.degree_eq

/-- The numerator clearing uses the same original source and degree caches. -/
theorem numerator_eq (value : Guarded input source) :
    value.numerator =
      input.numerator.homogeneousSubstitute source.first source.second source.denominator value.degree :=
  value.laws.numerator_eq

/-- The denominator clearing uses the same original source and degree caches. -/
theorem denominator_eq (value : Guarded input source) :
    value.denominator =
      input.denominator.homogeneousSubstitute source.first source.second source.denominator value.degree :=
  value.laws.denominator_eq

/-- Both result coordinates retain the actual original shared-denominator guard. -/
theorem result_eq (value : Guarded input source) :
    value.result = ⟨Sparse.mul source.denominator value.numerator, Sparse.mul source.denominator value.denominator⟩ :=
  value.laws.result_eq

/-- Adopt all supplied original homogeneous and result caches with their actual procedure identities. -/
@[expose] def ofCaches (input : RationalFunction 2) (source : Source coordinates) (degree : Nat)
    (degree_eq : degree = max input.numerator.totalDegree input.denominator.totalDegree)
    (numerator : Sparse Rational arity)
    (numerator_eq : numerator =
      input.numerator.homogeneousSubstitute source.first source.second source.denominator degree)
    (denominator : Sparse Rational arity)
    (denominator_eq : denominator =
      input.denominator.homogeneousSubstitute source.first source.second source.denominator degree)
    (result : RationalFunction arity)
    (result_eq : result = ⟨Sparse.mul source.denominator numerator, Sparse.mul source.denominator denominator⟩) :
    Guarded input source :=
  { degree, numerator, denominator, result
    laws := { degree_eq, numerator_eq, denominator_eq, result_eq } }

/-- Adopt the same three bounded power tables for both original homogeneous coefficient substitutions.

The degree remains the actual original maximum. Each supplied table certifies
its original repeated-multiplication procedure. Exact coefficient identities
derive both original homogeneous cache equations; no evaluation or desired
rational-function identity is supplied as an argument.
-/
@[expose] def ofPowers (input : RationalFunction 2) (source : Source coordinates) (degree : Nat)
    (degree_eq : degree = max input.numerator.totalDegree input.denominator.totalDegree)
    (firstPowers : Sparse.Powers source.first degree) (secondPowers : Sparse.Powers source.second degree)
    (denominatorPowers : Sparse.Powers source.denominator degree) : Guarded input source :=
  let numeratorBound : input.numerator.totalDegree ≤ degree := degree_eq.symm ▸ Nat.Order.le_max_left _ _
  let denominatorBound : input.denominator.totalDegree ≤ degree := degree_eq.symm ▸ Nat.Order.le_max_right _ _
  let numerator := input.numerator.homogeneousOfPowers firstPowers secondPowers denominatorPowers numeratorBound
  let denominator := input.denominator.homogeneousOfPowers firstPowers secondPowers denominatorPowers denominatorBound
  let guardedNumerator := Sparse.mul source.denominator numerator
  let guardedDenominator := Sparse.mul source.denominator denominator
  let result := (⟨guardedNumerator, guardedDenominator⟩ : RationalFunction arity)
  ofCaches input source degree degree_eq numerator
    (input.numerator.homogeneousOfPowers_eq firstPowers secondPowers denominatorPowers numeratorBound)
    denominator (input.denominator.homogeneousOfPowers_eq firstPowers secondPowers denominatorPowers denominatorBound)
    result rfl

/-- Compute three materialized power tables once and share them across both original homogeneous substitutions. -/
@[expose] def ofInput (input : RationalFunction 2) (source : Source coordinates) : Guarded input source :=
  let degree := max input.numerator.totalDegree input.denominator.totalDegree
  let firstPowers := Sparse.Powers.ofPolynomial source.first degree
  let secondPowers := Sparse.Powers.ofPolynomial source.second degree
  let denominatorPowers := Sparse.Powers.ofPolynomial source.denominator degree
  ofPowers input source degree rfl firstPowers secondPowers denominatorPowers

/-- The original numerator's computed degree is bounded by the same retained common maximum. -/
private theorem numerator_degree (value : Guarded input source) : input.numerator.totalDegree ≤ value.degree :=
  value.degree_eq.symm ▸ Nat.Order.le_max_left _ _

/-- The original denominator's computed degree is bounded by the same retained common maximum. -/
private theorem denominator_degree (value : Guarded input source) : input.denominator.totalDegree ≤ value.degree :=
  value.degree_eq.symm ▸ Nat.Order.le_max_right _ _

/-- The retained original numerator clearing satisfies its actual formal coefficient cross-product identity. -/
private theorem numerator_identity (value : Guarded input source) :
    value.numerator * (input.numerator.substitute coordinates).denominator =
      (input.numerator.substitute coordinates).numerator * source.denominator ^ value.degree := by
  have actual := input.numerator.homogeneousSubstitute_identity coordinates value.degree value.numerator_degree
  rewrite [← source.first_eq, ← source.second_eq, ← source.denominator_eq, ← value.numerator_eq] at actual
  exact actual

/-- The retained original denominator clearing satisfies its actual formal coefficient cross-product identity. -/
private theorem denominator_identity (value : Guarded input source) :
    value.denominator * (input.denominator.substitute coordinates).denominator =
      (input.denominator.substitute coordinates).numerator * source.denominator ^ value.degree := by
  have actual := input.denominator.homogeneousSubstitute_identity coordinates value.degree value.denominator_degree
  rewrite [← source.first_eq, ← source.second_eq, ← source.denominator_eq, ← value.denominator_eq] at actual
  exact actual

/-- Guarded homogeneous composition has the same formal rational-function identity as the original composition.

Both original coordinate owners and outer coefficient tables remain inputs.
The original finite homogeneous identities prove the actual cross-product
coefficient equality, even at zero denominators. Constructing this proof
never evaluates the unreduced composition as runtime provenance.
-/
theorem identity (value : Guarded input source) : value.result.Identity (input.compose coordinates) := by
  have first := value.numerator_identity
  have second := value.denominator_identity
  rewrite [value.result_eq]
  apply congrArg Sparse.terms
  change (source.denominator * value.numerator) *
      ((input.numerator.substitute coordinates).denominator *
        (input.denominator.substitute coordinates).numerator) =
    ((input.numerator.substitute coordinates).numerator * (input.denominator.substitute coordinates).denominator) *
      (source.denominator * value.denominator)
  calc
    _ = source.denominator *
        (value.numerator * (input.numerator.substitute coordinates).denominator) *
        (input.denominator.substitute coordinates).numerator := by ring1
    _ = source.denominator *
        ((input.numerator.substitute coordinates).numerator * source.denominator ^ value.degree) *
        (input.denominator.substitute coordinates).numerator :=
      congrArg (fun polynomial => source.denominator * polynomial *
        (input.denominator.substitute coordinates).numerator) first
    _ = source.denominator * (input.numerator.substitute coordinates).numerator *
        ((input.denominator.substitute coordinates).numerator * source.denominator ^ value.degree) := by ring1
    _ = source.denominator * (input.numerator.substitute coordinates).numerator *
        (value.denominator * (input.denominator.substitute coordinates).denominator) :=
      congrArg (fun polynomial => source.denominator * (input.numerator.substitute coordinates).numerator * polynomial)
        second.symm
    _ = _ := by ring1

/-- The actual guarded result retains its supplied original numerator cache and source guard. -/
theorem result_numerator (value : Guarded input source) :
    value.result.numerator = Sparse.mul source.denominator value.numerator :=
  congrArg RationalFunction.numerator value.result_eq

/-- The actual guarded result retains its supplied original denominator cache and source guard. -/
theorem result_denominator (value : Guarded input source) :
    value.result.denominator = Sparse.mul source.denominator value.denominator :=
  congrArg RationalFunction.denominator value.result_eq

/-- The guarded composition domain keeps every original source guard and the actual outer domain. -/
@[expose] def Domain (_value : Guarded input source) (environment : Fin arity → Rational) : Prop :=
  source.Defined environment ∧ input.Defined (fun axis => (coordinates axis).eval environment)

/-- Decide the actual guarded input domain from the original source and outer denominator readings. -/
instance domainDecidable (value : Guarded input source) (environment : Fin arity → Rational) :
    Decidable (value.Domain environment) :=
  inferInstanceAs (Decidable (source.Defined environment ∧
    input.Defined (fun axis => (coordinates axis).eval environment)))

/-- The cached numerator clearing reads the same original numerator times the same shared denominator power. -/
theorem numerator_eval (value : Guarded input source) (environment : Fin arity → Rational)
    (defined : source.Defined environment) :
    value.numerator.eval environment =
      input.numerator.eval (fun axis => (coordinates axis).eval environment) *
        source.denominator.eval environment ^ value.degree := by
  have actual := input.numerator.homogeneousSubstitute_eval coordinates value.degree value.numerator_degree
    environment (source.coordinate_defined environment defined)
  rewrite [← source.first_eq, ← source.second_eq, ← source.denominator_eq, ← value.numerator_eq] at actual
  exact actual

/-- The cached denominator clearing reads the same original denominator times the same shared denominator power. -/
theorem denominator_eval (value : Guarded input source) (environment : Fin arity → Rational)
    (defined : source.Defined environment) :
    value.denominator.eval environment =
      input.denominator.eval (fun axis => (coordinates axis).eval environment) *
        source.denominator.eval environment ^ value.degree := by
  have actual := input.denominator.homogeneousSubstitute_eval coordinates value.degree value.denominator_degree
    environment (source.coordinate_defined environment defined)
  rewrite [← source.first_eq, ← source.second_eq, ← source.denominator_eq, ← value.denominator_eq] at actual
  exact actual

open Purelib.Data.Rat.Fraction.Order

/-- Both original clearing factors give the exact squared denominator of the retained guarded result.

The homogeneous degree and actual source guard remain the original cached
operands. Squaring retains their signs and the extra guard factor, including
constant outer expressions; no equivalent quotient representation is used.
-/
theorem result_denominator_sq (value : Guarded input source) (environment : Fin arity → Rational)
    (defined : source.Defined environment) :
    value.result.denominator.eval environment ^ 2 =
      input.denominator.eval (fun axis => (coordinates axis).eval environment) ^ 2 *
        (source.denominator.eval environment ^ 2) ^ (value.degree + 1) := by
  have algebra (guard outer power : Rational) :
      (guard * (outer * power)) ^ 2 = outer ^ 2 * ((power * power) * (guard * guard)) := by ring1
  rewrite [value.result_denominator, Sparse.eval_mul, value.denominator_eval environment defined]
  let guard := source.denominator.eval environment
  let outer := input.denominator.eval (fun axis => (coordinates axis).eval environment)
  calc
    _ = outer ^ 2 * ((guard ^ value.degree * guard ^ value.degree) * (guard * guard)) :=
      algebra guard outer (guard ^ value.degree)
    _ = outer ^ 2 * ((guard * guard) ^ value.degree * (guard * guard)) :=
      congrArg (fun power : Rational => outer ^ 2 * (power * (guard * guard)))
        (Fraction.Field.mul_pow_direct guard guard value.degree).symm
    _ = outer ^ 2 * ((guard * guard) ^ (value.degree + 1)) :=
      congrArg (fun power : Rational => outer ^ 2 * power) (pow_succ (guard * guard) value.degree).symm
    _ = _ := congrArg (fun square : Rational => outer ^ 2 * square ^ (value.degree + 1))
      (show guard * guard = guard ^ 2 by ring1)

/-- Actual squared source and image bounds give a uniform floor for the same guarded quotient denominator.

The original source domain, cached homogeneous degree and result tables
remain unchanged. The bound permits negative or subunit coordinate
and outer denominators. Positive input floors make the computed product
strictly positive by the original rational power and product laws.
-/
theorem denominator_sq_lower (value : Guarded input source) (environment : Fin arity → Rational)
    (defined : source.Defined environment) (sourceFloor outerFloor : Rational)
    (nonnegative : 0 ≤ sourceFloor)
    (sourceLower : sourceFloor ≤ source.denominator.eval environment ^ 2)
    (outerLower : outerFloor ≤ input.denominator.eval
      (fun axis => (coordinates axis).eval environment) ^ 2) :
    outerFloor * sourceFloor ^ (value.degree + 1) ≤ value.result.denominator.eval environment ^ 2 := by
  have powered := Arithmetic.pow_le_pow_direct nonnegative sourceLower (value.degree + 1)
  have bound := Arithmetic.mul_le_mul_direct outerLower powered
    (Arithmetic.pow_nonneg_direct nonnegative (value.degree + 1)) (Arithmetic.sq_nonneg_direct _)
  exact bound.trans_eq (value.result_denominator_sq environment defined).symm

/-- The constructed quotient has exactly the original coordinate and outer denominator domains.

The extra retained source factor is essential for constant outer expressions:
an unused original coordinate pole remains excluded from this quotient.
-/
theorem defined_iff (value : Guarded input source) (environment : Fin arity → Rational) :
    value.result.Defined environment ↔ value.Domain environment := by
  constructor
  · intro defined
    have resultNonzero : source.denominator.eval environment * value.denominator.eval environment ≠ 0 := by
      change value.result.denominator.eval environment ≠ 0 at defined
      rewrite [value.result_denominator, Sparse.eval_mul] at defined
      exact defined
    have sourceNonzero : source.denominator.eval environment ≠ 0 := by
      intro zero
      apply resultNonzero
      rewrite [zero]
      exact Fraction.Field.zero_mul_direct _
    have sourceDefined := (source.defined_iff environment).mpr sourceNonzero
    refine ⟨sourceDefined, ?_⟩
    intro zero
    apply resultNonzero
    rewrite [value.denominator_eval environment sourceDefined, zero, Fraction.Field.zero_mul_direct]
    exact Fraction.Field.mul_zero_direct _
  · intro domain
    have sourceNonzero := (source.defined_iff environment).mp domain.1
    change value.result.denominator.eval environment ≠ 0
    rewrite [value.result_denominator, Sparse.eval_mul, value.denominator_eval environment domain.1]
    exact Fraction.Field.mul_ne_zero_direct sourceNonzero
      (Fraction.Field.mul_ne_zero_direct domain.2 (Fraction.Field.pow_ne_zero_direct _ sourceNonzero _))

/-- The actual guarded quotient reads the same original outer expression on its exact original domain. -/
theorem eval (value : Guarded input source) (environment : Fin arity → Rational)
    (domain : value.Domain environment) :
    value.result.eval environment = input.eval (fun axis => (coordinates axis).eval environment) :=
  (value.identity.eval environment ((value.defined_iff environment).mpr domain)
    (input.defined_compose coordinates environment (source.coordinate_defined environment domain.1) domain.2)).trans
      (input.eval_compose coordinates environment (source.coordinate_defined environment domain.1) domain.2)

/-- The coefficient identity transports genuine original quotient derivatives to the original composition chain rule. -/
theorem derivative_eval {coordinates : Fin 2 → RationalFunction 2} {source : Source coordinates}
    (value : Guarded input source) (environment : Fin 2 → Rational) (domain : value.Domain environment)
    (direction : Fin 2) :
    (value.result.derivative direction).eval environment =
      (input.derivative 0).eval (fun axis => (coordinates axis).eval environment) *
        ((coordinates 0).derivative direction).eval environment +
      (input.derivative 1).eval (fun axis => (coordinates axis).eval environment) *
        ((coordinates 1).derivative direction).eval environment :=
  (value.identity.derivative_eval direction environment ((value.defined_iff environment).mpr domain)
    (input.defined_compose coordinates environment (source.coordinate_defined environment domain.1) domain.2)).trans
      (input.derivative_eval_compose coordinates environment (source.coordinate_defined environment domain.1)
        domain.2 direction)

/-- The same two original input coefficient identities give the same retained guarded result identity.

Both supplied guarded banks keep their original source, degree bounds and
homogeneous tables. The input cross-products are cleared at the sum of
those actual degrees. No denominator is cancelled, so the polynomial
certificate remains valid even when the shared source guard is zero.
-/
theorem identity_of_identity {coordinates : Fin 2 → RationalFunction 2} {source : Source coordinates}
    {left right : RationalFunction 2} (first : Guarded left source) (second : Guarded right source)
    (identity : left.Identity right) : first.result.Identity second.result := by
  have cross : Sparse.mul left.numerator right.denominator = Sparse.mul right.numerator left.denominator :=
    Sparse.ext (fun index => congrArg (Purelib.Polynomial.Multivariate.Terms.coefficient index) identity)
  have cleared := congrArg (fun polynomial : Sparse Rational 2 =>
    polynomial.homogeneousSubstitute source.first source.second source.denominator (first.degree + second.degree)) cross
  rewrite [Sparse.homogeneousSubstitute_mul _ _ _ _ _ first.degree second.degree
    first.numerator_degree second.denominator_degree, Nat.add_comm first.degree second.degree,
    Sparse.homogeneousSubstitute_mul _ _ _ _ _ second.degree first.degree
      second.numerator_degree first.denominator_degree,
    ← first.numerator_eq, ← first.denominator_eq, ← second.numerator_eq, ← second.denominator_eq] at cleared
  rewrite [first.result_eq, second.result_eq]
  apply congrArg Sparse.terms
  change (source.denominator * first.numerator) * (source.denominator * second.denominator) =
    (source.denominator * second.numerator) * (source.denominator * first.denominator)
  calc
    _ = (first.numerator * second.denominator) * (source.denominator * source.denominator) := by ring1
    _ = (second.numerator * first.denominator) * (source.denominator * source.denominator) :=
      congrArg (fun polynomial : Sparse Rational 2 => polynomial * (source.denominator * source.denominator)) cleared
    _ = _ := by ring1

/-- The same supplied guarded banks transport an input identity to both actual literal compositions on their domains.

Each original result and its exact construction certificate is retained.
The actual source and outer domains witness both middle denominators used
by conditional cross-product transitivity; no raw zero-denominator rule is
introduced.
-/
theorem composed_identity_of_defined {coordinates : Fin 2 → RationalFunction 2} {source : Source coordinates}
    {left right : RationalFunction 2} (first : Guarded left source) (second : Guarded right source)
    (identity : left.Identity right) (environment : Fin 2 → Rational)
    (sourceDefined : source.Defined environment)
    (leftDefined : left.Defined (fun index => (coordinates index).eval environment))
    (rightDefined : right.Defined (fun index => (coordinates index).eval environment)) :
    (left.compose coordinates).Identity (right.compose coordinates) := by
  have one : first.result.Defined environment := (first.defined_iff environment).mpr ⟨sourceDefined, leftDefined⟩
  have two : second.result.Defined environment := (second.defined_iff environment).mpr ⟨sourceDefined, rightDefined⟩
  have start : (left.compose coordinates).Identity first.result := first.identity.symm
  exact (start.trans_of_defined (first.identity_of_identity second identity) environment one).trans_of_defined
    second.identity environment two

end Guarded

/-- Products of four supplied quotients reorder through their actual numerator and denominator tables. -/
private theorem quotient_mul (a b c d : RationalFunction 2) :
    RationalFunction.div (RationalFunction.mul a c) (RationalFunction.mul b d) =
      RationalFunction.mul (RationalFunction.div a b) (RationalFunction.div c d) := by
  apply congrArg₂ (fun numerator denominator => (⟨numerator, denominator⟩ : RationalFunction 2))
  · change (a.numerator * c.numerator) * (b.denominator * d.denominator) =
      (a.numerator * b.denominator) * (c.numerator * d.denominator)
    ring1
  · change (a.denominator * c.denominator) * (b.numerator * d.numerator) =
      (a.denominator * b.numerator) * (c.denominator * d.numerator)
    ring1

/-- The actual displayed quotient sum retains its original cross-product coefficients. -/
private theorem quotient_add (a b c d : RationalFunction 2) :
    (RationalFunction.div (RationalFunction.add (RationalFunction.mul a d) (RationalFunction.mul c b))
      (RationalFunction.mul b d)).Identity
      (RationalFunction.add (RationalFunction.div a b) (RationalFunction.div c d)) := by
  apply congrArg Sparse.terms
  dsimp only [RationalFunction.div, RationalFunction.mul, RationalFunction.add, RationalFunction.inv]
  have multiply (left right : Sparse Rational 2) : Sparse.mul left right = left * right := rfl
  have add (left right : Sparse Rational 2) : Sparse.add left right = left + right := rfl
  simp only [multiply, add]
  ring1

/-- Negating one supplied quotient retains the same actual quotient after its numerator division. -/
private theorem quotient_neg (a b : RationalFunction 2) :
    RationalFunction.div (RationalFunction.neg a) b = RationalFunction.neg (RationalFunction.div a b) := by
  apply congrArg₂ (fun numerator denominator => (⟨numerator, denominator⟩ : RationalFunction 2))
  · change (-a.numerator) * b.denominator = -(a.numerator * b.denominator)
    ring1
  · rfl

/-- Literal composition preserves multiplication through actual finite substitution certificates. -/
theorem mul_identity_of_defined (left right : RationalFunction 2)
    (coordinates : Fin 2 → RationalFunction 2) (environment : Fin 2 → Rational)
    (defined : ∀ index, (coordinates index).Defined environment) :
    ((RationalFunction.mul left right).compose coordinates).Identity
      (RationalFunction.mul (left.compose coordinates) (right.compose coordinates)) := by
  have numerator := Sparse.substitute_mul_identity left.numerator right.numerator coordinates environment defined
  have denominator := Sparse.substitute_mul_identity left.denominator right.denominator coordinates environment defined
  have pair := numerator.div denominator
  exact quotient_mul _ _ _ _ ▸ pair

/-- Literal composition preserves negation through the same actual coordinate-domain certificate. -/
theorem neg_identity_of_defined (input : RationalFunction 2)
    (coordinates : Fin 2 → RationalFunction 2) (environment : Fin 2 → Rational)
    (defined : ∀ index, (coordinates index).Defined environment) :
    ((RationalFunction.neg input).compose coordinates).Identity (RationalFunction.neg (input.compose coordinates)) := by
  have numerator := Sparse.substitute_neg_identity input.numerator coordinates environment defined
  have denominator : (input.denominator.substitute coordinates).Identity
      (input.denominator.substitute coordinates) := rfl
  have pair := numerator.div denominator
  exact quotient_neg _ _ ▸ pair

/-- Literal composition preserves addition on the same genuine coordinate and outer denominator domains. -/
theorem add_identity_of_defined (left right : RationalFunction 2)
    (coordinates : Fin 2 → RationalFunction 2) (environment : Fin 2 → Rational)
    (defined : ∀ index, (coordinates index).Defined environment)
    (leftDefined : left.Defined (fun index => (coordinates index).eval environment))
    (rightDefined : right.Defined (fun index => (coordinates index).eval environment)) :
    ((RationalFunction.add left right).compose coordinates).Identity
      (RationalFunction.add (left.compose coordinates) (right.compose coordinates)) := by
  let a := left.numerator.substitute coordinates
  let b := left.denominator.substitute coordinates
  let c := right.numerator.substitute coordinates
  let d := right.denominator.substitute coordinates
  have first := Sparse.substitute_add_identity (Sparse.mul left.numerator right.denominator)
    (Sparse.mul right.numerator left.denominator) coordinates environment defined
  have second := (Sparse.substitute_mul_identity left.numerator right.denominator coordinates environment defined).add
    (Sparse.substitute_mul_identity right.numerator left.denominator coordinates environment defined)
  have middle := RationalFunction.defined_add environment _ _
    ((Sparse.mul left.numerator right.denominator).substitute_defined coordinates environment defined)
    ((Sparse.mul right.numerator left.denominator).substitute_defined coordinates environment defined)
  have numerator := first.trans_of_defined second environment middle
  have denominator := Sparse.substitute_mul_identity left.denominator right.denominator coordinates environment defined
  have pair := numerator.div denominator
  have bottom : (RationalFunction.mul b d).eval environment ≠ 0 := by
    rewrite [RationalFunction.eval_mul, Sparse.substitute_eval _ _ _ defined,
      Sparse.substitute_eval _ _ _ defined]
    exact Fraction.Field.mul_ne_zero_direct leftDefined rightDefined
  have top := RationalFunction.defined_add environment _ _
    (RationalFunction.defined_mul environment a d
      (left.numerator.substitute_defined coordinates environment defined)
      (right.denominator.substitute_defined coordinates environment defined))
    (RationalFunction.defined_mul environment c b
      (right.numerator.substitute_defined coordinates environment defined)
      (left.denominator.substitute_defined coordinates environment defined))
  exact pair.trans_of_defined (quotient_add a b c d) environment
    (RationalFunction.defined_div environment _ _ top bottom)

/-- Literal composition preserves subtraction with its original addition/negation constructors and actual domains. -/
theorem sub_identity_of_defined (left right : RationalFunction 2)
    (coordinates : Fin 2 → RationalFunction 2) (environment : Fin 2 → Rational)
    (defined : ∀ index, (coordinates index).Defined environment)
    (leftDefined : left.Defined (fun index => (coordinates index).eval environment))
    (rightDefined : right.Defined (fun index => (coordinates index).eval environment)) :
    ((RationalFunction.sub left right).compose coordinates).Identity
      (RationalFunction.sub (left.compose coordinates) (right.compose coordinates)) := by
  have added := add_identity_of_defined left (RationalFunction.neg right) coordinates environment defined
    leftDefined (RationalFunction.defined_neg _ _ rightDefined)
  have one : (left.compose coordinates).Identity (left.compose coordinates) := rfl
  have two := neg_identity_of_defined right coordinates environment defined
  exact added.trans_of_defined (one.add two) environment
    (RationalFunction.defined_add environment _ _
      (left.defined_compose coordinates environment defined leftDefined)
      ((RationalFunction.neg right).defined_compose coordinates environment defined
        (RationalFunction.defined_neg _ _ rightDefined)))

/-- Literal composition preserves the same scalar quotient on the genuine original coordinate domains. -/
theorem constant_identity_of_defined (value : Rational)
    (coordinates : Fin 2 → RationalFunction 2) (environment : Fin 2 → Rational)
    (defined : ∀ index, (coordinates index).Defined environment) :
    ((RationalFunction.constant value : RationalFunction 2).compose coordinates).Identity
      (RationalFunction.constant value) := by
  have pair := (Sparse.substitute_constant_identity value coordinates environment defined).div
    (Sparse.substitute_constant_identity 1 coordinates environment defined)
  have original : RationalFunction.div (RationalFunction.constant value) (RationalFunction.constant 1) =
      (RationalFunction.constant value : RationalFunction 2) := by
    change (⟨Sparse.mul (Sparse.constant value) (Sparse.constant 1),
      Sparse.mul (Sparse.constant 1) (Sparse.constant 1)⟩ : RationalFunction 2) = _
    rewrite [Sparse.constant_one]
    change (⟨Sparse.constant value * 1, 1 * 1⟩ : RationalFunction 2) = _
    rewrite [mul_one, one_mul]
    rfl
  have actual : ((RationalFunction.constant value : RationalFunction 2).compose coordinates).Identity
      (RationalFunction.div (RationalFunction.constant value) (RationalFunction.constant 1)) := pair
  rewrite [original] at actual
  exact actual

end Purelib.RationalFunctions.Multivariate.RationalFunction.Composition

namespace Purelib.RationalFunctions.Multivariate.RationalFunction.Composition.Source

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)

/-- The first original cross numerator has the actual quotient and common-denominator product jet. -/
private theorem first_partial {coordinates : Fin 2 → RationalFunction 2}
    (source : Source coordinates) (environment : Fin 2 → Rational) (defined : source.Defined environment)
    (direction : Fin 2) :
    (source.first.derivative direction).eval environment =
      ((coordinates 0).derivative direction).eval environment * source.denominator.eval environment +
        (coordinates 0).eval environment * (source.denominator.derivative direction).eval environment := by
  have numerator := RationalFunction.derivative_eval_denominator direction environment (coordinates 0) defined.1
  rewrite [source.first_eq, source.denominator_eq, Sparse.eval_partial_mul, Sparse.eval_partial_mul,
    Sparse.eval_mul, ← numerator, RationalFunction.numerator_eval _ _ defined.1]
  ring1

/-- The second original cross numerator retains the same genuine common-denominator product jet. -/
private theorem second_partial {coordinates : Fin 2 → RationalFunction 2}
    (source : Source coordinates) (environment : Fin 2 → Rational) (defined : source.Defined environment)
    (direction : Fin 2) :
    (source.second.derivative direction).eval environment =
      ((coordinates 1).derivative direction).eval environment * source.denominator.eval environment +
        (coordinates 1).eval environment * (source.denominator.derivative direction).eval environment := by
  have numerator := RationalFunction.derivative_eval_denominator direction environment (coordinates 1) defined.2
  rewrite [source.second_eq, source.denominator_eq, Sparse.eval_partial_mul, Sparse.eval_partial_mul,
    Sparse.eval_mul, ← numerator, RationalFunction.numerator_eval _ _ defined.2]
  ring1

/-- Each original square-cleared polynomial coordinate retains its genuine quotient and clearing-factor jets.

The original numerator and denominator product rules give both terms of
this identity on the same supplied coordinate domains. The source and its
square-coordinate table are unchanged; no pointwise identity is differentiated.
-/
public theorem squareCoordinates_partial {coordinates : Fin 2 → RationalFunction 2}
    (source : Source coordinates) (environment : Fin 2 → Rational) (defined : source.Defined environment)
    (coordinate direction : Fin 2) :
    ((source.squareCoordinates.get coordinate).derivative direction).eval environment =
      source.denominator.eval environment ^ 2 * ((coordinates coordinate).derivative direction).eval environment +
        2 * source.denominator.eval environment * (source.denominator.derivative direction).eval environment *
          (coordinates coordinate).eval environment := by
  refine Fin.cases ?_ (fun coordinate => Fin.cases ?_ (fun empty => Fin.elim0 empty) coordinate) coordinate
  · change ((Sparse.mul source.first source.denominator).derivative direction).eval environment = _
    rewrite [Sparse.eval_partial_mul, source.first_partial environment defined direction,
      source.first_eval environment defined]
    ring1
  · have one : Fin.succ (0 : Fin 1) = (1 : Fin 2) := by decide
    rewrite [one]
    change ((Sparse.mul source.second source.denominator).derivative direction).eval environment = _
    rewrite [Sparse.eval_partial_mul, source.second_partial environment defined direction,
      source.second_eval environment defined]
    ring1

end Purelib.RationalFunctions.Multivariate.RationalFunction.Composition.Source
