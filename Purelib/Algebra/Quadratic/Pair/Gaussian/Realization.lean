module

public import Purelib.Algebra.Quadratic.Pair.Gaussian.Comparison
public import Purelib.Approximation.Gaussian.Division.Prepared.Decision
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Admitted realizations of the original quadratic pair ring

A realization retains its actual scalar parameter, exact injective coefficient
map, original coherent generator and defining operational equation. Exclusion
of scalar roots of the negative parameter makes coordinate equality complete
and computes finite preparation for every nonzero original pair.
-/

public section

namespace Purelib.Algebra.Quadratic.Pair.Gaussian

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Power (PowerIdentity)
open Purelib.Approximation.Gaussian.Division

set_option genInjectivity false in
/-- Exact coefficient-map homomorphism, injectivity and negative-parameter nonsquareness laws for a quadratic pair
realization. -/
structure RealizationLaws (K : Type) [ExplicitField K] (parameter : K) (coefficient : K → Canonical) : Prop where
  /-- The map preserves the original zero coefficient. -/
  zero_eq : coefficient 0 = 0
  /-- The map preserves the original unit coefficient. -/
  one_eq : coefficient 1 = 1
  /-- The exact map identifies original scalars only when they are equal. -/
  injective : Function.Injective coefficient
  /-- The exact map preserves original scalar addition. -/
  add_eq : ∀ first second, coefficient (first + second) = coefficient first + coefficient second
  /-- The exact map preserves original scalar multiplication. -/
  mul_eq : ∀ first second, coefficient (first * second) = coefficient first * coefficient second
  /-- The exact map preserves original scalar subtraction. -/
  sub_eq : ∀ first second, coefficient (first - second) = coefficient first - coefficient second
  /-- Every scalar square differs from the negative original parameter. -/
  nonsquare : ∀ candidate : K, candidate * candidate ≠ -parameter

set_option genInjectivity false in
/-- An admitted operational realization of the original pair ring over an explicit scalar field. -/
structure Realization (K : Type) [ExplicitField K] where
  /-- The actual original pair square parameter. -/
  parameter : K
  /-- The exact Gaussian coefficient map. -/
  coefficient : K → Canonical
  /-- The actual original coherent generator. -/
  generator : CoherentNamed
  /-- The degree-two invocation of the retained generator's operational power equation. -/
  identity : PowerIdentity generator 2 (-coefficient parameter)
  /-- Exact coefficient-map homomorphism, injectivity and nonsquareness laws. -/
  laws : RealizationLaws K parameter coefficient

constructive_injectivity Realization

namespace Realization

variable {K : Type} [ExplicitField K]

/-- The map preserves the original zero coefficient. -/
theorem zero_eq (realization : Realization K) : realization.coefficient 0 = 0 :=
  realization.laws.zero_eq

/-- The map preserves the original unit coefficient. -/
theorem one_eq (realization : Realization K) : realization.coefficient 1 = 1 :=
  realization.laws.one_eq

/-- The exact map identifies original scalars only when they are equal. -/
theorem injective (realization : Realization K) : Function.Injective realization.coefficient :=
  realization.laws.injective

/-- The exact map preserves original scalar addition. -/
theorem add_eq (realization : Realization K) :
    ∀ first second, realization.coefficient (first + second) =
      realization.coefficient first + realization.coefficient second :=
  realization.laws.add_eq

/-- The exact map preserves original scalar multiplication. -/
theorem mul_eq (realization : Realization K) :
    ∀ first second, realization.coefficient (first * second) =
      realization.coefficient first * realization.coefficient second :=
  realization.laws.mul_eq

/-- The exact map preserves original scalar subtraction. -/
theorem sub_eq (realization : Realization K) :
    ∀ first second, realization.coefficient (first - second) =
      realization.coefficient first - realization.coefficient second :=
  realization.laws.sub_eq

/-- Every scalar square differs from the negative original parameter. -/
theorem nonsquare (realization : Realization K) :
    ∀ candidate : K, candidate * candidate ≠ -realization.parameter :=
  realization.laws.nonsquare

variable [DecidableEq K]

/-- Interpret an original pair using this same retained coefficient map and generator. -/
@[expose] def denote (realization : Realization K) (value : Pair K realization.parameter) : CoherentNamed :=
  Gaussian.denote realization.coefficient realization.generator value

/-- Operational agreement at this admitted realization identifies the original pair coordinates. -/
theorem coordinates_eq (realization : Realization K) (left right : Pair K realization.parameter)
    (equivalent : NamedEquivalent (realization.denote left).name (realization.denote right).name) : left = right :=
  denote_injective realization.coefficient realization.zero_eq realization.injective realization.add_eq
    realization.mul_eq realization.sub_eq realization.generator realization.identity realization.nonsquare left right
    equivalent

/-- Every nonzero original pair has nonzero scalar norm at the same admitted parameter. -/
theorem norm_ne_zero (realization : Realization K) {value : Pair K realization.parameter} (nonzero : value ≠ 0) :
    value.norm ≠ 0 := value.norm_ne_zero realization.nonsquare nonzero

/-- Every nonzero original pair has nonzero exact mapped norm. -/
theorem mapped_norm_ne_zero (realization : Realization K) {value : Pair K realization.parameter}
    (nonzero : value ≠ 0) : realization.coefficient value.norm ≠ 0 := by
  intro zero
  exact realization.norm_ne_zero nonzero (realization.injective (zero.trans realization.zero_eq.symm))

set_option genInjectivity false in
/-- A cached pair interpretation retaining the entire original realization, coordinates and numerical channel. -/
structure Denotation (realization : Realization K) (original : Pair K realization.parameter) where
  /-- The entire original realization as executable data. -/
  owner : Realization K
  /-- The retained realization is the original mathematical owner. -/
  owner_eq : owner = realization
  /-- The entire original pair in the original nominal pair ring. -/
  value : Pair K realization.parameter
  /-- The cached coordinates are the original input pair. -/
  value_eq : value = original
  /-- The actual cached interpreted coherent channel. -/
  channel : CoherentNamed
  /-- The cached channel interprets this exact original pair and realization. -/
  channel_eq : channel = realization.denote value

constructive_injectivity Denotation

/-- Cache one original pair interpretation without changing the realization or pair owner. -/
@[expose] def retain (realization : Realization K) (value : Pair K realization.parameter) :
    Denotation realization value :=
  ⟨realization, rfl, value, rfl, realization.denote value, rfl⟩

/-- Compute finite factor observations at the exact cached channel of a nonzero retained pair. -/
@[noinline, nospecialize] def Denotation.observe {realization : Realization K}
    {original : Pair K realization.parameter} (retained : Denotation realization original)
    (nonzero : retained.value ≠ 0) :
    Prepared.Factor.Observation retained.channel (realization.denote retained.value.conjugate)
      (realization.coefficient retained.value.norm) := by
  have identity : NamedEquivalent
      (CoherentNamed.mul retained.channel (realization.denote retained.value.conjugate)).name
      (Coherence.exact (realization.coefficient retained.value.norm)).name := by
    rewrite [retained.channel_eq]
    exact denote_norm realization.coefficient realization.zero_eq realization.add_eq realization.mul_eq
      realization.sub_eq realization.generator realization.identity retained.value
  exact Prepared.Factor.observe retained.channel (realization.denote retained.value.conjugate)
    (realization.coefficient retained.value.norm) (realization.mapped_norm_ne_zero nonzero) identity

/-- Decide exact zero or finite preparation while consuming the actual cached pair channel. -/
@[noinline, nospecialize] def Denotation.decide {realization : Realization K}
    {original : Pair K realization.parameter} (retained : Denotation realization original) :
    Prepared.Decision retained.channel :=
  if zero : retained.value = 0 then .excluded (by
      rewrite [retained.channel_eq, zero]
      exact denote_zero realization.coefficient realization.zero_eq realization.generator)
  else .prepared (retained.observe zero).prepare

set_option genInjectivity false in
/-- Caching equalities linking the retained source, explicit inverse, interpretation, preparation and output. -/
structure InverseLaws {realization : Realization K} {original : Pair K realization.parameter}
    (retained : Denotation realization original) (source : Denotation realization original)
    (value : Pair K realization.parameter) (interpreted : CoherentNamed)
    (observation : Prepared.Factor.Observation retained.channel (realization.denote retained.value.conjugate)
      (realization.coefficient retained.value.norm))
    (prepared : Prepared retained.channel) (output : CoherentNamed) : Prop where
  /-- The input is the original cached denotation. -/
  source_eq : source = retained
  /-- The inverse coordinates use the original nominal pair operation. -/
  value_eq : value = retained.value.inverse
  /-- The interpretation uses this same original realization and cached inverse. -/
  interpreted_eq : interpreted = realization.denote value
  /-- The denominator preparation consumes this same retained factor observation. -/
  prepared_eq : prepared = observation.prepare
  /-- The reciprocal uses the exact cached prepared denominator. -/
  output_eq : output = prepared.quotient (Coherence.exact 1)

set_option genInjectivity false in
/-- Cached inverse coordinates and actual numerical division at an original retained nonzero pair channel. -/
structure Inverse {realization : Realization K} {original : Pair K realization.parameter}
    (retained : Denotation realization original) where
  /-- The entire original retained input as executable data. -/
  source : Denotation realization original
  /-- The cached original pair's explicit inverse coordinates. -/
  value : Pair K realization.parameter
  /-- The actual cached interpretation of these inverse coordinates. -/
  interpreted : CoherentNamed
  /-- The cached norm-factor observation at the exact retained original input channel. -/
  observation : Prepared.Factor.Observation retained.channel (realization.denote retained.value.conjugate)
    (realization.coefficient retained.value.norm)
  /-- The actual cached denominator preparation. -/
  prepared : Prepared retained.channel
  /-- The actual cached coherent reciprocal program. -/
  output : CoherentNamed
  /-- The actual numerical reciprocal agrees with the same cached interpreted inverse. -/
  equivalent : NamedEquivalent output.name interpreted.name
  /-- Caching equalities linking the retained source, inverse coordinates, preparation and output. -/
  laws : InverseLaws retained source value interpreted observation prepared output

constructive_injectivity Inverse

namespace Inverse

omit [DecidableEq K] in
/-- The input is the original cached denotation. -/
theorem source_eq {realization : Realization K} {original : Pair K realization.parameter}
    {retained : Denotation realization original} (inverse : Inverse retained) :
    inverse.source = retained :=
  inverse.laws.source_eq

omit [DecidableEq K] in
/-- The inverse coordinates use the original nominal pair operation. -/
theorem value_eq {realization : Realization K} {original : Pair K realization.parameter}
    {retained : Denotation realization original} (inverse : Inverse retained) :
    inverse.value = retained.value.inverse :=
  inverse.laws.value_eq

omit [DecidableEq K] in
/-- The interpretation uses this same original realization and cached inverse. -/
theorem interpreted_eq {realization : Realization K} {original : Pair K realization.parameter}
    {retained : Denotation realization original} (inverse : Inverse retained) :
    inverse.interpreted = realization.denote inverse.value :=
  inverse.laws.interpreted_eq

omit [DecidableEq K] in
/-- The denominator preparation consumes this same retained factor observation. -/
theorem prepared_eq {realization : Realization K} {original : Pair K realization.parameter}
    {retained : Denotation realization original} (inverse : Inverse retained) :
    inverse.prepared = inverse.observation.prepare :=
  inverse.laws.prepared_eq

omit [DecidableEq K] in
/-- The reciprocal uses the exact cached prepared denominator. -/
theorem output_eq {realization : Realization K} {original : Pair K realization.parameter}
    {retained : Denotation realization original} (inverse : Inverse retained) :
    inverse.output = inverse.prepared.quotient (Coherence.exact 1) :=
  inverse.laws.output_eq

end Inverse

/-- Cache explicit inverse coordinates, finite factor preparation and actual division at the retained input channel. -/
@[noinline, nospecialize] def Denotation.inverse {realization : Realization K}
    {original : Pair K realization.parameter} (retained : Denotation realization original)
    (nonzero : retained.value ≠ 0) : Inverse retained := by
  let value := retained.value.inverse
  let interpreted := realization.denote value
  let observation := retained.observe nonzero
  let prepared := observation.prepare
  let output := prepared.quotient (Coherence.exact 1)
  have product : NamedEquivalent (CoherentNamed.mul retained.channel interpreted).name (Coherence.exact 1).name := by
    rewrite [retained.channel_eq]
    exact denote_inverse realization.coefficient realization.zero_eq realization.one_eq realization.add_eq
      realization.mul_eq realization.sub_eq realization.generator realization.identity retained.value
      (realization.norm_ne_zero nonzero)
  exact
    { source := retained
      value := value
      interpreted := interpreted
      observation := observation
      prepared := prepared
      output := output
      equivalent := prepared.reciprocal_equivalent_of_product interpreted product
      laws :=
        { source_eq := rfl
          value_eq := rfl
          interpreted_eq := rfl
          prepared_eq := rfl
          output_eq := rfl } }

end Realization

end Purelib.Algebra.Quadratic.Pair.Gaussian

end
