module

public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Admission
public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Contract
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.Orbit
public import Purelib.Data.Function.Orbit
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# A retained polynomial orbit at an original root site

The original root result, dependent index and admission remain the parents of
both the persistent root cursor and the cached coherent evaluation chain.
Updating either component retains the exact other component.
-/

public section

namespace Purelib.RootIsolation.Multiplicity.CCL.Polynomial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Basic (NonzeroResult)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Index.NonzeroResult (RootIndex)

set_option genInjectivity false in
/-- A persistent original root cursor and the cached orbit of its admitted channel.

The original result and site index are unchanged. The admission owns the
orbit's initial coherent channel; its existing comparison relates that
channel to the same original root name used by the cursor.
-/
structure RootOrbit {source : CoefficientPolynomial} {result : NonzeroResult source}
    {index : RootIndex result} (admission : Admission result index)
    (polynomial : CoefficientPolynomial) (count : Nat) where
  /-- The current persistent cursor at the original result and root index. -/
  cursor : Persistent.NonzeroResult.RootState result index
  /-- The retained coherent Horner orbit starting at the original admission channel. -/
  orbit : Horner.Orbit polynomial admission.channel count

constructive_injectivity RootOrbit

namespace RootOrbit

/-- Build the original root's initial cursor and one finite coherent orbit. -/
def initial {source : CoefficientPolynomial} {result : NonzeroResult source}
    {index : RootIndex result} (admission : Admission result index)
    (polynomial : CoefficientPolynomial) (count : Nat) : RootOrbit admission polynomial count :=
  ⟨Persistent.NonzeroResult.rootInitial result index, Horner.orbit polynomial admission.channel count⟩

/-- Request more of the same original root cursor while retaining the exact cached orbit. -/
@[expose] def request {source : CoefficientPolynomial} {result : NonzeroResult source}
    {index : RootIndex result} {admission : Admission result index}
    {polynomial : CoefficientPolynomial} {count : Nat} (state : RootOrbit admission polynomial count)
    (epsilon : Rational) (positive : 0 < epsilon) (bits : Nat) : RootOrbit admission polynomial count :=
  ⟨Persistent.NonzeroResult.rootRequest result index state.cursor epsilon positive bits, state.orbit⟩

/-- A root request preserves the exact existing orbit value. -/
theorem request_orbit {source : CoefficientPolynomial} {result : NonzeroResult source}
    {index : RootIndex result} {admission : Admission result index}
    {polynomial : CoefficientPolynomial} {count : Nat} (state : RootOrbit admission polynomial count)
    (epsilon : Rational) (positive : 0 < epsilon) (bits : Nat) :
    (state.request epsilon positive bits).orbit = state.orbit := (rfl)

/-- A request satisfies the original indexed root cursor's full persistence contract. -/
theorem request_contract {source : CoefficientPolynomial} {result : NonzeroResult source}
    {index : RootIndex result} {admission : Admission result index}
    {polynomial : CoefficientPolynomial} {count : Nat} (state : RootOrbit admission polynomial count)
    (epsilon : Rational) (positive : 0 < epsilon) (bits : Nat) :
    Contract.NonzeroResult.RequestContract result index state.cursor epsilon positive bits :=
  Contract.NonzeroResult.rootRequest_contract result index state.cursor epsilon positive bits

/-- Extend the same cached orbit by one step while retaining the exact original root cursor. -/
@[expose] def extend {source : CoefficientPolynomial} {result : NonzeroResult source}
    {index : RootIndex result} {admission : Admission result index}
    {polynomial : CoefficientPolynomial} {count : Nat} (state : RootOrbit admission polynomial count) :
    RootOrbit admission polynomial (count + 1) :=
  ⟨state.cursor, state.orbit.extend⟩

/-- Extending the orbit preserves the exact existing root cursor. -/
theorem extend_cursor {source : CoefficientPolynomial} {result : NonzeroResult source}
    {index : RootIndex result} {admission : Admission result index}
    {polynomial : CoefficientPolynomial} {count : Nat} (state : RootOrbit admission polynomial count) :
    state.extend.cursor = state.cursor := (rfl)

/-- Extending the orbit preserves all earlier original bounded channel reads. -/
theorem extend_read {source : CoefficientPolynomial} {result : NonzeroResult source}
    {index : RootIndex result} {admission : Admission result index}
    {polynomial : CoefficientPolynomial} {count : Nat} (state : RootOrbit admission polynomial count)
    (position : Fin (count + 1)) :
    state.extend.orbit.read position.castSucc = state.orbit.read position :=
  state.orbit.read_extend position

end RootOrbit
end Purelib.RootIsolation.Multiplicity.CCL.Polynomial

end
