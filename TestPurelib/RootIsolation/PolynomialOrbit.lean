module

import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Build
import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Orbit
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Data.List.Membership
meta import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Build
meta import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Orbit
meta import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.Orbit
meta import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
meta import Purelib.Data.Function.Orbit
meta import Purelib.Polynomial.Dense.Rational.Map.Gaussian
meta import Purelib.Approximation.Gaussian.Name.Sampling
meta import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
meta import Purelib.Data.Gaussian.Basic
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Order.Basic

/-!
# Persistent root cursor and retained orbit regression

The original linear root result supplies its one actual dependent site index.
Two fixed requests and one orbit extension exercise its existing cursor and
the cached coherent Horner chain.
-/

namespace TestPurelib.RootIsolation.PolynomialOrbit

open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Rational
open Purelib.Approximation.Gaussian
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial

/-- The original rational polynomial `X`. -/
private meta def polynomial : Basic.CoordinatePolynomial := ⟨[1, 0]⟩

/-- Exercise the original indexed root cursor and bounded retained orbit reads. -/
private meta def check : IO Unit := do
  let bankPolynomial := Map.Gaussian.gaussianPolynomial polynomial
  match Build.isolate bankPolynomial with
  | .zeroNumerator _ _ => throw (IO.userError "the linear source was classified as zero")
  | .nonzero result =>
    match original : Index.NonzeroResult.rootIndices result with
    | [index] =>
      let admission := Admission.ofResult result index
      let initial := RootOrbit.initial admission bankPolynomial 1
      let requested := initial.request 1 (by decide) 2
      let extended := requested.extend
      let requestedAgain := extended.request 1 (by decide) 3
      have originalSite : index ∈ Index.NonzeroResult.rootIndices result := by
        rewrite [original]
        exact Purelib.Data.List.Membership.mem_singleton.mpr rfl
      have firstOrbitUnchanged := initial.request_orbit 1 (by decide) 2
      have secondOrbitUnchanged := extended.request_orbit 1 (by decide) 3
      have firstReadUnchanged := requested.extend_read ⟨0, by decide⟩
      have secondReadUnchanged := requested.extend_read ⟨1, by decide⟩
      have cursorUnchanged := requested.extend_cursor
      have firstContract := initial.request_contract 1 (by decide) 2
      have secondContract := extended.request_contract 1 (by decide) 3
      let firstWord := Persistent.NonzeroResult.rootWord result index initial.cursor
      let secondWord := Persistent.NonzeroResult.rootWord result index requested.cursor
      let thirdWord := Persistent.NonzeroResult.rootWord result index requestedAgain.cursor
      unless secondWord.take firstWord.length = firstWord ∧
          secondWord.length = firstWord.length + 2 ∧
          thirdWord.take secondWord.length = secondWord ∧
          thirdWord.length = secondWord.length + 3 do
        throw (IO.userError "the original indexed root cursor did not preserve its finite prefixes")
      let firstBefore := (Name.Sampling.approximation (requested.orbit.read ⟨0, by decide⟩).name).sample 0
      let firstAfter := (Name.Sampling.approximation (extended.orbit.read ⟨0, by decide⟩).name).sample 0
      let secondBefore := (Name.Sampling.approximation (requested.orbit.read ⟨1, by decide⟩).name).sample 0
      let secondAfter := (Name.Sampling.approximation (extended.orbit.read ⟨1, by decide⟩).name).sample 0
      unless firstBefore = firstAfter ∧ secondBefore = secondAfter do
        throw (IO.userError "orbit extension changed an earlier retained channel read")
      let comparison := admission.equivalent.compare 0 0 1 (by decide)
      let siteSample := (Name.Sampling.approximation (Name.NonzeroResult.rootName result index)).sample
        comparison.leftIndex
      let admittedSample := (Name.Sampling.approximation admission.channel.name).sample comparison.rightIndex
      unless siteSample = 0 ∧ admittedSample = 0 do
        throw (IO.userError "the cursor and admission lost the original zero site")
      let _ := originalSite
      let _ := firstOrbitUnchanged
      let _ := secondOrbitUnchanged
      let _ := firstReadUnchanged
      let _ := secondReadUnchanged
      let _ := cursorUnchanged
      let _ := firstContract
      let _ := secondContract
      pure ()
    | _ => throw (IO.userError "the linear source did not retain exactly one original root index")

#eval check

end TestPurelib.RootIsolation.PolynomialOrbit
