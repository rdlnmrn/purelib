module

import Purelib.Polynomial.Approximation.Gaussian.Residual.SignBracket
import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Build
import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Correspondence
import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.OriginalBankMatch
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Data.List.Membership
meta import Purelib.Polynomial.Approximation.Gaussian.Residual.SignBracket
meta import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Build
meta import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Correspondence
meta import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.OriginalBankMatch
meta import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.BuiltBankMatch
meta import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.SelectedLinear
meta import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.SelectedHigher
meta import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.ReducedResidual
meta import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.ObservationCorrespondence
meta import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.HigherCorrespondence
meta import Purelib.RootIsolation.Multiplicity.Observation.CCL.BuiltCorrespondence
meta import Purelib.RootIsolation.Multiplicity.Observation.CCL.Correspondence
meta import Purelib.Polynomial.Approximation.Gaussian.Localization.Selection
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Approximation.Gaussian.Name.Sampling

/-!
# Bracket-selected and bank-owned linear roots

An exact zero bracket selects an original root independently of a linear
polynomial's finite bank. The retained comparison checks that bank's original
index and name; a different linear bank exercises the no-match outcome.
-/

namespace TestPurelib.RootIsolation.PolynomialCorrespondence

open Purelib.Data.Rat
open Purelib.Data.Rat.Interval.SignBracket (Bracket)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Approximation.Gaussian.Residual.SignBracket (rootOwner)
open Purelib.Approximation.Gaussian
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial

/-- The original rational polynomial `X`. -/
private meta def polynomial : Basic.CoordinatePolynomial := ⟨[1, 0]⟩

/-- A weak sign bracket whose two retained endpoints are the exact zero root. -/
private meta def bracket : Bracket polynomial.eval :=
  ⟨⟨0, 0, by decide⟩, by decide, by decide⟩

/-- Execute the original bracket and bank producers and inspect their retained finite comparison. -/
private meta def checkMatched : IO Unit := do
  let selected := rootOwner polynomial bracket (by decide)
  let bankPolynomial := Map.Gaussian.gaussianPolynomial polynomial
  match Build.isolate bankPolynomial with
  | .zeroNumerator _ _ => throw (IO.userError "the linear source was classified as zero")
  | .nonzero result =>
    match original : Index.NonzeroResult.rootIndices result with
    | [index] =>
      let retained := Correspondence.search result selected
      unless retained.1.length = 1 do
        throw (IO.userError "the comparison did not retain the original singleton bank")
      match found : retained.2.val with
      | none => throw (IO.userError "the bracket zero did not match the linear bank site")
      | some matched =>
        have matchedEntry := Correspondence.search_match_mem result selected matched found
        have sameIndex : matched.1.1 = index := by
          have present := Index.NonzeroResult.mem_rootIndices result matched.1.1
          rw [original] at present
          exact Purelib.Data.List.Membership.mem_singleton.mp present
        have originalName : Equivalence.NamedEquivalent (Name.NonzeroResult.rootName result index)
            (Geometric.SignBracket.channel bracket).name := by
          have originalName := Correspondence.Match.rootNameEquivalent matched
          rw [sameIndex] at originalName
          exact originalName
        let compared := originalName.compare 0 0 1 (by decide)
        let bankSample := (Name.Sampling.approximation (Name.NonzeroResult.rootName result index)).sample
          compared.leftIndex
        let bracketSample := (Name.Sampling.approximation (Geometric.SignBracket.channel bracket).name).sample
          compared.rightIndex
        unless bankSample = 0 ∧ bracketSample = 0 do
          throw (IO.userError "the original bank index or bracket comparison changed its exact zero")
        match matched.1.2.comparison with
        | .equal _ => pure ()
        | .distinct _ _ => throw (IO.userError "a successful match did not retain its equality branch")
        let _ := matchedEntry
        pure ()
    | _ => throw (IO.userError "the linear source did not retain exactly one original root index")

/-- Comparing the zero root with an independently built `X - 1` bank keeps its actual separation cache. -/
private meta def checkUnmatched : IO Unit := do
  let selected := rootOwner polynomial bracket (by decide)
  let differentPolynomial : Basic.CoordinatePolynomial := ⟨[1, -1]⟩
  match Build.isolate (Map.Gaussian.gaussianPolynomial differentPolynomial) with
  | .zeroNumerator _ _ => throw (IO.userError "the different linear source was classified as zero")
  | .nonzero result =>
    let retained := Correspondence.search result selected
    match retained.2.val with
    | some _ => throw (IO.userError "the distinct linear roots were reported equal")
    | none =>
      match retained.1 with
      | [⟨_, compared⟩] =>
        match compared.comparison with
        | .equal _ => throw (IO.userError "the failed search lost its distinct comparison")
        | .distinct prepared _ =>
          unless 0 < prepared.apart.certificate.lowerSq do
            throw (IO.userError "the retained distinct comparison lost its positive gap")
      | _ => throw (IO.userError "the failed search did not retain its singleton comparison")

/-- A bracket residual computes and matches its original bank site without a supplied site or search result. -/
private meta def checkConstructedMatch : IO Unit := do
  let bankPolynomial := Map.Gaussian.gaussianPolynomial polynomial
  have positive : 0 < bankPolynomial.natDegree := by decide
  let residual := Purelib.Polynomial.Approximation.Gaussian.Residual.SignBracket.residual polynomial bracket positive
  let root := rootOwner polynomial bracket positive
  let retained := Correspondence.matchBank bankPolynomial none residual
  let result := retained.1.val
  let matched := retained.2.2
  let index := matched.1
  have resultIsOriginal := retained.1.property
  unless root.owner.polynomial = bankPolynomial do
    throw (IO.userError "the original bracket owner was changed")
  match original : Index.NonzeroResult.rootIndices result with
  | [originalIndex] =>
    have sameIndex : index = originalIndex := by
      have present := Index.NonzeroResult.mem_rootIndices result index
      rewrite [original] at present
      exact Purelib.Data.List.Membership.mem_singleton.mp present
    let compared := matched.2.compare 0 0 1 (by decide)
    let bracketSample := (Name.Sampling.approximation (Geometric.SignBracket.channel bracket).name).sample
      compared.leftIndex
    let bankSample := (Name.Sampling.approximation (Admission.ofResult result index).channel.name).sample
      compared.rightIndex
    unless bracketSample = 0 ∧ bankSample = 0 do
      throw (IO.userError "the constructed bank match changed the bracket or original site reading")
    let _ := sameIndex
    let _ := resultIsOriginal
    pure ()
  | _ => throw (IO.userError "the constructed linear bank did not retain exactly one original root index")

#eval checkMatched
#eval checkUnmatched
#eval checkConstructedMatch

end TestPurelib.RootIsolation.PolynomialCorrespondence
