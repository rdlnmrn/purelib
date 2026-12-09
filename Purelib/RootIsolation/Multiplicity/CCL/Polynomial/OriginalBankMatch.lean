module

public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Admission
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Rat.Fraction
public import Purelib.Polynomial.Approximation.Gaussian.Residual
public import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Basic
public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Build
public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Index
public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.ReducedResidual
import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.BuiltBankMatch
import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Build.Origin
import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.FastBankMatch
import Purelib.Approximation.Gaussian.Name.Coherent.Refinement.State
import Purelib.Polynomial.Dense.Gaussian.Degree

/-!
# Matching an original residual to its constructed root bank

The original polynomial residual is transported to the actual reduced side.
The original side builder's provenance determines its retained positive input
and observation family; the computed localization selection matches one
original dependent bank index.
-/

public section

namespace Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Correspondence

open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Coprime.Side (PositiveSideInput)
open Purelib.Polynomial.Approximation.Gaussian (Residual)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RootIsolation
open Purelib.RationalFunctions
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Basic (NonzeroResult)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Index.NonzeroResult (RootIndex)

/-- One matching original bank index and its operational comparison with the supplied channel. -/
abbrev BuiltMatch {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    (_request : Option Rational) {channel : CoherentNamed}
    (_residual : Residual result.rfap.input.reduction.numeratorReduced channel) :=
  (index : RootIndex result) × NamedEquivalent channel.name (Admission.ofResult result index).channel.name

/-- Inspect the actual original side and select one matching bank index. -/
private def matchSide {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    (request : Option Rational) (isolated : Build.isolate polynomial request = .nonzero result)
    {channel : CoherentNamed} (residual : Residual result.rfap.input.reduction.numeratorReduced channel)
    (actual : Side.Basic.SideResult result.rfap.input.reduction.numeratorReduced
      result.rfap.input.reduction.denominatorReduced)
    (sideSame : result.rfap.numeratorSites = actual) : BuiltMatch result request residual := by
  cases actual with
  | constant _ degreeZero _ =>
      have positive := residual.degreePositive
      rewrite [degreeZero] at positive
      exact False.elim (Nat.not_lt_zero 0 positive)
  | positive input family =>
      let reduction := result.rfap.input.reduction
      have built : Side.Build.buildSide reduction.numeratorReduced reduction.denominatorReduced
          reduction.numeratorReduced_normalized result.rfap.input.numeratorReducedNonzero
          result.rfap.input.denominatorReducedNonzero (Reduction.Basic.ReducedPair.coprime reduction) request =
          .positive input family := by
        have side := Build.isolate_numeratorSide request result isolated
        change result.rfap.numeratorSites = Side.Build.buildSide reduction.numeratorReduced
          reduction.denominatorReduced reduction.numeratorReduced_normalized
          result.rfap.input.numeratorReducedNonzero result.rfap.input.denominatorReducedNonzero
          (Reduction.Basic.ReducedPair.coprime reduction) request at side
        exact side.symm.trans sideSame
      have familySame := Side.Build.positive_family reduction.numeratorReduced reduction.denominatorReduced
        reduction.numeratorReduced_normalized result.rfap.input.numeratorReducedNonzero
        result.rfap.input.denominatorReducedNonzero (Reduction.Basic.ReducedPair.coprime reduction)
        request input family built
      have positiveSide : result.rfap.numeratorSites = .positive input (input.buildFamily request) :=
        sideSame.trans (congrArg (fun family : PositiveSideInput.PositiveFamily input =>
          Side.Basic.SideResult.positive input family) familySame)
      let matched := matchBuiltPositive result request input positiveSide
        (Build.isolate_numeratorCCL request result isolated) residual
      exact ⟨matched.2.1, matched.2.2⟩

/-- Match a residual to an already retained nonzero result of the original polynomial bank builder.

Stage-zero box exclusion identifies a unique matching site immediately and
delegates equivalence lazily; when more than one candidate overlaps at stage
zero, the complete localization matcher runs directly.
-/
def matchIsolated {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    (request : Option Rational) (isolated : Build.isolate polynomial request = .nonzero result)
    {channel : CoherentNamed} (residual : Residual polynomial channel) :
    (reduced : { value : Residual result.rfap.input.reduction.numeratorReduced channel //
      value = NonzeroResult.reducedResidual result residual }) × BuiltMatch result request reduced.val := by
  let reduced := NonzeroResult.reducedResidual result residual
  let matched : BuiltMatch result request reduced :=
    match tryFastMatch result (fun () =>
        matchSide result request isolated reduced result.rfap.numeratorSites rfl) with
    | some fast => fast
    | none => matchSide result request isolated reduced result.rfap.numeratorSites rfl
  exact ⟨⟨reduced, rfl⟩, matched⟩

/-- Construct the original polynomial bank and match the supplied positive-degree residual to its actual site.

The residual's positive-degree witness rules out the zero-polynomial outcome.
The returned nonzero result is exactly the original bank constructor's result;
the residual, factor selection and root index all retain their original owners.
-/
def matchBank (polynomial : CoefficientPolynomial) (request : Option Rational)
    {channel : CoherentNamed} (residual : Residual polynomial channel) :
    (result : { value : NonzeroResult polynomial // Build.isolate polynomial request = .nonzero value }) ×
      (reduced : { value : Residual result.val.rfap.input.reduction.numeratorReduced channel //
        value = NonzeroResult.reducedResidual result.val residual }) × BuiltMatch result.val request reduced.val := by
  cases isolated : Build.isolate polynomial request with
  | zeroNumerator zero _ =>
      have nonzero := Dense.Gaussian.Degree.Global.isZero_false_of_natDegree_pos residual.degreePositive
      exact False.elim (Bool.noConfusion (nonzero.symm.trans zero))
  | nonzero result =>
      let matched := matchIsolated result request isolated residual
      exact ⟨⟨result, rfl⟩, matched.1, matched.2⟩

/-- Construct the original polynomial bank and match a cheaply refinable residual by up to `fuel` refinement steps. -/
def matchBankWithFuel (polynomial : CoefficientPolynomial) (request : Option Rational)
    (fuel : Nat) {channel : CoherentNamed} (residual : Residual polynomial channel) :
    (result : { value : NonzeroResult polynomial // Build.isolate polynomial request = .nonzero value }) ×
      (reduced : { value : Residual result.val.rfap.input.reduction.numeratorReduced channel //
        value = NonzeroResult.reducedResidual result.val residual }) × BuiltMatch result.val request reduced.val := by
  cases isolated : Build.isolate polynomial request with
  | zeroNumerator zero _ =>
      have nonzero := Dense.Gaussian.Degree.Global.isZero_false_of_natDegree_pos residual.degreePositive
      exact False.elim (Bool.noConfusion (nonzero.symm.trans zero))
  | nonzero result =>
      let reduced := NonzeroResult.reducedResidual result residual
      let initState := Approximation.Gaussian.Name.Coherent.Refinement.State.initial channel
      let matched : BuiltMatch result request reduced :=
        match tryFastMatchWithFuel result (fun () =>
            matchSide result request isolated reduced result.rfap.numeratorSites rfl) fuel initState with
        | some fast => fast
        | none => matchSide result request isolated reduced result.rfap.numeratorSites rfl
      exact ⟨⟨result, rfl⟩, ⟨reduced, rfl⟩, matched⟩

end Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Correspondence

end
