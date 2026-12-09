module

public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport
public import Purelib.Approximation.Gaussian.Provenance.Power
import Purelib.Approximation.Gaussian.Geometric.Equivalence

/-! # Localize a carried power-root name in its own prepared fibre -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Budget.FibreAt

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Provenance.Power (PowerIdentity)

/-- Localize the actual carried root in the same complete fibre that is returned for the parameter.

The isolation input and assignment are both materialized once. The
fibre and the name classification consume those same caches at the
supplied nonzero parameter and degree.
-/
public def prepareNamed {floor ceiling : Rational} {degree : RootDegree}
    (budget : Preparation.Budget floor ceiling degree) (parameter : Canonical)
    (lower : floor ≤ normSq parameter) (upper : normSq parameter ≤ budget.upper)
    (nonzero : parameter ≠ 0) (two : 2 ≤ degree.value)
    (product : CoherentNamed) (equation : PowerIdentity product degree.value parameter) :
    (fibre : FibreAt budget parameter lower) ×
      RootOwnerFrames.NameSelection
        (fun label => (fibre.preparedCache label).approximation.val.toNamed) product.name := by
  let retained := prepareLocalized budget parameter lower upper nonzero two
  let input := retained.1.val
  let localized := retained.2.1.val
  let fibre := retained.2.2.val
  have original : LocalizedInputAt fibre input retained.1.property localized :=
    (congrArg FibreAt.original retained.2.2.property).trans
      (ofLocalization_original budget parameter lower upper nonzero two input retained.1.property localized)
  let source := GeometricApproximation.ofNamed product.name
  let sampled := PowerIdentity.transport (second := CoherentNamed.ofApproximation source.toApproximation) equation
    (GeometricApproximation.ofNamed_equivalent product.name)
  let selected := fibre.selectLocalizedRaw input retained.1.property localized original source sampled
  let named := (GeometricApproximation.ofNamed_equivalent product.name).symm.trans selected.2.val.equivalent
  exact ⟨fibre, ⟨selected.2.val.index, named⟩⟩

end Purelib.RootIsolation.Power.Frame.Preparation.Budget.FibreAt
