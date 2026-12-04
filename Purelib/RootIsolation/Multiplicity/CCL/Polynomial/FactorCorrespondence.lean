module

public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.ReducedResidual
public import Purelib.Polynomial.Approximation.Gaussian.Localization.Selection
import Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Context.Basic

/-!
# Original side occurrence of a residual-selected factor

Localization consumes the actual positive side's retained decomposition.
Its computed selected factor is mapped back to the original bounded side
context without identifying independent numerical root owners.
-/

public section

namespace Purelib.RootIsolation.Multiplicity.CCL.Polynomial.FactorCorrespondence

open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Coprime.Side (PositiveSideInput)
open Purelib.Polynomial.Approximation.Gaussian (Residual)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- The localization factor entries are the original side's exact ordered entries. -/
theorem entries_eq {source opposite : CoefficientPolynomial} {channel : CoherentNamed}
    (input : PositiveSideInput source opposite) (residual : Residual source channel) :
    (prepareSideResidual input residual).factors.entries = input.entries := by
  calc
    _ = (prepareSideResidual input residual).decomposition.positiveMultiplicityEntries :=
      (prepareSideResidual input residual).factors.entries_eq
    _ = input.entries := congrArg (fun decomposition => decomposition.positiveMultiplicityEntries)
      (prepareSideResidual_decomposition input residual)

/-- Select the original side context at the computed residual-selected factor position.

Both casts retain the original bounded occurrence value. They use the
localization entries' exact equality to the original decomposition entries
and the original context enumeration's length certificate.
-/
def contextIndex {source opposite : CoefficientPolynomial} {channel : CoherentNamed}
    (input : PositiveSideInput source opposite) (residual : Residual source channel)
    (selection : Polynomial.Approximation.Gaussian.Localization.Preparation.Selection
      (prepareSideResidual input residual)) :
    Fin input.contexts.length :=
  let entry := Fin.cast (congrArg List.length (entries_eq input residual)) selection.occurrence.factorIndex
  Fin.cast input.contexts_length.symm entry

/-- List lookup commutes with transport along the original list equality. -/
private theorem get_cast {α : Type} (first second : List α) (same : first = second)
    (index : Fin first.length) : second.get (Fin.cast (congrArg List.length same) index) = first.get index := by
  cases same
  rfl

/-- The computed selected localization factor is the actual focus at the returned original context index. -/
theorem context_focus {source opposite : CoefficientPolynomial} {channel : CoherentNamed}
    (input : PositiveSideInput source opposite) (residual : Residual source channel)
    (selection : Polynomial.Approximation.Gaussian.Localization.Preparation.Selection
      (prepareSideResidual input residual)) :
    (input.contexts.get (contextIndex input residual selection)).focus =
      (prepareSideResidual input residual).factors.entries.get
        selection.occurrence.factorIndex := by
  let preparation := prepareSideResidual input residual
  let index := contextIndex input residual selection
  have focus := Context.Basic.positiveContexts_get_focus input.entries index
  have castEq : Fin.cast (Context.Basic.positiveContexts_length input.entries) index =
      Fin.cast (congrArg List.length (entries_eq input residual)) selection.occurrence.factorIndex :=
    Fin.ext rfl
  rewrite [castEq] at focus
  exact focus.trans (get_cast preparation.factors.entries input.entries (entries_eq input residual)
    selection.occurrence.factorIndex)

/-- The selected factor polynomial is exactly the polynomial in the original focused side occurrence. -/
theorem context_polynomial {source opposite : CoefficientPolynomial} {channel : CoherentNamed}
    (input : PositiveSideInput source opposite) (residual : Residual source channel)
    (selection : Polynomial.Approximation.Gaussian.Localization.Preparation.Selection
      (prepareSideResidual input residual)) :
    (input.contexts.get (contextIndex input residual selection)).focus.part.polynomial =
      selection.factorPolynomial :=
  congrArg (fun entry : Positive.PositiveEntry => entry.part.polynomial) (context_focus input residual selection)

/-- The original residual channel agrees with the computed selected factor-root channel. -/
def selectedEquivalent {source opposite : CoefficientPolynomial} {channel : CoherentNamed}
    (input : PositiveSideInput source opposite) (residual : Residual source channel)
    (selection : Polynomial.Approximation.Gaussian.Localization.Preparation.Selection
      (prepareSideResidual input residual)) :
    NamedEquivalent channel.name selection.channel.name :=
  residual.equivalent.trans selection.namedEquivalent

/-- Compute one retained factor selection and its matching original context occurrence.

The selected root channel and the original context index are returned with
their same-factor and original-channel comparison certificates. The computed
localization and its caches are retained once in the first component.
-/
def select {source opposite : CoefficientPolynomial} {channel : CoherentNamed}
    (input : PositiveSideInput source opposite) (residual : Residual source channel) :
    (selection : Polynomial.Approximation.Gaussian.Localization.Preparation.Selection
      (prepareSideResidual input residual)) ×
      (_index : { index : Fin input.contexts.length // index = contextIndex input residual selection ∧
        (input.contexts.get index).focus.part.polynomial = selection.factorPolynomial }) ×
        NamedEquivalent channel.name selection.channel.name := by
  let selection := (prepareSideResidual input residual).select
  let index := contextIndex input residual selection
  exact ⟨selection, ⟨index, rfl, context_polynomial input residual selection⟩,
    selectedEquivalent input residual selection⟩

end Purelib.RootIsolation.Multiplicity.CCL.Polynomial.FactorCorrespondence

end
