module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundary
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundaryInventory
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundaryConnectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundarySewing

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawBackwards

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadialCanonical

public import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Angular.Source.Boundary.Period

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

/-- The actual right source word retains every original terminal observation in original face order. -/
@[expose] public def output := Sum.sumList (JacobianTriangle.word.map fun index => heads index 1)

/-- Each actual terminal source keeps its original retained programme bank index. -/
private def rightProgram (index : Fin 6) := (programs.get index).get 1

/-- The complete terminal-source fold keeps its exact original six-programme word without a productive-head factory. -/
private theorem output_original : output =
    RefinementProgram.outputSum (JacobianTriangle.word.map rightProgram) := by
  have rows (word : List (Fin 6)) : Sum.sumList (word.map fun index => heads index 1) =
      RefinementProgram.outputSum (word.map rightProgram) := by
    induction word with
    | nil => rfl
    | cons index remaining prior =>
      exact congrArg₂ CoherentNamed.add (head_original index 1) prior
  exact rows _

/-- The actual left source word retains its original signed observations in the paid reversed raw occurrence order. -/
@[expose] public def leftOutput := Sum.sumList (Raw.Backwards.word.map fun index => heads index 3)

/-- The original append operation adopts all three completed surviving source folds. -/
@[expose] public def split := Sum.append_ofObservations Inventory.head Sewing.rightWord Sewing.leftWord
  output leftOutput Sewing.outerOutput rfl rfl rfl

/-- The true Green/internal-source payment compares the actual right plus signed-left outputs to exact zero. -/
private def splitZero : NamedEquivalent (CoherentNamed.add output leftOutput).name
    (CoherentNamed.Coherence.exact 0).name := split.symm.trans Sewing.outerZero

/-- Each left head has its actual original programme parent, including the distinct old North stationary source. -/
private def leftProgram (index : Fin 6) := (programs.get index).get 3

/-- Scalar same-observation identities retain the exact original left programme word without a head factory. -/
private theorem left_output_original : leftOutput =
    RefinementProgram.outputSum (Raw.Backwards.word.map leftProgram) := by
  have rows (word : List (Fin 6)) : Sum.sumList (word.map fun index => heads index 3) =
      RefinementProgram.outputSum (word.map leftProgram) := by
    induction word with
    | nil => rfl
    | cons index remaining prior =>
      exact congrArg₂ CoherentNamed.add (head_original index 3) prior
  exact rows _

/-- Compare the same two retained whole left words using only the original per-head relations and completed outputs. -/
private def leftCompared := RefinementProgram.outputSum_map_compare_ofObservations leftProgram
  (fun index => Raw.Backwards.programs.get index) (fun index => heads index 3) Raw.Backwards.lastHead
  (fun index => head_original index 3) (fun index => (Raw.Backwards.observations.get index).output_original)
  (fun index => Connectors.leftMeanings.get index) Raw.Backwards.word leftOutput Raw.Backwards.folds.1
  left_output_original Raw.Backwards.last_output

/-- The complete left-word constructor keeps the same programme/observation parents and existing controller order. -/
private theorem left_compared_original : leftCompared =
    RefinementProgram.outputSum_map_compare_ofObservations leftProgram
      (fun index => Raw.Backwards.programs.get index) (fun index => heads index 3) Raw.Backwards.lastHead
      (fun index => head_original index 3) (fun index => (Raw.Backwards.observations.get index).output_original)
      (fun index => Connectors.leftMeanings.get index) Raw.Backwards.word leftOutput Raw.Backwards.folds.1
      left_output_original Raw.Backwards.last_output := by rfl

/-- Both complete original whole source operands are returned literally by the observed-word adopter. -/
private theorem left_compared_outputs : leftCompared.first = leftOutput ∧ leftCompared.last = Raw.Backwards.folds.1 :=
  RefinementProgram.outputSum_map_compare_ofObservations_original leftProgram
    (fun index => Raw.Backwards.programs.get index) (fun index => heads index 3) Raw.Backwards.lastHead
    (fun index => head_original index 3) (fun index => (Raw.Backwards.observations.get index).output_original)
    (fun index => Connectors.leftMeanings.get index) Raw.Backwards.word leftOutput Raw.Backwards.folds.1
    left_output_original Raw.Backwards.last_output

/-- The actual left source fold is compared to the same retained reversed-raw whole source output. -/
private def leftMeaning : NamedEquivalent leftOutput.name Raw.Backwards.folds.1.name :=
  Eq.mp (congrArg₂ (fun first last : CoherentNamed => NamedEquivalent first.name last.name)
    left_compared_outputs.1 left_compared_outputs.2) leftCompared.equivalent

/-- Per-head constant admission and the original paid reversal/primitive chain retain the negative period unit. -/
public def leftPeriod : NamedEquivalent leftOutput.name (CoherentNamed.neg Raw.Radial.Canonical.period.1).name :=
  leftMeaning.trans Raw.Backwards.period

/-- The actual sewn right word is the negative of the same signed-left word by genuine paid source cancellation. -/
public def rightAsNegLeft : NamedEquivalent output.name (CoherentNamed.neg leftOutput).name :=
  equivalent_neg_of_add_zero leftOutput output ((Add.coherentAdd_comm leftOutput output).trans splitZero)

/-- Actual coframe terminal sources have the same original canonical period by finite Green and primitive payments.

The original source programme admissions, signed occurrence permutation,
actual connector substitutions and saved reverse-raw period controller
supply this relation. No winding, projected phase or desired period
identity is an integral premise. Physical and Trace sources remain
independent operands outside this same coframe word.
-/
@[expose] public def compared : NamedEquivalent output.name Raw.Radial.Canonical.period.1.name :=
  rightAsNegLeft.trans ((coherentNeg_respects leftOutput
    (CoherentNamed.neg Raw.Radial.Canonical.period.1) leftPeriod).trans
      (coherent_doubleNeg Raw.Radial.Canonical.period.1).symm)

/-- The complete source-period payment preserves the exact Green, adjacent-source, left-word and raw-period factors. -/
private theorem compared_original : compared =
    rightAsNegLeft.trans ((coherentNeg_respects leftOutput
      (CoherentNamed.neg Raw.Radial.Canonical.period.1) leftPeriod).trans
        (coherent_doubleNeg Raw.Radial.Canonical.period.1).symm) := by rfl


end Coframe.Triangle.Angular.Source.Boundary.Period

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
