module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundary

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceBoundary

public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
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

namespace Coframe.Triangle.Angular.Source.Boundary.Inventory

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive

/-- Each signed side occurrence retains both its original coframe box and its actual oriented boundary slot. -/
public abbrev Occurrence := Fin 6 × Fin 4

/-- Read the same retained complete boundary observation head at an original signed occurrence. -/
@[expose] public def head (occurrence : Occurrence) : CoherentNamed := Boundary.heads occurrence.1 occurrence.2

/-- The original box order and original side order determine the actual six four-occurrence source words. -/
@[expose] public def rows : VectorData (List Occurrence) 6 :=
  vectorOfFn fun index => Boundary.word.map (fun side => (index, side))

/-- The zero-curl target has no unaccounted source occurrence in any original box. -/
public def emptyRows : VectorData (List Occurrence) 6 := vectorOfFn fun _ => []

/-- Each original completed boundary fold retains the exact same row of signed head occurrences. -/
private theorem row_output_original (index : Fin 6) :
    Boundary.outputs.get index = Sum.sumList ((rows.get index).map head) := by
  rewrite [rows, vectorOfFn_apply, Boundary.outputs, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl]
    rfl
  · rewrite [ite_eq_right north]
    rfl

/-- Every target row is exactly the genuine empty source word. -/
private theorem empty_original (index : Fin 6) :
    (CoherentNamed.Coherence.exact 0) = Sum.sumList ((emptyRows.get index).map head) := by
  rewrite [emptyRows, vectorOfFn_apply]
  rfl

/-- Completed row comparison fields retain their actual signed source words and genuine zero-curl payments. -/
private def Row (index : Fin 6) :=
  Sum.OutputComparison ((rows.get index).map head) ((emptyRows.get index).map head)

/-- Adopt all six already paid Green row factors with their same completed folds; no controller is rebuilt. -/
private def meanings : DependentVector Row := .ofFn fun index =>
  ⟨Boundary.outputs.get index, CoherentNamed.Coherence.exact 0,
    Boundary.zeroMeanings.get index, row_output_original index, empty_original index⟩

/-- Each row adopter keeps the exact original fold, saved payment and empty-word certificates. -/
private theorem meaning_original (index : Fin 6) : meanings.get index =
    ⟨Boundary.outputs.get index, CoherentNamed.Coherence.exact 0,
      Boundary.zeroMeanings.get index, row_output_original index, empty_original index⟩ :=
  DependentVector.ofFn_get _ index

/-- The true original ordered boundary inventory includes every signed side of every retained coframe box. -/
@[expose] public def word : List Occurrence := JacobianTriangle.word.flatMap fun index => rows.get index

/-- Construct only the missing whole inventory fold from the same retained actual signed source heads. -/
@[expose] public def output : CoherentNamed := Sum.sumList (word.map head)

/-- The target keeps the exact original empty-word fold after all six genuine zero-curl source payments. -/
private theorem empty_word : (CoherentNamed.Coherence.exact 0) =
    Sum.sumList ((JacobianTriangle.word.flatMap fun index => emptyRows.get index).map head) := by rfl

/-- Existing ordered flattening composes the six saved Green factors using their original row and whole operands. -/
public def compared := Sum.flatMap_ofObservations rows emptyRows head head meanings JacobianTriangle.word
  output (CoherentNamed.Coherence.exact 0) rfl empty_word

/-- The complete original source flattening factory retains every same ordered row and completed whole operand. -/
private theorem compared_original : compared =
    Sum.flatMap_ofObservations rows emptyRows head head meanings JacobianTriangle.word
      output (CoherentNamed.Coherence.exact 0) rfl empty_word := by rfl

/-- The ordered source adopter returns both supplied complete whole-fold operands unchanged. -/
public theorem compared_outputs : compared.first = output ∧ compared.last = CoherentNamed.Coherence.exact 0 :=
  Sum.flatMap_ofObservations_original rows emptyRows head head meanings JacobianTriangle.word
    output (CoherentNamed.Coherence.exact 0) rfl empty_word

/-- The actual six-box signed source inventory has a paid zero-curl reading from its retained Green controllers. -/
@[expose] public def zero : NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name :=
  Eq.mp (congrArg₂ (fun before after : CoherentNamed => NamedEquivalent before.name after.name)
    compared_outputs.1 compared_outputs.2) compared.comparison

/-- The inventory zero payment is exactly the ordered flattening of the six retained actual Green payments. -/
private theorem zero_original : zero =
    Eq.mp (congrArg₂ (fun before after : CoherentNamed => NamedEquivalent before.name after.name)
      compared_outputs.1 compared_outputs.2) compared.comparison := by rfl

end Coframe.Triangle.Angular.Source.Boundary.Inventory

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
