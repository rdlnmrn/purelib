module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundary
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundaryInventory
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundaryConnectors

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawBackwards

import Purelib.Data.List.Permutation
import Purelib.Integration.Program.Comparison
public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.List.Map
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
public import Purelib.Approximation.Gaussian.Arithmetic.Add
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Norm.Sum.Basic
public import Purelib.Approximation.Gaussian.Sequence.Equivalence
public import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence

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

namespace Coframe.Triangle.Angular.Source.Boundary.Sewing

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum_map_perm)
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- The retained top and next-bottom occurrences form each actual internal connector row. -/
private def pairRows : VectorData (List Inventory.Occurrence) 6 := vectorOfFn fun index =>
  [(index, 2), (JacobianTriangle.successor index, 0)]

/-- Each pair cancellation has an empty target word, retaining its actual signed source operands. -/
private def emptyRows : VectorData (List Inventory.Occurrence) 6 := vectorOfFn fun _ => []

/-- Retain the missing complete two-head folds, keeping both source owners and their actual zero tails. -/
private def pairOutputs : VectorData CoherentNamed 6 := vectorOfFn fun index =>
  Sum.sumList ((pairRows.get index).map Inventory.head)

/-- Each original two-source pair keeps its same complete signed source-fold equation. -/
private theorem pair_output_original (index : Fin 6) : pairOutputs.get index =
    CoherentNamed.add (heads index 2)
      (CoherentNamed.add (heads (JacobianTriangle.successor index) 0) (CoherentNamed.Coherence.exact 0)) := by
  rewrite [pairOutputs, vectorOfFn_apply, pairRows, vectorOfFn_apply]
  rfl

/-- Each pair payment retains its actual two-source fold and the genuine completed connector cancellation. -/
private def PairMeaning (index : Fin 6) :=
  Sum.OutputComparison ((pairRows.get index).map Inventory.head) ((emptyRows.get index).map Inventory.head)

/-- Attach only the missing exact-zero tail law around each same retained actual adjacent cancellation factor. -/
private def pairAt (index : Fin 6) : PairMeaning index := by
  have source := pair_output_original index
  let zero := CoherentNamed.Coherence.exact 0
  let tail := Arithmetic.Add.coherentAdd_zero_right (heads (JacobianTriangle.successor index) 0)
  let relation := (Congruence.coherentAdd_respects (heads index 2) (heads index 2)
    (CoherentNamed.add (heads (JacobianTriangle.successor index) 0) zero)
    (heads (JacobianTriangle.successor index) 0) (NamedEquivalent.refl (heads index 2).name) tail).trans
    (Connectors.faceMeanings.get index)
  have endpoint := congrArg (fun actual : CoherentNamed => NamedEquivalent actual.name zero.name) source.symm
  exact ⟨pairOutputs.get index, zero, Eq.mp endpoint relation,
    (vectorOfFn_apply _ index), by rewrite [emptyRows, vectorOfFn_apply]; rfl⟩

/-- Cache each same pair fold/cancellation tuple once before the global source-incidence consumer. -/
private def pairMeanings : DependentVector PairMeaning := .ofFn pairAt

/-- The complete paired-source adopter retains the original one-pass factory. -/
private theorem pairMeaning_original (index : Fin 6) : pairMeanings.get index = pairAt index :=
  DependentVector.ofFn_get _ index

/-- The actual whole internal word retains each top followed by its true adjacent increasing bottom. -/
private def pairWord := JacobianTriangle.word.flatMap fun index => pairRows.get index

/-- Construct only the missing complete internal source word from its same retained source heads. -/
public def pairOutput := Sum.sumList (pairWord.map Inventory.head)

/-- The original finite occurrence word sends the six empty pair targets to the exact empty fold. -/
private theorem pair_empty : CoherentNamed.Coherence.exact 0 =
    Sum.sumList ((JacobianTriangle.word.flatMap fun index => emptyRows.get index).map Inventory.head) := by rfl

/-- Existing ordered flattening adopts both original whole operands and all six completed pair factors. -/
private def pairsCompared := Sum.flatMap_ofObservations pairRows emptyRows Inventory.head Inventory.head
  pairMeanings JacobianTriangle.word pairOutput (CoherentNamed.Coherence.exact 0) rfl pair_empty

/-- Both complete whole pair operands remain the identical supplied folds after flattening. -/
private theorem pairs_outputs : pairsCompared.first = pairOutput ∧
    pairsCompared.last = CoherentNamed.Coherence.exact 0 :=
  Sum.flatMap_ofObservations_original pairRows emptyRows Inventory.head Inventory.head
    pairMeanings JacobianTriangle.word pairOutput (CoherentNamed.Coherence.exact 0) rfl pair_empty

/-- The completed actual internal word is zero only through its same saved genuine connector payments. -/
public def pairsZero : NamedEquivalent pairOutput.name (CoherentNamed.Coherence.exact 0).name :=
  Eq.mp (congrArg₂ (fun first last : CoherentNamed => NamedEquivalent first.name last.name)
    pairs_outputs.1 pairs_outputs.2) pairsCompared.comparison

/-- Original terminal sources remain in forward face order. -/
@[expose] public def rightWord : List Inventory.Occurrence := JacobianTriangle.word.map fun index => (index, 1)

/-- Original left sources retain the reversed raw occurrence order required by the paid backward programme word. -/
@[expose] public def leftWord : List Inventory.Occurrence := Raw.Backwards.word.map fun index => (index, 3)

/-- The surviving outer word retains both genuine right and signed reversed-left source operands. -/
@[expose] public def outerWord := rightWord ++ leftWord

/-- Actual source incidence puts the surviving outer word before the six genuine cancelled connector pairs. -/
public def orderedWord := outerWord ++ pairWord

/-- The original finite permutation checker retains the actual 24-occurrence success or obstruction. -/
private def incidenceCheck := Permutation.certify Inventory.word orderedWord

/-- Exact finite computation verifies this true occurrence permutation independently of every source reading. -/
private theorem incidenceAccepted : incidenceCheck.isOk = true := by decide

/-- The successful original checker supplies the actual retained finite occurrence certificate. -/
private def incidenceCertificate : Permutation.Certificate Inventory.word orderedWord :=
  match observed : incidenceCheck with
  | .ok certificate => certificate
  | .error _ => False.elim (by
      have accepted := incidenceAccepted
      rewrite [observed] at accepted
      cases accepted)

/-- Every original signed source occurrence appears exactly once in the actual sewn outer/internal decomposition. -/
private theorem incidence : List.Perm Inventory.word orderedWord := incidenceCertificate.permutation

/-- Read the same retained geometric observation at an actual original signed occurrence. -/
private def view (occurrence : Inventory.Occurrence) : GeometricApproximation := views occurrence.1 occurrence.2

/-- Construct only the missing whole sampler of the original full ordered inventory. -/
public def firstGeometric := Sum.geometricList (Inventory.word.map view)

/-- Construct only the missing full productive fold of the actually permuted signed occurrence word. -/
@[expose] public def orderedOutput := Sum.sumList (orderedWord.map Inventory.head)

/-- Its whole sampler reads the same original per-occurrence complete observations in the new finite order. -/
public def lastGeometric := Sum.geometricList (orderedWord.map view)

/-- The original whole inventory factor consumes each actual saved complete source observation comparison. -/
public def firstMeaning := Sum.equivalent_geometric_ofHeadComparisons Inventory.head view
  (fun occurrence => ((observations.get occurrence.1).get occurrence.2).comparison)
  Inventory.word Inventory.output firstGeometric rfl rfl

/-- The permuted whole factor consumes those same actual saved per-occurrence comparison pointers. -/
public def lastMeaning := Sum.equivalent_geometric_ofHeadComparisons Inventory.head view
  (fun occurrence => ((observations.get occurrence.1).get occurrence.2).comparison)
  orderedWord orderedOutput lastGeometric rfl rfl

/-- The real finite occurrence permutation preserves the exact original sampler sum at every original stage. -/
public theorem sample_original (stage : Nat) : firstGeometric.sample stage = lastGeometric.sample stage := by
  change (Sum.geometricList (Inventory.word.map view)).sample stage =
    (Sum.geometricList (orderedWord.map view)).sample stage
  rewrite [Sum.geometricList_sample, Sum.geometricList_sample]
  have first := Map.map_map (fun value : GeometricApproximation => value.sample stage) view Inventory.word
  have last := Map.map_map (fun value : GeometricApproximation => value.sample stage) view orderedWord
  rewrite [first, last]
  exact gaussianSum_map_perm (fun occurrence => (view occurrence).sample stage) incidence

/-- Exact original sample sums compare both same retained whole source words through their saved controller factors. -/
@[expose] public def reordered : NamedEquivalent Inventory.output.name orderedOutput.name :=
  firstMeaning.trans ((Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      firstGeometric.toApproximation lastGeometric.toApproximation sample_original)).trans lastMeaning.symm)

/-- The surviving outer productive fold retains both actual source families, with no period value assigned. -/
@[expose] public def outerOutput := Sum.sumList (outerWord.map Inventory.head)

/-- The original append adopter consumes the actual complete outer/internal/whole source folds. -/
public def appended := Sum.append_ofObservations Inventory.head outerWord pairWord
  outerOutput pairOutput orderedOutput rfl rfl rfl

/-- Genuine cached internal-source payments contract the actually permuted full source word to its outer word. -/
@[expose] public def removed : NamedEquivalent orderedOutput.name outerOutput.name :=
  appended.trans ((Congruence.coherentAdd_respects _ _ _ _ (NamedEquivalent.refl outerOutput.name) pairsZero).trans
    (Arithmetic.Add.coherentAdd_zero_right outerOutput))

/-- The retained Green source inventory and actual internal source cancellations pay the full outer source word. -/
@[expose] public def outerZero : NamedEquivalent outerOutput.name (CoherentNamed.Coherence.exact 0).name :=
  removed.symm.trans (reordered.symm.trans Inventory.zero)

/-- The sewn outer payment keeps the retained Green inventory and genuine adjacent source cancellations in order. -/
private theorem outer_zero_original : outerZero = removed.symm.trans (reordered.symm.trans Inventory.zero) := by rfl

end Coframe.Triangle.Angular.Source.Boundary.Sewing

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
